// Copyright 2021 ETH Zurich and University of Bologna.
// Solderpad Hardware License, Version 0.51, see LICENSE for details.
// SPDX-License-Identifier: SHL-0.51

`include "mempool/mempool.svh"
`include "hci_helpers.svh"

/* verilator lint_off DECLFILENAME */
module mempool_tile
  import mempool_pkg::*;
  import hci_package::*;
  import cv32e40x_pkg::*;
  import burst_pkg::*;
  import cf_math_pkg::idx_width;
#(
  // TCDM
  parameter addr_t       TCDMBaseAddr       = 32'b0,
  // Boot address
  parameter logic [31:0] BootAddr           = 32'h0000_1000,
  // Core in Tiles
  parameter int unsigned NumCoresPerTile    = mempool_pkg::NumCoresPerTile,
  parameter int unsigned NumCoresPerCache   = mempool_pkg::NumCoresPerCache,
  // Tensor Engine (either RedMulE or O-POPE)
  parameter logic        TensorEngineTile   = 1'b0,
  // Dependent parameters. DO NOT CHANGE.
  parameter int unsigned NumLocalPorts      = NumRMTiles > 0 ? RMMasterPorts + NumCoresPerTile : NumCoresPerTile,
  parameter int unsigned NumCaches          = NumCoresPerTile > NumCoresPerCache ? (NumCoresPerTile/NumCoresPerCache) : 1,
  // If NumDivsqrtPerTile is set, otherwise the parameter defaults to 1.
  parameter int unsigned NumCoresPerDivsqrt = |NumDivsqrtPerTile ? (NumCoresPerTile/NumDivsqrtPerTile) : 1
) (
  // Clock and reset
  input  logic                                                                    clk_i,
  input  logic                                                                    rst_ni,
  // Scan chain
  input  logic                                                                    scan_enable_i,
  input  logic                                                                    scan_data_i,
  output logic                                                                    scan_data_o,
  // Tile ID
  input  logic              [idx_width(NumTiles)-1:0]                             tile_id_i,
  // TCDM Master interfaces
  output `STRUCT_VECT(tcdm_master_req_t,  [NumGroups+NumSubGroupsPerGroup-1-1:0]) tcdm_master_req_o,
  output logic              [NumGroups+NumSubGroupsPerGroup-1-1:0]                tcdm_master_req_valid_o,
  input  logic              [NumGroups+NumSubGroupsPerGroup-1-1:0]                tcdm_master_req_ready_i,
  input  `STRUCT_VECT(tcdm_master_resp_t, [NumGroups+NumSubGroupsPerGroup-1-1:0]) tcdm_master_resp_i,
  input  logic              [NumGroups+NumSubGroupsPerGroup-1-1:0]                tcdm_master_resp_valid_i,
  output logic              [NumGroups+NumSubGroupsPerGroup-1-1:0]                tcdm_master_resp_ready_o,
  // TCDM slave interfaces
  input  `STRUCT_VECT(tcdm_slave_req_t,   [NumGroups+NumSubGroupsPerGroup-1-1:0]) tcdm_slave_req_i,
  input  logic              [NumGroups+NumSubGroupsPerGroup-1-1:0]                tcdm_slave_req_valid_i,
  output logic              [NumGroups+NumSubGroupsPerGroup-1-1:0]                tcdm_slave_req_ready_o,
  output `STRUCT_VECT(tcdm_slave_resp_t,  [NumGroups+NumSubGroupsPerGroup-1-1:0]) tcdm_slave_resp_o,
  output logic              [NumGroups+NumSubGroupsPerGroup-1-1:0]                tcdm_slave_resp_valid_o,
  input  logic              [NumGroups+NumSubGroupsPerGroup-1-1:0]                tcdm_slave_resp_ready_i,
  // TCDM DMA interfaces
  input  `STRUCT_PORT(tcdm_dma_req_t)                                             tcdm_dma_req_i,
  input  logic                                                                    tcdm_dma_req_valid_i,
  output logic                                                                    tcdm_dma_req_ready_o,
  output `STRUCT_PORT(tcdm_dma_resp_t)                                            tcdm_dma_resp_o,
  output logic                                                                    tcdm_dma_resp_valid_o,
  input  logic                                                                    tcdm_dma_resp_ready_i,
  // AXI Interface
  output `STRUCT_PORT(axi_tile_req_t)                                             axi_mst_req_o,
  input  `STRUCT_PORT(axi_tile_resp_t)                                            axi_mst_resp_i,
  // Wake up interface
  input  logic              [NumCoresPerTile-1:0]                                 wake_up_i
);

  /****************
   *   Includes   *
   ****************/

  `include "common_cells/registers.svh"
  `include "common_cells/assertions.svh"
  `include "reqrsp_interface/typedef.svh"

  /*****************
   *  Definitions  *
   *****************/

  import snitch_pkg::dreq_t;
  import snitch_pkg::dresp_t;

  typedef logic [idx_width(NumGroups)-1:0] group_id_t;

  // Local interconnect address width
  typedef logic [idx_width(NumLocalPorts + NumGroups + NumSubGroupsPerGroup - 1)-1:0] local_req_interco_addr_t;

  /*********************
   *  Control Signals  *
   *********************/

  logic [NumCoresPerTile-1:0] wake_up_q, wake_up;
  `FF(wake_up_q, wake_up_i, '0, clk_i, rst_ni);

  /***********
   *  Cores  *
   ***********/

  // Instruction interfaces
  addr_t [NumCaches-1:0][NumCoresPerCache-1:0] snitch_inst_addr;
  data_t [NumCaches-1:0][NumCoresPerCache-1:0] snitch_inst_data;
  logic  [NumCaches-1:0][NumCoresPerCache-1:0] snitch_inst_valid;
  logic  [NumCaches-1:0][NumCoresPerCache-1:0] snitch_inst_ready;

  // Shared operational units interfaces
  logic       [NumCoresPerTile-1:0] sh_acc_req_valid;
  logic       [NumCoresPerTile-1:0] sh_acc_req_ready;
  logic       [NumCoresPerTile-1:0] sh_acc_resp_valid;
  logic       [NumCoresPerTile-1:0] sh_acc_resp_ready;
  snitch_pkg::acc_req_t      [NumCoresPerTile-1:0] acc_req;
  snitch_pkg::acc_resp_t     [NumCoresPerTile-1:0] acc_resp;
  snitch_pkg::sh_acc_req_t   [NumCoresPerTile-1:0] sh_acc_req;
  snitch_pkg::sh_acc_resp_t  [NumCoresPerTile-1:0] sh_acc_resp;

  // Data interfaces
  addr_t    [NumCoresPerTile-1:0] snitch_data_qaddr;
  logic     [NumCoresPerTile-1:0] snitch_data_qwrite;
  amo_t     [NumCoresPerTile-1:0] snitch_data_qamo;
  data_t    [NumCoresPerTile-1:0] snitch_data_qdata;
  strb_t    [NumCoresPerTile-1:0] snitch_data_qstrb;
  meta_id_t [NumCoresPerTile-1:0] snitch_data_qid;
  logic     [NumCoresPerTile-1:0] snitch_data_qvalid;
  logic     [NumCoresPerTile-1:0] snitch_data_qready;
  data_t    [NumCoresPerTile-1:0] snitch_data_pdata;
  logic     [NumCoresPerTile-1:0] snitch_data_perror;
  meta_id_t [NumCoresPerTile-1:0] snitch_data_pid;
  logic     [NumCoresPerTile-1:0] snitch_data_pvalid;
  logic     [NumCoresPerTile-1:0] snitch_data_pready;

  if (snitch_pkg::XDIVSQRT && !TrafficGeneration) begin: gen_divsqrt
    for (genvar c = 0; unsigned'(c) < NumDivsqrtPerTile; c++) begin: gen_divsqrt
      logic                     divsqrt_req_valid;
      logic                     divsqrt_req_ready;
      logic                     divsqrt_resp_valid;
      logic                     divsqrt_resp_ready;
      snitch_pkg::sh_acc_req_t  divsqrt_req;
      snitch_pkg::sh_acc_resp_t divsqrt_resp;

      // Assign output to shared response
      for (genvar i = 0; unsigned'(i) < NumCoresPerDivsqrt; i++) begin
        assign sh_acc_resp[c*NumCoresPerDivsqrt + i] = divsqrt_resp;
      end

      // Shared accelerator arbiter
      stream_arbiter #(
        .DATA_T      ( snitch_pkg::sh_acc_req_t    ),
        .N_INP       ( NumCoresPerDivsqrt          ),
        .ARBITER     ( "rr"                        )
      ) i_stream_arbiter_offload (
        .clk_i       ( clk_i                                                                  ),
        .rst_ni      ( rst_ni                                                                 ),
        .inp_data_i  ( sh_acc_req[((c+1)*NumCoresPerDivsqrt)-1:(c*NumCoresPerDivsqrt)]        ),
        .inp_valid_i ( sh_acc_req_valid[((c+1)*NumCoresPerDivsqrt)-1:(c*NumCoresPerDivsqrt)]  ),
        .inp_ready_o ( sh_acc_req_ready[((c+1)*NumCoresPerDivsqrt)-1:(c*NumCoresPerDivsqrt)]  ),
        .oup_data_o  ( divsqrt_req                                                            ),
        .oup_valid_o ( divsqrt_req_valid                                                      ),
        .oup_ready_i ( divsqrt_req_ready                                                      )
      );

      // Shared accelerator output demux
      stream_demux #(
        .N_OUP ( NumCoresPerDivsqrt )
      ) i_stream_demux_offload (
        .inp_valid_i  ( divsqrt_resp_valid                                                        ),
        .inp_ready_o  ( divsqrt_resp_ready                                                        ),
        .oup_sel_i    ( sh_acc_resp[c*NumCoresPerDivsqrt].hart_id[$clog2(NumCoresPerDivsqrt)-1:0] ),
        .oup_valid_o  ( sh_acc_resp_valid[((c+1)*NumCoresPerDivsqrt)-1:(c*NumCoresPerDivsqrt)]    ),
        .oup_ready_i  ( sh_acc_resp_ready[((c+1)*NumCoresPerDivsqrt)-1:(c*NumCoresPerDivsqrt)]    )
      );

      // Tile shared divsqrt unit
      snitch_fp_divsqrt #(
        .FPUImplementation       (snitch_pkg::DIVSQRT_IMPLEMENTATION)
      ) i_snitch_divsqrt (
        .clk_i,
        .rst_i                   (!rst_ni             ),
        // pragma translate_off
        .trace_port_o            (                    ),
        // pragma translate_on
        .acc_req_i               ( divsqrt_req        ),
        .acc_req_valid_i         ( divsqrt_req_valid  ),
        .acc_req_ready_o         ( divsqrt_req_ready  ),
        .acc_resp_o              ( divsqrt_resp       ),
        .acc_resp_valid_o        ( divsqrt_resp_valid ),
        .acc_resp_ready_i        ( divsqrt_resp_ready ),
        .divsqrt_rnd_mode_i      ( fpnew_pkg::RNE     ),
        .divsqrt_status_o        (                    ),
        .core_events_o           (                    )
      );
    end
  end

  for (genvar c = 0; unsigned'(c) < NumCoresPerTile; c++) begin: gen_cores

    logic [31:0] hart_id;
    assign hart_id = {unsigned'(tile_id_i), c[idx_width(NumCoresPerTile)-1:0]};

    if (!TrafficGeneration) begin: gen_mempool_cc
      mempool_cc #(
        .BootAddr (BootAddr)
      ) riscv_core (
        .clk_i         (clk_i                                                    ),
        .rst_ni        (rst_ni                                                   ),
        .hart_id_i     (hart_id                                                  ),
        // IMEM Port
        .inst_addr_o   (snitch_inst_addr[c/NumCoresPerCache][c%NumCoresPerCache] ),
        .inst_data_i   (snitch_inst_data[c/NumCoresPerCache][c%NumCoresPerCache] ),
        .inst_valid_o  (snitch_inst_valid[c/NumCoresPerCache][c%NumCoresPerCache]),
        .inst_ready_i  (snitch_inst_ready[c/NumCoresPerCache][c%NumCoresPerCache]),
        // Shared operational-units ports
        .sh_acc_req_o         (acc_req[c]                                        ),
        .sh_acc_req_valid_o   (sh_acc_req_valid[c]                               ),
        .sh_acc_req_ready_i   (sh_acc_req_ready[c]                               ),
        .sh_acc_resp_i        (acc_resp[c]                                       ),
        .sh_acc_resp_valid_i  (sh_acc_resp_valid[c]                              ),
        .sh_acc_resp_ready_o  (sh_acc_resp_ready[c]                              ),
        // Data Ports
        .data_qaddr_o  (snitch_data_qaddr[c]                                     ),
        .data_qwrite_o (snitch_data_qwrite[c]                                    ),
        .data_qamo_o   (snitch_data_qamo[c]                                      ),
        .data_qdata_o  (snitch_data_qdata[c]                                     ),
        .data_qstrb_o  (snitch_data_qstrb[c]                                     ),
        .data_qid_o    (snitch_data_qid[c][snitch_pkg::SnitchIdWidth-1:0]        ),
        .data_qvalid_o (snitch_data_qvalid[c]                                    ),
        .data_qready_i (snitch_data_qready[c]                                    ),
        .data_pdata_i  (snitch_data_pdata[c]                                     ),
        .data_perror_i (snitch_data_perror[c]                                    ),
        .data_pid_i    (snitch_data_pid[c][snitch_pkg::SnitchIdWidth-1:0]        ),
        .data_pvalid_i (snitch_data_pvalid[c]                                    ),
        .data_pready_o (snitch_data_pready[c]                                    ),
        .wake_up_sync_i(wake_up[c]                                               ),
        // Core Events
        .core_events_o (/* Unused */                                             )
      );
      if (snitch_pkg::XDIVSQRT) begin: gen_sh_acc_interface
        // Assign the cores' hart_id to the corresponding shared accelerator
        assign sh_acc_req[c].addr      = acc_req[c].addr;
        assign sh_acc_req[c].id        = acc_req[c].id;
        assign sh_acc_req[c].hart_id   = hart_id[$clog2(NumCoresPerDivsqrt)-1:0];
        assign sh_acc_req[c].data_op   = acc_req[c].data_op;
        assign sh_acc_req[c].data_arga = acc_req[c].data_arga;
        assign sh_acc_req[c].data_argb = acc_req[c].data_argb;
        assign sh_acc_req[c].data_argc = acc_req[c].data_argc;
        // Redistribute shared response to cores
        assign acc_resp[c].id     = sh_acc_resp[c].id;
        assign acc_resp[c].error  = sh_acc_resp[c].error;
        assign acc_resp[c].data   = sh_acc_resp[c].data;
      end else begin: silence_sh_acc_interface
        assign acc_resp[c]          = '0;
        assign sh_acc_req[c]        = '0;
        assign sh_acc_req_ready[c]  = '0;
        assign sh_acc_resp[c]       = '0;
        assign sh_acc_resp_valid[c] = '0;
      end
    end else begin
      // Silence acc interfaces
      assign acc_req[c]                                                = '0;
      assign sh_acc_req[c]                                             = '0;
      assign sh_acc_req_valid[c]                                       = '0;
      assign sh_acc_req_ready[c]                                       = '0;
      assign sh_acc_resp[c]                                            = '0;
      assign sh_acc_resp_valid[c]                                      = '0;
      assign sh_acc_resp_ready[c]                                      = '0;
      // Silence memory interfaces
      assign snitch_data_qaddr[c]                                      = '0;
      assign snitch_data_qwrite[c]                                     = '0;
      assign snitch_data_qamo[c]                                       = '0;
      assign snitch_data_qdata[c]                                      = '0;
      assign snitch_data_qstrb[c]                                      = '0;
      assign snitch_data_qid[c]                                        = '0;
      assign snitch_data_qvalid[c]                                     = '0;
      assign snitch_data_pready[c]                                     = '0;
      assign snitch_inst_addr[c/NumCoresPerCache][c%NumCoresPerCache]  = '0;
      assign snitch_inst_valid[c/NumCoresPerCache][c%NumCoresPerCache] = '0;
    end
  end

  /***********************
   *  Instruction Cache  *
   ***********************/

  // Instruction interface
  axi_cache_req_t  [NumCaches-1:0] axi_cache_req_d, axi_cache_req_q;
  axi_cache_resp_t [NumCaches-1:0] axi_cache_resp_d, axi_cache_resp_q;

  for (genvar c = 0; unsigned'(c) < NumCaches; c++) begin: gen_caches
    snitch_icache #(
      .NR_FETCH_PORTS     (NumCoresPerCache                                    ),
      /// Cache Line Width
      .L0_LINE_COUNT      (4                                                   ),
      .LINE_WIDTH         (ICacheLineWidth                                     ),
      .LINE_COUNT         (ICacheSizeByte / (ICacheSets * ICacheLineWidth / 8) ),
      .SET_COUNT          (ICacheSets                                          ),
      .FETCH_AW           (AddrWidth                                           ),
      .FETCH_DW           (DataWidth                                           ),
      .FILL_AW            (AddrWidth                                           ),
      .FILL_DW            (AxiDataWidth                                        ),
      .FETCH_PRIORITY     (1                                                   ),
      .MERGE_FETCHES      (1                                                   ),
      .SERIAL_LOOKUP      (1                                                   ),
      .L1_TAG_SCM         (1                                                   ),
      .NUM_AXI_OUTSTANDING(8                                                   ),
      /// Make the early cache latch-based. This reduces latency at the cost of
      /// increased combinatorial path lengths and the hassle of having latches in
      /// the design.
      .EARLY_LATCH        (1                                                   ),
      .L0_EARLY_TAG_WIDTH (11                                                  ),
      .ISO_CROSSING       (0                                                   ),
      .axi_req_t          (axi_cache_req_t                                     ),
      .axi_rsp_t          (axi_cache_resp_t                                    )
    ) i_snitch_icache (
      .clk_i                (clk_i                   ),
      .clk_d2_i             (clk_i                   ),
      .rst_ni               (rst_ni                  ),
      .enable_prefetching_i (1'b1                    ),
      .icache_events_o      (/* Unused */            ),
      .flush_valid_i        ({NumCoresPerCache{1'b0}}),
      .flush_ready_o        (/* Unused */            ),
      .inst_addr_i          (snitch_inst_addr[c]     ),
      .inst_data_o          (snitch_inst_data[c]     ),
      .inst_cacheable_i     ({NumCoresPerCache{1'b1}}),
      .inst_valid_i         (snitch_inst_valid[c]    ),
      .inst_ready_o         (snitch_inst_ready[c]    ),
      .inst_error_o         (/* Unused */            ),
      .sram_cfg_data_i      ('0                      ),
      .sram_cfg_tag_i       ('0                      ),
      .axi_req_o            (axi_cache_req_d[c]      ),
      .axi_rsp_i            (axi_cache_resp_q[c]     )
    );
    axi_cut #(
      .aw_chan_t (axi_cache_aw_t  ),
      .w_chan_t  (axi_cache_w_t   ),
      .b_chan_t  (axi_cache_b_t   ),
      .ar_chan_t (axi_cache_ar_t  ),
      .r_chan_t  (axi_cache_r_t   ),
      .axi_req_t (axi_cache_req_t ),
      .axi_resp_t(axi_cache_resp_t)
    ) axi_cache_slice (
      .clk_i     (clk_i              ),
      .rst_ni    (rst_ni             ),
      .slv_req_i (axi_cache_req_d[c] ),
      .slv_resp_o(axi_cache_resp_q[c]),
      .mst_req_o (axi_cache_req_q[c] ),
      .mst_resp_i(axi_cache_resp_d[c])
    );
  end

  /******************
   *  Core-DMA Mux  *
   ******************/

  // Memory interfaces
  tcdm_dma_req_t           [NumSuperbanks-1:0] tcdm_dma_req;
  logic                    [NumSuperbanks-1:0] tcdm_dma_req_valid;
  logic                    [NumSuperbanks-1:0] tcdm_dma_req_ready;
  tcdm_dma_resp_t          [NumSuperbanks-1:0] tcdm_dma_resp;
  logic                    [NumSuperbanks-1:0] tcdm_dma_resp_valid;
  logic                    [NumSuperbanks-1:0] tcdm_dma_resp_ready;

  logic                    [NumBanksPerTile-1:0] superbank_req_valid;
  logic                    [NumBanksPerTile-1:0] superbank_req_ready;
  local_req_interco_addr_t [NumBanksPerTile-1:0] superbank_req_ini_addr;
  tcdm_slave_req_t         [NumBanksPerTile-1:0] superbank_req_payload;
  logic                    [NumBanksPerTile-1:0] superbank_resp_valid;
  logic                    [NumBanksPerTile-1:0] superbank_resp_ready;
  tcdm_slave_resp_t        [NumBanksPerTile-1:0] superbank_resp_payload;
  local_req_interco_addr_t [NumBanksPerTile-1:0] superbank_resp_ini_addr;

  logic                    [NumBanksPerTile-1:0] prebank_req_valid;
  logic                    [NumBanksPerTile-1:0] prebank_req_ready;
  local_req_interco_addr_t [NumBanksPerTile-1:0] prebank_req_ini_addr;
  logic                    [NumBanksPerTile-1:0] prebank_req_wide;
  tcdm_slave_req_t         [NumBanksPerTile-1:0] prebank_req_payload;
  logic                    [NumBanksPerTile-1:0] prebank_resp_valid;
  logic                    [NumBanksPerTile-1:0] prebank_resp_ready;
  tcdm_slave_resp_t        [NumBanksPerTile-1:0] prebank_resp_payload;
  logic                    [NumBanksPerTile-1:0] prebank_resp_wide;
  local_req_interco_addr_t [NumBanksPerTile-1:0] prebank_resp_ini_addr;

  tcdm_dma_req_t tcdm_dma_req_i_struct;
  assign tcdm_dma_req_i_struct = tcdm_dma_req_i;

  if (NumSuperbanks == 1) begin : gen_dma_interco_bypass
    assign tcdm_dma_req = tcdm_dma_req_i_struct;
    assign tcdm_dma_req_valid = tcdm_dma_req_valid_i;
    assign tcdm_dma_req_ready_o = tcdm_dma_req_ready;
    assign tcdm_dma_resp_o = tcdm_dma_resp;
    assign tcdm_dma_resp_valid_o = tcdm_dma_resp_valid;
    assign tcdm_dma_resp_ready = tcdm_dma_resp_ready_i;
  end else begin : gen_dma_interco
    logic [idx_width(NumBanksPerTile)-$clog2(DmaNumWords)-1:0] dma_tgt_sel;
    assign dma_tgt_sel = tcdm_dma_req_i_struct.tgt_addr[idx_width(NumBanksPerTile)-1:$clog2(DmaNumWords)];
    // From DMA request to Superbank request
    stream_xbar #(
      .NumInp     (1             ),
      .NumOut     (NumSuperbanks ),
      .OutSpillReg(1'b1          ),
      .payload_t  (tcdm_dma_req_t)
    ) i_dma_req_interco (
      .clk_i  (clk_i                           ),
      .rst_ni (rst_ni                          ),
      .flush_i(1'b0                            ),
      // External priority flag
      .rr_i   ('0                              ),
      // Master
      .data_i (tcdm_dma_req_i_struct           ),
      .valid_i(tcdm_dma_req_valid_i            ),
      .ready_o(tcdm_dma_req_ready_o            ),
      .sel_i  (dma_tgt_sel                     ),
      // Slave
      .data_o (tcdm_dma_req                    ),
      .valid_o(tcdm_dma_req_valid              ),
      .ready_i(tcdm_dma_req_ready              ),
      .idx_o  (/* Unused */                    )
    );
    // From Superbank response to DMA response
    stream_xbar #(
      .NumInp     (NumSuperbanks  ),
      .NumOut     (1              ),
      .OutSpillReg(1'b1           ),
      .payload_t  (tcdm_dma_resp_t)
    ) i_dma_resp_interco (
      .clk_i  (clk_i                           ),
      .rst_ni (rst_ni                          ),
      .flush_i(1'b0                            ),
      // External priority flag
      .rr_i   ('0                              ),
      // Master
      .data_i (tcdm_dma_resp                   ),
      .valid_i(tcdm_dma_resp_valid             ),
      .ready_o(tcdm_dma_resp_ready             ),
      .sel_i  ('0                              ),
      // Slave
      .data_o (tcdm_dma_resp_o                 ),
      .valid_o(tcdm_dma_resp_valid_o           ),
      .ready_i(tcdm_dma_resp_ready_i           ),
      .idx_o  (/* Unused */                    )
    );
  end

  assign prebank_req_ini_addr = superbank_req_ini_addr;
  assign superbank_resp_ini_addr = prebank_resp_ini_addr;

  for (genvar d = 0; unsigned'(d) < NumSuperbanks; d++) begin: gen_dma_mux
    tcdm_wide_narrow_mux #(
      .NarrowDataWidth(DataWidth        ),
      .WideDataWidth  (DmaDataWidth     ),
      .narrow_req_t   (tcdm_slave_req_t ),
      .narrow_rsp_t   (tcdm_slave_resp_t),
      .wide_req_t     (tcdm_dma_req_t   ),
      .wide_rsp_t     (tcdm_dma_resp_t  )
    ) i_tcdm_wide_narrow_mux (
      .clk_i                 (clk_i                                             ),
      .rst_ni                (rst_ni                                            ),
      .slv_narrow_req_i      (superbank_req_payload[d*DmaNumWords+:DmaNumWords] ),
      .slv_narrow_req_valid_i(superbank_req_valid[d*DmaNumWords+:DmaNumWords]   ),
      .slv_narrow_req_ready_o(superbank_req_ready[d*DmaNumWords+:DmaNumWords]   ),
      .slv_narrow_rsp_o      (superbank_resp_payload[d*DmaNumWords+:DmaNumWords]),
      .slv_narrow_rsp_valid_o(superbank_resp_valid[d*DmaNumWords+:DmaNumWords]  ),
      .slv_narrow_rsp_ready_i(superbank_resp_ready[d*DmaNumWords+:DmaNumWords]  ),
      .slv_wide_req_i        (tcdm_dma_req[d]                                   ),
      .slv_wide_req_valid_i  (tcdm_dma_req_valid[d]                             ),
      .slv_wide_req_ready_o  (tcdm_dma_req_ready[d]                             ),
      .slv_wide_rsp_o        (tcdm_dma_resp[d]                                  ),
      .slv_wide_rsp_valid_o  (tcdm_dma_resp_valid[d]                            ),
      .slv_wide_rsp_ready_i  (tcdm_dma_resp_ready[d]                            ),
      .mst_req_o             (prebank_req_payload[d*DmaNumWords+:DmaNumWords]   ),
      .mst_req_wide_o        (prebank_req_wide[d*DmaNumWords+:DmaNumWords]      ),
      .mst_req_valid_o       (prebank_req_valid[d*DmaNumWords+:DmaNumWords]     ),
      .mst_req_ready_i       (prebank_req_ready[d*DmaNumWords+:DmaNumWords]     ),
      .mst_rsp_i             (prebank_resp_payload[d*DmaNumWords+:DmaNumWords]  ),
      .mst_rsp_wide_i        (prebank_resp_wide[d*DmaNumWords+:DmaNumWords]     ),
      .mst_rsp_valid_i       (prebank_resp_valid[d*DmaNumWords+:DmaNumWords]    ),
      .mst_rsp_ready_o       (prebank_resp_ready[d*DmaNumWords+:DmaNumWords]    )
    );
  end

  /******************
   *  Memory Banks  *
   ******************/

  // Bank metadata
  typedef struct packed {
    meta_id_t meta_id;                 // Outstanding transaction ID
    tile_core_id_t core_id;            // Address of initiator in the issuing Tile
    tile_group_id_t tile_id;           // Addres of initiator in the issuing Group
    local_req_interco_addr_t ini_addr; // Address of initiator port in the destination Tile
    logic wide;                        // Address of superbank initiator (cores/DMA)
  } bank_metadata_t;

  logic           [NumBanksPerTile-1:0] bank_req_valid;
  logic           [NumBanksPerTile-1:0] bank_req_ready;
  strb_t          [NumBanksPerTile-1:0] bank_req_be;
  logic           [NumBanksPerTile-1:0] bank_req_wen;
  amo_t           [NumBanksPerTile-1:0] bank_req_amo;
  data_t          [NumBanksPerTile-1:0] bank_req_data;
  tile_addr_t     [NumBanksPerTile-1:0] bank_req_tgt_addr;
  bank_metadata_t [NumBanksPerTile-1:0] bank_req_payload;

  logic           [NumBanksPerTile-1:0] bank_resp_valid;
  logic           [NumBanksPerTile-1:0] bank_resp_ready;
  data_t          [NumBanksPerTile-1:0] bank_resp_data;
  bank_metadata_t [NumBanksPerTile-1:0] bank_resp_payload;

  // Response VOQ of the tile (BurstPortVoq): it shares each remote direction's port with the
  // response crossbar, round robin after it (gen_dir_merge), since the crossbar needs all its
  // bank inputs for the cores' narrow responses and has none free for the VOQ
  // TODO: the VOQ's outputs could be crossbar inputs instead (constant targets, pruned by synthesis)
  localparam int unsigned NumRemoteDirs = NumGroups + NumSubGroupsPerGroup - 1;
  localparam bit          PortVoq       = UseBurst && (BurstPortVoq != 0);
  tcdm_slave_resp_t [NumRemoteDirs-1:0] voq_out;
  logic             [NumRemoteDirs-1:0] voq_out_valid, voq_out_ready;

  if (UseBurst) begin : gen_burst_manager

    typedef struct packed {
      meta_id_t meta_id;
      tile_group_id_t tile_id;
      local_req_interco_addr_t local_id;
      logic wide;
      amo_t amo;
      data_t data;
    } manager_payload_t;

    manager_payload_t [NumBanksPerTile-1:0] manager_req, postmanager_req;
    tile_core_id_t    [NumBanksPerTile-1:0] manager_req_ini, postmanager_req_ini;
    tile_addr_t       [NumBanksPerTile-1:0] manager_req_tgt;
    logic             [NumBanksPerTile-1:0] manager_req_wen;
    strb_t            [NumBanksPerTile-1:0] manager_req_be;
    burst_t           [NumBanksPerTile-1:0] manager_req_burst;

    manager_payload_t [NumBanksPerTile-1:0] manager_resp, postmanager_resp;
    tile_core_id_t    [NumBanksPerTile-1:0] manager_resp_ini, postmanager_resp_ini;
    burst_gresp_t     [NumBanksPerTile-1:0] manager_resp_burst;

    // What the beats of a response held in the VOQ share
    typedef struct packed {
      meta_id_t       meta_id;
      tile_group_id_t tile_id;
      tile_core_id_t  core_id;
    } voq_meta_t;

    if (BurstPortVoq > 1)
      $error("[mempool_tile] BURST_PORT_VOQ must be 0 or 1");
    if (PortVoq && ((RspGF < 2) || (burst_pkg::BurstLen % RspGF != 0)))
      $error("[mempool_tile] BURST_PORT_VOQ needs RspGF > 1 dividing BurstLen");

    // Wide responses of all managers (VOQ), and the managers' reservations
    localparam int unsigned NumWideBM = NumBanksPerBM / burst_pkg::BurstLen;
    localparam int unsigned NumWideT  = BurstManagerSplit * NumWideBM;
    localparam int unsigned VoqBeats  = burst_pkg::BurstLen / RspGF;
    localparam int unsigned DirW      = idx_width(NumRemoteDirs);
    logic      [NumWideT-1:0]                             wg_valid, wg_ready;
    logic      [NumWideT-1:0][DirW-1:0]                   wg_dir;
    data_t     [NumWideT-1:0][VoqBeats-1:0][RspGF-1:0]    wg_data;
    voq_meta_t [NumWideT-1:0]                             wg_meta;
    logic      [BurstManagerSplit-1:0]                    bm_rsv;
    logic      [BurstManagerSplit-1:0][DirW-1:0]          bm_rsv_dir;
    logic      [BurstManagerSplit-1:0][NumRemoteDirs-1:0] voq_free;

    if ((BurstManagerSplit == 0) || (NumBanksPerTile % BurstManagerSplit != 0))
      $error("[mempool_tile] BURST_MANAGER_SPLIT must divide the %0d banks of a tile", NumBanksPerTile);
    if ((NumBanksPerBM < BurstLen) || (NumBanksPerBM % BurstLen != 0))
      $error("[mempool_tile] A burst manager slice (%0d banks) must be a multiple of BurstLen (%0d)",
             NumBanksPerBM, BurstLen);

    for (genvar m = 0; m < BurstManagerSplit; m++) begin : gen_bm
      localparam int unsigned Lo      = m * NumBanksPerBM;
      localparam int unsigned BL      = burst_pkg::BurstLen;
      localparam int unsigned NumWide = NumBanksPerBM / BL;
      logic                    [NumWide-1:0] wide_valid, wide_ready;
      local_req_interco_addr_t [NumWide-1:0] wide_rport;

      assign wide_ready = wg_ready[m*NumWide +: NumWide];

      // A wide group's whole response for the VOQ
      for (genvar w = 0; w < NumWide; w++) begin : gen_wide
        localparam int unsigned G = m * NumWide + w;
        logic ids_ok;
        assign wg_valid[G] = PortVoq && wide_valid[w];
        assign wg_dir[G]   = DirW'(int'(wide_rport[w]) - NumLocalPorts);
        always_comb begin
          wg_meta[G].meta_id = postmanager_resp[Lo + w*BL].meta_id;
          wg_meta[G].tile_id = postmanager_resp[Lo + w*BL].tile_id;
          wg_meta[G].core_id = postmanager_resp_ini[Lo + w*BL];
          ids_ok             = 1'b1;
          for (int i = 0; i < BL; i++) begin
            wg_data[G][i / RspGF][i % RspGF] = postmanager_resp[Lo + w*BL + i].data;
            ids_ok &= (postmanager_resp[Lo + w*BL + i].meta_id == wg_meta[G].meta_id) &&
                      (postmanager_resp[Lo + w*BL + i].tile_id == wg_meta[G].tile_id) &&
                      (postmanager_resp_ini[Lo + w*BL + i] ==
                       wg_meta[G].core_id + tile_core_id_t'(i));
          end
        end
        if (PortVoq) begin : gen_ids_check
          `ASSERT(voq_ids, wg_valid[G] |-> ids_ok, clk_i, !rst_ni,
                  "the banks of a wide response differ in meta id, tile id or core id")
        end
      end

      burst_manager #(
        .NumIn       (NumLocalPorts                                ),
        .NumOut      (NumBanksPerBM                                ),
        .AddrWidth   (TCDMAddrMemWidth + idx_width(NumBanksPerTile)),
        .DataWidth   ($bits(manager_payload_t)                     ),
        .BeWidth     (DataWidth/8                                  ),
        .ByteOffWidth(0                                            ),
        .ReqGF       (ReqGF                                        ),
        .RspGF       (RspGF                                        ),
        .DropBurstWriteRsp(1'b0                                    ),
        .FifoDepth        (BurstFifoDepth                          ),
        .RportWidth       ($bits(local_req_interco_addr_t)         ),
        .WideSink         (PortVoq                                 ),
        .SinkPortBase     (NumLocalPorts                           ),
        .NumSinkPorts     (NumRemoteDirs                           ),
        .CheckAtDrive     (PortVoq                                 )
      ) i_burst_manager (
        .clk_i          (clk_i                                    ),
        .rst_ni         (rst_ni                                   ),
        .req_ini_addr_i (manager_req_ini[Lo +: NumBanksPerBM]     ),
        .req_tgt_addr_i (manager_req_tgt[Lo +: NumBanksPerBM]     ),
        .req_wdata_i    (manager_req[Lo +: NumBanksPerBM]         ),
        .req_wen_i      (manager_req_wen[Lo +: NumBanksPerBM]     ),
        .req_be_i       (manager_req_be[Lo +: NumBanksPerBM]      ),
        .req_burst_i    (manager_req_burst[Lo +: NumBanksPerBM]   ),
        .req_valid_i    (prebank_req_valid[Lo +: NumBanksPerBM]   ),
        .req_ready_o    (prebank_req_ready[Lo +: NumBanksPerBM]   ),
        .req_rport_i    (prebank_req_ini_addr[Lo +: NumBanksPerBM]),
        .req_ini_addr_o (postmanager_req_ini[Lo +: NumBanksPerBM] ),
        .req_tgt_addr_o (bank_req_tgt_addr[Lo +: NumBanksPerBM]   ),
        .req_wdata_o    (postmanager_req[Lo +: NumBanksPerBM]     ),
        .req_wen_o      (bank_req_wen[Lo +: NumBanksPerBM]        ),
        .req_be_o       (bank_req_be[Lo +: NumBanksPerBM]         ),
        .req_valid_o    (bank_req_valid[Lo +: NumBanksPerBM]      ),
        .req_ready_i    (bank_req_ready[Lo +: NumBanksPerBM]      ),
        .resp_ini_addr_o(manager_resp_ini[Lo +: NumBanksPerBM]    ),
        .resp_rdata_o   (manager_resp[Lo +: NumBanksPerBM]        ),
        .resp_burst_o   (manager_resp_burst[Lo +: NumBanksPerBM]  ),
        .resp_valid_o   (prebank_resp_valid[Lo +: NumBanksPerBM]  ),
        .resp_ready_i   (prebank_resp_ready[Lo +: NumBanksPerBM]  ),
        .sink_credit_i  (voq_free[m]                              ),
        .sink_take_o    (bm_rsv[m]                                ),
        .sink_take_idx_o(bm_rsv_dir[m]                            ),
        .wide_valid_o   (wide_valid                               ),
        .wide_rport_o   (wide_rport                               ),
        .wide_ready_i   (wide_ready                               ),
        .resp_ini_addr_i(postmanager_resp_ini[Lo +: NumBanksPerBM]),
        .resp_rdata_i   (postmanager_resp[Lo +: NumBanksPerBM]    ),
        .resp_valid_i   (bank_resp_valid[Lo +: NumBanksPerBM]     ),
        .resp_ready_o   (bank_resp_ready[Lo +: NumBanksPerBM]     )
      );
    end : gen_bm

    // The VOQ: the managers reserve a place when they start a read for a direction, a wide
    // response commits it when the banks answer, one per cycle (round robin over the wide groups)
    if (PortVoq) begin : gen_port_voq
      logic                                                   in_valid, in_ready;
      logic      [NumWideT-1:0]                               src_gnt;
      logic      [idx_width(NumWideT)-1:0]                    rr_q, rr_d, sel;
      logic      [NumRemoteDirs-1:0]                          space;
      data_t     [NumRemoteDirs-1:0][RspGF-1:0]               beat;
      voq_meta_t [NumRemoteDirs-1:0]                          meta;
      logic      [NumRemoteDirs-1:0][idx_width(VoqBeats)-1:0] beat_idx;

      always_comb begin
        src_gnt = '0;
        sel     = rr_q;
        for (int k = NumWideT - 1; k >= 0; k--) begin
          automatic int unsigned s = (int'(rr_q) + k) % NumWideT;
          if (wg_valid[s] && space[wg_dir[s]]) begin
            src_gnt    = '0;
            src_gnt[s] = 1'b1;
            sel        = idx_width(NumWideT)'(s);
          end
        end
        rr_d = (|src_gnt) ? ((int'(sel) == NumWideT - 1) ? '0 : sel + 1'b1) : rr_q;
      end
      assign in_valid = |src_gnt;
      assign wg_ready = src_gnt & {NumWideT{in_ready}};
      `FF(rr_q, rr_d, '0, clk_i, rst_ni);

      voq_serializer #(
        .NumEntries   (BurstPortVoqEntries ),
        .NumBeats     (VoqBeats            ),
        .NumOut       (NumRemoteDirs       ),
        .beat_t       (data_t [RspGF-1:0]  ),
        .meta_t       (voq_meta_t          ),
        .OutCap       (BurstPortVoqCap     ),
        .NumRsv       (BurstManagerSplit   ),
        .PrefetchEmpty(BurstPortVoqPfe != 0)
      ) i_voq (
        .clk_i,
        .rst_ni,
        .in_data_i  (wg_data[sel]  ),
        .in_meta_i  (wg_meta[sel]  ),
        .in_out_i   (wg_dir[sel]   ),
        .in_valid_i (in_valid      ),
        .in_ready_o (in_ready      ),
        .out_space_o(space         ),
        .out_data_o (beat          ),
        .out_meta_o (meta          ),
        .out_beat_o (beat_idx      ),
        .out_last_o (/* unused */  ),
        .out_valid_o(voq_out_valid ),
        .out_ready_i(voq_out_ready ),
        .rsv_valid_i(bm_rsv        ),
        .rsv_out_i  (bm_rsv_dir    ),
        .rsv_ready_o(voq_free      ),
        .idle_o     (/* unused */  )
      );

      // beat k: the grouped response of banks k*RspGF.. of the burst
      for (genvar d = 0; d < NumRemoteDirs; d++) begin : gen_rsp
        always_comb begin
          voq_out[d]               = '0;
          voq_out[d].rdata.data    = beat[d][0];
          voq_out[d].rdata.meta_id = meta[d].meta_id;
          voq_out[d].rdata.core_id = meta[d].core_id + tile_core_id_t'(beat_idx[d] * RspGF);
          voq_out[d].tile_id       = meta[d].tile_id;
          voq_out[d].burst.isburst = 1'b1;
          for (int j = 1; j < RspGF; j++)
            voq_out[d].burst.gdata[j-1] = beat[d][j][burst_pkg::GroupedDW-1:0];
        end
      end

      // A reserved response finds its place
      for (genvar s = 0; s < NumWideT; s++) begin : gen_src_check
        `ASSERT(voq_rsp_place, wg_valid[s] |-> space[wg_dir[s]], clk_i, !rst_ni,
                "a reserved wide response found no place in the VOQ")
      end
    end else begin : gen_no_port_voq
      assign wg_ready      = '0;
      assign voq_free      = '0;
      assign voq_out       = '0;
      assign voq_out_valid = '0;
    end

    for (genvar b = 0; b < NumBanksPerTile; b++) begin : gen_bm_slice_check
      `ASSERT(burst_in_slice, (prebank_req_valid[b] && manager_req_burst[b].isburst) |->
              ((b % NumBanksPerBM) + manager_req_burst[b].blen <= NumBanksPerBM),
              clk_i, !rst_ni, "Burst crosses a burst manager slice")
    end

    for (genvar b = 0; b < NumBanksPerTile; b++) begin : gen_burst_manager_connections
      // Premanager requests
      assign manager_req_ini[b]           = prebank_req_payload[b].wdata.core_id;
      assign manager_req_tgt[b]           = prebank_req_payload[b].tgt_addr;
      assign manager_req_wen[b]           = prebank_req_payload[b].wen;
      assign manager_req_be[b]            = prebank_req_payload[b].be;
      assign manager_req_burst[b]         = prebank_req_payload[b].burst;
      assign manager_req[b].meta_id       = prebank_req_payload[b].wdata.meta_id;
      assign manager_req[b].tile_id       = prebank_req_payload[b].tile_id;
      assign manager_req[b].local_id      = prebank_req_ini_addr[b];
      assign manager_req[b].wide          = prebank_req_wide[b];
      assign manager_req[b].amo           = prebank_req_payload[b].wdata.amo;
      assign manager_req[b].data          = prebank_req_payload[b].wdata.data;
      // Postmanager requests
      assign bank_req_payload[b].meta_id  = postmanager_req[b].meta_id;
      assign bank_req_payload[b].core_id  = postmanager_req_ini[b];
      assign bank_req_payload[b].tile_id  = postmanager_req[b].tile_id;
      assign bank_req_payload[b].ini_addr = postmanager_req[b].local_id;
      assign bank_req_payload[b].wide     = postmanager_req[b].wide;
      assign bank_req_amo[b]              = postmanager_req[b].amo;
      assign bank_req_data[b]             = postmanager_req[b].data;
      // Postmanager responses
      assign postmanager_resp_ini[b]      = bank_resp_payload[b].core_id;
      assign postmanager_resp[b].meta_id  = bank_resp_payload[b].meta_id;
      assign postmanager_resp[b].tile_id  = bank_resp_payload[b].tile_id;
      assign postmanager_resp[b].local_id = bank_resp_payload[b].ini_addr;
      assign postmanager_resp[b].wide     = bank_resp_payload[b].wide;
      assign postmanager_resp[b].amo      = '0;
      assign postmanager_resp[b].data     = bank_resp_data[b];
      // Premanager responses
      assign prebank_resp_payload[b].rdata.meta_id = manager_resp[b].meta_id;
      assign prebank_resp_payload[b].rdata.core_id = manager_resp_ini[b];
      assign prebank_resp_payload[b].tile_id       = manager_resp[b].tile_id;
      assign prebank_resp_ini_addr[b]              = manager_resp[b].local_id;
      assign prebank_resp_wide[b]                  = manager_resp[b].wide;
      assign prebank_resp_payload[b].rdata.amo     = manager_resp[b].amo;
      assign prebank_resp_payload[b].rdata.data    = manager_resp[b].data;
      assign prebank_resp_payload[b].burst.isburst = (RspGF > 1) ? manager_resp_burst[b].isburst : 1'b0;
      for (genvar j = 0; j < RspGF-1; j++) begin
        assign prebank_resp_payload[b].burst.gdata[j] = (RspGF > 1) ? manager_resp_burst[b].gdata[j] : '0;
      end
    end
  end else begin : gen_bypass_manager
    for (genvar b = 0; b < NumBanksPerTile; b++) begin : gen_bank_connections
      // request
      assign bank_req_be[b]                        = prebank_req_payload[b].be;
      assign bank_req_wen[b]                       = prebank_req_payload[b].wen;
      assign bank_req_amo[b]                       = prebank_req_payload[b].wdata.amo;
      assign bank_req_data[b]                      = prebank_req_payload[b].wdata.data;
      assign bank_req_tgt_addr[b]                  = prebank_req_payload[b].tgt_addr;
      assign bank_req_payload[b].meta_id           = prebank_req_payload[b].wdata.meta_id;
      assign bank_req_payload[b].core_id           = prebank_req_payload[b].wdata.core_id;
      assign bank_req_payload[b].tile_id           = prebank_req_payload[b].tile_id;
      assign bank_req_payload[b].ini_addr          = prebank_req_ini_addr[b];
      assign bank_req_payload[b].wide              = prebank_req_wide[b];
      assign bank_req_valid[b]                     = prebank_req_valid[b];
      assign prebank_req_ready[b]                  = bank_req_ready[b];
      // response
      assign prebank_resp_payload[b].rdata.amo     = '0;
      assign prebank_resp_payload[b].rdata.data    = bank_resp_data[b];
      assign prebank_resp_payload[b].rdata.meta_id = bank_resp_payload[b].meta_id;
      assign prebank_resp_payload[b].rdata.core_id = bank_resp_payload[b].core_id;
      assign prebank_resp_payload[b].tile_id       = bank_resp_payload[b].tile_id;
      assign prebank_resp_ini_addr[b]              = bank_resp_payload[b].ini_addr;
      assign prebank_resp_wide[b]                  = bank_resp_payload[b].wide;
      assign prebank_resp_valid[b]                 = bank_resp_valid[b];
      assign bank_resp_ready[b]                    = prebank_resp_ready[b];
    end
  end

  for (genvar b = 0; unsigned'(b) < NumBanksPerTile; b++) begin: gen_banks
    bank_metadata_t meta_out;
    logic req_valid;
    logic req_write;
    bank_addr_t req_addr;
    data_t req_wdata;
    data_t resp_rdata;
    strb_t req_be;
    tcdm_adapter #(
      .AddrWidth     (TCDMAddrMemWidth+ByteOffset),
      .BankAddrWidth (TCDMAddrMemWidth           ),
      .DataWidth     (DataWidth                  ),
      .metadata_t    (bank_metadata_t            ),
      .LrScEnable    (LrScEnable                 ),
      .RegisterAmo   (1'b0                       )
    ) i_tcdm_adapter (
      .clk_i       (clk_i                        ),
      .rst_ni      (rst_ni                       ),
      .in_valid_i  (bank_req_valid[b]            ),
      .in_ready_o  (bank_req_ready[b]            ),
      .in_address_i({bank_req_tgt_addr[b][idx_width(NumBanksPerTile) +: TCDMAddrMemWidth],{ByteOffset{1'b0}}}),
      .in_amo_i    (bank_req_amo[b]              ),
      .in_write_i  (bank_req_wen[b]              ),
      .in_wdata_i  (bank_req_data[b]             ),
      .in_meta_i   (bank_req_payload[b]          ),
      .in_be_i     (bank_req_be[b]               ),
      .in_valid_o  (bank_resp_valid[b]           ),
      .in_ready_i  (bank_resp_ready[b]           ),
      .in_rdata_o  (bank_resp_data[b]            ),
      .in_meta_o   (bank_resp_payload[b]         ),
      .out_req_o   (req_valid                    ),
      .out_add_o   (req_addr                     ),
      .out_write_o (req_write                    ),
      .out_wdata_o (req_wdata                    ),
      .out_be_o    (req_be                       ),
      .out_rdata_i (resp_rdata                   )
    );
    // Bank
    tc_sram #(
      .DataWidth(DataWidth          ),
      .NumWords (2**TCDMAddrMemWidth),
      .NumPorts (1                  )
    ) mem_bank (
      .clk_i  (clk_i     ),
      .rst_ni (rst_ni    ),
      .req_i  (req_valid ),
      .we_i   (req_write ),
      .addr_i (req_addr  ),
      .wdata_i(req_wdata ),
      .be_i   (req_be    ),
      .rdata_o(resp_rdata)
    );
  end

  /***************
   *  Registers  *
   ***************/

  // These are required to break dependencies between request and response, establishing a correct
  // valid/ready handshake.
  tcdm_master_req_t  [NumGroups+NumSubGroupsPerGroup-1-1:0] prereg_tcdm_master_req;
  logic              [NumGroups+NumSubGroupsPerGroup-1-1:0] prereg_tcdm_master_req_valid;
  logic              [NumGroups+NumSubGroupsPerGroup-1-1:0] prereg_tcdm_master_req_ready;
  tcdm_slave_req_t   [NumGroups+NumSubGroupsPerGroup-1-1:0] postreg_tcdm_slave_req;
  logic              [NumGroups+NumSubGroupsPerGroup-1-1:0] postreg_tcdm_slave_req_valid;
  logic              [NumGroups+NumSubGroupsPerGroup-1-1:0] postreg_tcdm_slave_req_ready;
  tcdm_slave_resp_t  [NumGroups+NumSubGroupsPerGroup-1-1:0] prereg_tcdm_slave_resp;
  tcdm_slave_resp_t  [NumGroups+NumSubGroupsPerGroup-1-1:0] xbar_slave_resp;
  logic              [NumGroups+NumSubGroupsPerGroup-1-1:0] xbar_slave_resp_valid;
  logic              [NumGroups+NumSubGroupsPerGroup-1-1:0] xbar_slave_resp_ready;
  logic              [NumGroups+NumSubGroupsPerGroup-1-1:0] prereg_tcdm_slave_resp_valid;
  logic              [NumGroups+NumSubGroupsPerGroup-1-1:0] prereg_tcdm_slave_resp_ready;
  tcdm_master_resp_t [NumGroups+NumSubGroupsPerGroup-1-1:0] postreg_tcdm_master_resp;
  logic              [NumGroups+NumSubGroupsPerGroup-1-1:0][idx_width(NumLocalPorts)-1:0] postreg_tcdm_master_resp_ini_sel;
  logic              [NumGroups+NumSubGroupsPerGroup-1-1:0] postreg_tcdm_master_resp_valid;
  logic              [NumGroups+NumSubGroupsPerGroup-1-1:0] postreg_tcdm_master_resp_ready;

  // Break paths between request and response with registers
  for (genvar h = 0; unsigned'(h) < NumGroups+NumSubGroupsPerGroup-1; h++) begin: gen_tcdm_registers
    spill_register #(
      .T(tcdm_master_req_t)
    ) i_tcdm_master_req_register (
      .clk_i  (clk_i                          ),
      .rst_ni (rst_ni                         ),
      .data_i (prereg_tcdm_master_req[h]      ),
      .valid_i(prereg_tcdm_master_req_valid[h]),
      .ready_o(prereg_tcdm_master_req_ready[h]),
      .data_o (tcdm_master_req_o[h]           ),
      .valid_o(tcdm_master_req_valid_o[h]     ),
      .ready_i(tcdm_master_req_ready_i[h]     )
    );

    fall_through_register #(
      .T(tcdm_master_resp_t)
    ) i_tcdm_master_resp_register (
      .clk_i     (clk_i                            ),
      .rst_ni    (rst_ni                           ),
      .clr_i     (1'b0                             ),
      .testmode_i(1'b0                             ),
      .data_i    (tcdm_master_resp_i[h]            ),
      .valid_i   (tcdm_master_resp_valid_i[h]      ),
      .ready_o   (tcdm_master_resp_ready_o[h]      ),
      .data_o    (postreg_tcdm_master_resp[h]      ),
      .valid_o   (postreg_tcdm_master_resp_valid[h]),
      .ready_i   (postreg_tcdm_master_resp_ready[h])
    );

    // Helper signal to drive the remote response interconnect
    assign postreg_tcdm_master_resp_ini_sel[h] = postreg_tcdm_master_resp[h].rdata.core_id[idx_width(NumLocalPorts)-1:0];

    fall_through_register #(
      .T(tcdm_slave_req_t)
    ) i_tcdm_slave_req_register (
      .clk_i     (clk_i                          ),
      .rst_ni    (rst_ni                         ),
      .clr_i     (1'b0                           ),
      .testmode_i(1'b0                           ),
      .data_i    (tcdm_slave_req_i[h]            ),
      .valid_i   (tcdm_slave_req_valid_i[h]      ),
      .ready_o   (tcdm_slave_req_ready_o[h]      ),
      .data_o    (postreg_tcdm_slave_req[h]      ),
      .valid_o   (postreg_tcdm_slave_req_valid[h]),
      .ready_i   (postreg_tcdm_slave_req_ready[h])
    );

    spill_register #(
      .T(tcdm_slave_resp_t)
    ) i_tcdm_slave_resp_register (
      .clk_i  (clk_i                          ),
      .rst_ni (rst_ni                         ),
      .data_i (prereg_tcdm_slave_resp[h]      ),
      .valid_i(prereg_tcdm_slave_resp_valid[h]),
      .ready_o(prereg_tcdm_slave_resp_ready[h]),
      .data_o (tcdm_slave_resp_o[h]           ),
      .valid_o(tcdm_slave_resp_valid_o[h]     ),
      .ready_i(tcdm_slave_resp_ready_i[h]     )
    );
  end: gen_tcdm_registers

  /***********************
   *   Remote Intercos   *
   ***********************/

  // With the store queue the engine's remote requests are the loads of lane 0 and the
  // queue's serialisers, one per direction; the other lanes carry nothing
  localparam bit          UseStoreQueue = UseBurst && (NumRMTiles > 0) && (StoreQueueDepth > 0);
  localparam int unsigned NumReqPorts   = UseStoreQueue ? NumCoresPerTile + 1 + NumRemoteDirs
                                                        : NumLocalPorts;

  tcdm_master_req_t  [NumReqPorts-1:0]   remote_req_interco;
  logic              [NumReqPorts-1:0]   remote_req_interco_valid;
  logic              [NumReqPorts-1:0]   remote_req_interco_ready;
  tcdm_master_resp_t [NumLocalPorts-1:0] remote_resp_interco;
  logic              [NumLocalPorts-1:0] remote_resp_interco_valid;
  logic              [NumLocalPorts-1:0] remote_resp_interco_ready;

  `ifdef TERAPOOL
    tile_remote_sel_t  [NumReqPorts-1:0] remote_req_interco_tgt_sel;
  `else
    group_id_t         [NumReqPorts-1:0] remote_req_interco_tgt_sel;
  `endif
  typedef logic [$bits(remote_req_interco_tgt_sel[0])-1:0] remote_sel_t;

  stream_xbar #(
    .NumInp   (NumReqPorts                     ),
    .NumOut   (NumGroups+NumSubGroupsPerGroup-1),
    .payload_t(tcdm_master_req_t               )
  ) i_remote_req_interco (
    .clk_i  (clk_i                       ),
    .rst_ni (rst_ni                      ),
    .flush_i(1'b0                        ),
    // External priority flag
    .rr_i   ('0                          ),
    // Master
    .data_i (remote_req_interco          ),
    .valid_i(remote_req_interco_valid    ),
    .ready_o(remote_req_interco_ready    ),
    .sel_i  (remote_req_interco_tgt_sel  ),
    // Slave
    .data_o (prereg_tcdm_master_req      ),
    .valid_o(prereg_tcdm_master_req_valid),
    .ready_i(prereg_tcdm_master_req_ready),
    .idx_o  (/* Unused */                )
  );

  stream_xbar #(
    .NumInp   (NumGroups+NumSubGroupsPerGroup-1),
    .NumOut   (NumLocalPorts                   ),
    .payload_t(tcdm_master_resp_t              )
  ) i_remote_resp_interco (
    .clk_i  (clk_i                           ),
    .rst_ni (rst_ni                          ),
    .flush_i(1'b0                            ),
    // External priority flag
    .rr_i   ('0                              ),
    // Master
    .data_i (postreg_tcdm_master_resp        ),
    .valid_i(postreg_tcdm_master_resp_valid  ),
    .ready_o(postreg_tcdm_master_resp_ready  ),
    .sel_i  (postreg_tcdm_master_resp_ini_sel),
    // Slave
    .data_o (remote_resp_interco             ),
    .valid_o(remote_resp_interco_valid       ),
    .ready_i(remote_resp_interco_ready       ),
    .idx_o  (/* Unused */                    )
  );

  /**********************
   *   Local Intercos   *
   **********************/

  logic             [NumLocalPorts-1:0] local_req_interco_valid;
  logic             [NumLocalPorts-1:0] local_req_interco_ready;
  tcdm_slave_req_t  [NumLocalPorts-1:0] local_req_interco_payload;
  logic             [NumLocalPorts-1:0] local_resp_interco_valid;
  logic             [NumLocalPorts-1:0] local_resp_interco_ready;
  tcdm_slave_resp_t [NumLocalPorts-1:0] local_resp_interco_payload;

  logic [NumLocalPorts+NumGroups+NumSubGroupsPerGroup-1-1:0][idx_width(NumBanksPerTile)-1:0] local_req_interco_tgt_sel;
  for (genvar j = 0; unsigned'(j) < NumLocalPorts; j++) begin: gen_local_req_interco_tgt_sel_local
    assign local_req_interco_tgt_sel[j]  = local_req_interco_payload[j].tgt_addr[idx_width(NumBanksPerTile)-1:0];
  end: gen_local_req_interco_tgt_sel_local
  for (genvar j = 0; unsigned'(j) < NumGroups+NumSubGroupsPerGroup-1; j++) begin: gen_local_req_interco_tgt_sel_remote
    assign local_req_interco_tgt_sel[j + NumLocalPorts]  = postreg_tcdm_slave_req[j].tgt_addr[idx_width(NumBanksPerTile)-1:0];
  end: gen_local_req_interco_tgt_sel_remote

  stream_xbar #(
    .NumInp   (NumLocalPorts+NumGroups+NumSubGroupsPerGroup-1),
    .NumOut   (NumBanksPerTile                               ),
    .payload_t(tcdm_slave_req_t                              )
  ) i_local_req_interco (
    .clk_i  (clk_i                                                  ),
    .rst_ni (rst_ni                                                 ),
    .flush_i(1'b0                                                   ),
    // External priority flag
    .rr_i   ('0                                                     ),
    // Master
    .data_i ({postreg_tcdm_slave_req, local_req_interco_payload}    ),
    .valid_i({postreg_tcdm_slave_req_valid, local_req_interco_valid}),
    .ready_o({postreg_tcdm_slave_req_ready, local_req_interco_ready}),
    .sel_i  (local_req_interco_tgt_sel                              ),
    // Slave
    .data_o (superbank_req_payload                                  ),
    .valid_o(superbank_req_valid                                    ),
    .ready_i(superbank_req_ready                                    ),
    .idx_o  (superbank_req_ini_addr                                 )
  );

  stream_xbar #(
    .NumInp   (NumBanksPerTile                               ),
    .NumOut   (NumLocalPorts+NumGroups+NumSubGroupsPerGroup-1),
    .payload_t(tcdm_slave_resp_t                             )
  ) i_local_resp_interco (
    .clk_i  (clk_i                                                   ),
    .rst_ni (rst_ni                                                  ),
    .flush_i(1'b0                                                    ),
    // External priority flag
    .rr_i   ('0                                                      ),
    // Master
    .data_i (superbank_resp_payload                                  ),
    .valid_i(superbank_resp_valid                                    ),
    .ready_o(superbank_resp_ready                                    ),
    .sel_i  (superbank_resp_ini_addr                                 ),
    // Slave
    .data_o ({xbar_slave_resp, local_resp_interco_payload}           ),
    .valid_o({xbar_slave_resp_valid, local_resp_interco_valid}       ),
    .ready_i({xbar_slave_resp_ready, local_resp_interco_ready}       ),
    .idx_o  (/* Unused */                                            )
  );

  // Per direction: the crossbar's output and the VOQs' outputs, round robin
  for (genvar h = 0; h < NumRemoteDirs; h++) begin : gen_dir_merge
    if (PortVoq) begin : gen_merge
      stream_arbiter #(
        .DATA_T (tcdm_slave_resp_t),
        .N_INP  (2                ),
        .ARBITER("rr"             )
      ) i_dir_merge (
        .clk_i      (clk_i                                        ),
        .rst_ni     (rst_ni                                       ),
        .inp_data_i ({voq_out[h], xbar_slave_resp[h]}             ),
        .inp_valid_i({voq_out_valid[h], xbar_slave_resp_valid[h]} ),
        .inp_ready_o({voq_out_ready[h], xbar_slave_resp_ready[h]} ),
        .oup_data_o (prereg_tcdm_slave_resp[h]                    ),
        .oup_valid_o(prereg_tcdm_slave_resp_valid[h]              ),
        .oup_ready_i(prereg_tcdm_slave_resp_ready[h]              )
      );
    end else begin : gen_no_merge
      assign prereg_tcdm_slave_resp[h]       = xbar_slave_resp[h];
      assign prereg_tcdm_slave_resp_valid[h] = xbar_slave_resp_valid[h];
      assign xbar_slave_resp_ready[h]        = prereg_tcdm_slave_resp_ready[h];
      assign voq_out_ready[h]                = 1'b0;
    end
  end

  /***********************
   *   Snitch TCDM Mux   *
   ***********************/

  // Address map
  typedef enum int unsigned {
    TCDM_EXTERNAL = 0, TCDM_LOCAL, SOC
  } addr_map_slave_t;

  address_map_t [2:0] mask_map;
  assign mask_map = '{
    // Lowest priority: send request through the SoC port
    '{slave_idx: SOC,
      mask     : '0,
      value    : '0
    },
    // Send request through the external TCDM port
    '{slave_idx: TCDM_EXTERNAL,
      mask     : TCDMMask,
      value    : TCDMBaseAddr
    },
    // Highest priority: send request through the local TCDM port
    '{slave_idx: TCDM_LOCAL,
      mask     : TCDMMask | ({idx_width(NumTiles){1'b1}} << (ByteOffset + $clog2(NumBanksPerTile))),
      value    : TCDMBaseAddr | (tile_id_i << (ByteOffset + $clog2(NumBanksPerTile)))
    }
  };

  // SoC requests
  dreq_t  [NumCoresPerTile-1:0] soc_data_q;
  logic   [NumCoresPerTile-1:0] soc_data_qvalid;
  logic   [NumCoresPerTile-1:0] soc_data_qready;
  dresp_t [NumCoresPerTile-1:0] soc_data_p;
  logic   [NumCoresPerTile-1:0] soc_data_pvalid;
  logic   [NumCoresPerTile-1:0] soc_data_pready;

  // SoC mux requests
  dreq_t  [NumCoresPerTile-1:0] soc_mux_q;
  logic   [NumCoresPerTile-1:0] soc_mux_qvalid;
  logic   [NumCoresPerTile-1:0] soc_mux_qready;
  dresp_t [NumCoresPerTile-1:0] soc_mux_p;
  logic   [NumCoresPerTile-1:0] soc_mux_pvalid;
  logic   [NumCoresPerTile-1:0] soc_mux_pready;

  for (genvar c = 0; c < NumCoresPerTile; c++) begin: gen_core_mux

    // Unsliced addresses
    addr_t local_req_presliced_tgt_addr;
    addr_t remote_req_presliced_tgt_addr;

    // Address slicer
    tcdm_addr_slicer i_tcdm_addr_slicer (
      .tile_id_i            (tile_id_i                            ),
      .local_req_tgt_addr_i (local_req_presliced_tgt_addr         ),
      .local_req_tgt_addr_o (local_req_interco_payload[c].tgt_addr),
      .remote_req_tgt_addr_i(remote_req_presliced_tgt_addr        ),
      .remote_req_tgt_addr_o(remote_req_interco[c].tgt_addr       ),
      .remote_req_tgt_sel_o (remote_req_interco_tgt_sel[c]        )
    );

    // We don't care about these
    assign local_req_interco_payload[c].wdata.core_id = '0;
    assign local_req_interco_payload[c].tile_id       = '0;
    assign soc_data_q[c].id                           = '0;
    // Constant value
    assign remote_req_interco[c].wdata.core_id = c[idx_width(RMMasterPorts+1)-1:0];
    // Requests from Snitch are not bursted
    assign local_req_interco_payload[c].burst.isburst = 1'b0;
    assign local_req_interco_payload[c].burst.blen    = '0;
    assign remote_req_interco[c].burst.isburst = 1'b0;
    assign remote_req_interco[c].burst.blen    = '0;

    // Scramble address before entering TCDM shim for sequential+interleaved memory map
    addr_t snitch_data_qaddr_scrambled;
    address_scrambler #(
      .AddrWidth         (AddrWidth        ),
      .ByteOffset        (ByteOffset       ),
      .NumTiles          (NumTiles         ),
      .NumBanksPerTile   (NumBanksPerTile  ),
      .Bypass            (0                ),
      .SeqMemSizePerTile (SeqMemSizePerTile)
    ) i_address_scrambler (
      .address_i (snitch_data_qaddr[c]       ),
      .address_o (snitch_data_qaddr_scrambled)
    );

    if (!TrafficGeneration) begin: gen_tcdm_shim
      tcdm_shim #(
        .AddrWidth           (AddrWidth                         ),
        .DataWidth           (DataWidth                         ),
        .MaxOutStandingTrans (snitch_pkg::NumIntOutstandingLoads),
        .NrTCDM              (2                                 ),
        .NrSoC               (1                                 ),
        .NumRules            (3                                 ),
        .req_t               (snitch_pkg::dreq_t                ),
        .resp_t              (snitch_pkg::dresp_t               )
      ) i_tcdm_shim (
        .clk_i              (clk_i                                                                              ),
        .rst_ni             (rst_ni                                                                             ),
        // to TCDM --> FF Connection to outside of tile
        .tcdm_req_valid_o   ({local_req_interco_valid[c],                  remote_req_interco_valid[c]}         ),
        .tcdm_req_tgt_addr_o({local_req_presliced_tgt_addr,                remote_req_presliced_tgt_addr}       ),
        .tcdm_req_wen_o     ({local_req_interco_payload[c].wen,            remote_req_interco[c].wen}           ),
        .tcdm_req_wdata_o   ({local_req_interco_payload[c].wdata.data,     remote_req_interco[c].wdata.data}    ),
        .tcdm_req_amo_o     ({local_req_interco_payload[c].wdata.amo,      remote_req_interco[c].wdata.amo}     ),
        .tcdm_req_id_o      ({local_req_interco_payload[c].wdata.meta_id,  remote_req_interco[c].wdata.meta_id} ),
        .tcdm_req_be_o      ({local_req_interco_payload[c].be,             remote_req_interco[c].be}            ),
        .tcdm_req_ready_i   ({local_req_interco_ready[c],                  remote_req_interco_ready[c]}         ),
        .tcdm_resp_valid_i  ({local_resp_interco_valid[c],                 remote_resp_interco_valid[c]}        ),
        .tcdm_resp_ready_o  ({local_resp_interco_ready[c],                 remote_resp_interco_ready[c]}        ),
        .tcdm_resp_rdata_i  ({local_resp_interco_payload[c].rdata.data,    remote_resp_interco[c].rdata.data}   ),
        .tcdm_resp_id_i     ({local_resp_interco_payload[c].rdata.meta_id, remote_resp_interco[c].rdata.meta_id}),
        // to SoC
        .soc_qaddr_o        (soc_data_q[c].addr                                                                 ),
        .soc_qwrite_o       (soc_data_q[c].write                                                                ),
        .soc_qamo_o         (soc_data_q[c].amo                                                                  ),
        .soc_qdata_o        (soc_data_q[c].data                                                                 ),
        .soc_qstrb_o        (soc_data_q[c].strb                                                                 ),
        .soc_qvalid_o       (soc_data_qvalid[c]                                                                 ),
        .soc_qready_i       (soc_data_qready[c]                                                                 ),
        .soc_pdata_i        (soc_data_p[c].data                                                                 ),
        .soc_perror_i       (soc_data_p[c].error                                                                ),
        .soc_pvalid_i       (soc_data_pvalid[c]                                                                 ),
        .soc_pready_o       (soc_data_pready[c]                                                                 ),
        // from core
        .data_qaddr_i       (snitch_data_qaddr_scrambled                                                        ),
        .data_qwrite_i      (snitch_data_qwrite[c]                                                              ),
        .data_qamo_i        (snitch_data_qamo[c]                                                                ),
        .data_qdata_i       (snitch_data_qdata[c]                                                               ),
        .data_qstrb_i       (snitch_data_qstrb[c]                                                               ),
        .data_qid_i         (snitch_data_qid[c]                                                                 ),
        .data_qvalid_i      (snitch_data_qvalid[c]                                                              ),
        .data_qready_o      (snitch_data_qready[c]                                                              ),
        .data_pdata_o       (snitch_data_pdata[c]                                                               ),
        .data_perror_o      (snitch_data_perror[c]                                                              ),
        .data_pid_o         (snitch_data_pid[c]                                                                 ),
        .data_pvalid_o      (snitch_data_pvalid[c]                                                              ),
        .data_pready_i      (snitch_data_pready[c]                                                              ),
        .address_map_i      (mask_map                                                                           )
      );
    end else begin: gen_traffic_generator
      traffic_generator #(
        .NumRules           (3                                 ),
        .TCDMBaseAddr       (TCDMBaseAddr                      ),
        .MaxOutStandingReads(snitch_pkg::NumIntOutstandingLoads)
      ) i_traffic_gen (
        .clk_i              (clk_i                                                                              ),
        .rst_ni             (rst_ni                                                                             ),
        .core_id_i          ({tile_id_i, c[idx_width(NumCoresPerTile)-1:0]}                                     ),
        // Address map
        .address_map_i      (mask_map                                                                           ),
        // To TCDM
        .tcdm_req_valid_o   ({local_req_interco_valid[c], remote_req_interco_valid[c]}                          ),
        .tcdm_req_tgt_addr_o({local_req_presliced_tgt_addr, remote_req_presliced_tgt_addr}                      ),
        .tcdm_req_wen_o     ({local_req_interco_payload[c].wen, remote_req_interco[c].wen}                      ),
        .tcdm_req_wdata_o   ({local_req_interco_payload[c].wdata.data, remote_req_interco[c].wdata.data}        ),
        .tcdm_req_amo_o     ({local_req_interco_payload[c].wdata.amo, remote_req_interco[c].wdata.amo}          ),
        .tcdm_req_id_o      ({local_req_interco_payload[c].wdata.meta_id, remote_req_interco[c].wdata.meta_id}  ),
        .tcdm_req_be_o      ({local_req_interco_payload[c].be, remote_req_interco[c].be}                        ),
        .tcdm_req_ready_i   ({local_req_interco_ready[c], remote_req_interco_ready[c]}                          ),
        .tcdm_resp_valid_i  ({local_resp_interco_valid[c], remote_resp_interco_valid[c]}                        ),
        .tcdm_resp_ready_o  ({local_resp_interco_ready[c], remote_resp_interco_ready[c]}                        ),
        .tcdm_resp_rdata_i  ({local_resp_interco_payload[c].rdata.data, remote_resp_interco[c].rdata.data}      ),
        .tcdm_resp_id_i     ({local_resp_interco_payload[c].rdata.meta_id, remote_resp_interco[c].rdata.meta_id})
      );

      // Tie unused signals
      assign soc_data_q[c].addr    = '0;
      assign soc_data_q[c].write   = '0;
      assign soc_data_q[c].amo     = '0;
      assign soc_data_q[c].data    = '0;
      assign soc_data_q[c].strb    = '0;
      assign soc_data_qvalid[c]    = '0;
      assign soc_data_pready[c]    = '0;
      assign snitch_data_qready[c] = '0;
      assign snitch_data_pdata[c]  = '0;
      assign snitch_data_perror[c] = '0;
      assign snitch_data_pid[c]    = '0;
      assign snitch_data_pvalid[c] = '0;
    end
  end

  /*********************
   *   Tensor Engine   *
   *********************/

  if (TensorEngineTile) begin: gen_tensor_engine

    // Interrupt
    logic [1:0] redmule_evt;
    // Peripheral control
    hwpe_ctrl_intf_periph redmule_rmcfg ( .clk( clk_i ) );
    // Memory interface
    rm_dreq_t  [RMMasterPorts-1:0] redmule_req, redmule_req_q, redmule_tcdm_req;
    logic      [RMMasterPorts-1:0] redmule_req_valid, redmule_req_qvalid, redmule_tcdm_req_valid;
    logic      [RMMasterPorts-1:0] redmule_req_ready, redmule_req_qready, redmule_tcdm_req_ready;
    rm_dresp_t [RMMasterPorts-1:0] redmule_resp, redmule_resp_q, redmule_tcdm_resp;
    logic      [RMMasterPorts-1:0] redmule_resp_valid, redmule_resp_qvalid, redmule_tcdm_resp_valid;
    logic      [RMMasterPorts-1:0] redmule_resp_ready, redmule_resp_qready, redmule_tcdm_resp_ready;
    logic      [RMMasterPorts-1:0] redmule_handshake_p;
    logic      [RMMasterPorts-1:0] redmule_handshake_q;

    localparam hci_size_parameter_t `HCI_SIZE_PARAM(tcdm) = '{
      DW:  RMDataWidth,
      AW:  AddrWidth,
      BW:  BeWidth,
      UW:  idx_width(RMOutstandingTransactions),
      IW:  idx_width(RMNumStreams),
      EW:  0,
      EHW: 0
    };

    hci_variablelatency_intf #(
      .DW (RMDataWidth),
      .UW (idx_width(RMOutstandingTransactions)),
      .IW (idx_width(RMNumStreams))
    ) tcdm (
      .clk ( clk_i )
    );

    if (TensorEngineType == REDMULE) begin : gen_redmule
      // TODO: This interface port is unused in this context, but it is still required as module input.
      // The interface connection should be removed upstream and inserted in a wrapper module.
      cv32e40x_if_xif core_xif ();

      redmule_top #(
        .N_CORES(1                                   ),
        .DW     (RMDataWidth                         ),
        .UW     (idx_width(RMOutstandingTransactions)),
        .X_EXT  (0                                   ),
        .`HCI_SIZE_PARAM(tcdm) (`HCI_SIZE_PARAM(tcdm))
      ) i_redmule_top (
        .clk_i              (clk_i                     ),
        .rst_ni             (rst_ni                    ),
        .test_mode_i        ('0                        ),
        .evt_o              (redmule_evt               ),
        .busy_o             (/*Unused*/                ),
        .tcdm               (tcdm                      ),
        .xif_issue_if_i     (core_xif.coproc_issue     ),
        .xif_result_if_o    (core_xif.coproc_result    ),
        .xif_compressed_if_i(core_xif.coproc_compressed),
        .xif_mem_if_o       (core_xif.coproc_mem       ),
        .periph             (redmule_rmcfg             )
      );
    end else if (TensorEngineType == OPOPE) begin : gen_opope
      opope_top #(
        .N_CORES               ( 1                                    ),
        .DW                    ( RMDataWidth                          ),
        .UW                    ( idx_width(RMOutstandingTransactions) ),
        .X_EXT                 ( 0                                    ),
        .`HCI_SIZE_PARAM(tcdm) ( `HCI_SIZE_PARAM(tcdm)                )
      ) i_opope_top (
        .clk_i              ( clk_i          ),
        .rst_ni             ( rst_ni         ),
        .test_mode_i        ( '0             ),
        .evt_o              ( redmule_evt    ),
        .busy_o             ( /*Unused*/     ),
        .tcdm               ( tcdm           ),
        .periph             ( redmule_rmcfg  )
      );
    end

    localparam int unsigned ZStreamId       = RMNumStreams - 1;

    // Store queue (voq_serializer): a wide store's bursts, on the lanes k * ReqGF, are
    // taken off the engine's port in one cycle
    localparam int unsigned NumStoreBursts = RMMasterPorts / ReqGF;
    tcdm_master_req_t [RMMasterPorts-1:0]  eng_req;
    remote_sel_t      [RMMasterPorts-1:0]  eng_sel;
    logic             [RMMasterPorts-1:0]  eng_valid, eng_ready, sq_take_port;
    logic             [NumStoreBursts-1:0] sq_burst_valid;
    tcdm_master_req_t [NumRemoteDirs-1:0]  sq_out_req;
    logic             [NumRemoteDirs-1:0]  sq_out_valid, sq_out_ready;
    logic                                  sq_ready, sq_empty;

    // O-POPE gets one response per wide store (lane 0), in cycles without a load response
    localparam bit OpopeStoreResp = (TensorEngineType == OPOPE) && opope_pkg::WaitStoreResp;
    rm_dresp_t [RMMasterPorts-1:0] tt_resp;
    logic      [RMMasterPorts-1:0] tt_resp_in_valid, tt_resp_valid;

    if (OpopeStoreResp) begin : gen_store_resp
      localparam int unsigned ZAckWidth = $clog2(opope_pkg::MaxStoresInFlight + 1);
      logic                 z_ack_received, z_ack_valid, z_ack_deliver;
      logic [ZAckWidth-1:0] z_pending_acks_cnt_d, z_pending_acks_cnt_q;
      `FF(z_pending_acks_cnt_q, z_pending_acks_cnt_d, '0, clk_i, rst_ni);

      // A wide store gets one response, on lane 0
      assign z_ack_received = redmule_tcdm_resp_valid[0] && (redmule_tcdm_resp[0].id[mempool_pkg::MetaIdWidth-1:
                              idx_width(RMOutstandingTransactions)] == ZStreamId);
      // Keep store responses out of the transactions table
      assign tt_resp_in_valid     = redmule_tcdm_resp_valid & ~RMMasterPorts'(z_ack_received);
      // Send a pending store response only in a cycle without a load response
      assign z_ack_valid          = !tt_resp_valid[0] && (z_pending_acks_cnt_q != '0);
      assign z_ack_deliver        = z_ack_valid && (&redmule_resp_qready);
      assign z_pending_acks_cnt_d = z_pending_acks_cnt_q - ZAckWidth'(z_ack_deliver) + ZAckWidth'(z_ack_received);

      // Z ack response for O-POPE carrying no data, only Z's id: O-POPE counts it as one answered store
      rm_dresp_t z_ack_resp;
      assign z_ack_resp          = '{id: meta_id_t'(ZStreamId << idx_width(RMOutstandingTransactions)), default: '0};
      assign redmule_resp_q      = z_ack_valid ? {RMMasterPorts{z_ack_resp}} : tt_resp;
      assign redmule_resp_qvalid = tt_resp_valid | {RMMasterPorts{z_ack_valid}};

      `ASSERT(ZAckOverflow, z_ack_received |-> (z_pending_acks_cnt_q != '1) || z_ack_deliver, clk_i, !rst_ni,
              "Store responses beyond O-POPE's stores in flight")
      `ASSERT_FINAL(ZAcksDelivered, (z_pending_acks_cnt_q == '0) && sq_empty,
                    "Store responses left undelivered")
    end else begin : gen_no_store_resp
      assign tt_resp_in_valid    = redmule_tcdm_resp_valid;
      assign redmule_resp_q      = tt_resp;
      assign redmule_resp_qvalid = tt_resp_valid;
    end

    // Wake up core on RedMulE's EOC
    assign wake_up = wake_up_q | {{(NumCoresPerTile-1){1'b0}},redmule_evt[0]};

    // RedMulE TCDM ports
    for(genvar p = 0; p < RMMasterPorts; p++) begin : gen_redmule_tcdm
      assign redmule_req[p].addr    = tcdm.req_add + p*4;
      assign redmule_req[p].write   = ~tcdm.req_wen;
      assign redmule_req[p].strb    = tcdm.req_be[(p+1)*4-1:p*4];
      assign redmule_req[p].data    = tcdm.req_data[(p+1)*DataWidth-1:p*DataWidth];
      assign redmule_req[p].amo     = '0;
      assign redmule_req[p].id[mempool_pkg::MetaIdWidth-1:idx_width(RMOutstandingTransactions)] = tcdm.req_id;
      assign redmule_req[p].id[idx_width(RMOutstandingTransactions)-1:0] = tcdm.req_user;
      assign tcdm.resp_data[(p+1)*DataWidth-1:p*DataWidth] = redmule_resp[p].data;

    end : gen_redmule_tcdm
    assign redmule_req_valid  = {RMMasterPorts{tcdm.req_valid}};
    assign tcdm.req_ready     = &(redmule_req_ready);
    assign tcdm.resp_valid    = &(redmule_resp_valid);
    assign redmule_resp_ready = {RMMasterPorts{tcdm.resp_ready}};
    assign tcdm.resp_id       = redmule_resp[0].id[mempool_pkg::MetaIdWidth-1:idx_width(RMOutstandingTransactions)];
    assign tcdm.resp_user     = redmule_resp[0].id[idx_width(RMOutstandingTransactions)-1:0];

    for (genvar p = 0; p < RMMasterPorts; p++) begin: gen_tensor_engine_regs
      stream_register #(
        .T(rm_dreq_t)
      ) i_redmule_req_register (
        .clk_i     ( clk_i                ),
        .rst_ni    ( rst_ni               ),
        .clr_i     ( 1'b0                 ),
        .testmode_i( 1'b0                 ),
        .valid_i   ( redmule_req_valid[p] ),
        .ready_o   ( redmule_req_ready[p] ),
        .data_i    ( redmule_req[p]       ),
        .valid_o   ( redmule_req_qvalid[p]),
        .ready_i   ( redmule_req_qready[p]),
        .data_o    ( redmule_req_q[p]     )
      );
      stream_register #(
        .T(rm_dresp_t)
      ) i_redmule_resp_register (
        .clk_i     (clk_i                 ),
        .rst_ni    (rst_ni                ),
        .clr_i     (1'b0                  ),
        .testmode_i(1'b0                  ),
        .valid_o   (redmule_resp_valid[p] ),
        .ready_i   (redmule_resp_ready[p] ),
        .data_o    (redmule_resp[p]       ),
        .valid_i   (redmule_resp_qvalid[p]),
        .ready_o   (redmule_resp_qready[p]),
        .data_i    (redmule_resp_q[p]     )
      );
    end: gen_tensor_engine_regs

    // Handshake separately on each request port
    assign redmule_handshake_p = &redmule_req_qready ? '0 : redmule_req_qready;
    `FF(redmule_handshake_q, redmule_handshake_p, '0, clk_i, rst_ni);

    // RedMulE TCDM request
    assign redmule_tcdm_req       = redmule_req_q;
    assign redmule_tcdm_req_valid = ~redmule_handshake_q & redmule_req_qvalid;
    assign redmule_req_qready     = redmule_handshake_q | (redmule_tcdm_req_valid & redmule_tcdm_req_ready);

    // RedMulE TCDM response handshake
    transactions_table #(
      .NumPorts       (RMMasterPorts                             ),
      .NumTransactions((RMNumStreams-1)*RMOutstandingTransactions),
      .resp_t         (rm_dresp_t                                )
    ) i_transactions_table (
      .clk_i         (clk_i                  ),
      .rst_ni        (rst_ni                 ),
      .resp_payload_i(redmule_tcdm_resp      ),
      .resp_valid_i  (tt_resp_in_valid       ),
      .resp_ready_o  (redmule_tcdm_resp_ready),
      .resp_payload_o(tt_resp                ),
      .resp_valid_o  (tt_resp_valid          ),
      .resp_ready_i  (redmule_resp_qready    )
    );

    /************************
     *   RedMule TCDM Mux   *
     ************************/

    addr_t [RMMasterPorts-1:0] redmule_addr_scrambled;
    // Burst requests/responses
    tcdm_payload_t [RMMasterPorts-1:0] remote_req_preburst_payload, remote_req_postburst_payload;
    logic          [RMMasterPorts-1:0] remote_req_preburst_wen, remote_req_postburst_we;
    strb_t         [RMMasterPorts-1:0] remote_req_preburst_be, remote_req_postburst_be;
    addr_t         [RMMasterPorts-1:0] remote_req_preburst_addr, remote_req_postburst_addr;
    logic          [RMMasterPorts-1:0] remote_req_preburst_valid, remote_req_postburst_valid;
    logic          [RMMasterPorts-1:0] remote_req_preburst_ready, remote_req_postburst_ready;
    burst_t        [RMMasterPorts-1:0] remote_req_postburst_burst;
    //
    tcdm_payload_t [RMMasterPorts-1:0] remote_resp_preburst_payload, remote_resp_postburst_payload;
    logic          [RMMasterPorts-1:0] remote_resp_preburst_valid, remote_resp_preburst_ready;
    burst_gresp_t  [RMMasterPorts-1:0] remote_resp_postburst_burst;

    for (genvar p = 0; p < RMMasterPorts; p++) begin: gen_redmule_mux

      localparam int unsigned c = p + NumCoresPerTile;

      addr_t local_req_presliced_tgt_addr;

      // Address slicer
      tcdm_addr_slicer i_tcdm_addr_slicer (
        .tile_id_i            (tile_id_i                            ),
        .local_req_tgt_addr_i (local_req_presliced_tgt_addr         ),
        .local_req_tgt_addr_o (local_req_interco_payload[c].tgt_addr),
        .remote_req_tgt_addr_i(remote_req_postburst_addr[p]         ),
        .remote_req_tgt_addr_o(eng_req[p].tgt_addr                  ),
        .remote_req_tgt_sel_o (eng_sel[p]                           )
      );

      // We don't care about these
      assign local_req_interco_payload[c].tile_id       = '0;
      assign local_req_interco_payload[c].wdata.core_id = c[idx_width(NumLocalPorts)-1:0];
      assign remote_req_preburst_payload[p].core_id     = c[idx_width(NumLocalPorts)-1:0];
      // Local requests are not bursted
      assign local_req_interco_payload[c].burst.isburst = 1'b0;
      assign local_req_interco_payload[c].burst.blen    = '0;
      // Remote request post burst; a wide store's bursts go into the store queue instead
      assign eng_req[p].wdata                 = remote_req_postburst_payload[p];
      assign eng_req[p].wen                   = remote_req_postburst_we[p];
      assign eng_req[p].be                    = remote_req_postburst_be[p];
      assign eng_req[p].burst                 = remote_req_postburst_burst[p];
      assign eng_valid[p]                     = remote_req_postburst_valid[p] && !sq_take_port[p];
      assign remote_req_postburst_ready[p]    = sq_take_port[p] ? sq_ready : eng_ready[p];
      // Remote response post burst
      assign remote_resp_postburst_payload[p] = remote_resp_interco[c].rdata;
      assign remote_resp_postburst_burst[p]   = remote_resp_interco[c].burst;
      assign redmule_tcdm_resp[p].write       = 1'b0;

      // Scramble address before entering TCDM shim for sequential+interleaved memory map
      address_scrambler #(
        .AddrWidth         (AddrWidth        ),
        .ByteOffset        (ByteOffset       ),
        .NumTiles          (NumTiles         ),
        .NumBanksPerTile   (NumBanksPerTile  ),
        .Bypass            (0                ),
        .SeqMemSizePerTile (SeqMemSizePerTile)
      ) i_address_scrambler (
        .address_i (redmule_tcdm_req[p].addr ),
        .address_o (redmule_addr_scrambled[p])
      );

      tcdm_shim #(
        .AddrWidth           (AddrWidth                         ),
        .DataWidth           (DataWidth                         ),
        .MaxOutStandingTrans (snitch_pkg::NumIntOutstandingLoads),
        .NrTCDM              (2                                 ),
        .NrSoC               (1                                 ),
        .NumRules            (3                                 ),
        .req_t               (rm_dreq_t                         ),
        .resp_t              (rm_dresp_t                        )
      ) i_tcdm_shim (
        .clk_i              (clk_i                                                                                 ),
        .rst_ni             (rst_ni                                                                                ),
        // to TCDM --> FF Connection to outside of tile
        .tcdm_req_valid_o   ({local_req_interco_valid[c],                  remote_req_preburst_valid[p]}           ),
        .tcdm_req_tgt_addr_o({local_req_presliced_tgt_addr,                remote_req_preburst_addr[p]}            ),
        .tcdm_req_wen_o     ({local_req_interco_payload[c].wen,            remote_req_preburst_wen[p]}             ),
        .tcdm_req_wdata_o   ({local_req_interco_payload[c].wdata.data,     remote_req_preburst_payload[p].data}    ),
        .tcdm_req_amo_o     ({local_req_interco_payload[c].wdata.amo,      remote_req_preburst_payload[p].amo}     ),
        .tcdm_req_id_o      ({local_req_interco_payload[c].wdata.meta_id,  remote_req_preburst_payload[p].meta_id} ),
        .tcdm_req_be_o      ({local_req_interco_payload[c].be,             remote_req_preburst_be[p]}              ),
        .tcdm_req_ready_i   ({local_req_interco_ready[c],                  remote_req_preburst_ready[p]}           ),
        .tcdm_resp_valid_i  ({local_resp_interco_valid[c],                 remote_resp_preburst_valid[p]}          ),
        .tcdm_resp_ready_o  ({local_resp_interco_ready[c],                 remote_resp_preburst_ready[p]}          ),
        .tcdm_resp_rdata_i  ({local_resp_interco_payload[c].rdata.data,    remote_resp_preburst_payload[p].data}   ),
        .tcdm_resp_id_i     ({local_resp_interco_payload[c].rdata.meta_id, remote_resp_preburst_payload[p].meta_id}),
        // to SoC
        .soc_qaddr_o        ( /* Unused */                                                                         ),
        .soc_qwrite_o       ( /* Unused */                                                                         ),
        .soc_qamo_o         ( /* Unused */                                                                         ),
        .soc_qdata_o        ( /* Unused */                                                                         ),
        .soc_qstrb_o        ( /* Unused */                                                                         ),
        .soc_qvalid_o       ( /* Unused */                                                                         ),
        .soc_qready_i       ( '0                                                                                   ),
        .soc_pdata_i        ( '0                                                                                   ),
        .soc_perror_i       ( '0                                                                                   ),
        .soc_pvalid_i       ( '0                                                                                   ),
        .soc_pready_o       ( /* Unused */                                                                         ),
        // from core
        .data_qaddr_i       (redmule_addr_scrambled[p]                                                             ),
        .data_qwrite_i      (redmule_tcdm_req[p].write                                                             ),
        .data_qamo_i        (redmule_tcdm_req[p].amo                                                               ),
        .data_qdata_i       (redmule_tcdm_req[p].data                                                              ),
        .data_qstrb_i       (redmule_tcdm_req[p].strb                                                              ),
        .data_qid_i         (redmule_tcdm_req[p].id                                                                ),
        .data_qvalid_i      (redmule_tcdm_req_valid[p]                                                             ),
        .data_qready_o      (redmule_tcdm_req_ready[p]                                                             ),
        .data_pdata_o       (redmule_tcdm_resp[p].data                                                             ),
        .data_perror_o      (redmule_tcdm_resp[p].error                                                            ),
        .data_pid_o         (redmule_tcdm_resp[p].id                                                               ),
        .data_pvalid_o      (redmule_tcdm_resp_valid[p]                                                            ),
        .data_pready_i      (redmule_tcdm_resp_ready[p]                                                            ),
        .address_map_i      (mask_map                                                                              )
      );
    end

    /************************
     *   Burst remote req   *
     ************************/
    if (UseBurst) begin: gen_burst_grouper
      burst_req_grouper #(
        .NumIn        (RMMasterPorts                          ),
        .NumOut       (NumBanksPerTile                        ),
        .AddrWidth    (AddrWidth                              ),
        .DataWidth    ($bits(tcdm_payload_t)                  ),
        .BeWidth      (DataWidth/8                            ),
        .AddrMemWidth (idx_width(NumBanksPerTile) + ByteOffset),
        .ReqGF        (ReqGF                                  ),
        .RspGF        (RspGF                                  ),
        .ByteOffWidth (ByteOffset                             ),
        // With the store queue its serialisers send the burst of word 0 last
        .WriteFirstLast(!UseStoreQueue)
      ) i_burst_req_grouper (
        .clk_i,
        .rst_ni,
        .req_ini_addr_i (/* Unused */                                             ),
        .req_tgt_addr_i (remote_req_preburst_addr                                 ),
        .req_wdata_i    (remote_req_preburst_payload                              ),
        .req_wen_i      (remote_req_preburst_wen                                  ),
        .req_be_i       (remote_req_preburst_be                                   ),
        .req_valid_i    (remote_req_preburst_valid                                ),
        .req_ready_o    (remote_req_preburst_ready                                ),
        .req_ini_addr_o (/* Unused */                                             ),
        .req_tgt_addr_o (remote_req_postburst_addr                                ),
        .req_wdata_o    (remote_req_postburst_payload                             ),
        .req_wen_o      (remote_req_postburst_we                                  ),
        .req_be_o       (remote_req_postburst_be                                  ),
        .req_burst_o    (remote_req_postburst_burst                               ),
        .req_valid_o    (remote_req_postburst_valid                               ),
        .req_ready_i    (remote_req_postburst_ready                               ),
        // Response out
        .resp_ini_addr_o( /* Unused */                                            ),
        .resp_rdata_o   (remote_resp_preburst_payload                             ),
        .resp_valid_o   (remote_resp_preburst_valid                               ),
        .resp_ready_i   (remote_resp_preburst_ready                               ),
        // Response in
        .resp_ini_addr_i( /* Unused */                                            ),
        .resp_rdata_i   (remote_resp_postburst_payload                            ),
        .resp_burst_i   (remote_resp_postburst_burst                              ),
        .resp_valid_i   (remote_resp_interco_valid[NumCoresPerTile+:RMMasterPorts]),
        .resp_ready_o   (remote_resp_interco_ready[NumCoresPerTile+:RMMasterPorts])
      );
    end else begin: gen_ubursted_req
      assign remote_req_postburst_addr    = remote_req_preburst_addr;
      assign remote_req_postburst_payload = remote_req_preburst_payload;
      assign remote_req_postburst_we      = remote_req_preburst_wen;
      assign remote_req_postburst_be      = remote_req_preburst_be;
      assign remote_req_postburst_burst   = '0;
      assign remote_req_postburst_valid   = remote_req_preburst_valid;
      assign remote_req_preburst_ready    = remote_req_postburst_ready;
      assign remote_resp_preburst_payload = remote_resp_postburst_payload;
      assign remote_resp_preburst_valid   = remote_resp_interco_valid[NumCoresPerTile+:RMMasterPorts];
      assign remote_resp_interco_ready[NumCoresPerTile+:RMMasterPorts] = remote_resp_preburst_ready;
    end

    /*****************
     *  Store queue  *
     *****************/
    for (genvar p = 0; p < RMMasterPorts; p++) begin : gen_sq_take
      if (UseStoreQueue && ((p % ReqGF) == 0)) begin : gen_lead
        assign sq_burst_valid[p / ReqGF] = remote_req_postburst_valid[p] &&
                                           remote_req_postburst_we[p] &&
                                           remote_req_postburst_burst[p].isburst;
        assign sq_take_port[p]           = sq_burst_valid[p / ReqGF];
      end else begin : gen_other
        assign sq_take_port[p] = 1'b0;
      end
    end

    if (UseStoreQueue) begin : gen_store_queue
      tcdm_master_req_t [NumStoreBursts-1:0] sq_req;
      for (genvar k = 0; k < NumStoreBursts; k++) begin : gen_sq_req
        assign sq_req[k] = eng_req[k * ReqGF];
      end
      logic [idx_width(NumRemoteDirs)-1:0] sq_dir;
      assign sq_dir = eng_sel[0][idx_width(NumRemoteDirs)-1:0];
      // The store queue on the generic serializer: the burst of word 0 last
      voq_serializer #(
        .NumEntries   (StoreQueueDepth       ),
        .NumBeats     (NumStoreBursts        ),
        .NumOut       (NumRemoteDirs         ),
        .LastBeat     (0                     ),
        .beat_t       (tcdm_master_req_t     ),
        .PrefetchEmpty(StoreQueuePfe != 0    )
      ) i_store_queue (
        .clk_i,
        .rst_ni,
        .in_data_i  (sq_req         ),
        .in_meta_i  ('0             ),
        .in_out_i   (sq_dir         ),
        .in_valid_i (&sq_burst_valid),
        .in_ready_o (sq_ready       ),
        .out_space_o(/* unused */   ),
        .out_data_o (sq_out_req     ),
        .out_meta_o (/* unused */   ),
        .out_beat_o (/* unused */   ),
        .out_last_o (/* unused */   ),
        .out_valid_o(sq_out_valid   ),
        .out_ready_i(sq_out_ready   ),
        .rsv_valid_i('0             ),
        .rsv_out_i  ('0             ),
        .rsv_ready_o(/* unused */   ),
        .idle_o     (sq_empty       )
      );
      // A store's bursts are offered together, towards one direction
      `ASSERT(store_bursts_together, (|sq_burst_valid) |-> (&sq_burst_valid), clk_i, !rst_ni,
              "The bursts of a wide store are not offered to the store queue together")
      for (genvar k = 1; k < NumStoreBursts; k++) begin : gen_sq_dir_check
        `ASSERT(store_bursts_one_dir, (&sq_burst_valid) |-> (eng_sel[k * ReqGF] == eng_sel[0]),
                clk_i, !rst_ni,
                "The bursts of a wide store go to different directions")
      end
    end else begin : gen_no_store_queue
      assign sq_ready     = 1'b0;
      assign sq_empty     = 1'b1;
      assign sq_out_req   = '0;
      assign sq_out_valid = '0;
    end

    // The engine's inputs of the request crossbar: with the store queue, lane 0 (the loads)
    // and the serialisers; the other lanes carry nothing (a wide store is taken by the queue)
    if (UseStoreQueue) begin : gen_eng_lanes_queue
      assign remote_req_interco[NumCoresPerTile]         = eng_req[0];
      assign remote_req_interco_tgt_sel[NumCoresPerTile] = eng_sel[0];
      assign remote_req_interco_valid[NumCoresPerTile]   = eng_valid[0];
      assign eng_ready[0] = remote_req_interco_ready[NumCoresPerTile];
      for (genvar d = 0; d < NumRemoteDirs; d++) begin : gen_serialiser_lane
        localparam int unsigned c = NumCoresPerTile + 1 + d;
        assign remote_req_interco[c]         = sq_out_req[d];
        assign remote_req_interco_tgt_sel[c] = remote_sel_t'(d);
        assign remote_req_interco_valid[c]   = sq_out_valid[d];
        assign sq_out_ready[d]               = remote_req_interco_ready[c];
      end
      for (genvar p = 1; p < RMMasterPorts; p++) begin : gen_idle_lane
        assign eng_ready[p] = 1'b0;
        `ASSERT(lane_without_input, !eng_valid[p], clk_i, !rst_ni,
                "Engine request on a lane that has no request crossbar input")
      end
    end else begin : gen_eng_lanes
      for (genvar p = 0; p < RMMasterPorts; p++) begin : gen_lane
        localparam int unsigned c = p + NumCoresPerTile;
        assign remote_req_interco[c]         = eng_req[p];
        assign remote_req_interco_tgt_sel[c] = eng_sel[p];
        assign remote_req_interco_valid[c]   = eng_valid[p];
        assign eng_ready[p]                  = remote_req_interco_ready[c];
      end
    end

    /****************************
     *   RedMulE config demux   *
     ****************************/

    // Snitch to RedMulE configuration requests
    dreq_t  snitch_rmcfg_q;
    logic   snitch_rmcfg_qvalid;
    logic   snitch_rmcfg_qready;
    dresp_t snitch_rmcfg_p;
    logic   snitch_rmcfg_pvalid;
    logic   snitch_rmcfg_pready;

    // Address map
    typedef enum int unsigned {
      REDMULE = 0, SOC
    } addr_map_cfg_t;

    address_map_t [1:0] redmule_cfg_mask_map;

    assign redmule_cfg_mask_map = '{
      // Lowest priority: send request through the SoC port
      '{slave_idx: SOC,
        mask     : '0,
        value    : '0
      },
      // Send request to RedMule configuration registers
      '{slave_idx: REDMULE,
        mask     : RMMask,
        value    : RMBaseAddr
      }
    };

    // Demux according to address peripheral requests to RedMule/SoC
    snitch_addr_demux #(
      .NrOutput     (2        ),
      .AddressWidth (DataWidth),
      .NumRules     (2        ),
      .req_t        (dreq_t   ),
      .resp_t       (dresp_t  )
    ) i_snitch_addr_demux (
      .clk_i         (clk_i                                   ),
      .rst_ni        (rst_ni                                  ),
      .req_addr_i    (soc_data_q[0].addr                      ),
      .req_payload_i (soc_data_q[0]                           ),
      .req_valid_i   (soc_data_qvalid[0]                      ),
      .req_ready_o   (soc_data_qready[0]                      ),
      .resp_payload_o(soc_data_p[0]                           ),
      .resp_valid_o  (soc_data_pvalid[0]                      ),
      .resp_ready_i  (soc_data_pready[0]                      ),
      .req_payload_o ({soc_mux_q[0],      snitch_rmcfg_q}     ),
      .req_valid_o   ({soc_mux_qvalid[0], snitch_rmcfg_qvalid}),
      .req_ready_i   ({soc_mux_qready[0], snitch_rmcfg_qready}),
      .resp_payload_i({soc_mux_p[0],      snitch_rmcfg_p}     ),
      .resp_valid_i  ({soc_mux_pvalid[0], snitch_rmcfg_pvalid}),
      .resp_ready_o  ({soc_mux_pready[0], snitch_rmcfg_pready}),
      .address_map_i (redmule_cfg_mask_map                    )
    );
    // RedMulE configuration register writes
    always_ff @(posedge clk_i or negedge rst_ni) begin : redmule_cfg_reg
      if (!rst_ni) begin
        redmule_rmcfg.req   <= 1'b0;
        redmule_rmcfg.add   <= '0;
        redmule_rmcfg.wen   <= 1'b1;
        redmule_rmcfg.be    <= '0;
        redmule_rmcfg.data  <= '0;
        redmule_rmcfg.id    <= '0;
        snitch_rmcfg_qready <= 1'b0;
        snitch_rmcfg_p.data <= '0;
        snitch_rmcfg_pvalid <= 1'b0;
      end else begin
        redmule_rmcfg.req   <= snitch_rmcfg_qvalid;
        redmule_rmcfg.add   <= snitch_rmcfg_q.addr;
        redmule_rmcfg.wen   <= ~snitch_rmcfg_q.write;
        redmule_rmcfg.be    <= snitch_rmcfg_q.strb;
        redmule_rmcfg.data  <= snitch_rmcfg_q.data;
        redmule_rmcfg.id    <= snitch_rmcfg_q.id;
        snitch_rmcfg_qready <= redmule_rmcfg.gnt;
        snitch_rmcfg_p.data <= redmule_rmcfg.r_data;
        snitch_rmcfg_pvalid <= redmule_rmcfg.r_valid;
      end
    end

    // Bypass the mux for all the other cores
    for (genvar c = 1; c < NumCoresPerTile; c++) begin: gen_bypass_redmule_cfg
      assign soc_mux_q[c]       = soc_data_q[c];
      assign soc_mux_qvalid[c]  = soc_data_qvalid[c];
      assign soc_data_qready[c] = soc_mux_qready[c];
      assign soc_data_p[c]      = soc_mux_p[c];
      assign soc_data_pvalid[c] = soc_mux_pvalid[c];
      assign soc_mux_pready[c]  = soc_data_pready[c];
    end: gen_bypass_redmule_cfg

  end else begin: gen_bypass_redmule
    assign wake_up         = wake_up_q;
    assign soc_mux_q       = soc_data_q;
    assign soc_mux_qvalid  = soc_data_qvalid;
    assign soc_data_qready = soc_mux_qready;
    assign soc_data_p      = soc_mux_p;
    assign soc_data_pvalid = soc_mux_pvalid;
    assign soc_mux_pready  = soc_data_pready;
  end

  /****************
   *   AXI Plug   *
   ****************/

  `REQRSP_TYPEDEF_ALL(soc, snitch_pkg::addr_t, snitch_pkg::data_t, snitch_pkg::strb_t)

  // Pack the cores' soc_req/rsp into a reqrsp bus
  soc_req_t [NumCoresPerTile-1:0] snitch_to_soc_req;
  soc_rsp_t [NumCoresPerTile-1:0] snitch_to_soc_rsp;
  soc_req_t mux_to_soc_req;
  soc_rsp_t mux_to_soc_rsp;
  // AXI core request
  axi_core_req_t  axi_cores_req_d, axi_cores_req_q;
  axi_core_resp_t axi_cores_resp_d, axi_cores_resp_q;
  axi_cache_req_t  axi_cores_wide_req;
  axi_cache_resp_t axi_cores_wide_resp;

  for (genvar c = 0; c < NumCoresPerTile; c++) begin: gen_core_soc_reqrsp
    assign snitch_to_soc_req[c].q.addr  = soc_mux_q[c].addr;
    assign snitch_to_soc_req[c].q.write = soc_mux_q[c].write;
    assign snitch_to_soc_req[c].q.amo   = reqrsp_pkg::amo_op_e'(soc_mux_q[c].amo);
    assign snitch_to_soc_req[c].q.data  = soc_mux_q[c].data;
    assign snitch_to_soc_req[c].q.strb  = soc_mux_q[c].strb;
    assign snitch_to_soc_req[c].q.size  = 3'b010; // AXI-style size: 2^x bytes
    assign snitch_to_soc_req[c].q_valid = soc_mux_qvalid[c];
    assign soc_mux_qready[c]            = snitch_to_soc_rsp[c].q_ready;
    assign soc_mux_p[c].data            = snitch_to_soc_rsp[c].p.data;
    assign soc_mux_p[c].error           = snitch_to_soc_rsp[c].p.error;
    assign soc_mux_p[c].id              = '0; // Don't care
    assign soc_mux_p[c].write           = '0; // Don't care
    assign soc_mux_pvalid[c]            = snitch_to_soc_rsp[c].p_valid;
    assign snitch_to_soc_req[c].p_ready = soc_mux_pready[c];
  end

  if (NumCoresPerTile > 1) begin: gen_axi_mux
    reqrsp_mux #(
      .NrPorts     (NumCoresPerTile),
      .AddrWidth   (AddrWidth      ),
      .DataWidth   (DataWidth      ),
      .req_t       (soc_req_t      ),
      .rsp_t       (soc_rsp_t      ),
      .RespDepth   (NumCoresPerTile),
      .RegisterReq ('0             )
    ) i_reqrsp_mux_snitch_soc (
      .clk_i     (clk_i            ),
      .rst_ni    (rst_ni           ),
      .slv_req_i (snitch_to_soc_req),
      .slv_rsp_o (snitch_to_soc_rsp),
      .mst_req_o (mux_to_soc_req   ),
      .mst_rsp_i (mux_to_soc_rsp   )
    );
  end else begin: gen_bypass_axi_mux
    assign mux_to_soc_req = snitch_to_soc_req[0];
    assign snitch_to_soc_rsp[0] = mux_to_soc_rsp;
  end

  reqrsp_to_axi #(
    .MaxTrans     (mempool_pkg::NumCoresPerTile),
    .DataWidth    (DataWidth                   ),
    .reqrsp_req_t (soc_req_t                   ),
    .reqrsp_rsp_t (soc_rsp_t                   ),
    .axi_req_t    (axi_core_req_t              ),
    .axi_rsp_t    (axi_core_resp_t             )
  ) i_reqrsp_snitch_to_axi (
    .clk_i        (clk_i           ),
    .rst_ni       (rst_ni          ),
    .reqrsp_req_i (mux_to_soc_req  ),
    .reqrsp_rsp_o (mux_to_soc_rsp  ),
    .axi_req_o    (axi_cores_req_d ),
    .axi_rsp_i    (axi_cores_resp_q)
  );

  axi_cut #(
    .aw_chan_t (axi_core_aw_t  ),
    .w_chan_t  (axi_core_w_t   ),
    .b_chan_t  (axi_core_b_t   ),
    .ar_chan_t (axi_core_ar_t  ),
    .r_chan_t  (axi_core_r_t   ),
    .axi_req_t (axi_core_req_t ),
    .axi_resp_t(axi_core_resp_t)
  ) axi_core_slice (
    .clk_i     (clk_i           ),
    .rst_ni    (rst_ni          ),
    .slv_req_i (axi_cores_req_d ),
    .slv_resp_o(axi_cores_resp_q),
    .mst_req_o (axi_cores_req_q ),
    .mst_resp_i(axi_cores_resp_d)
  );

  axi_dw_converter #(
    .AxiMaxReads         (NumCoresPerTile ),
    .AxiSlvPortDataWidth (DataWidth       ),
    .AxiMstPortDataWidth (AxiDataWidth    ),
    .AxiAddrWidth        (AddrWidth       ),
    .AxiIdWidth          (AxiCoreIdWidth  ),
    .aw_chan_t           (axi_core_aw_t   ),
    .mst_w_chan_t        (axi_cache_w_t   ),
    .slv_w_chan_t        (axi_core_w_t    ),
    .b_chan_t            (axi_core_b_t    ),
    .ar_chan_t           (axi_core_ar_t   ),
    .mst_r_chan_t        (axi_cache_r_t   ),
    .slv_r_chan_t        (axi_core_r_t    ),
    .axi_mst_req_t       (axi_cache_req_t ),
    .axi_mst_resp_t      (axi_cache_resp_t),
    .axi_slv_req_t       (axi_core_req_t  ),
    .axi_slv_resp_t      (axi_core_resp_t )
  ) i_axi_dw_converter_cores (
    .clk_i      (clk_i              ),
    .rst_ni     (rst_ni             ),
    .slv_req_i  (axi_cores_req_q    ),
    .slv_resp_o (axi_cores_resp_d   ),
    .mst_req_o  (axi_cores_wide_req ),
    .mst_resp_i (axi_cores_wide_resp)
  );

  axi_mux #(
    .SlvAxiIDWidth (AxiCoreIdWidth  ),
    .slv_aw_chan_t (axi_cache_aw_t  ),
    .mst_aw_chan_t (axi_tile_aw_t   ),
    .w_chan_t      (axi_cache_w_t   ),
    .slv_b_chan_t  (axi_cache_b_t   ),
    .mst_b_chan_t  (axi_tile_b_t    ),
    .slv_ar_chan_t (axi_cache_ar_t  ),
    .mst_ar_chan_t (axi_tile_ar_t   ),
    .slv_r_chan_t  (axi_cache_r_t   ),
    .mst_r_chan_t  (axi_tile_r_t    ),
    .slv_req_t     (axi_cache_req_t ),
    .slv_resp_t    (axi_cache_resp_t),
    .mst_req_t     (axi_tile_req_t  ),
    .mst_resp_t    (axi_tile_resp_t ),
    .NoSlvPorts    (1+NumCaches     ),
    .MaxWTrans     (NumCoresPerTile ),
    .FallThrough   (1               )
  ) i_axi_mux (
    .clk_i      (clk_i                                  ),
    .rst_ni     (rst_ni                                 ),
    .test_i     (1'b0                                   ),
    .slv_reqs_i ({axi_cores_wide_req, axi_cache_req_q}  ),
    .slv_resps_o({axi_cores_wide_resp, axi_cache_resp_d}),
    .mst_req_o  (axi_mst_req_o                          ),
    .mst_resp_i (axi_mst_resp_i                         )
  );

  /******************
   *   Assertions   *
   ******************/

  // Check invariants.
  if (BootAddr[1:0] != 2'b00)
    $fatal(1, "[mempool_tile] Boot address should be aligned in a 4-byte boundary.");

  if (NumCoresPerTile != 2**$clog2(NumCoresPerTile))
    $fatal(1, "[mempool_tile] The number of cores per tile must be a power of two.");

  if (NumCores != unsigned'(2**$clog2(NumCores)))
    $fatal(1, "[mempool_tile] The number of cores must be a power of two.");

  if (NumBanksPerTile < 1)
    $fatal(1, "[mempool_tile] The number of banks per tile must be larger than one");

  if (NumCaches != 1)
    $error("NumCaches > 1 is not supported!");

  if (DataWidth > AxiDataWidth)
    $error("AxiDataWidth needs to be larger than DataWidth!");

endmodule : mempool_tile
