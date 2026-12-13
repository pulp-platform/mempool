# Copyright 2021 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51

# Author: Matheus Cavalcante, ETH Zurich
#         Samuel Riedel, ETH Zurich
#         Marco Bertuletti, ETH Zurich

SHELL = /usr/bin/env bash
ROOT_DIR := $(patsubst %/,%, $(dir $(abspath $(lastword $(MAKEFILE_LIST)))))
MEMPOOL_DIR := $(shell git rev-parse --show-toplevel 2>/dev/null || echo $$MEMPOOL_DIR)
INSTALL_DIR := $(abspath $(ROOT_DIR)/../install)
TOOLCHAIN_DIR := $(abspath $(ROOT_DIR)/../toolchain)

# Include configuration
config_mk = $(abspath $(ROOT_DIR)/../config/config.mk)
include $(config_mk)

# Top level module to compile
top_level       ?= mempool_tb

# QuestaSim
questa_version  ?= 2022.3-bt
questa_cmd      ?= questa-$(questa_version)
questa_args     ?=
QUESTASIM_HOME  ?= /usr/pack/questa-$(questa_version)/questasim
# Check if the specified QuestaSim version exists
ifeq (, $(shell which $(questa_cmd)))
  # Spaces are needed for indentation here!
  $(warning "Specified QuestaSim version ($(questa_cmd)) not found in PATH $(PATH)")
  questa_cmd =
endif

# VCS Version
vcs_version     ?= 2020.12-bt
vcs_cmd         ?= vcs-$(vcs_version)
VCS_HOME        ?= /usr/pack/vcs-$(vcs_version)/vcs
# Verilator
verilator       ?= $(INSTALL_DIR)/verilator/bin/verilator
verilator_build ?= $(ROOT_DIR)/verilator_build
verilator_files ?= $(verilator_build)/files
verilator_top   ?= mempool_tb_verilator
# Bender (fetch hardware dependencies and generate compilation scripts)
bender          ?= $(INSTALL_DIR)/bender/bender
# Python (generate bootrom, control registers, traces, etc.)
python          ?= python3
# Build path
buildpath       ?= build
# Result path
resultpath      ?= results
result_dir      := $(if $(strip $(result_dir)),$(result_dir),$(resultpath)/$(shell date +"%Y%m%d_%H%M%S_$(app)_$$(git rev-parse --short HEAD)"))
# Traces
snitch_trace    ?= 1
trace           := $(patsubst $(buildpath)/%.dasm,$(buildpath)/%.trace,$(wildcard $(buildpath)/*.dasm))
tracepath       ?= $(buildpath)/traces
traceresult     ?= $(tracepath)/results.csv

# Path to DRAMsys
dramsys_resouces_path ?= $(MEMPOOL_DIR)/hardware/deps/dram_rtl_sim/dramsys_lib/DRAMSys/configs
dramsys_lib_path ?= $(MEMPOOL_DIR)/hardware/deps/dram_rtl_sim/dramsys_lib/DRAMSys/build/lib
questa_args += +DRAMSYS_RES=$(dramsys_resouces_path)
questa_args += -sv_lib $(dramsys_lib_path)/libsystemc -sv_lib $(dramsys_lib_path)/libDRAMSys_Simulator

# Path to the binaries
app_path ?= $(abspath $(ROOT_DIR)/../software/bin)
ifdef app
  preload := "$(app_path)/$(app)"
  ifeq ("$(shell test -f $(preload))","")
    # The file doesn't exist, let's search for the app in the bin folder
    # since we might just be missing the hierarchy
    search_app := $(shell find $(app_path) -type f -path "*$(app)")
    num_matches := $(words $(search_app))
    ifeq ($(num_matches),0)
      $(error "App ($(app)) not found in bin dir $(app_path)")
    else ifeq ($(num_matches),1)
      preload := "$(search_app)"
      $(warning "Running application $(preload)")
    else
      $(error "Multiple apps ($(app)) found in bin dir $(app_path): $(search_app)")
    endif
  endif
endif
# QuestaSim args
library     ?= work
dpi_library ?= work-dpi
questa_args += $(if $(preload),+PRELOAD=$(preload),)
questa_args += -sv_lib $(dpi_library)/mempool_dpi
questa_args += -work $(library)
questa_args += -suppress vsim-3009 -suppress vsim-12070

# VCS args
vcs_args    += $(if $(preload),+PRELOAD=$(preload),)

# Questasim vlog args
vlog_args   += -suppress vlog-2583
vlog_args   += -suppress vlog-13314
vlog_args   +=-suppress vlog-13233
vlog_args   += -work $(library)

# VCS vlogan args
vlogan_args += -assert svaext
vlogan_args += +v2k
vlogan_args += -override_timescale=1ns/1ps -kdb

# Configuration name
vlog_defs   += -D$(config)
ifneq ($(num_sub_groups_per_group),1)
	vlog_defs += -DTERAPOOL
endif
# Cluster configurations
vlog_defs   += -DNUM_CORES=$(num_cores)
vlog_defs   += -DNUM_CORES_PER_TILE=$(num_cores_per_tile)
vlog_defs   += -DNUM_DIVSQRT_PER_TILE=$(num_divsqrt_per_tile)
vlog_defs   += -DNUM_GROUPS=$(num_groups)
vlog_defs   += -DBANKING_FACTOR=$(banking_factor)
vlog_defs   += -DL2_BASE=32\'d$(l2_base)
vlog_defs   += -DL2_SIZE=32\'d$(l2_size)
vlog_defs   += -DL2_BANKS=$(l2_banks)
vlog_defs   += -DL1_BANK_SIZE=$(l1_bank_size)
vlog_defs   += -DBOOT_ADDR=32\'d$(boot_addr)
# Snitch ISA
vlog_defs   += -DXPULPIMG=$(xpulpimg)
vlog_defs   += -DZFINX=$(zfinx)
vlog_defs   += -DZQUARTERINX=$(zquarterinx)
vlog_defs   += -DXDIVSQRT=$(xDivSqrt)
vlog_defs   += -DSNITCH_TRACE=$(snitch_trace)
# RedMulE
vlog_defs   += -DNUM_REDMULE_TILES=$(num_redmule_tiles)
vlog_defs   += -DUSE_BURST=$(tcdm_burst)
# Burst managers per tile, each on a slice of the tile's banks
burst_manager_split ?= 1
vlog_defs   += -DBURST_MANAGER_SPLIT=$(burst_manager_split)
# Entries of each burst manager's FIFO (0: one per bank)
burst_fifo_depth ?= 0
vlog_defs   += -DBURST_FIFO_DEPTH=$(burst_fifo_depth)
# Store queue of a tensor engine's tile (0: no queue)
store_queue_depth ?= 0
vlog_defs   += -DSTORE_QUEUE_DEPTH=$(store_queue_depth)
store_queue_pfe ?= 0
vlog_defs   += -DSTORE_QUEUE_PFE=$(store_queue_pfe)
# Response VOQ of a tile (0: off, 1: on)
burst_port_voq ?= 0
vlog_defs   += -DBURST_PORT_VOQ=$(burst_port_voq)
burst_port_voq_entries ?= 8
vlog_defs   += -DBURST_PORT_VOQ_ENTRIES=$(burst_port_voq_entries)
burst_port_voq_cap ?= 10
vlog_defs   += -DBURST_PORT_VOQ_CAP=$(burst_port_voq_cap)
burst_port_voq_pfe ?= 0
vlog_defs   += -DBURST_PORT_VOQ_PFE=$(burst_port_voq_pfe)
ifneq ($(num_redmule_tiles), 0)
vlog_defs   += -DARRAY_HEIGHT=$(redmule_height)
vlog_defs   += -DARRAY_WIDTH=$(redmule_width)
vlog_defs   += -DPIPE_REGS=$(redmule_regs)
vlog_defs   += -DROB_DEPTH=$(rob_depth)
vlog_defs   += -DFIFO_BUFFER_DEPTH=$(opope_fifo_depth)
# O-POPE's store FIFO holds one output tile:
# ARRAY_WIDTH * X_REGBUFFER_DEPTH * W_REGBUFFER_DEPTH / 2 memory words
opope_store_fifo_depth ?= $(shell echo $$(( $(redmule_width) * $(or $(opope_regb_x_depth),2) * $(or $(opope_regb_w_depth),2) / 2 )))
vlog_defs   += -DSTORE_FIFO_DEPTH=$(opope_store_fifo_depth)
vlog_defs   += -DX_REGBUFFER_DEPTH=$(opope_regb_x_depth)
vlog_defs   += -DW_REGBUFFER_DEPTH=$(opope_regb_w_depth)
# O-POPE waits for its store responses (the tile answers each store once)
vlog_defs   += -DOPOPE_WAIT_STORE_RESP=1
# O-POPE jobs queued and run back to back (1: no chaining)
opope_chain_depth ?= 3
vlog_defs   += -DOPOPE_CHAIN_DEPTH=$(opope_chain_depth)
ifdef tensor_engine
	vlog_defs += -DTENSOR_ENGINE_TYPE=$(shell echo $(tensor_engine) | tr a-z A-Z)
endif
endif
ifneq ($(tcdm_burst), 0)
ifeq ($(strip $(tensor_engine)),opope)
vlog_defs   += -DBURSTLEN=$(redmule_height)
else
vlog_defs   += -DBURSTLEN=$(shell echo $$(( $(redmule_height)*($(redmule_regs)+1) )) | awk '{print int($$1 / 2)}')
endif
vlog_defs   += -DGROUP_REQ=$(burst_greq)
vlog_defs   += -DGROUP_RSP=$(burst_grsp)
endif
# AXI & DMA
vlog_defs   += -DAXI_DATA_WIDTH=$(axi_data_width)
vlog_defs   += -DRO_LINE_WIDTH=$(ro_line_width)
vlog_defs   += -DDMAS_PER_GROUP=$(dmas_per_group)
vlog_defs   += -DAXI_HIER_RADIX=$(axi_hier_radix)
vlog_defs   += -DAXI_MASTERS_PER_GROUP=$(axi_masters_per_group)
# Systolic configurations
vlog_defs   += -DSEQ_MEM_SIZE=$(seq_mem_size)
vlog_defs   += -DXQUEUE_SIZE=$(xqueue_size)
# TeraPool configurations
vlog_defs   += -DNUM_SUB_GROUPS_PER_GROUP=$(num_sub_groups_per_group)
vlog_defs   += -DREMOTE_GROUP_LATENCY_CYCLES=$(remote_group_latency_cycles)
# DRAMsys co-simulation
vlog_defs   += -D${l2_sim_type}
vlog_defs   += -DDRAM_AXI_WIDTH_INTERLEAVED=${dram_axi_width_interleaved}

# Verilator CPP defines
cpp_defs    += -DL2_BASE=$(l2_base)
cpp_defs    += -DL2_SIZE=$(l2_size)
cpp_defs    += -DL2_BANKS=$(l2_banks)
cpp_defs    += -DAXI_DATA_WIDTH=$(axi_data_width)

# Enable Traffic Generator
# The Traffic Generator replaces the cores and generates random traffic to the memory system.
# It is useful for testing the memory latency under random traffic patterns.
ifdef tg
	tg_ncycles ?= 10000
	verilator_args := --term-after-cycles=$(tg_ncycles)

	vlog_defs += -DTRAFFIC_GEN=1
	cpp_defs  += -DTRAFFIC_GEN=1
	cpp_defs  += -DTG_REQ_PROB=$(tg_reqprob)
	cpp_defs  += -DTG_SEQ_PROB=$(tg_seqprob)
	cpp_defs  += -DTG_NCYCLES=$(tg_ncycles)
	cpp_defs  += -DNUM_CORES=$(num_cores)
else
	tg := 0
	verilator_args := --meminit=ram,$(preload)
endif

# DPI source files
dpi     := $(patsubst tb/dpi/%.cpp,$(buildpath)/$(dpi_library)/%.o,$(wildcard tb/dpi/*.cpp))
dpi_vcs := $(patsubst tb/dpi/%.cpp,$(buildpath)/$(dpi_library)/%_vcs.o,$(wildcard tb/dpi/*.cpp))

.DEFAULT_GOAL := compile

# Build path
$(buildpath):
	mkdir -p $(buildpath)

# Bender
$(bender):
	make -C $(MEMPOOL_DIR) bender

################
# Modelsim     #
################

# Library
.PHONY: lib
lib: $(buildpath) $(buildpath)/$(library)
$(buildpath)/$(library):
	cd $(buildpath) && $(questa_cmd) vlib $(library) && chmod +w modelsim.ini; $(questa_cmd) vmap $(library) $(library)

# Compilation
.PHONY: compile
compile: dpi lib $(buildpath) $(buildpath)/compile.tcl update-opcodes
$(buildpath)/compile.tcl: $(bender) $(config_mk) Makefile $(MEMPOOL_DIR)/Bender.yml $(shell find {src,tb,deps} -type f)
	$(bender) script vsim --vlog-arg="$(vlog_args)" $(vlog_defs) -t rtl -t mempool_vsim > $(buildpath)/compile.tcl
	echo "exit" >> $(buildpath)/compile.tcl
	cd $(buildpath) && $(questa_cmd) vsim -work $(library) -c -do compile.tcl

# Simulation
.PHONY: sim
sim: clean-dasm compile
	cd $(buildpath) && \
	$(questa_cmd) vsim -voptargs=+acc $(questa_args) $(library).$(top_level) -do "set config ${config}" -do ../scripts/questa/run.tcl
	./scripts/return_status.sh $(buildpath)/transcript

.PHONY: simc
simc: clean-dasm compile
	cd $(buildpath) && \
	$(questa_cmd) vsim -c $(questa_args) $(library).$(top_level) -do "run -a"
	./scripts/return_status.sh $(buildpath)/transcript

# DPIs
.PHONY: dpi
dpi: $(buildpath)/$(dpi_library)/mempool_dpi.so

$(buildpath)/$(dpi_library)/%.o: tb/dpi/%.cpp
	mkdir -p $(buildpath)/$(dpi_library)
	$(CXX) -shared -fPIC -std=c++11 -Bsymbolic -c $< -I$(QUESTASIM_HOME)/include -o $@

$(buildpath)/$(dpi_library)/mempool_dpi.so: $(dpi)
	mkdir -p $(buildpath)/$(dpi_library)
	$(CXX) -shared -m64 -o $(buildpath)/$(dpi_library)/mempool_dpi.so $^

################
# VCS          #
################

# Elaboration
.PHONY: elabvcs
elabvcs: dpivcs $(buildpath) $(buildpath)/compilevcs.sh update-opcodes
$(buildpath)/compilevcs.sh: $(bender) $(config_mk) Makefile $(MEMPOOL_DIR)/Bender.yml $(shell find {src,tb,deps} -type f)
	$(bender) script vcs --vlogan-bin="$(vcs_cmd) vlogan" --vlog-arg="$(vlogan_args)" $(vlog_defs) -t rtl -t mempool_vsim > $(buildpath)/compilevcs.sh
	echo "exit" >> $(buildpath)/compilevcs.sh
	# Call VCS
	cd $(buildpath) && \
	chmod +x compilevcs.sh && \
	./compilevcs.sh

# Compilation
.PHONY: compile_vcs_simv compile_vcs_simvopt
compile_vcs_simv: elabvcs $(buildpath)/mempool_simv
$(buildpath)/mempool_simv: $(buildpath)/compilevcs.sh $(buildpath)/$(dpi_library)/mempool_vcs_dpi.so
	cd $(buildpath) && \
	$(vcs_cmd) vcs -full64 $(top_level) -cc $(CC) -cpp $(CXX) -ld $(CXX) $(dpi_library)/mempool_vcs_dpi.so -debug_access=r -kdb -assert disable_cover -o mempool_simv

compile_vcs_simvopt: elabvcs $(buildpath)/mempool_simvopt
$(buildpath)/mempool_simvopt: $(buildpath)/compilevcs.sh $(buildpath)/$(dpi_library)/mempool_vcs_dpi.so
	cd $(buildpath) && \
	$(vcs_cmd) vcs -full64 $(top_level) -cc $(CC) -cpp $(CXX) -ld $(CXX) $(dpi_library)/mempool_vcs_dpi.so -assert disable_cover -o mempool_simvopt

# Simulation
simvcs: compile_vcs_simv
	cd $(buildpath) && \
	./mempool_simv $(vcs_args) -ucli -do ../scripts/vcs/run.tcl -gui

simcvcs: compile_vcs_simvopt
	cd $(buildpath) && \
	./mempool_simvopt $(vcs_args)

# DPIs
.PHONY: dpivcs
dpivcs: $(buildpath)/$(dpi_library)/mempool_vcs_dpi.so

$(buildpath)/$(dpi_library)/%_vcs.o: tb/dpi/%.cpp
	mkdir -p $(buildpath)/$(dpi_library)
	$(CXX) -shared -fPIC -std=c++11 -Bsymbolic -c $< -I$(VCS_HOME)/include -o $@

$(buildpath)/$(dpi_library)/mempool_vcs_dpi.so: $(dpi_vcs)
	mkdir -p $(buildpath)/$(dpi_library)
	$(CXX) -shared -m64 -o $(buildpath)/$(dpi_library)/mempool_vcs_dpi.so $^

################
# Verilator    #
################

VERILATOR_SRC   := $(ROOT_DIR)/tb/verilator
VERILATOR_LIBS  := $(shell find $(VERILATOR_SRC) -name "*.cc" -print | sort)
VERILATOR_INCS  := $(shell find $(VERILATOR_SRC) -name "cpp" -print | sort)
VERILATOR_EXE   := $(verilator_build)/V$(verilator_top)
VERILATOR_MK    := $(VERILATOR_EXE).mk
VERILATOR_WAIVE := $(shell find $(VERILATOR_SRC) -name "*.vlt" -print | sort)
VERILATOR_CONF  := $(VERILATOR_SRC)/verilator.flags

VERILATOR_FLAGS += -CFLAGS "-DTOPLEVEL_NAME=$(verilator_top)"
VERILATOR_FLAGS += --Mdir $(verilator_build)
VERILATOR_FLAGS += -f $(verilator_files)
VERILATOR_FLAGS += -f $(VERILATOR_CONF)
VERILATOR_FLAGS += $(VERILATOR_WAIVE)
# Disable noisy Verilator lints
VERILATOR_FLAGS += -Wno-DECLFILENAME
VERILATOR_FLAGS += -Wno-PINCONNECTEMPTY
VERILATOR_FLAGS += -Wno-IMPORTSTAR
VERILATOR_FLAGS += -Wno-EOFNEWLINE
# VERILATOR_FLAGS += --trace --trace-fst --trace-structs --trace-params --trace-max-array 1024
# VERILATOR_FLAGS += --debug

# We need to link the verilated model against LLVM's libc++.
# Define CLANG_PATH to be the path of your Clang installation.
# At IIS, check .gitlab/.gitlab-ci.yml for an example CLANG_PATH.

ifneq (${CLANG_PATH},)
  VERILATOR_FLAGS += -CFLAGS "-nostdinc++ -isystem $(CLANG_PATH)/include/c++/v1"
  VERILATOR_FLAGS += -LDFLAGS "-L $(CLANG_PATH)/lib -Wl,-rpath,$(CLANG_PATH)/lib -lc++ -nostdlib++"
  VERILATOR_FLAGS += -CFLAGS "-Wno-unknown-warning-option"
  # The injected `-nostdlib++` flag is clang-specific; ensure we build/link the
  # generated model with clang++ when CLANG_PATH is used.
  CLANG_CC  := $(CLANG_PATH)/bin/clang
  CLANG_CXX := $(CLANG_PATH)/bin/clang++
else
  CLANG_CC  ?= clang
  CLANG_CXX ?= clang++
endif

$(VERILATOR_MK): $(VERILATOR_CONF) $(VERILATOR_WAIVE) $(MEMPOOL_DIR)/Bender.yml $(shell find {src,tb,deps} -type f) $(bender) $(config_mk) Makefile
	rm -rf $(verilator_build); mkdir -p $(verilator_build)
	# Overwrite Bootaddress to L2 base while we don't have a DPI to write a wake-up
	$(eval boot_addr=$(l2_base))
	# Create Bender script of all RTL files
	$(bender) script verilator $(vlog_defs) -t rtl -t mempool_verilator -DCOMMON_CELLS_ASSERTS_OFF > $(verilator_files)
	# Append the verilator library files
	@echo '' >> $(verilator_files)
	# Append the verilator library files: Includes
	@echo $(addprefix +incdir+,$(VERILATOR_INCS)) | tr ' ' '\n' >> $(verilator_files)
	for i in $(VERILATOR_INCS); do echo "-CFLAGS -I$${i}" >> $(verilator_files); done
	# Append the CPP defines
	@echo "-CFLAGS \"$(cpp_defs)\"" >> $(verilator_files)
	# Append the verilator library files: source files
	@echo $(VERILATOR_LIBS) | tr ' ' '\n'  >> $(verilator_files)
	# Create Verilator Makefile
	$(verilator) $(VERILATOR_FLAGS) --top-module $(verilator_top)

$(VERILATOR_EXE): $(VERILATOR_MK) $(shell find $(VERILATOR_SRC) -type f) Makefile
	$(MAKE) -j4 -C $(verilator_build) -f $< CC="$(CLANG_CC)" CXX="$(CLANG_CXX)" LINK="$(CLANG_CXX)"

verilate: $(VERILATOR_EXE) $(buildpath) Makefile
	cd $(buildpath) && $(VERILATOR_EXE) $(verilator_args) | tee transcript
	# Avoid capturing the return status when running the load-throughput analysis
	if [ $(tg) -ne 1 ]; then ./scripts/return_status.sh $(buildpath)/transcript; fi

#############
# Lint      #
#############

.PHONY: lint spyglass/tmp/files

SNPS_SG ?= spyglass-2022.06
lint: spyglass/tmp/files spyglass/sdc/func.sdc spyglass/scripts/run_lint.tcl
	cd spyglass; $(SNPS_SG) sg_shell -tcl scripts/run_lint.tcl

spyglass/tmp/files: $(bender)
	mkdir -p spyglass/tmp
	$(bender) script verilator $(vlog_defs) -t rtl -t mempool_verilator > spyglass/tmp/files

################
# Tracing      #
################

# Give configuration in env
trace_env += NUM_CORES=$(num_cores)
trace_env += SEQ_MEM_SIZE=$(seq_mem_size)

trace: pre_trace $(trace) post_trace

pre_trace:
	rm -rf $(tracepath)

post_trace:
	mkdir -p "$(result_dir)"
	cp $(buildpath)/transcript "$(result_dir)/" | true
	cp $(traceresult) "$(result_dir)"
	cp $(trace) "$(result_dir)"
	$(python) $(ROOT_DIR)/scripts/gen_avg.py --folder "$(result_dir)" | tee $(result_dir)/avg.txt

$(buildpath)/%.trace: $(buildpath)/%.dasm
	mkdir -p $(tracepath)
	$(INSTALL_DIR)/riscv-isa-sim/bin/spike-dasm < $< > $(tracepath)/$*
	$(trace_env) $(python) $(ROOT_DIR)/scripts/gen_trace.py -p --csv $(traceresult) $(tracepath)/$* > $@

tracevis:
	$(MEMPOOL_DIR)/scripts/tracevis.py $(preload) $(buildpath)/*.trace -o $(buildpath)/tracevis.json

############################
# Unit tests simulation    #
############################

TESTS_DIR := $(abspath $(ROOT_DIR)/../software/riscv-tests/isa)
include $(TESTS_DIR)/snitch_isa.mk

test_result_dir_vsim := $(resultpath)/test_result_vsim
test_result_dir_verilate := $(resultpath)/test_result_verilate

tests_vsim := $(addsuffix .out,$(addprefix $(test_result_dir_vsim)/,$(rtl_mempool_tests)))
tests_verilate := $(addsuffix .out,$(addprefix $(test_result_dir_verilate)/,$(rtl_mempool_tests)))

simc_test: clean-dasm compile $(buildpath) $(tests_vsim)
verilate_test: clean-dasm $(VERILATOR_EXE) $(buildpath) $(tests_verilate)

$(tests_vsim): $(test_result_dir_vsim)/%.out : $(app_path)/%
	mkdir -p $(test_result_dir_vsim)
	cd $(buildpath) && \
	$(questa_cmd) vsim -c $(questa_args) +PRELOAD=$< $(library).$(top_level) -do "run -a"
	./scripts/return_status.sh $(buildpath)/transcript > $@

$(tests_verilate): $(test_result_dir_verilate)/%.out : $(app_path)/%
	mkdir -p $(test_result_dir_verilate)
	cd $(buildpath) && $(VERILATOR_EXE) --meminit=ram,$< | tee transcript
	./scripts/return_status.sh $(buildpath)/transcript > $@

################
# Helper       #
################

# Bootrom
src/bootrom.sv: $(MEMPOOL_DIR)/software/runtime/bootrom.img $(config_mk) Makefile
	$(python) ./scripts/generate_bootrom.py --sv --output src/bootrom --datawidth $(axi_data_width) $<

$(MEMPOOL_DIR)/software/runtime/bootrom.img:
	make -C $(MEMPOOL_DIR)/software runtime/bootrom.img

# Control Register
CONTROL_REG_DIR := src/control_registers
$(CONTROL_REG_DIR)/control_registers_reg_top.sv: $(CONTROL_REG_DIR)/control_registers.hjson
	make -C $(CONTROL_REG_DIR) all

# Clean targets
.PHONY: clean clean-dasm clean-trace update-opcodes

update-opcodes:
	make -C $(MEMPOOL_DIR) update-opcodes

clean:
	@rm -rf $(buildpath)
	@rm -rf $(verilator_build)

clean-dasm:
	rm -rf $(buildpath)/*.dasm

clean-trace:
	rm -rf $(buildpath)/*.trace
