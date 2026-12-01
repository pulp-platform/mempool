#!/bin/bash
# Copyright 2020 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51

# Generate the opcodes for the Snitch system.
set -e
ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)

# Run riscv_opcodes from the submodule sources: an installed copy (pip install
# of the submodule) is not updated together with the submodule and would
# silently generate an outdated instruction set.
# The CSR files are read with Path.iterdir(), whose order depends on the
# filesystem: sort it so that the generated files are reproducible.
riscv_opcodes() {
  PYTHONPATH=$ROOT/toolchain/riscv-opcodes/src python3 -c '
import pathlib, runpy, sys
_iterdir = pathlib.Path.iterdir
pathlib.Path.iterdir = lambda self: iter(sorted(_iterdir(self)))
sys.argv[0] = "riscv_opcodes"
runpy.run_module("riscv_opcodes", run_name="__main__", alter_sys=True)
' "$@"
}

OPCODES=($(cat "$(dirname "${BASH_SOURCE[0]}")/opcodes.txt"))

# Run riscv_opcodes in a scratch directory, with git pointing at the
# riscv-opcodes repository: the generated header is stamped with its commit
export GIT_DIR=$(git -C $ROOT/toolchain/riscv-opcodes rev-parse --absolute-git-dir)
WORK_DIR=$(mktemp -d)
trap 'rm -rf $WORK_DIR' EXIT
cd $WORK_DIR

INSTR_SV=$ROOT/hardware/deps/snitch/src/riscv_instr.sv

cat > $INSTR_SV <<- EOM
// Copyright 2023 ETH Zurich and University of Bologna.
// Solderpad Hardware License, Version 0.51, see LICENSE for details.
// SPDX-License-Identifier: SHL-0.51

EOM
echo -e "// verilog_lint: waive-start parameter-name-style" >> $INSTR_SV
riscv_opcodes -sverilog --warn-overlap ${OPCODES[@]}
# Dump riscv_opcodes output to the instruction file
cat inst.sverilog >> $INSTR_SV
# Delete riscv_opcodes artifacts
rm inst.sverilog instr_dict.json
echo -e "// verilog_lint: waive-stop parameter-name-style" >> $INSTR_SV


ENCODING_H=$ROOT/software/runtime/encoding.h

cat > $ENCODING_H <<- EOM
// Copyright 2023 ETH Zurich and University of Bologna.
// Solderpad Hardware License, Version 0.51, see LICENSE for details.
// SPDX-License-Identifier: SHL-0.51

#define DEFAULT_RSTVEC     0x00001000
#define CLINT_BASE         0x02000000
#define CLINT_SIZE         0x000c0000
#define EXT_IO_BASE        0x40000000
#define DRAM_BASE          0x80000000

EOM
riscv_opcodes -c --warn-overlap ${OPCODES[@]}
# Dump riscv_opcodes output to the instruction file
cat encoding.out.h >> $ENCODING_H
# Delete riscv_opcodes artifacts
rm encoding.out.h instr_dict.json
