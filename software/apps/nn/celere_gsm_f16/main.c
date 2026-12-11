// Copyright 2026 ETH Zurich and University of Bologna.
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Author: Mahdi Abdollahpour, University of Bologna

#include <stdint.h>

#include "builtins_v2.h"
#include "dma.h"
#include "printf.h"
#include "runtime.h"
#include "synchronization.h"

// The kernels rely on banking factor 8 for locality (e.g. tensorpool).
#if BANKING_FACTOR == 8

#include "data_celere_gsm_f16.h"

#include "baremetal/mempool_celere_gsm_f16.h"
#include "baremetal/mempool_checks.h"

static __fp16 s1[gsm_N1] __attribute__((aligned(64), section(".l1")));
static __fp16 a1[gsm_N1] __attribute__((aligned(64), section(".l1")));
static __fp16 s2[gsm_N2] __attribute__((aligned(64), section(".l1")));
static __fp16 a2[gsm_N2] __attribute__((aligned(64), section(".l1")));

// OP table 1.9a
static const gsm_args_t call1 = {
    .s = s1,
    .a = a1,
    .n_pairs = gsm_PAIRS,
    .n_rows = gsm_QR1,
    .n_keys = gsm_KP,
    .n_span = gsm_SPANS,
    .n_probe = gsm_NWIN,
    .win = gsm_WIN,
};
// OP table 2.9a
static const gsm_args_t call2 = {
    .s = s2,
    .a = a2,
    .n_pairs = gsm_PAIRS,
    .n_rows = gsm_QR2,
    .n_keys = gsm_KP,
    .n_span = gsm_SPANS,
    .n_probe = 0u,
    .win = gsm_WIN,
};

// keep the kernel warm for the second run
static __attribute__((noinline)) void gsm_call(uint32_t call, uint32_t core_id,
                                               uint32_t num_cores) {
  if (call == 1u) {
    celere_gsm_f16(&call1, core_id, num_cores);
  } else {
    celere_gsm_f16(&call2, core_id, num_cores);
  }
}

int main(void) {
  const uint32_t core_id = mempool_get_core_id();
  const uint32_t num_cores = mempool_get_core_count();
  mempool_barrier_init(core_id);

  // the logits from L2
  if (core_id == 0u) {
    dma_memcpy_blocking(s1, l2_s1, gsm_N1 * sizeof(__fp16));
    dma_memcpy_blocking(s2, l2_s2, gsm_N2 * sizeof(__fp16));
  }
  // A_g at gsm_MASKED: a weight written in the wrong place, or not at all,
  // shows in the check
  for (uint32_t i = core_id; i < gsm_N1; i += num_cores) {
    a1[i] = (__fp16)gsm_MASKED;
  }
  for (uint32_t i = core_id; i < gsm_N2; i += num_cores) {
    a2[i] = (__fp16)gsm_MASKED;
  }
  mempool_barrier(num_cores);

  for (uint32_t call = 1u; call <= 2u; call++) {
    for (uint32_t run = 1u; run <= 2u; run++) {
      const mempool_timer_t t0 = mempool_get_timer();
      mempool_start_benchmark();
      gsm_call(call, core_id, num_cores);
      mempool_barrier(num_cores);
      mempool_stop_benchmark();
      const mempool_timer_t t1 = mempool_get_timer();
      if (core_id == 0u) {
        printf("[GSM] call %u run %u: %u cycles (kernel and barrier)\n", call,
               run, t1 - t0);
      }
      mempool_barrier(num_cores);
    }
  }

  mempool_check_f16(a1, l2_a1, gsm_N1, 0.001f, 1);
  mempool_check_f16(a2, l2_a2, gsm_N2, 0.001f, 1);
  mempool_barrier(num_cores);
  return 0;
}

#else

int main() { return 0; }

#endif
