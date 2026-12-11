// Copyright 2026 ETH Zurich and University of Bologna.
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Author: Mahdi Abdollahpour, University of Bologna
// Row ids (e.g. 1.9a ...) are the rows of the OP table in:
// Mahdi Abdollahpour, PhD thesis, "EFFICIENT AND SCALABLE NEURAL BASEBAND
// PROCESSING FOR THE 5G NR UPLINK", 2026, university of Bologna

#pragma once
#include <stdint.h>

// The arguments
typedef struct {
  const __fp16 *s;  // logits S_g [pair][n_rows][n_keys]: X_BUF + A{1,2}_SG
  __fp16 *a;        // out, weights A_g, the same shape: X_BUF + A{1,2}_AG
  uint32_t n_pairs; // (line, head) pairs
  uint32_t n_rows;  // rows of a pair, padded: the step to the next pair
  uint32_t n_keys;  // keys of a row, padded: the step to the next row
  uint32_t n_span;  // spans of a line; in a row, the global probes follow them
  uint32_t n_probe; // probe queries of a pair, after the spans: CE_N_WIN
                    // in 1.9a, 0 in 2.9a
  uint32_t win;     // spans in a window
} gsm_args_t;

// span keys a query keeps
#define GSM_NEAR 12u

// cubic approximation
#define GSM_LOG2E 0x3DC53DC5 // 1.44238281
#define GSM_TMIN 0xCD80CD80  // -22: lower t, 2^t is far below any weight
#define GSM_MAGIC 0x66056605 // 1541: t + 1541 is round(t) + 5 in the low bits
// 2^f, |f| <= 1/2, is the cubic ((f + A) f + B) f + C, up to a factor
#define GSM_A 0x44664466 // 4.3984375
#define GSM_B 0x4A4B4A4B // 12.5859375
#define GSM_C 0x4C8A4C8A // 18.15625

// A row of logits is loaded as seven words (fp16 pairs). c is the first
// key, so c to c + 11. Then, x0 to x4 hold 10 of them as whole
// words, x5 the other two, x6 the probe and -inf (0xFC00). A row starts at a
// word, so an even c puts keys c and c + 1 in x5, an odd c keys c and c + 11.
// The kernel calculates the next row's place (GSM_WHERE)

// the live logits from pw (words), ps (key c), pe + 1 (the key left over) and
// pp (the probe); their max in both lanes of mx
#define GSM_LOAD                                                               \
  {                                                                            \
    uint32_t u0, u1, u2, u3;                                                   \
    asm volatile(                                                              \
        "lw %[x0], 4(%[pw]);"                                                  \
        "lw %[x1], 8(%[pw]);"                                                  \
        "lw %[x2], 12(%[pw]);"                                                 \
        "lw %[x3], 16(%[pw]);"                                                 \
        "lw %[x4], 20(%[pw]);"                                                 \
        "lhu %[x5], 0(%[ps]);"                                                 \
        "lhu %[ta], 2(%[pe]);"                                                 \
        "lhu %[x6], 0(%[pp]);"                                                 \
        "lui %[tb], 0xFC000;"                                                  \
        "vfmax.h %[tc], %[x0], %[x1];"                                         \
        "vfmax.h %[td], %[x2], %[x3];"                                         \
        "pv.pack %[x5], %[ta], %[x5];"                                         \
        "or %[x6], %[x6], %[tb];"                                              \
        "vfmax.h %[ta], %[x4], %[x5];"                                         \
        "vfmax.h %[tc], %[tc], %[td];"                                         \
        "vfmax.h %[ta], %[ta], %[x6];"                                         \
        "vfmax.h %[tc], %[tc], %[ta];"                                         \
        "srli %[ta], %[tc], 16;"                                               \
        "pv.pack %[ta], %[tc], %[ta];"                                         \
        "vfmax.h %[mx], %[tc], %[ta];"                                         \
        : [x0] "=&r"(x0), [x1] "=&r"(x1), [x2] "=&r"(x2), [x3] "=&r"(x3),      \
          [x4] "=&r"(x4), [x5] "=&r"(x5), [x6] "=&r"(x6), [mx] "=&r"(mx),      \
          [ta] "=&r"(u0), [tb] "=&r"(u1), [tc] "=&r"(u2), [td] "=&r"(u3)       \
        : [pw] "r"(pw), [ps] "r"(ps), [pe] "r"(pe), [pp] "r"(pp)               \
        : "memory");                                                           \
  }

#ifdef VFEXP
// e = exp(x - max), from vfexp.h on fp16 pairs
#define GSM_EXP                                                                \
  {                                                                            \
    asm volatile(                                                              \
        "vfsub.h %[x0], %[x0], %[mx];"                                         \
        "vfsub.h %[x1], %[x1], %[mx];"                                         \
        "vfsub.h %[x2], %[x2], %[mx];"                                         \
        "vfsub.h %[x3], %[x3], %[mx];"                                         \
        "vfsub.h %[x4], %[x4], %[mx];"                                         \
        "vfsub.h %[x5], %[x5], %[mx];"                                         \
        "vfsub.h %[x6], %[x6], %[mx];"                                         \
        "vfexp.h %[x0], %[x0];"                                                \
        "vfexp.h %[x1], %[x1];"                                                \
        "vfexp.h %[x2], %[x2];"                                                \
        "vfexp.h %[x3], %[x3];"                                                \
        "vfexp.h %[x4], %[x4];"                                                \
        "vfexp.h %[x5], %[x5];"                                                \
        "vfexp.h %[x6], %[x6];"                                                \
        : [x0] "+&r"(x0), [x1] "+&r"(x1), [x2] "+&r"(x2), [x3] "+&r"(x3),      \
          [x4] "+&r"(x4), [x5] "+&r"(x5), [x6] "+&r"(x6)                       \
        : [mx] "r"(mx));                                                       \
  }
#else
// e = exp(x - max) times a constant, 4 then 3 words at a time so the FPU stages
// overlap: t = max((x - max) log2(e), -22), s = t + M, n = s - M = round(t),
// f = t - n, e = 2^(n + 5) (((f + A) f + B) f + C), where n + 5, from the low
// bits of s, is added to the cubic's exponent
#define GSM_EXP                                                                \
  {                                                                            \
    const uint32_t lg = GSM_LOG2E, tm = GSM_TMIN, mg = GSM_MAGIC;              \
    const uint32_t ca = GSM_A, cb = GSM_B, cc = GSM_C;                         \
    uint32_t u0, u1, u2, u3, u4, u5, u6, u7;                                   \
    asm volatile(                                                              \
        "vfsub.h %[x0], %[x0], %[mx];"                                         \
        "vfsub.h %[x1], %[x1], %[mx];"                                         \
        "vfsub.h %[x2], %[x2], %[mx];"                                         \
        "vfsub.h %[x3], %[x3], %[mx];"                                         \
        "vfmul.h %[x0], %[x0], %[lg];"                                         \
        "vfmul.h %[x1], %[x1], %[lg];"                                         \
        "vfmul.h %[x2], %[x2], %[lg];"                                         \
        "vfmul.h %[x3], %[x3], %[lg];"                                         \
        "vfmax.h %[x0], %[x0], %[tm];"                                         \
        "vfmax.h %[x1], %[x1], %[tm];"                                         \
        "vfmax.h %[x2], %[x2], %[tm];"                                         \
        "vfmax.h %[x3], %[x3], %[tm];"                                         \
        "vfadd.h %[sa], %[x0], %[mg];"                                         \
        "vfadd.h %[sb], %[x1], %[mg];"                                         \
        "vfadd.h %[sc], %[x2], %[mg];"                                         \
        "vfadd.h %[sd], %[x3], %[mg];"                                         \
        "vfsub.h %[pa], %[sa], %[mg];"                                         \
        "vfsub.h %[pb], %[sb], %[mg];"                                         \
        "vfsub.h %[pc], %[sc], %[mg];"                                         \
        "vfsub.h %[pd], %[sd], %[mg];"                                         \
        "pv.sll.sci.h %[sa], %[sa], 10;"                                       \
        "pv.sll.sci.h %[sb], %[sb], 10;"                                       \
        "pv.sll.sci.h %[sc], %[sc], 10;"                                       \
        "pv.sll.sci.h %[sd], %[sd], 10;"                                       \
        "vfsub.h %[x0], %[x0], %[pa];"                                         \
        "vfsub.h %[x1], %[x1], %[pb];"                                         \
        "vfsub.h %[x2], %[x2], %[pc];"                                         \
        "vfsub.h %[x3], %[x3], %[pd];"                                         \
        "vfadd.h %[pa], %[x0], %[ca];"                                         \
        "vfadd.h %[pb], %[x1], %[ca];"                                         \
        "vfadd.h %[pc], %[x2], %[ca];"                                         \
        "vfadd.h %[pd], %[x3], %[ca];"                                         \
        "vfmul.h %[pa], %[pa], %[x0];"                                         \
        "vfmul.h %[pb], %[pb], %[x1];"                                         \
        "vfmul.h %[pc], %[pc], %[x2];"                                         \
        "vfmul.h %[pd], %[pd], %[x3];"                                         \
        "vfadd.h %[pa], %[pa], %[cb];"                                         \
        "vfadd.h %[pb], %[pb], %[cb];"                                         \
        "vfadd.h %[pc], %[pc], %[cb];"                                         \
        "vfadd.h %[pd], %[pd], %[cb];"                                         \
        "vfmul.h %[pa], %[pa], %[x0];"                                         \
        "vfmul.h %[pb], %[pb], %[x1];"                                         \
        "vfmul.h %[pc], %[pc], %[x2];"                                         \
        "vfmul.h %[pd], %[pd], %[x3];"                                         \
        "vfadd.h %[pa], %[pa], %[cc];"                                         \
        "vfadd.h %[pb], %[pb], %[cc];"                                         \
        "vfadd.h %[pc], %[pc], %[cc];"                                         \
        "vfadd.h %[pd], %[pd], %[cc];"                                         \
        "vfsub.h %[x4], %[x4], %[mx];"                                         \
        "vfsub.h %[x5], %[x5], %[mx];"                                         \
        "vfsub.h %[x6], %[x6], %[mx];"                                         \
        "vfmul.h %[x4], %[x4], %[lg];"                                         \
        "vfmul.h %[x5], %[x5], %[lg];"                                         \
        "vfmul.h %[x6], %[x6], %[lg];"                                         \
        "pv.add.h %[x0], %[pa], %[sa];"                                        \
        "pv.add.h %[x1], %[pb], %[sb];"                                        \
        "pv.add.h %[x2], %[pc], %[sc];"                                        \
        "pv.add.h %[x3], %[pd], %[sd];"                                        \
        "vfmax.h %[x4], %[x4], %[tm];"                                         \
        "vfmax.h %[x5], %[x5], %[tm];"                                         \
        "vfmax.h %[x6], %[x6], %[tm];"                                         \
        "vfadd.h %[sa], %[x4], %[mg];"                                         \
        "vfadd.h %[sb], %[x5], %[mg];"                                         \
        "vfadd.h %[sc], %[x6], %[mg];"                                         \
        "vfsub.h %[pa], %[sa], %[mg];"                                         \
        "vfsub.h %[pb], %[sb], %[mg];"                                         \
        "vfsub.h %[pc], %[sc], %[mg];"                                         \
        "pv.sll.sci.h %[sa], %[sa], 10;"                                       \
        "pv.sll.sci.h %[sb], %[sb], 10;"                                       \
        "pv.sll.sci.h %[sc], %[sc], 10;"                                       \
        "vfsub.h %[x4], %[x4], %[pa];"                                         \
        "vfsub.h %[x5], %[x5], %[pb];"                                         \
        "vfsub.h %[x6], %[x6], %[pc];"                                         \
        "vfadd.h %[pa], %[x4], %[ca];"                                         \
        "vfadd.h %[pb], %[x5], %[ca];"                                         \
        "vfadd.h %[pc], %[x6], %[ca];"                                         \
        "vfmul.h %[pa], %[pa], %[x4];"                                         \
        "vfmul.h %[pb], %[pb], %[x5];"                                         \
        "vfmul.h %[pc], %[pc], %[x6];"                                         \
        "vfadd.h %[pa], %[pa], %[cb];"                                         \
        "vfadd.h %[pb], %[pb], %[cb];"                                         \
        "vfadd.h %[pc], %[pc], %[cb];"                                         \
        "vfmul.h %[pa], %[pa], %[x4];"                                         \
        "vfmul.h %[pb], %[pb], %[x5];"                                         \
        "vfmul.h %[pc], %[pc], %[x6];"                                         \
        "vfadd.h %[pa], %[pa], %[cc];"                                         \
        "vfadd.h %[pb], %[pb], %[cc];"                                         \
        "vfadd.h %[pc], %[pc], %[cc];"                                         \
        "pv.add.h %[x4], %[pa], %[sa];"                                        \
        "pv.add.h %[x5], %[pb], %[sb];"                                        \
        "pv.add.h %[x6], %[pc], %[sc];"                                        \
        : [x0] "+&r"(x0), [x1] "+&r"(x1), [x2] "+&r"(x2), [x3] "+&r"(x3),      \
          [x4] "+&r"(x4), [x5] "+&r"(x5), [x6] "+&r"(x6), [sa] "=&r"(u0),      \
          [sb] "=&r"(u1), [sc] "=&r"(u2), [sd] "=&r"(u3), [pa] "=&r"(u4),      \
          [pb] "=&r"(u5), [pc] "=&r"(u6), [pd] "=&r"(u7)                       \
        : [mx] "r"(mx), [lg] "r"(lg), [tm] "r"(tm), [mg] "r"(mg),              \
          [ca] "r"(ca), [cb] "r"(cb), [cc] "r"(cc));                           \
  }
#endif

#define GSM_ONES 0x3C003C00 // 1, 1

// r = 1 / sum in fp32, the probe's pair without its -inf lane, with fdiv.s
// still running at the end
#define GSM_INV                                                                \
  {                                                                            \
    const uint32_t on = GSM_ONES;                                              \
    uint32_t u0, u1, u2;                                                       \
    asm volatile(                                                              \
        "li %[sa], 0;"                                                         \
        "li %[sb], 0;"                                                         \
        "vfdotpex.s.h %[sa], %[x0], %[on];"                                    \
        "vfdotpex.s.h %[sb], %[x1], %[on];"                                    \
        "srli %[o1], %[on], 16;"                                               \
        "vfdotpex.s.h %[sa], %[x2], %[on];"                                    \
        "vfdotpex.s.h %[sb], %[x3], %[on];"                                    \
        "vfdotpex.s.h %[sa], %[x4], %[on];"                                    \
        "vfdotpex.s.h %[sb], %[x5], %[on];"                                    \
        "vfdotpex.s.h %[sa], %[x6], %[o1];"                                    \
        "fadd.s %[sa], %[sa], %[sb];"                                          \
        "lui %[sb], 0x3F800;"                                                  \
        "fdiv.s %[r], %[sb], %[sa];"                                           \
        : [sa] "=&r"(u0), [sb] "=&r"(u1), [o1] "=&r"(u2), [r] "=&r"(r)         \
        : [x0] "r"(x0), [x1] "r"(x1), [x2] "r"(x2), [x3] "r"(x3),              \
          [x4] "r"(x4), [x5] "r"(x5), [x6] "r"(x6), [on] "r"(on));             \
  }

// w = e r in fp16, stored at the A_g places of the GSM_LOAD pointers
#define GSM_PUT                                                                \
  {                                                                            \
    uint32_t u0;                                                               \
    asm volatile(                                                              \
        "vfcpka.h.s %[rr], %[r], %[r];"                                        \
        "vfmul.h %[x0], %[x0], %[rr];"                                         \
        "vfmul.h %[x1], %[x1], %[rr];"                                         \
        "vfmul.h %[x2], %[x2], %[rr];"                                         \
        "vfmul.h %[x3], %[x3], %[rr];"                                         \
        "vfmul.h %[x4], %[x4], %[rr];"                                         \
        "vfmul.h %[x5], %[x5], %[rr];"                                         \
        "vfmul.h %[x6], %[x6], %[rr];"                                         \
        "sw %[x0], 4(%[pw]);"                                                  \
        "sw %[x1], 8(%[pw]);"                                                  \
        "sw %[x2], 12(%[pw]);"                                                 \
        "sw %[x3], 16(%[pw]);"                                                 \
        "sw %[x4], 20(%[pw]);"                                                 \
        "sh %[x5], 0(%[ps]);"                                                  \
        "srli %[x5], %[x5], 16;"                                               \
        "sh %[x5], 2(%[pe]);"                                                  \
        "sh %[x6], 0(%[pp]);"                                                  \
        : [x0] "+&r"(x0), [x1] "+&r"(x1), [x2] "+&r"(x2), [x3] "+&r"(x3),      \
          [x4] "+&r"(x4), [x5] "+&r"(x5), [x6] "+&r"(x6), [rr] "=&r"(u0)       \
        : [r] "r"(r), [pw] "r"(ow), [ps] "r"(os), [pe] "r"(oe), [pp] "r"(oq)   \
        : "memory");                                                           \
  }

// the keys of query q: c, its first (span) key, and pc, its probe key. A
// span query keeps the spans around itself, a probe query the spans of its
// window w; k is c before it is kept inside the band
#define GSM_WHERE                                                              \
  {                                                                            \
    uint32_t w, k;                                                             \
    if (q < a->n_span) {                                                       \
      w = q / a->win;                                                          \
      k = (q > GSM_NEAR / 2) ? q - GSM_NEAR / 2 : 0;                           \
    } else {                                                                   \
      w = q - a->n_span;                                                       \
      k = w * a->win;                                                          \
    }                                                                          \
    c = (k > c_max) ? c_max : k;                                               \
    pc = a->n_span + w;                                                        \
  }

// Softmax of the global pass over the live keys of each query: its GSM_NEAR
// nearest spans (ties to the lower one) and the probe of its
// window. Masked logits are not read and their weights not written, so A_g
// must hold 0 there already (pre-filled). win must be GSM_NEAR.
// S_g and A_g are word-aligned, and n_keys is even. All cores
// call it, round robin on rows and no barrier inside.
// Always inlined, with a static const 'a' so every field is a constant in the
// code
static inline __attribute__((always_inline)) void
celere_gsm_f16(const gsm_args_t *a, uint32_t core_id, uint32_t num_cores) {

  const uint32_t n_q = a->n_span + a->n_probe; // live query rows of a pair
  const uint32_t c_max =
      a->n_span - GSM_NEAR; // first span keys stop at the end of the band

  const uint32_t p = core_id / n_q, dp = num_cores / n_q;
  const uint32_t dq = num_cores - dp * n_q;
  const uint32_t dr = (dp * a->n_rows + dq) * a->n_keys;
  const uint32_t dw = (a->n_rows - n_q) * a->n_keys;
  const __fp16 *const end = a->s + a->n_pairs * a->n_rows * a->n_keys;
  // A_g is this many bytes on from S_g
  const uint32_t d = (uint32_t)a->a - (uint32_t)a->s;
  uint32_t q = core_id - p * n_q;
  const __fp16 *rs = a->s + (p * a->n_rows + q) * a->n_keys;
  if (rs >= end) {
    return;
  }
  uint32_t c, pc;
  GSM_WHERE;
  for (;;) {
    // pw is the word of key c, or of c - 1 when c is odd
    const uint32_t m = c & 1u;
    const __fp16 *const ps = rs + c, *const pp = rs + pc;
    const __fp16 *const pw = ps - m, *const pe = pw + ((0u - m) & 11u);
    uint32_t x0, x1, x2, x3, x4, x5, x6, mx, r;
    GSM_LOAD;
    GSM_EXP;
    GSM_INV;
    __fp16 *const os = (__fp16 *)((uint32_t)ps + d);
    __fp16 *const oq = (__fp16 *)((uint32_t)pp + d);
    __fp16 *const ow = os - m, *const oe = ow + ((0u - m) & 11u);
    // the next row, while fdiv.s runs; past the end it is not used
    q += dq;
    rs += dr;
    if (q >= n_q) {
      q -= n_q;
      rs += dw;
    }
    GSM_WHERE;
    GSM_PUT;
    if (rs >= end) {
      break;
    }
  }
}
