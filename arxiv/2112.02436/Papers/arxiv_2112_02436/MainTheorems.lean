module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cosmin Pohoata, Dmitriy Zakharov, "On the
   number of high-dimensional partitions", arXiv:2112.02436v2 (updated 2024-01-21),
   https://arxiv.org/abs/2112.02436v2, DOI: https://doi.org/10.1112/plms.12586. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2112_02436.Ramsey

import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics
import PaperLib.Probability.CentralLimitTheorem.LatticeLocal.Shifted
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2112_02436.Supersaturation

/-!
# Asymptotic Enumeration of High-Dimensional Partitions, Box Antichains, and Ramsey Numbers

This module completes the formalization of Pohoata–Zakharov (`arXiv:2112.02436v2`), proving the
middle-layer local CLT asymptotic, the Section 2.2 iterated container bound, the exponential upper
bound on box antichains and high-dimensional partitions, the sharp asymptotic formula for
$P_d(n)$, and the Moshkovitz–Shapira / Fox–Pach–Sudakov–Suk $3$-uniform monotone-path Ramsey
asymptotic, together with constant-factor and boundary sharpness results (see `README.md` for
full formalization notes):

1. **Middle-layer local CLT asymptotic (`tendsto_boxMiddleLayerCard_div_clt`,
   `tendsto_boxMiddleLayerCard_succ_div_clt`, `tendsto_boxMiddleLayerCard_succ_div_paperFormula`,
   `not_tendsto_boxMiddleLayerCard_succ_div_paperFormula_one`)**:
   Specializes `ProbabilityTheory.tendsto_sqrt_pi_mul_card_filter_sum_fin_eq` to
   `boxMiddleLayerCard n D`, proving $N_{n, D} \sim \sqrt{6 / (\pi (n^2 - 1) D)} \, n^D$ for all
   $n \ge 2$ as $D \to \infty$ (and shifted to $D = d + 1$), and establishes that the ratio against
   $\sqrt{6 / ((d + 1) \pi)} \, n^d$ converges to $n / \sqrt{n^2 - 1} \ne 1$.
2. **Iterated container bound and box-antichain upper bound
   (`exists_boxAntichainContainers_eventually`, `exists_boxAntichainCount_le_two_rpow`,
   `exists_boxAntichainCount_succ_le_two_rpow`, `exists_highDimPartitionCount_le_two_rpow`,
   `not_boxAntichainCount_le_two_rpow_at_one`,
   `not_boxAntichainCount_succ_le_two_rpow_at_one`)**:
   Combines comparable-pair supersaturation (`card_comparablePairs_ge_of_card_ge`) with the
   two-step iterated poset container theorem (`Order.exists_posetContainers_real`) and
   real-threshold binomial tail estimates (`Real.sum_choose_mul_pow_le_exp_mul_div_pow`) to
   construct containers of cardinality at most $2^{c_n N_{n, D} \log D / \sqrt{D}}$ and
   individual size at most $N_{n, D} (1 + c'_n / \sqrt{D})$, yielding
   $\mathcal{A}_{D, n} \le 2^{(1 + C_n \log D / \sqrt{D}) N_{n, D}}$ for all $D \ge 2$ (and the
   shifted bound for $\mathcal{A}_{d+1, n} = P_d(n)$ for all $d \ge 2$), together with boundary
   sharpness results at $D = 1$ and $d = 1$.
3. **Asymptotics of high-dimensional partitions $P_d(n)$
   (`tendsto_logb_boxAntichainCount_div_boxMiddleLayerCard`,
   `tendsto_logb_highDimPartitionCount_div_boxMiddleLayerCard`,
   `tendsto_logb_highDimPartitionCount_div_clt`,
   `highDimPartitionCount_eq_two_rpow_one_add_littleO`,
   `tendsto_logb_highDimPartitionCount_div_paperFormula`,
   `not_tendsto_logb_highDimPartitionCount_div_paperFormula_one_of_ge_two`,
   `not_tendsto_logb_highDimPartitionCount_div_paperFormula_one_at_one`)**:
   Derives $\log_2 P_d(n) / N_{n, d+1} \to 1$, the sharp asymptotic
   $P_d(n) = 2^{(1 + o_{d \to \infty}(1)) \sqrt{6 / (\pi (n^2 - 1)(d + 1))} \, n^{d+1}}$ for all
   $n \ge 2$, and the constant-factor and $n = 1$ separation results.
4. **Moshkovitz–Shapira / Fox–Pach–Sudakov–Suk Ramsey asymptotic
   (`tendsto_logb_monotonePathRamsey3_div_boxMiddleLayerCard`,
   `tendsto_logb_monotonePathRamsey3_div_clt`,
   `monotonePathRamsey3_eq_two_rpow_one_add_littleO`)**:
   Transfers the partition asymptotic across $N_3(d + 1, n) = P_d(n) + 1$
   (`monotonePathRamsey3_succ_eq`) for all $n \ge 2$.
5. **Concrete witnesses (`mainTheorems_witness_two`,
   `exists_posetContainers_witness_fin_two_two`)**:
   Verifies concrete evaluations and active instantiations at $n = 2$, including a direct witness
   for Lemma 2.3 (`Order.exists_posetContainers_real`).

## Main declarations

- `Papers.arxiv_2112_02436.tendsto_boxMiddleLayerCard_div_clt`,
  `Papers.arxiv_2112_02436.tendsto_boxMiddleLayerCard_succ_div_clt`,
  `Papers.arxiv_2112_02436.tendsto_boxMiddleLayerCard_succ_div_paperFormula`,
  `Papers.arxiv_2112_02436.not_tendsto_boxMiddleLayerCard_succ_div_paperFormula_one`
- `Papers.arxiv_2112_02436.exists_boxAntichainContainers_eventually`,
  `Papers.arxiv_2112_02436.exists_boxAntichainCount_le_two_rpow`,
  `Papers.arxiv_2112_02436.exists_boxAntichainCount_succ_le_two_rpow`,
  `Papers.arxiv_2112_02436.exists_highDimPartitionCount_le_two_rpow`,
  `Papers.arxiv_2112_02436.not_boxAntichainCount_le_two_rpow_at_one`,
  `Papers.arxiv_2112_02436.not_boxAntichainCount_succ_le_two_rpow_at_one`
- `Papers.arxiv_2112_02436.tendsto_logb_boxAntichainCount_div_boxMiddleLayerCard`,
  `Papers.arxiv_2112_02436.tendsto_logb_highDimPartitionCount_div_boxMiddleLayerCard`,
  `Papers.arxiv_2112_02436.tendsto_logb_highDimPartitionCount_div_clt`,
  `Papers.arxiv_2112_02436.highDimPartitionCount_eq_two_rpow_one_add_littleO`,
  `Papers.arxiv_2112_02436.tendsto_logb_highDimPartitionCount_div_paperFormula`,
  `Papers.arxiv_2112_02436.not_tendsto_logb_highDimPartitionCount_div_paperFormula_one_of_ge_two`,
  `Papers.arxiv_2112_02436.not_tendsto_logb_highDimPartitionCount_div_paperFormula_one_at_one`
- `Papers.arxiv_2112_02436.tendsto_logb_monotonePathRamsey3_div_boxMiddleLayerCard`,
  `Papers.arxiv_2112_02436.tendsto_logb_monotonePathRamsey3_div_clt`,
  `Papers.arxiv_2112_02436.monotonePathRamsey3_eq_two_rpow_one_add_littleO`
- `Papers.arxiv_2112_02436.mainTheorems_witness_two`,
  `Papers.arxiv_2112_02436.exists_posetContainers_witness_fin_two_two`

## Source correspondence

Source file: `main.tex`:

- `main.tex:117–119` (Equation (1.1), middle-layer local CLT asymptotic):
  `Papers.arxiv_2112_02436.tendsto_boxMiddleLayerCard_div_clt`,
  `Papers.arxiv_2112_02436.tendsto_boxMiddleLayerCard_succ_div_clt`,
  `Papers.arxiv_2112_02436.tendsto_boxMiddleLayerCard_succ_div_paperFormula`,
  `Papers.arxiv_2112_02436.not_tendsto_boxMiddleLayerCard_succ_div_paperFormula_one`.
- `main.tex:124–129, 151–153, 335–359` (Theorem 1.2, Equation (2.1), Lemma 2.3, and Section 2.2
  iterated container application):
  `Papers.arxiv_2112_02436.exists_boxAntichainContainers_eventually`,
  `Papers.arxiv_2112_02436.exists_boxAntichainCount_le_two_rpow`,
  `Papers.arxiv_2112_02436.exists_boxAntichainCount_succ_le_two_rpow`,
  `Papers.arxiv_2112_02436.exists_highDimPartitionCount_le_two_rpow`,
  `Papers.arxiv_2112_02436.not_boxAntichainCount_le_two_rpow_at_one`,
  `Papers.arxiv_2112_02436.not_boxAntichainCount_succ_le_two_rpow_at_one`,
  `Papers.arxiv_2112_02436.exists_posetContainers_witness_fin_two_two`.
- `main.tex:84, 109–112, 138` (Theorem 1.1, asymptotic enumeration of $P_d(n)$):
  `Papers.arxiv_2112_02436.tendsto_logb_boxAntichainCount_div_boxMiddleLayerCard`,
  `Papers.arxiv_2112_02436.tendsto_logb_highDimPartitionCount_div_boxMiddleLayerCard`,
  `Papers.arxiv_2112_02436.tendsto_logb_highDimPartitionCount_div_clt`,
  `Papers.arxiv_2112_02436.highDimPartitionCount_eq_two_rpow_one_add_littleO`,
  `Papers.arxiv_2112_02436.tendsto_logb_highDimPartitionCount_div_paperFormula`,
  `Papers.arxiv_2112_02436.not_tendsto_logb_highDimPartitionCount_div_paperFormula_one_of_ge_two`,
  `Papers.arxiv_2112_02436.not_tendsto_logb_highDimPartitionCount_div_paperFormula_one_at_one`.
- `main.tex:85, 144–145` (Moshkovitz–Shapira / Fox–Pach–Sudakov–Suk Ramsey asymptotic for
  $N_3(d + 1, n)$):
  `Papers.arxiv_2112_02436.tendsto_logb_monotonePathRamsey3_div_boxMiddleLayerCard`,
  `Papers.arxiv_2112_02436.tendsto_logb_monotonePathRamsey3_div_clt`,
  `Papers.arxiv_2112_02436.monotonePathRamsey3_eq_two_rpow_one_add_littleO`.
-/

@[expose] public section

open Filter
open scoped Finset Nat Topology

namespace Papers.arxiv_2112_02436

/-! ### 1. Middle-layer local CLT asymptotic -/

private lemma boxMiddleLayerCard_eq_card_filter (n D : ℕ) :
    boxMiddleLayerCard n D =
      (Finset.univ.filter fun x : Fin D → Fin n ↦ ∑ i, (x i : ℕ) = ((n - 1) * D) / 2).card := by
  rw [boxMiddleLayerCard_def]
  congr 1

private lemma sq_sub_one_pos {n : ℕ} (hn : 2 ≤ n) : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

private lemma one_lt_div_sqrt_sq_sub_one {n : ℕ} (hn : 2 ≤ n) :
    1 < (n : ℝ) / Real.sqrt ((n : ℝ) ^ 2 - 1) := by
  have hsub_pos : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := sq_sub_one_pos hn
  have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) ^ 2 - 1) := Real.sqrt_pos.mpr hsub_pos
  rw [one_lt_div hsqrt_pos]
  have hlt : (n : ℝ) ^ 2 - 1 < (n : ℝ) ^ 2 := by linarith
  calc Real.sqrt ((n : ℝ) ^ 2 - 1)
      < Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_lt_sqrt hsub_pos.le hlt
    _ = (n : ℝ) := Real.sqrt_sq (Nat.cast_nonneg n)

private lemma clt_div_paperFormula {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    (Real.sqrt (6 / (Real.pi * ((n : ℝ) ^ 2 - 1) * ((d : ℝ) + 1))) * (n : ℝ) ^ (d + 1)) /
        (Real.sqrt (6 / (((d : ℝ) + 1) * Real.pi)) * (n : ℝ) ^ d) =
      (n : ℝ) / Real.sqrt ((n : ℝ) ^ 2 - 1) := by
  have hsub_pos : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := sq_sub_one_pos hn
  have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsqrt_split :
      Real.sqrt (6 / (Real.pi * ((n : ℝ) ^ 2 - 1) * ((d : ℝ) + 1))) =
        Real.sqrt (6 / (((d : ℝ) + 1) * Real.pi)) / Real.sqrt ((n : ℝ) ^ 2 - 1) := by
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    field_simp [hpi_pos.ne', hsub_pos.ne', hd_pos.ne']
  have hsqrt_ne : Real.sqrt (6 / (((d : ℝ) + 1) * Real.pi)) ≠ 0 := by positivity
  have hpow_ne : (n : ℝ) ^ d ≠ 0 := by positivity
  rw [hsqrt_split, pow_succ]
  field_simp [hsqrt_ne, hpow_ne, (Real.sqrt_pos.mpr hsub_pos).ne']
  ring

private lemma tendsto_div_of_tendsto_div_middleLayer {n : ℕ} (hn : 2 ≤ n) {f g : ℕ → ℝ} {L : ℝ}
    (hf : Tendsto (fun d : ℕ ↦ f d / (boxMiddleLayerCard n (d + 1) : ℝ)) atTop (𝓝 1))
    (hg : Tendsto (fun d : ℕ ↦ (boxMiddleLayerCard n (d + 1) : ℝ) / g d) atTop (𝓝 L)) :
    Tendsto (fun d : ℕ ↦ f d / g d) atTop (𝓝 L) := by
  have hmul := hf.mul hg
  rw [one_mul] at hmul
  refine hmul.congr fun d ↦ ?_
  have hN_ne : (boxMiddleLayerCard n (d + 1) : ℝ) ≠ 0 := by
    exact_mod_cast (boxMiddleLayerCard_pos (by omega : 1 ≤ n) (d + 1)).ne'
  field_simp [hN_ne]

/-- Exact local central limit theorem asymptotic for the middle-layer cardinality $N_{n, D}$ of
the $D$-dimensional box `[n]^D` (`2 ≤ n`):
$N_{n, D} / \bigl(\sqrt{6 / (\pi (n^2 - 1) D)} \, n^D\bigr) \to 1$ as $D \to \infty$. -/
theorem tendsto_boxMiddleLayerCard_div_clt {n : ℕ} (hn : 2 ≤ n) :
    Tendsto
      (fun D : ℕ ↦
        (boxMiddleLayerCard n D : ℝ) /
          (Real.sqrt (6 / (Real.pi * ((n : ℝ) ^ 2 - 1) * (D : ℝ))) * (n : ℝ) ^ D))
      atTop (𝓝 1) := by
  have hclt := ProbabilityTheory.tendsto_sqrt_pi_mul_card_filter_sum_fin_eq hn
  have hsub_pos : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := sq_sub_one_pos hn
  refine hclt.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with D hD
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [← boxMiddleLayerCard_eq_card_filter]
  set b : ℝ := Real.pi * ((n : ℝ) ^ 2 - 1) * (D : ℝ) / 6
  have hb_pos : 0 < b := by positivity
  have hinv : 6 / (Real.pi * ((n : ℝ) ^ 2 - 1) * (D : ℝ)) = b⁻¹ := by
    dsimp only [b]
    field_simp [hpi_pos.ne', hsub_pos.ne', hD_pos.ne']
  rw [hinv, Real.sqrt_inv]
  field_simp [(Real.sqrt_pos.mpr hb_pos).ne', (pow_pos hn_pos D).ne']

/-- Shifted middle-layer local central limit theorem asymptotic at dimension $D = d + 1$ for
`2 ≤ n`: $N_{n, d+1} / \bigl(\sqrt{6 / (\pi (n^2 - 1)(d + 1))} \, n^{d+1}\bigr) \to 1$ as
$d \to \infty$. -/
theorem tendsto_boxMiddleLayerCard_succ_div_clt {n : ℕ} (hn : 2 ≤ n) :
    Tendsto
      (fun d : ℕ ↦
        (boxMiddleLayerCard n (d + 1) : ℝ) /
          (Real.sqrt (6 / (Real.pi * ((n : ℝ) ^ 2 - 1) * ((d : ℝ) + 1))) * (n : ℝ) ^ (d + 1)))
      atTop (𝓝 1) := by
  have h := (tendsto_boxMiddleLayerCard_div_clt hn).comp (tendsto_add_atTop_nat 1)
  refine h.congr fun d ↦ ?_
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]

/-- Exact limit of $N_{n, d+1}$ divided by the unadjusted expression
$\sqrt{6 / ((d + 1) \pi)} \, n^d$ for fixed `2 ≤ n`: the ratio converges to
$n / \sqrt{n^2 - 1}$ as $d \to \infty$. -/
theorem tendsto_boxMiddleLayerCard_succ_div_paperFormula {n : ℕ} (hn : 2 ≤ n) :
    Tendsto
      (fun d : ℕ ↦
        (boxMiddleLayerCard n (d + 1) : ℝ) /
          (Real.sqrt (6 / (((d : ℝ) + 1) * Real.pi)) * (n : ℝ) ^ d))
      atTop (𝓝 ((n : ℝ) / Real.sqrt ((n : ℝ) ^ 2 - 1))) := by
  have hmul := (tendsto_boxMiddleLayerCard_succ_div_clt hn).mul_const
    ((n : ℝ) / Real.sqrt ((n : ℝ) ^ 2 - 1))
  rw [one_mul] at hmul
  refine hmul.congr fun d ↦ ?_
  have hsub_pos : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := sq_sub_one_pos hn
  have hclt_ne :
      Real.sqrt (6 / (Real.pi * ((n : ℝ) ^ 2 - 1) * ((d : ℝ) + 1))) * (n : ℝ) ^ (d + 1) ≠ 0 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    positivity
  rw [← clt_div_paperFormula hn d]
  field_simp [hclt_ne]

/-- Constant-factor separation: for every `2 ≤ n`, the middle-layer width $N_{n, d+1}$ is not
asymptotic to $\sqrt{6 / ((d + 1)\pi)} \, n^d$ as $d \to \infty$, because the limiting ratio is
$n / \sqrt{n^2 - 1} > 1$. -/
theorem not_tendsto_boxMiddleLayerCard_succ_div_paperFormula_one {n : ℕ} (hn : 2 ≤ n) :
    ¬ Tendsto
      (fun d : ℕ ↦
        (boxMiddleLayerCard n (d + 1) : ℝ) /
          (Real.sqrt (6 / (((d : ℝ) + 1) * Real.pi)) * (n : ℝ) ^ d))
      atTop (𝓝 1) := by
  intro h1
  have heq := tendsto_nhds_unique (tendsto_boxMiddleLayerCard_succ_div_paperFormula hn) h1
  linarith [one_lt_div_sqrt_sq_sub_one hn]

private lemma eventually_pow_le_sqrt_mul_boxMiddleLayerCard {n : ℕ} (hn : 2 ≤ n) :
    ∃ K : ℝ, 0 < K ∧
      ∀ᶠ D : ℕ in atTop,
        (n : ℝ) ^ D ≤ K * Real.sqrt (D : ℝ) * (boxMiddleLayerCard n D : ℝ) := by
  have hsub_pos : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := sq_sub_one_pos hn
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set K : ℝ := 2 * Real.sqrt (Real.pi * ((n : ℝ) ^ 2 - 1) / 6)
  have hK_pos : 0 < K := by positivity
  refine ⟨K, hK_pos, ?_⟩
  have hhalf : ∀ᶠ D : ℕ in atTop,
      (1 / 2 : ℝ) ≤
        (boxMiddleLayerCard n D : ℝ) /
          (Real.sqrt (6 / (Real.pi * ((n : ℝ) ^ 2 - 1) * (D : ℝ))) * (n : ℝ) ^ D) :=
    (tendsto_boxMiddleLayerCard_div_clt hn).eventually
      (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [hhalf, eventually_ge_atTop 1] with D hD_ratio hD1
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
  have hden_pos :
      0 < Real.sqrt (6 / (Real.pi * ((n : ℝ) ^ 2 - 1) * (D : ℝ))) * (n : ℝ) ^ D := by positivity
  have hle := (le_div_iff₀ hden_pos).mp hD_ratio
  have hprod :
      K * Real.sqrt (D : ℝ) *
          (1 / 2 * (Real.sqrt (6 / (Real.pi * ((n : ℝ) ^ 2 - 1) * (D : ℝ))) * (n : ℝ) ^ D)) =
        (n : ℝ) ^ D := by
    have hsqrt_mul :
        Real.sqrt (Real.pi * ((n : ℝ) ^ 2 - 1) / 6) * Real.sqrt (D : ℝ) *
            Real.sqrt (6 / (Real.pi * ((n : ℝ) ^ 2 - 1) * (D : ℝ))) = 1 := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      have h1 : Real.pi * ((n : ℝ) ^ 2 - 1) / 6 * (D : ℝ) *
          (6 / (Real.pi * ((n : ℝ) ^ 2 - 1) * (D : ℝ))) = 1 := by
        field_simp [hpi_pos.ne', hsub_pos.ne', hD_pos.ne']
      rw [h1, Real.sqrt_one]
    dsimp only [K]
    calc 2 * Real.sqrt (Real.pi * ((n : ℝ) ^ 2 - 1) / 6) * Real.sqrt (D : ℝ) *
            (1 / 2 * (Real.sqrt (6 / (Real.pi * ((n : ℝ) ^ 2 - 1) * (D : ℝ))) * (n : ℝ) ^ D))
        = (Real.sqrt (Real.pi * ((n : ℝ) ^ 2 - 1) / 6) * Real.sqrt (D : ℝ) *
            Real.sqrt (6 / (Real.pi * ((n : ℝ) ^ 2 - 1) * (D : ℝ)))) * (n : ℝ) ^ D := by ring
      _ = 1 * (n : ℝ) ^ D := by rw [hsqrt_mul]
      _ = (n : ℝ) ^ D := one_mul _
  calc (n : ℝ) ^ D
      = K * Real.sqrt (D : ℝ) *
          (1 / 2 * (Real.sqrt (6 / (Real.pi * ((n : ℝ) ^ 2 - 1) * (D : ℝ))) * (n : ℝ) ^ D)) :=
        hprod.symm
    _ ≤ K * Real.sqrt (D : ℝ) * (boxMiddleLayerCard n D : ℝ) :=
        mul_le_mul_of_nonneg_left hle (by positivity)

private lemma sq_le_two_pow_of_ge_four {D : ℕ} (hD : 4 ≤ D) : D ^ 2 ≤ 2 ^ D := by
  induction D, hD using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hlin : 2 * k + 1 ≤ k ^ 2 := by nlinarith
    calc (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
      _ ≤ k ^ 2 + k ^ 2 := Nat.add_le_add_left hlin _
      _ = 2 * k ^ 2 := by ring
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]

private lemma tendsto_boxMiddleLayerCard_atTop {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun D : ℕ ↦ (boxMiddleLayerCard n D : ℝ)) atTop atTop := by
  obtain ⟨K, hK_pos, hK_ev⟩ := eventually_pow_le_sqrt_mul_boxMiddleLayerCard hn
  have hlin : Tendsto (fun D : ℕ ↦ (D : ℝ) / K) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const hK_pos
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [hK_ev, eventually_ge_atTop 4] with D hKD hD4
  have hD_ge4 : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD4
  have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith
  have hsq : (D : ℝ) ^ 2 ≤ (n : ℝ) ^ D := by
    have h2 : (D : ℝ) ^ 2 ≤ (2 : ℝ) ^ D := by exact_mod_cast sq_le_two_pow_of_ge_four hD4
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact h2.trans (pow_le_pow_left₀ (by norm_num) hn2 D)
  have hsqrt_le : Real.sqrt (D : ℝ) ≤ (D : ℝ) := by
    calc Real.sqrt (D : ℝ) ≤ Real.sqrt ((D : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith : (D : ℝ) ≤ (D : ℝ) ^ 2)
      _ = (D : ℝ) := Real.sqrt_sq hD_pos.le
  have hmul : (D : ℝ) * Real.sqrt (D : ℝ) ≤ K * Real.sqrt (D : ℝ) * (boxMiddleLayerCard n D : ℝ) :=
    calc (D : ℝ) * Real.sqrt (D : ℝ) ≤ (D : ℝ) * (D : ℝ) :=
          mul_le_mul_of_nonneg_left hsqrt_le hD_pos.le
      _ = (D : ℝ) ^ 2 := (sq (D : ℝ)).symm
      _ ≤ (n : ℝ) ^ D := hsq
      _ ≤ K * Real.sqrt (D : ℝ) * (boxMiddleLayerCard n D : ℝ) := hKD
  rw [div_le_iff₀ hK_pos]
  have hsqrt_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  nlinarith

/-! ### 2. Real-threshold binomial tail bound, Section 2.2 containers, and antichain upper bound -/

private lemma mul_log_exp_mul_div_mono {a b m : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbm : b ≤ m) :
    a * Real.log (Real.exp 1 * m / a) ≤ b * Real.log (Real.exp 1 * m / b) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hm : 0 < m := lt_of_lt_of_le hb hbm
  have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hlog_a : Real.log (Real.exp 1 * m / a) = 1 + Real.log (m / b) + Real.log (b / a) := by
    rw [show Real.exp 1 * m / a = Real.exp 1 * ((m / b) * (b / a)) by
          field_simp [ha.ne', hb.ne'],
      Real.log_mul hexp_pos.ne' (by positivity), Real.log_exp,
      Real.log_mul (by positivity) (by positivity)]
    ring
  have hlog_b : Real.log (Real.exp 1 * m / b) = 1 + Real.log (m / b) := by
    rw [mul_div_assoc, Real.log_mul hexp_pos.ne' (by positivity), Real.log_exp]
  have hmb_ge_one : 1 ≤ m / b := (one_le_div hb).mpr hbm
  have hlog_mb_nonneg : 0 ≤ Real.log (m / b) := Real.log_nonneg hmb_ge_one
  have hlog_ba_le : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have ha_log_ba : a * Real.log (b / a) ≤ b - a := by
    have hmul := mul_le_mul_of_nonneg_left hlog_ba_le ha.le
    have hrhs : a * (b / a - 1) = b - a := by field_simp [ha.ne']
    linarith
  rw [hlog_a, hlog_b]
  nlinarith

private lemma sum_choose_le_exp_mul_div_rpow {m r : ℕ} {t : ℝ}
    (ht_pos : 0 < t) (htm : t ≤ (m : ℝ)) (hr : r ≤ ⌊t⌋₊) :
    ∑ j ∈ Finset.range (r + 1), (m.choose j : ℝ) ≤ (Real.exp 1 * (m : ℝ) / t) ^ t := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le ht_pos htm
  have hbase_ge_one : 1 ≤ Real.exp 1 * (m : ℝ) / t := by
    have hm_div : 1 ≤ (m : ℝ) / t := (one_le_div ht_pos).mpr htm
    have he_ge : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    rw [mul_div_assoc]
    exact one_le_mul_of_one_le_of_one_le he_ge hm_div
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right,
      Nat.cast_one]
    exact Real.one_le_rpow hbase_ge_one ht_pos.le
  · have hrt : (r : ℝ) ≤ t := (Nat.cast_le.mpr hr).trans (Nat.floor_le ht_pos.le)
    have hrm_real : (r : ℝ) ≤ (m : ℝ) := hrt.trans htm
    have hrm : r ≤ m := by exact_mod_cast hrm_real
    have hr_pos_real : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
    have htail : ∑ j ∈ Finset.range (r + 1), (m.choose j : ℝ) ≤
        (Real.exp 1 * (m : ℝ) / (r : ℝ)) ^ r := by
      simpa using Real.sum_choose_mul_pow_le_exp_mul_div_pow (n := m) (r := r) (c := 1)
        hr_pos hrm le_rfl
    have hbase_r_pos : 0 < Real.exp 1 * (m : ℝ) / (r : ℝ) := by positivity
    have hbase_t_pos : 0 < Real.exp 1 * (m : ℝ) / t := by positivity
    calc ∑ j ∈ Finset.range (r + 1), (m.choose j : ℝ)
        ≤ (Real.exp 1 * (m : ℝ) / (r : ℝ)) ^ r := htail
      _ = (Real.exp 1 * (m : ℝ) / (r : ℝ)) ^ (r : ℝ) := (Real.rpow_natCast _ r).symm
      _ = Real.exp ((r : ℝ) * Real.log (Real.exp 1 * (m : ℝ) / (r : ℝ))) := by
          rw [Real.rpow_def_of_pos hbase_r_pos, mul_comm]
      _ ≤ Real.exp (t * Real.log (Real.exp 1 * (m : ℝ) / t)) :=
          Real.exp_le_exp.mpr (mul_log_exp_mul_div_mono hr_pos_real hrt htm)
      _ = (Real.exp 1 * (m : ℝ) / t) ^ t := by
          rw [Real.rpow_def_of_pos hbase_t_pos, mul_comm]

private lemma container_step_rpow_bound {M : ℕ} {mVal dVal D : ℝ}
    (hD_ge : (144 : ℝ) ≤ D) (hm1 : 1 ≤ mVal) (hM_eq : M = ⌊mVal⌋₊)
    (hd_pos : 0 < dVal) (hd_le : dVal ≤ D) :
    (∑ j ∈ Finset.range (⌊(M : ℝ) / (2 * dVal + 1)⌋₊ + 1), (M.choose j : ℝ)) ≤
      (D ^ 2) ^ (mVal / (2 * dVal)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have h1 : 1 ≤ M := by rw [hM_eq]; exact Nat.le_floor (by norm_cast)
    exact_mod_cast (by omega : 0 < M)
  have hM_le : (M : ℝ) ≤ mVal := by rw [hM_eq]; exact Nat.floor_le (by linarith)
  set t : ℝ := (M : ℝ) / (2 * dVal + 1)
  have hden_pos : 0 < 2 * dVal + 1 := by positivity
  have ht_pos : 0 < t := div_pos hM_pos hden_pos
  have ht_le_M : t ≤ (M : ℝ) := div_le_self hM_pos.le (by linarith)
  have htail := sum_choose_le_exp_mul_div_rpow ht_pos ht_le_M le_rfl
  have hbase_eq : Real.exp 1 * (M : ℝ) / t = Real.exp 1 * (2 * dVal + 1) := by
    dsimp only [t]
    field_simp [hM_pos.ne', hden_pos.ne']
  have he_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hbase_le : Real.exp 1 * (2 * dVal + 1) ≤ D ^ 2 := by
    have h1 : 2 * dVal + 1 ≤ 3 * D := by linarith
    nlinarith [Real.exp_pos 1]
  have ht_le_exp : t ≤ mVal / (2 * dVal) := by
    calc t = (M : ℝ) / (2 * dVal + 1) := rfl
      _ ≤ mVal / (2 * dVal + 1) := div_le_div_of_nonneg_right hM_le hden_pos.le
      _ ≤ mVal / (2 * dVal) :=
          div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
  have hD2_ge_one : (1 : ℝ) ≤ D ^ 2 := by nlinarith
  calc ∑ j ∈ Finset.range (⌊t⌋₊ + 1), (M.choose j : ℝ)
      ≤ (Real.exp 1 * (M : ℝ) / t) ^ t := htail
    _ = (Real.exp 1 * (2 * dVal + 1)) ^ t := by rw [hbase_eq]
    _ ≤ (D ^ 2) ^ t := Real.rpow_le_rpow (by positivity) hbase_le ht_pos.le
    _ ≤ (D ^ 2) ^ (mVal / (2 * dVal)) := Real.rpow_le_rpow_of_exponent_le hD2_ge_one ht_le_exp

private lemma supersat_step0 {D n : ℕ} (hn : 2 ≤ n) (hD1 : 1 ≤ D)
    {S : Finset (Fin D → Fin n)}
    (hS : (2 + 6 * (n : ℝ) / (D : ℝ)) * (boxMiddleLayerCard n D : ℝ) < (#S : ℝ)) :
    (D : ℝ) / (2 * (n : ℝ)) * (#S : ℝ) ≤ (#(Order.comparablePairs S) : ℝ) := by
  have hX : ((1 : ℕ) : ℝ) * (1 + 3 * (n : ℝ) / (D : ℝ)) * (boxMiddleLayerCard n D : ℝ) +
      (#S : ℝ) / 2 ≤ (#S : ℝ) := by
    push_cast
    have h2 : (2 + 6 * (n : ℝ) / (D : ℝ)) * (boxMiddleLayerCard n D : ℝ) =
        2 * ((1 + 3 * (n : ℝ) / (D : ℝ)) * (boxMiddleLayerCard n D : ℝ)) := by ring
    linarith
  have hcp := card_comparablePairs_ge_of_card_ge (by omega : 1 ≤ n) hD1 le_rfl hX
  have hlhs : ((#S : ℝ) / 2) / (((1 : ℕ)! : ℝ) * (n : ℝ) ^ 1) * (D : ℝ) ^ 1 =
      (D : ℝ) / (2 * (n : ℝ)) * (#S : ℝ) := by
    simp only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one]
    ring
  rwa [hlhs] at hcp

private lemma supersat_step1 {D n : ℕ} (hn : 2 ≤ n) (hD1 : 1 ≤ D)
    (hsqrt_ge : (12 : ℝ) ≤ Real.sqrt (D : ℝ))
    (hsum_le_one : 3 * (n : ℝ) / (D : ℝ) + 1 / Real.sqrt (D : ℝ) ≤ 1)
    {S : Finset (Fin D → Fin n)}
    (hS : (1 + 3 * (n : ℝ) / (D : ℝ) + 1 / Real.sqrt (D : ℝ)) *
      (boxMiddleLayerCard n D : ℝ) < (#S : ℝ)) :
    Real.sqrt (D : ℝ) / (2 * (n : ℝ)) * (#S : ℝ) ≤ (#(Order.comparablePairs S) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
  have hsqrt_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  set N : ℝ := (boxMiddleLayerCard n D : ℝ)
  have hN_nonneg : 0 ≤ N := Nat.cast_nonneg _
  set b : ℝ := (#S : ℝ) - (1 + 3 * (n : ℝ) / (D : ℝ)) * N
  have hX : ((1 : ℕ) : ℝ) * (1 + 3 * (n : ℝ) / (D : ℝ)) * N + b ≤ (#S : ℝ) := by
    dsimp only [b]; push_cast; linarith
  have hcp := card_comparablePairs_ge_of_card_ge (by omega : 1 ≤ n) hD1 le_rfl hX
  have hb_ge : (#S : ℝ) / (2 * Real.sqrt (D : ℝ)) ≤ b := by
    have hcoef_pos : 0 < 1 - 1 / (2 * Real.sqrt (D : ℝ)) := by
      have : 1 / (2 * Real.sqrt (D : ℝ)) ≤ 1 / 24 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hident :
        (1 - 1 / (2 * Real.sqrt (D : ℝ))) *
            (1 + 3 * (n : ℝ) / (D : ℝ) + 1 / Real.sqrt (D : ℝ)) -
          (1 + 3 * (n : ℝ) / (D : ℝ)) =
          (1 - (3 * (n : ℝ) / (D : ℝ) + 1 / Real.sqrt (D : ℝ))) / (2 * Real.sqrt (D : ℝ)) := by
      field_simp [hsqrt_pos.ne']
      ring
    have h1 : 0 ≤ (1 - (3 * (n : ℝ) / (D : ℝ) + 1 / Real.sqrt (D : ℝ))) /
        (2 * Real.sqrt (D : ℝ)) := div_nonneg (by linarith) (by positivity)
    have h2 : (1 + 3 * (n : ℝ) / (D : ℝ)) ≤
        (1 - 1 / (2 * Real.sqrt (D : ℝ))) *
          (1 + 3 * (n : ℝ) / (D : ℝ) + 1 / Real.sqrt (D : ℝ)) := by linarith
    have hprod_ge : (1 + 3 * (n : ℝ) / (D : ℝ)) * N ≤
        (1 - 1 / (2 * Real.sqrt (D : ℝ))) * (#S : ℝ) :=
      calc (1 + 3 * (n : ℝ) / (D : ℝ)) * N
          ≤ (1 - 1 / (2 * Real.sqrt (D : ℝ))) *
              ((1 + 3 * (n : ℝ) / (D : ℝ) + 1 / Real.sqrt (D : ℝ)) * N) := by
            nlinarith
        _ ≤ (1 - 1 / (2 * Real.sqrt (D : ℝ))) * (#S : ℝ) :=
            mul_le_mul_of_nonneg_left hS.le hcoef_pos.le
    dsimp only [b]
    have hrew : (1 - 1 / (2 * Real.sqrt (D : ℝ))) * (#S : ℝ) =
        (#S : ℝ) - (#S : ℝ) / (2 * Real.sqrt (D : ℝ)) := by ring
    linarith
  have hsq : Real.sqrt (D : ℝ) * Real.sqrt (D : ℝ) = (D : ℝ) := Real.mul_self_sqrt hD_pos.le
  calc Real.sqrt (D : ℝ) / (2 * (n : ℝ)) * (#S : ℝ)
      = ((#S : ℝ) / (2 * Real.sqrt (D : ℝ))) / (((1 : ℕ)! : ℝ) * (n : ℝ) ^ 1) * (D : ℝ) ^ 1 := by
        simp only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one]
        field_simp [hsqrt_pos.ne', hn_pos.ne']
        nlinarith [hsq]
    _ ≤ b / (((1 : ℕ)! : ℝ) * (n : ℝ) ^ 1) * (D : ℝ) ^ 1 := by gcongr
    _ ≤ (#(Order.comparablePairs S) : ℝ) := hcp

/-- **Iterated container family for antichains in $[n]^D$** (`2 ≤ n`): there exist constants
$c, c' > 0$ depending only on $n$ such that for all sufficiently large $D$, the box poset
`Fin D → Fin n` admits a container family `ℱ` covering all antichains with
$\#\mathcal{F} \le 2^{c N_{n, D} \log D / \sqrt{D}}$ and
$\#A \le N_{n, D} (1 + c' / \sqrt{D})$ for every $A \in \mathcal{F}$. -/
theorem exists_boxAntichainContainers_eventually {n : ℕ} (hn : 2 ≤ n) :
    ∃ (c c' : ℝ), 0 < c ∧ 0 < c' ∧
      ∀ᶠ D : ℕ in atTop,
        ∃ ℱ : Finset (Finset (Fin D → Fin n)),
          (#ℱ : ℝ) ≤
            (2 : ℝ) ^ (c * (boxMiddleLayerCard n D : ℝ) * Real.log (D : ℝ) / Real.sqrt (D : ℝ)) ∧
          (∀ A ∈ ℱ,
            (#A : ℝ) ≤ (boxMiddleLayerCard n D : ℝ) * (1 + c' / Real.sqrt (D : ℝ))) ∧
          ∀ I : Finset (Fin D → Fin n),
            IsAntichain (· ≤ ·) (I : Set (Fin D → Fin n)) → ∃ A ∈ ℱ, I ⊆ A := by
  obtain ⟨K, hK_pos, hK_ev⟩ := eventually_pow_le_sqrt_mul_boxMiddleLayerCard hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hn2_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  set c : ℝ := 2 * ((n : ℝ) * K + 3 * (n : ℝ)) / Real.log 2
  set c' : ℝ := 2
  refine ⟨c, c', by positivity, by norm_num, ?_⟩
  filter_upwards [hK_ev, eventually_ge_atTop (36 * n ^ 2)] with D hKD hD_large
  have hD1 : 1 ≤ D := by nlinarith
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
  have hsqrt_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  have hD_real : (36 : ℝ) * (n : ℝ) ^ 2 ≤ (D : ℝ) := by exact_mod_cast hD_large
  have h6n_le_sqrt : 6 * (n : ℝ) ≤ Real.sqrt (D : ℝ) := by
    calc 6 * (n : ℝ) = Real.sqrt ((6 * (n : ℝ)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (D : ℝ) := Real.sqrt_le_sqrt (by nlinarith)
  have h3n_div : 3 * (n : ℝ) / (D : ℝ) ≤ 1 / Real.sqrt (D : ℝ) := by
    rw [div_le_div_iff₀ hD_pos hsqrt_pos]
    have hsq : Real.sqrt (D : ℝ) * Real.sqrt (D : ℝ) = (D : ℝ) := Real.mul_self_sqrt hD_pos.le
    nlinarith
  have hsqrt_ge_12 : (12 : ℝ) ≤ Real.sqrt (D : ℝ) := by linarith
  have hD_ge_144 : (144 : ℝ) ≤ (D : ℝ) := by
    have hsq : Real.sqrt (D : ℝ) * Real.sqrt (D : ℝ) = (D : ℝ) := Real.mul_self_sqrt hD_pos.le
    nlinarith
  have hsum_le_one : 3 * (n : ℝ) / (D : ℝ) + 1 / Real.sqrt (D : ℝ) ≤ 1 := by
    have hinv_le : 1 / Real.sqrt (D : ℝ) ≤ 1 / 12 :=
      one_div_le_one_div_of_le (by norm_num) hsqrt_ge_12
    linarith
  set N : ℝ := (boxMiddleLayerCard n D : ℝ)
  have hN_ge_one : (1 : ℝ) ≤ N := by
    dsimp only [N]
    have hpos : 1 ≤ boxMiddleLayerCard n D := boxMiddleLayerCard_pos (by omega : 1 ≤ n) D
    exact_mod_cast hpos
  let m0 : ℝ := (n : ℝ) ^ D
  let m1 : ℝ := (2 + 6 * (n : ℝ) / (D : ℝ)) * N
  let m2 : ℝ := (1 + 3 * (n : ℝ) / (D : ℝ) + 1 / Real.sqrt (D : ℝ)) * N
  let d0 : ℝ := (D : ℝ) / (2 * (n : ℝ))
  let d1 : ℝ := Real.sqrt (D : ℝ) / (2 * (n : ℝ))
  let m : Fin 3 → ℝ := ![m0, m1, m2]
  let d : Fin 2 → ℝ := ![d0, d1]
  have hm0 : (Fintype.card (Fin D → Fin n) : ℝ) ≤ m 0 := by
    simp [m, m0, Fintype.card_pi, Fintype.card_fin]
  have hm_nonneg : ∀ r : Fin 2, 0 ≤ m r.succ := fun r ↦ by
    fin_cases r
    · change 0 ≤ m1; dsimp only [m1]; positivity
    · change 0 ≤ m2; dsimp only [m2]; positivity
  have hd_pos : ∀ r : Fin 2, 0 < d r := fun r ↦ by
    fin_cases r
    · change 0 < d0; dsimp only [d0]; positivity
    · change 0 < d1; dsimp only [d1]; positivity
  have hsuper : ∀ (r : Fin 2) (S : Finset (Fin D → Fin n)),
      m r.succ < (#S : ℝ) → d r * (#S : ℝ) ≤ (#(Order.comparablePairs S) : ℝ) := by
    intro r S hS
    fin_cases r
    · exact supersat_step0 hn hD1 hS
    · exact supersat_step1 hn hD1 hsqrt_ge_12 hsum_le_one hS
  obtain ⟨ℱ, hcard_ℱ, -, hsize_ℱ, hcov_ℱ⟩ :=
    Order.exists_posetContainers_real hm0 hm_nonneg hd_pos hsuper
  refine ⟨ℱ, ?_, ?_, hcov_ℱ⟩
  · have hprod_cast : (#ℱ : ℝ) ≤
        (∑ j ∈ Finset.range (⌊(⌊m0⌋₊ : ℝ) / (2 * d0 + 1)⌋₊ + 1), (⌊m0⌋₊.choose j : ℝ)) *
        (∑ j ∈ Finset.range (⌊(⌊m1⌋₊ : ℝ) / (2 * d1 + 1)⌋₊ + 1), (⌊m1⌋₊.choose j : ℝ)) := by
      have hcast : (#ℱ : ℝ) ≤
          (∏ r : Fin 2, ∑ j ∈ Finset.range (⌊(⌊m r.castSucc⌋₊ : ℝ) / (2 * d r + 1)⌋₊ + 1),
            (⌊m r.castSucc⌋₊.choose j : ℝ)) := by
        exact_mod_cast hcard_ℱ
      simpa only [Fin.prod_univ_two, m, d, Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using hcast
    have hm0_ge1 : (1 : ℝ) ≤ m0 := one_le_pow₀ (by linarith : (1 : ℝ) ≤ (n : ℝ))
    have hm1_ge1 : (1 : ℝ) ≤ m1 := by
      dsimp only [m1]
      have hpos : (0 : ℝ) ≤ 6 * (n : ℝ) / (D : ℝ) := by positivity
      nlinarith
    have hd0_le : d0 ≤ (D : ℝ) := div_le_self hD_pos.le (by linarith)
    have hd1_le : d1 ≤ (D : ℝ) := by
      have hsqrt_le : Real.sqrt (D : ℝ) ≤ (D : ℝ) := by
        calc Real.sqrt (D : ℝ) ≤ Real.sqrt ((D : ℝ) ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith)
          _ = (D : ℝ) := Real.sqrt_sq hD_pos.le
      exact (div_le_self hsqrt_pos.le (by linarith)).trans hsqrt_le
    have hb0 := container_step_rpow_bound hD_ge_144 hm0_ge1 rfl
      (by dsimp only [d0]; positivity) hd0_le
    have hb1 := container_step_rpow_bound hD_ge_144 hm1_ge1 rfl
      (by dsimp only [d1]; positivity) hd1_le
    have hexp0 : m0 / (2 * d0) ≤ (n : ℝ) * K * N / Real.sqrt (D : ℝ) := by
      dsimp only [m0, d0]
      have hsq : Real.sqrt (D : ℝ) * Real.sqrt (D : ℝ) = (D : ℝ) := Real.mul_self_sqrt hD_pos.le
      have hlhs :
          (n : ℝ) ^ D / (2 * ((D : ℝ) / (2 * (n : ℝ)))) = (n : ℝ) * (n : ℝ) ^ D / (D : ℝ) := by
        field_simp [hn_pos.ne', hD_pos.ne']
      rw [hlhs, div_le_div_iff₀ hD_pos hsqrt_pos]
      have hmul_n : (n : ℝ) * (n : ℝ) ^ D ≤ (n : ℝ) * (K * Real.sqrt (D : ℝ) * N) :=
        mul_le_mul_of_nonneg_left hKD hn_pos.le
      calc (n : ℝ) * (n : ℝ) ^ D * Real.sqrt (D : ℝ)
          ≤ (n : ℝ) * (K * Real.sqrt (D : ℝ) * N) * Real.sqrt (D : ℝ) :=
            mul_le_mul_of_nonneg_right hmul_n hsqrt_pos.le
        _ = (n : ℝ) * K * N * (Real.sqrt (D : ℝ) * Real.sqrt (D : ℝ)) := by ring
        _ = (n : ℝ) * K * N * (D : ℝ) := by rw [hsq]
    have hexp1 : m1 / (2 * d1) ≤ 3 * (n : ℝ) * N / Real.sqrt (D : ℝ) := by
      dsimp only [m1, d1]
      have hlhs : (2 + 6 * (n : ℝ) / (D : ℝ)) * N / (2 * (Real.sqrt (D : ℝ) / (2 * (n : ℝ)))) =
          (2 + 6 * (n : ℝ) / (D : ℝ)) * (n : ℝ) * N / Real.sqrt (D : ℝ) := by
        field_simp [hn_pos.ne', hsqrt_pos.ne']
      rw [hlhs]
      have h6n_le1 : 6 * (n : ℝ) / (D : ℝ) ≤ 1 := by
        rw [div_le_one hD_pos]
        nlinarith [hD_real]
      have hnum : (2 + 6 * (n : ℝ) / (D : ℝ)) * (n : ℝ) * N ≤ 3 * (n : ℝ) * N := by
        have h1 : (2 + 6 * (n : ℝ) / (D : ℝ)) * (n : ℝ) ≤ 3 * (n : ℝ) := by nlinarith
        exact mul_le_mul_of_nonneg_right h1 (by linarith)
      exact div_le_div_of_nonneg_right hnum hsqrt_pos.le
    set E : ℝ := m0 / (2 * d0) + m1 / (2 * d1)
    have hE_le : E ≤ ((n : ℝ) * K + 3 * (n : ℝ)) * N / Real.sqrt (D : ℝ) := by
      dsimp only [E]
      calc m0 / (2 * d0) + m1 / (2 * d1)
          ≤ (n : ℝ) * K * N / Real.sqrt (D : ℝ) + 3 * (n : ℝ) * N / Real.sqrt (D : ℝ) :=
            add_le_add hexp0 hexp1
        _ = ((n : ℝ) * K + 3 * (n : ℝ)) * N / Real.sqrt (D : ℝ) := by ring
    have hlogD_nonneg : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by linarith)
    have hD2_pos : (0 : ℝ) < (D : ℝ) ^ 2 := by positivity
    have hpow_eq : ((D : ℝ) ^ 2) ^ E = (2 : ℝ) ^ (2 * E * Real.log (D : ℝ) / Real.log 2) := by
      rw [Real.rpow_def_of_pos hD2_pos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.log_pow]
      congr 1
      push_cast
      field_simp [hlog2_pos.ne']
    calc (#ℱ : ℝ)
        ≤ ((D : ℝ) ^ 2) ^ (m0 / (2 * d0)) * ((D : ℝ) ^ 2) ^ (m1 / (2 * d1)) :=
          hprod_cast.trans (mul_le_mul hb0 hb1 (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
            (Real.rpow_nonneg hD2_pos.le _))
      _ = ((D : ℝ) ^ 2) ^ E := (Real.rpow_add hD2_pos _ _).symm
      _ = (2 : ℝ) ^ (2 * E * Real.log (D : ℝ) / Real.log 2) := hpow_eq
      _ ≤ (2 : ℝ) ^ (c * N * Real.log (D : ℝ) / Real.sqrt (D : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          dsimp only [c]
          have h1 : 2 * E * Real.log (D : ℝ) / Real.log 2 ≤
              2 * (((n : ℝ) * K + 3 * (n : ℝ)) * N / Real.sqrt (D : ℝ)) *
                Real.log (D : ℝ) / Real.log 2 := by
            gcongr
          calc 2 * E * Real.log (D : ℝ) / Real.log 2
              ≤ 2 * (((n : ℝ) * K + 3 * (n : ℝ)) * N / Real.sqrt (D : ℝ)) *
                  Real.log (D : ℝ) / Real.log 2 := h1
            _ = 2 * ((n : ℝ) * K + 3 * (n : ℝ)) / Real.log 2 * N *
                  Real.log (D : ℝ) / Real.sqrt (D : ℝ) := by ring
  · intro A hA
    have hAm : (#A : ℝ) ≤ m2 := by
      have h := (hsize_ℱ A hA).1
      change (#A : ℝ) ≤ (![m0, m1, m2] : Fin 3 → ℝ) 2 at h
      simpa using h
    dsimp only [c', m2] at hAm ⊢
    calc (#A : ℝ) ≤ (1 + 3 * (n : ℝ) / (D : ℝ) + 1 / Real.sqrt (D : ℝ)) * N := hAm
      _ ≤ (1 + 1 / Real.sqrt (D : ℝ) + 1 / Real.sqrt (D : ℝ)) * N := by nlinarith
      _ = N * (1 + 2 / Real.sqrt (D : ℝ)) := by ring

private lemma boxAntichainCount_le_two_pow_pow (D n : ℕ) :
    boxAntichainCount D n ≤ 2 ^ (n ^ D) := by
  have hcov : ∀ I : Finset (Fin D → Fin n),
      IsAntichain (· ≤ ·) (I : Set (Fin D → Fin n)) →
        ∃ A ∈ ({Finset.univ} : Finset (Finset (Fin D → Fin n))), I ⊆ A :=
    fun I _ ↦ ⟨Finset.univ, Finset.mem_singleton_self _, Finset.subset_univ I⟩
  have hcard : ∀ A ∈ ({Finset.univ} : Finset (Finset (Fin D → Fin n))), #A ≤ n ^ D := by
    intro A hA
    rw [Finset.mem_singleton.mp hA, Finset.card_univ, Fintype.card_pi]
    simp
  simpa [boxAntichainCount_def] using
    Order.card_antichain_le_of_containers hcard hcov

/-- **Upper bound on box antichains** (`2 ≤ n`): there exists a constant $C > 0$ depending only on
$n$ such that for every dimension $D \ge 2$,
$\mathcal{A}_{D, n} \le 2^{(1 + C \log D / \sqrt{D}) N_{n, D}}$. -/
theorem exists_boxAntichainCount_le_two_rpow {n : ℕ} (hn : 2 ≤ n) :
    ∃ C > 0, ∀ D ≥ 2,
      (boxAntichainCount D n : ℝ) ≤
        (2 : ℝ) ^ ((1 + C * Real.log (D : ℝ) / Real.sqrt (D : ℝ)) *
          (boxMiddleLayerCard n D : ℝ)) := by
  obtain ⟨c, c', hc_pos, hc'_pos, hev⟩ := exists_boxAntichainContainers_eventually hn
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.mp hev
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  set C₀ : ℝ := c + c' / Real.log 2
  have hC₀_pos : 0 < C₀ := by positivity
  set C : ℝ :=
    max C₀ (∑ D ∈ Finset.Ico 2 D₀, (n : ℝ) ^ D * Real.sqrt (D : ℝ) / Real.log (D : ℝ))
  have hC_pos : 0 < C := lt_of_lt_of_le hC₀_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun D hD2 ↦ ?_⟩
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hsqrt_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  have hlogD_ge : Real.log 2 ≤ Real.log (D : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hD2)
  have hlogD_pos : 0 < Real.log (D : ℝ) := lt_of_lt_of_le hlog2_pos hlogD_ge
  have hN_ge_one : (1 : ℝ) ≤ (boxMiddleLayerCard n D : ℝ) := by
    have hpos : 1 ≤ boxMiddleLayerCard n D := boxMiddleLayerCard_pos (by omega : 1 ≤ n) D
    exact_mod_cast hpos
  by_cases hD_big : D₀ ≤ D
  · obtain ⟨ℱ, hcard_ℱ, hsize_ℱ, hcov_ℱ⟩ := hD₀ D hD_big
    have hunion : (boxAntichainCount D n : ℝ) ≤
        (#ℱ : ℝ) * (2 : ℝ) ^ ((boxMiddleLayerCard n D : ℝ) * (1 + c' / Real.sqrt (D : ℝ))) := by
      rw [boxAntichainCount_def]
      exact Order.card_antichain_le_rpow_of_containers hsize_ℱ hcov_ℱ
    have hc'_le :
        c' / Real.sqrt (D : ℝ) ≤ (c' / Real.log 2) * Real.log (D : ℝ) / Real.sqrt (D : ℝ) := by
      rw [div_le_div_iff_of_pos_right hsqrt_pos]
      calc c' = c' / Real.log 2 * Real.log 2 := (div_mul_cancel₀ c' hlog2_pos.ne').symm
        _ ≤ c' / Real.log 2 * Real.log (D : ℝ) :=
            mul_le_mul_of_nonneg_left hlogD_ge (by positivity)
    have hC₀_le : C₀ ≤ C := le_max_left _ _
    calc (boxAntichainCount D n : ℝ)
        ≤ (#ℱ : ℝ) * (2 : ℝ) ^ ((boxMiddleLayerCard n D : ℝ) * (1 + c' / Real.sqrt (D : ℝ))) :=
          hunion
      _ ≤ (2 : ℝ) ^ (c * (boxMiddleLayerCard n D : ℝ) * Real.log (D : ℝ) / Real.sqrt (D : ℝ)) *
            (2 : ℝ) ^ ((boxMiddleLayerCard n D : ℝ) * (1 + c' / Real.sqrt (D : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard_ℱ (Real.rpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ (c * (boxMiddleLayerCard n D : ℝ) * Real.log (D : ℝ) / Real.sqrt (D : ℝ) +
            (boxMiddleLayerCard n D : ℝ) * (1 + c' / Real.sqrt (D : ℝ))) :=
          (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
      _ ≤ (2 : ℝ) ^ ((1 + C * Real.log (D : ℝ) / Real.sqrt (D : ℝ)) *
            (boxMiddleLayerCard n D : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have h1 :
              c * (boxMiddleLayerCard n D : ℝ) * Real.log (D : ℝ) / Real.sqrt (D : ℝ) +
                (boxMiddleLayerCard n D : ℝ) * (1 + c' / Real.sqrt (D : ℝ)) ≤
              (1 + C₀ * Real.log (D : ℝ) / Real.sqrt (D : ℝ)) * (boxMiddleLayerCard n D : ℝ) := by
            dsimp only [C₀]
            have hmul := mul_le_mul_of_nonneg_left hc'_le
              (by linarith : 0 ≤ (boxMiddleLayerCard n D : ℝ))
            have hrew : (1 + (c + c' / Real.log 2) * Real.log (D : ℝ) / Real.sqrt (D : ℝ)) *
                (boxMiddleLayerCard n D : ℝ) =
                c * (boxMiddleLayerCard n D : ℝ) * Real.log (D : ℝ) / Real.sqrt (D : ℝ) +
                  (boxMiddleLayerCard n D : ℝ) +
                  (boxMiddleLayerCard n D : ℝ) *
                    (c' / Real.log 2 * Real.log (D : ℝ) / Real.sqrt (D : ℝ)) := by ring
            linarith
          have h2 :
              (1 + C₀ * Real.log (D : ℝ) / Real.sqrt (D : ℝ)) * (boxMiddleLayerCard n D : ℝ) ≤
                (1 + C * Real.log (D : ℝ) / Real.sqrt (D : ℝ)) * (boxMiddleLayerCard n D : ℝ) := by
            gcongr
          exact h1.trans h2
  · have hD_mem : D ∈ Finset.Ico 2 D₀ := Finset.mem_Ico.mpr ⟨hD2, Nat.lt_of_not_ge hD_big⟩
    have hterm_le : (n : ℝ) ^ D * Real.sqrt (D : ℝ) / Real.log (D : ℝ) ≤ C := by
      refine le_trans ?_ (le_max_right _ _)
      refine Finset.single_le_sum
        (f := fun k : ℕ ↦ (n : ℝ) ^ k * Real.sqrt (k : ℝ) / Real.log (k : ℝ))
        (fun k hk ↦ ?_) hD_mem
      have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
      have hlogk : 0 < Real.log (k : ℝ) :=
        lt_of_lt_of_le hlog2_pos (Real.log_le_log (by norm_num) (by exact_mod_cast hk2))
      positivity
    have hpow_le : (n : ℝ) ^ D ≤ C * Real.log (D : ℝ) / Real.sqrt (D : ℝ) := by
      rw [div_le_iff₀ hlogD_pos] at hterm_le
      rw [le_div_iff₀ hsqrt_pos]
      linarith
    have hterm_nonneg : 0 ≤ C * Real.log (D : ℝ) / Real.sqrt (D : ℝ) := by positivity
    have hexp_le : ((n ^ D : ℕ) : ℝ) ≤
        (1 + C * Real.log (D : ℝ) / Real.sqrt (D : ℝ)) * (boxMiddleLayerCard n D : ℝ) := by
      push_cast
      nlinarith
    calc (boxAntichainCount D n : ℝ)
        ≤ ((2 ^ (n ^ D) : ℕ) : ℝ) := by exact_mod_cast boxAntichainCount_le_two_pow_pow D n
      _ = (2 : ℝ) ^ ((n ^ D : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
      _ ≤ (2 : ℝ) ^ ((1 + C * Real.log (D : ℝ) / Real.sqrt (D : ℝ)) *
            (boxMiddleLayerCard n D : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le

/-- **Shifted upper bound on box antichains** (`2 ≤ n`): there exists a constant $C > 0$ depending
only on $n$ such that for every $d \ge 2$,
$\mathcal{A}_{d + 1, n} \le 2^{(1 + C \log d / \sqrt{d}) N_{n, d + 1}}$. -/
theorem exists_boxAntichainCount_succ_le_two_rpow {n : ℕ} (hn : 2 ≤ n) :
    ∃ C > 0, ∀ d ≥ 2,
      (boxAntichainCount (d + 1) n : ℝ) ≤
        (2 : ℝ) ^ ((1 + C * Real.log (d : ℝ) / Real.sqrt (d : ℝ)) *
          (boxMiddleLayerCard n (d + 1) : ℝ)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_boxAntichainCount_le_two_rpow hn
  refine ⟨2 * C₀, by positivity, fun d hd2 ↦ ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd2_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
  have hlog_le : Real.log ((d + 1 : ℕ) : ℝ) ≤ 2 * Real.log (d : ℝ) := by
    have hsq : ((d + 1 : ℕ) : ℝ) ≤ (d : ℝ) ^ 2 := by push_cast; nlinarith
    calc Real.log ((d + 1 : ℕ) : ℝ)
        ≤ Real.log ((d : ℝ) ^ 2) := Real.log_le_log (by positivity) hsq
      _ = 2 * Real.log (d : ℝ) := by rw [Real.log_pow]; norm_num
  have hsqrt_le : Real.sqrt (d : ℝ) ≤ Real.sqrt ((d + 1 : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ d)
  have hfrac_le :
      Real.log ((d + 1 : ℕ) : ℝ) / Real.sqrt ((d + 1 : ℕ) : ℝ) ≤
        2 * Real.log (d : ℝ) / Real.sqrt (d : ℝ) := by
    calc Real.log ((d + 1 : ℕ) : ℝ) / Real.sqrt ((d + 1 : ℕ) : ℝ)
        ≤ (2 * Real.log (d : ℝ)) / Real.sqrt ((d + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hlog_le (Real.sqrt_nonneg _)
      _ ≤ (2 * Real.log (d : ℝ)) / Real.sqrt (d : ℝ) :=
          div_le_div_of_nonneg_left (by
            have : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by linarith)
            linarith) (Real.sqrt_pos.mpr hd_pos) hsqrt_le
  refine (hC₀ (d + 1) (by omega)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have hN_nonneg : (0 : ℝ) ≤ (boxMiddleLayerCard n (d + 1) : ℝ) := Nat.cast_nonneg _
  have hmul : C₀ * Real.log ((d + 1 : ℕ) : ℝ) / Real.sqrt ((d + 1 : ℕ) : ℝ) ≤
      2 * C₀ * Real.log (d : ℝ) / Real.sqrt (d : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hfrac_le hC₀_pos.le
    have hl : C₀ * (Real.log ((d + 1 : ℕ) : ℝ) / Real.sqrt ((d + 1 : ℕ) : ℝ)) =
        C₀ * Real.log ((d + 1 : ℕ) : ℝ) / Real.sqrt ((d + 1 : ℕ) : ℝ) := by ring
    have hr : C₀ * (2 * Real.log (d : ℝ) / Real.sqrt (d : ℝ)) =
        2 * C₀ * Real.log (d : ℝ) / Real.sqrt (d : ℝ) := by ring
    linarith
  have hinner :
      1 + C₀ * Real.log ((d + 1 : ℕ) : ℝ) / Real.sqrt ((d + 1 : ℕ) : ℝ) ≤
        1 + 2 * C₀ * Real.log (d : ℝ) / Real.sqrt (d : ℝ) := by linarith
  exact mul_le_mul_of_nonneg_right hinner hN_nonneg

/-- **Upper bound on high-dimensional partitions** (`2 ≤ n`): there exists a constant $C > 0$
depending only on $n$ such that for every $d \ge 2$,
$P_d(n) \le 2^{(1 + C \log d / \sqrt{d}) N_{n, d + 1}}$. -/
theorem exists_highDimPartitionCount_le_two_rpow {n : ℕ} (hn : 2 ≤ n) :
    ∃ C > 0, ∀ d ≥ 2,
      (highDimPartitionCount d n : ℝ) ≤
        (2 : ℝ) ^ ((1 + C * Real.log (d : ℝ) / Real.sqrt (d : ℝ)) *
          (boxMiddleLayerCard n (d + 1) : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_boxAntichainCount_succ_le_two_rpow hn
  refine ⟨C, hC_pos, fun d hd ↦ ?_⟩
  rw [← boxAntichainCount_succ_eq_highDimPartitionCount]
  exact hC d hd

private lemma boxMiddleLayerCard_two_dim (n : ℕ) : boxMiddleLayerCard n 2 = n := by
  rw [boxMiddleLayerCard_def]
  have hmid : ((n - 1) * 2) / 2 = n - 1 := Nat.mul_div_cancel (n - 1) (by decide : 0 < 2)
  rw [hmid]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have : IsEmpty (Fin 2 → Fin 0) := ⟨fun x ↦ Fin.elim0 (x 0)⟩
    rw [Finset.eq_empty_of_isEmpty (boxLayer 2 0 0), Finset.card_empty]
  · refine Finset.card_bij (t := (Finset.univ : Finset (Fin n))) (fun x _ ↦ x 0)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ |>.trans (by simp)
    · intro x hx y hy hxy
      have hrx : (x 0 : ℕ) + (x 1 : ℕ) = n - 1 := by
        simpa [mem_boxLayer_iff, boxRank_apply, Fin.sum_univ_two] using hx
      have hry : (y 0 : ℕ) + (y 1 : ℕ) = n - 1 := by
        simpa [mem_boxLayer_iff, boxRank_apply, Fin.sum_univ_two] using hy
      funext i
      fin_cases i
      · exact hxy
      · exact Fin.ext (by
          change (x 1 : ℕ) = (y 1 : ℕ)
          have h0 : (x 0 : ℕ) = (y 0 : ℕ) := congrArg Fin.val hxy
          omega)
    · intro a _
      let x : Fin 2 → Fin n := ![a, ⟨n - 1 - (a : ℕ), by omega⟩]
      refine ⟨x, ?_, rfl⟩
      rw [mem_boxLayer_iff, boxRank_apply, Fin.sum_univ_two]
      change (a : ℕ) + (n - 1 - (a : ℕ)) = n - 1
      have ha : (a : ℕ) ≤ n - 1 := Nat.le_sub_one_of_lt a.isLt
      omega

private lemma two_pow_lt_choose_two_mul {n : ℕ} (hn : 2 ≤ n) :
    2 ^ n < (2 * n).choose n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hsymm : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
      have h := Nat.choose_symm (n := 2 * k + 1) (k := k) (by omega)
      rwa [show 2 * k + 1 - k = k + 1 by omega] at h
    have hstep : (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1).choose k := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ, hsymm, ← two_mul]
    have hmono : (2 * k).choose k ≤ (2 * k + 1).choose k :=
      Nat.choose_le_choose k (Nat.le_succ (2 * k))
    calc 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
      _ < 2 * (2 * k).choose k := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ ≤ 2 * (2 * k + 1).choose k := Nat.mul_le_mul_left 2 hmono
      _ = (2 * (k + 1)).choose (k + 1) := hstep.symm

/-- Boundary sharpness at $D = 1$: for every `2 ≤ n` and every `C : ℝ`, the bound
$\mathcal{A}_{1, n} \le 2^{(1 + C \log 1 / \sqrt{1}) N_{n, 1}}$ fails because
$\mathcal{A}_{1, n} = n + 1 \ge 3$ while the right-hand side equals $2^1 = 2$. -/
theorem not_boxAntichainCount_le_two_rpow_at_one {n : ℕ} (hn : 2 ≤ n) (C : ℝ) :
    ¬ ((boxAntichainCount 1 n : ℝ) ≤
      (2 : ℝ) ^ ((1 + C * Real.log (1 : ℝ) / Real.sqrt (1 : ℝ)) *
        (boxMiddleLayerCard n 1 : ℝ))) := by
  rw [boxAntichainCount_one, boxMiddleLayerCard_one_dim (by omega : 1 ≤ n), Real.log_one]
  norm_num
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

/-- Boundary sharpness at $d = 1$: for every `2 ≤ n` and every `C : ℝ`, the shifted bound
$\mathcal{A}_{2, n} \le 2^{(1 + C \log 1 / \sqrt{1}) N_{n, 2}}$ fails because
$\mathcal{A}_{2, n} = \binom{2n}{n} > 2^n = 2^{N_{n, 2}}$. -/
theorem not_boxAntichainCount_succ_le_two_rpow_at_one {n : ℕ} (hn : 2 ≤ n) (C : ℝ) :
    ¬ ((boxAntichainCount (1 + 1) n : ℝ) ≤
      (2 : ℝ) ^ ((1 + C * Real.log (1 : ℝ) / Real.sqrt (1 : ℝ)) *
        (boxMiddleLayerCard n (1 + 1) : ℝ))) := by
  rw [show (1 + 1 : ℕ) = 2 by rfl, boxAntichainCount_two, boxMiddleLayerCard_two_dim,
    Real.log_one]
  simp only [mul_zero, zero_div, add_zero, one_mul, Real.rpow_natCast]
  have hlt : ((2 ^ n : ℕ) : ℝ) < ((2 * n).choose n : ℝ) := by
    exact_mod_cast two_pow_lt_choose_two_mul hn
  push_cast at hlt
  linarith

/-! ### 3. Asymptotics of box antichains and high-dimensional partitions $P_d(n)$ -/

private lemma tendsto_log_div_sqrt_nat :
    Tendsto (fun D : ℕ ↦ Real.log (D : ℝ) / Real.sqrt (D : ℝ)) atTop (𝓝 0) := by
  have hreal : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  refine (hreal.comp tendsto_natCast_atTop_atTop).congr fun D ↦ ?_
  simp only [Function.comp_apply, Real.sqrt_eq_rpow]

/-- Logarithmic middle-layer asymptotic for box antichains (`2 ≤ n`):
$\log_2 \mathcal{A}_{D, n} / N_{n, D} \to 1$ as $D \to \infty$. -/
theorem tendsto_logb_boxAntichainCount_div_boxMiddleLayerCard {n : ℕ} (hn : 2 ≤ n) :
    Tendsto
      (fun D : ℕ ↦ Real.logb 2 (boxAntichainCount D n : ℝ) / (boxMiddleLayerCard n D : ℝ))
      atTop (𝓝 1) := by
  obtain ⟨C, _, hC⟩ := exists_boxAntichainCount_le_two_rpow hn
  have hupper_lim :
      Tendsto (fun D : ℕ ↦ 1 + C * Real.log (D : ℝ) / Real.sqrt (D : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun D : ℕ ↦ C * (Real.log (D : ℝ) / Real.sqrt (D : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_log_div_sqrt_nat.const_mul C
    simpa [mul_div_assoc] using tendsto_const_nhds.add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
  · refine Eventually.of_forall fun D ↦ ?_
    have hN_pos : (0 : ℝ) < (boxMiddleLayerCard n D : ℝ) := by
      exact_mod_cast boxMiddleLayerCard_pos (by omega : 1 ≤ n) D
    have hpow_le : ((2 ^ boxMiddleLayerCard n D : ℕ) : ℝ) ≤ (boxAntichainCount D n : ℝ) := by
      exact_mod_cast two_pow_boxMiddleLayerCard_le_boxAntichainCount D n
    rw [le_div_iff₀ hN_pos, one_mul]
    calc (boxMiddleLayerCard n D : ℝ)
        = Real.logb 2 ((2 : ℝ) ^ boxMiddleLayerCard n D) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
      _ ≤ Real.logb 2 (boxAntichainCount D n : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (by simpa using hpow_le)
  · filter_upwards [eventually_ge_atTop 2] with D hD2
    have hN_pos : (0 : ℝ) < (boxMiddleLayerCard n D : ℝ) := by
      exact_mod_cast boxMiddleLayerCard_pos (by omega : 1 ≤ n) D
    have hA_pos : (0 : ℝ) < (boxAntichainCount D n : ℝ) := by
      have h1 : 1 ≤ boxAntichainCount D n :=
        (Nat.one_le_two_pow).trans (two_pow_boxMiddleLayerCard_le_boxAntichainCount D n)
      exact_mod_cast h1
    rw [div_le_iff₀ hN_pos]
    calc Real.logb 2 (boxAntichainCount D n : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ ((1 + C * Real.log (D : ℝ) / Real.sqrt (D : ℝ)) *
            (boxMiddleLayerCard n D : ℝ))) :=
          Real.logb_le_logb_of_le (by norm_num) hA_pos (hC D hD2)
      _ = (1 + C * Real.log (D : ℝ) / Real.sqrt (D : ℝ)) * (boxMiddleLayerCard n D : ℝ) := by
          rw [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)]

/-- Logarithmic middle-layer asymptotic for high-dimensional partitions (`2 ≤ n`):
$\log_2 P_d(n) / N_{n, d + 1} \to 1$ as $d \to \infty$. -/
theorem tendsto_logb_highDimPartitionCount_div_boxMiddleLayerCard {n : ℕ} (hn : 2 ≤ n) :
    Tendsto
      (fun d : ℕ ↦
        Real.logb 2 (highDimPartitionCount d n : ℝ) / (boxMiddleLayerCard n (d + 1) : ℝ))
      atTop (𝓝 1) := by
  have h := (tendsto_logb_boxAntichainCount_div_boxMiddleLayerCard hn).comp
    (tendsto_add_atTop_nat 1)
  refine h.congr fun d ↦ ?_
  simp only [Function.comp_apply, boxAntichainCount_succ_eq_highDimPartitionCount]

/-- **Sharp asymptotic enumeration of high-dimensional partitions** (`2 ≤ n`):
$\log_2 P_d(n) / \bigl(\sqrt{6 / (\pi (n^2 - 1)(d + 1))} \, n^{d + 1}\bigr) \to 1$ as
$d \to \infty$. -/
theorem tendsto_logb_highDimPartitionCount_div_clt {n : ℕ} (hn : 2 ≤ n) :
    Tendsto
      (fun d : ℕ ↦
        Real.logb 2 (highDimPartitionCount d n : ℝ) /
          (Real.sqrt (6 / (Real.pi * ((n : ℝ) ^ 2 - 1) * ((d : ℝ) + 1))) * (n : ℝ) ^ (d + 1)))
      atTop (𝓝 1) :=
  tendsto_div_of_tendsto_div_middleLayer hn
    (tendsto_logb_highDimPartitionCount_div_boxMiddleLayerCard hn)
    (tendsto_boxMiddleLayerCard_succ_div_clt hn)

private lemma eq_two_rpow_one_add_littleO_of_tendsto_logb_div {f S : ℕ → ℝ}
    (hf_pos : ∀ d, 0 < f d) (hS_pos : ∀ d, 0 < S d)
    (hlim : Tendsto (fun d : ℕ ↦ Real.logb 2 (f d) / S d) atTop (𝓝 1)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ d : ℕ, f d = (2 : ℝ) ^ ((1 + ε d) * S d) := by
  refine ⟨fun d ↦ Real.logb 2 (f d) / S d - 1, ?_, fun d ↦ ?_⟩
  · simpa only [sub_self] using hlim.sub_const 1
  · have hexp : (1 + (Real.logb 2 (f d) / S d - 1)) * S d = Real.logb 2 (f d) := by
      field_simp [(hS_pos d).ne']
      ring
    rw [hexp, Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) (hf_pos d)]

/-- **Exponential $1 + o_{d \to \infty}(1)$ representation of $P_d(n)$** (`2 ≤ n`): there exists
$\varepsilon : \mathbb{N} \to \mathbb{R}$ with $\varepsilon(d) \to 0$ such that for every $d$,
$P_d(n) = 2^{(1 + \varepsilon(d)) \sqrt{6 / (\pi (n^2 - 1)(d + 1))} \, n^{d + 1}}$. -/
theorem highDimPartitionCount_eq_two_rpow_one_add_littleO {n : ℕ} (hn : 2 ≤ n) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ d : ℕ, (highDimPartitionCount d n : ℝ) =
        (2 : ℝ) ^ ((1 + ε d) *
          (Real.sqrt (6 / (Real.pi * ((n : ℝ) ^ 2 - 1) * ((d : ℝ) + 1))) * (n : ℝ) ^ (d + 1))) :=
  eq_two_rpow_one_add_littleO_of_tendsto_logb_div
    (fun d ↦ by
      have h1 : 1 ≤ highDimPartitionCount d n :=
        Nat.one_le_two_pow.trans (two_pow_boxMiddleLayerCard_le_highDimPartitionCount d n)
      exact_mod_cast h1)
    (fun d ↦ by
      have hsub_pos : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := sq_sub_one_pos hn
      have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      positivity)
    (tendsto_logb_highDimPartitionCount_div_clt hn)

/-- Exact limit of $\log_2 P_d(n)$ divided by the unadjusted expression
$\sqrt{6 / ((d + 1) \pi)} \, n^d$ for fixed `2 ≤ n`: the ratio converges to
$n / \sqrt{n^2 - 1}$ as $d \to \infty$. -/
theorem tendsto_logb_highDimPartitionCount_div_paperFormula {n : ℕ} (hn : 2 ≤ n) :
    Tendsto
      (fun d : ℕ ↦
        Real.logb 2 (highDimPartitionCount d n : ℝ) /
          (Real.sqrt (6 / (((d : ℝ) + 1) * Real.pi)) * (n : ℝ) ^ d))
      atTop (𝓝 ((n : ℝ) / Real.sqrt ((n : ℝ) ^ 2 - 1))) :=
  tendsto_div_of_tendsto_div_middleLayer hn
    (tendsto_logb_highDimPartitionCount_div_boxMiddleLayerCard hn)
    (tendsto_boxMiddleLayerCard_succ_div_paperFormula hn)

/-- Constant-factor separation for `2 ≤ n`:
$\log_2 P_d(n) / \bigl(\sqrt{6 / ((d + 1)\pi)} \, n^d\bigr)$ does not converge to $1$ as
$d \to \infty$, since its true limit is $n / \sqrt{n^2 - 1} > 1$. -/
theorem not_tendsto_logb_highDimPartitionCount_div_paperFormula_one_of_ge_two
    {n : ℕ} (hn : 2 ≤ n) :
    ¬ Tendsto
      (fun d : ℕ ↦
        Real.logb 2 (highDimPartitionCount d n : ℝ) /
          (Real.sqrt (6 / (((d : ℝ) + 1) * Real.pi)) * (n : ℝ) ^ d))
      atTop (𝓝 1) := by
  intro h1
  have heq := tendsto_nhds_unique (tendsto_logb_highDimPartitionCount_div_paperFormula hn) h1
  linarith [one_lt_div_sqrt_sq_sub_one hn]

/-- Boundary separation at $n = 1$: since $P_d(1) = 2$ for every $d$, the ratio
$\log_2 P_d(1) / \bigl(\sqrt{6 / ((d + 1)\pi)} \cdot 1^d\bigr)$ diverges to $+\infty$ and does
not converge to $1$. -/
theorem not_tendsto_logb_highDimPartitionCount_div_paperFormula_one_at_one :
    ¬ Tendsto
      (fun d : ℕ ↦
        Real.logb 2 (highDimPartitionCount d 1 : ℝ) /
          (Real.sqrt (6 / (((d : ℝ) + 1) * Real.pi)) * (1 : ℝ) ^ d))
      atTop (𝓝 1) := by
  intro h1
  have hatTop :
      Tendsto
        (fun d : ℕ ↦
          Real.logb 2 (highDimPartitionCount d 1 : ℝ) /
            (Real.sqrt (6 / (((d : ℝ) + 1) * Real.pi)) * (1 : ℝ) ^ d))
        atTop atTop := by
    have hadd : Tendsto (fun d : ℕ ↦ (d : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hinner : Tendsto (fun d : ℕ ↦ ((d : ℝ) + 1) * Real.pi / 6) atTop atTop :=
      (hadd.atTop_mul_const Real.pi_pos).atTop_div_const (by norm_num : (0 : ℝ) < 6)
    refine (Real.tendsto_sqrt_atTop.comp hinner).congr fun d ↦ ?_
    simp only [Function.comp_apply, highDimPartitionCount_one_right, Nat.cast_ofNat, one_pow,
      mul_one, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    rw [one_div, ← Real.sqrt_inv, inv_div]
  have hev_lt : ∀ᶠ d : ℕ in atTop,
      Real.logb 2 (highDimPartitionCount d 1 : ℝ) /
        (Real.sqrt (6 / (((d : ℝ) + 1) * Real.pi)) * (1 : ℝ) ^ d) < 2 :=
    h1.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))
  have hev_ge : ∀ᶠ d : ℕ in atTop,
      (2 : ℝ) ≤ Real.logb 2 (highDimPartitionCount d 1 : ℝ) /
        (Real.sqrt (6 / (((d : ℝ) + 1) * Real.pi)) * (1 : ℝ) ^ d) :=
    hatTop.eventually (eventually_ge_atTop 2)
  obtain ⟨d, hlt, hge⟩ := (hev_lt.and hev_ge).exists
  linarith

/-! ### 4. Moshkovitz–Shapira / Fox–Pach–Sudakov–Suk Ramsey asymptotic -/

/-- Logarithmic middle-layer asymptotic for the $3$-uniform monotone-path Ramsey number
$N_3(d + 1, n)$ (`2 ≤ n`): $\log_2 N_3(d + 1, n) / N_{n, d + 1} \to 1$ as $d \to \infty$. -/
theorem tendsto_logb_monotonePathRamsey3_div_boxMiddleLayerCard {n : ℕ} (hn : 2 ≤ n) :
    Tendsto
      (fun d : ℕ ↦
        Real.logb 2 (monotonePathRamsey3 (d + 1) n : ℝ) / (boxMiddleLayerCard n (d + 1) : ℝ))
      atTop (𝓝 1) := by
  have hlower := tendsto_logb_highDimPartitionCount_div_boxMiddleLayerCard hn
  have hinv_zero :
      Tendsto (fun d : ℕ ↦ (1 : ℝ) / (boxMiddleLayerCard n (d + 1) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_boxMiddleLayerCard_atTop hn).comp (tendsto_add_atTop_nat 1))
  have hupper :
      Tendsto
        (fun d : ℕ ↦
          Real.logb 2 (highDimPartitionCount d n : ℝ) / (boxMiddleLayerCard n (d + 1) : ℝ) +
            1 / (boxMiddleLayerCard n (d + 1) : ℝ))
        atTop (𝓝 1) := by
    simpa using hlower.add hinv_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hupper (fun d ↦ ?_) (fun d ↦ ?_)
  · have hN_pos : (0 : ℝ) < (boxMiddleLayerCard n (d + 1) : ℝ) := by
      exact_mod_cast boxMiddleLayerCard_pos (by omega : 1 ≤ n) (d + 1)
    have hP_pos : (0 : ℝ) < (highDimPartitionCount d n : ℝ) := by
      have h1 : 1 ≤ highDimPartitionCount d n :=
        Nat.one_le_two_pow.trans (two_pow_boxMiddleLayerCard_le_highDimPartitionCount d n)
      exact_mod_cast h1
    rw [monotonePathRamsey3_succ_eq]
    refine div_le_div_of_nonneg_right ?_ hN_pos.le
    exact Real.logb_le_logb_of_le (by norm_num) hP_pos (by push_cast; linarith)
  · have hN_pos : (0 : ℝ) < (boxMiddleLayerCard n (d + 1) : ℝ) := by
      exact_mod_cast boxMiddleLayerCard_pos (by omega : 1 ≤ n) (d + 1)
    have hP_ge1 : (1 : ℝ) ≤ (highDimPartitionCount d n : ℝ) := by
      have h1 : 1 ≤ highDimPartitionCount d n :=
        Nat.one_le_two_pow.trans (two_pow_boxMiddleLayerCard_le_highDimPartitionCount d n)
      exact_mod_cast h1
    rw [monotonePathRamsey3_succ_eq, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hN_pos.le
    calc Real.logb 2 ((highDimPartitionCount d n + 1 : ℕ) : ℝ)
        ≤ Real.logb 2 (2 * (highDimPartitionCount d n : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (by push_cast; linarith)
      _ = Real.logb 2 2 + Real.logb 2 (highDimPartitionCount d n : ℝ) :=
          Real.logb_mul (by norm_num) (by linarith)
      _ = Real.logb 2 (highDimPartitionCount d n : ℝ) + 1 := by
          rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), add_comm]

/-- **Sharp asymptotic enumeration of $3$-uniform monotone-path Ramsey numbers** (`2 ≤ n`):
$\log_2 N_3(d + 1, n) / \bigl(\sqrt{6 / (\pi (n^2 - 1)(d + 1))} \, n^{d + 1}\bigr) \to 1$ as
$d \to \infty$. -/
theorem tendsto_logb_monotonePathRamsey3_div_clt {n : ℕ} (hn : 2 ≤ n) :
    Tendsto
      (fun d : ℕ ↦
        Real.logb 2 (monotonePathRamsey3 (d + 1) n : ℝ) /
          (Real.sqrt (6 / (Real.pi * ((n : ℝ) ^ 2 - 1) * ((d : ℝ) + 1))) * (n : ℝ) ^ (d + 1)))
      atTop (𝓝 1) :=
  tendsto_div_of_tendsto_div_middleLayer hn
    (tendsto_logb_monotonePathRamsey3_div_boxMiddleLayerCard hn)
    (tendsto_boxMiddleLayerCard_succ_div_clt hn)

/-- **Exponential $1 + o_{d \to \infty}(1)$ representation of $N_3(d + 1, n)$** (`2 ≤ n`): there
exists $\varepsilon : \mathbb{N} \to \mathbb{R}$ with $\varepsilon(d) \to 0$ such that for every
$d$, $N_3(d + 1, n) = 2^{(1 + \varepsilon(d)) \sqrt{6 / (\pi (n^2 - 1)(d + 1))} \, n^{d + 1}}$. -/
theorem monotonePathRamsey3_eq_two_rpow_one_add_littleO {n : ℕ} (hn : 2 ≤ n) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ d : ℕ, (monotonePathRamsey3 (d + 1) n : ℝ) =
        (2 : ℝ) ^ ((1 + ε d) *
          (Real.sqrt (6 / (Real.pi * ((n : ℝ) ^ 2 - 1) * ((d : ℝ) + 1))) * (n : ℝ) ^ (d + 1))) :=
  eq_two_rpow_one_add_littleO_of_tendsto_logb_div
    (fun d ↦ by rw [monotonePathRamsey3_succ_eq]; positivity)
    (fun d ↦ by
      have hsub_pos : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := sq_sub_one_pos hn
      have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      positivity)
    (tendsto_logb_monotonePathRamsey3_div_clt hn)

/-! ### 5. Concrete non-vacuity witness at $n = 2$ -/

/-- Concrete non-vacuity witness at `n = 2`, certifying the exact evaluations
$N_{2, 3} = 3$, $\mathcal{A}_{3, 2} = 20$, $P_2(2) = 20$, and $N_3(3, 2) = 21$ together with
active instantiations of the box-antichain upper bound and the sharp partition asymptotic. -/
theorem mainTheorems_witness_two :
    boxMiddleLayerCard 2 3 = 3 ∧
    boxAntichainCount 3 2 = 20 ∧
    highDimPartitionCount 2 2 = 20 ∧
    monotonePathRamsey3 3 2 = 21 ∧
    (∃ C > 0, ∀ D ≥ 2,
      (boxAntichainCount D 2 : ℝ) ≤
        (2 : ℝ) ^ ((1 + C * Real.log (D : ℝ) / Real.sqrt (D : ℝ)) *
          (boxMiddleLayerCard 2 D : ℝ))) ∧
    Tendsto
      (fun d : ℕ ↦
        Real.logb 2 (highDimPartitionCount d 2 : ℝ) /
          (Real.sqrt (6 / (Real.pi * ((2 : ℝ) ^ 2 - 1) * ((d : ℝ) + 1))) * (2 : ℝ) ^ (d + 1)))
      atTop (𝓝 1) :=
  ⟨by rw [boxMiddleLayerCard_two_left]; decide,
    boxAntichainCount_three_two,
    highDimPartitionCount_two_two,
    monotonePathRamsey3_three_two,
    exists_boxAntichainCount_le_two_rpow le_rfl,
    tendsto_logb_highDimPartitionCount_div_clt le_rfl⟩

/-- Direct concrete witness instantiating Lemma 2.3 (`Order.exists_posetContainers_real`) on the
$2$-dimensional Boolean box `Fin 2 → Fin 2` with `k = 1`, threshold `m = ![4, 2]`, and
supersaturation degree `d = ![1 / 4]`, yielding a nonempty container family `ℱ` of size at most
`11` whose members all have size at most `2` and cover every antichain in `Fin 2 → Fin 2`. -/
theorem exists_posetContainers_witness_fin_two_two :
    ∃ ℱ : Finset (Finset (Fin 2 → Fin 2)),
      ℱ.Nonempty ∧
      #ℱ ≤ 11 ∧
      (∀ A ∈ ℱ, (#A : ℝ) ≤ 2) ∧
      ∀ I : Finset (Fin 2 → Fin 2),
        IsAntichain (· ≤ ·) (I : Set (Fin 2 → Fin 2)) → ∃ A ∈ ℱ, I ⊆ A := by
  let m : Fin 2 → ℝ := ![(4 : ℝ), 2]
  let d : Fin 1 → ℝ := ![(1 / 4 : ℝ)]
  have hm0 : (Fintype.card (Fin 2 → Fin 2) : ℝ) ≤ m 0 := by
    simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, m,
      Matrix.cons_val_zero]
    norm_num
  have hm_nonneg : ∀ r : Fin 1, 0 ≤ m r.succ := fun r ↦ by
    fin_cases r
    change (0 : ℝ) ≤ 2
    norm_num
  have hd_pos : ∀ r : Fin 1, 0 < d r := fun r ↦ by
    fin_cases r
    change (0 : ℝ) < 1 / 4
    norm_num
  have hsuper : ∀ (r : Fin 1) (S : Finset (Fin 2 → Fin 2)),
      m r.succ < (#S : ℝ) → d r * (#S : ℝ) ≤ (#(Order.comparablePairs S) : ℝ) := by
    intro r S hS
    fin_cases r
    change (2 : ℝ) < (#S : ℝ) at hS
    change (1 / 4 : ℝ) * (#S : ℝ) ≤ (#(Order.comparablePairs S) : ℝ)
    have hS_not_anti : ¬ IsAntichain (· ≤ ·) (S : Set (Fin 2 → Fin 2)) := by
      intro hanti
      have hle : #S ≤ boxMiddleLayerCard 2 2 := card_antichain_le_boxMiddleLayerCard hanti
      have hmid : boxMiddleLayerCard 2 2 = 2 := by rw [boxMiddleLayerCard_two_left]; decide
      have hS_le : (#S : ℝ) ≤ 2 := by exact_mod_cast hmid ▸ hle
      linarith
    have hcp_ne : #(Order.comparablePairs S) ≠ 0 := fun h0 ↦
      hS_not_anti (Order.card_comparablePairs_eq_zero_iff_isAntichain.mp h0)
    have hcp_ge1 : (1 : ℝ) ≤ (#(Order.comparablePairs S) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hcp_ne
    have hS_le4 : (#S : ℝ) ≤ 4 := by
      have hcard : #S ≤ Fintype.card (Fin 2 → Fin 2) := Finset.card_le_univ S
      have h4 : Fintype.card (Fin 2 → Fin 2) = 4 := by
        norm_num [Fintype.card_pi, Fintype.card_fin]
      exact_mod_cast h4 ▸ hcard
    linarith
  obtain ⟨ℱ, hcard_ℱ, -, hsize_ℱ, hcov_ℱ⟩ :=
    Order.exists_posetContainers_real hm0 hm_nonneg hd_pos hsuper
  have hℱ_card : #ℱ ≤ 11 := by
    rw [Fin.prod_univ_one] at hcard_ℱ
    change #ℱ ≤ ∑ j ∈ Finset.range (⌊(⌊(4 : ℝ)⌋₊ : ℝ) / (2 * (1 / 4 : ℝ) + 1)⌋₊ + 1),
      ⌊(4 : ℝ)⌋₊.choose j at hcard_ℱ
    have hfl4 : ⌊(4 : ℝ)⌋₊ = 4 := (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)
    have hfl_div : ⌊(4 : ℝ) / (2 * (1 / 4 : ℝ) + 1)⌋₊ = 2 :=
      (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)
    rw [hfl4, Nat.cast_ofNat, hfl_div] at hcard_ℱ
    exact hcard_ℱ.trans (by decide)
  have hℱ_size : ∀ A ∈ ℱ, (#A : ℝ) ≤ 2 := fun A hA ↦ by
    have h := (hsize_ℱ A hA).1
    change (#A : ℝ) ≤ (![(4 : ℝ), 2] : Fin 2 → ℝ) 1 at h
    simpa using h
  obtain ⟨A₀, hA₀, -⟩ := hcov_ℱ ∅ (by simp)
  exact ⟨ℱ, ⟨A₀, hA₀⟩, hℱ_card, hℱ_size, hcov_ℱ⟩

end Papers.arxiv_2112_02436
