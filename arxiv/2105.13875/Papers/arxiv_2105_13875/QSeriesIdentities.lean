module

/- Source paper attribution (adapted work):
   Adapted from: Prabh Simrat Kaur, Subhash Chand Bhoria, Pramod Eyyunni, and Bibekananda Maji,
   "Minimal excludant over partitions into distinct parts", arXiv:2105.13875,
   https://arxiv.org/abs/2105.13875. Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology

import PaperLib.Analysis.QCalculus.QBinomial
import PaperLib.Analysis.QCalculus.QGauss
import PaperLib.Analysis.QCalculus.Summation
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ramanujan's $\sigma(q)$, $\sigma^*(q)$, and $q$-Series Identities

This module defines Ramanujan's $q$-series $\sigma(q)$ and $\sigma^*(q)$ analytically over any
complete normed field $\mathbb{K}$ (for $\lVert q \rVert < 1$, specializing to $\mathbb{R}$ and
$\mathbb{C}$), together with Uncu's formal power series
$U(q) = (-q; q)_\infty \sum_{n=0}^{\infty} \frac{(-1)^n q^{\binom{n+1}{2}}}{(-q; q)_n}$ and its
integer coefficient sequence $U(n)$.

It establishes the exact $q$-series telescoping and transformation identities used in the proofs
of the main generating-function theorems of Kaur--Bhoria--Eyyunni--Maji:
- the telescoping identity
  $\sum_{m=1}^{\infty} \frac{m q^{\binom{m}{2}}}{(-q; q)_m} = \sigma(q)$,
- the alternating telescoping identity
  $\sum_{n=0}^{\infty} \frac{q^{\binom{2n+1}{2}}}{(-q; q)_{2n+1}} =
   \sum_{n=0}^{\infty} \frac{(-1)^n q^{\binom{n+1}{2}}}{(-q; q)_n}$,
- the minimal-odd-excludant telescoping identity
  $\sum_{n=0}^{\infty} \frac{(2n+1) q^{n^2}}{(-q; q^2)_{n+1}} = 1 + \sigma^*(-q)$,
- Chern's identity
  $\sum_{n=1}^{\infty} \frac{q^{n^2}}{(-q; q^2)_n} =
   \sum_{n=1}^{\infty} (-1)^{n-1} q^n (q^2; q^2)_{n-1}$,
- Euler's infinite-product identities $(-q; q)_\infty = (q^2; q^2)_\infty / (q; q)_\infty$ and
  $(-q; q)_\infty = 1 / (q; q^2)_\infty$.

## Main declarations

- `Papers.arxiv_2105_13875.ramanujanSigma`, `Papers.arxiv_2105_13875.ramanujanSigmaStar`:
  analytic Ramanujan $q$-series $\sigma(q)$ and $\sigma^*(q)$.
- `Papers.arxiv_2105_13875.tsum_succ_mul_pow_tri_div_qPochhammer_eq_ramanujanSigma`:
  telescoping identity for $\sigma(q)$.
- `Papers.arxiv_2105_13875.tsum_pow_tri_two_mul_div_qPochhammer_eq_alternating`:
  alternating telescoping identity for $a_d(n)$ and $U(n)$.
- `Papers.arxiv_2105_13875.tsum_odd_mul_pow_sq_div_qPochhammer_eq`,
  `Papers.arxiv_2105_13875.tsum_pow_sq_div_qPochhammer_eq_tsum_neg_one_pow_mul_qPochhammer`:
  identities for $\sigma_d\mathrm{moex}(n)$ and $\sigma^*(-q)$.
- `Papers.arxiv_2105_13875.uncuSeries`, `Papers.arxiv_2105_13875.uncuCoeff`:
  formal power series and integer coefficient sequence $U(n)$ from Uncu's theorem.

## Source correspondence

Corresponds to Sections 2 and 4 of `main.tex`
(`arXiv:2105.13875`):
- `\eqref{sigma(q)}`: `Papers.arxiv_2105_13875.ramanujanSigma`.
- Section 2 ($\sigma^*(q)$): `Papers.arxiv_2105_13875.ramanujanSigmaStar`.
- Section 2 ($U(n)$): `Papers.arxiv_2105_13875.uncuSeries`,
  `Papers.arxiv_2105_13875.uncuCoeff`.
- Section 4.1 (lines 517--523):
  `Papers.arxiv_2105_13875.tsum_succ_mul_pow_tri_div_qPochhammer_eq_ramanujanSigma`.
- Section 4.3 (lines 720--726):
  `Papers.arxiv_2105_13875.tsum_pow_tri_two_mul_div_qPochhammer_eq_alternating`.
- Section 4.3 (lines 756--765):
  `Papers.arxiv_2105_13875.tsum_odd_mul_pow_sq_div_qPochhammer_eq`,
  `Papers.arxiv_2105_13875.tsum_pow_sq_div_qPochhammer_eq_tsum_neg_one_pow_mul_qPochhammer`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_13875

open Filter
open scoped Topology BigOperators PowerSeries PowerSeries.WithPiTopology

/-! ### Private Arithmetic & Analytic Bounds -/

private lemma two_mul_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private lemma tri_succ (n : ℕ) : (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
  have h1 := two_mul_tri n
  have h2 := two_mul_tri (n + 1)
  have h3 : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
  omega

private lemma le_tri (n : ℕ) : n ≤ n * (n + 1) / 2 := by
  have h := two_mul_tri n
  rcases n with _ | k
  · simp
  · nlinarith

private lemma norm_sq_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero

private lemma norm_natCast_le_real {𝕜 : Type*} [NormedField 𝕜] (m : ℕ) :
    ‖(m : 𝕜)‖ ≤ (m : ℝ) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    exact (norm_add_le (k : 𝕜) 1).trans (by rw [norm_one]; linarith)

private lemma neg_one_pow_mul_neg_pow_sq {𝕜 : Type*} [CommRing 𝕜] (q : 𝕜) (n : ℕ) :
    (-1 : 𝕜) ^ (n + 1) * (-q) ^ ((n + 1) ^ 2) = q ^ ((n + 1) ^ 2) := by
  have hneg : -q = (-1 : 𝕜) * q := by ring
  rw [hneg, mul_pow, ← mul_assoc, ← pow_add]
  have heven : Even ((n + 1) + (n + 1) ^ 2) := by
    have : (n + 1) + (n + 1) ^ 2 = (n + 1) * (n + 2) := by ring
    rw [this]; exact Nat.even_mul_succ_self (n + 1)
  rw [heven.neg_one_pow, one_mul]

private lemma qPochhammer_ne_zero_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {a q : 𝕜}
    (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) (n : ℕ) : TauCeti.qPochhammer a q n ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro k _ h1
  have hnorm : ‖a * q ^ k‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt ha
  have h1' : ‖a * q ^ k‖ = 1 := by rw [h1, norm_one]
  linarith

private lemma exists_bound_inv_qPochhammer {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {a q : 𝕜} (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖(TauCeti.qPochhammer a q n)⁻¹‖ ≤ C := by
  have hinf_ne : TauCeti.qPochhammerInf a q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ha
  have htend : Tendsto (fun n ↦ ‖(TauCeti.qPochhammer a q n)⁻¹‖) atTop
      (𝓝 ‖(TauCeti.qPochhammerInf a q)⁻¹‖) :=
    ((TauCeti.tendsto_qPochhammer hq a).inv₀ hinf_ne).norm
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) 1 one_pos
  let B : ℝ := max (‖(TauCeti.qPochhammerInf a q)⁻¹‖ + 1)
    ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      fun n ↦ ‖(TauCeti.qPochhammer a q n)⁻¹‖)
  refine ⟨B, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun n ↦ ?_⟩
  by_cases hn : n < N + 1
  · exact (Finset.le_sup' (f := fun n ↦ ‖(TauCeti.qPochhammer a q n)⁻¹‖)
      (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
  · have hge : N ≤ n := by omega
    have hdist := hN n hge
    rw [Real.dist_eq, abs_lt] at hdist
    exact (by linarith : ‖(TauCeti.qPochhammer a q n)⁻¹‖ ≤
      ‖(TauCeti.qPochhammerInf a q)⁻¹‖ + 1).trans (le_max_left _ _)

private lemma norm_qPochhammer_le_exp {𝕜 : Type*} [NormedField 𝕜] (a : 𝕜) {q : 𝕜}
    (hq : ‖q‖ < 1) (n : ℕ) :
    ‖TauCeti.qPochhammer a q n‖ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) :=
  QCalculus.norm_qPochhammer_le_exp a hq n

/-! ### Analytic Ramanujan $q$-Series $\sigma(q)$ and $\sigma^*(q)$ -/

section AnalyticDefs

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Ramanujan's $q$-series $\sigma(q) := \sum_{n=0}^{\infty} \frac{q^{n(n+1)/2}}{(-q; q)_n}$
over a normed field `𝕜`. -/
@[expose]
noncomputable def ramanujanSigma (q : 𝕜) : 𝕜 :=
  ∑' n : ℕ, q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer (-q) q n

/-- Definitional unfolding of `Papers.arxiv_2105_13875.ramanujanSigma`. -/
theorem ramanujanSigma_def (q : 𝕜) :
    ramanujanSigma q = ∑' n : ℕ, q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer (-q) q n := rfl

/-- Evaluation of `ramanujanSigma` at `q = 0`: $\sigma(0) = 1$. -/
@[simp]
theorem ramanujanSigma_zero : ramanujanSigma (0 : 𝕜) = 1 := by
  rw [ramanujanSigma_def, tsum_eq_single 0]
  · simp
  · intro n hn
    have hpos : 0 < n * (n + 1) / 2 := (Nat.pos_of_ne_zero hn).trans_le (le_tri n)
    simp [zero_pow hpos.ne']

/-- Ramanujan's companion $q$-series
$\sigma^*(q) := 2 \sum_{n=1}^{\infty} \frac{(-1)^n q^{n^2}}{(q; q^2)_n}$ over a normed field
`𝕜`. -/
@[expose]
noncomputable def ramanujanSigmaStar (q : 𝕜) : 𝕜 :=
  2 * ∑' n : ℕ, (-1 : 𝕜) ^ (n + 1) * q ^ ((n + 1) ^ 2) / TauCeti.qPochhammer q (q ^ 2) (n + 1)

/-- Definitional unfolding of `Papers.arxiv_2105_13875.ramanujanSigmaStar`. -/
theorem ramanujanSigmaStar_def (q : 𝕜) :
    ramanujanSigmaStar q =
      2 * ∑' n : ℕ, (-1 : 𝕜) ^ (n + 1) * q ^ ((n + 1) ^ 2) /
        TauCeti.qPochhammer q (q ^ 2) (n + 1) := rfl

/-- Evaluation of `ramanujanSigmaStar` at `q = 0`: $\sigma^*(0) = 0$. -/
@[simp]
theorem ramanujanSigmaStar_zero : ramanujanSigmaStar (0 : 𝕜) = 0 := by
  rw [ramanujanSigmaStar_def]
  simp

/-- Evaluation of $\sigma^*(-q)$:
$\sigma^*(-q) = 2 \sum_{n=1}^{\infty} \frac{q^{n^2}}{(-q; q^2)_n}$. -/
theorem ramanujanSigmaStar_neg (q : 𝕜) :
    ramanujanSigmaStar (-q) =
      2 * ∑' n : ℕ, q ^ ((n + 1) ^ 2) / TauCeti.qPochhammer (-q) (q ^ 2) (n + 1) := by
  rw [ramanujanSigmaStar_def]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [neg_sq, neg_one_pow_mul_neg_pow_sq]

end AnalyticDefs

section AnalyticComplete

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Absolute summability of the terms of $\sigma(q)$ for $\lVert q \rVert < 1$. -/
theorem summable_ramanujanSigma_term {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer (-q) q n := by
  obtain ⟨C, _, hC⟩ := exists_bound_inv_qPochhammer (a := -q) (by simpa using hq) hq
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C) fun n ↦ ?_
  rw [div_eq_mul_inv, norm_mul, norm_pow, mul_comm C]
  exact mul_le_mul (pow_le_pow_of_le_one (norm_nonneg q) hq.le (le_tri n))
    (hC n) (norm_nonneg _) (pow_nonneg (norm_nonneg q) n)

private lemma summable_nat_mul_pow_tri_div {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      ((n + 1 : ℕ) : 𝕜) * q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer (-q) q n := by
  obtain ⟨C, _, hC⟩ := exists_bound_inv_qPochhammer (a := -q) (by simpa using hq) hq
  have hgeom : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖q‖ ^ n := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := ‖q‖)
      (by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg q)] using hq)
    have h0 := summable_geometric_of_lt_one (norm_nonneg q) hq
    simpa [pow_one, add_mul, Nat.cast_add, Nat.cast_one] using h1.add h0
  refine Summable.of_norm_bounded (hgeom.mul_left C) fun n ↦ ?_
  rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow, mul_comm C]
  exact mul_le_mul (mul_le_mul (norm_natCast_le_real (n + 1))
    (pow_le_pow_of_le_one (norm_nonneg q) hq.le (le_tri n))
    (pow_nonneg (norm_nonneg q) _) (Nat.cast_nonneg _))
    (hC n) (norm_nonneg _) (by positivity)

/-- **Telescoping identity for $\sigma(q)$** (First proof of Theorem `\ref{sigma_d_mex}`,
lines 517--523): for $\lVert q \rVert < 1$,
$$\sum_{n=0}^{\infty} \frac{(n + 1) q^{n(n+1)/2}}{(-q; q)_{n+1}} = \sigma(q).$$ -/
theorem tsum_succ_mul_pow_tri_div_qPochhammer_eq_ramanujanSigma {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((n + 1 : ℕ) : 𝕜) * q ^ (n * (n + 1) / 2) /
        TauCeti.qPochhammer (-q) q (n + 1)) = ramanujanSigma q := by
  have h1 := summable_nat_mul_pow_tri_div hq
  have h2 : Summable fun n : ℕ ↦
      (n : 𝕜) * q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer (-q) q n := by
    refine (h1.sub (summable_ramanujanSigma_term hq)).congr fun n ↦ ?_
    push_cast; ring
  have hshift : (∑' n : ℕ, (n : 𝕜) * q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer (-q) q n) =
      ∑' n : ℕ, ((n + 1 : ℕ) : 𝕜) * q ^ ((n + 1) * (n + 2) / 2) /
        TauCeti.qPochhammer (-q) q (n + 1) := by
    rw [h2.tsum_eq_zero_add]; simp
  have h2_shift : Summable fun n : ℕ ↦
      ((n + 1 : ℕ) : 𝕜) * q ^ ((n + 1) * (n + 2) / 2) /
        TauCeti.qPochhammer (-q) q (n + 1) :=
    (summable_nat_add_iff 1).mpr h2
  rw [ramanujanSigma_def]
  calc (∑' n : ℕ, ((n + 1 : ℕ) : 𝕜) * q ^ (n * (n + 1) / 2) /
          TauCeti.qPochhammer (-q) q (n + 1))
      = ∑' n : ℕ, (((n + 1 : ℕ) : 𝕜) * q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer (-q) q n -
          ((n + 1 : ℕ) : 𝕜) * q ^ ((n + 1) * (n + 2) / 2) /
            TauCeti.qPochhammer (-q) q (n + 1)) := by
          refine tsum_congr fun n ↦ ?_
          have hqp : TauCeti.qPochhammer (-q) q (n + 1) =
              TauCeti.qPochhammer (-q) q n * (1 + q ^ (n + 1)) := by
            rw [TauCeti.qPochhammer_succ, neg_mul, sub_neg_eq_add, pow_succ']
          have hne1 : TauCeti.qPochhammer (-q) q n ≠ 0 :=
            qPochhammer_ne_zero_of_norm_lt_one (by simpa using hq) hq n
          have hne2 : 1 + q ^ (n + 1) ≠ 0 := by
            intro h0
            have : ‖q ^ (n + 1)‖ = 1 := by
              rw [show q ^ (n + 1) = -1 by linear_combination h0, norm_neg, norm_one]
            rw [norm_pow] at this
            exact (pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)).ne this
          rw [hqp, tri_succ, eq_sub_iff_add_eq]
          have hmul : (((n + 1 : ℕ) : 𝕜) * q ^ (n * (n + 1) / 2) /
                (TauCeti.qPochhammer (-q) q n * (1 + q ^ (n + 1))) +
              ((n + 1 : ℕ) : 𝕜) * q ^ (n * (n + 1) / 2 + (n + 1)) /
                (TauCeti.qPochhammer (-q) q n * (1 + q ^ (n + 1)))) =
              ((n + 1 : ℕ) : 𝕜) * q ^ (n * (n + 1) / 2) * (1 + q ^ (n + 1)) /
                (TauCeti.qPochhammer (-q) q n * (1 + q ^ (n + 1))) := by
            rw [← add_div, pow_add]; congr 1; ring
          rw [hmul, mul_div_mul_right _ _ hne2]
    _ = (∑' n : ℕ, ((n + 1 : ℕ) : 𝕜) * q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer (-q) q n) -
          (∑' n : ℕ, ((n + 1 : ℕ) : 𝕜) * q ^ ((n + 1) * (n + 2) / 2) /
            TauCeti.qPochhammer (-q) q (n + 1)) := h1.tsum_sub h2_shift
    _ = (∑' n : ℕ, ((n + 1 : ℕ) : 𝕜) * q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer (-q) q n) -
          (∑' n : ℕ, (n : 𝕜) * q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer (-q) q n) := by
          rw [hshift]
    _ = ∑' n : ℕ, (((n + 1 : ℕ) : 𝕜) * q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer (-q) q n -
          (n : 𝕜) * q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer (-q) q n) :=
          (h1.tsum_sub h2).symm
    _ = ∑' n : ℕ, q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer (-q) q n := by
          refine tsum_congr fun n ↦ ?_
          push_cast; ring

/-- Summability of the alternating series $\sum_{n=0}^{\infty} \frac{(-1)^n q^{\binom{n+1}{2}}}
{(-q; q)_n}$ for $\lVert q \rVert < 1$. -/
theorem summable_alternating_tri_div_qPochhammer {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (-1 : 𝕜) ^ n * q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer (-q) q n := by
  obtain ⟨C, _, hC⟩ := exists_bound_inv_qPochhammer (a := -q) (by simpa using hq) hq
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C) fun n ↦ ?_
  rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow, mul_comm C]
  exact mul_le_mul (pow_le_pow_of_le_one (norm_nonneg q) hq.le (le_tri n))
    (hC n) (norm_nonneg _) (pow_nonneg (norm_nonneg q) n)

omit [CompleteSpace 𝕜] in
private lemma alternating_tri_pair {q : 𝕜} (hq : ‖q‖ < 1) (n : ℕ) :
    q ^ ((2 * n) * (2 * n + 1) / 2) / TauCeti.qPochhammer (-q) q (2 * n + 1) =
      (-1 : 𝕜) ^ (2 * n) * q ^ ((2 * n) * (2 * n + 1) / 2) / TauCeti.qPochhammer (-q) q (2 * n) +
      (-1 : 𝕜) ^ (2 * n + 1) * q ^ ((2 * n + 1) * (2 * n + 2) / 2) /
        TauCeti.qPochhammer (-q) q (2 * n + 1) := by
  have hqp : TauCeti.qPochhammer (-q) q (2 * n + 1) =
      TauCeti.qPochhammer (-q) q (2 * n) * (1 + q ^ (2 * n + 1)) := by
    rw [TauCeti.qPochhammer_succ, neg_mul, sub_neg_eq_add, pow_succ']
  have hne2 : 1 + q ^ (2 * n + 1) ≠ 0 := by
    intro h0
    have : ‖q ^ (2 * n + 1)‖ = 1 := by
      rw [show q ^ (2 * n + 1) = -1 by linear_combination h0, norm_neg, norm_one]
    rw [norm_pow] at this
    exact (pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero _)).ne this
  have heven : (-1 : 𝕜) ^ (2 * n) = 1 := Even.neg_one_pow ⟨n, by ring⟩
  have hodd : (-1 : 𝕜) ^ (2 * n + 1) = -1 := Odd.neg_one_pow ⟨n, rfl⟩
  rw [heven, hodd, one_mul, neg_one_mul, tri_succ (2 * n), hqp, neg_div, ← sub_eq_add_neg,
    eq_sub_iff_add_eq]
  have hmul : (q ^ (2 * n * (2 * n + 1) / 2) /
        (TauCeti.qPochhammer (-q) q (2 * n) * (1 + q ^ (2 * n + 1))) +
      q ^ (2 * n * (2 * n + 1) / 2 + (2 * n + 1)) /
        (TauCeti.qPochhammer (-q) q (2 * n) * (1 + q ^ (2 * n + 1)))) =
      q ^ (2 * n * (2 * n + 1) / 2) * (1 + q ^ (2 * n + 1)) /
        (TauCeti.qPochhammer (-q) q (2 * n) * (1 + q ^ (2 * n + 1))) := by
    rw [← add_div, pow_add]; congr 1; ring
  rw [hmul, mul_div_mul_right _ _ hne2]

/-- **Alternating telescoping identity for $a_d(n)$** (Proof of Theorem `\ref{a_d(n)}`,
lines 720--726): for $\lVert q \rVert < 1$,
$$\sum_{n=0}^{\infty} \frac{q^{\binom{2n+1}{2}}}{(-q; q)_{2n+1}} =
  \sum_{n=0}^{\infty} \frac{(-1)^n q^{\binom{n+1}{2}}}{(-q; q)_n}.$$ -/
theorem tsum_pow_tri_two_mul_div_qPochhammer_eq_alternating {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ ((2 * n) * (2 * n + 1) / 2) / TauCeti.qPochhammer (-q) q (2 * n + 1)) =
      ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer (-q) q n := by
  let g : ℕ → 𝕜 := fun n ↦
    (-1 : 𝕜) ^ n * q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer (-q) q n
  have hg : Summable g := summable_alternating_tri_div_qPochhammer hq
  have hev : Summable fun n : ℕ ↦ g (2 * n) :=
    hg.comp_injective fun a b hab ↦ by omega
  have hod : Summable fun n : ℕ ↦ g (2 * n + 1) :=
    hg.comp_injective fun a b hab ↦ by omega
  have hpair : ∀ n : ℕ,
      q ^ ((2 * n) * (2 * n + 1) / 2) / TauCeti.qPochhammer (-q) q (2 * n + 1) =
        g (2 * n) + g (2 * n + 1) := alternating_tri_pair hq
  calc (∑' n : ℕ, q ^ ((2 * n) * (2 * n + 1) / 2) / TauCeti.qPochhammer (-q) q (2 * n + 1))
      = ∑' n : ℕ, (g (2 * n) + g (2 * n + 1)) := tsum_congr hpair
    _ = (∑' n : ℕ, g (2 * n)) + (∑' n : ℕ, g (2 * n + 1)) := hev.tsum_add hod
    _ = ∑' n : ℕ, g n := tsum_even_add_odd hev hod

/-- Summability of the terms of $\sigma^*(q)$ for $\lVert q \rVert < 1$. -/
theorem summable_ramanujanSigmaStar_term {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      (-1 : 𝕜) ^ (n + 1) * q ^ ((n + 1) ^ 2) / TauCeti.qPochhammer q (q ^ 2) (n + 1) := by
  have hq2 := norm_sq_lt_one hq
  obtain ⟨C, _, hC⟩ := exists_bound_inv_qPochhammer hq hq2
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C) fun n ↦ ?_
  rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow, mul_comm C]
  exact mul_le_mul (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith))
    (hC (n + 1)) (norm_nonneg _) (pow_nonneg (norm_nonneg q) n)

/-- Summability of $\frac{q^{(n+1)^2}}{(-q; q^2)_{n+1}}$ for $\lVert q \rVert < 1$. -/
theorem summable_pow_sq_div_qPochhammer_neg {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ q ^ ((n + 1) ^ 2) / TauCeti.qPochhammer (-q) (q ^ 2) (n + 1) := by
  have h := summable_ramanujanSigmaStar_term (q := -q) (by simpa using hq)
  refine h.congr fun n ↦ ?_
  rw [neg_sq, neg_one_pow_mul_neg_pow_sq]

/-- **Minimal-odd-excludant telescoping identity** (Proof of Theorem `\ref{Sigma_d_MOEX}`,
lines 756--760): for $\lVert q \rVert < 1$,
$$\sum_{n=0}^{\infty} \frac{(2n + 1) q^{n^2}}{(-q; q^2)_{n+1}} =
  1 + 2 \sum_{n=1}^{\infty} \frac{q^{n^2}}{(-q; q^2)_n} = 1 + \sigma^*(-q).$$ -/
theorem tsum_odd_mul_pow_sq_div_qPochhammer_eq {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((2 * n + 1 : ℕ) : 𝕜) * q ^ (n ^ 2) / TauCeti.qPochhammer (-q) (q ^ 2) (n + 1)) =
      1 + 2 * ∑' n : ℕ, q ^ ((n + 1) ^ 2) / TauCeti.qPochhammer (-q) (q ^ 2) (n + 1) := by
  have hq2 := norm_sq_lt_one hq
  obtain ⟨C, _, hC⟩ := exists_bound_inv_qPochhammer (a := -q) (by simpa using hq) hq2
  have hgeom : Summable fun n : ℕ ↦ ((2 * n + 1 : ℕ) : ℝ) * ‖q‖ ^ n := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := ‖q‖)
      (by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg q)] using hq)
    have h0 := summable_geometric_of_lt_one (norm_nonneg q) hq
    simpa [pow_one, add_mul, mul_assoc, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one] using (h1.mul_left 2).add h0
  have h1 : Summable fun n : ℕ ↦
      ((2 * n + 1 : ℕ) : 𝕜) * q ^ (n ^ 2) / TauCeti.qPochhammer (-q) (q ^ 2) n := by
    refine Summable.of_norm_bounded (hgeom.mul_left C) fun n ↦ ?_
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow, mul_comm C]
    exact mul_le_mul (mul_le_mul (norm_natCast_le_real (2 * n + 1))
      (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith))
      (pow_nonneg (norm_nonneg q) _) (Nat.cast_nonneg _))
      (hC n) (norm_nonneg _) (by positivity)
  have h2 : Summable fun n : ℕ ↦
      ((2 * n + 1 : ℕ) : 𝕜) * q ^ ((n + 1) ^ 2) / TauCeti.qPochhammer (-q) (q ^ 2) (n + 1) := by
    refine Summable.of_norm_bounded (hgeom.mul_left C) fun n ↦ ?_
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow, mul_comm C]
    exact mul_le_mul (mul_le_mul (norm_natCast_le_real (2 * n + 1))
      (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith))
      (pow_nonneg (norm_nonneg q) _) (Nat.cast_nonneg _))
      (hC (n + 1)) (norm_nonneg _) (by positivity)
  have h1_tail : Summable fun n : ℕ ↦
      ((2 * (n + 1) + 1 : ℕ) : 𝕜) * q ^ ((n + 1) ^ 2) /
        TauCeti.qPochhammer (-q) (q ^ 2) (n + 1) :=
    (summable_nat_add_iff 1).mpr h1
  calc (∑' n : ℕ, ((2 * n + 1 : ℕ) : 𝕜) * q ^ (n ^ 2) /
          TauCeti.qPochhammer (-q) (q ^ 2) (n + 1))
      = ∑' n : ℕ, (((2 * n + 1 : ℕ) : 𝕜) * q ^ (n ^ 2) / TauCeti.qPochhammer (-q) (q ^ 2) n -
          ((2 * n + 1 : ℕ) : 𝕜) * q ^ ((n + 1) ^ 2) /
            TauCeti.qPochhammer (-q) (q ^ 2) (n + 1)) := by
          refine tsum_congr fun n ↦ ?_
          have hqp : TauCeti.qPochhammer (-q) (q ^ 2) (n + 1) =
              TauCeti.qPochhammer (-q) (q ^ 2) n * (1 + q ^ (2 * n + 1)) := by
            rw [TauCeti.qPochhammer_succ, neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_succ']
          have hne2 : 1 + q ^ (2 * n + 1) ≠ 0 := by
            intro h0
            have : ‖q ^ (2 * n + 1)‖ = 1 := by
              rw [show q ^ (2 * n + 1) = -1 by linear_combination h0, norm_neg, norm_one]
            rw [norm_pow] at this
            exact (pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero _)).ne this
          have hsq : (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
          rw [hqp, hsq, eq_sub_iff_add_eq]
          have hmul : (((2 * n + 1 : ℕ) : 𝕜) * q ^ n ^ 2 /
                (TauCeti.qPochhammer (-q) (q ^ 2) n * (1 + q ^ (2 * n + 1))) +
              ((2 * n + 1 : ℕ) : 𝕜) * q ^ (n ^ 2 + (2 * n + 1)) /
                (TauCeti.qPochhammer (-q) (q ^ 2) n * (1 + q ^ (2 * n + 1)))) =
              ((2 * n + 1 : ℕ) : 𝕜) * q ^ n ^ 2 * (1 + q ^ (2 * n + 1)) /
                (TauCeti.qPochhammer (-q) (q ^ 2) n * (1 + q ^ (2 * n + 1))) := by
            rw [← add_div, pow_add]; congr 1; ring
          rw [hmul, mul_div_mul_right _ _ hne2]
    _ = (∑' n : ℕ, ((2 * n + 1 : ℕ) : 𝕜) * q ^ (n ^ 2) / TauCeti.qPochhammer (-q) (q ^ 2) n) -
          (∑' n : ℕ, ((2 * n + 1 : ℕ) : 𝕜) * q ^ ((n + 1) ^ 2) /
            TauCeti.qPochhammer (-q) (q ^ 2) (n + 1)) := h1.tsum_sub h2
    _ = (1 + ∑' n : ℕ, ((2 * (n + 1) + 1 : ℕ) : 𝕜) * q ^ ((n + 1) ^ 2) /
            TauCeti.qPochhammer (-q) (q ^ 2) (n + 1)) -
          (∑' n : ℕ, ((2 * n + 1 : ℕ) : 𝕜) * q ^ ((n + 1) ^ 2) /
            TauCeti.qPochhammer (-q) (q ^ 2) (n + 1)) := by
          rw [h1.tsum_eq_zero_add]; simp
    _ = 1 + ((∑' n : ℕ, ((2 * (n + 1) + 1 : ℕ) : 𝕜) * q ^ ((n + 1) ^ 2) /
              TauCeti.qPochhammer (-q) (q ^ 2) (n + 1)) -
            (∑' n : ℕ, ((2 * n + 1 : ℕ) : 𝕜) * q ^ ((n + 1) ^ 2) /
              TauCeti.qPochhammer (-q) (q ^ 2) (n + 1))) := by ring
    _ = 1 + ∑' n : ℕ, (((2 * (n + 1) + 1 : ℕ) : 𝕜) * q ^ ((n + 1) ^ 2) /
              TauCeti.qPochhammer (-q) (q ^ 2) (n + 1) -
            ((2 * n + 1 : ℕ) : 𝕜) * q ^ ((n + 1) ^ 2) /
              TauCeti.qPochhammer (-q) (q ^ 2) (n + 1)) := by
          rw [← h1_tail.tsum_sub h2]
    _ = 1 + 2 * ∑' n : ℕ, q ^ ((n + 1) ^ 2) / TauCeti.qPochhammer (-q) (q ^ 2) (n + 1) := by
          rw [← tsum_mul_left]
          congr 1
          refine tsum_congr fun n ↦ ?_
          push_cast; ring

/-- Summability of $\sum_{n=0}^{\infty} (-1)^n q^{n+1} (q^2; q^2)_n$ for $\lVert q \rVert < 1$. -/
theorem summable_neg_one_pow_mul_qPochhammer_sq {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (-1 : 𝕜) ^ n * q ^ (n + 1) * TauCeti.qPochhammer (q ^ 2) (q ^ 2) n := by
  have hq2 := norm_sq_lt_one hq
  let C : ℝ := Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖)) * ‖q‖
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C) fun n ↦ ?_
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, pow_succ', norm_mul,
    norm_pow]
  have hbd := norm_qPochhammer_le_exp (q ^ 2) hq2 n
  calc ‖q‖ * ‖q‖ ^ n * ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) n‖
      ≤ ‖q‖ * ‖q‖ ^ n * Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖)) := by gcongr
    _ = C * ‖q‖ ^ n := by dsimp only [C]; ring

/-- **Chern's $q$-series identity** (Theorem `\ref{Sigma_d_MOEX}`, second equality,
line 322 & line 764): for $\lVert q \rVert < 1$,
$$\sum_{n=1}^{\infty} \frac{q^{n^2}}{(-q; q^2)_n} =
  \sum_{n=1}^{\infty} (-1)^{n-1} q^n (q^2; q^2)_{n-1}.$$
Proved via the shared $q$-difference equation
$(1 + z q) F(z) = z q (1 + F(z q^2))$ on $\lVert z \rVert \le 1$. -/
theorem tsum_pow_sq_div_qPochhammer_eq_tsum_neg_one_pow_mul_qPochhammer {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ ((n + 1) ^ 2) / TauCeti.qPochhammer (-q) (q ^ 2) (n + 1)) =
      ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n + 1) * TauCeti.qPochhammer (q ^ 2) (q ^ 2) n := by
  have hq2 := norm_sq_lt_one hq
  let f : 𝕜 → 𝕜 := fun z ↦
    ∑' n : ℕ, z ^ (n + 1) * q ^ ((n + 1) ^ 2) / TauCeti.qPochhammer (-z * q) (q ^ 2) (n + 1)
  let h : 𝕜 → 𝕜 := fun z ↦
    ∑' n : ℕ, (-1 : 𝕜) ^ n * z ^ (n + 1) * q ^ (n + 1) * TauCeti.qPochhammer (q ^ 2) (q ^ 2) n
  have h1zq_ne : ∀ z : 𝕜, ‖z‖ ≤ 1 → 1 + z * q ≠ 0 := fun z hz h0 ↦ by
    have hlt : ‖z * q‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg q) hz).trans_lt hq
    have heq : ‖z * q‖ = 1 := by
      rw [show z * q = -1 by linear_combination h0, norm_neg, norm_one]
    linarith
  have hsum_f : ∀ z : 𝕜, ‖z‖ ≤ 1 →
      Summable fun n : ℕ ↦
        z ^ (n + 1) * q ^ ((n + 1) ^ 2) / TauCeti.qPochhammer (-z * q) (q ^ 2) (n + 1) :=
    fun z hz ↦ by
      have hzq : ‖-z * q‖ < 1 := by
        rw [neg_mul, norm_neg, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg q) hz).trans_lt hq
      obtain ⟨C, _, hC⟩ := exists_bound_inv_qPochhammer hzq hq2
      refine Summable.of_norm_bounded
        ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C) fun n ↦ ?_
      rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow, norm_pow, mul_comm C]
      have hzpow : ‖z‖ ^ (n + 1) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
      have hqpow : ‖q‖ ^ ((n + 1) ^ 2) ≤ ‖q‖ ^ n :=
        pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
      calc ‖z‖ ^ (n + 1) * ‖q‖ ^ ((n + 1) ^ 2) * ‖(TauCeti.qPochhammer (-z * q) (q ^ 2) (n + 1))⁻¹‖
          ≤ 1 * ‖q‖ ^ n * C :=
            mul_le_mul (mul_le_mul hzpow hqpow (pow_nonneg (norm_nonneg q) _) zero_le_one)
              (hC (n + 1)) (norm_nonneg _) (by positivity)
        _ = ‖q‖ ^ n * C := by rw [one_mul]
  have hsum_h : ∀ z : 𝕜, ‖z‖ ≤ 1 →
      Summable fun n : ℕ ↦
        (-1 : 𝕜) ^ n * z ^ (n + 1) * q ^ (n + 1) * TauCeti.qPochhammer (q ^ 2) (q ^ 2) n :=
    fun z hz ↦ by
      let C : ℝ := Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖)) * ‖q‖
      refine Summable.of_norm_bounded
        ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C) fun n ↦ ?_
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        norm_pow, norm_pow, pow_succ' ‖q‖]
      have hzpow : ‖z‖ ^ (n + 1) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
      have hbd := norm_qPochhammer_le_exp (q ^ 2) hq2 n
      calc ‖z‖ ^ (n + 1) * (‖q‖ * ‖q‖ ^ n) * ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) n‖
          ≤ 1 * (‖q‖ * ‖q‖ ^ n) * Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖)) := by gcongr
        _ = C * ‖q‖ ^ n := by dsimp only [C]; ring
  have hf_eq : ∀ z : 𝕜, ‖z‖ ≤ 1 → (1 + z * q) * f z = z * q * (1 + f (z * q ^ 2)) :=
    fun z hz ↦ by
      dsimp only [f]
      rw [(hsum_f z hz).tsum_eq_zero_add]
      have h0 : z ^ (0 + 1) * q ^ ((0 + 1) ^ 2) / TauCeti.qPochhammer (-z * q) (q ^ 2) (0 + 1) =
          z * q / (1 + z * q) := by
        simp [TauCeti.qPochhammer_one, sub_neg_eq_add]
      rw [h0, mul_add, mul_div_cancel₀ _ (h1zq_ne z hz), ← tsum_mul_left, mul_add, mul_one,
        ← tsum_mul_left]
      congr 1
      refine tsum_congr fun n ↦ ?_
      rw [TauCeti.qPochhammer_succ_left, show (1 : 𝕜) - -z * q = 1 + z * q by ring,
        show -z * q * q ^ 2 = -(z * q ^ 2) * q by ring]
      have hqp_ne : TauCeti.qPochhammer (-(z * q ^ 2) * q) (q ^ 2) (n + 1) ≠ 0 := by
        refine qPochhammer_ne_zero_of_norm_lt_one ?_ hq2 (n + 1)
        rw [neg_mul, norm_neg, norm_mul, norm_mul, norm_pow]
        have h1 : ‖z‖ * ‖q‖ ^ 2 ≤ 1 := by
          calc ‖z‖ * ‖q‖ ^ 2 ≤ 1 * 1 :=
                mul_le_mul hz (pow_le_one₀ (norm_nonneg q) hq.le) (by positivity) zero_le_one
            _ = 1 := one_mul 1
        exact (mul_le_of_le_one_left (norm_nonneg q) h1).trans_lt hq
      have hsq : (n + 1 + 1) ^ 2 = (n + 1) ^ 2 + 2 * (n + 1) + 1 := by ring
      have hpow : z ^ (n + 1 + 1) * q ^ ((n + 1 + 1) ^ 2) =
          z * q * ((z * q ^ 2) ^ (n + 1) * q ^ ((n + 1) ^ 2)) := by
        rw [hsq, mul_pow, ← pow_mul, pow_succ', pow_add, pow_add, pow_one]; ring
      rw [hpow]
      field_simp [h1zq_ne z hz, hqp_ne]
  have hh_eq : ∀ z : 𝕜, ‖z‖ ≤ 1 → (1 + z * q) * h z = z * q * (1 + h (z * q ^ 2)) :=
    fun z hz ↦ by
      have hsum1 := hsum_h z hz
      have htail : Summable fun n : ℕ ↦
          (-1 : 𝕜) ^ (n + 1) * z ^ (n + 1 + 1) * q ^ (n + 1 + 1) *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (n + 1) :=
        (summable_nat_add_iff 1).mpr hsum1
      have h0 : (-1 : 𝕜) ^ 0 * z ^ (0 + 1) * q ^ (0 + 1) *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) 0 = z * q := by simp
      have hsplit_h : h z = z * q + ∑' n : ℕ,
          (-1 : 𝕜) ^ (n + 1) * z ^ (n + 1 + 1) * q ^ (n + 1 + 1) *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (n + 1) := by
        dsimp only [h]; rw [hsum1.tsum_eq_zero_add, h0]
      have hmul_h : z * q * h z = ∑' n : ℕ,
          z * q * ((-1 : 𝕜) ^ n * z ^ (n + 1) * q ^ (n + 1) *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) n) := by
        dsimp only [h]; rw [tsum_mul_left]
      calc (1 + z * q) * h z
          = h z + z * q * h z := by ring
        _ = (z * q + ∑' n : ℕ, (-1 : 𝕜) ^ (n + 1) * z ^ (n + 1 + 1) * q ^ (n + 1 + 1) *
              TauCeti.qPochhammer (q ^ 2) (q ^ 2) (n + 1)) +
            ∑' n : ℕ, z * q * ((-1 : 𝕜) ^ n * z ^ (n + 1) * q ^ (n + 1) *
              TauCeti.qPochhammer (q ^ 2) (q ^ 2) n) := by
            rw [← hmul_h, ← hsplit_h]
        _ = z * q + ∑' n : ℕ, ((-1 : 𝕜) ^ (n + 1) * z ^ (n + 1 + 1) * q ^ (n + 1 + 1) *
              TauCeti.qPochhammer (q ^ 2) (q ^ 2) (n + 1) +
            z * q * ((-1 : 𝕜) ^ n * z ^ (n + 1) * q ^ (n + 1) *
              TauCeti.qPochhammer (q ^ 2) (q ^ 2) n)) := by
            rw [add_assoc, ← htail.tsum_add (hsum1.mul_left (z * q))]
        _ = z * q + ∑' n : ℕ, z * q * ((-1 : 𝕜) ^ n * (z * q ^ 2) ^ (n + 1) * q ^ (n + 1) *
              TauCeti.qPochhammer (q ^ 2) (q ^ 2) n) := by
            congr 1
            refine tsum_congr fun n ↦ ?_
            rw [TauCeti.qPochhammer_succ, mul_pow, ← pow_mul, pow_succ (-1 : 𝕜) n,
              pow_succ z (n + 1), pow_succ q (n + 1)]
            have h2n : q ^ (2 * n) * q ^ 2 = q ^ (2 * (n + 1)) := by
              rw [← pow_add]; congr 1
            linear_combination
              (-1 : 𝕜) ^ n * z ^ (n + 1) * q ^ (n + 1) *
                TauCeti.qPochhammer (q ^ 2) (q ^ 2) n * (z * q) * h2n
        _ = z * q * (1 + h (z * q ^ 2)) := by
            dsimp only [h]; rw [tsum_mul_left]; ring
  -- Uniform bound on `‖f z - h z‖` for `‖z‖ ≤ 1`.
  have hD_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ z : 𝕜, ‖z‖ ≤ 1 → ‖f z - h z‖ ≤ M := by
    have hnq2 : ‖(‖q‖ ^ 2 : ℝ)‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
    have hq_inv : TauCeti.qPochhammerInf ‖q‖ (‖q‖ ^ 2) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hnq2
        (by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg q)]; exact hq)
    have hqp_pos : ∀ n : ℕ, 0 < TauCeti.qPochhammer ‖q‖ (‖q‖ ^ 2) n := fun n ↦ by
      rw [TauCeti.qPochhammer_def]
      refine Finset.prod_pos fun k _ ↦ ?_
      have : ‖q‖ * (‖q‖ ^ 2) ^ k < 1 :=
        (mul_le_of_le_one_right (norm_nonneg q)
          (pow_le_one₀ (sq_nonneg _) (pow_le_one₀ (norm_nonneg q) hq.le))).trans_lt hq
      linarith
    have hpos_inf : 0 < TauCeti.qPochhammerInf ‖q‖ (‖q‖ ^ 2) :=
      lt_of_le_of_ne
        (ge_of_tendsto' (TauCeti.tendsto_qPochhammer hnq2 ‖q‖) fun n ↦ (hqp_pos n).le)
        (Ne.symm hq_inv)
    have hanti : ∀ n : ℕ, TauCeti.qPochhammerInf ‖q‖ (‖q‖ ^ 2) ≤
        TauCeti.qPochhammer ‖q‖ (‖q‖ ^ 2) n := fun n ↦ by
      have hmono : Antitone (fun m ↦ TauCeti.qPochhammer ‖q‖ (‖q‖ ^ 2) m) :=
        antitone_nat_of_succ_le fun m ↦ by
          rw [TauCeti.qPochhammer_succ]
          have h2 : 1 - ‖q‖ * (‖q‖ ^ 2) ^ m ≤ 1 := by
            have : 0 ≤ ‖q‖ * (‖q‖ ^ 2) ^ m := by positivity
            linarith
          exact mul_le_of_le_one_right (hqp_pos m).le h2
      exact le_of_tendsto (TauCeti.tendsto_qPochhammer hnq2 ‖q‖)
        (eventually_atTop.mpr ⟨n, fun m hm ↦ hmono hm⟩)
    have hqp_lb : ∀ (z : 𝕜) (_ : ‖z‖ ≤ 1) (n : ℕ),
        TauCeti.qPochhammerInf ‖q‖ (‖q‖ ^ 2) ≤ ‖TauCeti.qPochhammer (-z * q) (q ^ 2) n‖ :=
      fun z hz n ↦ by
        refine (hanti n).trans ?_
        rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, norm_prod]
        gcongr with k _
        · intro k _
          have : ‖q‖ * (‖q‖ ^ 2) ^ k ≤ 1 :=
            (mul_le_of_le_one_right (norm_nonneg q)
              (pow_le_one₀ (sq_nonneg _) (pow_le_one₀ (norm_nonneg q) hq.le))).trans hq.le
          linarith
        · have hsub := norm_sub_norm_le (1 : 𝕜) (-z * q * (q ^ 2) ^ k)
          rw [norm_one] at hsub
          have hle : ‖-z * q * (q ^ 2) ^ k‖ ≤ ‖q‖ * (‖q‖ ^ 2) ^ k := by
            rw [norm_mul, neg_mul, norm_neg, norm_mul, norm_pow, norm_pow]
            exact mul_le_mul_of_nonneg_right
              (mul_le_of_le_one_left (norm_nonneg q) hz) (by positivity)
          linarith
    let Mf : ℝ := (TauCeti.qPochhammerInf ‖q‖ (‖q‖ ^ 2))⁻¹ * (1 - ‖q‖)⁻¹
    let Mh : ℝ := Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖)) * ‖q‖ * (1 - ‖q‖)⁻¹
    refine ⟨Mf + Mh, by positivity, fun z hz ↦ ?_⟩
    have hf_le : ‖f z‖ ≤ Mf := by
      have hdom : Summable fun n : ℕ ↦ (TauCeti.qPochhammerInf ‖q‖ (‖q‖ ^ 2))⁻¹ * ‖q‖ ^ n :=
        (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _
      have hpt : ∀ n : ℕ, ‖z ^ (n + 1) * q ^ ((n + 1) ^ 2) /
            TauCeti.qPochhammer (-z * q) (q ^ 2) (n + 1)‖ ≤
          (TauCeti.qPochhammerInf ‖q‖ (‖q‖ ^ 2))⁻¹ * ‖q‖ ^ n := fun n ↦ by
        rw [norm_div, norm_mul, norm_pow, norm_pow, div_eq_inv_mul]
        have hinv : ‖TauCeti.qPochhammer (-z * q) (q ^ 2) (n + 1)‖⁻¹ ≤
            (TauCeti.qPochhammerInf ‖q‖ (‖q‖ ^ 2))⁻¹ :=
          inv_anti₀ hpos_inf (hqp_lb z hz (n + 1))
        have hzpow : ‖z‖ ^ (n + 1) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
        have hqpow : ‖q‖ ^ ((n + 1) ^ 2) ≤ ‖q‖ ^ n :=
          pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
        calc ‖TauCeti.qPochhammer (-z * q) (q ^ 2) (n + 1)‖⁻¹ *
              (‖z‖ ^ (n + 1) * ‖q‖ ^ ((n + 1) ^ 2))
            ≤ (TauCeti.qPochhammerInf ‖q‖ (‖q‖ ^ 2))⁻¹ * (1 * ‖q‖ ^ n) :=
              mul_le_mul hinv
                (mul_le_mul hzpow hqpow (pow_nonneg (norm_nonneg q) _) zero_le_one)
                (by positivity) (by positivity)
          _ = (TauCeti.qPochhammerInf ‖q‖ (‖q‖ ^ 2))⁻¹ * ‖q‖ ^ n := by rw [one_mul]
      have hfnorm : Summable fun n : ℕ ↦
          ‖z ^ (n + 1) * q ^ ((n + 1) ^ 2) / TauCeti.qPochhammer (-z * q) (q ^ 2) (n + 1)‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt hdom
      calc ‖f z‖
          ≤ ∑' n : ℕ, ‖z ^ (n + 1) * q ^ ((n + 1) ^ 2) /
              TauCeti.qPochhammer (-z * q) (q ^ 2) (n + 1)‖ := norm_tsum_le_tsum_norm hfnorm
        _ ≤ ∑' n : ℕ, (TauCeti.qPochhammerInf ‖q‖ (‖q‖ ^ 2))⁻¹ * ‖q‖ ^ n :=
            hfnorm.tsum_le_tsum hpt hdom
        _ = Mf := by rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg q) hq]
    have hh_le : ‖h z‖ ≤ Mh := by
      have hdom : Summable fun n : ℕ ↦
          Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖)) * ‖q‖ * ‖q‖ ^ n :=
        (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _
      have hpt : ∀ n : ℕ, ‖(-1 : 𝕜) ^ n * z ^ (n + 1) * q ^ (n + 1) *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) n‖ ≤
          Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖)) * ‖q‖ * ‖q‖ ^ n := fun n ↦ by
        rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          norm_pow, norm_pow, pow_succ' ‖q‖]
        have hzpow : ‖z‖ ^ (n + 1) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
        have hbd := norm_qPochhammer_le_exp (q ^ 2) hq2 n
        calc ‖z‖ ^ (n + 1) * (‖q‖ * ‖q‖ ^ n) * ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) n‖
            ≤ 1 * (‖q‖ * ‖q‖ ^ n) * Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖)) := by gcongr
          _ = Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖)) * ‖q‖ * ‖q‖ ^ n := by ring
      have hhnorm : Summable fun n : ℕ ↦
          ‖(-1 : 𝕜) ^ n * z ^ (n + 1) * q ^ (n + 1) * TauCeti.qPochhammer (q ^ 2) (q ^ 2) n‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt hdom
      calc ‖h z‖
          ≤ ∑' n : ℕ, ‖(-1 : 𝕜) ^ n * z ^ (n + 1) * q ^ (n + 1) *
              TauCeti.qPochhammer (q ^ 2) (q ^ 2) n‖ := norm_tsum_le_tsum_norm hhnorm
        _ ≤ ∑' n : ℕ, Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖)) * ‖q‖ * ‖q‖ ^ n :=
            hhnorm.tsum_le_tsum hpt hdom
        _ = Mh := by rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg q) hq]
    exact (norm_sub_le (f z) (h z)).trans (add_le_add hf_le hh_le)
  have hD_step : ∀ z : 𝕜, ‖z‖ ≤ 1 →
      f z - h z = (z * q / (1 + z * q)) * (f (z * q ^ 2) - h (z * q ^ 2)) := fun z hz ↦ by
    have hsub := congrArg₂ (· - ·) (hf_eq z hz) (hh_eq z hz)
    have h1 : (1 + z * q) * (f z - h z) = z * q * (f (z * q ^ 2) - h (z * q ^ 2)) := by
      linear_combination hsub
    rw [div_mul_eq_mul_div, eq_div_iff (h1zq_ne z hz), mul_comm]
    exact h1
  obtain ⟨M, hM0, hM⟩ := hD_bdd
  have hiter : ∀ N : ℕ,
      ‖f 1 - h 1‖ ≤
        (∏ k ∈ Finset.range N, ‖q ^ (2 * k + 1) / (1 + q ^ (2 * k + 1))‖) * M := by
    intro N
    have hrec : ∀ N : ℕ,
        f 1 - h 1 =
          (∏ k ∈ Finset.range N, (q ^ (2 * k + 1) / (1 + q ^ (2 * k + 1)))) *
            (f (q ^ (2 * N)) - h (q ^ (2 * N))) := by
      intro N
      induction N with
      | zero => simp
      | succ k ih =>
        have hqk : ‖q ^ (2 * k)‖ ≤ 1 := by
          rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
        have hstep := hD_step (q ^ (2 * k)) hqk
        rw [show q ^ (2 * k) * q = q ^ (2 * k + 1) by rw [pow_succ],
          show q ^ (2 * k) * q ^ 2 = q ^ (2 * (k + 1)) by rw [← pow_add]; congr 1] at hstep
        rw [ih, hstep, Finset.prod_range_succ, mul_assoc]
    rw [hrec N, norm_mul, norm_prod]
    have hqN : ‖q ^ (2 * N)‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
    exact mul_le_mul_of_nonneg_left (hM _ hqN) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  have hprod_zero : Tendsto
      (fun N ↦ (∏ k ∈ Finset.range N, ‖q ^ (2 * k + 1) / (1 + q ^ (2 * k + 1))‖) * M)
      atTop (𝓝 0) := by
    have hfac_zero : Tendsto (fun k : ℕ ↦ ‖q ^ (2 * k + 1) / (1 + q ^ (2 * k + 1))‖)
        atTop (𝓝 0) := by
      have hq_lim : Tendsto (fun k : ℕ ↦ q ^ (2 * k + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp
          (tendsto_atTop_atTop_of_monotone (fun a b h ↦ by omega) fun b ↦ ⟨b, by omega⟩)
      have hden : Tendsto (fun k : ℕ ↦ 1 + q ^ (2 * k + 1)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add hq_lim
      simpa using (hq_lim.div hden one_ne_zero).norm
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hfac_zero) (1 / 2) (by norm_num)
    let P : ℝ := ∏ k ∈ Finset.range K, ‖q ^ (2 * k + 1) / (1 + q ^ (2 * k + 1))‖
    have hbound : ∀ᶠ N in atTop,
        (∏ k ∈ Finset.range N, ‖q ^ (2 * k + 1) / (1 + q ^ (2 * k + 1))‖) * M ≤
          (P * M) * (1 / 2 : ℝ) ^ (N - K) := by
      refine eventually_atTop.mpr ⟨K, fun N hKN ↦ ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hKN
      rw [Nat.add_sub_cancel_left]
      have hsplit : (∏ k ∈ Finset.range (K + d), ‖q ^ (2 * k + 1) / (1 + q ^ (2 * k + 1))‖) =
          P * ∏ j ∈ Finset.range d,
            ‖q ^ (2 * (K + j) + 1) / (1 + q ^ (2 * (K + j) + 1))‖ :=
        Finset.prod_range_add _ K d
      rw [hsplit]
      have htail : (∏ j ∈ Finset.range d,
            ‖q ^ (2 * (K + j) + 1) / (1 + q ^ (2 * (K + j) + 1))‖) ≤ (1 / 2 : ℝ) ^ d := by
        calc (∏ j ∈ Finset.range d, ‖q ^ (2 * (K + j) + 1) / (1 + q ^ (2 * (K + j) + 1))‖)
            ≤ ∏ _j ∈ Finset.range d, (1 / 2 : ℝ) := by
              gcongr with j _
              have hj := hK (K + j) (Nat.le_add_right K j)
              rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hj
              exact hj.le
          _ = (1 / 2 : ℝ) ^ d := by simp
      have hP0 : 0 ≤ P := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
      calc (P * ∏ j ∈ Finset.range d, ‖q ^ (2 * (K + j) + 1) / (1 + q ^ (2 * (K + j) + 1))‖) * M
          ≤ (P * (1 / 2 : ℝ) ^ d) * M := by gcongr
        _ = (P * M) * (1 / 2 : ℝ) ^ d := by ring
    have hlim_rhs : Tendsto (fun N : ℕ ↦ (P * M) * (1 / 2 : ℝ) ^ (N - K)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ (N - K)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_sub_atTop_nat K)
      simpa using hpow.const_mul (P * M)
    exact squeeze_zero'
      (Eventually.of_forall fun N ↦ mul_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hM0)
      hbound hlim_rhs
  have hnorm_zero : ‖f 1 - h 1‖ ≤ 0 :=
    ge_of_tendsto hprod_zero (Eventually.of_forall hiter)
  have heq : f 1 = h 1 := sub_eq_zero.mp (norm_le_zero_iff.mp hnorm_zero)
  simpa only [f, h, one_pow, one_mul, neg_one_mul, mul_one] using heq

/-- **Euler's product quotient identity** `\eqref{Euler}`: for $\lVert q \rVert < 1$,
$$(-q; q)_\infty = \frac{(q^2; q^2)_\infty}{(q; q)_\infty}.$$ -/
private lemma qPochhammerInf_neg_eq_div_even_self {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (-q) q =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q q := by
  have hne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  rw [eq_div_iff hne, mul_comm, ← QCalculus.qPochhammerInf_sq_eq_mul_neg q hq]

/-- **Euler's product reciprocal identity** `\eqref{Euler}`: for $\lVert q \rVert < 1$,
$$(-q; q)_\infty = \frac{1}{(q; q^2)_\infty}.$$ -/
private lemma qPochhammerInf_neg_eq_inv_odd {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (-q) q = (TauCeti.qPochhammerInf q (q ^ 2))⁻¹ :=
  QCalculus.qPochhammerInf_neg_eq_inv_odd hq

end AnalyticComplete

/-! ### Formal Power Series for Uncu's Sequence $U(n)$ -/

section FormalPowerSeries

variable (R : Type*) [CommRing R] [TopologicalSpace R]

/-- Formal power series for Uncu's generating function
$(-q; q)_\infty \sum_{n=0}^{\infty} \frac{(-1)^n q^{\binom{n+1}{2}}}{(-q; q)_n}$ in `R⟦X⟧`. -/
@[expose]
noncomputable def uncuSeries : R⟦X⟧ :=
  (∏' k : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (k + 1))) *
    ∑' n : ℕ, (-1 : R⟦X⟧) ^ n * PowerSeries.X ^ (n * (n + 1) / 2) *
      PowerSeries.invOfUnit (TauCeti.qPochhammer (-PowerSeries.X) PowerSeries.X n) 1

/-- Definitional unfolding of `Papers.arxiv_2105_13875.uncuSeries`. -/
theorem uncuSeries_def :
    uncuSeries R =
      (∏' k : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (k + 1))) *
        ∑' n : ℕ, (-1 : R⟦X⟧) ^ n * PowerSeries.X ^ (n * (n + 1) / 2) *
          PowerSeries.invOfUnit (TauCeti.qPochhammer (-PowerSeries.X) PowerSeries.X n) 1 := rfl

end FormalPowerSeries

/-- Uncu's integer coefficient sequence $U(n)$ defined by
$\sum_{n=0}^{\infty} U(n) q^n = (-q; q)_\infty
 \sum_{n=0}^{\infty} \frac{(-1)^n q^{\binom{n+1}{2}}}{(-q; q)_n}$. -/
@[expose]
noncomputable def uncuCoeff (n : ℕ) : ℤ :=
  PowerSeries.coeff n (uncuSeries ℤ)

/-- Definitional unfolding of `Papers.arxiv_2105_13875.uncuCoeff`. -/
theorem uncuCoeff_def (n : ℕ) : uncuCoeff n = PowerSeries.coeff n (uncuSeries ℤ) := rfl

end Papers.arxiv_2105_13875
