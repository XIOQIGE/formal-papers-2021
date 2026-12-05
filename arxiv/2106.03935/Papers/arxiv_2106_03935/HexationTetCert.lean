module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James David Nixon, "A Family of Bounded and
   Analytic Hyper-Operators", arXiv:2106.03935, https://arxiv.org/abs/2106.03935. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03935.HexationCert
public import Papers.arxiv_2106_03935.HexationCoeffCert

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Rigorous Tetration Certificate for Base $\sqrt{2}$ (`arXiv:2106.03935v1`, Section 5)

This module adds geometric tail bounds for $S$, $S'$, and $S''$ to the verified 28-term Taylor
coefficient table of `HexationCoeffCert`, and certifies $r_1$, $v_1$, $\mathrm{tet}_{\sqrt{2}}$
on $[1.41, 2]$, the fixed point $w_2 \approx 1.5492173$, multiplier $\lambda_2 \approx 0.2086281$,
$u_2 = -\ln \lambda_2$, and derivative bounds for the Koenigs convergence proof.

## Main declarations

* `evalSLo`, `evalSHi`, `evalSpLo`, `evalSpHi`, `evalSppHi`, `rCoordBounds`, `tetBounds`,
  `derivTetBounds`, `deriv2NegTetBounds`: sound fixed-point evaluators.
* `tetInvRealSum_mem_Icc`, `sum_deriv_coeff_mem_Icc`, `sum_deriv2_coeff_le`: sound series bounds.
* `w2Lo`, `w2Hi`, `fixedPtF2`, `fixedPtF2_mem_Icc`, `fixedPtF2_unique`, `tetReal_contraction`:
  existence, uniqueness, and contraction of the real fixed point $w_2$ on $[1.41, \infty)$.
* `tet_iterate_tendsto_w2`, `lam2_mem_Icc`, `negLogLam2_mem_Icc`: convergence of real iterates
  on $[1.41, 2]$ to $w_2$ and verified multiplier/logarithm bounds.

## Source correspondence

* `arXiv:2106.03935v1`, Section 5 (`main.tex` lines 647–669, `\label{ALGBND}`).
-/

public section

open Filter Function Metric Set Topology
open scoped BigOperators Real

namespace Papers.arxiv_2106_03935

private lemma certScale_eq : certScale = 100000000000 := by decide

/-! ### 1. Evaluators for `S`, `S'`, `S''` with geometric tail bounds -/

/-- Fixed-point rounded-down `k`-th power `(x / D)^k` scaled by `D`. -/
@[expose] def powLo (x : ℕ) : ℕ → ℕ
  | 0 => certScale
  | k + 1 => fmulLo (powLo x k) x

/-- Fixed-point rounded-up `k`-th power `(x / D)^k` scaled by `D`. -/
@[expose] def powHi (x : ℕ) : ℕ → ℕ
  | 0 => certScale
  | k + 1 => fmulHi (powHi x k) x

/-- Parametric partial series accumulator for $\sum n^p a_n r^n$. -/
@[expose] def truncSeriesWith (step : ℕ → ℕ → ℕ) (p r : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ
  | [], _, _, acc => acc
  | a :: as, n, rp, acc =>
    truncSeriesWith step p r as (n + 1) (step rp r) (acc + n ^ p * step a rp)

private lemma truncSeriesWith_nil (step : ℕ → ℕ → ℕ) (p r n rp acc : ℕ) :
    truncSeriesWith step p r [] n rp acc = acc := rfl

private lemma truncSeriesWith_cons (step : ℕ → ℕ → ℕ) (p r a : ℕ) (as : List ℕ)
    (n rp acc : ℕ) :
    truncSeriesWith step p r (a :: as) n rp acc =
      truncSeriesWith step p r as (n + 1) (step rp r) (acc + n ^ p * step a rp) := rfl

/-- Lower-bounding partial series accumulator for $\sum n^p a_n r^n$. -/
@[expose] def truncSeriesLo (p rLo n : ℕ) (as : List ℕ) (rp acc : ℕ) : ℕ :=
  truncSeriesWith fmulLo p rLo as n rp acc

/-- Upper-bounding partial series accumulator for $\sum n^p a_n r^n$. -/
@[expose] def truncSeriesHi (p rHi n : ℕ) (as : List ℕ) (rp acc : ℕ) : ℕ :=
  truncSeriesWith fmulHi p rHi as n rp acc

/-- Lower bound for $S(r) = \sum_{n=0}^\infty a_n r^n$ at `rLo / D`. -/
@[expose] def evalSLo (rLo : ℕ) : ℕ := truncSeriesLo 0 rLo 0 aLoList certScale 0

/-- Upper bound for $S(r) = \sum_{n=0}^\infty a_n r^n$ at `rHi / D` when `rHi ≤ 7e10`. -/
@[expose] def evalSHi (rHi : ℕ) : ℕ :=
  let cHi := (5 * rHi + 3) / 4
  let tail := fdivHi (fmulHi rHi (powHi cHi 28)) (certScale - cHi)
  truncSeriesHi 0 rHi 0 aHiList certScale 0 + tail

/-- Lower bound for $S'(r) = \sum_{n=0}^\infty n a_n r^n$ at `rLo / D`. -/
@[expose] def evalSpLo (rLo : ℕ) : ℕ := truncSeriesLo 1 rLo 0 aLoList certScale 0

/-- Upper bound for $S'(r) = \sum_{n=0}^\infty n a_n r^n$ at `rHi / D`. -/
@[expose] def evalSpHi (rHi : ℕ) : ℕ :=
  let cHi := (5 * rHi + 3) / 4
  let omcLo := certScale - cHi
  let tail := fdivHi (29 * fmulHi rHi (powHi cHi 28)) (fmulLo omcLo omcLo)
  truncSeriesHi 1 rHi 0 aHiList certScale 0 + tail

/-- Upper bound for $S''(r) = \sum_{n=0}^\infty n^2 a_n r^n$ for `rLo/D ≤ r ≤ rHi/D`. -/
@[expose] def evalSppHi (rLo rHi : ℕ) : ℕ :=
  let cLo := (5 * rLo) / 4
  let cHi := (5 * rHi + 3) / 4
  let omcLo := certScale - cHi
  let omcHi := certScale - cLo
  let numPoly := 841 * fmulHi omcHi omcHi + 59 * fmulHi cHi omcHi + 2 * fmulHi cHi cHi
  let den := fmulLo (fmulLo omcLo omcLo) omcLo
  let tail := fdivHi (fmulHi (fmulHi rHi (powHi cHi 28)) numPoly) den
  truncSeriesHi 2 rHi 0 aHiList certScale 0 + tail

private lemma le_powHi {x : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ (x : ℝ) / certScale) :
    ∀ k : ℕ, r ^ k ≤ (powHi x k : ℝ) / certScale
  | 0 => by simp [powHi, certScale_pos.ne']
  | k + 1 => by
    rw [pow_succ, powHi]
    exact (mul_le_mul (le_powHi hr0 hr k) hr hr0 (by positivity)).trans (le_fmulHi _ _)

private lemma truncSeriesLo_le (p rLo : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr : (rLo : ℝ) / certScale ≤ r)
    (a : ℕ → ℝ) (ha_nn : ∀ k : ℕ, 0 ≤ a k) :
    ∀ (as : List ℕ) (n rp acc : ℕ),
      (rp : ℝ) / certScale ≤ r ^ n →
      (∀ k < as.length, (listAt as k : ℝ) / certScale ≤ a (n + k)) →
      (truncSeriesLo p rLo n as rp acc : ℝ) / certScale ≤
        (acc : ℝ) / certScale +
          ∑ k ∈ Finset.range as.length, ((n + k : ℕ) : ℝ) ^ p * a (n + k) * r ^ (n + k)
  | [], n, rp, acc, _, _ => by
    rw [truncSeriesLo, truncSeriesWith_nil]
    simp only [List.length_nil, Finset.range_zero, Finset.sum_empty, add_zero, le_rfl]
  | b :: bs, n, rp, acc, hrp, has => by
    have hb : (b : ℝ) / certScale ≤ a n := by
      have hb0 := has 0 (by simp)
      change (b : ℝ) / certScale ≤ a n at hb0
      exact hb0
    have hrp' : (fmulLo rp rLo : ℝ) / certScale ≤ r ^ (n + 1) := by
      rw [pow_succ]
      exact (fmulLo_le _ _).trans (mul_le_mul hrp hr (by positivity) (by positivity))
    have has' : ∀ k < bs.length, (listAt bs k : ℝ) / certScale ≤ a (n + 1 + k) := fun k hk ↦ by
      have h' := has (k + 1) (by simp [hk])
      change (listAt bs k : ℝ) / certScale ≤ a (n + (k + 1)) at h'
      rwa [show n + 1 + k = n + (k + 1) by omega]
    have ih := truncSeriesLo_le p rLo hr0 hr a ha_nn bs (n + 1) (fmulLo rp rLo)
      (acc + n ^ p * fmulLo b rp) hrp' has'
    have hterm : ((n ^ p * fmulLo b rp : ℕ) : ℝ) / certScale ≤ ((n : ℝ) ^ p * a n * r ^ n) := by
      have hm : (fmulLo b rp : ℝ) / certScale ≤ a n * r ^ n :=
        (fmulLo_le _ _).trans (mul_le_mul hb hrp (by positivity) (ha_nn n))
      rw [Nat.cast_mul, Nat.cast_pow, mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left hm (pow_nonneg (Nat.cast_nonneg _) _)).trans_eq (by ring)
    have hs : ∑ x ∈ Finset.range bs.length,
          ((n + 1 + x : ℕ) : ℝ) ^ p * a (n + 1 + x) * r ^ (n + 1 + x) =
        ∑ x ∈ Finset.range bs.length,
          ((n + (x + 1) : ℕ) : ℝ) ^ p * a (n + (x + 1)) * r ^ (n + (x + 1)) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [show n + 1 + x = n + (x + 1) by omega]
    rw [truncSeriesLo, truncSeriesWith_cons]
    rw [Nat.cast_add, add_div] at ih
    rw [List.length_cons, Finset.sum_range_succ', add_zero]
    rw [truncSeriesLo] at ih
    linarith [ih, hterm, hs]

private lemma le_truncSeriesHi (p rHi : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / certScale)
    (a : ℕ → ℝ) (ha_nn : ∀ k : ℕ, 0 ≤ a k) :
    ∀ (as : List ℕ) (n rp acc : ℕ),
      r ^ n ≤ (rp : ℝ) / certScale →
      (∀ k < as.length, a (n + k) ≤ (listAt as k : ℝ) / certScale) →
      (acc : ℝ) / certScale +
          ∑ k ∈ Finset.range as.length, ((n + k : ℕ) : ℝ) ^ p * a (n + k) * r ^ (n + k) ≤
        (truncSeriesHi p rHi n as rp acc : ℝ) / certScale
  | [], n, rp, acc, _, _ => by
    rw [truncSeriesHi, truncSeriesWith_nil]
    simp only [List.length_nil, Finset.range_zero, Finset.sum_empty, add_zero, le_rfl]
  | b :: bs, n, rp, acc, hrp, has => by
    have hb : a n ≤ (b : ℝ) / certScale := by
      have hb0 := has 0 (by simp)
      change a n ≤ (b : ℝ) / certScale at hb0
      exact hb0
    have hrp' : r ^ (n + 1) ≤ (fmulHi rp rHi : ℝ) / certScale := by
      rw [pow_succ]
      exact (mul_le_mul hrp hr hr0 (by positivity)).trans (le_fmulHi _ _)
    have has' : ∀ k < bs.length, a (n + 1 + k) ≤ (listAt bs k : ℝ) / certScale := fun k hk ↦ by
      have h' := has (k + 1) (by simp [hk])
      change a (n + (k + 1)) ≤ (listAt bs k : ℝ) / certScale at h'
      rwa [show n + 1 + k = n + (k + 1) by omega]
    have ih := le_truncSeriesHi p rHi hr0 hr a ha_nn bs (n + 1) (fmulHi rp rHi)
      (acc + n ^ p * fmulHi b rp) hrp' has'
    have hterm : ((n : ℝ) ^ p * a n * r ^ n) ≤ ((n ^ p * fmulHi b rp : ℕ) : ℝ) / certScale := by
      have hm : a n * r ^ n ≤ (fmulHi b rp : ℝ) / certScale :=
        (mul_le_mul hb hrp (pow_nonneg hr0 _) (by positivity)).trans (le_fmulHi _ _)
      rw [Nat.cast_mul, Nat.cast_pow, mul_div_assoc]
      exact (by ring : (n : ℝ) ^ p * a n * r ^ n = (n : ℝ) ^ p * (a n * r ^ n)).trans_le
        (mul_le_mul_of_nonneg_left hm (pow_nonneg (Nat.cast_nonneg _) _))
    have hs : ∑ x ∈ Finset.range bs.length,
          ((n + (x + 1) : ℕ) : ℝ) ^ p * a (n + (x + 1)) * r ^ (n + (x + 1)) =
        ∑ x ∈ Finset.range bs.length,
          ((n + 1 + x : ℕ) : ℝ) ^ p * a (n + 1 + x) * r ^ (n + 1 + x) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [show n + (x + 1) = n + 1 + x by omega]
    rw [truncSeriesHi, truncSeriesWith_cons]
    rw [Nat.cast_add, add_div] at ih
    rw [List.length_cons, Finset.sum_range_succ', add_zero]
    rw [truncSeriesHi] at ih
    linarith [ih, hterm, hs]

private lemma cHi_lt_of_cap {rHi : ℕ} (hcap : rHi ≤ 70000000000) :
    (5 * rHi + 3) / 4 < certScale := by
  have hD := certScale_eq; omega

private lemma omcLo_sq_pos_of_cap {rHi : ℕ} (hcap : rHi ≤ 70000000000) :
    0 < fmulLo (certScale - (5 * rHi + 3) / 4) (certScale - (5 * rHi + 3) / 4) := by
  have hD := certScale_eq
  set omc : ℕ := certScale - (5 * rHi + 3) / 4
  have hmin : 12500000000 ≤ omc := by omega
  have hsq : 100000000000 ≤ omc * omc := by nlinarith
  rw [show fmulLo omc omc = (omc * omc) / certScale from rfl, hD]
  exact Nat.div_pos hsq (by norm_num)

private lemma omcLo_cube_pos_of_cap {rHi : ℕ} (hcap : rHi ≤ 70000000000) :
    0 < fmulLo (fmulLo (certScale - (5 * rHi + 3) / 4) (certScale - (5 * rHi + 3) / 4))
      (certScale - (5 * rHi + 3) / 4) := by
  have hD := certScale_eq
  set omc : ℕ := certScale - (5 * rHi + 3) / 4
  have hmin : 12500000000 ≤ omc := by omega
  have hsq_ge : 1562500000 ≤ fmulLo omc omc := by
    rw [show fmulLo omc omc = (omc * omc) / certScale from rfl, hD]
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by nlinarith)
  have hcb : 100000000000 ≤ fmulLo omc omc * omc := by nlinarith
  rw [show fmulLo (fmulLo omc omc) omc = (fmulLo omc omc * omc) / certScale from rfl, hD]
  exact Nat.div_pos hcb (by norm_num)

private lemma tail_cHi_bound {rHi : ℕ} {r : ℝ} (_hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / certScale)
    (hc : (5 * rHi + 3) / 4 < certScale) :
    5 / 4 * r ≤ (((5 * rHi + 3) / 4 : ℕ) : ℝ) / certScale ∧
      (((5 * rHi + 3) / 4 : ℕ) : ℝ) / certScale < 1 := by
  have hD : (0 : ℝ) < certScale := certScale_pos
  have hnat : 5 * rHi ≤ ((5 * rHi + 3) / 4) * 4 := by omega
  have h1 : 5 / 4 * r ≤ 5 / 4 * ((rHi : ℝ) / certScale) := by linarith
  have h2 : 5 / 4 * ((rHi : ℝ) / certScale) ≤ (((5 * rHi + 3) / 4 : ℕ) : ℝ) / certScale := by
    rw [show 5 / 4 * ((rHi : ℝ) / certScale) = (5 * (rHi : ℝ) / 4) / certScale by ring]
    refine div_le_div_of_nonneg_right ((div_le_iff₀ (by norm_num)).mpr ?_) hD.le
    exact_mod_cast hnat
  exact ⟨h1.trans h2, (div_lt_one hD).mpr (by exact_mod_cast hc)⟩

private lemma tail_cLo_bound {rLo : ℕ} {r : ℝ} (hr : (rLo : ℝ) / certScale ≤ r) :
    (((5 * rLo) / 4 : ℕ) : ℝ) / certScale ≤ 5 / 4 * r := by
  have hD : (0 : ℝ) < certScale := certScale_pos
  have hnat : ((5 * rLo) / 4) * 4 ≤ 5 * rLo := Nat.div_mul_le_self (5 * rLo) 4
  have h1 : (((5 * rLo) / 4 : ℕ) : ℝ) / certScale ≤ (5 * (rLo : ℝ) / 4) / certScale :=
    div_le_div_of_nonneg_right ((le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast hnat)) hD.le
  have h2 : (5 * (rLo : ℝ) / 4) / certScale = 5 / 4 * ((rLo : ℝ) / certScale) := by ring
  linarith [h1, h2]

/-- Soundness of `evalSLo` and `evalSHi` for `tetInvRealSum (Real.sqrt 2) r`. -/
theorem tetInvRealSum_mem_Icc {rLo rHi : ℕ} {r : ℝ}
    (hrLo : (rLo : ℝ) / certScale ≤ r) (hrHi : r ≤ (rHi : ℝ) / certScale)
    (hcap : rHi ≤ 70000000000) :
    tetInvRealSum (Real.sqrt 2) r ∈
      Set.Icc ((evalSLo rLo : ℝ) / certScale) ((evalSHi rHi : ℝ) / certScale) := by
  have hc := cHi_lt_of_cap hcap
  have hr0 : 0 ≤ r := le_trans (by positivity) hrLo
  have hcB := tail_cHi_bound hr0 hrHi hc
  have hcr : 5 / 4 * r < 1 := hcB.1.trans_lt hcB.2
  have hs := summable_pow_mul_coeff hr0 hcr 0
  have hts : tetInvRealSum (Real.sqrt 2) r =
      (∑ n ∈ Finset.range 29, tetInvSeriesCoeff (Real.sqrt 2) n * r ^ n) +
        ∑' m : ℕ, tetInvSeriesCoeff (Real.sqrt 2) (m + 29) * r ^ (m + 29) := by
    rw [tetInvRealSum_def]
    simpa [pow_zero, one_mul] using (hs.sum_add_tsum_nat_add 29).symm
  have ha_nn : ∀ k : ℕ, 0 ≤ tetInvSeriesCoeff (Real.sqrt 2) k :=
    tetInvSeriesCoeff_nonneg sqrt_two_gt_one sqrt_two_lt_etaThreshold
  have ha_bd : ∀ k < 29,
      (listAt aLoList k : ℝ) / certScale ≤ tetInvSeriesCoeff (Real.sqrt 2) k ∧
      tetInvSeriesCoeff (Real.sqrt 2) k ≤ (listAt aHiList k : ℝ) / certScale := fun k hk ↦
    tetInvSeriesCoeff_sqrt_two_mem_Icc (by omega)
  have hlenLo : aLoList.length = 29 := by decide
  have hlenHi : aHiList.length = 29 := by decide
  have htail_nn : 0 ≤ ∑' m : ℕ, tetInvSeriesCoeff (Real.sqrt 2) (m + 29) * r ^ (m + 29) :=
    tsum_nonneg fun m ↦ mul_nonneg (ha_nn _) (pow_nonneg hr0 _)
  have htail_ub : ∑' m : ℕ, tetInvSeriesCoeff (Real.sqrt 2) (m + 29) * r ^ (m + 29) ≤
      (fdivHi (fmulHi rHi (powHi ((5 * rHi + 3) / 4) 28))
        (certScale - (5 * rHi + 3) / 4) : ℝ) / certScale := by
    let c : ℝ := 5 / 4 * r
    have hc0 : 0 ≤ c := by positivity
    have hnorm : ‖c‖ < 1 := by rw [Real.norm_of_nonneg hc0]; exact hcr
    have hterm_le : ∀ m : ℕ,
        tetInvSeriesCoeff (Real.sqrt 2) (m + 29) * r ^ (m + 29) ≤ (r * c ^ 28) * c ^ m :=
      fun m ↦ by
        have ha := tetInvSeriesCoeff_sqrt_two_le (n := m + 29) (by omega)
        have hp : (5 / 4 : ℝ) ^ (m + 29 - 1) * r ^ (m + 29) = (r * c ^ 28) * c ^ m := by
          rw [show m + 29 - 1 = m + 28 by omega, show m + 29 = m + 28 + 1 by omega]
          simp only [c, pow_add, pow_one, mul_pow]; ring
        exact (mul_le_mul_of_nonneg_right ha (pow_nonneg hr0 _)).trans_eq hp
    have hgeom : Summable fun m : ℕ ↦ (r * c ^ 28) * c ^ m :=
      (summable_geometric_of_norm_lt_one hnorm).mul_left _
    have hs29 : Summable fun m : ℕ ↦ tetInvSeriesCoeff (Real.sqrt 2) (m + 29) * r ^ (m + 29) :=
      (hs.comp_injective (add_left_injective 29)).congr fun m ↦ by simp [pow_zero]
    have hsum_tail := hs29.tsum_le_tsum hterm_le hgeom
    have hts_geom : ∑' m : ℕ, (r * c ^ 28) * c ^ m = (r * c ^ 28) / (1 - c) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hc0 hcr, div_eq_mul_inv]
    have hnum_le : r * c ^ 28 ≤
        (fmulHi rHi (powHi ((5 * rHi + 3) / 4) 28) : ℝ) / certScale :=
      (mul_le_mul hrHi (le_powHi hc0 hcB.1 28) (pow_nonneg hc0 _) (by positivity)).trans
        (le_fmulHi _ _)
    have hden_pos : 0 < ((certScale - (5 * rHi + 3) / 4 : ℕ) : ℝ) / certScale :=
      div_pos (by exact_mod_cast Nat.sub_pos_of_lt hc) certScale_pos
    have hden_le : ((certScale - (5 * rHi + 3) / 4 : ℕ) : ℝ) / certScale ≤ 1 - c := by
      have hc_le : c ≤ (((5 * rHi + 3) / 4 : ℕ) : ℝ) / certScale := hcB.1
      rw [Nat.cast_sub hc.le, sub_div, div_self certScale_pos.ne']; linarith
    have hdiv_le := div_le_div₀ (div_nonneg (Nat.cast_nonneg _) certScale_pos.le)
      hnum_le hden_pos hden_le
    exact hsum_tail.trans (hts_geom ▸ hdiv_le.trans (le_fdivHi (Nat.sub_pos_of_lt hc)))
  rw [hts]
  refine ⟨?_, ?_⟩
  · have htr := truncSeriesLo_le 0 rLo hr0 hrLo (tetInvSeriesCoeff (Real.sqrt 2)) ha_nn aLoList
      0 certScale 0 (by simp [certScale_pos.ne']) fun k hk ↦ by
        simpa [zero_add] using (ha_bd k (by omega)).1
    simp only [hlenLo, zero_add, pow_zero, one_mul, Nat.cast_zero, zero_div] at htr
    have htr' : (evalSLo rLo : ℝ) / certScale ≤
        ∑ x ∈ Finset.range 29, tetInvSeriesCoeff (Real.sqrt 2) x * r ^ x := htr
    linarith [htr', htail_nn]
  · have htr := le_truncSeriesHi 0 rHi hr0 hrHi (tetInvSeriesCoeff (Real.sqrt 2)) ha_nn aHiList
      0 certScale 0 (by simp [certScale_pos.ne']) fun k hk ↦ by
        simpa [zero_add] using (ha_bd k (by omega)).2
    simp only [hlenHi, zero_add, pow_zero, one_mul, Nat.cast_zero, zero_div] at htr
    dsimp only [evalSHi]
    rw [Nat.cast_add, add_div]
    linarith [htr, htail_ub]

/-- Soundness of `evalSpLo` and `evalSpHi` for `∑' n, n * a_n * r^n`. -/
theorem sum_deriv_coeff_mem_Icc {rLo rHi : ℕ} {r : ℝ}
    (hrLo : (rLo : ℝ) / certScale ≤ r) (hrHi : r ≤ (rHi : ℝ) / certScale)
    (hcap : rHi ≤ 70000000000) :
    (∑' n : ℕ, (n : ℝ) * tetInvSeriesCoeff (Real.sqrt 2) n * r ^ n) ∈
      Set.Icc ((evalSpLo rLo : ℝ) / certScale) ((evalSpHi rHi : ℝ) / certScale) := by
  have hc := cHi_lt_of_cap hcap
  have hr0 : 0 ≤ r := le_trans (by positivity) hrLo
  have hcB := tail_cHi_bound hr0 hrHi hc
  have hcr : 5 / 4 * r < 1 := hcB.1.trans_lt hcB.2
  have hs := summable_pow_mul_coeff hr0 hcr 1
  have hts : (∑' n : ℕ, (n : ℝ) * tetInvSeriesCoeff (Real.sqrt 2) n * r ^ n) =
      (∑ n ∈ Finset.range 29, (n : ℝ) * tetInvSeriesCoeff (Real.sqrt 2) n * r ^ n) +
        ∑' m : ℕ, ((m + 29 : ℕ) : ℝ) * tetInvSeriesCoeff (Real.sqrt 2) (m + 29) *
          r ^ (m + 29) := by
    simpa [pow_one] using (hs.sum_add_tsum_nat_add 29).symm
  have ha_nn : ∀ k : ℕ, 0 ≤ tetInvSeriesCoeff (Real.sqrt 2) k :=
    tetInvSeriesCoeff_nonneg sqrt_two_gt_one sqrt_two_lt_etaThreshold
  have ha_bd : ∀ k < 29,
      (listAt aLoList k : ℝ) / certScale ≤ tetInvSeriesCoeff (Real.sqrt 2) k ∧
      tetInvSeriesCoeff (Real.sqrt 2) k ≤ (listAt aHiList k : ℝ) / certScale := fun k hk ↦
    tetInvSeriesCoeff_sqrt_two_mem_Icc (by omega)
  have hlenLo : aLoList.length = 29 := by decide
  have hlenHi : aHiList.length = 29 := by decide
  have htail_nn : 0 ≤ ∑' m : ℕ, ((m + 29 : ℕ) : ℝ) *
      tetInvSeriesCoeff (Real.sqrt 2) (m + 29) * r ^ (m + 29) :=
    tsum_nonneg fun m ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ha_nn _)) (pow_nonneg hr0 _)
  have htail_ub : ∑' m : ℕ, ((m + 29 : ℕ) : ℝ) *
        tetInvSeriesCoeff (Real.sqrt 2) (m + 29) * r ^ (m + 29) ≤
      (fdivHi (29 * fmulHi rHi (powHi ((5 * rHi + 3) / 4) 28))
        (fmulLo (certScale - (5 * rHi + 3) / 4) (certScale - (5 * rHi + 3) / 4)) : ℝ) /
        certScale := by
    let c : ℝ := 5 / 4 * r
    have hc0 : 0 ≤ c := by positivity
    have hnorm : ‖c‖ < 1 := by rw [Real.norm_of_nonneg hc0]; exact hcr
    have hterm_le : ∀ m : ℕ, ((m + 29 : ℕ) : ℝ) *
        tetInvSeriesCoeff (Real.sqrt 2) (m + 29) * r ^ (m + 29) ≤
        (r * c ^ 28) * (29 * c ^ m + (m : ℝ) * c ^ m) := fun m ↦ by
      have ha := tetInvSeriesCoeff_sqrt_two_le (n := m + 29) (by omega)
      have hp : ((m + 29 : ℕ) : ℝ) * (5 / 4 : ℝ) ^ (m + 29 - 1) * r ^ (m + 29) =
          (r * c ^ 28) * (29 * c ^ m + (m : ℝ) * c ^ m) := by
        rw [show m + 29 - 1 = m + 28 by omega, show m + 29 = m + 28 + 1 by omega]
        simp only [c, pow_add, pow_one, mul_pow, Nat.cast_add, Nat.cast_ofNat]; ring
      calc ((m + 29 : ℕ) : ℝ) * tetInvSeriesCoeff (Real.sqrt 2) (m + 29) * r ^ (m + 29)
          ≤ ((m + 29 : ℕ) : ℝ) * (5 / 4 : ℝ) ^ (m + 29 - 1) * r ^ (m + 29) := by gcongr
        _ = (r * c ^ 28) * (29 * c ^ m + (m : ℝ) * c ^ m) := hp
    have hs0 : Summable fun m : ℕ ↦ 29 * c ^ m :=
      (summable_geometric_of_norm_lt_one hnorm).mul_left 29
    have hs1 : Summable fun m : ℕ ↦ (m : ℝ) * c ^ m := by
      simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
    have hs29 : Summable fun m : ℕ ↦
        ((m + 29 : ℕ) : ℝ) * tetInvSeriesCoeff (Real.sqrt 2) (m + 29) * r ^ (m + 29) :=
      (hs.comp_injective (add_left_injective 29)).congr fun m ↦ by simp [pow_one]
    have hsum_tail := hs29.tsum_le_tsum hterm_le ((hs0.add hs1).mul_left _)
    have hts_geom : ∑' m : ℕ, (r * c ^ 28) * (29 * c ^ m + (m : ℝ) * c ^ m) =
        (r * c ^ 28) * ((29 - 28 * c) / (1 - c) ^ 2) := by
      rw [tsum_mul_left, hs0.tsum_add hs1, tsum_mul_left, tsum_geometric_of_lt_one hc0 hcr,
        tsum_coe_mul_geometric_of_norm_lt_one hnorm]
      have hc_lt : c < 1 := hcr
      have h1c : 1 - c ≠ 0 := by linarith
      field_simp [h1c]; ring
    have hbound_exact : (r * c ^ 28) * ((29 - 28 * c) / (1 - c) ^ 2) ≤
        (29 * (r * c ^ 28)) / (1 - c) ^ 2 := by
      have h29 : (29 - 28 * c) / (1 - c) ^ 2 ≤ 29 / (1 - c) ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_left h29 (mul_nonneg hr0 (pow_nonneg hc0 28))).trans_eq (by ring)
    have hnum_le : 29 * (r * c ^ 28) ≤
        ((29 * fmulHi rHi (powHi ((5 * rHi + 3) / 4) 28) : ℕ) : ℝ) / certScale := by
      have h1 : r * c ^ 28 ≤ (fmulHi rHi (powHi ((5 * rHi + 3) / 4) 28) : ℝ) / certScale :=
        (mul_le_mul hrHi (le_powHi hc0 hcB.1 28) (pow_nonneg hc0 28) (by positivity)).trans
          (le_fmulHi _ _)
      rw [Nat.cast_mul, mul_div_assoc]; exact mul_le_mul_of_nonneg_left h1 (by norm_num)
    set omcLo : ℕ := certScale - (5 * rHi + 3) / 4
    have hden_nat := omcLo_sq_pos_of_cap hcap
    have hden_pos : 0 < (fmulLo omcLo omcLo : ℝ) / certScale :=
      div_pos (by exact_mod_cast hden_nat) certScale_pos
    have h1c_nn : 0 ≤ 1 - c := by
      have hc_lt : c < 1 := hcr
      linarith
    have hden_le : (fmulLo omcLo omcLo : ℝ) / certScale ≤ (1 - c) ^ 2 := by
      have hm : (omcLo : ℝ) / certScale ≤ 1 - c := by
        have hc_le : c ≤ (((5 * rHi + 3) / 4 : ℕ) : ℝ) / certScale := hcB.1
        dsimp [omcLo]; rw [Nat.cast_sub hc.le, sub_div, div_self certScale_pos.ne']; linarith
      have hsq : (fmulLo omcLo omcLo : ℝ) / certScale ≤ ((omcLo : ℝ) / certScale) ^ 2 := by
        rw [sq]; exact fmulLo_le omcLo omcLo
      have hsq2 : ((omcLo : ℝ) / certScale) ^ 2 ≤ (1 - c) ^ 2 := by
        rw [sq, sq]; exact mul_le_mul hm hm (by positivity) h1c_nn
      exact hsq.trans hsq2
    have hdiv_le := div_le_div₀ (div_nonneg (Nat.cast_nonneg _) certScale_pos.le)
      hnum_le hden_pos hden_le
    exact (hsum_tail.trans (hts_geom ▸ hbound_exact)).trans
      (hdiv_le.trans (le_fdivHi hden_nat))
  rw [hts]
  refine ⟨?_, ?_⟩
  · have htr := truncSeriesLo_le 1 rLo hr0 hrLo (tetInvSeriesCoeff (Real.sqrt 2)) ha_nn aLoList
      0 certScale 0 (by simp [certScale_pos.ne']) fun k hk ↦ by
        simpa [zero_add] using (ha_bd k (by omega)).1
    simp only [hlenLo, zero_add, pow_one, Nat.cast_zero, zero_div] at htr
    have htr' : (evalSpLo rLo : ℝ) / certScale ≤
        ∑ x ∈ Finset.range 29, (x : ℝ) * tetInvSeriesCoeff (Real.sqrt 2) x * r ^ x := htr
    linarith [htr', htail_nn]
  · have htr := le_truncSeriesHi 1 rHi hr0 hrHi (tetInvSeriesCoeff (Real.sqrt 2)) ha_nn aHiList
      0 certScale 0 (by simp [certScale_pos.ne']) fun k hk ↦ by
        simpa [zero_add] using (ha_bd k (by omega)).2
    simp only [hlenHi, zero_add, pow_one, Nat.cast_zero, zero_div] at htr
    dsimp only [evalSpHi]
    rw [Nat.cast_add, add_div]
    linarith [htr, htail_ub]

/-- Soundness of `evalSppHi` for `∑' n, n^2 * a_n * r^n`. -/
theorem sum_deriv2_coeff_le {rLo rHi : ℕ} {r : ℝ}
    (hrLo : (rLo : ℝ) / certScale ≤ r) (hrHi : r ≤ (rHi : ℝ) / certScale)
    (hcap : rHi ≤ 70000000000) :
    (∑' n : ℕ, (n : ℝ) ^ 2 * tetInvSeriesCoeff (Real.sqrt 2) n * r ^ n) ≤
      (evalSppHi rLo rHi : ℝ) / certScale := by
  have hc := cHi_lt_of_cap hcap
  have hr0 : 0 ≤ r := le_trans (by positivity) hrLo
  have hcB := tail_cHi_bound hr0 hrHi hc
  have hcL := tail_cLo_bound hrLo
  have hcr : 5 / 4 * r < 1 := hcB.1.trans_lt hcB.2
  have hs := summable_pow_mul_coeff hr0 hcr 2
  have hts : (∑' n : ℕ, (n : ℝ) ^ 2 * tetInvSeriesCoeff (Real.sqrt 2) n * r ^ n) =
      (∑ n ∈ Finset.range 29, (n : ℝ) ^ 2 * tetInvSeriesCoeff (Real.sqrt 2) n * r ^ n) +
        ∑' m : ℕ, ((m + 29 : ℕ) : ℝ) ^ 2 * tetInvSeriesCoeff (Real.sqrt 2) (m + 29) *
          r ^ (m + 29) := (hs.sum_add_tsum_nat_add 29).symm
  have ha_nn : ∀ k : ℕ, 0 ≤ tetInvSeriesCoeff (Real.sqrt 2) k :=
    tetInvSeriesCoeff_nonneg sqrt_two_gt_one sqrt_two_lt_etaThreshold
  have ha_bd : ∀ k < 29, tetInvSeriesCoeff (Real.sqrt 2) k ≤ (listAt aHiList k : ℝ) / certScale :=
    fun k hk ↦ (tetInvSeriesCoeff_sqrt_two_mem_Icc (by omega)).2
  have hlenHi : aHiList.length = 29 := by decide
  let c : ℝ := 5 / 4 * r
  have hc0 : 0 ≤ c := by positivity
  have hnorm : ‖c‖ < 1 := by rw [Real.norm_of_nonneg hc0]; exact hcr
  have hterm_le : ∀ m : ℕ, ((m + 29 : ℕ) : ℝ) ^ 2 *
      tetInvSeriesCoeff (Real.sqrt 2) (m + 29) * r ^ (m + 29) ≤
      (r * c ^ 28) * (841 * c ^ m + 58 * ((m : ℝ) * c ^ m) + (m : ℝ) ^ 2 * c ^ m) := fun m ↦ by
    have ha := tetInvSeriesCoeff_sqrt_two_le (n := m + 29) (by omega)
    have hp : ((m + 29 : ℕ) : ℝ) ^ 2 * (5 / 4 : ℝ) ^ (m + 29 - 1) * r ^ (m + 29) =
        (r * c ^ 28) * (841 * c ^ m + 58 * ((m : ℝ) * c ^ m) + (m : ℝ) ^ 2 * c ^ m) := by
      rw [show m + 29 - 1 = m + 28 by omega, show m + 29 = m + 28 + 1 by omega]
      simp only [c, pow_add, pow_one, mul_pow, Nat.cast_add, Nat.cast_ofNat]; ring
    calc ((m + 29 : ℕ) : ℝ) ^ 2 * tetInvSeriesCoeff (Real.sqrt 2) (m + 29) * r ^ (m + 29)
        ≤ ((m + 29 : ℕ) : ℝ) ^ 2 * (5 / 4 : ℝ) ^ (m + 29 - 1) * r ^ (m + 29) := by gcongr
      _ = (r * c ^ 28) * (841 * c ^ m + 58 * ((m : ℝ) * c ^ m) + (m : ℝ) ^ 2 * c ^ m) := hp
  have hs0 : Summable fun m : ℕ ↦ 841 * c ^ m :=
    (summable_geometric_of_norm_lt_one hnorm).mul_left 841
  have hs1 : Summable fun m : ℕ ↦ 58 * ((m : ℝ) * c ^ m) := by
    simpa [pow_one] using (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).mul_left 58
  have hs2 : Summable fun m : ℕ ↦ (m : ℝ) ^ 2 * c ^ m := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 2 hnorm
  have hs29 : Summable fun m : ℕ ↦
      ((m + 29 : ℕ) : ℝ) ^ 2 * tetInvSeriesCoeff (Real.sqrt 2) (m + 29) * r ^ (m + 29) :=
    hs.comp_injective (add_left_injective 29)
  have hsum_tail := hs29.tsum_le_tsum hterm_le (((hs0.add hs1).add hs2).mul_left _)
  have hts_geom : ∑' m : ℕ,
      (r * c ^ 28) * (841 * c ^ m + 58 * ((m : ℝ) * c ^ m) + (m : ℝ) ^ 2 * c ^ m) =
      (r * c ^ 28) *
        ((841 * (1 - c) ^ 2 + 59 * c * (1 - c) + 2 * c ^ 2) / (1 - c) ^ 3) := by
    rw [tsum_mul_left, (hs0.add hs1).tsum_add hs2, hs0.tsum_add hs1, tsum_mul_left, tsum_mul_left,
      tsum_geometric_of_lt_one hc0 hcr, tsum_coe_mul_geometric_of_norm_lt_one hnorm,
      tsum_sq_mul_geometric_of_norm_lt_one hnorm]
    have hc_lt : c < 1 := hcr
    have h1c : 1 - c ≠ 0 := by linarith
    field_simp [h1c]; ring
  set cLo : ℕ := (5 * rLo) / 4
  set cHi : ℕ := (5 * rHi + 3) / 4
  set omcLo : ℕ := certScale - cHi
  set omcHi : ℕ := certScale - cLo
  set numPoly : ℕ := 841 * fmulHi omcHi omcHi + 59 * fmulHi cHi omcHi + 2 * fmulHi cHi cHi
  set den : ℕ := fmulLo (fmulLo omcLo omcLo) omcLo
  have h1c_nn : 0 ≤ 1 - c := by
    have hc_lt : c < 1 := hcr
    linarith
  have homcHi_ge : 1 - c ≤ (omcHi : ℝ) / certScale := by
    have hsub : cLo ≤ certScale := by
      have : (cLo : ℝ) / certScale < 1 := hcL.trans_lt hcr
      exact_mod_cast ((div_lt_one certScale_pos).mp this).le
    have hc_ge : (((5 * rLo) / 4 : ℕ) : ℝ) / certScale ≤ c := hcL
    dsimp [omcHi]; rw [Nat.cast_sub hsub, sub_div, div_self certScale_pos.ne']; linarith
  have hpoly_le : 841 * (1 - c) ^ 2 + 59 * c * (1 - c) + 2 * c ^ 2 ≤
      (numPoly : ℝ) / certScale := by
    have hA0 : (1 - c) ^ 2 ≤ ((omcHi : ℝ) / certScale) * ((omcHi : ℝ) / certScale) := by
      rw [sq]; exact mul_le_mul homcHi_ge homcHi_ge h1c_nn (by positivity)
    have hA : (1 - c) ^ 2 ≤ (fmulHi omcHi omcHi : ℝ) / certScale := hA0.trans (le_fmulHi _ _)
    have hB : c * (1 - c) ≤ (fmulHi cHi omcHi : ℝ) / certScale :=
      (mul_le_mul hcB.1 homcHi_ge h1c_nn (by positivity)).trans (le_fmulHi _ _)
    have hC0 : c ^ 2 ≤ ((cHi : ℝ) / certScale) * ((cHi : ℝ) / certScale) := by
      rw [sq]; exact mul_le_mul hcB.1 hcB.1 hc0 (by positivity)
    have hC : c ^ 2 ≤ (fmulHi cHi cHi : ℝ) / certScale := hC0.trans (le_fmulHi _ _)
    dsimp [numPoly]; push_cast; simp only [add_div, mul_div_assoc]; linarith
  have hrc_le : r * c ^ 28 ≤ (fmulHi rHi (powHi cHi 28) : ℝ) / certScale :=
    (mul_le_mul hrHi (le_powHi hc0 hcB.1 28) (pow_nonneg hc0 28) (by positivity)).trans
      (le_fmulHi _ _)
  have hnum_le : (r * c ^ 28) * (841 * (1 - c) ^ 2 + 59 * c * (1 - c) + 2 * c ^ 2) ≤
      (fmulHi (fmulHi rHi (powHi cHi 28)) numPoly : ℝ) / certScale :=
    (mul_le_mul hrc_le hpoly_le (by positivity) (by positivity)).trans (le_fmulHi _ _)
  have hden_nat := omcLo_cube_pos_of_cap hcap
  have hden_pos : 0 < (den : ℝ) / certScale := div_pos (by exact_mod_cast hden_nat) certScale_pos
  have hden_le : (den : ℝ) / certScale ≤ (1 - c) ^ 3 := by
    have hm : (omcLo : ℝ) / certScale ≤ 1 - c := by
      have hc_le : c ≤ (cHi : ℝ) / certScale := hcB.1
      dsimp [omcLo]; rw [Nat.cast_sub hc.le, sub_div, div_self certScale_pos.ne']; linarith
    have hsq0 : (fmulLo omcLo omcLo : ℝ) / certScale ≤ ((omcLo : ℝ) / certScale) ^ 2 := by
      rw [sq]; exact fmulLo_le _ _
    have hsq1 : ((omcLo : ℝ) / certScale) ^ 2 ≤ (1 - c) ^ 2 := by
      rw [sq, sq]; exact mul_le_mul hm hm (by positivity) h1c_nn
    have hsq : (fmulLo omcLo omcLo : ℝ) / certScale ≤ (1 - c) ^ 2 := hsq0.trans hsq1
    have hcb0 : (den : ℝ) / certScale ≤
        ((fmulLo omcLo omcLo : ℝ) / certScale) * ((omcLo : ℝ) / certScale) :=
      fmulLo_le _ _
    have hcb1 : ((fmulLo omcLo omcLo : ℝ) / certScale) * ((omcLo : ℝ) / certScale) ≤
        (1 - c) ^ 3 := by
      rw [pow_succ]; exact mul_le_mul hsq hm (by positivity) (sq_nonneg _)
    exact hcb0.trans hcb1
  have htail_ub : ∑' m : ℕ, ((m + 29 : ℕ) : ℝ) ^ 2 *
        tetInvSeriesCoeff (Real.sqrt 2) (m + 29) * r ^ (m + 29) ≤
      (fdivHi (fmulHi (fmulHi rHi (powHi cHi 28)) numPoly) den : ℝ) / certScale := by
    have hdiv := div_le_div₀ (div_nonneg (Nat.cast_nonneg _) certScale_pos.le)
      hnum_le hden_pos hden_le
    refine (hsum_tail.trans_eq hts_geom).trans ?_
    calc (r * c ^ 28) * ((841 * (1 - c) ^ 2 + 59 * c * (1 - c) + 2 * c ^ 2) / (1 - c) ^ 3)
        = ((r * c ^ 28) * (841 * (1 - c) ^ 2 + 59 * c * (1 - c) + 2 * c ^ 2)) / (1 - c) ^ 3 := by
          ring
      _ ≤ _ := hdiv.trans (le_fdivHi hden_nat)
  have htr := le_truncSeriesHi 2 rHi hr0 hrHi (tetInvSeriesCoeff (Real.sqrt 2)) ha_nn aHiList
    0 certScale 0 (by simp [certScale_pos.ne']) fun k hk ↦ by
      simpa [zero_add] using ha_bd k (by omega)
  simp only [hlenHi, zero_add, Nat.cast_zero, zero_div] at htr
  rw [hts]
  dsimp only [evalSppHi]
  rw [Nat.cast_add, add_div]
  linarith [htr, htail_ub]

/-! ### 2. Rigorous brackets for `r₁`, `v₁`, `rCoord`, `tetReal`, and derivatives -/

/-- Fixed-point lower bound for $r(1) = v_1 \ln 2$ at scale $10^{11}$. -/
@[expose] def r1Lo : ℕ := 43813737000

/-- Fixed-point upper bound for $r(1) = v_1 \ln 2$ at scale $10^{11}$. -/
@[expose] def r1Hi : ℕ := 43813743000

/-- Fixed-point lower bound for $v_1 = \mathrm{tetInitCoord}(\sqrt{2})$ at scale $10^{11}$. -/
@[expose] def v1Lo : ℕ := fdivLo r1Lo ln2Hi

/-- Fixed-point upper bound for $v_1 = \mathrm{tetInitCoord}(\sqrt{2})$ at scale $10^{11}$. -/
@[expose] def v1Hi : ℕ := fdivHi r1Hi ln2Lo

private lemma r1_check_lo : evalSHi r1Lo < 2 * certScale - sqrt2Hi := by decide
private lemma r1_check_hi : 2 * certScale - sqrt2Lo < evalSLo r1Hi := by decide
private lemma r1_cap : r1Lo ≤ 70000000000 ∧ r1Hi ≤ 70000000000 := by decide

/-- Rigorous bracket for `rCoord 1 = tetInitCoord (Real.sqrt 2) * Real.log 2`. -/
theorem rCoord_one_mem_Icc :
    rCoord 1 ∈ Set.Icc ((r1Lo : ℝ) / certScale) ((r1Hi : ℝ) / certScale) := by
  have hD : (0 : ℝ) < certScale := certScale_pos
  have htet1 : tetInvRealSum (Real.sqrt 2) (rCoord 1) = 2 - Real.sqrt 2 := by
    have h := tetReal_eq (x := 1) (by norm_num)
    have h1 : tetReal 1 = Real.sqrt 2 := by
      rw [tetReal_def, Complex.ofReal_one, tet_one sqrt_two_gt_one sqrt_two_lt_etaThreshold,
        Complex.ofReal_re]
    linarith
  have hr1_le : rCoord 1 ≤ (70000000000 : ℝ) / certScale := by
    have hv1_le1 : tetInitCoord (Real.sqrt 2) ≤ 1 := by
      have hv := hasSum_tetInitCoord sqrt_two_gt_one sqrt_two_lt_etaThreshold
      rw [tetFixedPt_sqrt_two] at hv
      have hterm := hv.summable.sum_le_tsum ({1} : Finset ℕ) fun n _ ↦
        mul_nonneg (tetInvSeriesCoeff_nonneg sqrt_two_gt_one sqrt_two_lt_etaThreshold n)
          (pow_nonneg (tetInitCoord_pos sqrt_two_gt_one sqrt_two_lt_etaThreshold).le n)
      rw [hv.tsum_eq] at hterm
      simp only [Finset.sum_singleton, tetInvSeriesCoeff_one, one_mul, pow_one] at hterm
      linarith
    have hr1_eq : rCoord 1 = tetInitCoord (Real.sqrt 2) * Real.log 2 := by
      rw [rCoord_def, one_mul, Real.exp_log (Real.log_pos one_lt_two), mul_comm]
    have hln_le : Real.log 2 ≤ (70000000000 : ℝ) / certScale :=
      ln2_mem_Icc.2.trans (div_le_div_of_nonneg_right
        (by exact_mod_cast (by decide : ln2Hi ≤ 70000000000)) hD.le)
    calc rCoord 1 = tetInitCoord (Real.sqrt 2) * Real.log 2 := hr1_eq
      _ ≤ 1 * ((70000000000 : ℝ) / certScale) :=
          mul_le_mul hv1_le1 hln_le (Real.log_pos one_lt_two).le zero_le_one
      _ = (70000000000 : ℝ) / certScale := one_mul _
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have hmem := tetInvRealSum_mem_Icc (rLo := 0) (rHi := r1Lo)
      (by simp [(rCoord_pos 1).le]) hlt.le r1_cap.1
    have hchk : (evalSHi r1Lo : ℝ) / certScale <
        ((2 * certScale - sqrt2Hi : ℕ) : ℝ) / certScale :=
      div_lt_div_of_pos_right (by exact_mod_cast r1_check_lo) hD
    have hle_nat : sqrt2Hi ≤ 2 * certScale := by decide
    rw [Nat.cast_sub hle_nat, sub_div, Nat.cast_mul, Nat.cast_ofNat,
      mul_div_cancel_right₀ _ hD.ne'] at hchk
    linarith [hmem.2, sqrt2_mem_Icc.2]
  · by_contra hlt
    push Not at hlt
    have hmem := tetInvRealSum_mem_Icc (rLo := r1Hi) (rHi := 70000000000) hlt.le hr1_le le_rfl
    have hchk : ((2 * certScale - sqrt2Lo : ℕ) : ℝ) / certScale <
        (evalSLo r1Hi : ℝ) / certScale :=
      div_lt_div_of_pos_right (by exact_mod_cast r1_check_hi) hD
    have hle_nat : sqrt2Lo ≤ 2 * certScale := by decide
    rw [Nat.cast_sub hle_nat, sub_div, Nat.cast_mul, Nat.cast_ofNat,
      mul_div_cancel_right₀ _ hD.ne'] at hchk
    linarith [hmem.1, sqrt2_mem_Icc.1]

/-- Rigorous bracket for `tetInitCoord (Real.sqrt 2)`. -/
theorem tetInitCoord_sqrt_two_mem_Icc :
    tetInitCoord (Real.sqrt 2) ∈ Set.Icc ((v1Lo : ℝ) / certScale) ((v1Hi : ℝ) / certScale) := by
  have hr1_eq : rCoord 1 = tetInitCoord (Real.sqrt 2) * Real.log 2 := by
    rw [rCoord_def, one_mul, Real.exp_log (Real.log_pos one_lt_two), mul_comm]
  have hr1 := rCoord_one_mem_Icc
  have hln := ln2_mem_Icc
  have hln_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlnLo_pos : 0 < ln2Lo := by decide
  have hlnHi_pos : 0 < ln2Hi := by decide
  have hD : (0 : ℝ) < certScale := certScale_pos
  have hv_eq : tetInitCoord (Real.sqrt 2) = rCoord 1 / Real.log 2 := by
    rw [hr1_eq, mul_div_cancel_right₀ _ hln_pos.ne']
  rw [hv_eq]
  refine ⟨(fdivLo_le hlnHi_pos).trans ?_, ?_⟩
  · exact div_le_div₀ (rCoord_pos 1).le hr1.1 hln_pos hln.2
  · have hdiv_le : rCoord 1 / Real.log 2 ≤ ((r1Hi : ℝ) / certScale) / ((ln2Lo : ℝ) / certScale) :=
      div_le_div₀ (div_nonneg (Nat.cast_nonneg _) hD.le) hr1.2
        (div_pos (by exact_mod_cast hlnLo_pos) hD) hln.1
    exact hdiv_le.trans (le_fdivHi hlnLo_pos)

/-- Sound interval evaluator for `rCoord x` on `[xLo / D, xHi / D]`. -/
@[expose] def rCoordBounds (xLo xHi : ℕ) : ℕ × ℕ :=
  (fmulLo v1Lo (expNegScaledLo xHi negLogLn2Hi), fmulHi v1Hi (expNegScaledHi xLo negLogLn2Lo))

/-- Sound interval evaluator for `tetReal x` on `[xLo / D, xHi / D]`. -/
@[expose] def tetBounds (xLo xHi : ℕ) : ℕ × ℕ :=
  let (rLo, rHi) := rCoordBounds xLo xHi
  (2 * certScale - evalSHi rHi, 2 * certScale - evalSLo rLo)

/-- Sound interval evaluator for `deriv tetReal x` on `[xLo / D, xHi / D]`. -/
@[expose] def derivTetBounds (xLo xHi : ℕ) : ℕ × ℕ :=
  let (rLo, rHi) := rCoordBounds xLo xHi
  (fmulLo negLogLn2Lo (evalSpLo rLo), fmulHi negLogLn2Hi (evalSpHi rHi))

/-- Sound upper bound for `-deriv (deriv tetReal) x` on `[xLo / D, xHi / D]`. -/
@[expose] def deriv2NegTetBounds (xLo xHi : ℕ) : ℕ :=
  let (rLo, rHi) := rCoordBounds xLo xHi
  fmulHi (fmulHi negLogLn2Hi negLogLn2Hi) (evalSppHi rLo rHi)

/-- Soundness of `rCoordBounds`. -/
theorem rCoord_mem_Icc {xLo xHi : ℕ} {x : ℝ}
    (hxLo : (xLo : ℝ) / certScale ≤ x) (hxHi : x ≤ (xHi : ℝ) / certScale)
    (hprod : fmulHi xHi negLogLn2Hi ≤ 2 * certScale) :
    rCoord x ∈ Set.Icc (((rCoordBounds xLo xHi).1 : ℝ) / certScale)
      (((rCoordBounds xLo xHi).2 : ℝ) / certScale) := by
  have hx0 : 0 ≤ x := le_trans (by positivity) hxLo
  have hv := tetInitCoord_sqrt_two_mem_Icc
  have hnl := negLogLn2_mem_Icc
  have hex := expNegScaled_bounds hxLo hxHi hnl.1 hnl.2 hprod
  have hrc_eq : rCoord x =
      tetInitCoord (Real.sqrt 2) * Real.exp (-(x * (-Real.log (Real.log 2)))) := by
    rw [rCoord_def]; ring_nf
  rw [hrc_eq]
  refine ⟨(fmulLo_le _ _).trans ?_, ?_⟩
  · exact mul_le_mul hv.1 hex.1 (by positivity)
      (tetInitCoord_pos sqrt_two_gt_one sqrt_two_lt_etaThreshold).le
  · exact (mul_le_mul hv.2 hex.2 (Real.exp_pos _).le (by positivity)).trans (le_fmulHi _ _)

/-- Soundness of `tetBounds`. -/
theorem tetReal_mem_Icc {xLo xHi : ℕ} {x : ℝ}
    (hxLo : (xLo : ℝ) / certScale ≤ x) (hxHi : x ≤ (xHi : ℝ) / certScale)
    (hprod : fmulHi xHi negLogLn2Hi ≤ 2 * certScale)
    (hcap : (rCoordBounds xLo xHi).2 ≤ 70000000000) :
    tetReal x ∈ Set.Icc (((tetBounds xLo xHi).1 : ℝ) / certScale)
      (((tetBounds xLo xHi).2 : ℝ) / certScale) := by
  have hD : (0 : ℝ) < certScale := certScale_pos
  have hx_gt : -1 < x := by linarith [show (0 : ℝ) ≤ x from le_trans (by positivity) hxLo]
  have hr := rCoord_mem_Icc hxLo hxHi hprod
  have hS := tetInvRealSum_mem_Icc hr.1 hr.2 hcap
  have h0_le : 0 ≤ tetReal x := by
    rcases eq_or_lt_of_le (le_trans (by positivity) hxLo) with rfl | hx_pos
    · rw [tetReal_def, Complex.ofReal_zero, tet_zero sqrt_two_gt_one sqrt_two_lt_etaThreshold]
      norm_num
    · rw [tetReal_def]
      linarith [(tet_real_mem_Ioo sqrt_two_gt_one sqrt_two_lt_etaThreshold hx_pos).1]
  have htet_eq := tetReal_eq hx_gt
  rw [htet_eq]
  dsimp only [tetBounds]
  constructor
  · by_cases hle : evalSHi (rCoordBounds xLo xHi).2 ≤ 2 * certScale
    · rw [Nat.cast_sub hle, sub_div, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ hD.ne']
      linarith [hS.2]
    · have h0 : 2 * certScale - evalSHi (rCoordBounds xLo xHi).2 = 0 :=
        Nat.sub_eq_zero_of_le (by omega)
      rw [h0, Nat.cast_zero, zero_div]
      linarith
  · have hle : evalSLo (rCoordBounds xLo xHi).1 ≤ 2 * certScale := by
      by_contra hgt
      have hgt' : 2 * certScale < evalSLo (rCoordBounds xLo xHi).1 := by omega
      have hlt2 : 2 < (evalSLo (rCoordBounds xLo xHi).1 : ℝ) / certScale :=
        (lt_div_iff₀ hD).mpr (by exact_mod_cast hgt')
      have hsum_le : tetInvRealSum (Real.sqrt 2) (rCoord x) ≤ 2 := by linarith
      linarith [hS.1, hlt2, hsum_le]
    rw [Nat.cast_sub hle, sub_div, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ hD.ne']
    linarith [hS.1]

/-- Soundness of `derivTetBounds`. -/
theorem deriv_tetReal_mem_Icc {xLo xHi : ℕ} {x : ℝ}
    (hxLo : (xLo : ℝ) / certScale ≤ x) (hxHi : x ≤ (xHi : ℝ) / certScale)
    (hprod : fmulHi xHi negLogLn2Hi ≤ 2 * certScale)
    (hcap : (rCoordBounds xLo xHi).2 ≤ 70000000000) :
    deriv tetReal x ∈ Set.Icc (((derivTetBounds xLo xHi).1 : ℝ) / certScale)
      (((derivTetBounds xLo xHi).2 : ℝ) / certScale) := by
  have hx_gt : -1 < x := by linarith [show (0 : ℝ) ≤ x from le_trans (by positivity) hxLo]
  have hr := rCoord_mem_Icc hxLo hxHi hprod
  have hS := sum_deriv_coeff_mem_Icc hr.1 hr.2 hcap
  have hnl := negLogLn2_mem_Icc
  have hnl_pos : 0 ≤ -Real.log (Real.log 2) :=
    le_trans (by positivity) hnl.1
  rw [deriv_tetReal_eq hx_gt]
  dsimp only [derivTetBounds]
  refine ⟨(fmulLo_le _ _).trans ?_, ?_⟩
  · exact mul_le_mul hnl.1 hS.1 (by positivity) hnl_pos
  · exact (mul_le_mul hnl.2 hS.2 (le_trans (by positivity) hS.1) (by positivity)).trans
      (le_fmulHi _ _)

/-- Soundness of `deriv2NegTetBounds`. -/
theorem neg_deriv2_tetReal_le {xLo xHi : ℕ} {x : ℝ}
    (hxLo : (xLo : ℝ) / certScale ≤ x) (hxHi : x ≤ (xHi : ℝ) / certScale)
    (hprod : fmulHi xHi negLogLn2Hi ≤ 2 * certScale)
    (hcap : (rCoordBounds xLo xHi).2 ≤ 70000000000) :
    -(deriv (deriv tetReal) x) ≤ (deriv2NegTetBounds xLo xHi : ℝ) / certScale := by
  have hx_gt : -1 < x := by linarith [show (0 : ℝ) ≤ x from le_trans (by positivity) hxLo]
  have hr := rCoord_mem_Icc hxLo hxHi hprod
  have hS := sum_deriv2_coeff_le hr.1 hr.2 hcap
  have hnl := negLogLn2_mem_Icc
  have hnl_nn : 0 ≤ -Real.log (Real.log 2) := le_trans (by positivity) hnl.1
  have hsq0 : (-Real.log (Real.log 2)) ^ 2 ≤
      ((negLogLn2Hi : ℝ) / certScale) * ((negLogLn2Hi : ℝ) / certScale) := by
    rw [sq]; exact mul_le_mul hnl.2 hnl.2 hnl_nn (by positivity)
  have hsq_le : (-Real.log (Real.log 2)) ^ 2 ≤
      (fmulHi negLogLn2Hi negLogLn2Hi : ℝ) / certScale :=
    hsq0.trans (le_fmulHi _ _)
  have hsum_nn : 0 ≤ ∑' n : ℕ, (n : ℝ) ^ 2 * tetInvSeriesCoeff (Real.sqrt 2) n * rCoord x ^ n :=
    tsum_nonneg fun n ↦ mul_nonneg (mul_nonneg (sq_nonneg _)
      (tetInvSeriesCoeff_nonneg sqrt_two_gt_one sqrt_two_lt_etaThreshold n))
      (pow_nonneg (rCoord_pos x).le _)
  have hrew : -(-(Real.log (Real.log 2)) ^ 2 *
        ∑' n : ℕ, (n : ℝ) ^ 2 * tetInvSeriesCoeff (Real.sqrt 2) n * rCoord x ^ n) =
      (-Real.log (Real.log 2)) ^ 2 *
        ∑' n : ℕ, (n : ℝ) ^ 2 * tetInvSeriesCoeff (Real.sqrt 2) n * rCoord x ^ n := by ring
  rw [deriv2_tetReal_eq hx_gt, hrew]
  dsimp only [deriv2NegTetBounds]
  exact (mul_le_mul hsq_le hS hsum_nn (by positivity)).trans (le_fmulHi _ _)

/-! ### 3. Fixed point `w₂`, contraction, multiplier `λ₂`, and `u₂ = -ln λ₂` -/

/-- Fixed-point lower bound for $w_2$ at scale $10^{11}$. -/
@[expose] def w2Lo : ℕ := 154921720000

/-- Fixed-point upper bound for $w_2$ at scale $10^{11}$. -/
@[expose] def w2Hi : ℕ := 154921740000

/-- Uniform contraction bound $\mu \approx 0.22583$ on $[1.41, \infty)$ at scale $10^{11}$. -/
@[expose] def muBound : ℕ := (derivTetBounds 141000000000 141000000000).2

/-- Uniform second-derivative magnitude bound $L \approx 0.13009$ on $[1.41, \infty)$ at scale
$10^{11}$. -/
@[expose] def LBound : ℕ := deriv2NegTetBounds 141000000000 141000000000

/-- Fixed-point lower bound for $\lambda_2 = \mathrm{tet}_{\sqrt{2}}'(w_2)$ at scale $10^{11}$. -/
@[expose] def lam2Lo : ℕ := (derivTetBounds w2Lo w2Hi).1

/-- Fixed-point upper bound for $\lambda_2 = \mathrm{tet}_{\sqrt{2}}'(w_2)$ at scale $10^{11}$. -/
@[expose] def lam2Hi : ℕ := (derivTetBounds w2Lo w2Hi).2

/-- Fixed-point lower bound for $u_2 = -\ln \lambda_2$ at scale $10^{11}$. -/
@[expose] def u2Lo : ℕ := 156720185000

/-- Fixed-point upper bound for $u_2 = -\ln \lambda_2$ at scale $10^{11}$. -/
@[expose] def u2Hi : ℕ := 156720234000

/-- Upper bound for the Koenigs ratio $q = \mu^2 / \lambda_2$ at scale $10^{11}$. -/
@[expose] def qHi : ℕ := fdivHi (fmulHi muBound muBound) lam2Lo

private lemma cert_141_ok :
    fmulHi 141000000000 negLogLn2Hi ≤ 2 * certScale ∧
    (rCoordBounds 141000000000 141000000000).2 ≤ 70000000000 ∧
    141000000000 < (tetBounds 141000000000 141000000000).1 ∧
    muBound < certScale := by decide

private lemma cert_w2_ok :
    w2Lo < w2Hi ∧ 141000000000 ≤ w2Lo ∧ w2Hi ≤ 2 * certScale ∧
    fmulHi w2Lo negLogLn2Hi ≤ 2 * certScale ∧
    (rCoordBounds w2Lo w2Lo).2 ≤ 70000000000 ∧
    fmulHi w2Hi negLogLn2Hi ≤ 2 * certScale ∧
    (rCoordBounds w2Hi w2Hi).2 ≤ 70000000000 ∧
    (rCoordBounds w2Lo w2Hi).2 ≤ 70000000000 ∧
    w2Lo < (tetBounds w2Lo w2Lo).1 ∧ (tetBounds w2Hi w2Hi).2 < w2Hi := by decide

private lemma cert_u2_ok :
    0 < lam2Lo ∧ lam2Hi < certScale ∧ lam2Hi < expNegHalfHorner15Lo u2Lo ∧
    expNegHalfHorner15Hi u2Hi < lam2Lo ∧ u2Lo < u2Hi ∧ u2Hi ≤ 2 * certScale ∧
    qHi < certScale := by decide

private lemma rCoord_le_of_le {a b : ℝ} (hab : a ≤ b) : rCoord b ≤ rCoord a := by
  have hlog_neg : Real.log (Real.log 2) < 0 :=
    Real.log_neg (Real.log_pos one_lt_two)
      (ln2_mem_Icc.2.trans_lt ((div_lt_one certScale_pos).mpr
        (by exact_mod_cast (by decide : ln2Hi < certScale))))
  rw [rCoord_def, rCoord_def]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hab hlog_neg.le))
    (tetInitCoord_pos sqrt_two_gt_one sqrt_two_lt_etaThreshold).le

/-- Uniform upper bound `deriv tetReal x ≤ muBound / D` for all `x ≥ 1.41`. -/
theorem deriv_tetReal_le_muBound {x : ℝ} (hx : (1.41 : ℝ) ≤ x) :
    deriv tetReal x ≤ (muBound : ℝ) / certScale := by
  have hx141 : ((141000000000 : ℕ) : ℝ) / certScale = 1.41 := by
    rw [certScale_eq]; norm_num
  have hr_le : rCoord x ≤ rCoord 1.41 := rCoord_le_of_le hx
  have hr_bd := rCoord_mem_Icc (xLo := 141000000000) (xHi := 141000000000)
    hx141.le hx141.ge cert_141_ok.1
  have hr_cap : rCoord 1.41 ≤ (70000000000 : ℝ) / certScale := hr_bd.2.trans
    (div_le_div_of_nonneg_right (by exact_mod_cast cert_141_ok.2.1) certScale_pos.le)
  have hcr : 5 / 4 * rCoord 1.41 < 1 := by
    have : (5 : ℝ) / 4 * ((70000000000 : ℝ) / certScale) < 1 := by
      rw [certScale_eq]; norm_num
    linarith
  have hsx0 := summable_pow_mul_coeff (rCoord_pos x).le
    (by linarith [hr_le, hcr] : 5 / 4 * rCoord x < 1) 1
  have hs10 := summable_pow_mul_coeff (rCoord_pos 1.41).le hcr 1
  have hsx : Summable fun n : ℕ ↦ (n : ℝ) * tetInvSeriesCoeff (Real.sqrt 2) n * rCoord x ^ n := by
    simpa [pow_one] using hsx0
  have hs1 : Summable fun n : ℕ ↦
      (n : ℝ) * tetInvSeriesCoeff (Real.sqrt 2) n * rCoord 1.41 ^ n := by
    simpa [pow_one] using hs10
  have hts : (∑' n : ℕ, (n : ℝ) * tetInvSeriesCoeff (Real.sqrt 2) n * rCoord x ^ n) ≤
      ∑' n : ℕ, (n : ℝ) * tetInvSeriesCoeff (Real.sqrt 2) n * rCoord 1.41 ^ n :=
    hsx.tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (rCoord_pos x).le hr_le n)
      (mul_nonneg (Nat.cast_nonneg _)
        (tetInvSeriesCoeff_nonneg sqrt_two_gt_one sqrt_two_lt_etaThreshold n))) hs1
  have hnl_pos : 0 ≤ -Real.log (Real.log 2) :=
    le_trans (by positivity) negLogLn2_mem_Icc.1
  have h141 := deriv_tetReal_mem_Icc (xLo := 141000000000) (xHi := 141000000000)
    hx141.le hx141.ge cert_141_ok.1 cert_141_ok.2.1
  rw [deriv_tetReal_eq (by linarith : -1 < x)]
  have hle1 : (-Real.log (Real.log 2)) *
      (∑' n : ℕ, (n : ℝ) * tetInvSeriesCoeff (Real.sqrt 2) n * rCoord x ^ n) ≤
      deriv tetReal 1.41 := by
    rw [deriv_tetReal_eq (by norm_num)]
    exact mul_le_mul_of_nonneg_left hts hnl_pos
  exact hle1.trans h141.2

/-- Uniform upper bound `-deriv (deriv tetReal) x ≤ LBound / D` for all `x ≥ 1.41`. -/
theorem neg_deriv2_tetReal_le_LBound {x : ℝ} (hx : (1.41 : ℝ) ≤ x) :
    -(deriv (deriv tetReal) x) ≤ (LBound : ℝ) / certScale := by
  have hx141 : ((141000000000 : ℕ) : ℝ) / certScale = 1.41 := by
    rw [certScale_eq]; norm_num
  have hr_le : rCoord x ≤ rCoord 1.41 := rCoord_le_of_le hx
  have hr_bd := rCoord_mem_Icc (xLo := 141000000000) (xHi := 141000000000)
    hx141.le hx141.ge cert_141_ok.1
  have hr_cap : rCoord 1.41 ≤ (70000000000 : ℝ) / certScale := hr_bd.2.trans
    (div_le_div_of_nonneg_right (by exact_mod_cast cert_141_ok.2.1) certScale_pos.le)
  have hcr : 5 / 4 * rCoord 1.41 < 1 := by
    have : (5 : ℝ) / 4 * ((70000000000 : ℝ) / certScale) < 1 := by
      rw [certScale_eq]; norm_num
    linarith
  have hsx := summable_pow_mul_coeff (rCoord_pos x).le
    (by linarith [hr_le, hcr] : 5 / 4 * rCoord x < 1) 2
  have hs1 := summable_pow_mul_coeff (rCoord_pos 1.41).le hcr 2
  have hts : (∑' n : ℕ, (n : ℝ) ^ 2 * tetInvSeriesCoeff (Real.sqrt 2) n * rCoord x ^ n) ≤
      ∑' n : ℕ, (n : ℝ) ^ 2 * tetInvSeriesCoeff (Real.sqrt 2) n * rCoord 1.41 ^ n :=
    hsx.tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (rCoord_pos x).le hr_le n)
      (mul_nonneg (sq_nonneg _)
        (tetInvSeriesCoeff_nonneg sqrt_two_gt_one sqrt_two_lt_etaThreshold n))) hs1
  have h141 := neg_deriv2_tetReal_le (xLo := 141000000000) (xHi := 141000000000)
    hx141.le hx141.ge cert_141_ok.1 cert_141_ok.2.1
  have hrew1 : -(-(Real.log (Real.log 2)) ^ 2 *
        ∑' n : ℕ, (n : ℝ) ^ 2 * tetInvSeriesCoeff (Real.sqrt 2) n * rCoord x ^ n) =
      Real.log (Real.log 2) ^ 2 *
        ∑' n : ℕ, (n : ℝ) ^ 2 * tetInvSeriesCoeff (Real.sqrt 2) n * rCoord x ^ n := by ring
  have hrew2 : -(-(Real.log (Real.log 2)) ^ 2 *
        ∑' n : ℕ, (n : ℝ) ^ 2 * tetInvSeriesCoeff (Real.sqrt 2) n * rCoord 1.41 ^ n) =
      Real.log (Real.log 2) ^ 2 *
        ∑' n : ℕ, (n : ℝ) ^ 2 * tetInvSeriesCoeff (Real.sqrt 2) n * rCoord 1.41 ^ n := by ring
  rw [deriv2_tetReal_eq (by linarith : -1 < x), hrew1]
  have hle1 : Real.log (Real.log 2) ^ 2 *
      (∑' n : ℕ, (n : ℝ) ^ 2 * tetInvSeriesCoeff (Real.sqrt 2) n * rCoord x ^ n) ≤
      -(deriv (deriv tetReal) 1.41) := by
    rw [deriv2_tetReal_eq (by norm_num), hrew2]
    exact mul_le_mul_of_nonneg_left hts (sq_nonneg _)
  exact hle1.trans h141

/-- `tetReal` is differentiable at every `t > -1` with derivative `deriv tetReal t`. -/
theorem hasDerivAt_tetReal {t : ℝ} (ht : -1 < t) :
    HasDerivAt tetReal (deriv tetReal t) t := by
  have han := analyticOnNhd_tet sqrt_two_gt_one sqrt_two_lt_etaThreshold (t : ℂ) (by simpa using ht)
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t han.differentiableAt.hasDerivAt.comp_ofReal
  have h1 : HasDerivAt (fun y : ℝ ↦ (tet (Real.sqrt 2) (y : ℂ)).re)
      (deriv (tet (Real.sqrt 2)) (t : ℂ)).re t := by
    simpa [Function.comp_def] using h
  have h' : HasDerivAt tetReal (deriv (tet (Real.sqrt 2)) (t : ℂ)).re t :=
    h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ tetReal_def y)
  exact h'.congr_deriv h'.deriv.symm

/-- `tetReal` is a contraction on `[1.41, ∞)` with factor `muBound / certScale < 1`. -/
theorem tetReal_contraction {x y : ℝ} (hx : (1.41 : ℝ) ≤ x) (hy : (1.41 : ℝ) ≤ y) :
    |tetReal x - tetReal y| ≤ ((muBound : ℝ) / certScale) * |x - y| := by
  have hbd : ∀ t ∈ Set.Icc (min x y) (max x y), ‖deriv tetReal t‖ ≤ (muBound : ℝ) / certScale := by
    intro t ht
    have ht141 : (1.41 : ℝ) ≤ t := (le_min hx hy).trans ht.1
    have hd_pos : 0 < deriv tetReal t := by
      rw [show tetReal = fun u : ℝ ↦ (tet (Real.sqrt 2) (u : ℂ)).re from funext tetReal_def]
      exact deriv_tet_real_pos sqrt_two_gt_one sqrt_two_lt_etaThreshold (by linarith)
    rw [Real.norm_of_nonneg hd_pos.le]
    exact deriv_tetReal_le_muBound ht141
  have hcon := (convex_Icc (min x y) (max x y)).norm_image_sub_le_of_norm_deriv_le
    (fun t ht ↦ (hasDerivAt_tetReal (by linarith [le_min hx hy, ht.1])).differentiableAt)
    hbd ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
  simpa [Real.norm_eq_abs, mul_comm] using hcon

/-- Existence and uniqueness of the fixed point `w₂` of `tetReal` in `[w2Lo / D, w2Hi / D]`. -/
theorem existsUnique_fixedPtF2 :
    ∃! w : ℝ, w ∈ Set.Icc ((w2Lo : ℝ) / certScale) ((w2Hi : ℝ) / certScale) ∧ tetReal w = w := by
  have hD : (0 : ℝ) < certScale := certScale_pos
  have hwLo_lt : (w2Lo : ℝ) / certScale < (w2Hi : ℝ) / certScale :=
    div_lt_div_of_pos_right (by exact_mod_cast cert_w2_ok.1) hD
  have hwLo_pos : (1.41 : ℝ) ≤ (w2Lo : ℝ) / certScale := by
    have h141 : ((141000000000 : ℕ) : ℝ) / certScale = 1.41 := by rw [certScale_eq]; norm_num
    rw [← h141]; exact div_le_div_of_nonneg_right (by exact_mod_cast cert_w2_ok.2.1) hD.le
  have hcont : ContinuousOn (fun t : ℝ ↦ tetReal t - t)
      (Set.Icc ((w2Lo : ℝ) / certScale) ((w2Hi : ℝ) / certScale)) := by
    intro t ht
    exact ((hasDerivAt_tetReal (by linarith [ht.1])).continuousAt.sub
      continuousAt_id).continuousWithinAt
  have hLo_b := tetReal_mem_Icc (xLo := w2Lo) (xHi := w2Lo) le_rfl le_rfl
    cert_w2_ok.2.2.2.1 cert_w2_ok.2.2.2.2.1
  have hLo_gt : 0 < tetReal ((w2Lo : ℝ) / certScale) - (w2Lo : ℝ) / certScale := by
    have hchk : (w2Lo : ℝ) / certScale < ((tetBounds w2Lo w2Lo).1 : ℝ) / certScale :=
      div_lt_div_of_pos_right (by exact_mod_cast cert_w2_ok.2.2.2.2.2.2.2.2.1) hD
    linarith [hLo_b.1]
  have hHi_b := tetReal_mem_Icc (xLo := w2Hi) (xHi := w2Hi) le_rfl le_rfl
    cert_w2_ok.2.2.2.2.2.1 cert_w2_ok.2.2.2.2.2.2.1
  have hHi_lt : tetReal ((w2Hi : ℝ) / certScale) - (w2Hi : ℝ) / certScale < 0 := by
    have hchk : ((tetBounds w2Hi w2Hi).2 : ℝ) / certScale < (w2Hi : ℝ) / certScale :=
      div_lt_div_of_pos_right (by exact_mod_cast cert_w2_ok.2.2.2.2.2.2.2.2.2) hD
    linarith [hHi_b.2]
  have hivt := intermediate_value_Icc' hwLo_lt.le hcont
  obtain ⟨w, hw_mem, hw_eq⟩ := hivt ⟨hHi_lt.le, hLo_gt.le⟩
  refine ⟨w, ⟨hw_mem, by dsimp only at hw_eq; linarith⟩, fun w' ⟨hw'_mem, hw'_eq⟩ ↦ ?_⟩
  have hcon := tetReal_contraction (hwLo_pos.trans hw'_mem.1) (hwLo_pos.trans hw_mem.1)
  rw [hw'_eq, show tetReal w = w from by dsimp only at hw_eq; linarith] at hcon
  have hmu_lt : (muBound : ℝ) / certScale < 1 :=
    (div_lt_one hD).mpr (by exact_mod_cast cert_141_ok.2.2.2)
  by_contra hne
  have hpos : 0 < |w' - w| := abs_pos.mpr (sub_ne_zero.mpr hne)
  nlinarith

/-- Canonical real fixed point $w_2 \in [1.5492172, 1.5492174]$ of $\mathrm{tet}_{\sqrt{2}}$. -/
noncomputable def fixedPtF2 : ℝ := Classical.choose existsUnique_fixedPtF2.exists

/-- Definitional unfolding of `fixedPtF2`. -/
theorem fixedPtF2_def : fixedPtF2 = Classical.choose existsUnique_fixedPtF2.exists := by rfl

/-- Verified bracket `fixedPtF2 ∈ [w2Lo / D, w2Hi / D]`. -/
theorem fixedPtF2_mem_Icc :
    fixedPtF2 ∈ Set.Icc ((w2Lo : ℝ) / certScale) ((w2Hi : ℝ) / certScale) :=
  (Classical.choose_spec existsUnique_fixedPtF2.exists).1

/-- Fixed-point identity `tetReal fixedPtF2 = fixedPtF2`. -/
theorem tetReal_fixedPtF2 : tetReal fixedPtF2 = fixedPtF2 :=
  (Classical.choose_spec existsUnique_fixedPtF2.exists).2

/-- Uniqueness of `fixedPtF2` among all fixed points of `tetReal` in `[1.41, ∞)`. -/
theorem fixedPtF2_unique {w : ℝ} (hw : (1.41 : ℝ) ≤ w) (hfix : tetReal w = w) :
    w = fixedPtF2 := by
  have hw2_ge : (1.41 : ℝ) ≤ fixedPtF2 := by
    have h141 : ((141000000000 : ℕ) : ℝ) / certScale = 1.41 := by rw [certScale_eq]; norm_num
    have hlo : (1.41 : ℝ) ≤ (w2Lo : ℝ) / certScale := by
      rw [← h141]
      exact div_le_div_of_nonneg_right (by exact_mod_cast cert_w2_ok.2.1) certScale_pos.le
    exact hlo.trans fixedPtF2_mem_Icc.1
  have hcon := tetReal_contraction hw hw2_ge
  rw [hfix, tetReal_fixedPtF2] at hcon
  have hmu_lt : (muBound : ℝ) / certScale < 1 :=
    (div_lt_one certScale_pos).mpr (by exact_mod_cast cert_141_ok.2.2.2)
  by_contra hne
  have hpos : 0 < |w - fixedPtF2| := abs_pos.mpr (sub_ne_zero.mpr hne)
  nlinarith

/-- Invariance of `[1.41, 2]` under `tetReal`. -/
theorem tetReal_mapsTo_Icc : Set.MapsTo tetReal (Set.Icc (1.41 : ℝ) 2) (Set.Icc (1.41 : ℝ) 2) := by
  intro x hx
  have h141 : ((141000000000 : ℕ) : ℝ) / certScale = 1.41 := by rw [certScale_eq]; norm_num
  have h141_b := tetReal_mem_Icc (xLo := 141000000000) (xHi := 141000000000)
    h141.le h141.ge cert_141_ok.1 cert_141_ok.2.1
  have hlt141 : 1.41 < tetReal 1.41 := by
    have hchk : (1.41 : ℝ) < ((tetBounds 141000000000 141000000000).1 : ℝ) / certScale := by
      rw [← h141]; exact div_lt_div_of_pos_right (by exact_mod_cast cert_141_ok.2.2.1) certScale_pos
    exact hchk.trans_le h141_b.1
  have hmono : tetReal 1.41 ≤ tetReal x := by
    rw [tetReal_def, tetReal_def]
    exact (strictMonoOn_tet_real sqrt_two_gt_one sqrt_two_lt_etaThreshold).monotoneOn
      (Set.mem_Ioi.mpr (by norm_num)) (Set.mem_Ioi.mpr (by linarith [hx.1])) hx.1
  have hmem := tet_real_mem_Ioo (x := x) sqrt_two_gt_one sqrt_two_lt_etaThreshold
    (by linarith [hx.1])
  rw [tetFixedPt_sqrt_two] at hmem
  exact ⟨by linarith [hlt141, hmono], by rw [tetReal_def]; exact hmem.2.le⟩

/-- Real iterates of `tet (Real.sqrt 2)` on `[1.41, 2]` stay in `[1.41, 2]` and converge to
`fixedPtF2`. -/
theorem tet_iterate_tendsto_w2 {x : ℝ} (hx : x ∈ Set.Icc (1.41 : ℝ) 2) :
    Tendsto (fun k : ℕ ↦ (tet (Real.sqrt 2))^[k] (x : ℂ)) atTop (𝓝 (fixedPtF2 : ℂ)) := by
  have hiter_eq : ∀ k : ℕ, (tet (Real.sqrt 2))^[k] (x : ℂ) = (tetReal^[k] x : ℂ) ∧
      tetReal^[k] x ∈ Set.Icc (1.41 : ℝ) 2 := fun k ↦ by
    induction k with
    | zero => exact ⟨rfl, hx⟩
    | succ k ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih.1]
      have hk_pos : 0 < tetReal^[k] x := by linarith [ih.2.1]
      refine ⟨Complex.ext (by rw [tetReal_def]; rfl)
        (tet_real_im_eq_zero sqrt_two_gt_one sqrt_two_lt_etaThreshold (by linarith)),
        tetReal_mapsTo_Icc ih.2⟩
  have hw2_ge : (1.41 : ℝ) ≤ fixedPtF2 := by
    have h141 : ((141000000000 : ℕ) : ℝ) / certScale = 1.41 := by rw [certScale_eq]; norm_num
    have hlo : (1.41 : ℝ) ≤ (w2Lo : ℝ) / certScale := by
      rw [← h141]
      exact div_le_div_of_nonneg_right (by exact_mod_cast cert_w2_ok.2.1) certScale_pos.le
    exact hlo.trans fixedPtF2_mem_Icc.1
  have hmu_lt : (muBound : ℝ) / certScale < 1 :=
    (div_lt_one certScale_pos).mpr (by exact_mod_cast cert_141_ok.2.2.2)
  have hdist : ∀ k : ℕ, |tetReal^[k] x - fixedPtF2| ≤
      ((muBound : ℝ) / certScale) ^ k * |x - fixedPtF2| := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_apply', pow_succ']
      calc |tetReal (tetReal^[k] x) - fixedPtF2|
          = |tetReal (tetReal^[k] x) - tetReal fixedPtF2| := by rw [tetReal_fixedPtF2]
        _ ≤ ((muBound : ℝ) / certScale) * |tetReal^[k] x - fixedPtF2| :=
            tetReal_contraction (hiter_eq k).2.1 hw2_ge
        _ ≤ ((muBound : ℝ) / certScale) * (((muBound : ℝ) / certScale) ^ k * |x - fixedPtF2|) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = ((muBound : ℝ) / certScale) * ((muBound : ℝ) / certScale) ^ k * |x - fixedPtF2| := by
            ring
  have htend_pow :
      Tendsto (fun k : ℕ ↦ ((muBound : ℝ) / certScale) ^ k * |x - fixedPtF2|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hmu_lt).mul_const
      |x - fixedPtF2|
  have htend_norm : Tendsto (fun k : ℕ ↦ ‖tetReal^[k] x - fixedPtF2‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by simpa [Real.norm_eq_abs] using hdist k) htend_pow
  have htend_r : Tendsto (fun k : ℕ ↦ tetReal^[k] x) atTop (𝓝 fixedPtF2) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr htend_norm
  have heq_fn : (fun k : ℕ ↦ (tet (Real.sqrt 2))^[k] (x : ℂ)) =
      fun k : ℕ ↦ (tetReal^[k] x : ℂ) := funext fun k ↦ (hiter_eq k).1
  rw [heq_fn]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp htend_r

/-- Complex fixed-point identity `tet (Real.sqrt 2) fixedPtF2 = fixedPtF2`. -/
theorem tet_sqrt_two_fixedPtF2 :
    tet (Real.sqrt 2) (fixedPtF2 : ℂ) = (fixedPtF2 : ℂ) := by
  have hw2_gt : -1 < fixedPtF2 := by
    have hlo : (0 : ℝ) < (w2Lo : ℝ) / certScale :=
      div_pos (by exact_mod_cast (by decide : 0 < w2Lo)) certScale_pos
    linarith [fixedPtF2_mem_Icc.1]
  have hre : (tet (Real.sqrt 2) (fixedPtF2 : ℂ)).re = (fixedPtF2 : ℂ).re := by
    rw [← tetReal_def, tetReal_fixedPtF2, Complex.ofReal_re]
  exact Complex.ext hre
    (tet_real_im_eq_zero sqrt_two_gt_one sqrt_two_lt_etaThreshold hw2_gt)

/-- For real `t > -1`, the complex derivative of `tet (Real.sqrt 2)` at `t` equals the real
derivative of `tetReal` at `t`. -/
theorem deriv_tet_sqrt_two_ofReal {t : ℝ} (ht : -1 < t) :
    deriv (tet (Real.sqrt 2)) (t : ℂ) = ((deriv tetReal t : ℝ) : ℂ) := by
  have han := analyticOnNhd_tet sqrt_two_gt_one sqrt_two_lt_etaThreshold (t : ℂ) (by simpa using ht)
  have hc : HasDerivAt (fun u : ℝ ↦ tet (Real.sqrt 2) (u : ℂ))
      (deriv (tet (Real.sqrt 2)) (t : ℂ)) t := by
    simpa using han.differentiableAt.hasDerivAt.comp_ofReal
  have hr : HasDerivAt (fun u : ℝ ↦ ((tetReal u : ℝ) : ℂ)) ((deriv tetReal t : ℝ) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_tetReal ht)
  have hev : (fun u : ℝ ↦ tet (Real.sqrt 2) (u : ℂ)) =ᶠ[𝓝 t]
      fun u : ℝ ↦ ((tetReal u : ℝ) : ℂ) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
    exact Complex.ext (by rw [tetReal_def]; rfl)
      (tet_real_im_eq_zero sqrt_two_gt_one sqrt_two_lt_etaThreshold hu)
  exact hc.unique (hr.congr_of_eventuallyEq hev)

/-- Rigorous bracket for the multiplier $\lambda_2 = \mathrm{tet}_{\sqrt{2}}'(w_2)$. -/
theorem lam2_mem_Icc :
    deriv tetReal fixedPtF2 ∈ Set.Icc ((lam2Lo : ℝ) / certScale) ((lam2Hi : ℝ) / certScale) := by
  have hw := fixedPtF2_mem_Icc
  exact deriv_tetReal_mem_Icc hw.1 hw.2 cert_w2_ok.2.2.2.2.2.1 cert_w2_ok.2.2.2.2.2.2.2.1

/-- Rigorous bracket for $u_2 = -\ln \lambda_2$. -/
theorem negLogLam2_mem_Icc :
    -Real.log (deriv tetReal fixedPtF2) ∈
      Set.Icc ((u2Lo : ℝ) / certScale) ((u2Hi : ℝ) / certScale) := by
  have hD : (0 : ℝ) < certScale := certScale_pos
  have hlam := lam2_mem_Icc
  have hlam_pos : 0 < deriv tetReal fixedPtF2 :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast cert_u2_ok.1) hD) hlam.1
  have huLo_le : u2Lo ≤ 2 * certScale := le_trans cert_u2_ok.2.2.2.2.1.le cert_u2_ok.2.2.2.2.2.1
  have hbLo := (expNegHalfHorner15_bounds (x := (u2Lo : ℝ) / certScale) le_rfl le_rfl huLo_le).1
  have h1 : deriv tetReal fixedPtF2 < Real.exp (-((u2Lo : ℝ) / certScale)) := by
    have hchk : (lam2Hi : ℝ) / certScale < (expNegHalfHorner15Lo u2Lo : ℝ) / certScale :=
      div_lt_div_of_pos_right (by exact_mod_cast cert_u2_ok.2.2.1) hD
    exact hlam.2.trans_lt (hchk.trans_le hbLo)
  have hbHi := (expNegHalfHorner15_bounds (x := (u2Hi : ℝ) / certScale)
    le_rfl le_rfl cert_u2_ok.2.2.2.2.2.1).2
  have h2 : Real.exp (-((u2Hi : ℝ) / certScale)) < deriv tetReal fixedPtF2 := by
    have hchk : (expNegHalfHorner15Hi u2Hi : ℝ) / certScale < (lam2Lo : ℝ) / certScale :=
      div_lt_div_of_pos_right (by exact_mod_cast cert_u2_ok.2.2.2.1) hD
    exact (hbHi.trans_lt hchk).trans_le hlam.1
  constructor
  · have h3 := Real.log_lt_log hlam_pos h1
    rw [Real.log_exp] at h3
    linarith
  · have h3 := Real.log_lt_log (Real.exp_pos _) h2
    rw [Real.log_exp] at h3
    linarith

/-- The certified Koenigs convergence ratio `qHi` is strictly less than `certScale`. -/
theorem qHi_lt_certScale : qHi < certScale :=
  cert_u2_ok.2.2.2.2.2.2

/-- Sound upper bound `((muBound / D) ^ 2) / lam2 ≤ qHi / D < 1`. -/
theorem muBound_sq_div_lam2_le_qHi :
    ((muBound : ℝ) / certScale) ^ 2 / deriv tetReal fixedPtF2 ≤ (qHi : ℝ) / certScale ∧
      (qHi : ℝ) / certScale < 1 := by
  have hD : (0 : ℝ) < certScale := certScale_pos
  have hlamLo_pos : (0 : ℝ) < (lam2Lo : ℝ) / certScale :=
    div_pos (by exact_mod_cast cert_u2_ok.1) hD
  have hnum : ((muBound : ℝ) / certScale) ^ 2 ≤ (fmulHi muBound muBound : ℝ) / certScale := by
    rw [sq]; exact le_fmulHi muBound muBound
  have hdiv : ((muBound : ℝ) / certScale) ^ 2 / deriv tetReal fixedPtF2 ≤
      ((fmulHi muBound muBound : ℝ) / certScale) / ((lam2Lo : ℝ) / certScale) :=
    div_le_div₀ (div_nonneg (Nat.cast_nonneg _) hD.le) hnum hlamLo_pos lam2_mem_Icc.1
  exact ⟨hdiv.trans (le_fdivHi cert_u2_ok.1),
    (div_lt_one hD).mpr (by exact_mod_cast qHi_lt_certScale)⟩

end Papers.arxiv_2106_03935
