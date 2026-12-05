module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swaine Chen, Nico Temme, "A distribution
   function from population genetics statistics using Stirling numbers of the first kind:
   Asymptotics, inversion and numerical evaluation", arXiv:2111.11221,
   https://arxiv.org/abs/2111.11221, DOI: https://doi.org/10.1090/mcom/3711. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Stirling
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Cumulative Distribution Sums of Stirling Numbers of the First Kind

This module formalizes the core definitions and exact algebraic, analytic, and contour-integral
identities of Sections 1 and 2 (together with the shifted sums of Section 3) of Swaine L. Chen
and Nico M. Temme, *"A distribution function from population genetics statistics using Stirling
numbers of the first kind: Asymptotics, inversion and numerical evaluation"*
(`arXiv:2111.11221v1`).

## Main declarations

* `Papers.arxiv_2111_11221.stirlingSumS`: the normalized upper tail sum $S'_{n,m}(\theta)$.
* `Papers.arxiv_2111_11221.stirlingSumT`: the complementary lower sum $T'_{n,m}(\theta)$.
* `Papers.arxiv_2111_11221.fuFs`: Fu's population genetics statistic $F_s$.
* `Papers.arxiv_2111_11221.shiftedStirlingSumS` / `shiftedStirlingSumT`: shifted representations
  $S_{n+1,m+1}(\theta)$ and $T_{n+1,m+1}(\theta)$.
* `Papers.arxiv_2111_11221.signedStirlingFirst_eq_circleIntegral`: Cauchy contour integral for
  $(-1)^{n-k} S_n^{(k)}$.
* `Papers.arxiv_2111_11221.stirlingSumS_rec` / `stirlingSumS_init_values`: Theorem 2.1 recursion
  and initial values.

## Source correspondence

* `SumAsy02-Rev.tex`, ``–``,
  ``–``, ``, ``,
  `` (`arXiv:2111.11221v1`).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_11221

open Polynomial

/-! ### Pochhammer and Stirling number identities -/

/-- Sign-cancellation bridge `(-1)^(n - k) * S_n^{(k)} = c(n, k)` between signed and unsigned
Stirling numbers of the first kind in any ring. -/
theorem neg_one_pow_mul_signedStirlingFirst {R : Type*} [Ring R] (n k : ℕ) :
    (-1 : R) ^ (n - k) * (Nat.signedStirlingFirst n k : R) = (Nat.stirlingFirst n k : R) := by
  rw [Nat.signedStirlingFirst_def]
  push_cast
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

private lemma eval_sum_polynomial {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (evalRingHom x) f s

/-- Expansion of the rising Pochhammer symbol `(θ)_n` in signed Stirling numbers of the first kind
(``). -/
theorem ascPochhammer_eval_eq_sum_signedStirlingFirst {R : Type*} [CommRing R] (n : ℕ) (θ : R) :
    (ascPochhammer R n).eval θ =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ (n - k) * (Nat.signedStirlingFirst n k : R) * θ ^ k := by
  rw [ascPochhammer_eq_sum_C_stirlingFirst, eval_sum_polynomial]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [neg_one_pow_mul_signedStirlingFirst]

/-- Product and Gamma-ratio representations of the rising Pochhammer symbol `(θ)_n` for `θ > 0`
(``). -/
theorem ascPochhammer_eval_eq_prod_and_gamma (n : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    (ascPochhammer ℝ n).eval θ = (∏ k ∈ Finset.range n, (θ + (k : ℝ))) ∧
      (ascPochhammer ℝ n).eval θ = Real.Gamma (θ + (n : ℝ)) / Real.Gamma θ := by
  induction n with
  | zero =>
    simp [(Real.Gamma_pos_of_pos hθ).ne']
  | succ n ih =>
    rcases ih with ⟨ih_prod, ih_gamma⟩
    rw [ascPochhammer_succ_eval]
    refine ⟨by rw [Finset.prod_range_succ, ih_prod], ?_⟩
    have hθn : θ + (n : ℝ) ≠ 0 := by positivity
    have hΓ : Real.Gamma θ ≠ 0 := (Real.Gamma_pos_of_pos hθ).ne'
    rw [ih_gamma, Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one hθn]
    field_simp

/-- Special values of the signed Stirling numbers of the first kind (``). -/
theorem signedStirlingFirst_special_values :
    (∀ n : ℕ, Nat.signedStirlingFirst n n = 1) ∧
      (∀ n : ℕ, 1 ≤ n → Nat.signedStirlingFirst n 0 = 0) ∧
      (∀ n : ℕ, 1 ≤ n →
        Nat.signedStirlingFirst n 1 = (-1 : ℤ) ^ (n - 1) * ((n - 1).factorial : ℤ)) := by
  refine ⟨Nat.signedStirlingFirst_self, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact Nat.signedStirlingFirst_succ_zero m
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa using Nat.signedStirlingFirst_one_right m

/-- Recurrence relation `S_{n+1}^{(k)} = S_n^{(k-1)} - n S_n^{(k)}` for signed Stirling numbers of
the first kind with `1 ≤ k` (``). -/
theorem signedStirlingFirst_rec (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Nat.signedStirlingFirst (n + 1) k =
      Nat.signedStirlingFirst n (k - 1) - (n : ℤ) * Nat.signedStirlingFirst n k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa using Nat.signedStirlingFirst_succ_succ n j

private lemma circleIntegrable_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (c : ℂ) (R : ℝ)
    (hf : ∀ i ∈ s, CircleIntegrable (f i) c R) :
    CircleIntegrable (fun z ↦ ∑ i ∈ s, f i z) c R := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma circleIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (c : ℂ) (R : ℝ)
    (hf : ∀ i ∈ s, CircleIntegrable (f i) c R) :
    (∮ z in C(c, R), ∑ i ∈ s, f i z) = ∑ i ∈ s, ∮ z in C(c, R), f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [circleIntegral]
  | insert a s ha ih =>
    have ha_int : CircleIntegrable (f a) c R := hf a (Finset.mem_insert_self a s)
    have hs_int : CircleIntegrable (fun z ↦ ∑ i ∈ s, f i z) c R :=
      circleIntegrable_sum s f c R fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [circleIntegral.integral_add ha_int hs_int,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Cauchy contour integral representation of the Stirling numbers of the first kind on a circle
`C(0, ρ)` of radius `ρ > 0` around the origin (``). -/
theorem signedStirlingFirst_eq_circleIntegral (n k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ((-1 : ℂ) ^ (n - k) * (Nat.signedStirlingFirst n k : ℂ)) =
      (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∮ z in C(0, ρ), (ascPochhammer ℂ n).eval z / z ^ (k + 1) := by
  rw [neg_one_pow_mul_signedStirlingFirst]
  have hz_ne : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, z ≠ 0 := by
    intro z hz h0
    rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz
    exact hρ.ne hz
  have hfun : Set.EqOn (fun z : ℂ ↦ (ascPochhammer ℂ n).eval z / z ^ (k + 1))
      (fun z : ℂ ↦ ∑ j ∈ Finset.range (n + 1),
        (Nat.stirlingFirst n j : ℂ) * (z - 0) ^ ((j : ℤ) - (k : ℤ) - 1))
      (Metric.sphere (0 : ℂ) ρ) := by
    intro z hz
    dsimp only
    rw [ascPochhammer_eq_sum_C_stirlingFirst, eval_sum_polynomial, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [eval_mul, eval_C, eval_pow, eval_X, mul_div_assoc, sub_zero]
    congr 1
    rw [← zpow_natCast z j, ← zpow_natCast z (k + 1), ← zpow_sub₀ (hz_ne z hz)]
    push_cast
    ring_nf
  rw [circleIntegral.integral_congr hρ.le hfun]
  have hint : ∀ j ∈ Finset.range (n + 1),
      CircleIntegrable (fun z : ℂ ↦
        (Nat.stirlingFirst n j : ℂ) * (z - 0) ^ ((j : ℤ) - (k : ℤ) - 1)) 0 ρ := fun j _ ↦
    (ContinuousOn.zpow₀ (continuousOn_id.sub continuousOn_const) _ fun z hz ↦
      Or.inl (by simpa using hz_ne z hz)).const_mul _ |>.circleIntegrable hρ.le
  rw [circleIntegral_sum _ _ _ _ hint]
  have heval : ∀ j : ℕ,
      (∮ z in C(0, ρ), (Nat.stirlingFirst n j : ℂ) * (z - 0) ^ ((j : ℤ) - (k : ℤ) - 1)) =
        if j = k then (Nat.stirlingFirst n k : ℂ) * (2 * Real.pi * Complex.I) else 0 := by
    intro j
    rw [circleIntegral.integral_const_mul]
    split_ifs with hjk
    · subst hjk
      have hexp : (j : ℤ) - (j : ℤ) - 1 = -1 := by ring
      rw [hexp]
      have hinv : (∮ z in C(0, ρ), (z - (0 : ℂ)) ^ (-1 : ℤ)) = 2 * Real.pi * Complex.I := by
        simp_rw [zpow_neg_one]
        exact circleIntegral.integral_sub_inv_of_mem_ball (Metric.mem_ball_self hρ)
      rw [hinv]
    · have hne : (j : ℤ) - (k : ℤ) - 1 ≠ -1 := by omega
      rw [circleIntegral.integral_sub_zpow_of_ne hne, mul_zero]
  simp_rw [heval, Finset.sum_ite_eq', Finset.mem_range]
  have hpi : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  split_ifs with hk
  · field_simp
  · rw [Nat.stirlingFirst_eq_zero_of_lt (not_lt.mp hk), Nat.cast_zero, mul_zero]

/-! ### Core distribution sums `S'_{n,m}(θ)`, `T'_{n,m}(θ)`, and Fu's `F_s` -/

/-- Normalized upper Stirling-first-kind cumulative sum
`S'_{n,m}(θ) = (1 / (θ)_n) * ∑_{k=m}^n (-1)^{n-k} S_n^{(k)} θ^k` (``). -/
def stirlingSumS (n m : ℕ) (θ : ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc m n, (-1 : ℝ) ^ (n - k) * (Nat.signedStirlingFirst n k : ℝ) * θ ^ k) /
    (ascPochhammer ℝ n).eval θ

theorem stirlingSumS_def (n m : ℕ) (θ : ℝ) :
    stirlingSumS n m θ =
      (∑ k ∈ Finset.Icc m n, (-1 : ℝ) ^ (n - k) * (Nat.signedStirlingFirst n k : ℝ) * θ ^ k) /
        (ascPochhammer ℝ n).eval θ := by rfl

/-- Unsigned-Stirling representation `S'_{n,m}(θ) = (∑_{k=m}^n c(n, k) θ^k) / (θ)_n`. -/
theorem stirlingSumS_eq_sum_stirlingFirst (n m : ℕ) (θ : ℝ) :
    stirlingSumS n m θ =
      (∑ k ∈ Finset.Icc m n, (Nat.stirlingFirst n k : ℝ) * θ ^ k) /
        (ascPochhammer ℝ n).eval θ := by
  simp_rw [stirlingSumS, neg_one_pow_mul_signedStirlingFirst]

/-- Complementary lower Stirling-first-kind sum
`T'_{n,m}(θ) = (1 / (θ)_n) * ∑_{k=0}^{m-1} (-1)^{n-k} S_n^{(k)} θ^k` (``). -/
def stirlingSumT (n m : ℕ) (θ : ℝ) : ℝ :=
  (∑ k ∈ Finset.range m, (-1 : ℝ) ^ (n - k) * (Nat.signedStirlingFirst n k : ℝ) * θ ^ k) /
    (ascPochhammer ℝ n).eval θ

theorem stirlingSumT_def (n m : ℕ) (θ : ℝ) :
    stirlingSumT n m θ =
      (∑ k ∈ Finset.range m, (-1 : ℝ) ^ (n - k) * (Nat.signedStirlingFirst n k : ℝ) * θ ^ k) /
        (ascPochhammer ℝ n).eval θ := by rfl

/-- Unsigned-Stirling representation `T'_{n,m}(θ) = (∑_{k=0}^{m-1} c(n, k) θ^k) / (θ)_n`. -/
theorem stirlingSumT_eq_sum_stirlingFirst (n m : ℕ) (θ : ℝ) :
    stirlingSumT n m θ =
      (∑ k ∈ Finset.range m, (Nat.stirlingFirst n k : ℝ) * θ ^ k) /
        (ascPochhammer ℝ n).eval θ := by
  simp_rw [stirlingSumT, neg_one_pow_mul_signedStirlingFirst]

/-- Fu's population genetics statistic `F_s = ln (S'_{n,m}(θ) / (1 - S'_{n,m}(θ)))`
(``). -/
def fuFs (n m : ℕ) (θ : ℝ) : ℝ :=
  Real.log (stirlingSumS n m θ / (1 - stirlingSumS n m θ))

theorem fuFs_def (n m : ℕ) (θ : ℝ) :
    fuFs n m θ = Real.log (stirlingSumS n m θ / (1 - stirlingSumS n m θ)) := by rfl

/-- Shifted upper sum `S_{n+1,m+1}(θ) = (1 / (θ + 1)_n) * ∑_{k=m}^n (-1)^{n-k} S_{n+1}^{(k+1)} θ^k`
(``). -/
def shiftedStirlingSumS (n m : ℕ) (θ : ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc m n,
    (-1 : ℝ) ^ (n - k) * (Nat.signedStirlingFirst (n + 1) (k + 1) : ℝ) * θ ^ k) /
    (ascPochhammer ℝ n).eval (θ + 1)

theorem shiftedStirlingSumS_def (n m : ℕ) (θ : ℝ) :
    shiftedStirlingSumS n m θ =
      (∑ k ∈ Finset.Icc m n,
        (-1 : ℝ) ^ (n - k) * (Nat.signedStirlingFirst (n + 1) (k + 1) : ℝ) * θ ^ k) /
        (ascPochhammer ℝ n).eval (θ + 1) := by rfl

/-- Shifted lower sum
`T_{n+1,m+1}(θ) = (1 / (θ + 1)_n) * ∑_{k=0}^{m-1} (-1)^{n-k} S_{n+1}^{(k+1)} θ^k`
(``). -/
def shiftedStirlingSumT (n m : ℕ) (θ : ℝ) : ℝ :=
  (∑ k ∈ Finset.range m,
    (-1 : ℝ) ^ (n - k) * (Nat.signedStirlingFirst (n + 1) (k + 1) : ℝ) * θ ^ k) /
    (ascPochhammer ℝ n).eval (θ + 1)

theorem shiftedStirlingSumT_def (n m : ℕ) (θ : ℝ) :
    shiftedStirlingSumT n m θ =
      (∑ k ∈ Finset.range m,
        (-1 : ℝ) ^ (n - k) * (Nat.signedStirlingFirst (n + 1) (k + 1) : ℝ) * θ ^ k) /
        (ascPochhammer ℝ n).eval (θ + 1) := by rfl

/-- Complementary finite-sum decomposition of `(θ)_n` into `range m` and `Icc m n`. -/
theorem sum_range_add_sum_Icc_stirlingFirst (n m : ℕ) (θ : ℝ) :
    (∑ k ∈ Finset.range m, (Nat.stirlingFirst n k : ℝ) * θ ^ k) +
        (∑ k ∈ Finset.Icc m n, (Nat.stirlingFirst n k : ℝ) * θ ^ k) =
      (ascPochhammer ℝ n).eval θ := by
  have hp : (ascPochhammer ℝ n).eval θ =
      ∑ k ∈ Finset.range (n + 1), (Nat.stirlingFirst n k : ℝ) * θ ^ k := by
    rw [ascPochhammer_eval_eq_sum_signedStirlingFirst]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [neg_one_pow_mul_signedStirlingFirst]
  rw [hp]
  by_cases hmn : m ≤ n + 1
  · have hdisj : Disjoint (Finset.range m) (Finset.Icc m n) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      exact absurd (Finset.mem_Icc.mp hk2).1 (not_le.mpr (Finset.mem_range.mp hk1))
    have hunion : Finset.range m ∪ Finset.Icc m n = Finset.range (n + 1) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [← Finset.sum_union hdisj, hunion]
  · push Not at hmn
    have hIcc : Finset.Icc m n = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hIcc, Finset.sum_empty, add_zero]
    refine (Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ m)) fun k _ hk ↦ ?_).symm
    rw [Finset.mem_range] at hk
    rw [Nat.stirlingFirst_eq_zero_of_lt (by omega : n < k), Nat.cast_zero, zero_mul]

/-- Complementary identity `T'_{n,m}(θ) = 1 - S'_{n,m}(θ)` for `θ > 0` (``). -/
theorem stirlingSumT_eq_one_sub (n m : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    stirlingSumT n m θ = 1 - stirlingSumS n m θ := by
  have hpoch : (ascPochhammer ℝ n).eval θ ≠ 0 := (ascPochhammer_pos n θ hθ).ne'
  rw [stirlingSumT_eq_sum_stirlingFirst, stirlingSumS_eq_sum_stirlingFirst]
  have hsum := sum_range_add_sum_Icc_stirlingFirst n m θ
  field_simp
  linarith

/-- Partition of unity `S'_{n,m}(θ) + T'_{n,m}(θ) = 1` for `θ > 0` (``). -/
theorem stirlingSumS_add_stirlingSumT (n m : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    stirlingSumS n m θ + stirlingSumT n m θ = 1 := by
  rw [stirlingSumT_eq_one_sub n m hθ]
  ring

/-- Complementary representation `F_s = ln ((1 - T'_{n,m}(θ)) / T'_{n,m}(θ))` for `θ > 0`
(``). -/
theorem fuFs_eq_log_one_sub_div_stirlingSumT (n m : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    fuFs n m θ = Real.log ((1 - stirlingSumT n m θ) / stirlingSumT n m θ) := by
  rw [fuFs_def, stirlingSumT_eq_one_sub n m hθ, sub_sub_cancel]

/-- Equality `S_{n+1,m+1}(θ) = S'_{n+1,m+1}(θ)` and `T_{n+1,m+1}(θ) = T'_{n+1,m+1}(θ)` for `θ > 0`
(``). -/
theorem shiftedStirlingSum_eq (n m : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    shiftedStirlingSumS n m θ = stirlingSumS (n + 1) (m + 1) θ ∧
      shiftedStirlingSumT n m θ = stirlingSumT (n + 1) (m + 1) θ := by
  have hpoch_step : (ascPochhammer ℝ (n + 1)).eval θ = θ * (ascPochhammer ℝ n).eval (θ + 1) := by
    simp [ascPochhammer_succ_left, eval_comp]
  have hθ0 : θ ≠ 0 := hθ.ne'
  constructor
  · rw [shiftedStirlingSumS_def, stirlingSumS_eq_sum_stirlingFirst, hpoch_step]
    have hsum : (∑ k ∈ Finset.Icc (m + 1) (n + 1), (Nat.stirlingFirst (n + 1) k : ℝ) * θ ^ k) =
        θ * ∑ k ∈ Finset.Icc m n,
          (-1 : ℝ) ^ (n - k) * (Nat.signedStirlingFirst (n + 1) (k + 1) : ℝ) * θ ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk.1
        have hexp : n + 1 - (j + (m + 1)) = n - (j + m) := by omega
        have hsub : j + (m + 1) - 1 = j + m := by omega
        rw [hsub, show j + m + 1 = j + (m + 1) by omega, ← hexp,
          neg_one_pow_mul_signedStirlingFirst]
        ring
    rw [hsum, mul_div_mul_left _ _ hθ0]
  · rw [shiftedStirlingSumT_def, stirlingSumT_eq_sum_stirlingFirst, hpoch_step]
    have hsum : (∑ k ∈ Finset.range (m + 1), (Nat.stirlingFirst (n + 1) k : ℝ) * θ ^ k) =
        θ * ∑ k ∈ Finset.range m,
          (-1 : ℝ) ^ (n - k) * (Nat.signedStirlingFirst (n + 1) (k + 1) : ℝ) * θ ^ k := by
      rw [Finset.sum_range_succ', Nat.stirlingFirst_succ_zero, Nat.cast_zero, zero_mul, add_zero,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hexp : n - k = n + 1 - (k + 1) := by omega
      rw [hexp, neg_one_pow_mul_signedStirlingFirst]
      ring
    rw [hsum, mul_div_mul_left _ _ hθ0]

/-- Cumulative distribution bounds `0 ≤ S'_{n,m}(θ) ≤ 1` for `θ > 0` (``). -/
theorem stirlingSumS_bounds (n m : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    0 ≤ stirlingSumS n m θ ∧ stirlingSumS n m θ ≤ 1 := by
  have hpoch : 0 < (ascPochhammer ℝ n).eval θ := ascPochhammer_pos n θ hθ
  have hS_nn : 0 ≤ stirlingSumS n m θ := by
    rw [stirlingSumS_eq_sum_stirlingFirst]
    exact div_nonneg (Finset.sum_nonneg fun k _ ↦ by positivity) hpoch.le
  have hT_nn : 0 ≤ stirlingSumT n m θ := by
    rw [stirlingSumT_eq_sum_stirlingFirst]
    exact div_nonneg (Finset.sum_nonneg fun k _ ↦ by positivity) hpoch.le
  refine ⟨hS_nn, ?_⟩
  linarith [stirlingSumS_add_stirlingSumT n m hθ]

/-- Strict interior bounds `0 < S'_{n,m}(θ) < 1` for `2 ≤ m ≤ n` and `θ > 0`. -/
theorem stirlingSumS_mem_Ioo {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) {θ : ℝ} (hθ : 0 < θ) :
    stirlingSumS n m θ ∈ Set.Ioo (0 : ℝ) 1 := by
  have hpoch : 0 < (ascPochhammer ℝ n).eval θ := ascPochhammer_pos n θ hθ
  have hS_pos : 0 < stirlingSumS n m θ := by
    rw [stirlingSumS_eq_sum_stirlingFirst]
    refine div_pos ?_ hpoch
    refine Finset.sum_pos' (fun k _ ↦ by positivity) ⟨n, Finset.mem_Icc.mpr ⟨hmn, le_rfl⟩, ?_⟩
    rw [Nat.stirlingFirst_self, Nat.cast_one, one_mul]
    exact pow_pos hθ n
  have hT_pos : 0 < stirlingSumT n m θ := by
    rw [stirlingSumT_eq_sum_stirlingFirst]
    refine div_pos ?_ hpoch
    refine Finset.sum_pos' (fun k _ ↦ by positivity) ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    rw [Nat.stirlingFirst_one_right, pow_one]
    exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos d)) hθ
  exact ⟨hS_pos, by linarith [stirlingSumS_add_stirlingSumT n m hθ]⟩

/-! ### Theorem 2.1: Recursion and initial values -/

/-- Boundary values `S'_{n,0}(θ) = 1` (`n ≥ 0`) and `S'_{n,1}(θ) = 1` (`n ≥ 1`) for `θ > 0`
(``, L175). -/
theorem stirlingSumS_zero_and_one (n : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    stirlingSumS n 0 θ = 1 ∧ (1 ≤ n → stirlingSumS n 1 θ = 1) := by
  constructor
  · have hT0 : stirlingSumT n 0 θ = 0 := by simp [stirlingSumT]
    linarith [stirlingSumS_add_stirlingSumT n 0 hθ]
  · intro hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hT1 : stirlingSumT (d + 1) 1 θ = 0 := by
      rw [stirlingSumT_eq_sum_stirlingFirst, Finset.range_one, Finset.sum_singleton,
        Nat.stirlingFirst_succ_zero, Nat.cast_zero, zero_mul, zero_div]
    linarith [stirlingSumS_add_stirlingSumT (d + 1) 1 hθ]

/-- Three-term recursion `(θ + n) S'_{n+1,m}(θ) = n S'_{n,m}(θ) + θ S'_{n,m-1}(θ)` (`1 ≤ m ≤ n`)
and diagonal formula `S'_{n+1,n+1}(θ) = θ^{n+1} / (θ)_{n+1}` (``,
``). -/
theorem stirlingSumS_rec (n : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    (∀ m : ℕ, 1 ≤ m → m ≤ n →
      (θ + (n : ℝ)) * stirlingSumS (n + 1) m θ =
        (n : ℝ) * stirlingSumS n m θ + θ * stirlingSumS n (m - 1) θ) ∧
      stirlingSumS (n + 1) (n + 1) θ = θ ^ (n + 1) / (ascPochhammer ℝ (n + 1)).eval θ := by
  have hpoch : (ascPochhammer ℝ n).eval θ ≠ 0 := (ascPochhammer_pos n θ hθ).ne'
  have hθn : θ + (n : ℝ) ≠ 0 := by positivity
  constructor
  · intro m hm hmn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
    simp only [Nat.add_sub_cancel]
    rw [stirlingSumS_eq_sum_stirlingFirst, stirlingSumS_eq_sum_stirlingFirst,
      stirlingSumS_eq_sum_stirlingFirst, ascPochhammer_succ_eval]
    have hmul : (θ + (n : ℝ)) *
        ((∑ k ∈ Finset.Icc (j + 1) (n + 1), (Nat.stirlingFirst (n + 1) k : ℝ) * θ ^ k) /
          ((ascPochhammer ℝ n).eval θ * (θ + (n : ℝ)))) =
        (∑ k ∈ Finset.Icc (j + 1) (n + 1), (Nat.stirlingFirst (n + 1) k : ℝ) * θ ^ k) /
          (ascPochhammer ℝ n).eval θ := by
      field_simp
    rw [hmul]
    have hsplit :
        (∑ k ∈ Finset.Icc (j + 1) (n + 1), (Nat.stirlingFirst (n + 1) k : ℝ) * θ ^ k) =
          (n : ℝ) * (∑ k ∈ Finset.Icc (j + 1) n, (Nat.stirlingFirst n k : ℝ) * θ ^ k) +
            θ * (∑ k ∈ Finset.Icc j n, (Nat.stirlingFirst n k : ℝ) * θ ^ k) := by
      have hrec :
          (∑ k ∈ Finset.Icc (j + 1) (n + 1), (Nat.stirlingFirst (n + 1) k : ℝ) * θ ^ k) =
            (∑ k ∈ Finset.Icc (j + 1) (n + 1),
              (n : ℝ) * (Nat.stirlingFirst n k : ℝ) * θ ^ k) +
              ∑ k ∈ Finset.Icc (j + 1) (n + 1),
                (Nat.stirlingFirst n (k - 1) : ℝ) * θ ^ k := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk0 : k ≠ 0 := by rw [Finset.mem_Icc] at hk; omega
        rw [Nat.stirlingFirst_succ_left n k hk0]
        push_cast
        ring
      rw [hrec]
      congr 1
      · have htop : Finset.Icc (j + 1) (n + 1) = insert (n + 1) (Finset.Icc (j + 1) n) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [htop, Finset.sum_insert (by simp),
          Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self n),
          Nat.cast_zero, mul_zero, zero_mul, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      · rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
        · intro i hi
          rw [Finset.mem_Icc] at hi
          exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          rw [Finset.mem_Icc] at hk
          obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
          simp only [Nat.add_sub_cancel]
          ring
    rw [hsplit]
    field_simp
  · rw [stirlingSumS_eq_sum_stirlingFirst, Finset.Icc_self, Finset.sum_singleton,
      Nat.stirlingFirst_self, Nat.cast_one, one_mul]

/-- Initial values of `S'_{n,m}(θ)` for `0 ≤ m ≤ n ≤ 2` (``,
``). -/
theorem stirlingSumS_init_values {θ : ℝ} (hθ : 0 < θ) :
    stirlingSumS 0 0 θ = 1 ∧
      stirlingSumS 1 0 θ = 1 ∧
      stirlingSumS 1 1 θ = 1 ∧
      stirlingSumS 2 0 θ = 1 ∧
      stirlingSumS 2 1 θ = 1 ∧
      stirlingSumS 2 2 θ = θ / (θ + 1) := by
  refine ⟨(stirlingSumS_zero_and_one 0 hθ).1, (stirlingSumS_zero_and_one 1 hθ).1,
    (stirlingSumS_zero_and_one 1 hθ).2 le_rfl, (stirlingSumS_zero_and_one 2 hθ).1,
    (stirlingSumS_zero_and_one 2 hθ).2 (by omega), ?_⟩
  rw [(stirlingSumS_rec 1 hθ).2, ascPochhammer_succ_eval, ascPochhammer_one, eval_X, Nat.cast_one,
    sq]
  have hθ0 : θ ≠ 0 := hθ.ne'
  field_simp

/-- Three-term recursion `(θ + n) T'_{n+1,m}(θ) = n T'_{n,m}(θ) + θ T'_{n,m-1}(θ)` for the
complementary function `T'_{n,m}(θ)` when `1 ≤ m ≤ n` (``, L187). -/
theorem stirlingSumT_rec (n : ℕ) {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {θ : ℝ} (hθ : 0 < θ) :
    (θ + (n : ℝ)) * stirlingSumT (n + 1) m θ =
      (n : ℝ) * stirlingSumT n m θ + θ * stirlingSumT n (m - 1) θ := by
  rw [stirlingSumT_eq_one_sub (n + 1) m hθ, stirlingSumT_eq_one_sub n m hθ,
    stirlingSumT_eq_one_sub n (m - 1) hθ]
  linear_combination -(stirlingSumS_rec n hθ).1 m hm hmn

/-- Normalized recursion error-check identity
`(n S'_{n,m}(θ) + θ S'_{n,m-1}(θ)) / ((θ + n) S'_{n+1,m}(θ)) - 1 = 0` (``). -/
theorem stirlingSumS_recursion_ratio_sub_one (n : ℕ) {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {θ : ℝ} (hθ : 0 < θ) :
    ((n : ℝ) * stirlingSumS n m θ + θ * stirlingSumS n (m - 1) θ) /
        ((θ + (n : ℝ)) * stirlingSumS (n + 1) m θ) - 1 = 0 := by
  have hpos : 0 < stirlingSumS (n + 1) m θ := by
    by_cases hm2 : 2 ≤ m
    · exact (stirlingSumS_mem_Ioo hm2 (by omega) hθ).1
    · have hm1 : m = 1 := by omega
      subst hm1
      rw [(stirlingSumS_zero_and_one (n + 1) hθ).2 (by omega)]
      exact zero_lt_one
  have hden : (θ + (n : ℝ)) * stirlingSumS (n + 1) m θ ≠ 0 :=
    mul_ne_zero (by positivity) hpos.ne'
  rw [← (stirlingSumS_rec n hθ).1 m hm hmn, div_self hden, sub_self]

end Papers.arxiv_2111_11221
