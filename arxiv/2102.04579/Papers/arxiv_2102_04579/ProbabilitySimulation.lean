module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulysse Chabaud, Damian Markham, Adel Sohbi,
   "Quantum machine learning with adaptive linear optics", arXiv:2102.04579,
   https://arxiv.org/abs/2102.04579, DOI: https://doi.org/10.22331/q-2021-07-05-496. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Papers.arxiv_2102_04579.OverlapSimulation
public import Papers.arxiv_2102_04579.QuantumML

import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Output Probability Estimation, Simulability Regimes, and Witnesses

This module formalizes Section 4.1, Appendix B, and the asymptotic simulability regimes (Tables 2,
3, and 4) of *Quantum machine learning with adaptive linear optics* (`arXiv:2102.04579`), together
with a verified counterexample to the literal row-count exponent `‖B‖^m` in Eq. `boundperA`
(`main.tex:1038`) and a joint non-vacuity witness on a genuinely adaptive 3-mode, 2-photon
interferometer.

## Main definitions

- `glynnEstimator`: Glynn's randomized permanent estimator (`main.tex:1028-1030`).
- `aaronsonHanceEstimator`: finite roots-of-unity estimator for permanents of matrices with
  repeated rows (`main.tex:1034-1042`).
- `adaptiveFinalProbEstimator`: classical Monte Carlo estimator for `finalProb 𝒰 hn hr s`
  (`main.tex:1057-1065`).

## Main results

- `expect_glynnEstimator_eq_permanent`, `norm_glynnEstimator_le`,
  `norm_permanent_le_l2OpNorm_pow`, `gurvits_permanent_estimation`: **Lemma 2** (`lemapp:Gurvits`,
  `main.tex:1028-1030`), proved unconditionally under standard Lean axioms.
- `expect_aaronsonHanceEstimator_eq_permanent`, `norm_aaronsonHanceEstimator_le`,
  `norm_permanent_repeatRows_le`, `aaronsonHance_permanent_estimation`: **Lemma 3**
  (`lemapp:repeated`, `main.tex:1034-1042`) with sharp repaired spectral-norm exponent `‖B‖^n`.
- `counterexample_boundperA_row_exponent`: counterexample showing Eq. `boundperA` (`main.tex:1038`)
  with exponent `m` (row count) fails even for a `2 × 1` submatrix of a `3 × 3` unitary matrix.
- `abs_normSq_sub_le_three_mul`, `abs_adaptiveProbEstimate_sub_le`,
  `adaptive_finalProb_estimation`: squared-permanent error propagation and full union-bound
  classical probability estimation (`main.tex:1048-1068`).
- `card_modeSpace_le_pow_of_const_r`, `card_modeSpace_le_pow_of_const_k`,
  `card_modeSpace_poly_of_log_log`, `overlap_terms_poly_of_const_r`,
  `overlap_terms_poly_of_log_n`, `quantum_overlap_poly_of_const_k`, `choose_lower_bound_div_pow`,
  `choose_superpoly_of_log_linear`, `choose_superpoly_of_linear_linear`,
  `stirling_factorial_equiv`: polynomial and superpolynomial simulability regimes of Tables 2–4
  (`main.tex:422, 743-767, 841-924, 1072-1089`).
- `nonvacuity_adaptive_interferometer_witness`: concrete non-degenerate 3-mode, 2-photon,
  1-adaptive-measurement interferometer witness with nontrivial feedback and positive adaptive
  and final probabilities.
-/

public section

namespace Papers.arxiv_2102_04579

open Filter
open scoped BigOperators Matrix ComplexConjugate Asymptotics

/-! ### AM–GM and root-of-unity orthogonality helpers -/

/-- AM–GM inequality in power form: `∏_{i : Fin n} z i ≤ ((∑ i, z i) / n)^n` for `n > 0` and
nonnegative `z`. -/
private lemma prod_le_sum_div_pow {n : ℕ} (hn : 0 < n) {z : Fin n → ℝ} (hz : ∀ i, 0 ≤ z i) :
    ∏ i : Fin n, z i ≤ ((∑ i : Fin n, z i) / (n : ℝ)) ^ n := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hwg := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin n))
    (fun _ ↦ (n : ℝ)⁻¹) z
    (fun _ _ ↦ inv_nonneg.mpr hnR.le)
    (by simp [mul_inv_cancel₀ hnR.ne'])
    (fun i _ ↦ hz i)
  have hpow := pow_le_pow_left₀
    (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hz i) _) hwg n
  have hlhs : (∏ i : Fin n, z i ^ (n : ℝ)⁻¹) ^ n = ∏ i : Fin n, z i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hz i), inv_mul_cancel₀ hnR.ne', Real.rpow_one]
  have hrhs : (∑ i : Fin n, (n : ℝ)⁻¹ * z i) = (∑ i : Fin n, z i) / (n : ℝ) := by
    rw [← Finset.mul_sum, inv_mul_eq_div]
  rw [hlhs, hrhs] at hpow
  exact hpow

/-- Orthogonality of `(N)`-th roots of unity on `Fin N` for integers `a, b < N`. -/
private lemma sum_rootsOfUnity_eq {N a b : ℕ} (hN : 0 < N) (ha : a < N) (hb : b < N) :
    ∑ k : Fin N, Complex.exp ((2 * Real.pi * Complex.I * ((a : ℂ) - (b : ℂ)) * (k.1 : ℂ)) /
      (N : ℂ)) = if a = b then (N : ℂ) else 0 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let ζ : ℂ := Complex.exp ((2 * Real.pi * Complex.I * ((a : ℂ) - (b : ℂ))) / (N : ℂ))
  have hterm : ∀ k : Fin N,
      Complex.exp ((2 * Real.pi * Complex.I * ((a : ℂ) - (b : ℂ)) * (k.1 : ℂ)) / (N : ℂ)) =
        ζ ^ k.1 := fun k ↦ by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ ζ ^ k) N]
  by_cases hab : a = b
  · subst hab
    have hζ1 : ζ = 1 := by simp [ζ]
    simp [hζ1]
  · simp only [hab, ↓reduceIte]
    have hζN : ζ ^ N = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      have harg : (N : ℂ) * (2 * Real.pi * Complex.I * ((a : ℂ) - (b : ℂ)) / (N : ℂ)) =
          ((a : ℤ) - (b : ℤ) : ℤ) * (2 * Real.pi * Complex.I) := by
        field_simp [hN0]; push_cast; ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I _
    have hζne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        have := Real.pi_ne_zero
        simp [Complex.I_ne_zero, this]
      have hdiff : ((a : ℂ) - (b : ℂ)) = (k : ℂ) * (N : ℂ) := by
        have hk' : (2 * Real.pi * Complex.I) * (((a : ℂ) - (b : ℂ)) / (N : ℂ)) =
            (2 * Real.pi * Complex.I) * (k : ℂ) := by
          linear_combination hk
        exact (div_eq_iff hN0).mp (mul_left_cancel₀ hpi hk')
      have hint : ((a : ℤ) - (b : ℤ)) = k * (N : ℤ) := by exact_mod_cast hdiff
      have hlt1 : -(N : ℤ) < (a : ℤ) - (b : ℤ) := by omega
      have hlt2 : (a : ℤ) - (b : ℤ) < (N : ℤ) := by omega
      have hk0 : k = 0 := by
        by_contra hk_ne
        rcases lt_or_gt_of_ne hk_ne with hlt | hgt
        · have : k * (N : ℤ) ≤ -(N : ℤ) := by nlinarith
          omega
        · have : (N : ℤ) ≤ k * (N : ℤ) := by nlinarith
          omega
      rw [hk0, zero_mul] at hint
      exact hab (by omega)
    have hgeom := mul_geom_sum ζ N
    rw [hζN, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζne)

/-- Grouping a product `∏ j : Fin n, h (f j)` by the fibers of `f : Fin n → Fin m`. -/
private lemma prod_comp_eq_prod_pow_card {m n : ℕ} {R : Type*} [CommMonoid R]
    (f : Fin n → Fin m) (h : Fin m → R) :
    ∏ j : Fin n, h (f j) =
      ∏ i : Fin m, (h i) ^ (Finset.univ.filter fun j : Fin n ↦ f j = i).card := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := (Finset.univ : Finset (Fin m)))
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hconst : ∀ j ∈ Finset.univ.filter (fun j : Fin n ↦ f j = i), h (f j) = h i :=
    fun j hj ↦ congrArg h (Finset.mem_filter.mp hj).2
  rw [Finset.prod_congr rfl hconst, Finset.prod_const]

/-! ### Appendix B: Lemma 2 (Gurvits's randomized permanent estimator, `lemapp:Gurvits`) -/

/-- Sign map `Bool → {+1, -1} ⊆ ℂ` used in Glynn's permanent estimator. -/
def signOfBool (b : Bool) : ℂ :=
  if b then 1 else -1

/-- Glynn's randomized permanent estimator `G_A(x) = (∏ x_j) ∏_i (A x)_i` for an `m × m` complex
matrix `A` and sign vector `x : Fin m → Bool` (`main.tex:1028-1030`). -/
def glynnEstimator {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (x : Fin m → Bool) : ℂ :=
  (∏ j : Fin m, signOfBool (x j)) * ∏ i : Fin m, ∑ j : Fin m, A i j * signOfBool (x j)

/-- Unbiasedness of Glynn's estimator: the uniform expectation of `glynnEstimator A x` over
`x : Fin m → Bool` equals `A.permanent`. -/
theorem expect_glynnEstimator_eq_permanent {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    ((Fintype.card (Fin m → Bool) : ℂ)⁻¹) * ∑ x : Fin m → Bool, glynnEstimator A x =
      A.permanent := by
  have hexp : ∑ x : Fin m → Bool, glynnEstimator A x =
      ∑ f : Fin m → Fin m, (∏ i : Fin m, A i (f i)) *
        ∑ x : Fin m → Bool,
          (∏ j : Fin m, signOfBool (x j)) * ∏ i : Fin m, signOfBool (x (f i)) := by
    have h1 : ∀ x : Fin m → Bool, glynnEstimator A x =
        ∑ f : Fin m → Fin m, (∏ i : Fin m, A i (f i)) *
          ((∏ j : Fin m, signOfBool (x j)) * ∏ i : Fin m, signOfBool (x (f i))) := fun x ↦ by
      unfold glynnEstimator
      rw [Fintype.prod_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [Finset.prod_mul_distrib]
      ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ by rw [← Finset.mul_sum]
  have hchar : ∀ f : Fin m → Fin m,
      ∑ x : Fin m → Bool, (∏ j : Fin m, signOfBool (x j)) * ∏ i : Fin m, signOfBool (x (f i)) =
        if Function.Surjective f then ((Fintype.card (Fin m → Bool) : ℂ)) else 0 := by
    intro f
    have hgroup : ∀ x : Fin m → Bool,
        (∏ j : Fin m, signOfBool (x j)) * ∏ i : Fin m, signOfBool (x (f i)) =
          ∏ j : Fin m, (signOfBool (x j)) ^
            (1 + (Finset.univ.filter fun i : Fin m ↦ f i = j).card) := fun x ↦ by
      rw [prod_comp_eq_prod_pow_card f (fun j ↦ signOfBool (x j)), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [pow_add, pow_one]
    simp_rw [hgroup]
    rw [← Fintype.prod_sum (fun j (b : Bool) ↦
      (signOfBool b) ^ (1 + (Finset.univ.filter fun i : Fin m ↦ f i = j).card))]
    by_cases hsurj : Function.Surjective f
    · simp only [hsurj, ↓reduceIte]
      have hbij : Function.Bijective f := Finite.surjective_iff_bijective.mp hsurj
      have hcard1 : ∀ j : Fin m, (Finset.univ.filter fun i : Fin m ↦ f i = j).card = 1 := fun j ↦ by
        obtain ⟨i₀, hi₀⟩ := hbij.2 j
        have hfilt : (Finset.univ.filter fun i : Fin m ↦ f i = j) = {i₀} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h ↦ hbij.1 (h.trans hi₀.symm), fun h ↦ h ▸ hi₀⟩
        rw [hfilt, Finset.card_singleton]
      have hfac : ∀ j : Fin m,
          ∑ b : Bool, (signOfBool b) ^
            (1 + (Finset.univ.filter fun i : Fin m ↦ f i = j).card) = 2 := fun j ↦ by
        rw [hcard1 j, Fintype.sum_bool]
        norm_num [signOfBool]
      rw [Finset.prod_congr rfl (fun j _ ↦ hfac j), Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      simp
    · simp only [hsurj, ↓reduceIte]
      simp only [Function.Surjective, not_forall] at hsurj
      obtain ⟨j₀, hj₀⟩ := hsurj
      have hcard0 : (Finset.univ.filter fun i : Fin m ↦ f i = j₀).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ h
        exact hj₀ ⟨i, h⟩
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      rw [hcard0, Fintype.sum_bool]
      norm_num [signOfBool]
  rw [hexp]
  simp_rw [hchar, mul_ite, mul_zero]
  have hne : (Fintype.card (Fin m → Bool) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← Finset.sum_filter, ← Finset.sum_mul, mul_comm _ (Fintype.card _ : ℂ), ← mul_assoc,
    inv_mul_cancel₀ hne, one_mul, ← Matrix.permanent_transpose, Matrix.permanent]
  refine Finset.sum_bij (fun (f : Fin m → Fin m) hf ↦
      Equiv.ofBijective f (Finite.surjective_iff_bijective.mp (Finset.mem_filter.mp hf).2))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ by funext i; exact Equiv.congr_fun h i)
    (fun σ _ ↦ ⟨(σ : Fin m → Fin m), Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.surjective⟩,
      by apply Equiv.ext; intro i; rfl⟩)
    (fun _ _ ↦ rfl)

/-- Pointwise spectral-norm bound on Glynn's estimator: `‖glynnEstimator A x‖ ≤ ‖A‖^m`
(`main.tex:1029`). -/
theorem norm_glynnEstimator_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (x : Fin m → Bool) :
    ‖glynnEstimator A x‖ ≤ l2OpNorm A ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [glynnEstimator]
  · let s : EuclideanSpace ℂ (Fin m) := (WithLp.equiv 2 (Fin m → ℂ)).symm fun j ↦ signOfBool (x j)
    have hsign_norm : ∀ b : Bool, ‖signOfBool b‖ = 1 := fun b ↦ by cases b <;> simp [signOfBool]
    have hs_sq : ‖s‖ ^ 2 = (m : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [s, hsign_norm]
    have hmv_sq : ∑ i : Fin m, ‖(A *ᵥ s.ofLp) i‖ ^ 2 ≤ l2OpNorm A ^ 2 * (m : ℝ) := by
      have h1 := l2OpNorm_mulVec A s
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [EuclideanSpace.norm_sq_eq, mul_pow, hs_sq] at hsq
      simpa using hsq
    have hamgm := prod_le_sum_div_pow hm (z := fun i : Fin m ↦ ‖(A *ᵥ s.ofLp) i‖ ^ 2)
      (fun _ ↦ sq_nonneg _)
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hdiv : (∑ i : Fin m, ‖(A *ᵥ s.ofLp) i‖ ^ 2) / (m : ℝ) ≤ l2OpNorm A ^ 2 := by
      rw [div_le_iff₀ hmR]
      exact hmv_sq
    have hprod_sq : ‖glynnEstimator A x‖ ^ 2 ≤ (l2OpNorm A ^ m) ^ 2 := by
      have hglynn : ‖glynnEstimator A x‖ = ∏ i : Fin m, ‖(A *ᵥ s.ofLp) i‖ := by
        unfold glynnEstimator
        rw [norm_mul, norm_prod, norm_prod]
        have h1 : ∏ j : Fin m, ‖signOfBool (x j)‖ = 1 := by simp [hsign_norm]
        rw [h1, one_mul]
        rfl
      rw [hglynn, ← Finset.prod_pow]
      calc
        ∏ i : Fin m, ‖(A *ᵥ s.ofLp) i‖ ^ 2
            ≤ ((∑ i : Fin m, ‖(A *ᵥ s.ofLp) i‖ ^ 2) / (m : ℝ)) ^ m := hamgm
        _ ≤ (l2OpNorm A ^ 2) ^ m := pow_le_pow_left₀ (by positivity) hdiv m
        _ = (l2OpNorm A ^ m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
    nlinarith [norm_nonneg (glynnEstimator A x), pow_nonneg (l2OpNorm_nonneg A) m]

/-- Deterministic permanent spectral-norm bound: `‖Per A‖ ≤ ‖A‖^m`. -/
theorem norm_permanent_le_l2OpNorm_pow {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    ‖A.permanent‖ ≤ l2OpNorm A ^ m := by
  rw [← expect_glynnEstimator_eq_permanent A, norm_mul, norm_inv, Complex.norm_natCast]
  have hc : (0 : ℝ) < (Fintype.card (Fin m → Bool) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  calc
    (Fintype.card (Fin m → Bool) : ℝ)⁻¹ * ‖∑ x : Fin m → Bool, glynnEstimator A x‖
        ≤ (Fintype.card (Fin m → Bool) : ℝ)⁻¹ * ∑ x : Fin m → Bool, ‖glynnEstimator A x‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (Fintype.card (Fin m → Bool) : ℝ)⁻¹ * ∑ _x : Fin m → Bool, l2OpNorm A ^ m :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ norm_glynnEstimator_le A x)
            (by positivity)
    _ = l2OpNorm A ^ m := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hc.ne', one_mul]

/-- **Lemma 2** (Gurvits's algorithm, `lemapp:Gurvits`, `main.tex:1028-1030`):
averaging `T > 4 log(4 / δ) / ε²` independent uniform samples of `glynnEstimator A` estimates
`A.permanent` within additive precision `ε * ‖A‖^m` with failure probability strictly less than
`δ`. -/
theorem gurvits_permanent_estimation {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    {T : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hsample : 4 * Real.log (4 / δ) / ε ^ 2 < (T : ℝ)) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin T → Fin m → Bool)).toOuterMeasure
      {ω | ε * l2OpNorm A ^ m <
        ‖(∑ j : Fin T, glynnEstimator A (ω j)) / (T : ℂ) - A.permanent‖} <
      ENNReal.ofReal δ := by
  have h := uniform_complex_avg_hoeffding_lt_delta (glynnEstimator A)
    (pow_nonneg (l2OpNorm_nonneg A) m) (norm_glynnEstimator_le A) hε hδ hsample
  dsimp only at h
  rwa [expect_glynnEstimator_eq_permanent A] at h

/-! ### Appendix B: Lemma 3 (Aaronson–Hance estimator, repaired Eq. `boundperA`, counterexample) -/

/-- Finite roots-of-unity estimator for the permanent of an `n × n` matrix `B_{q, 1^n}` obtained
from an `m × n` matrix `B` by repeating row `i` `q i` times (`main.tex:1034-1042`). -/
noncomputable def aaronsonHanceEstimator {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ)
    (q : Fin m → ℕ) (ω : Fin m → Fin (n + 1)) : ℂ :=
  ((multiFact q : ℂ) / (Real.sqrt (multiPow q) : ℂ)) *
    (∏ i : Fin m, Complex.exp
      (-(2 * Real.pi * Complex.I * (q i : ℂ) * ((ω i).1 : ℂ)) / ((n + 1 : ℕ) : ℂ))) *
    ∏ j : Fin n, ∑ i : Fin m,
      B i j * (Real.sqrt (q i) : ℂ) *
        Complex.exp ((2 * Real.pi * Complex.I * ((ω i).1 : ℂ)) / ((n + 1 : ℕ) : ℂ))

/-- Unbiasedness of `aaronsonHanceEstimator`: its uniform expectation over
`ω : Fin m → Fin (n + 1)` equals `Per(B_{q, 1^n})`. -/
theorem expect_aaronsonHanceEstimator_eq_permanent {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℂ) (q : Fin m → ℕ) (hq : ∑ i, q i = n) :
    ((Fintype.card (Fin m → Fin (n + 1)) : ℂ)⁻¹) *
      ∑ ω : Fin m → Fin (n + 1), aaronsonHanceEstimator B q ω =
      (repeatSquare B q (fun _ : Fin n ↦ (1 : ℕ)) hq (by simp)).permanent := by
  have hNpos : 0 < n + 1 := Nat.succ_pos n
  let pre : ℂ := (multiFact q : ℂ) / (Real.sqrt (multiPow q) : ℂ)
  have hexp : ∑ ω : Fin m → Fin (n + 1), aaronsonHanceEstimator B q ω =
      pre * ∑ f : Fin n → Fin m,
        ((∏ j : Fin n, B (f j) j) * (∏ j : Fin n, (Real.sqrt (q (f j)) : ℂ))) *
          ∑ ω : Fin m → Fin (n + 1),
            ∏ i : Fin m, Complex.exp
              ((2 * Real.pi * Complex.I *
                (((Finset.univ.filter fun j : Fin n ↦ f j = i).card : ℂ) - (q i : ℂ)) *
                ((ω i).1 : ℂ)) / ((n + 1 : ℕ) : ℂ)) := by
    have hterm : ∀ ω : Fin m → Fin (n + 1), aaronsonHanceEstimator B q ω =
        pre * ∑ f : Fin n → Fin m,
          ((∏ j : Fin n, B (f j) j) * (∏ j : Fin n, (Real.sqrt (q (f j)) : ℂ))) *
            ∏ i : Fin m, Complex.exp
              ((2 * Real.pi * Complex.I *
                (((Finset.univ.filter fun j : Fin n ↦ f j = i).card : ℂ) - (q i : ℂ)) *
                ((ω i).1 : ℂ)) / ((n + 1 : ℕ) : ℂ)) := fun ω ↦ by
      unfold aaronsonHanceEstimator
      rw [Fintype.prod_sum, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      have hsplit : ∏ j : Fin n,
          (B (f j) j * (Real.sqrt (q (f j)) : ℂ) *
            Complex.exp ((2 * Real.pi * Complex.I * ((ω (f j)).1 : ℂ)) / ((n + 1 : ℕ) : ℂ))) =
          ((∏ j : Fin n, B (f j) j) * (∏ j : Fin n, (Real.sqrt (q (f j)) : ℂ))) *
            ∏ j : Fin n, Complex.exp
              ((2 * Real.pi * Complex.I * ((ω (f j)).1 : ℂ)) / ((n + 1 : ℕ) : ℂ)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      rw [hsplit]
      have hphase :
          (∏ i : Fin m, Complex.exp
            (-(2 * Real.pi * Complex.I * (q i : ℂ) * ((ω i).1 : ℂ)) / ((n + 1 : ℕ) : ℂ))) *
          (∏ j : Fin n, Complex.exp
            ((2 * Real.pi * Complex.I * ((ω (f j)).1 : ℂ)) / ((n + 1 : ℕ) : ℂ))) =
          ∏ i : Fin m, Complex.exp
            ((2 * Real.pi * Complex.I *
              (((Finset.univ.filter fun j : Fin n ↦ f j = i).card : ℂ) - (q i : ℂ)) *
              ((ω i).1 : ℂ)) / ((n + 1 : ℕ) : ℂ)) := by
        rw [prod_comp_eq_prod_pow_card f
          (fun i ↦ Complex.exp ((2 * Real.pi * Complex.I * ((ω i).1 : ℂ)) / ((n + 1 : ℕ) : ℂ))),
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        ring
      calc
        (∏ i : Fin m, Complex.exp
            (-(2 * Real.pi * Complex.I * (q i : ℂ) * ((ω i).1 : ℂ)) / ((n + 1 : ℕ) : ℂ))) *
          (((∏ j : Fin n, B (f j) j) * (∏ j : Fin n, (Real.sqrt (q (f j)) : ℂ))) *
            ∏ j : Fin n, Complex.exp
              ((2 * Real.pi * Complex.I * ((ω (f j)).1 : ℂ)) / ((n + 1 : ℕ) : ℂ)))
            = ((∏ j : Fin n, B (f j) j) * (∏ j : Fin n, (Real.sqrt (q (f j)) : ℂ))) *
                ((∏ i : Fin m, Complex.exp
                  (-(2 * Real.pi * Complex.I * (q i : ℂ) * ((ω i).1 : ℂ)) / ((n + 1 : ℕ) : ℂ))) *
                (∏ j : Fin n, Complex.exp
                  ((2 * Real.pi * Complex.I * ((ω (f j)).1 : ℂ)) / ((n + 1 : ℕ) : ℂ)))) := by
              ring
        _ = _ := by rw [hphase]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    refine congrArg (pre * ·) (Finset.sum_congr rfl fun f _ ↦ by rw [← Finset.mul_sum])
  have horth : ∀ f : Fin n → Fin m,
      ∑ ω : Fin m → Fin (n + 1),
        ∏ i : Fin m, Complex.exp
          ((2 * Real.pi * Complex.I *
            (((Finset.univ.filter fun j : Fin n ↦ f j = i).card : ℂ) - (q i : ℂ)) *
            ((ω i).1 : ℂ)) / ((n + 1 : ℕ) : ℂ)) =
      if ∀ i : Fin m, (Finset.univ.filter fun j : Fin n ↦ f j = i).card = q i then
        (Fintype.card (Fin m → Fin (n + 1)) : ℂ)
      else 0 := by
    intro f
    rw [← Fintype.prod_sum (fun i (k : Fin (n + 1)) ↦ Complex.exp
      ((2 * Real.pi * Complex.I *
        (((Finset.univ.filter fun j : Fin n ↦ f j = i).card : ℂ) - (q i : ℂ)) *
        (k.1 : ℂ)) / ((n + 1 : ℕ) : ℂ)))]
    have hfac : ∀ i : Fin m,
        ∑ k : Fin (n + 1), Complex.exp
          ((2 * Real.pi * Complex.I *
            (((Finset.univ.filter fun j : Fin n ↦ f j = i).card : ℂ) - (q i : ℂ)) *
            (k.1 : ℂ)) / ((n + 1 : ℕ) : ℂ)) =
        if (Finset.univ.filter fun j : Fin n ↦ f j = i).card = q i then
          ((n + 1 : ℕ) : ℂ)
        else 0 := by
      intro i
      have ha : (Finset.univ.filter fun j : Fin n ↦ f j = i).card < n + 1 :=
        Nat.lt_succ_of_le (by simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _)
      have hb : q i < n + 1 := by
        have hle : q i ≤ ∑ a : Fin m, q a :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
      exact sum_rootsOfUnity_eq hNpos ha hb
    simp_rw [hfac]
    by_cases hf : ∀ i : Fin m, (Finset.univ.filter fun j : Fin n ↦ f j = i).card = q i
    · simp only [hf, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      simp
    · simp only [hf, ↓reduceIte]
      simp only [not_forall] at hf
      obtain ⟨i₀, hi₀⟩ := hf
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  rw [hexp]
  simp_rw [horth, mul_ite, mul_zero]
  rw [← Finset.sum_filter, ← Finset.sum_mul]
  have hcard_ne : (Fintype.card (Fin m → Fin (n + 1)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcancel : ((Fintype.card (Fin m → Fin (n + 1)) : ℂ)⁻¹) *
      (pre * ((∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin m ↦
          ∀ i : Fin m, (Finset.univ.filter fun j : Fin n ↦ f j = i).card = q i),
        (∏ j : Fin n, B (f j) j) * ∏ j : Fin n, (Real.sqrt (q (f j)) : ℂ)) *
        (Fintype.card (Fin m → Fin (n + 1)) : ℂ))) =
      pre * ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin m ↦
          ∀ i : Fin m, (Finset.univ.filter fun j : Fin n ↦ f j = i).card = q i),
        (∏ j : Fin n, B (f j) j) * ∏ j : Fin n, (Real.sqrt (q (f j)) : ℂ) := by
    field_simp [hcard_ne]
  rw [hcancel]
  have hsqrt : ∀ f ∈ Finset.univ.filter (fun f : Fin n → Fin m ↦
      ∀ i : Fin m, (Finset.univ.filter fun j : Fin n ↦ f j = i).card = q i),
      ∏ j : Fin n, (Real.sqrt (q (f j)) : ℂ) = (Real.sqrt (multiPow q) : ℂ) := by
    intro f hf
    have hcnt := (Finset.mem_filter.mp hf).2
    rw [prod_comp_eq_prod_pow_card f (fun i ↦ (Real.sqrt (q i) : ℂ))]
    have hreal : ∏ i : Fin m, (Real.sqrt (q i)) ^ (q i) = Real.sqrt (multiPow q) := by
      have hsp : ∀ (x : ℝ) (k : ℕ), 0 ≤ x → Real.sqrt (x ^ k) = Real.sqrt x ^ k := by
        intro x k hx
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx k), ih]
      rw [multiPow_eq, Nat.cast_prod, Real.sqrt_prod _ (fun i _ ↦ by positivity)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Nat.cast_pow, hsp _ _ (Nat.cast_nonneg _)]
    calc
      ∏ i : Fin m, (Real.sqrt (q i) : ℂ) ^ (Finset.univ.filter fun j : Fin n ↦ f j = i).card
          = ∏ i : Fin m, (Real.sqrt (q i) : ℂ) ^ (q i) :=
            Finset.prod_congr rfl fun i _ ↦ by rw [hcnt i]
      _ = ((∏ i : Fin m, (Real.sqrt (q i)) ^ (q i) : ℝ) : ℂ) := by push_cast; rfl
      _ = (Real.sqrt (multiPow q) : ℂ) := by rw [hreal]
  have hsum_eq : ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin m ↦
        ∀ i : Fin m, (Finset.univ.filter fun j : Fin n ↦ f j = i).card = q i),
      (∏ j : Fin n, B (f j) j) * ∏ j : Fin n, (Real.sqrt (q (f j)) : ℂ) =
      (∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin m ↦
        ∀ i : Fin m, (Finset.univ.filter fun j : Fin n ↦ f j = i).card = q i),
        ∏ j : Fin n, B (f j) j) * (Real.sqrt (multiPow q) : ℂ) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun f hf ↦ by rw [hsqrt f hf]
  rw [hsum_eq]
  have hmp_ne : (Real.sqrt (multiPow q) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (multiPow_pos q))).ne'
  have hpre : pre * ((∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin m ↦
      ∀ i : Fin m, (Finset.univ.filter fun j : Fin n ↦ f j = i).card = q i),
      ∏ j : Fin n, B (f j) j) * (Real.sqrt (multiPow q) : ℂ)) =
      (multiFact q : ℂ) * ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin m ↦
        ∀ i : Fin m, (Finset.univ.filter fun j : Fin n ↦ f j = i).card = q i),
        ∏ j : Fin n, Bᵀ j (f j) := by
    dsimp [pre]
    have htr : ∀ f : Fin n → Fin m, ∏ j : Fin n, B (f j) j = ∏ j : Fin n, Bᵀ j (f j) :=
      fun _ ↦ rfl
    simp_rw [htr]
    field_simp [hmp_ne]
  rw [hpre]
  have hone : ∑ _ : Fin n, (1 : ℕ) = n := by simp
  have hid : ∀ j : Fin n, (Finset.univ.filter fun x : Fin n ↦ id x = j).card = 1 := fun j ↦ by
    have h : (Finset.univ.filter fun x : Fin n ↦ id x = j) = {j} := by ext x; simp
    rw [h, Finset.card_singleton]
  have hmf := multiFact_mul_sum_fiber_eq_permanent Bᵀ id (fun _ : Fin n ↦ (1 : ℕ)) hone hid q hq
  rw [permanent_repeatSquare_transpose B] at hmf
  exact hmf

/-- Pointwise spectral-norm bound on `aaronsonHanceEstimator`:
`‖aaronsonHanceEstimator B q ω‖ ≤ (q! / √(q^q)) * ‖B‖^n` (`main.tex:1035-1039`, repaired with
column-count exponent `n`). -/
theorem norm_aaronsonHanceEstimator_le {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ)
    (q : Fin m → ℕ) (hq : ∑ i, q i = n) (ω : Fin m → Fin (n + 1)) :
    ‖aaronsonHanceEstimator B q ω‖ ≤
      ((multiFact q : ℝ) / Real.sqrt (multiPow q)) * l2OpNorm B ^ n := by
  have hphase_norm : ∀ θ : ℝ, ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := fun θ ↦
    Complex.norm_exp_ofReal_mul_I θ
  have hpref_norm : ‖((multiFact q : ℂ) / (Real.sqrt (multiPow q) : ℂ))‖ =
      (multiFact q : ℝ) / Real.sqrt (multiPow q) := by
    rw [norm_div, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hneg_phase : ‖∏ i : Fin m, Complex.exp
      (-(2 * Real.pi * Complex.I * (q i : ℂ) * ((ω i).1 : ℂ)) / ((n + 1 : ℕ) : ℂ))‖ = 1 := by
    rw [norm_prod]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have harg : -(2 * Real.pi * Complex.I * (q i : ℂ) * ((ω i).1 : ℂ)) / ((n + 1 : ℕ) : ℂ) =
        ((-(2 * Real.pi * (q i : ℝ) * ((ω i).1 : ℝ)) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, hphase_norm]
  let v : EuclideanSpace ℂ (Fin m) := (WithLp.equiv 2 (Fin m → ℂ)).symm fun i ↦
    (Real.sqrt (q i) : ℂ) *
      Complex.exp ((2 * Real.pi * Complex.I * ((ω i).1 : ℂ)) / ((n + 1 : ℕ) : ℂ))
  have hv_norm_entry : ∀ i : Fin m, ‖v.ofLp i‖ ^ 2 = (q i : ℝ) := fun i ↦ by
    have harg : (2 * Real.pi * Complex.I * ((ω i).1 : ℂ)) / ((n + 1 : ℕ) : ℂ) =
        (((2 * Real.pi * ((ω i).1 : ℝ)) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    simp only [v, WithLp.equiv_symm_apply, norm_mul, harg, hphase_norm, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
  have hv_sq : ‖v‖ ^ 2 = (n : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [hv_norm_entry]
    exact_mod_cast hq
  have hprod_eq : ∏ j : Fin n, ∑ i : Fin m,
      B i j * (Real.sqrt (q i) : ℂ) *
        Complex.exp ((2 * Real.pi * Complex.I * ((ω i).1 : ℂ)) / ((n + 1 : ℕ) : ℂ)) =
      ∏ j : Fin n, (Bᵀ *ᵥ v.ofLp) j := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, v, WithLp.equiv_symm_apply]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  unfold aaronsonHanceEstimator
  rw [norm_mul, norm_mul, hpref_norm, hneg_phase, mul_one, hprod_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hmv := l2OpNorm_mulVec Bᵀ v
    rw [l2OpNorm_transpose B] at hmv
    have hmv_sq : ∑ j : Fin n, ‖(Bᵀ *ᵥ v.ofLp) j‖ ^ 2 ≤ l2OpNorm B ^ 2 * (n : ℝ) := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hmv 2
      rw [EuclideanSpace.norm_sq_eq, mul_pow, hv_sq] at hsq
      simpa using hsq
    have hamgm := prod_le_sum_div_pow hn (z := fun j : Fin n ↦ ‖(Bᵀ *ᵥ v.ofLp) j‖ ^ 2)
      (fun _ ↦ sq_nonneg _)
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hdiv : (∑ j : Fin n, ‖(Bᵀ *ᵥ v.ofLp) j‖ ^ 2) / (n : ℝ) ≤ l2OpNorm B ^ 2 := by
      rw [div_le_iff₀ hnR]
      exact hmv_sq
    have hsq_le : ‖∏ j : Fin n, (Bᵀ *ᵥ v.ofLp) j‖ ^ 2 ≤ (l2OpNorm B ^ n) ^ 2 := by
      rw [norm_prod, ← Finset.prod_pow]
      calc
        ∏ j : Fin n, ‖(Bᵀ *ᵥ v.ofLp) j‖ ^ 2
            ≤ ((∑ j : Fin n, ‖(Bᵀ *ᵥ v.ofLp) j‖ ^ 2) / (n : ℝ)) ^ n := hamgm
        _ ≤ (l2OpNorm B ^ 2) ^ n := pow_le_pow_left₀ (by positivity) hdiv n
        _ = (l2OpNorm B ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
    nlinarith [norm_nonneg (∏ j : Fin n, (Bᵀ *ᵥ v.ofLp) j), pow_nonneg (l2OpNorm_nonneg B) n]

/-- **Repaired Eq. `boundperA`** (`main.tex:1038`, Lemma 3 deterministic bound):
for any `m × n` matrix `B` and `q ∈ Φ_{m, n}`,
`|Per(B_{q, 1^n})| ≤ (q! / √(q^q)) * ‖B‖^n` (with column-count exponent `n`, repairing the literal
row-count exponent `m` printed in `main.tex:1038`). -/
theorem norm_permanent_repeatRows_le {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ)
    (q : Fin m → ℕ) (hq : ∑ i, q i = n) :
    ‖(repeatSquare B q (fun _ : Fin n ↦ (1 : ℕ)) hq (by simp)).permanent‖ ≤
      ((multiFact q : ℝ) / Real.sqrt (multiPow q)) * l2OpNorm B ^ n := by
  rw [← expect_aaronsonHanceEstimator_eq_permanent B q hq, norm_mul, norm_inv,
    Complex.norm_natCast]
  have hc : (0 : ℝ) < (Fintype.card (Fin m → Fin (n + 1)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  calc
    (Fintype.card (Fin m → Fin (n + 1)) : ℝ)⁻¹ *
        ‖∑ ω : Fin m → Fin (n + 1), aaronsonHanceEstimator B q ω‖
        ≤ (Fintype.card (Fin m → Fin (n + 1)) : ℝ)⁻¹ *
          ∑ ω : Fin m → Fin (n + 1), ‖aaronsonHanceEstimator B q ω‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (Fintype.card (Fin m → Fin (n + 1)) : ℝ)⁻¹ *
          ∑ _ω : Fin m → Fin (n + 1),
            ((multiFact q : ℝ) / Real.sqrt (multiPow q)) * l2OpNorm B ^ n :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun ω _ ↦ norm_aaronsonHanceEstimator_le B q hq ω)
            (by positivity)
    _ = ((multiFact q : ℝ) / Real.sqrt (multiPow q)) * l2OpNorm B ^ n := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hc.ne', one_mul]

/-- **Lemma 3** (Aaronson–Hance estimator, `lemapp:repeated`, `main.tex:1034-1042`, repaired with
exponent `‖B‖^n`): averaging `T > 4 log(4 / δ) / ε²` independent uniform samples of
`aaronsonHanceEstimator B q` estimates `Per(B_{q, 1^n})` within additive precision
`ε * (q! / √(q^q)) * ‖B‖^n` with failure probability strictly less than `δ`. -/
theorem aaronsonHance_permanent_estimation {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ)
    (q : Fin m → ℕ) (hq : ∑ i, q i = n)
    {T : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hsample : 4 * Real.log (4 / δ) / ε ^ 2 < (T : ℝ)) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin T → Fin m → Fin (n + 1))).toOuterMeasure
      {ω | ε * (((multiFact q : ℝ) / Real.sqrt (multiPow q)) * l2OpNorm B ^ n) <
        ‖(∑ j : Fin T, aaronsonHanceEstimator B q (ω j)) / (T : ℂ) -
          (repeatSquare B q (fun _ : Fin n ↦ (1 : ℕ)) hq (by simp)).permanent‖} <
      ENNReal.ofReal δ := by
  have hBnn : 0 ≤ ((multiFact q : ℝ) / Real.sqrt (multiPow q)) * l2OpNorm B ^ n :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
      (pow_nonneg (l2OpNorm_nonneg B) n)
  have h := uniform_complex_avg_hoeffding_lt_delta (aaronsonHanceEstimator B q)
    hBnn (norm_aaronsonHanceEstimator_le B q hq) hε hδ hsample
  dsimp only at h
  rwa [expect_aaronsonHanceEstimator_eq_permanent B q hq] at h

/-- **Counterexample to literal Eq. `boundperA`** (`main.tex:1038` with row-count exponent `‖B‖^m`):
for `m = 2`, `n = 1`, `q = (1, 0) ∈ Φ_{2, 1}`, and the `2 × 1` submatrix `B = (1/2, 0)ᵀ` of a
`3 × 3` unitary matrix `U`, we have `|Per(B_{q, 1^1})| = 1/2` whereas
`(q! / √(q^q)) ‖B‖^2 ≤ 1/4 < 1/2`. -/
theorem counterexample_boundperA_row_exponent :
    ∃ (U : Matrix (Fin 3) (Fin 3) ℂ) (q : Fin 2 → ℕ) (hq : ∑ i, q i = 1),
      U ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧
      let B : Matrix (Fin 2) (Fin 1) ℂ :=
        U.submatrix (Fin.castLE (by omega)) (Fin.castLE (by omega))
      ((multiFact q : ℝ) / Real.sqrt (multiPow q)) * l2OpNorm B ^ 2 <
        ‖(repeatSquare B q (fun _ : Fin 1 ↦ (1 : ℕ)) hq (by simp)).permanent‖ := by
  let c : ℂ := ((1 / 2 : ℝ) : ℂ)
  let s : ℂ := ((Real.sqrt 3 / 2 : ℝ) : ℂ)
  let U : Matrix (Fin 3) (Fin 3) ℂ := !![c, 0, s; 0, 1, 0; -s, 0, c]
  have hc_conj : (starRingEnd ℂ) c = c := Complex.conj_ofReal _
  have hs_conj : (starRingEnd ℂ) s = s := Complex.conj_ofReal _
  have hcs : c * c + s * s = 1 := by
    dsimp [c, s]
    norm_cast
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  have hsc : s * s + c * c = 1 := by linear_combination hcs
  have hcs0 : c * s + -(s * c) = 0 := by ring
  have hsc0 : s * c + -(c * s) = 0 := by ring
  have hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Fin.sum_univ_three, hc_conj, hs_conj, hcs, hsc, hcs0, hsc0]
  let q : Fin 2 → ℕ := ![1, 0]
  have hq : ∑ i : Fin 2, q i = 1 := by simp [q, Fin.sum_univ_two]
  refine ⟨U, q, hq, hU, ?_⟩
  dsimp only
  let B : Matrix (Fin 2) (Fin 1) ℂ :=
    U.submatrix (Fin.castLE (by omega)) (Fin.castLE (by omega))
  have hBnorm : l2OpNorm B ≤ 1 / 2 := by
    apply l2OpNorm_le_of_mulVec B (by norm_num)
    intro x
    have hsq : ‖(WithLp.equiv 2 (Fin 2 → ℂ)).symm (B *ᵥ x.ofLp)‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖x‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_one]
      have hb0 : (B *ᵥ x.ofLp) 0 = c * x.ofLp 0 := by
        simp [B, U, Matrix.mulVec, dotProduct]
      have hb1 : (B *ᵥ x.ofLp) 1 = 0 := by
        simp [B, U, Matrix.mulVec, dotProduct]
      change ‖(B *ᵥ x.ofLp) 0‖ ^ 2 + ‖(B *ᵥ x.ofLp) 1‖ ^ 2 ≤ _
      rw [hb0, hb1, norm_zero, zero_pow two_ne_zero, add_zero, norm_mul]
      have hc_norm : ‖c‖ = 1 / 2 := by simp [c]
      rw [hc_norm, mul_pow]
    nlinarith [norm_nonneg ((WithLp.equiv 2 (Fin 2 → ℂ)).symm (B *ᵥ x.ofLp)), norm_nonneg x]
  have hper : (repeatSquare B q (fun _ : Fin 1 ↦ (1 : ℕ)) hq (by simp)).permanent = c := by
    have hsub : (repeatSquare B q (fun _ : Fin 1 ↦ (1 : ℕ)) hq (by simp)).permanent =
        (B.submatrix (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ : Fin 1 ↦ (0 : Fin 1))).permanent := by
      symm
      apply permanent_submatrix_eq_permanent_repeatSquare
      · intro i
        fin_cases i <;> simp [q]
      · intro j
        fin_cases j
        simp
    rw [hsub, Matrix.permanent]
    simp [B, U]
  have hmf : multiFact q = 1 := by rw [multiFact_eq]; simp [q, Fin.prod_univ_two]
  have hmp : multiPow q = 1 := by rw [multiPow_eq]; simp [q, Fin.prod_univ_two]
  rw [hper, hmf, hmp]
  have hc_norm : ‖c‖ = 1 / 2 := by simp [c]
  rw [hc_norm]
  simp only [Nat.cast_one, Real.sqrt_one, div_one, one_mul]
  have hsq : l2OpNorm B ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (l2OpNorm_nonneg B) hBnorm 2
  linarith

/-! ### Appendix B: Squared-permanent error propagation and full adaptive probability estimation -/

/-- Squared-modulus error propagation (`main.tex:1048-1053`):
for `ε ≤ 1` and `‖a‖ ≤ M`, if `‖z - a‖ ≤ ε * M` then `|‖z‖^2 - ‖a‖^2| ≤ 3 * ε * M^2`. -/
theorem abs_normSq_sub_le_three_mul {z a : ℂ} {ε M : ℝ}
    (hε1 : ε ≤ 1) (hM : 0 ≤ M) (ha : ‖a‖ ≤ M) (hza : ‖z - a‖ ≤ ε * M) :
    |‖z‖ ^ 2 - ‖a‖ ^ 2| ≤ 3 * ε * M ^ 2 := by
  have hdiff : |‖z‖ - ‖a‖| ≤ ε * M := (abs_norm_sub_norm_le z a).trans hza
  have hz : ‖z‖ ≤ (1 + ε) * M := by
    have h1 : ‖z‖ - ‖a‖ ≤ ε * M := (le_abs_self _).trans hdiff
    linarith
  have hsum : ‖z‖ + ‖a‖ ≤ 3 * M := by nlinarith
  have hfac : ‖z‖ ^ 2 - ‖a‖ ^ 2 = (‖z‖ - ‖a‖) * (‖z‖ + ‖a‖) := by ring
  rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg z) (norm_nonneg a))]
  nlinarith [abs_nonneg (‖z‖ - ‖a‖), norm_nonneg (z - a)]

/-- Deterministic error propagation for Eq. `probaappfinal` (`main.tex:1061-1065`):
if each term `|Per(U^p_{(p, s), t})|^2` is estimated within additive error
`ε * (p!^2 s!^2) / (p^p s^s)`, then the weighted sum estimates `finalProb 𝒰 hn hr s` within
additive error `ε * |Φ_{k, r}|`. -/
theorem abs_adaptiveProbEstimate_sub_le {m n k r : ℕ} (𝒰 : AdaptiveInterferometer m k)
    (hn : n ≤ m) (hr : r ≤ n) (s : FockIndex (m - k) (n - r))
    {ε : ℝ} (hε : 0 ≤ ε) (est : FockIndex k r → ℝ)
    (hest : ∀ p : FockIndex k r,
      |est p -
        ‖(repeatSquare (𝒰.unitaryAt p.1) (concatIndex 𝒰.hk p.1 s.1) (standardInput m n)
          (mem_modeSpace.mp (concatIndex_mem_modeSpace 𝒰.hk hr p.2 s.2))
          (sum_standardInput hn)).permanent‖ ^ 2| ≤
        ε * (((multiFact p.1 : ℝ) ^ 2 * (multiFact s.1 : ℝ) ^ 2) /
          ((multiPow p.1 : ℝ) * (multiPow s.1 : ℝ)))) :
    |(multiFact s.1 : ℝ)⁻¹ * (∑ p : FockIndex k r, (multiFact p.1 : ℝ)⁻¹ * est p) -
      finalProb 𝒰 hn hr s| ≤ ε * ((modeSpace k r).card : ℝ) := by
  rw [finalProb_eq]
  have hdiff :
      (multiFact s.1 : ℝ)⁻¹ * (∑ p : FockIndex k r, (multiFact p.1 : ℝ)⁻¹ * est p) -
        (multiFact s.1 : ℝ)⁻¹ * (∑ p : FockIndex k r, (multiFact p.1 : ℝ)⁻¹ *
          ‖(repeatSquare (𝒰.unitaryAt p.1) (concatIndex 𝒰.hk p.1 s.1) (standardInput m n)
            (mem_modeSpace.mp (concatIndex_mem_modeSpace 𝒰.hk hr p.2 s.2))
            (sum_standardInput hn)).permanent‖ ^ 2) =
      (multiFact s.1 : ℝ)⁻¹ * ∑ p : FockIndex k r, (multiFact p.1 : ℝ)⁻¹ *
        (est p -
          ‖(repeatSquare (𝒰.unitaryAt p.1) (concatIndex 𝒰.hk p.1 s.1) (standardInput m n)
            (mem_modeSpace.mp (concatIndex_mem_modeSpace 𝒰.hk hr p.2 s.2))
            (sum_standardInput hn)).permanent‖ ^ 2) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have htri := Finset.abs_sum_le_sum_abs
    (fun p : FockIndex k r ↦ (multiFact p.1 : ℝ)⁻¹ *
      (est p -
        ‖(repeatSquare (𝒰.unitaryAt p.1) (concatIndex 𝒰.hk p.1 s.1) (standardInput m n)
          (mem_modeSpace.mp (concatIndex_mem_modeSpace 𝒰.hk hr p.2 s.2))
          (sum_standardInput hn)).permanent‖ ^ 2)) Finset.univ
  have hs_le : (multiFact s.1 : ℝ) / (multiPow s.1 : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr (multiPow_pos s.1))]
    exact_mod_cast multiFact_le_multiPow s.1
  have hp_le : ∀ p : FockIndex k r, (multiFact p.1 : ℝ) / (multiPow p.1 : ℝ) ≤ 1 := fun p ↦ by
    rw [div_le_one (Nat.cast_pos.mpr (multiPow_pos p.1))]
    exact_mod_cast multiFact_le_multiPow p.1
  have hterm : ∀ p : FockIndex k r,
      |(multiFact p.1 : ℝ)⁻¹ *
        (est p -
          ‖(repeatSquare (𝒰.unitaryAt p.1) (concatIndex 𝒰.hk p.1 s.1) (standardInput m n)
            (mem_modeSpace.mp (concatIndex_mem_modeSpace 𝒰.hk hr p.2 s.2))
            (sum_standardInput hn)).permanent‖ ^ 2)| ≤
      ε * (multiFact s.1 : ℝ) := by
    intro p
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hmf_p : (0 : ℝ) < (multiFact p.1 : ℝ) := Nat.cast_pos.mpr (multiFact_pos p.1)
    have hmp_p : (0 : ℝ) < (multiPow p.1 : ℝ) := Nat.cast_pos.mpr (multiPow_pos p.1)
    have hmp_s : (0 : ℝ) < (multiPow s.1 : ℝ) := Nat.cast_pos.mpr (multiPow_pos s.1)
    have hbound := mul_le_mul_of_nonneg_left (hest p) (inv_nonneg.mpr hmf_p.le)
    have halg : (multiFact p.1 : ℝ)⁻¹ *
        (ε * (((multiFact p.1 : ℝ) ^ 2 * (multiFact s.1 : ℝ) ^ 2) /
          ((multiPow p.1 : ℝ) * (multiPow s.1 : ℝ)))) =
        ε * (multiFact s.1 : ℝ) *
          (((multiFact p.1 : ℝ) / (multiPow p.1 : ℝ)) *
            ((multiFact s.1 : ℝ) / (multiPow s.1 : ℝ))) := by
      field_simp [hmf_p.ne', hmp_p.ne', hmp_s.ne']
    rw [halg] at hbound
    have hprod_le : ((multiFact p.1 : ℝ) / (multiPow p.1 : ℝ)) *
        ((multiFact s.1 : ℝ) / (multiPow s.1 : ℝ)) ≤ 1 := by
      have h1 := mul_le_mul (hp_le p) hs_le (by positivity) zero_le_one
      simpa using h1
    calc
      (multiFact p.1 : ℝ)⁻¹ * |est p - _|
          ≤ ε * (multiFact s.1 : ℝ) * (((multiFact p.1 : ℝ) / (multiPow p.1 : ℝ)) *
              ((multiFact s.1 : ℝ) / (multiPow s.1 : ℝ))) := hbound
      _ ≤ ε * (multiFact s.1 : ℝ) * 1 := mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = ε * (multiFact s.1 : ℝ) := mul_one _
  have hmf_s : (0 : ℝ) < (multiFact s.1 : ℝ) := Nat.cast_pos.mpr (multiFact_pos s.1)
  calc
    (multiFact s.1 : ℝ)⁻¹ * |∑ p : FockIndex k r, _|
        ≤ (multiFact s.1 : ℝ)⁻¹ * ∑ p : FockIndex k r, |(multiFact p.1 : ℝ)⁻¹ * _| :=
          mul_le_mul_of_nonneg_left htri (by positivity)
    _ ≤ (multiFact s.1 : ℝ)⁻¹ * ∑ _p : FockIndex k r, (ε * (multiFact s.1 : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ hterm p) (by positivity)
    _ = ε * ((modeSpace k r).card : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
          field_simp [hmf_s.ne']

/-- Marginalization lemma for coordinate events under `uniformOfFintype (ι → α)`. -/
private lemma toOuterMeasure_uniformOfFintype_coord {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] (i₀ : ι) (E : Set α) :
    (Cslib.Probability.PMF.uniformOfFintype (ι → α)).toOuterMeasure {ω | ω i₀ ∈ E} =
      (Cslib.Probability.PMF.uniformOfFintype α).toOuterMeasure E := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype]
  let e : (ι → α) ≃ α × ({i : ι // i ≠ i₀} → α) :=
    { toFun := fun ω ↦ (ω i₀, fun j ↦ ω j.1)
      invFun := fun p i ↦ if h : i = i₀ then p.1 else p.2 ⟨i, h⟩
      left_inv := fun ω ↦ by funext i; by_cases h : i = i₀ <;> simp [h]
      right_inv := fun ⟨a, g⟩ ↦ by
        refine Prod.ext (by simp) ?_
        funext j
        simp [j.2] }
  have hcard_all : Fintype.card (ι → α) =
      Fintype.card α * Fintype.card ({i : ι // i ≠ i₀} → α) := by
    rw [← Fintype.card_prod]
    exact Fintype.card_congr e
  have hcard_filt : (Finset.univ.filter fun ω : ι → α ↦ ω i₀ ∈ E).card =
      (Finset.univ.filter fun a : α ↦ a ∈ E).card * Fintype.card ({i : ι // i ≠ i₀} → α) := by
    rw [← Finset.card_univ (α := {i : ι // i ≠ i₀} → α), ← Finset.card_product]
    refine Finset.card_bij (fun ω _ ↦ e ω) ?_ ?_ ?_
    · intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      simp [Finset.mem_product, e, hω]
    · intro _ _ _ _ h; exact e.injective h
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hfst : (e (e.symm p)).1 = p.1 := congrArg Prod.fst (e.apply_symm_apply p)
      simpa [e, hfst] using hp
  simp only [Set.mem_ofPred_eq]
  rw [hcard_filt, hcard_all, Nat.cast_mul, Nat.cast_mul]
  have hne0 : (Fintype.card ({i : ι // i ≠ i₀} → α) : ENNReal) ≠ 0 := by
    have : 0 < Fintype.card ({i : ι // i ≠ i₀} → α) := Fintype.card_pos
    exact_mod_cast this.ne'
  have hnetop : (Fintype.card ({i : ι // i ≠ i₀} → α) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.mul_inv (Or.inr hnetop) (Or.inr hne0)]
  calc
    ((Finset.univ.filter fun a : α ↦ a ∈ E).card : ENNReal) *
        (Fintype.card ({i : ι // i ≠ i₀} → α) : ENNReal) *
      ((Fintype.card α : ENNReal)⁻¹ * (Fintype.card ({i : ι // i ≠ i₀} → α) : ENNReal)⁻¹)
        = ((Finset.univ.filter fun a : α ↦ a ∈ E).card : ENNReal) *
            (Fintype.card α : ENNReal)⁻¹ *
            ((Fintype.card ({i : ι // i ≠ i₀} → α) : ENNReal) *
              (Fintype.card ({i : ι // i ≠ i₀} → α) : ENNReal)⁻¹) := by ring
    _ = ((Finset.univ.filter fun a : α ↦ a ∈ E).card : ENNReal) *
          (Fintype.card α : ENNReal)⁻¹ := by
          rw [ENNReal.mul_inv_cancel hne0 hnetop, mul_one]

/-- Full classical Monte Carlo estimator for `finalProb 𝒰 hn hr s` (`main.tex:1057-1068`),
combining `T` independent Aaronson–Hance samples per adaptive outcome `p ∈ Φ_{k, r}`. -/
noncomputable def adaptiveFinalProbEstimator {m n k r T : ℕ}
    (𝒰 : AdaptiveInterferometer m k) (hn : n ≤ m) (s : FockIndex (m - k) (n - r))
    (ω : FockIndex k r → Fin T → Fin m → Fin (n + 1)) : ℝ :=
  (multiFact s.1 : ℝ)⁻¹ * ∑ p : FockIndex k r, (multiFact p.1 : ℝ)⁻¹ *
    ‖(∑ j : Fin T,
      aaronsonHanceEstimator
        ((𝒰.unitaryAt p.1).submatrix id (Fin.castLE hn))
        (concatIndex 𝒰.hk p.1 s.1) (ω p j)) / (T : ℂ)‖ ^ 2

/-- **End-to-end randomized classical probability estimation** (Section 4.1 & Appendix B,
`main.tex:738-745, 1057-1068`): for any adaptive interferometer `𝒰`, `0 < ε < 1`, `0 < δ`,
and `T > 4 log(4 |Φ_{k, r}| / δ) / (ε / (3 |Φ_{k, r}|))²` samples per `p ∈ Φ_{k, r}`,
`adaptiveFinalProbEstimator` estimates `finalProb 𝒰 hn hr s` within additive error `ε` with failure
probability strictly less than `δ`. -/
theorem adaptive_finalProb_estimation {m n k r T : ℕ}
    (𝒰 : AdaptiveInterferometer m k) (hn : n ≤ m) (hr : r ≤ n) (s : FockIndex (m - k) (n - r))
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ)
    (hsample : 4 * Real.log (4 * ((modeSpace k r).card : ℝ) / δ) /
      (ε / (3 * ((modeSpace k r).card : ℝ))) ^ 2 < (T : ℝ)) :
    (Cslib.Probability.PMF.uniformOfFintype
        (FockIndex k r → Fin T → Fin m → Fin (n + 1))).toOuterMeasure
      {ω | ε < |adaptiveFinalProbEstimator 𝒰 hn s ω - finalProb 𝒰 hn hr s|} <
      ENNReal.ofReal δ := by
  classical
  rcases Nat.eq_zero_or_pos (modeSpace k r).card with hcard0 | hcard_pos
  · have : IsEmpty (FockIndex k r) := by
      rw [← Fintype.card_eq_zero_iff, Fintype.card_coe]; exact hcard0
    have hempty : {ω : FockIndex k r → Fin T → Fin m → Fin (n + 1) |
        ε < |adaptiveFinalProbEstimator 𝒰 hn s ω - finalProb 𝒰 hn hr s|} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt,
        adaptiveFinalProbEstimator, finalProb_eq, Finset.univ_eq_empty, Finset.sum_empty,
        mul_zero, sub_self, abs_zero]
      exact hε0.le
    rw [hempty, MeasureTheory.measure_empty]
    exact ENNReal.ofReal_pos.mpr hδ
  · let C : ℝ := ((modeSpace k r).card : ℝ)
    have hCpos : 0 < C := Nat.cast_pos.mpr hcard_pos
    have hCge1 : 1 ≤ C := Nat.one_le_cast.mpr hcard_pos
    let ε' : ℝ := ε / (3 * C)
    let δ' : ℝ := δ / C
    have hε'0 : 0 < ε' := by positivity
    have hε'1 : ε' ≤ 1 := by
      dsimp [ε']
      rw [div_le_one (by positivity)]
      linarith
    have hδ'0 : 0 < δ' := by positivity
    let Bmat : FockIndex k r → Matrix (Fin m) (Fin n) ℂ := fun p ↦
      (𝒰.unitaryAt p.1).submatrix id (Fin.castLE hn)
    have hBnorm : ∀ p : FockIndex k r, l2OpNorm (Bmat p) ≤ 1 := fun p ↦
      l2OpNorm_submatrix_unitary_le_one (𝒰.unitaryAt_mem_unitaryGroup p.1)
        Function.injective_id (Fin.castLE_injective hn)
    have hone : ∑ _ : Fin n, (1 : ℕ) = n := by simp
    have hper_eq : ∀ p : FockIndex k r,
        (repeatSquare (Bmat p) (concatIndex 𝒰.hk p.1 s.1) (fun _ : Fin n ↦ (1 : ℕ))
          (mem_modeSpace.mp (concatIndex_mem_modeSpace 𝒰.hk hr p.2 s.2)) hone).permanent =
        (repeatSquare (𝒰.unitaryAt p.1) (concatIndex 𝒰.hk p.1 s.1) (standardInput m n)
          (mem_modeSpace.mp (concatIndex_mem_modeSpace 𝒰.hk hr p.2 s.2))
          (sum_standardInput hn)).permanent := by
      intro p
      have hsub : repeatSquare (Bmat p) (concatIndex 𝒰.hk p.1 s.1) (fun _ : Fin n ↦ (1 : ℕ))
          (mem_modeSpace.mp (concatIndex_mem_modeSpace 𝒰.hk hr p.2 s.2)) hone =
          (𝒰.unitaryAt p.1).submatrix
            (fun x ↦ repeatIdx (concatIndex 𝒰.hk p.1 s.1)
              (Fin.cast (mem_modeSpace.mp (concatIndex_mem_modeSpace 𝒰.hk hr p.2 s.2)).symm x))
            (fun y ↦ Fin.castLE hn
              (repeatIdx (fun _ : Fin n ↦ (1 : ℕ)) (Fin.cast hone.symm y))) := by
        ext x y; simp [repeatSquare_apply, Bmat]
      rw [hsub]
      apply permanent_submatrix_eq_permanent_repeatSquare
      · intro i
        exact card_filter_repeatIdx_cast_eq (concatIndex 𝒰.hk p.1 s.1)
          (mem_modeSpace.mp (concatIndex_mem_modeSpace 𝒰.hk hr p.2 s.2)) i
      · intro j
        have hcomp : (Finset.univ.filter fun y : Fin n ↦
            Fin.castLE hn (repeatIdx (fun _ : Fin n ↦ (1 : ℕ)) (Fin.cast hone.symm y)) = j).card =
            (Finset.univ.filter fun y : Fin n ↦ Fin.castLE hn y = j).card := by
          let e : Fin n ≃ Fin n := Equiv.ofBijective
            (fun y ↦ repeatIdx (fun _ : Fin n ↦ (1 : ℕ)) (Fin.cast hone.symm y))
            ((Finite.injective_iff_bijective).mp fun y₁ y₂ h ↦
              Fin.cast_injective _ (repeatIdx_injective_of_le_one (fun _ ↦ le_rfl) h))
          refine Finset.card_bij (fun y _ ↦ e y) ?_ ?_ ?_
          · intro y hy; simpa [e] using hy
          · intro _ _ _ _ h; exact e.injective h
          · intro y hy
            refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
            have h1 : repeatIdx (fun _ : Fin n ↦ (1 : ℕ)) (Fin.cast hone.symm (e.symm y)) = y :=
              e.apply_symm_apply y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            rwa [h1]
        rw [hcomp, standardInput_apply]
        by_cases hj : j.1 < n
        · have h1 : (Finset.univ.filter fun y : Fin n ↦ Fin.castLE hn y = j) = {⟨j.1, hj⟩} := by
            ext y; simp [Fin.ext_iff]
          rw [h1, Finset.card_singleton]; simp [hj]
        · have h0 : (Finset.univ.filter fun y : Fin n ↦ Fin.castLE hn y = j) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro y _ h; exact hj (h ▸ y.2)
          rw [h0, Finset.card_empty]; simp [hj]
    let Mval : FockIndex k r → ℝ := fun p ↦
      ((multiFact (concatIndex 𝒰.hk p.1 s.1) : ℝ) /
        Real.sqrt (multiPow (concatIndex 𝒰.hk p.1 s.1))) * l2OpNorm (Bmat p) ^ n
    let Bad : FockIndex k r → Set (Fin T → Fin m → Fin (n + 1)) := fun p ↦
      {u | ε' * Mval p <
        ‖(∑ j : Fin T, aaronsonHanceEstimator (Bmat p) (concatIndex 𝒰.hk p.1 s.1) (u j)) / (T : ℂ) -
          (repeatSquare (Bmat p) (concatIndex 𝒰.hk p.1 s.1) (fun _ : Fin n ↦ (1 : ℕ))
            (mem_modeSpace.mp (concatIndex_mem_modeSpace 𝒰.hk hr p.2 s.2)) hone).permanent‖}
    have hsub : {ω : FockIndex k r → Fin T → Fin m → Fin (n + 1) |
        ε < |adaptiveFinalProbEstimator 𝒰 hn s ω - finalProb 𝒰 hn hr s|} ⊆
        ⋃ p ∈ (Finset.univ : Finset (FockIndex k r)), {ω | ω p ∈ Bad p} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      by_contra hnot
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_ofPred_eq,
        Bad, not_exists, not_lt] at hnot
      have hest : ∀ p : FockIndex k r,
          |‖(∑ j : Fin T,
              aaronsonHanceEstimator (Bmat p) (concatIndex 𝒰.hk p.1 s.1) (ω p j)) / (T : ℂ)‖ ^ 2 -
            ‖(repeatSquare (𝒰.unitaryAt p.1) (concatIndex 𝒰.hk p.1 s.1) (standardInput m n)
              (mem_modeSpace.mp (concatIndex_mem_modeSpace 𝒰.hk hr p.2 s.2))
              (sum_standardInput hn)).permanent‖ ^ 2| ≤
            (3 * ε') * (((multiFact p.1 : ℝ) ^ 2 * (multiFact s.1 : ℝ) ^ 2) /
              ((multiPow p.1 : ℝ) * (multiPow s.1 : ℝ))) := by
        intro p
        rw [← hper_eq p]
        have hMnn : 0 ≤ Mval p := mul_nonneg
          (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
          (pow_nonneg (l2OpNorm_nonneg _) n)
        have hper_le : ‖(repeatSquare (Bmat p) (concatIndex 𝒰.hk p.1 s.1)
            (fun _ : Fin n ↦ (1 : ℕ))
            (mem_modeSpace.mp (concatIndex_mem_modeSpace 𝒰.hk hr p.2 s.2)) hone).permanent‖ ≤
            Mval p := norm_permanent_repeatRows_le (Bmat p) (concatIndex 𝒰.hk p.1 s.1) _
        have h3 := abs_normSq_sub_le_three_mul hε'1 hMnn hper_le (hnot p)
        have hM2 : Mval p ^ 2 ≤
            ((multiFact p.1 : ℝ) ^ 2 * (multiFact s.1 : ℝ) ^ 2) /
              ((multiPow p.1 : ℝ) * (multiPow s.1 : ℝ)) := by
          dsimp [Mval]
          rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), multiFact_concatIndex,
            multiPow_concatIndex, Nat.cast_mul, Nat.cast_mul, mul_pow]
          have hpow1 : (l2OpNorm (Bmat p) ^ n) ^ 2 ≤ 1 := by
            have hle1 : l2OpNorm (Bmat p) ^ n ≤ 1 := pow_le_one₀ (l2OpNorm_nonneg _) (hBnorm p)
            have := pow_le_one₀ (pow_nonneg (l2OpNorm_nonneg _) n) hle1 (n := 2)
            exact this
          calc
            ((multiFact p.1 : ℝ) ^ 2 * (multiFact s.1 : ℝ) ^ 2) /
                ((multiPow p.1 : ℝ) * (multiPow s.1 : ℝ)) * (l2OpNorm (Bmat p) ^ n) ^ 2
                ≤ ((multiFact p.1 : ℝ) ^ 2 * (multiFact s.1 : ℝ) ^ 2) /
                    ((multiPow p.1 : ℝ) * (multiPow s.1 : ℝ)) * 1 :=
                  mul_le_mul_of_nonneg_left hpow1 (by positivity)
            _ = _ := mul_one _
        calc
          |‖_‖ ^ 2 - ‖_‖ ^ 2| ≤ 3 * ε' * Mval p ^ 2 := h3
          _ ≤ 3 * ε' * (((multiFact p.1 : ℝ) ^ 2 * (multiFact s.1 : ℝ) ^ 2) /
                ((multiPow p.1 : ℝ) * (multiPow s.1 : ℝ))) :=
              mul_le_mul_of_nonneg_left hM2 (by positivity)
      have hcomb := abs_adaptiveProbEstimate_sub_le 𝒰 hn hr s (by positivity : 0 ≤ 3 * ε')
        (fun p ↦ ‖(∑ j : Fin T,
          aaronsonHanceEstimator (Bmat p) (concatIndex 𝒰.hk p.1 s.1) (ω p j)) / (T : ℂ)‖ ^ 2) hest
      have h3C : 3 * ε' * C = ε := by dsimp [ε']; field_simp [hCpos.ne']
      change |adaptiveFinalProbEstimator 𝒰 hn s ω - finalProb 𝒰 hn hr s| ≤ 3 * ε' * C at hcomb
      rw [h3C] at hcomb
      exact not_lt_of_ge hcomb hω
    have hbad_lt : ∀ p : FockIndex k r,
        (Cslib.Probability.PMF.uniformOfFintype
          (FockIndex k r → Fin T → Fin m → Fin (n + 1))).toOuterMeasure {ω | ω p ∈ Bad p} <
          ENNReal.ofReal δ' := by
      intro p
      rw [toOuterMeasure_uniformOfFintype_coord p (Bad p)]
      have hsample' : 4 * Real.log (4 / δ') / ε' ^ 2 < (T : ℝ) := by
        have hdiv : 4 / δ' = 4 * C / δ := by dsimp [δ']; field_simp [hCpos.ne', hδ.ne']
        rw [hdiv]
        exact hsample
      exact aaronsonHance_permanent_estimation (Bmat p) (concatIndex 𝒰.hk p.1 s.1)
        (mem_modeSpace.mp (concatIndex_mem_modeSpace 𝒰.hk hr p.2 s.2)) hε'0 hδ'0 hsample'
    have hmono := MeasureTheory.measure_mono
      (μ := (Cslib.Probability.PMF.uniformOfFintype
        (FockIndex k r → Fin T → Fin m → Fin (n + 1))).toOuterMeasure) hsub
    have hunion := MeasureTheory.measure_biUnion_finset_le
      (μ := (Cslib.Probability.PMF.uniformOfFintype
        (FockIndex k r → Fin T → Fin m → Fin (n + 1))).toOuterMeasure)
      (Finset.univ : Finset (FockIndex k r)) (fun p ↦ {ω | ω p ∈ Bad p})
    have hnonempty : (Finset.univ : Finset (FockIndex k r)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      have : Fintype.card (FockIndex k r) = 0 := by
        rw [← Finset.card_univ, h, Finset.card_empty]
      rw [Fintype.card_coe] at this
      omega
    have henn_sum_lt : ∀ (S : Finset (FockIndex k r)) (f : FockIndex k r → ENNReal) (c : ENNReal),
        S.Nonempty → (∀ p ∈ S, f p < c) → ∑ p ∈ S, f p < ∑ _p ∈ S, c := by
      intro S f c hS hlt
      induction S using Finset.cons_induction with
      | empty => simp at hS
      | cons a S ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        rcases S.eq_empty_or_nonempty with rfl | hSne
        · simpa using hlt a (Finset.mem_cons_self a ∅)
        · exact ENNReal.add_lt_add (hlt a (Finset.mem_cons_self a S))
            (ih hSne fun p hp ↦ hlt p (Finset.mem_cons_of_mem hp))
    have hsum_lt :
        ∑ p : FockIndex k r,
          (Cslib.Probability.PMF.uniformOfFintype
            (FockIndex k r → Fin T → Fin m → Fin (n + 1))).toOuterMeasure {ω | ω p ∈ Bad p} <
        ∑ _p : FockIndex k r, ENNReal.ofReal δ' :=
      henn_sum_lt Finset.univ _ (ENNReal.ofReal δ') hnonempty fun p _ ↦ hbad_lt p
    have hsum_eq : ∑ _p : FockIndex k r, ENNReal.ofReal δ' = ENNReal.ofReal δ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      dsimp [δ', C]
      field_simp [hCpos.ne']
    exact lt_of_le_of_lt (hmono.trans hunion) (hsum_eq ▸ hsum_lt)

/-! ### Tables 2, 3, 4: Polynomial and superpolynomial simulability regimes -/

/-- Elementary binomial upper bound `a.choose b ≤ a ^ b`. -/
theorem choose_le_pow_self (a b : ℕ) : a.choose b ≤ a ^ b := by
  have h1 : a.choose b * b.factorial ≤ a ^ b := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow a b
  calc
    a.choose b = a.choose b * 1 := (mul_one _).symm
    _ ≤ a.choose b * b.factorial := Nat.mul_le_mul_left _ (Nat.factorial_pos b)
    _ ≤ a ^ b := h1

/-- Polynomial regime for probability estimation when `r = O(1)` (Table 2, row 1;
`main.tex:757, 1079`): `|Φ_{k, r}| ≤ (k + r)^r`. -/
theorem card_modeSpace_le_pow_of_const_r (k r : ℕ) :
    (modeSpace k r).card ≤ (k + r) ^ r := by
  rw [card_modeSpace]
  exact (choose_le_pow_self (k + r - 1) r).trans (Nat.pow_le_pow_left (Nat.sub_le _ 1) r)

/-- Polynomial regime for probability estimation when `k = O(1)` (Table 2, column 1;
`main.tex:757-761, 1079`): for `1 ≤ k`, `|Φ_{k, r}| ≤ (k + r)^(k - 1)`. -/
theorem card_modeSpace_le_pow_of_const_k {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    (modeSpace k r).card ≤ (k + r) ^ (k - 1) := by
  rw [card_modeSpace]
  have hle : r ≤ k + r - 1 := by omega
  have hsub : k + r - 1 - r = k - 1 := by omega
  rw [← Nat.choose_symm hle, hsub]
  exact (choose_le_pow_self (k + r - 1) (k - 1)).trans (Nat.pow_le_pow_left (Nat.sub_le _ 1) _)

/-- Polynomial regime for probability estimation when `k = O(log m)` and `r = O(log m)`
(Table 2, center cell; `main.tex:759, 1083-1088`): `|Φ_{k, r}| ≤ m^((c₁ + c₂) log 2)`. -/
theorem card_modeSpace_poly_of_log_log {m k r : ℕ} (hm : 1 ≤ m) {c₁ c₂ : ℝ}
    (hk : (k : ℝ) ≤ c₁ * Real.log m) (hr : (r : ℝ) ≤ c₂ * Real.log m) :
    ((modeSpace k r).card : ℝ) ≤ (m : ℝ) ^ ((c₁ + c₂) * Real.log 2) := by
  have hle : ((modeSpace k r).card : ℝ) ≤ (2 : ℝ) ^ (k + r - 1) := by
    exact_mod_cast card_modeSpace_le_two_pow k r
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hexp : ((k + r - 1 : ℕ) : ℝ) ≤ (c₁ + c₂) * Real.log m := by
    have h1 : ((k + r - 1 : ℕ) : ℝ) ≤ (k : ℝ) + (r : ℝ) := by
      have : k + r - 1 ≤ k + r := Nat.sub_le _ 1
      exact_mod_cast this
    linarith
  calc
    ((modeSpace k r).card : ℝ) ≤ (2 : ℝ) ^ (k + r - 1) := hle
    _ = Real.exp (((k + r - 1 : ℕ) : ℝ) * Real.log 2) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    _ ≤ Real.exp (((c₁ + c₂) * Real.log m) * Real.log 2) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hexp hlog2)
    _ = (m : ℝ) ^ ((c₁ + c₂) * Real.log 2) := by
          rw [Real.rpow_def_of_pos hm_pos]
          congr 1
          ring

/-- Polynomial regime for classical overlap estimation when `r = O(1)` (Table 4, column 1;
`main.tex:890, 902-906`): `binom(n, r)^2 ≤ n^(2 r)`. -/
theorem overlap_terms_poly_of_const_r (n r : ℕ) :
    (n.choose r) ^ 2 ≤ n ^ (2 * r) := by
  calc
    (n.choose r) ^ 2 ≤ (n ^ r) ^ 2 := Nat.pow_le_pow_left (choose_le_pow_self n r) 2
    _ = n ^ (2 * r) := by rw [← pow_mul, mul_comm]

/-- Polynomial regime for classical overlap estimation when `n = O(log m)` (Tables 3 & 4, row 2;
`main.tex:845, 890, 904`): `binom(n, r)^2 ≤ m^(c log 4)`. -/
theorem overlap_terms_poly_of_log_n {m n r : ℕ} (hm : 1 ≤ m) {c : ℝ}
    (hn : (n : ℝ) ≤ c * Real.log m) :
    (((n.choose r) ^ 2 : ℕ) : ℝ) ≤ (m : ℝ) ^ (c * Real.log 4) := by
  have hle : (((n.choose r) ^ 2 : ℕ) : ℝ) ≤ (4 : ℝ) ^ n := by
    exact_mod_cast card_overlap_terms_le_four_pow n r
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  calc
    (((n.choose r) ^ 2 : ℕ) : ℝ) ≤ (4 : ℝ) ^ n := hle
    _ = Real.exp ((n : ℝ) * Real.log 4) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), mul_comm]
    _ ≤ Real.exp ((c * Real.log m) * Real.log 4) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn hlog4)
    _ = (m : ℝ) ^ (c * Real.log 4) := by
          rw [Real.rpow_def_of_pos hm_pos]
          congr 1
          ring

/-- Polynomial quantum overlap-estimation regime (`main.tex:422, 923`, Table 3):
the number of adaptive outcomes `∑_{r=0}^n |Φ_{k, r}| = binom(n + k, k)` is at most `(n + k)^k`,
hence polynomial in `m` whenever `k = O(1)` and `n ≤ m`. -/
theorem quantum_overlap_poly_of_const_k (n k : ℕ) :
    ∑ r ∈ Finset.range (n + 1), (modeSpace k r).card ≤ (n + k) ^ k := by
  rw [sum_card_modeSpace, ← Nat.choose_symm (Nat.le_add_right n k), Nat.add_sub_cancel_left]
  exact choose_le_pow_self (n + k) k

/-- Elementary binomial lower bound `(a / b)^b ≤ binom(a, b)` for `1 ≤ b ≤ a`. -/
theorem choose_lower_bound_div_pow {a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) :
    ((a : ℝ) / (b : ℝ)) ^ b ≤ (a.choose b : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hb)
  have hprod : ∏ i ∈ Finset.range b, ((a : ℝ) / (b : ℝ)) ≤
      ∏ i ∈ Finset.range b, (((a - i : ℕ) : ℝ) / ((b - i : ℕ) : ℝ)) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
    have hi_lt : i < b := Finset.mem_range.mp hi
    have hbi_pos : (0 : ℝ) < ((b - i : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hi_lt)
    rw [div_le_div_iff₀ hb_pos hbi_pos]
    have hnat : a * (b - i) ≤ (a - i) * b := by
      zify [Nat.le_of_lt hi_lt, le_trans (Nat.le_of_lt hi_lt) hba]
      nlinarith
    exact_mod_cast hnat
  have hlhs : ∏ _i ∈ Finset.range b, ((a : ℝ) / (b : ℝ)) = ((a : ℝ) / (b : ℝ)) ^ b := by
    rw [Finset.prod_const, Finset.card_range]
  have hdesc_eq : ∀ (k N : ℕ), k ≤ N →
      (∏ i ∈ Finset.range k, ((N - i : ℕ) : ℝ)) = (N.descFactorial k : ℝ) := by
    intro k
    induction k with
    | zero => intro N _; simp
    | succ k ih =>
      intro N hN
      rw [Finset.prod_range_succ, Nat.descFactorial_succ, Nat.cast_mul, mul_comm]
      congr 1
      exact ih N (Nat.le_of_succ_le hN)
  have hrhs : ∏ i ∈ Finset.range b, (((a - i : ℕ) : ℝ) / ((b - i : ℕ) : ℝ)) =
      (a.choose b : ℝ) := by
    rw [Finset.prod_div_distrib, hdesc_eq b a hba, hdesc_eq b b le_rfl, Nat.descFactorial_self]
    have hfac : (a.descFactorial b : ℝ) = (a.choose b : ℝ) * (b.factorial : ℝ) := by
      have := Nat.descFactorial_eq_factorial_mul_choose a b
      rw [mul_comm] at this
      exact_mod_cast this
    rw [hfac, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_pos b).ne')]
  rw [hlhs, hrhs] at hprod
  exact hprod

/-- Superpolynomial growth when `b(m) = Ω(log m)` and `a(m) / b(m) → +∞` (covering the
`(O(log m), O(m))` and `(O(m), O(log m))` red cells of Tables 2 & 4; `main.tex:759-761, 906, 1088`):
for every polynomial degree `d : ℕ`, eventually `(m : ℝ)^d < binom(a m, b m)`. -/
theorem choose_superpoly_of_log_linear {a b : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hb_log : ∀ᶠ m : ℕ in atTop, c * Real.log m ≤ (b m : ℝ))
    (hratio : Tendsto (fun m : ℕ ↦ (a m : ℝ) / (b m : ℝ)) atTop atTop) (d : ℕ) :
    ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ d < ((a m).choose (b m) : ℝ) := by
  have h1 : ∀ᶠ m : ℕ in atTop, 2 ≤ m := eventually_ge_atTop 2
  have h2 : ∀ᶠ m : ℕ in atTop, Real.exp ((d + 1 : ℝ) / c) ≤ (a m : ℝ) / (b m : ℝ) :=
    hratio.eventually_ge_atTop _
  have h3 : ∀ᶠ m : ℕ in atTop, 1 ≤ (b m : ℝ) := by
    have hlog : ∀ᶠ m : ℕ in atTop, 1 / c ≤ Real.log m :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
    filter_upwards [hb_log, hlog] with m hm1 hm2
    have hmul : 1 ≤ c * Real.log m := by
      have := mul_le_mul_of_nonneg_left hm2 hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    linarith
  filter_upwards [h1, hb_log, h2, h3] with m hm2 hblog hrat hb1
  have hb_nat : 1 ≤ b m := by exact_mod_cast hb1
  have hba_real : (b m : ℝ) ≤ (a m : ℝ) := by
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp ((d + 1 : ℝ) / c) := Real.one_le_exp (by positivity)
    have hge1 : (1 : ℝ) ≤ (a m : ℝ) / (b m : ℝ) := hexp_ge1.trans hrat
    rwa [one_le_div (by linarith : (0 : ℝ) < (b m : ℝ))] at hge1
  have hba : b m ≤ a m := by exact_mod_cast hba_real
  have hlow := choose_lower_bound_div_pow hb_nat hba
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlogm_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hlt_pow : (m : ℝ) ^ d < (m : ℝ) ^ (d + 1) := by
    rw [pow_succ]
    have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    have hpd : 0 < (m : ℝ) ^ d := pow_pos hm_pos d
    nlinarith
  have hexp_le : (m : ℝ) ^ (d + 1) ≤ ((a m : ℝ) / (b m : ℝ)) ^ (b m) := by
    calc
      (m : ℝ) ^ (d + 1) = Real.exp (((d + 1 : ℕ) : ℝ) * Real.log m) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos hm_pos, mul_comm]
      _ = Real.exp (((d + 1 : ℝ) / c) * (c * Real.log m)) := by
            congr 1; push_cast; field_simp [hc.ne']
      _ ≤ Real.exp (((d + 1 : ℝ) / c) * (b m : ℝ)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hblog (by positivity))
      _ = (Real.exp ((d + 1 : ℝ) / c)) ^ (b m) := by
            rw [← Real.exp_nat_mul, mul_comm]
      _ ≤ ((a m : ℝ) / (b m : ℝ)) ^ (b m) :=
            pow_le_pow_left₀ (Real.exp_nonneg _) hrat (b m)
  exact lt_of_lt_of_le hlt_pow (hexp_le.trans hlow)

/-- Superpolynomial (exponential) growth when `b(m) = Ω(m)` and `a(m) / b(m) ≥ α > 1`
(covering the `(O(m), O(m))` red cells of Tables 2 & 4; `main.tex:761, 906, 1088`):
for every polynomial degree `d : ℕ`, eventually `(m : ℝ)^d < binom(a m, b m)`. -/
theorem choose_superpoly_of_linear_linear {a b : ℕ → ℕ} {c α : ℝ} (hc : 0 < c) (hα : 1 < α)
    (hb_lin : ∀ᶠ m : ℕ in atTop, c * (m : ℝ) ≤ (b m : ℝ))
    (hratio : ∀ᶠ m : ℕ in atTop, α ≤ (a m : ℝ) / (b m : ℝ)) (d : ℕ) :
    ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ d < ((a m).choose (b m) : ℝ) := by
  have hlog_pos : 0 < Real.log α := Real.log_pos hα
  have hdom : Tendsto (fun m : ℕ ↦ (Real.log m) / (m : ℝ)) atTop (nhds 0) :=
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
    |>.congr fun m ↦ by simp
  have hsmall : ∀ᶠ m : ℕ in atTop, (Real.log m) / (m : ℝ) < (c * Real.log α) / (d + 1 : ℝ) :=
    (hdom.eventually (gt_mem_nhds (by positivity)))
  have hm2 : ∀ᶠ m : ℕ in atTop, 2 ≤ m := eventually_ge_atTop 2
  have hlin1 : ∀ᶠ m : ℕ in atTop, 1 ≤ c * (m : ℝ) :=
    ((tendsto_natCast_atTop_atTop.const_mul_atTop hc).eventually_ge_atTop 1)
  filter_upwards [hm2, hb_lin, hratio, hsmall, hlin1] with m hm2 hblin hrat hsm hcm1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hb_nat : 1 ≤ b m := by exact_mod_cast (hcm1.trans hblin)
  have hba_real : (b m : ℝ) ≤ (a m : ℝ) := by
    have hge1 : (1 : ℝ) ≤ (a m : ℝ) / (b m : ℝ) := hα.le.trans hrat
    rwa [one_le_div (by linarith : (0 : ℝ) < (b m : ℝ))] at hge1
  have hba : b m ≤ a m := by exact_mod_cast hba_real
  have hlow := choose_lower_bound_div_pow hb_nat hba
  have hlt_pow : (m : ℝ) ^ d < (m : ℝ) ^ (d + 1) := by
    rw [pow_succ]
    have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    have hpd : 0 < (m : ℝ) ^ d := pow_pos hm_pos d
    nlinarith
  have hexp_le : (m : ℝ) ^ (d + 1) ≤ α ^ (b m) := by
    have hlog_lt : ((d + 1 : ℝ)) * Real.log m < c * (m : ℝ) * Real.log α := by
      have hd1 : (0 : ℝ) < (d + 1 : ℝ) := by positivity
      have h1 := (div_lt_div_iff₀ hm_pos hd1).mp hsm
      linarith
    calc
      (m : ℝ) ^ (d + 1) = Real.exp (((d + 1 : ℕ) : ℝ) * Real.log m) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos hm_pos, mul_comm]
      _ ≤ Real.exp (c * (m : ℝ) * Real.log α) :=
            Real.exp_le_exp.mpr (by push_cast; linarith)
      _ ≤ Real.exp ((b m : ℝ) * Real.log α) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hblin hlog_pos.le)
      _ = α ^ (b m) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith : (0 : ℝ) < α), mul_comm]
  have hpow_le : α ^ (b m) ≤ ((a m : ℝ) / (b m : ℝ)) ^ (b m) :=
    pow_le_pow_left₀ (by linarith) hrat (b m)
  exact lt_of_lt_of_le hlt_pow ((hexp_le.trans hpow_le).trans hlow)

/-- Stirling's asymptotic equivalence recalled from Mathlib (`main.tex:910, 1088`):
`n! ~ √(2πn) (n / e)^n`. -/
theorem stirling_factorial_equiv :
    (fun n : ℕ ↦ (n.factorial : ℝ)) ~[atTop]
      fun n : ℕ ↦ Real.sqrt (2 * n * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n :=
  Stirling.factorial_isEquivalent_stirling

/-! ### Joint non-vacuity witness on a non-degenerate adaptive interferometer -/

/-- Explicit permanent formula for `2 × 2` matrices via Ryser's Boolean-sum expansion. -/
private lemma permanent_fin_two (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M.permanent = M 0 0 * M 1 1 + M 1 0 * M 0 1 := by
  rw [Matrix.permanent_eq_ryser_bool]
  let e : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun f ↦ (f 0, f 1)
      invFun := fun p i ↦ if i = 0 then p.1 else p.2
      left_inv := fun f ↦ by funext i; fin_cases i <;> simp
      right_inv := fun ⟨b₀, b₁⟩ ↦ by simp }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Fin.prod_univ_two, Fin.sum_univ_two, e, Equiv.coe_fn_symm_mk]
  norm_num
  ring

/-- Joint non-vacuity witness: there exists a genuinely adaptive 3-mode (`m = 3`), 2-photon
(`n = 2`), 1-adaptive-measurement (`k = 1`) interferometer `𝒰` with nontrivial feedback
(`𝒰.step 0 (fun _ ↦ 0) ≠ 𝒰.step 0 (fun _ ↦ 1)`), strictly positive adaptive probability
`adapProb 𝒰 = 1/2 > 0` for `p = (1)`, strictly positive final probability
`finalProb 𝒰 = 1/4 > 0` at `s = (1, 0)`, and self-overlap `normalizedOverlap = 1`. -/
theorem nonvacuity_adaptive_interferometer_witness :
    ∃ (𝒰 : AdaptiveInterferometer 3 1) (p : FockIndex 1 1) (s : FockIndex 2 1),
      𝒰.step 0 (fun _ ↦ 0) ≠ 𝒰.step 0 (fun _ ↦ 1) ∧
      0 < adapProb 𝒰 (by omega : 2 ≤ 3) (by omega : 1 ≤ 2) p ∧
      0 < finalProb 𝒰 (by omega : 2 ≤ 3) (by omega : 1 ≤ 2) s ∧
      normalizedOverlap (𝒰.unitaryAt p.1) (𝒰.unitaryAt p.1)
        (by omega : 2 ≤ 3) 𝒰.hk (by omega : 1 ≤ 2) p p = 1 := by
  let a : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
  have ha_conj : (starRingEnd ℂ) a = a := Complex.conj_ofReal _
  have ha2 : a * a = (1 / 2 : ℂ) := by
    dsimp [a]
    rw [← Complex.ofReal_mul]
    have hreal : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = (1 / 2 : ℝ) := by
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      nlinarith
    rw [hreal]
    norm_num
  have ha_ne : a ≠ 0 := by
    intro h
    rw [h, zero_mul] at ha2
    norm_num at ha2
  let H2 : Matrix (Fin 2) (Fin 2) ℂ := !![a, a; a, -a]
  have hH2 : H2 ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H2, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, ha_conj]
    · linear_combination 2 * ha2
    · linear_combination 2 * ha2
  let U0 : Matrix (Fin 3) (Fin 3) ℂ := !![a, 0, a; 0, 1, 0; a, 0, -a]
  have hU0 : U0 ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U0, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Fin.sum_univ_three, ha_conj]
    · linear_combination 2 * ha2
    · linear_combination 2 * ha2
  let stepFn : (j : Fin 1) → (Fin (j.1 + 1) → ℕ) →
      Matrix (Fin (3 - (j.1 + 1))) (Fin (3 - (j.1 + 1))) ℂ := fun j prev ↦
    (if prev ⟨0, by omega⟩ = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else H2).submatrix
      (Fin.cast (by omega)) (Fin.cast (by omega))
  have hstepU : ∀ j prev, stepFn j prev ∈ Matrix.unitaryGroup (Fin (3 - (j.1 + 1))) ℂ := by
    intro j prev
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    have hsub : stepFn 0 prev = if prev ⟨0, by omega⟩ = 0 then 1 else H2 := by
      ext x y; simp [stepFn]
    rw [hsub]
    split_ifs
    · exact one_mem _
    · exact hH2
  let 𝒰 : AdaptiveInterferometer 3 1 :=
    { hk := by omega
      initial := U0
      initial_mem_unitary := hU0
      step := stepFn
      step_mem_unitary := hstepU }
  let p : FockIndex 1 1 := ⟨fun _ ↦ 1, by rw [mem_modeSpace]; simp⟩
  let s : FockIndex 2 1 := ⟨![1, 0], by rw [mem_modeSpace]; simp [Fin.sum_univ_two]⟩
  have hstep_ne : 𝒰.step 0 (fun _ ↦ 0) ≠ 𝒰.step 0 (fun _ ↦ 1) := by
    intro heq
    have h01 := congrFun (congrFun heq ⟨0, by omega⟩) ⟨1, by omega⟩
    simp [𝒰, stepFn, H2] at h01
    exact ha_ne h01.symm
  have hU1 : 𝒰.unitaryAt p.1 = blockIdMatrix (by omega : 1 ≤ 3) H2 * U0 := by
    rw [AdaptiveInterferometer.unitaryAt_one]
    have hst : 𝒰.step ⟨0, by omega⟩ p.1 = H2 := by
      ext x y
      simp [𝒰, stepFn, p]
    rw [hst]
  have htot : totalProb 𝒰 (by omega : 2 ≤ 3) (by omega : 1 ≤ 2) p s = 1 / 4 := by
    rw [totalProb_eq, hU1]
    have hps_mf : multiFact p.1 = 1 := by rw [multiFact_eq]; simp [p]
    have hs_mf : multiFact s.1 = 1 := by rw [multiFact_eq]; simp [s, Fin.prod_univ_two]
    rw [hps_mf, hs_mf]
    simp only [Nat.cast_one, mul_one, div_one]
    have hper : (repeatSquare (blockIdMatrix (by omega : 1 ≤ 3) H2 * U0)
        (concatIndex 𝒰.hk p.1 s.1) (standardInput 3 2)
        (mem_modeSpace.mp (concatIndex_mem_modeSpace 𝒰.hk (by omega : 1 ≤ 2) p.2 s.2))
        (sum_standardInput (by omega : 2 ≤ 3))).permanent = a * a := by
      have hsub : (repeatSquare (blockIdMatrix (by omega : 1 ≤ 3) H2 * U0)
          (concatIndex 𝒰.hk p.1 s.1) (standardInput 3 2)
          (mem_modeSpace.mp (concatIndex_mem_modeSpace 𝒰.hk (by omega : 1 ≤ 2) p.2 s.2))
          (sum_standardInput (by omega : 2 ≤ 3))).permanent =
          ((blockIdMatrix (by omega : 1 ≤ 3) H2 * U0).submatrix
            (Fin.castLE (by omega : 2 ≤ 3)) (Fin.castLE (by omega : 2 ≤ 3))).permanent := by
        symm
        apply permanent_submatrix_eq_permanent_repeatSquare
        · intro i
          have hcard : (Finset.univ.filter fun x : Fin 2 ↦
              Fin.castLE (by omega : 2 ≤ 3) x = i).card = if i.1 < 2 then 1 else 0 := by
            by_cases hi : i.1 < 2
            · have h1 : (Finset.univ.filter fun x : Fin 2 ↦
                  Fin.castLE (by omega : 2 ≤ 3) x = i) = {⟨i.1, hi⟩} := by
                ext x; simp [Fin.ext_iff]
              rw [h1, Finset.card_singleton]; simp [hi]
            · have h0 : (Finset.univ.filter fun x : Fin 2 ↦
                  Fin.castLE (by omega : 2 ≤ 3) x = i) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro x _ h; exact hi (h ▸ x.2)
              rw [h0, Finset.card_empty]; simp [hi]
          rw [hcard]
          fin_cases i
          · have hc0 : concatIndex 𝒰.hk p.1 s.1 (Fin.castLE 𝒰.hk 0) = p.1 0 :=
              concatIndex_castLE 𝒰.hk p.1 s.1 0
            simpa [p] using hc0.symm
          · have hc1 : concatIndex 𝒰.hk p.1 s.1
                (Fin.cast (Nat.add_sub_of_le 𝒰.hk) (Fin.natAdd 1 0)) = s.1 0 :=
              concatIndex_natAdd 𝒰.hk p.1 s.1 0
            simpa [s] using hc1.symm
          · have hc2 : concatIndex 𝒰.hk p.1 s.1
                (Fin.cast (Nat.add_sub_of_le 𝒰.hk) (Fin.natAdd 1 1)) = s.1 1 :=
              concatIndex_natAdd 𝒰.hk p.1 s.1 1
            simpa [s] using hc2.symm
        · intro j
          rw [standardInput_apply]
          by_cases hj : j.1 < 2
          · have h1 : (Finset.univ.filter fun x : Fin 2 ↦
                Fin.castLE (by omega : 2 ≤ 3) x = j) = {⟨j.1, hj⟩} := by
              ext x; simp [Fin.ext_iff]
            rw [h1, Finset.card_singleton]; simp [hj]
          · have h0 : (Finset.univ.filter fun x : Fin 2 ↦
                Fin.castLE (by omega : 2 ≤ 3) x = j) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro x _ h; exact hj (h ▸ x.2)
            rw [h0, Finset.card_empty]; simp [hj]
      rw [hsub, permanent_fin_two]
      have hb00 : blockIdMatrix (by omega : 1 ≤ 3) H2 0 0 = 1 := by
        simpa using blockIdMatrix_castLE_castLE (by omega : 1 ≤ 3) H2 0 0
      have hb01 : blockIdMatrix (by omega : 1 ≤ 3) H2 0 1 = 0 := by
        simpa using blockIdMatrix_castLE_natAdd (by omega : 1 ≤ 3) H2 0 0
      have hb02 : blockIdMatrix (by omega : 1 ≤ 3) H2 0 2 = 0 := by
        simpa using blockIdMatrix_castLE_natAdd (by omega : 1 ≤ 3) H2 0 1
      have hb10 : blockIdMatrix (by omega : 1 ≤ 3) H2 1 0 = 0 := by
        simpa using blockIdMatrix_natAdd_castLE (by omega : 1 ≤ 3) H2 0 0
      have hb11 : blockIdMatrix (by omega : 1 ≤ 3) H2 1 1 = a := by
        simpa [H2] using blockIdMatrix_natAdd_natAdd (by omega : 1 ≤ 3) H2 0 0
      have hb12 : blockIdMatrix (by omega : 1 ≤ 3) H2 1 2 = a := by
        simpa [H2] using blockIdMatrix_natAdd_natAdd (by omega : 1 ≤ 3) H2 0 1
      have h00 : (blockIdMatrix (by omega : 1 ≤ 3) H2 * U0) 0 0 = a := by
        simp [Matrix.mul_apply, Fin.sum_univ_three, hb00, hb01, hb02, U0]
      have h01 : (blockIdMatrix (by omega : 1 ≤ 3) H2 * U0) 0 1 = 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_three, hb00, hb01, hb02, U0]
      have h10 : (blockIdMatrix (by omega : 1 ≤ 3) H2 * U0) 1 0 = a * a := by
        simp [Matrix.mul_apply, Fin.sum_univ_three, hb10, hb11, hb12, U0]
      have h11 : (blockIdMatrix (by omega : 1 ≤ 3) H2 * U0) 1 1 = a := by
        simp [Matrix.mul_apply, Fin.sum_univ_three, hb10, hb11, hb12, U0]
      simp [Matrix.submatrix_apply, h00, h01, h10, h11]
    rw [hper, ha2]
    norm_num
  have hfin_pos : 0 < finalProb 𝒰 (by omega : 2 ≤ 3) (by omega : 1 ≤ 2) s := by
    have hle := totalProb_le_finalProb 𝒰 (by omega : 2 ≤ 3) (by omega : 1 ≤ 2) p s
    linarith
  have hadap_pos : 0 < adapProb 𝒰 (by omega : 2 ≤ 3) (by omega : 1 ≤ 2) p := by
    have hle := totalProb_le_adapProb 𝒰 (by omega : 2 ≤ 3) (by omega : 1 ≤ 2) p s
    linarith
  have hover_one : normalizedOverlap (𝒰.unitaryAt p.1) (𝒰.unitaryAt p.1)
      (by omega : 2 ≤ 3) 𝒰.hk (by omega : 1 ≤ 2) p p = 1 := by
    apply normalizedOverlap_self
    rw [norm_outputState_sq_eq_adapProb]
    exact hadap_pos
  exact ⟨𝒰, p, s, hstep_ne, hadap_pos, hfin_pos, hover_one⟩

end Papers.arxiv_2102_04579

end
