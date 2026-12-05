module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Petr N. Vabishchevich (P.N. Vabishchevich), "Approximate solution of the Cauchy problem for a
first-order integrodifferential equation with solution derivative memory", arXiv:2111.05121
(2021-11-09), https://arxiv.org/abs/2111.05121. Original paper copyright (c) 2021 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian2D
public import Papers.arxiv_2111_05121.ContinuousStability
public import Papers.arxiv_2111_05121.DifferenceSchemes
public import Papers.arxiv_2111_05121.LocalTransformation

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Counterexamples for Statement Discrepancies in Solution Derivative-Memory Estimates

Explicit compiling counterexamples on genuine finite-dimensional real Hilbert spaces (`ℝ` and
`DiscreteL2Space (Fin 2 × Fin 2) ((1 / 3) * (1 / 3))`) verifying every standing and local
hypothesis of `arXiv:2111.05121v1` (`atxiv.tex`) and the exact
solution predicates while refuting the literal misprinted formulas in Sections 2–4 alongside the
repaired theorems.

## Main declarations

* `Papers.arxiv_2111_05121.localShiftSwapped_witness_valid_and_refutes`,
  `Papers.arxiv_2111_05121.exists_counterexample_localShift_swapped_coeffs`,
  `Papers.arxiv_2111_05121.not_forall_finDim_localShift_swapped_coeffs`,
  `Papers.arxiv_2111_05121.exists_counterexample_generalizedExpSum_swapped_coeffs`:
  exact counterexamples to the swapped coefficient shifts in `(2.8)` (for both zero and
  exponential-sum kernels `(3.15)`), together with verification of the repaired shift equivalence.
* `Papers.arxiv_2111_05121.vectorEnergyUnsquared_witness_valid_and_refutes`,
  `Papers.arxiv_2111_05121.exists_counterexample_vectorEnergy_missing_sq`,
  `Papers.arxiv_2111_05121.not_forall_finDim_vectorEnergy_missing_sq`:
  explicit counterexample to the missing exponent `2` on `\|f(s)\|_{B^{-1}}` in `(3.14)`,
  together with verification of the repaired squared estimate.
* `Papers.arxiv_2111_05121.schemeUnweightedInit_witness_valid_and_refutes`,
  `Papers.arxiv_2111_05121.exists_counterexample_scheme_unweighted_init`,
  `Papers.arxiv_2111_05121.not_forall_finDim_scheme_unweighted_init`,
  `Papers.arxiv_2111_05121.exists_counterexample_dirichletLaplacian2D_unweighted_init`:
  explicit counterexamples (on `ℝ` and on the 2D finite-difference Dirichlet Laplacian space
  `DiscreteL2Space (Fin 2 × Fin 2) ((1 / 3) * (1 / 3))`) to the unweighted initial-data term
  `\|u_0\|^2` in `(4.8)` even when `f \equiv 0`.
* `Papers.arxiv_2111_05121.schemeWrongIndex_witness_valid_and_refutes`,
  `Papers.arxiv_2111_05121.exists_counterexample_scheme_wrong_forcing_idx`,
  `Papers.arxiv_2111_05121.not_forall_finDim_scheme_wrong_forcing_idx`:
  explicit counterexample to the misprinted summand index `f^{n+\sigma}` in `(4.8)` even when
  `A = I` and `u_0 = 0`.
* `Papers.arxiv_2111_05121.oneStepWrongIndex_witness_valid_and_refutes`,
  `Papers.arxiv_2111_05121.exists_counterexample_oneStep_wrong_forcing_idx`:
  explicit counterexample to the misprinted one-step index `f^{k+\sigma}` in the proof of
  Theorem 3.

## Source correspondence

Counterexample witnesses correspond to `arXiv:2111.05121v1`
(`atxiv.tex`):
* Section 2 (lines 171–183, eqs. `(2.7)`–`(2.8)`) and Section 3 (line 339–344,
  eq. `(3.15)`): `localShiftSwapped_witness_valid_and_refutes`,
  `exists_counterexample_localShift_swapped_coeffs`,
  `not_forall_finDim_localShift_swapped_coeffs`,
  `exists_counterexample_generalizedExpSum_swapped_coeffs`.
* Section 3 (line 330, eq. `(3.14)`):
  `vectorEnergyUnsquared_witness_valid_and_refutes`,
  `exists_counterexample_vectorEnergy_missing_sq`,
  `not_forall_finDim_vectorEnergy_missing_sq`.
* Section 4 (lines 404–408 inside Theorem 3, and line 432, eq. `(4.8)`):
  `schemeUnweightedInit_witness_valid_and_refutes`,
  `exists_counterexample_scheme_unweighted_init`,
  `not_forall_finDim_scheme_unweighted_init`,
  `exists_counterexample_dirichletLaplacian2D_unweighted_init`,
  `schemeWrongIndex_witness_valid_and_refutes`,
  `exists_counterexample_scheme_wrong_forcing_idx`,
  `not_forall_finDim_scheme_wrong_forcing_idx`,
  `oneStepWrongIndex_witness_valid_and_refutes`,
  `exists_counterexample_oneStep_wrong_forcing_idx`.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped InnerProductSpace Interval

namespace Papers.arxiv_2111_05121

section Helpers

private lemma derivWithin_Ici_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u u' : ℝ → E} (h : ∀ t : ℝ, HasDerivAt u (u' t) t) (t : ℝ) (ht : t ∈ Set.Ici (0 : ℝ)) :
    derivWithin u (Set.Ici 0) t = u' t :=
  (h t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)

private lemma derivWithin_Icc_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u u' : ℝ → E} {T : ℝ} (hT : 0 < T) (h : ∀ t : ℝ, HasDerivAt u (u' t) t) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    derivWithin u (Set.Icc 0 T) t = u' t :=
  (h t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ht)

private lemma real_one_deformedNorm_sq (x : ℝ) :
    (1 : ℝ →L[ℝ] ℝ).deformedNorm x ^ 2 = x ^ 2 := by
  rw [ContinuousLinearMap.deformedNorm_one, Real.norm_eq_abs, sq_abs]

private lemma real_smul_one_deformedNorm_sq {c : ℝ} (hc : 0 < c) (x : ℝ) :
    (c • (1 : ℝ →L[ℝ] ℝ)).deformedNorm x ^ 2 = c * x ^ 2 := by
  have hcoer := isCoerciveSelfAdjoint_smul_id (H := ℝ) hc
  rw [deformedNorm_sq_eq_inner hcoer.nonneg x, smul_apply, one_apply_eq_self,
    real_inner_smul_left, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma real_ringInverse_one_deformedNorm (x : ℝ) :
    (Ring.inverse (1 : ℝ →L[ℝ] ℝ)).deformedNorm x = |x| := by
  rw [Ring.inverse_one, ContinuousLinearMap.deformedNorm_one, Real.norm_eq_abs]

private lemma finOne_unit_scheme_hyp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {A : H →L[ℝ] H} {νA τ : ℝ} (hA : IsCoerciveSelfAdjoint A νA) (hτ : 0 < τ)
    (fσ : ℕ → H) (u₀ : H) :
    IsCoerciveSelfAdjoint (1 : H →L[ℝ] H) 1 ∧
      IsCoerciveSelfAdjoint (1 : H →L[ℝ] H) 1 ∧
      (∀ i : Fin 1, 0 < (fun _ : Fin 1 ↦ (1 : ℝ)) i) ∧
      (∀ i : Fin 1, 0 < (fun _ : Fin 1 ↦ (1 : ℝ)) i) ∧
      (1 / 2 : ℝ) ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 1 ∧ 0 < τ ∧
      IsComponentTwoLevelScheme (1 : H →L[ℝ] H) 1 A 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 τ fσ u₀
        (fun n ↦ (decoupledComponentSol 1 1 A 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 τ fσ u₀ n).1)
        (fun i n ↦ (decoupledComponentSol 1 1 A 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 τ fσ u₀ n).2 i) :=
  ⟨isCoerciveSelfAdjoint_id, isCoerciveSelfAdjoint_id, fun _ ↦ zero_lt_one,
    fun _ ↦ zero_lt_one, by norm_num, le_rfl, hτ,
    decoupledComponentSol_satisfies fσ u₀ hA isCoerciveSelfAdjoint_id isCoerciveSelfAdjoint_id
      zero_le_one hτ (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)⟩

end Helpers

/-! ### 1. Swapped Coefficients in the Constant-and-Dirac Kernel Shift -/

section SwappedShiftCounterexample

private lemma exp_three_halves_gt_five_halves : (5 / 2 : ℝ) < Real.exp (3 / 2 : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) 3
  have hval : (∑ i ∈ Finset.range 3, (3 / 2 : ℝ) ^ i / (i.factorial : ℝ)) = 29 / 8 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.factorial]
  linarith

/-- Explicit counterexample on `ℝ` (`A = B = C = 1`, `γ₁ = 2`, `γ₂ = 1`, `k = 0`, `u₀ = 1`,
`f = 0`) where `u(t) = 2 / 3 + (1 / 3) * exp (-(3 / 2) * t)` solves both the Dirac-plus-Lebesgue
memory Cauchy problem and the repaired shifted problem `(B + γ₂ C, A + γ₁ C, f + γ₁ C u₀)`, while
failing the literal swapped-coefficient equation on `[0, 1]` and on `[0, ∞)`. -/
theorem localShiftSwapped_witness_valid_and_refutes :
    let A : ℝ →L[ℝ] ℝ := 1
    let B : ℝ →L[ℝ] ℝ := 1
    let C : ℝ →L[ℝ] ℝ := 1
    let γ₁ : ℝ := 2
    let γ₂ : ℝ := 1
    let k : ℝ → ℝ := fun _ ↦ 0
    let f : ℝ → ℝ := fun _ ↦ 0
    let u₀ : ℝ := 1
    let u : ℝ → ℝ := fun t ↦ 2 / 3 + (1 / 3) * Real.exp (-(3 / 2 : ℝ) * t)
    IsCoerciveSelfAdjoint A 1 ∧ IsCoerciveSelfAdjoint B 1 ∧ IsCoerciveSelfAdjoint C 1 ∧
      0 < γ₁ ∧ 0 < γ₂ ∧ MeasureTheory.IsPositiveTypeKernel k ∧ (∀ r > 0, 0 ≤ γ₁ + k r) ∧
      (DifferentiableOn ℝ u (Set.Ici 0) ∧ ContinuousOn (derivWithin u (Set.Ici 0)) (Set.Ici 0) ∧
        u 0 = u₀ ∧ ∀ t > 0,
          B (derivWithin u (Set.Ici 0) t) +
            (∫ r in Set.Icc 0 t, C (derivWithin u (Set.Ici 0) (t - r))
              ∂(ENNReal.ofReal γ₂ • Measure.dirac (0 : ℝ) +
                volume.withDensity (fun r ↦ ENNReal.ofReal (γ₁ + k r)))) +
            A (u t) = f t) ∧
      IsDerivativeMemorySol (B + γ₂ • C) C (A + γ₁ • C) k (fun t ↦ f t + γ₁ • C u₀) u₀ u ∧
      ¬ IsDerivativeMemorySol (B + γ₁ • C) C (A + γ₂ • C) k
        (fun t ↦ f t + γ₂ • C u₀) u₀ u ∧
      ¬ IsDerivativeMemorySolOn (B + γ₁ • C) C (A + γ₂ • C) k
        (fun t ↦ f t + γ₂ • C u₀) u₀ 1 u := by
  intro A B C γ₁ γ₂ k f u₀ u
  have hA : IsCoerciveSelfAdjoint A 1 := isCoerciveSelfAdjoint_id
  have hB : IsCoerciveSelfAdjoint B 1 := isCoerciveSelfAdjoint_id
  have hC : IsCoerciveSelfAdjoint C 1 := isCoerciveSelfAdjoint_id
  have hγ₁ : 0 < γ₁ := by norm_num
  have hγ₂ : 0 < γ₂ := by norm_num
  have hk : MeasureTheory.IsPositiveTypeKernel k := MeasureTheory.isPositiveTypeKernel_zero
  have hk_nn : ∀ r > 0, 0 ≤ γ₁ + k r := fun _ _ ↦ by dsimp [γ₁, k]; norm_num
  let u' : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * Real.exp (-(3 / 2 : ℝ) * t)
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (u' t) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -(3 / 2 : ℝ) * s) (-(3 / 2 : ℝ)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(3 / 2 : ℝ))
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(3 / 2 : ℝ) * s))
        (Real.exp (-(3 / 2 : ℝ) * t) * (-(3 / 2 : ℝ))) t := hlin.exp
    have hcomb := (hexp.const_mul (1 / 3 : ℝ)).const_add (2 / 3 : ℝ)
    convert hcomb using 1
    dsimp only [u']
    ring
  have hu_diff : DifferentiableOn ℝ u (Set.Ici 0) :=
    fun t _ ↦ (hu_deriv t).differentiableAt.differentiableWithinAt
  have hu'_cont : ContinuousOn (derivWithin u (Set.Ici 0)) (Set.Ici 0) :=
    ((by fun_prop : Continuous u').continuousOn).congr
      (fun t ht ↦ derivWithin_Ici_of_hasDerivAt hu_deriv t ht)
  have hu0 : u 0 = u₀ := by simp [u, u₀]; norm_num
  have hsol_repaired :
      IsDerivativeMemorySol (B + γ₂ • C) C (A + γ₁ • C) k (fun t ↦ f t + γ₁ • C u₀) u₀ u := by
    rw [isDerivativeMemorySol_iff]
    refine ⟨hu_diff, hu'_cont, hu0, fun t ht ↦ ?_⟩
    rw [derivWithin_Ici_of_hasDerivAt hu_deriv t ht.le]
    have h_int : (∫ s in (0 : ℝ)..t, k (t - s) • C (derivWithin u (Set.Ici 0) s)) = 0 := by
      simp [k]
    rw [h_int]
    simp only [A, B, C, γ₁, γ₂, f, u₀, add_apply, smul_apply, one_apply_eq_self, smul_eq_mul,
      add_zero, u, u']
    ring
  have hsol_meas :=
    (isDerivativeMemorySol_localShift_measure_iff hγ₂.le
      (fun T hT ↦ (hk.isPositiveTypeKernelOn hT).integrableOn) hk_nn).mp hsol_repaired
  have hnot_on :
      ¬ IsDerivativeMemorySolOn (B + γ₁ • C) C (A + γ₂ • C) k
        (fun t ↦ f t + γ₂ • C u₀) u₀ 1 u := by
    intro hbad
    rw [isDerivativeMemorySolOn_iff] at hbad
    have heq1 := hbad.2.2.2 1 ⟨zero_lt_one, le_rfl⟩
    rw [derivWithin_Icc_of_hasDerivAt zero_lt_one hu_deriv 1 ⟨zero_le_one, le_rfl⟩] at heq1
    have h_int : (∫ s in (0 : ℝ)..1, k (1 - s) • C (derivWithin u (Set.Icc 0 1) s)) = 0 := by
      simp [k]
    rw [h_int] at heq1
    simp only [A, B, C, γ₁, γ₂, f, u₀, add_apply, smul_apply, one_apply_eq_self, smul_eq_mul,
      add_zero, zero_add, mul_one, u, u'] at heq1
    have hexp_eq : Real.exp (-(3 / 2 : ℝ)) = 2 / 5 := by linarith
    have hexp_pos_eq : Real.exp (3 / 2 : ℝ) = 5 / 2 := by
      rw [Real.exp_neg] at hexp_eq
      field_simp at hexp_eq ⊢
      linarith
    linarith [exp_three_halves_gt_five_halves]
  have hnot_half :
      ¬ IsDerivativeMemorySol (B + γ₁ • C) C (A + γ₂ • C) k
        (fun t ↦ f t + γ₂ • C u₀) u₀ u :=
    fun hbad ↦ hnot_on (hbad.isDerivativeMemorySolOn zero_lt_one)
  exact ⟨hA, hB, hC, hγ₁, hγ₂, hk, hk_nn, hsol_meas, hsol_repaired, hnot_half, hnot_on⟩

/-- Existential counterexample on `ℝ` for the swapped local-shift transition. -/
theorem exists_counterexample_localShift_swapped_coeffs :
    ∃ (A B C : ℝ →L[ℝ] ℝ) (νA νB νC γ₁ γ₂ : ℝ) (k f : ℝ → ℝ) (u₀ : ℝ) (u : ℝ → ℝ),
      IsCoerciveSelfAdjoint A νA ∧ IsCoerciveSelfAdjoint B νB ∧ IsCoerciveSelfAdjoint C νC ∧
        0 < γ₁ ∧ 0 < γ₂ ∧ MeasureTheory.IsPositiveTypeKernel k ∧ (∀ r > 0, 0 ≤ γ₁ + k r) ∧
        (DifferentiableOn ℝ u (Set.Ici 0) ∧ ContinuousOn (derivWithin u (Set.Ici 0)) (Set.Ici 0) ∧
          u 0 = u₀ ∧ ∀ t > 0,
            B (derivWithin u (Set.Ici 0) t) +
              (∫ r in Set.Icc 0 t, C (derivWithin u (Set.Ici 0) (t - r))
                ∂(ENNReal.ofReal γ₂ • Measure.dirac (0 : ℝ) +
                  volume.withDensity (fun r ↦ ENNReal.ofReal (γ₁ + k r)))) +
              A (u t) = f t) ∧
        IsDerivativeMemorySol (B + γ₂ • C) C (A + γ₁ • C) k (fun t ↦ f t + γ₁ • C u₀) u₀ u ∧
        ¬ IsDerivativeMemorySol (B + γ₁ • C) C (A + γ₂ • C) k
          (fun t ↦ f t + γ₂ • C u₀) u₀ u ∧
        ¬ IsDerivativeMemorySolOn (B + γ₁ • C) C (A + γ₂ • C) k
          (fun t ↦ f t + γ₂ • C u₀) u₀ 1 u :=
  ⟨1, 1, 1, 1, 1, 1, 2, 1, fun _ ↦ 0, fun _ ↦ 0, 1,
    fun t ↦ 2 / 3 + (1 / 3) * Real.exp (-(3 / 2 : ℝ) * t),
    localShiftSwapped_witness_valid_and_refutes⟩

/-- The literal swapped-coefficient shift claim fails for general finite-dimensional real Hilbert
spaces `H`. -/
theorem not_forall_finDim_localShift_swapped_coeffs :
    ¬ (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [FiniteDimensional ℝ H] (A B C : H →L[ℝ] H) (νA νB νC γ₁ γ₂ : ℝ)
        (k : ℝ → ℝ) (f : ℝ → H) (u₀ : H) (u : ℝ → H),
        IsCoerciveSelfAdjoint A νA → IsCoerciveSelfAdjoint B νB → IsCoerciveSelfAdjoint C νC →
        0 < γ₁ → 0 < γ₂ → MeasureTheory.IsPositiveTypeKernel k → (∀ r > 0, 0 ≤ γ₁ + k r) →
        (DifferentiableOn ℝ u (Set.Ici 0) ∧ ContinuousOn (derivWithin u (Set.Ici 0)) (Set.Ici 0) ∧
          u 0 = u₀ ∧ ∀ t > 0,
            B (derivWithin u (Set.Ici 0) t) +
              (∫ r in Set.Icc 0 t, C (derivWithin u (Set.Ici 0) (t - r))
                ∂(ENNReal.ofReal γ₂ • Measure.dirac (0 : ℝ) +
                  volume.withDensity (fun r ↦ ENNReal.ofReal (γ₁ + k r)))) +
              A (u t) = f t) →
        IsDerivativeMemorySol (B + γ₁ • C) C (A + γ₂ • C) k
          (fun t ↦ f t + γ₂ • C u₀) u₀ u) := by
  intro hall
  rcases exists_counterexample_localShift_swapped_coeffs with
    ⟨A, B, C, νA, νB, νC, γ₁, γ₂, k, f, u₀, u,
      hA, hB, hC, hγ₁, hγ₂, hk, hk_nn, hmeas, _, hnot, _⟩
  exact hnot (hall ℝ A B C νA νB νC γ₁ γ₂ k f u₀ u hA hB hC hγ₁ hγ₂ hk hk_nn hmeas)

/-- Companion counterexample for a positive exponential-sum kernel (`m = 1`, `a = b = 1`): the
swapped shift `(B + γ₁ C, A + γ₂ C, f + γ₂ C u₀)` fails for the smooth solution `u(t) = exp (-t)`
while the repaired shift `(B + γ₂ C, A + γ₁ C, f + γ₁ C u₀)` holds. -/
theorem exists_counterexample_generalizedExpSum_swapped_coeffs :
    ∃ (A B C : ℝ →L[ℝ] ℝ) (νA νB νC γ₁ γ₂ : ℝ) (m : ℕ) (a b : Fin m → ℝ)
      (f : ℝ → ℝ) (u₀ : ℝ) (u : ℝ → ℝ),
      IsCoerciveSelfAdjoint A νA ∧ IsCoerciveSelfAdjoint B νB ∧ IsCoerciveSelfAdjoint C νC ∧
        0 < γ₁ ∧ 0 < γ₂ ∧ (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧
        (DifferentiableOn ℝ u (Set.Ici 0) ∧ ContinuousOn (derivWithin u (Set.Ici 0)) (Set.Ici 0) ∧
          u 0 = u₀ ∧ ∀ t > 0, B (derivWithin u (Set.Ici 0) t) +
            γ₂ • C (derivWithin u (Set.Ici 0) t) + (∫ s in (0 : ℝ)..t,
              (γ₁ + expSumKernel m a b (t - s)) • C (derivWithin u (Set.Ici 0) s)) +
            A (u t) = f t) ∧
        IsDerivativeMemorySol (B + γ₂ • C) C (A + γ₁ • C) (expSumKernel m a b)
          (fun t ↦ f t + γ₁ • C u₀) u₀ u ∧
        ¬ IsDerivativeMemorySol (B + γ₁ • C) C (A + γ₂ • C) (expSumKernel m a b)
          (fun t ↦ f t + γ₂ • C u₀) u₀ u := by
  let A : ℝ →L[ℝ] ℝ := 1
  let B : ℝ →L[ℝ] ℝ := 1
  let C : ℝ →L[ℝ] ℝ := 1
  let γ₁ : ℝ := 2
  let γ₂ : ℝ := 1
  let a : Fin 1 → ℝ := fun _ ↦ 1
  let b : Fin 1 → ℝ := fun _ ↦ 1
  let u₀ : ℝ := 1
  let u : ℝ → ℝ := fun t ↦ Real.exp (-t)
  let f : ℝ → ℝ := fun t ↦ (1 - t) * Real.exp (-t) - 2
  let u' : ℝ → ℝ := fun t ↦ -Real.exp (-t)
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (u' t) t := fun t ↦ by
    have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id t).neg
    simpa [u, u', mul_neg_one] using hneg.exp
  have hu_diff : DifferentiableOn ℝ u (Set.Ici 0) :=
    fun t _ ↦ (hu_deriv t).differentiableAt.differentiableWithinAt
  have hu'_cont : ContinuousOn (derivWithin u (Set.Ici 0)) (Set.Ici 0) :=
    ((by fun_prop : Continuous u').continuousOn).congr
      (fun t ht ↦ derivWithin_Ici_of_hasDerivAt hu_deriv t ht)
  have hconv : ∀ t ≥ (0 : ℝ),
      (∫ s in (0 : ℝ)..t, expSumKernel 1 a b (t - s) • C (derivWithin u (Set.Ici 0) s)) =
        -t * Real.exp (-t) := fun t _ ↦ by
    have hcongr : (∫ s in (0 : ℝ)..t,
          expSumKernel 1 a b (t - s) • C (derivWithin u (Set.Ici 0) s)) =
        ∫ s in (0 : ℝ)..t, (-Real.exp (-t) : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs0 : 0 ≤ s := by
        rcases Set.mem_uIcc.mp hs with h1 | h1 <;> linarith
      rw [derivWithin_Ici_of_hasDerivAt hu_deriv s hs0, expSumKernel_apply, Fin.sum_univ_one]
      simp only [a, b, C, one_apply_eq_self, smul_eq_mul, u']
      rw [one_mul, neg_one_mul, mul_neg, ← Real.exp_add]
      have harg : -(t - s) + -s = -t := by ring
      rw [harg]
    rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  have hsol_repaired :
      IsDerivativeMemorySol (B + γ₂ • C) C (A + γ₁ • C) (expSumKernel 1 a b)
        (fun t ↦ f t + γ₁ • C u₀) u₀ u := by
    rw [isDerivativeMemorySol_iff]
    refine ⟨hu_diff, hu'_cont, by simp [u, u₀], fun t ht ↦ ?_⟩
    rw [derivWithin_Ici_of_hasDerivAt hu_deriv t ht.le, hconv t ht.le]
    simp only [A, B, C, γ₁, γ₂, f, u₀, u, u', add_apply, smul_apply, one_apply_eq_self,
      smul_eq_mul]
    ring
  have hsol_gen :=
    (generalizedExpSumSol_iff_shifted B C A 1 a b γ₁ γ₂ f u₀ u).mpr hsol_repaired
  have hnot_bad :
      ¬ IsDerivativeMemorySol (B + γ₁ • C) C (A + γ₂ • C) (expSumKernel 1 a b)
        (fun t ↦ f t + γ₂ • C u₀) u₀ u := by
    intro hbad
    rw [isDerivativeMemorySol_iff] at hbad
    have heq1 := hbad.2.2.2 1 zero_lt_one
    rw [derivWithin_Ici_of_hasDerivAt hu_deriv 1 zero_le_one, hconv 1 zero_le_one] at heq1
    simp only [A, B, C, γ₁, γ₂, f, u₀, u, u', add_apply, smul_apply, one_apply_eq_self,
      smul_eq_mul] at heq1
    have hexp_eq : Real.exp (-1 : ℝ) = 1 / 2 := by linarith
    have hexp1 : Real.exp (1 : ℝ) = 2 := by
      rw [Real.exp_neg] at hexp_eq
      rw [← inv_inv (Real.exp 1), hexp_eq]
      norm_num
    have hsum1 := Real.sum_le_exp_of_nonneg zero_le_one 3
    have hval1 : (∑ i ∈ Finset.range 3, (1 : ℝ) ^ i / (i.factorial : ℝ)) = 5 / 2 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num [Nat.factorial]
    linarith
  exact ⟨A, B, C, 1, 1, 1, γ₁, γ₂, 1, a, b, f, u₀, u,
    isCoerciveSelfAdjoint_id, isCoerciveSelfAdjoint_id, isCoerciveSelfAdjoint_id,
    by norm_num, by norm_num, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one,
    hsol_gen, hsol_repaired, hnot_bad⟩

end SwappedShiftCounterexample

/-! ### 2. Missing Exponent in the Vector Energy Stability Estimate -/

section VectorEnergyCounterexample

/-- Explicit counterexample on `ℝ` (`A = B = C = 1`, `m = 1`, `a = b = 1`, `u₀ = 0`,
`v(t) = 10 * t`, `v₀(t) = 10 * (1 - exp (-t))`, `f(t) = 10 * (2 + t - exp (-t))`) satisfying
all local-system and vector-Cauchy predicates and the repaired squared energy bound at `t = 1`,
while refuting the un-squared energy inequality `‖V(1)‖_𝐀^2 ≤ ‖V₀‖_𝐀^2 + (1 / 2) ∫_0^1 ‖f‖_{B⁻¹}`.
-/
theorem vectorEnergyUnsquared_witness_valid_and_refutes :
    let A : ℝ →L[ℝ] ℝ := 1
    let B : ℝ →L[ℝ] ℝ := 1
    let C : ℝ →L[ℝ] ℝ := 1
    let a : Fin 1 → ℝ := fun _ ↦ 1
    let b : Fin 1 → ℝ := fun _ ↦ 1
    let u₀ : ℝ := 0
    let v : ℝ → ℝ := fun t ↦ 10 * t
    let vAux : Fin 1 → ℝ → ℝ := fun _ t ↦ 10 * (1 - Real.exp (-t))
    let V : ℝ → DirectSumSpace ℝ 1 := fun t ↦ blockVec 1 (v t) (fun i ↦ vAux i t)
    let f : ℝ → ℝ := fun t ↦ 10 * (2 + t - Real.exp (-t))
    IsCoerciveSelfAdjoint A 1 ∧ IsCoerciveSelfAdjoint B 1 ∧ IsCoerciveSelfAdjoint C 1 ∧
      (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧
      IsLocalAuxSystem B C A 1 a b f u₀ v vAux ∧
      IsLocalTransformedSystem B C A 1 a b f u₀ v vAux ∧
      IsVectorCauchySol B C A 1 a b f u₀ V ∧
      IsVectorCauchySolOn B C A 1 a b f u₀ 1 V ∧
      IsDerivativeMemorySol B C A (expSumKernel 1 a b) f u₀ v ∧
      ((blockOpA A C 1 a).deformedNorm (V 1) ^ 2 ≤
        (blockOpA A C 1 a).deformedNorm (blockVec 1 u₀ 0) ^ 2 +
          (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, (Ring.inverse B).deformedNorm (f s) ^ 2) ∧
      ¬ ((blockOpA A C 1 a).deformedNorm (V 1) ^ 2 ≤
        (blockOpA A C 1 a).deformedNorm (blockVec 1 u₀ 0) ^ 2 +
          (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, (Ring.inverse B).deformedNorm (f s)) := by
  intro A B C a b u₀ v vAux V f
  have hA : IsCoerciveSelfAdjoint A 1 := isCoerciveSelfAdjoint_id
  have hB : IsCoerciveSelfAdjoint B 1 := isCoerciveSelfAdjoint_id
  have hC : IsCoerciveSelfAdjoint C 1 := isCoerciveSelfAdjoint_id
  have ha : ∀ i : Fin 1, 0 < a i := fun _ ↦ zero_lt_one
  have hb : ∀ i : Fin 1, 0 < b i := fun _ ↦ zero_lt_one
  let v' : ℝ → ℝ := fun _ ↦ 10
  let vAux' : ℝ → ℝ := fun t ↦ 10 * Real.exp (-t)
  have hv_deriv : ∀ t : ℝ, HasDerivAt v (v' t) t := fun t ↦ by
    simpa [v, v'] using (hasDerivAt_id t).const_mul (10 : ℝ)
  have hvAux_deriv : ∀ t : ℝ, HasDerivAt (vAux 0) (vAux' t) t := fun t ↦ by
    have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id t).neg
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa [mul_neg_one] using hneg.exp
    have hsub := ((hasDerivAt_const t (1 : ℝ)).sub hexp).const_mul (10 : ℝ)
    convert hsub using 1
    dsimp only [vAux']
    ring
  have hv_diff : DifferentiableOn ℝ v (Set.Ici 0) :=
    fun t _ ↦ (hv_deriv t).differentiableAt.differentiableWithinAt
  have hv'_cont : ContinuousOn (derivWithin v (Set.Ici 0)) (Set.Ici 0) :=
    ((by fun_prop : Continuous v').continuousOn).congr
      (fun t ht ↦ derivWithin_Ici_of_hasDerivAt hv_deriv t ht)
  have hvAux_diff : ∀ i : Fin 1, DifferentiableOn ℝ (vAux i) (Set.Ici 0) := fun i t _ ↦ by
    fin_cases i
    exact (hvAux_deriv t).differentiableAt.differentiableWithinAt
  have hvAux'_cont : ∀ i : Fin 1, ContinuousOn (derivWithin (vAux i) (Set.Ici 0)) (Set.Ici 0) :=
    fun i ↦ by
      fin_cases i
      exact ((by fun_prop : Continuous vAux').continuousOn).congr
        (fun t ht ↦ derivWithin_Ici_of_hasDerivAt hvAux_deriv t ht)
  have haux_sys : IsLocalAuxSystem B C A 1 a b f u₀ v vAux := by
    rw [isLocalAuxSystem_iff]
    refine ⟨hv_diff, hv'_cont, hvAux_diff, hvAux'_cont, by simp [v, u₀], fun i ↦ by simp [vAux],
      fun t ht ↦ ?_, fun i t ht ↦ ?_⟩
    · rw [derivWithin_Ici_of_hasDerivAt hv_deriv t ht.le, Fin.sum_univ_one]
      simp only [A, B, C, a, one_apply_eq_self, smul_eq_mul, one_mul, v', vAux, v, f]
      ring
    · fin_cases i
      rw [derivWithin_Ici_of_hasDerivAt hvAux_deriv t ht.le,
        derivWithin_Ici_of_hasDerivAt hv_deriv t ht.le]
      simp only [b, smul_eq_mul, one_mul, vAux', vAux, v']
      ring
  have htrans_sys : IsLocalTransformedSystem B C A 1 a b f u₀ v vAux :=
    (isLocalAuxSystem_iff_isLocalTransformedSystem (fun i ↦ (hb i).ne')).mp haux_sys
  have hvec_sys : IsVectorCauchySol B C A 1 a b f u₀ V :=
    htrans_sys.isVectorCauchySol (fun i ↦ (hb i).ne')
  have hvec_on : IsVectorCauchySolOn B C A 1 a b f u₀ 1 V :=
    hvec_sys.isVectorCauchySolOn zero_lt_one
  have hmem_sol : IsDerivativeMemorySol B C A (expSumKernel 1 a b) f u₀ v :=
    haux_sys.isDerivativeMemorySol
  have hrep : (blockOpA A C 1 a).deformedNorm (V 1) ^ 2 ≤
      (blockOpA A C 1 a).deformedNorm (blockVec 1 u₀ 0) ^ 2 +
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, (Ring.inverse B).deformedNorm (f s) ^ 2 := by
    have hV0 : (blockOpA A C 1 a).deformedNorm (blockVec 1 u₀ 0) ^ 2 = A.deformedNorm u₀ ^ 2 := by
      rw [blockOpA_deformedNorm_sq_eq hA.nonneg hC.nonneg (fun i ↦ (ha i).le)]
      simp
    rw [hV0]
    exact vectorCauchySolOn_energy_le hA hB hC ha hb hvec_on ⟨zero_lt_one, le_rfl⟩
  have hnot : ¬ ((blockOpA A C 1 a).deformedNorm (V 1) ^ 2 ≤
      (blockOpA A C 1 a).deformedNorm (blockVec 1 u₀ 0) ^ 2 +
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, (Ring.inverse B).deformedNorm (f s)) := by
    intro hbad
    have hlhs : 100 ≤ (blockOpA A C 1 a).deformedNorm (V 1) ^ 2 := by
      dsimp only [V]
      rw [blockOpA_deformedNorm_sq_eq hA.nonneg hC.nonneg (fun i ↦ (ha i).le)]
      simp only [A, C, a, ContinuousLinearMap.deformedNorm_one, Real.norm_eq_abs, sq_abs,
        Fin.sum_univ_one, one_mul, v]
      nlinarith [sq_nonneg (vAux 0 1)]
    have h0_eq : (blockOpA A C 1 a).deformedNorm (blockVec 1 u₀ 0) ^ 2 = 0 := by
      simp [u₀]
    have hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1, (Ring.inverse B).deformedNorm (f s) ≤ 30 := fun s hs ↦ by
      rw [show B = (1 : ℝ →L[ℝ] ℝ) from rfl, real_ringInverse_one_deformedNorm]
      have hexp_pos : 0 < Real.exp (-s) := Real.exp_pos (-s)
      have hexp_le : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
      have hf_nonneg : 0 ≤ f s := by dsimp only [f]; linarith [hs.1]
      have hf_le : f s ≤ 30 := by dsimp only [f]; linarith [hs.2]
      rw [abs_of_nonneg hf_nonneg]
      exact hf_le
    have hint_f : IntervalIntegrable (fun s ↦ (Ring.inverse B).deformedNorm (f s)) volume 0 1 := by
      have heq_f : (fun s ↦ (Ring.inverse B).deformedNorm (f s)) = fun s ↦ |f s| :=
        funext fun s ↦ real_ringInverse_one_deformedNorm (f s)
      rw [heq_f]
      exact (by fun_prop : Continuous fun s ↦ |f s|).intervalIntegrable 0 1
    have hint_le : (∫ s in (0 : ℝ)..1, (Ring.inverse B).deformedNorm (f s)) ≤ 30 := by
      calc (∫ s in (0 : ℝ)..1, (Ring.inverse B).deformedNorm (f s))
          ≤ ∫ _ in (0 : ℝ)..1, (30 : ℝ) :=
            intervalIntegral.integral_mono_on zero_le_one hint_f intervalIntegrable_const hbound
        _ = 30 := by simp
    linarith
  exact ⟨hA, hB, hC, ha, hb, haux_sys, htrans_sys, hvec_sys, hvec_on, hmem_sol, hrep, hnot⟩

/-- Existential counterexample on `ℝ` for the missing square in the vector energy bound. -/
theorem exists_counterexample_vectorEnergy_missing_sq :
    ∃ (A B C : ℝ →L[ℝ] ℝ) (νA νB νC : ℝ) (m : ℕ) (a b : Fin m → ℝ)
      (f : ℝ → ℝ) (u₀ : ℝ) (T t : ℝ) (V : ℝ → DirectSumSpace ℝ m),
      IsCoerciveSelfAdjoint A νA ∧ IsCoerciveSelfAdjoint B νB ∧ IsCoerciveSelfAdjoint C νC ∧
        (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧ t ∈ Set.Ioc 0 T ∧
        IsVectorCauchySol B C A m a b f u₀ V ∧
        IsVectorCauchySolOn B C A m a b f u₀ T V ∧
        ((blockOpA A C m a).deformedNorm (V t) ^ 2 ≤
          (blockOpA A C m a).deformedNorm (blockVec m u₀ 0) ^ 2 +
            (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (Ring.inverse B).deformedNorm (f s) ^ 2) ∧
        ¬ ((blockOpA A C m a).deformedNorm (V t) ^ 2 ≤
          (blockOpA A C m a).deformedNorm (blockVec m u₀ 0) ^ 2 +
            (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (Ring.inverse B).deformedNorm (f s)) := by
  rcases vectorEnergyUnsquared_witness_valid_and_refutes with
    ⟨hA, hB, hC, ha, hb, _, _, hvec, hvecOn, _, hrep, hnot⟩
  exact ⟨1, 1, 1, 1, 1, 1, 1, fun _ ↦ 1, fun _ ↦ 1,
    fun t ↦ 10 * (2 + t - Real.exp (-t)), 0, 1, 1,
    fun t ↦ blockVec 1 (10 * t) (fun _ ↦ 10 * (1 - Real.exp (-t))),
    hA, hB, hC, ha, hb, ⟨zero_lt_one, le_rfl⟩, hvec, hvecOn, hrep, hnot⟩

/-- The literal un-squared vector energy estimate fails for general finite-dimensional real
Hilbert spaces `H`. -/
theorem not_forall_finDim_vectorEnergy_missing_sq :
    ¬ (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [FiniteDimensional ℝ H] (A B C : H →L[ℝ] H) (νA νB νC : ℝ) (m : ℕ)
        (a b : Fin m → ℝ) (f : ℝ → H) (u₀ : H) (T t : ℝ) (V : ℝ → DirectSumSpace H m),
        IsCoerciveSelfAdjoint A νA → IsCoerciveSelfAdjoint B νB → IsCoerciveSelfAdjoint C νC →
        (∀ i, 0 < a i) → (∀ i, 0 < b i) → t ∈ Set.Ioc 0 T →
        IsVectorCauchySolOn B C A m a b f u₀ T V →
        (blockOpA A C m a).deformedNorm (V t) ^ 2 ≤
          (blockOpA A C m a).deformedNorm (blockVec m u₀ 0) ^ 2 +
            (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (Ring.inverse B).deformedNorm (f s)) := by
  intro hall
  rcases exists_counterexample_vectorEnergy_missing_sq with
    ⟨A, B, C, νA, νB, νC, m, a, b, f, u₀, T, t, V,
      hA, hB, hC, ha, hb, ht, _, hvecOn, _, hnot⟩
  exact hnot (hall ℝ A B C νA νB νC m a b f u₀ T t V hA hB hC ha hb ht hvecOn)

end VectorEnergyCounterexample

/-! ### 3. Unweighted Initial Norm and Forcing Index Discrepancies in Two-Level Schemes -/

section TwoLevelSchemeCounterexamples

/-- Explicit counterexample on `ℝ` (`A = 10 • 1`, `B = C = 1`, `m = 1`, `a = b = 1`, `σ = 1`,
`τ = 1 / 100`, `u₀ = 1`, `fσ = 0`) where `decoupledComponentSol` solves `IsComponentTwoLevelScheme`
with `y 1 = 1020 / 1121` and `yAux 0 1 = -100 / 1121`, satisfies the repaired `A`-weighted
stability estimate at `n = 0`, and refutes the unweighted initial-norm bound `‖u₀‖^2` even though
`fσ ≡ 0`. -/
theorem schemeUnweightedInit_witness_valid_and_refutes :
    let A : ℝ →L[ℝ] ℝ := (10 : ℝ) • 1
    let u₀ : ℝ := 1
    let y : ℕ → ℝ := fun n ↦
      (decoupledComponentSol 1 1 A 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 (1 / 100) 0 u₀ n).1
    let yAux : Fin 1 → ℕ → ℝ := fun i n ↦
      (decoupledComponentSol 1 1 A 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 (1 / 100) 0 u₀ n).2 i
    IsCoerciveSelfAdjoint A 10 ∧ IsCoerciveSelfAdjoint (1 : ℝ →L[ℝ] ℝ) 1 ∧
      IsCoerciveSelfAdjoint (1 : ℝ →L[ℝ] ℝ) 1 ∧
      (∀ i : Fin 1, 0 < (fun _ : Fin 1 ↦ (1 : ℝ)) i) ∧
      (∀ i : Fin 1, 0 < (fun _ : Fin 1 ↦ (1 : ℝ)) i) ∧
      (1 / 2 : ℝ) ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 / 100 ∧
      IsComponentTwoLevelScheme 1 1 A 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 (1 / 100) 0 u₀ y yAux ∧
      y 1 = 1020 / 1121 ∧ yAux 0 1 = -100 / 1121 ∧
      (A.deformedNorm (y 1) ^ 2 +
          ∑ i : Fin 1, (1 : ℝ) * (1 : ℝ →L[ℝ] ℝ).deformedNorm (yAux i 1) ^ 2 ≤
        A.deformedNorm u₀ ^ 2 +
          (1 / 2 : ℝ) *
            ∑ k ∈ Finset.range 1, (1 / 100 : ℝ) * (Ring.inverse (1 : ℝ →L[ℝ] ℝ)).deformedNorm
              ((0 : ℕ → ℝ) k) ^ 2) ∧
      ¬ (A.deformedNorm (y 1) ^ 2 +
          ∑ i : Fin 1, (1 : ℝ) * (1 : ℝ →L[ℝ] ℝ).deformedNorm (yAux i 1) ^ 2 ≤
        ‖u₀‖ ^ 2 +
          (1 / 2 : ℝ) *
            ∑ _ ∈ Finset.range 1, (1 / 100 : ℝ) * (Ring.inverse (1 : ℝ →L[ℝ] ℝ)).deformedNorm
              ((0 : ℕ → ℝ) 0) ^ 2) := by
  intro A u₀ y yAux
  have hA : IsCoerciveSelfAdjoint A 10 := isCoerciveSelfAdjoint_smul_id (by norm_num)
  obtain ⟨hB, hC, ha, hb, hσ_ge, hσ_le, hτ, hsch0⟩ :=
    finOne_unit_scheme_hyp hA (by norm_num : (0 : ℝ) < 1 / 100) 0 u₀
  have hsch : IsComponentTwoLevelScheme 1 1 A 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 (1 / 100) 0 u₀ y yAux :=
    hsch0
  have hsch' := (isComponentTwoLevelScheme_iff).mp hsch
  rcases hsch' with ⟨hy0, hyAux0, hmain, haux⟩
  have hm0 := hmain 0
  have ha0 := haux 0 0
  simp only [A, u₀, Fin.sum_univ_one, div_one, one_smul, add_apply, smul_apply, one_apply_eq_self,
    sigmaWeight_one, smul_eq_mul, hy0, hyAux0 0, sub_zero, zero_add, Pi.zero_apply] at hm0 ha0
  have hy1 : y 1 = 1020 / 1121 := by linarith
  have hyAux1 : yAux 0 1 = -100 / 1121 := by linarith
  have hrep : A.deformedNorm (y 1) ^ 2 +
        ∑ i : Fin 1, (1 : ℝ) * (1 : ℝ →L[ℝ] ℝ).deformedNorm (yAux i 1) ^ 2 ≤
      A.deformedNorm u₀ ^ 2 +
        (1 / 2 : ℝ) *
          ∑ k ∈ Finset.range 1, (1 / 100 : ℝ) * (Ring.inverse (1 : ℝ →L[ℝ] ℝ)).deformedNorm
            ((0 : ℕ → ℝ) k) ^ 2 :=
    deformedNorm_sq_add_sum_le_of_isComponentTwoLevelScheme hsch hσ_ge hτ hA hB hC ha hb 0
  have hnot : ¬ (A.deformedNorm (y 1) ^ 2 +
        ∑ i : Fin 1, (1 : ℝ) * (1 : ℝ →L[ℝ] ℝ).deformedNorm (yAux i 1) ^ 2 ≤
      ‖u₀‖ ^ 2 +
        (1 / 2 : ℝ) *
          ∑ _ ∈ Finset.range 1, (1 / 100 : ℝ) * (Ring.inverse (1 : ℝ →L[ℝ] ℝ)).deformedNorm
            ((0 : ℕ → ℝ) 0) ^ 2) := by
    intro hbad
    have hA_val : A.deformedNorm (y 1) ^ 2 = 10 * (1020 / 1121 : ℝ) ^ 2 := by
      rw [show A = (10 : ℝ) • (1 : ℝ →L[ℝ] ℝ) from rfl,
        real_smul_one_deformedNorm_sq (by norm_num), hy1]
    have hC_nn : 0 ≤ ∑ i : Fin 1, (1 : ℝ) * (1 : ℝ →L[ℝ] ℝ).deformedNorm (yAux i 1) ^ 2 := by
      simp only [Fin.sum_univ_one, one_mul]
      exact sq_nonneg _
    have hrhs : ‖u₀‖ ^ 2 +
        (1 / 2 : ℝ) *
          ∑ _ ∈ Finset.range 1, (1 / 100 : ℝ) * (Ring.inverse (1 : ℝ →L[ℝ] ℝ)).deformedNorm
            ((0 : ℕ → ℝ) 0) ^ 2 = 1 := by
      simp [u₀]
    rw [hA_val, hrhs] at hbad
    linarith [hC_nn, show (1 : ℝ) < 10 * (1020 / 1121 : ℝ) ^ 2 by norm_num]
  exact ⟨hA, hB, hC, ha, hb, hσ_ge, hσ_le, hτ, hsch, hy1, hyAux1, hrep, hnot⟩

/-- Existential counterexample on `ℝ` for the unweighted initial norm in the componentwise
stability bound, even with zero forcing `fσ = 0`. -/
theorem exists_counterexample_scheme_unweighted_init :
    ∃ (A B C : ℝ →L[ℝ] ℝ) (νA νB νC : ℝ) (m : ℕ) (a b : Fin m → ℝ) (σ τ : ℝ)
      (fσ : ℕ → ℝ) (u₀ : ℝ) (y : ℕ → ℝ) (yAux : Fin m → ℕ → ℝ) (n : ℕ),
      IsCoerciveSelfAdjoint A νA ∧ IsCoerciveSelfAdjoint B νB ∧ IsCoerciveSelfAdjoint C νC ∧
        (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧ (1 / 2 : ℝ) ≤ σ ∧ σ ≤ 1 ∧ 0 < τ ∧
        fσ = 0 ∧ IsComponentTwoLevelScheme B C A m a b σ τ fσ u₀ y yAux ∧
        (A.deformedNorm (y (n + 1)) ^ 2 + ∑ i : Fin m, a i * C.deformedNorm (yAux i (n + 1)) ^ 2 ≤
          A.deformedNorm u₀ ^ 2 +
            (1 / 2 : ℝ) *
              ∑ k ∈ Finset.range (n + 1), τ * (Ring.inverse B).deformedNorm (fσ k) ^ 2) ∧
        ¬ (A.deformedNorm (y (n + 1)) ^ 2 +
            ∑ i : Fin m, a i * C.deformedNorm (yAux i (n + 1)) ^ 2 ≤
          ‖u₀‖ ^ 2 +
            (1 / 2 : ℝ) *
              ∑ _ ∈ Finset.range (n + 1), τ * (Ring.inverse B).deformedNorm (fσ n) ^ 2) := by
  rcases schemeUnweightedInit_witness_valid_and_refutes with
    ⟨hA, hB, hC, ha, hb, hσ_ge, hσ_le, hτ, hsch, _, _, hrep, hnot⟩
  exact ⟨(10 : ℝ) • 1, 1, 1, 10, 1, 1, 1, fun _ ↦ 1, fun _ ↦ 1, 1, 1 / 100, 0, 1,
    fun n ↦ (decoupledComponentSol 1 1 ((10 : ℝ) • 1) 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 (1 / 100)
      0 1 n).1,
    fun i n ↦ (decoupledComponentSol 1 1 ((10 : ℝ) • 1) 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 (1 / 100)
      0 1 n).2 i,
    0, hA, hB, hC, ha, hb, hσ_ge, hσ_le, hτ, rfl, hsch, hrep, hnot⟩

/-- The literal unweighted-initial-data discrete stability inequality fails for general
finite-dimensional real Hilbert spaces `H`. -/
theorem not_forall_finDim_scheme_unweighted_init :
    ¬ (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [FiniteDimensional ℝ H] (A B C : H →L[ℝ] H) (νA νB νC : ℝ) (m : ℕ)
        (a b : Fin m → ℝ) (σ τ : ℝ) (fσ : ℕ → H) (u₀ : H) (y : ℕ → H) (yAux : Fin m → ℕ → H)
        (n : ℕ),
        IsCoerciveSelfAdjoint A νA → IsCoerciveSelfAdjoint B νB → IsCoerciveSelfAdjoint C νC →
        (∀ i, 0 < a i) → (∀ i, 0 < b i) → (1 / 2 : ℝ) ≤ σ → σ ≤ 1 → 0 < τ →
        IsComponentTwoLevelScheme B C A m a b σ τ fσ u₀ y yAux →
        A.deformedNorm (y (n + 1)) ^ 2 + ∑ i : Fin m, a i * C.deformedNorm (yAux i (n + 1)) ^ 2 ≤
          ‖u₀‖ ^ 2 +
            (1 / 2 : ℝ) *
              ∑ _ ∈ Finset.range (n + 1), τ * (Ring.inverse B).deformedNorm (fσ n) ^ 2) := by
  intro hall
  rcases exists_counterexample_scheme_unweighted_init with
    ⟨A, B, C, νA, νB, νC, m, a, b, σ, τ, fσ, u₀, y, yAux, n,
      hA, hB, hC, ha, hb, hσ_ge, hσ_le, hτ, _, hsch, _, hnot⟩
  exact hnot (hall ℝ A B C νA νB νC m a b σ τ fσ u₀ y yAux n hA hB hC ha hb hσ_ge hσ_le hτ hsch)

/-- Explicit counterexample on `ℝ` (`A = B = C = 1`, `m = 1`, `a = b = 1`, `σ = 1`, `τ = 1`,
`u₀ = 0`, `fσ 0 = 1`, `fσ k = 0` for `k ≥ 1`) isolating the misprinted summand index `fσ n`: at
`n = 1`, `y 2 = 1 / 5` and `yAux 0 2 = 0`, so the energy at step `2` is `1 / 25 > 0`, whereas
summing `‖fσ 1‖_{B⁻¹}^2` gives `0` even with `A.deformedNorm u₀ ^ 2`. -/
theorem schemeWrongIndex_witness_valid_and_refutes :
    let fσ : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
    let y : ℕ → ℝ := fun n ↦
      (decoupledComponentSol 1 1 1 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 1 fσ 0 n).1
    let yAux : Fin 1 → ℕ → ℝ := fun i n ↦
      (decoupledComponentSol 1 1 1 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 1 fσ 0 n).2 i
    IsCoerciveSelfAdjoint (1 : ℝ →L[ℝ] ℝ) 1 ∧ IsCoerciveSelfAdjoint (1 : ℝ →L[ℝ] ℝ) 1 ∧
      IsCoerciveSelfAdjoint (1 : ℝ →L[ℝ] ℝ) 1 ∧
      (∀ i : Fin 1, 0 < (fun _ : Fin 1 ↦ (1 : ℝ)) i) ∧
      (∀ i : Fin 1, 0 < (fun _ : Fin 1 ↦ (1 : ℝ)) i) ∧
      (1 / 2 : ℝ) ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 ∧
      IsComponentTwoLevelScheme 1 1 1 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 1 fσ 0 y yAux ∧
      y 1 = 2 / 5 ∧ yAux 0 1 = 1 / 5 ∧ y 2 = 1 / 5 ∧ yAux 0 2 = 0 ∧
      ((1 : ℝ →L[ℝ] ℝ).deformedNorm (y 2) ^ 2 +
          ∑ i : Fin 1, (1 : ℝ) * (1 : ℝ →L[ℝ] ℝ).deformedNorm (yAux i 2) ^ 2 ≤
        (1 : ℝ →L[ℝ] ℝ).deformedNorm 0 ^ 2 +
          (1 / 2 : ℝ) *
            ∑ k ∈ Finset.range 2,
              (1 : ℝ) * (Ring.inverse (1 : ℝ →L[ℝ] ℝ)).deformedNorm (fσ k) ^ 2) ∧
      ¬ ((1 : ℝ →L[ℝ] ℝ).deformedNorm (y 2) ^ 2 +
          ∑ i : Fin 1, (1 : ℝ) * (1 : ℝ →L[ℝ] ℝ).deformedNorm (yAux i 2) ^ 2 ≤
        (1 : ℝ →L[ℝ] ℝ).deformedNorm 0 ^ 2 +
          (1 / 2 : ℝ) *
            ∑ _ ∈ Finset.range 2,
              (1 : ℝ) * (Ring.inverse (1 : ℝ →L[ℝ] ℝ)).deformedNorm (fσ 1) ^ 2) := by
  intro fσ y yAux
  have hA : IsCoerciveSelfAdjoint (1 : ℝ →L[ℝ] ℝ) 1 := isCoerciveSelfAdjoint_id
  obtain ⟨hB, hC, ha, hb, hσ_ge, hσ_le, hτ, hsch0⟩ :=
    finOne_unit_scheme_hyp hA (by norm_num : (0 : ℝ) < 1) fσ 0
  have hsch :
      IsComponentTwoLevelScheme 1 1 1 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 1 fσ 0 y yAux := hsch0
  have hsch' := (isComponentTwoLevelScheme_iff).mp hsch
  rcases hsch' with ⟨hy0, hyAux0, hmain, haux⟩
  have hm0 := hmain 0
  have ha0 := haux 0 0
  simp only [fσ, Fin.sum_univ_one, div_one, one_smul, add_apply, one_apply_eq_self,
    sigmaWeight_one, smul_eq_mul, hy0, hyAux0 0, sub_zero, zero_add, ite_true] at hm0 ha0
  have hy1 : y 1 = 2 / 5 := by linarith
  have hyAux1 : yAux 0 1 = 1 / 5 := by linarith
  have hm1 := hmain 1
  have ha1 := haux 0 1
  simp only [fσ, Fin.sum_univ_one, div_one, one_smul, add_apply, one_apply_eq_self,
    sigmaWeight_one, smul_eq_mul, hy1, hyAux1, Nat.one_ne_zero, ite_false] at hm1 ha1
  have hy2 : y 2 = 1 / 5 := by linarith
  have hyAux2 : yAux 0 2 = 0 := by linarith
  have hrep : (1 : ℝ →L[ℝ] ℝ).deformedNorm (y 2) ^ 2 +
        ∑ i : Fin 1, (1 : ℝ) * (1 : ℝ →L[ℝ] ℝ).deformedNorm (yAux i 2) ^ 2 ≤
      (1 : ℝ →L[ℝ] ℝ).deformedNorm 0 ^ 2 +
        (1 / 2 : ℝ) *
          ∑ k ∈ Finset.range 2,
            (1 : ℝ) * (Ring.inverse (1 : ℝ →L[ℝ] ℝ)).deformedNorm (fσ k) ^ 2 :=
    deformedNorm_sq_add_sum_le_of_isComponentTwoLevelScheme hsch hσ_ge hτ hA hB hC ha hb 1
  have hnot : ¬ ((1 : ℝ →L[ℝ] ℝ).deformedNorm (y 2) ^ 2 +
        ∑ i : Fin 1, (1 : ℝ) * (1 : ℝ →L[ℝ] ℝ).deformedNorm (yAux i 2) ^ 2 ≤
      (1 : ℝ →L[ℝ] ℝ).deformedNorm 0 ^ 2 +
        (1 / 2 : ℝ) *
          ∑ _ ∈ Finset.range 2,
            (1 : ℝ) * (Ring.inverse (1 : ℝ →L[ℝ] ℝ)).deformedNorm (fσ 1) ^ 2) := by
    intro hbad
    have hlhs : (1 : ℝ →L[ℝ] ℝ).deformedNorm (y 2) ^ 2 +
        ∑ i : Fin 1, (1 : ℝ) * (1 : ℝ →L[ℝ] ℝ).deformedNorm (yAux i 2) ^ 2 = 1 / 25 := by
      simp only [Fin.sum_univ_one, real_one_deformedNorm_sq, hy2, hyAux2]
      norm_num
    have hrhs : (1 : ℝ →L[ℝ] ℝ).deformedNorm 0 ^ 2 +
        (1 / 2 : ℝ) *
          ∑ _ ∈ Finset.range 2,
            (1 : ℝ) * (Ring.inverse (1 : ℝ →L[ℝ] ℝ)).deformedNorm (fσ 1) ^ 2 = 0 := by
      simp [fσ]
    linarith
  exact ⟨hA, hB, hC, ha, hb, hσ_ge, hσ_le, hτ, hsch, hy1, hyAux1, hy2, hyAux2, hrep, hnot⟩

/-- Existential counterexample on `ℝ` for the misprinted summand index in the discrete
componentwise stability estimate, even with `A.deformedNorm u₀ ^ 2`. -/
theorem exists_counterexample_scheme_wrong_forcing_idx :
    ∃ (A B C : ℝ →L[ℝ] ℝ) (νA νB νC : ℝ) (m : ℕ) (a b : Fin m → ℝ) (σ τ : ℝ)
      (fσ : ℕ → ℝ) (u₀ : ℝ) (y : ℕ → ℝ) (yAux : Fin m → ℕ → ℝ) (n : ℕ),
      IsCoerciveSelfAdjoint A νA ∧ IsCoerciveSelfAdjoint B νB ∧ IsCoerciveSelfAdjoint C νC ∧
        (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧ (1 / 2 : ℝ) ≤ σ ∧ σ ≤ 1 ∧ 0 < τ ∧
        IsComponentTwoLevelScheme B C A m a b σ τ fσ u₀ y yAux ∧
        (A.deformedNorm (y (n + 1)) ^ 2 + ∑ i : Fin m, a i * C.deformedNorm (yAux i (n + 1)) ^ 2 ≤
          A.deformedNorm u₀ ^ 2 +
            (1 / 2 : ℝ) *
              ∑ k ∈ Finset.range (n + 1), τ * (Ring.inverse B).deformedNorm (fσ k) ^ 2) ∧
        ¬ (A.deformedNorm (y (n + 1)) ^ 2 +
            ∑ i : Fin m, a i * C.deformedNorm (yAux i (n + 1)) ^ 2 ≤
          A.deformedNorm u₀ ^ 2 +
            (1 / 2 : ℝ) *
              ∑ _ ∈ Finset.range (n + 1), τ * (Ring.inverse B).deformedNorm (fσ n) ^ 2) := by
  rcases schemeWrongIndex_witness_valid_and_refutes with
    ⟨hA, hB, hC, ha, hb, hσ_ge, hσ_le, hτ, hsch, _, _, _, _, hrep, hnot⟩
  let fσ : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
  exact ⟨1, 1, 1, 1, 1, 1, 1, fun _ ↦ 1, fun _ ↦ 1, 1, 1, fσ, 0,
    fun n ↦ (decoupledComponentSol 1 1 1 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 1 fσ 0 n).1,
    fun i n ↦ (decoupledComponentSol 1 1 1 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 1 fσ 0 n).2 i,
    1, hA, hB, hC, ha, hb, hσ_ge, hσ_le, hτ, hsch, hrep, hnot⟩

/-- The discrete componentwise stability estimate with `fσ n` inside the `k`-sum fails for
general finite-dimensional real Hilbert spaces `H`, even with `A.deformedNorm u₀ ^ 2`. -/
theorem not_forall_finDim_scheme_wrong_forcing_idx :
    ¬ (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [FiniteDimensional ℝ H] (A B C : H →L[ℝ] H) (νA νB νC : ℝ) (m : ℕ)
        (a b : Fin m → ℝ) (σ τ : ℝ) (fσ : ℕ → H) (u₀ : H) (y : ℕ → H) (yAux : Fin m → ℕ → H)
        (n : ℕ),
        IsCoerciveSelfAdjoint A νA → IsCoerciveSelfAdjoint B νB → IsCoerciveSelfAdjoint C νC →
        (∀ i, 0 < a i) → (∀ i, 0 < b i) → (1 / 2 : ℝ) ≤ σ → σ ≤ 1 → 0 < τ →
        IsComponentTwoLevelScheme B C A m a b σ τ fσ u₀ y yAux →
        A.deformedNorm (y (n + 1)) ^ 2 + ∑ i : Fin m, a i * C.deformedNorm (yAux i (n + 1)) ^ 2 ≤
          A.deformedNorm u₀ ^ 2 +
            (1 / 2 : ℝ) *
              ∑ _ ∈ Finset.range (n + 1), τ * (Ring.inverse B).deformedNorm (fσ n) ^ 2) := by
  intro hall
  rcases exists_counterexample_scheme_wrong_forcing_idx with
    ⟨A, B, C, νA, νB, νC, m, a, b, σ, τ, fσ, u₀, y, yAux, n,
      hA, hB, hC, ha, hb, hσ_ge, hσ_le, hτ, hsch, _, hnot⟩
  exact hnot (hall ℝ A B C νA νB νC m a b σ τ fσ u₀ y yAux n hA hB hC ha hb hσ_ge hσ_le hτ hsch)

/-- Explicit counterexample on `ℝ` (`u₀ = 0`, `fσ 0 = 0`, `fσ 1 = 1`) refuting the misprinted
one-step energy bound with index `k = 0` at step `n = 1`, while confirming the repaired one-step
bound with index `n = 1`. -/
theorem oneStepWrongIndex_witness_valid_and_refutes :
    let fσ : ℕ → ℝ := fun k ↦ if k = 1 then 1 else 0
    let Y : ℕ → DirectSumSpace ℝ 1 := fun n ↦
      let s := decoupledComponentSol 1 1 1 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 1 fσ 0 n
      blockVec 1 s.1 (fun i ↦ s.2 i)
    IsCoerciveSelfAdjoint (1 : ℝ →L[ℝ] ℝ) 1 ∧ IsCoerciveSelfAdjoint (1 : ℝ →L[ℝ] ℝ) 1 ∧
      IsCoerciveSelfAdjoint (1 : ℝ →L[ℝ] ℝ) 1 ∧
      (∀ i : Fin 1, 0 < (fun _ : Fin 1 ↦ (1 : ℝ)) i) ∧
      (∀ i : Fin 1, 0 < (fun _ : Fin 1 ↦ (1 : ℝ)) i) ∧
      (1 / 2 : ℝ) ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 ∧
      IsVectorTwoLevelScheme 1 1 1 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 1 fσ 0 Y ∧
      ((blockOpA 1 1 1 (fun _ ↦ 1)).deformedNorm (Y 2) ^ 2 -
          (blockOpA 1 1 1 (fun _ ↦ 1)).deformedNorm (Y 1) ^ 2 ≤
        (1 / 2 : ℝ) * 1 * (Ring.inverse (1 : ℝ →L[ℝ] ℝ)).deformedNorm (fσ 1) ^ 2) ∧
      ¬ ((blockOpA 1 1 1 (fun _ ↦ 1)).deformedNorm (Y 2) ^ 2 -
          (blockOpA 1 1 1 (fun _ ↦ 1)).deformedNorm (Y 1) ^ 2 ≤
        (1 / 2 : ℝ) * 1 * (Ring.inverse (1 : ℝ →L[ℝ] ℝ)).deformedNorm (fσ 0) ^ 2) := by
  intro fσ Y
  have hA : IsCoerciveSelfAdjoint (1 : ℝ →L[ℝ] ℝ) 1 := isCoerciveSelfAdjoint_id
  obtain ⟨hB, hC, ha, hb, hσ_ge, hσ_le, hτ, hcomp0⟩ :=
    finOne_unit_scheme_hyp hA (by norm_num : (0 : ℝ) < 1) fσ 0
  let y : ℕ → ℝ := fun n ↦
    (decoupledComponentSol 1 1 1 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 1 fσ 0 n).1
  let yAux : Fin 1 → ℕ → ℝ := fun i n ↦
    (decoupledComponentSol 1 1 1 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 1 fσ 0 n).2 i
  have hcomp : IsComponentTwoLevelScheme 1 1 1 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 1 fσ 0 y yAux := hcomp0
  have hvec : IsVectorTwoLevelScheme 1 1 1 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 1 fσ 0 Y :=
    isVectorTwoLevelScheme_of_isComponentTwoLevelScheme (fun i ↦ (hb i).ne') hcomp
  have hcomp' := (isComponentTwoLevelScheme_iff).mp hcomp
  rcases hcomp' with ⟨hy0, hyAux0, hmain, haux⟩
  have hm0 := hmain 0
  have ha0 := haux 0 0
  simp only [fσ, Fin.sum_univ_one, div_one, one_smul, add_apply, one_apply_eq_self,
    sigmaWeight_one, smul_eq_mul, hy0, hyAux0 0, sub_zero, zero_add, Nat.zero_ne_one,
    ite_false] at hm0 ha0
  have hy1 : y 1 = 0 := by linarith
  have hyAux1 : yAux 0 1 = 0 := by linarith
  have hm1 := hmain 1
  have ha1 := haux 0 1
  simp only [fσ, Fin.sum_univ_one, div_one, one_smul, add_apply, one_apply_eq_self,
    sigmaWeight_one, smul_eq_mul, hy1, hyAux1, sub_zero, ite_true] at hm1 ha1
  have hy2 : y 2 = 2 / 5 := by linarith
  have hyAux2 : yAux 0 2 = 1 / 5 := by linarith
  have hrep : (blockOpA 1 1 1 (fun _ ↦ 1)).deformedNorm (Y 2) ^ 2 -
      (blockOpA 1 1 1 (fun _ ↦ 1)).deformedNorm (Y 1) ^ 2 ≤
      (1 / 2 : ℝ) * 1 * (Ring.inverse (1 : ℝ →L[ℝ] ℝ)).deformedNorm (fσ 1) ^ 2 :=
    blockOpA_deformedNorm_sq_sub_le hvec hσ_ge hτ hA hB hC ha hb 1
  have hnot : ¬ ((blockOpA 1 1 1 (fun _ ↦ 1)).deformedNorm (Y 2) ^ 2 -
      (blockOpA 1 1 1 (fun _ ↦ 1)).deformedNorm (Y 1) ^ 2 ≤
      (1 / 2 : ℝ) * 1 * (Ring.inverse (1 : ℝ →L[ℝ] ℝ)).deformedNorm (fσ 0) ^ 2) := by
    intro hbad
    have hY1 : (blockOpA (1 : ℝ →L[ℝ] ℝ) 1 1 (fun _ ↦ 1)).deformedNorm (Y 1) ^ 2 = 0 := by
      change (blockOpA (1 : ℝ →L[ℝ] ℝ) 1 1 (fun _ ↦ 1)).deformedNorm
        (blockVec 1 (y 1) (fun i ↦ yAux i 1)) ^ 2 = 0
      rw [blockOpA_deformedNorm_sq_eq hA.nonneg hC.nonneg (fun i ↦ (ha i).le)]
      simp [hy1, hyAux1]
    have hY2 : (blockOpA (1 : ℝ →L[ℝ] ℝ) 1 1 (fun _ ↦ 1)).deformedNorm (Y 2) ^ 2 = 1 / 5 := by
      change (blockOpA (1 : ℝ →L[ℝ] ℝ) 1 1 (fun _ ↦ 1)).deformedNorm
        (blockVec 1 (y 2) (fun i ↦ yAux i 2)) ^ 2 = 1 / 5
      rw [blockOpA_deformedNorm_sq_eq hA.nonneg hC.nonneg (fun i ↦ (ha i).le)]
      simp only [Fin.sum_univ_one, real_one_deformedNorm_sq, one_mul, hy2, hyAux2]
      norm_num
    have hrhs : (1 / 2 : ℝ) * 1 * (Ring.inverse (1 : ℝ →L[ℝ] ℝ)).deformedNorm (fσ 0) ^ 2 = 0 := by
      simp [fσ]
    linarith
  exact ⟨hA, hB, hC, ha, hb, hσ_ge, hσ_le, hτ, hvec, hrep, hnot⟩

/-- Existential counterexample on `ℝ` for the one-step forcing-index mismatch (`fσ k` with `k ≠ n`).
-/
theorem exists_counterexample_oneStep_wrong_forcing_idx :
    ∃ (A B C : ℝ →L[ℝ] ℝ) (νA νB νC : ℝ) (m : ℕ) (a b : Fin m → ℝ) (σ τ : ℝ)
      (fσ : ℕ → ℝ) (u₀ : ℝ) (Y : ℕ → DirectSumSpace ℝ m) (n k : ℕ),
      IsCoerciveSelfAdjoint A νA ∧ IsCoerciveSelfAdjoint B νB ∧ IsCoerciveSelfAdjoint C νC ∧
        (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧ (1 / 2 : ℝ) ≤ σ ∧ σ ≤ 1 ∧ 0 < τ ∧
        IsVectorTwoLevelScheme B C A m a b σ τ fσ u₀ Y ∧
        ((blockOpA A C m a).deformedNorm (Y (n + 1)) ^ 2 -
            (blockOpA A C m a).deformedNorm (Y n) ^ 2 ≤
          (1 / 2 : ℝ) * τ * (Ring.inverse B).deformedNorm (fσ n) ^ 2) ∧
        ¬ ((blockOpA A C m a).deformedNorm (Y (n + 1)) ^ 2 -
            (blockOpA A C m a).deformedNorm (Y n) ^ 2 ≤
          (1 / 2 : ℝ) * τ * (Ring.inverse B).deformedNorm (fσ k) ^ 2) := by
  rcases oneStepWrongIndex_witness_valid_and_refutes with
    ⟨hA, hB, hC, ha, hb, hσ_ge, hσ_le, hτ, hvec, hrep, hnot⟩
  let fσ : ℕ → ℝ := fun k ↦ if k = 1 then 1 else 0
  exact ⟨1, 1, 1, 1, 1, 1, 1, fun _ ↦ 1, fun _ ↦ 1, 1, 1, fσ, 0,
    fun n ↦ let s := decoupledComponentSol 1 1 1 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 1 fσ 0 n
      blockVec 1 s.1 (fun i ↦ s.2 i),
    1, 0, hA, hB, hC, ha, hb, hσ_ge, hσ_le, hτ, hvec, hrep, hnot⟩

end TwoLevelSchemeCounterexamples

/-! ### 4. Two-Dimensional Finite-Difference Dirichlet Laplacian Counterexample -/

section DiscreteLaplacianCounterexample

/-- Concrete counterexample on the finite-dimensional discrete $L_2$ space
`DiscreteL2Space (Fin 2 × Fin 2) ((1 / 3) * (1 / 3))` (`[FiniteDimensional ℝ H]`) with the
five-point finite-difference Dirichlet Laplacian `A = dirichletLaplacian2DCLM 2 2 (1 / 3) (1 / 3)`
(`B = 1`, `C = 1`, `m = 1`, `a = b = 1`, `σ = 1`, `τ = 1 / 100`, `fσ = 0`, `u₀ = 1`): all standing
and scheme hypotheses hold, the repaired `A`-weighted stability bound holds at `n = 0`, and the
unweighted initial-norm inequality `‖u₀‖^2` fails. -/
theorem exists_counterexample_dirichletLaplacian2D_unweighted_init :
    let w : ℝ := (1 / 3 : ℝ) * (1 / 3)
    let _ : Fact (0 < w) := ⟨by norm_num⟩
    let H := NumericalAnalysis.DiscreteL2Space (Fin 2 × Fin 2) w
    let A : H →L[ℝ] H := NumericalAnalysis.dirichletLaplacian2DCLM 2 2 (1 / 3) (1 / 3)
    let B : H →L[ℝ] H := 1
    let C : H →L[ℝ] H := 1
    let νA : ℝ :=
      (4 / (1 / 3 : ℝ) ^ 2) * Real.sin (Real.pi / (2 * ((2 : ℝ) + 1))) ^ 2 +
        (4 / (1 / 3 : ℝ) ^ 2) * Real.sin (Real.pi / (2 * ((2 : ℝ) + 1))) ^ 2
    let a : Fin 1 → ℝ := fun _ ↦ 1
    let b : Fin 1 → ℝ := fun _ ↦ 1
    let σ : ℝ := 1
    let τ : ℝ := 1 / 100
    let u₀ : H := ⟨fun _ ↦ 1⟩
    let fσ : ℕ → H := fun _ ↦ 0
    let y : ℕ → H := fun n ↦ (decoupledComponentSol B C A 1 a b σ τ fσ u₀ n).1
    let yAux : Fin 1 → ℕ → H := fun i n ↦ (decoupledComponentSol B C A 1 a b σ τ fσ u₀ n).2 i
    IsCoerciveSelfAdjoint A νA ∧ IsCoerciveSelfAdjoint B 1 ∧ IsCoerciveSelfAdjoint C 1 ∧
      (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧ (1 / 2 : ℝ) ≤ σ ∧ σ ≤ 1 ∧ 0 < τ ∧
      IsComponentTwoLevelScheme B C A 1 a b σ τ fσ u₀ y yAux ∧
      (A.deformedNorm (y 1) ^ 2 + ∑ i : Fin 1, a i * C.deformedNorm (yAux i 1) ^ 2 ≤
        A.deformedNorm u₀ ^ 2 +
          (1 / 2 : ℝ) * ∑ k ∈ Finset.range 1, τ * (Ring.inverse B).deformedNorm (fσ k) ^ 2) ∧
      ¬ (A.deformedNorm (y 1) ^ 2 + ∑ i : Fin 1, a i * C.deformedNorm (yAux i 1) ^ 2 ≤
        ‖u₀‖ ^ 2 +
          (1 / 2 : ℝ) * ∑ _ ∈ Finset.range 1, τ * (Ring.inverse B).deformedNorm (fσ 0) ^ 2) := by
  intro w hw H A B C νA a b σ τ u₀ fσ y yAux
  have hνA_pos : 0 < νA := by
    have hsin_pos : 0 < Real.sin (Real.pi / (2 * ((2 : ℝ) + 1))) := by
      refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    dsimp only [νA]
    positivity
  have hA : IsCoerciveSelfAdjoint A νA := by
    refine ⟨NumericalAnalysis.isSelfAdjoint_dirichletLaplacian2DCLM 2 2 (1 / 3) (1 / 3),
      hνA_pos, fun u ↦ ?_⟩
    have hle := NumericalAnalysis.inner_dirichletLaplacian2DCLM_ge 2 2 (1 / 3) (1 / 3)
      (by norm_num) (by norm_num) u
    simpa [νA] using hle
  obtain ⟨hB, hC, ha, hb, hσ_ge, hσ_le, hτ, hsch0⟩ :=
    finOne_unit_scheme_hyp hA (by norm_num : (0 : ℝ) < τ) fσ u₀
  have hsch : IsComponentTwoLevelScheme B C A 1 a b σ τ fσ u₀ y yAux := hsch0
  have hu₀_eig : A u₀ = (18 : ℝ) • u₀ := by
    ext p
    rw [NumericalAnalysis.dirichletLaplacian2DCLM_apply_eq_stencil,
      NumericalAnalysis.DiscreteL2Space.smul_apply]
    change NumericalAnalysis.dirichletLaplacian2DApply 2 2 (1 / 3) (1 / 3) (fun _ ↦ 1) p = 18 * 1
    rw [NumericalAnalysis.dirichletLaplacian2DApply_two_const p, mul_one]
  have hu₀_norm_sq : ‖u₀‖ ^ 2 = 4 / 9 := by
    rw [NumericalAnalysis.DiscreteL2Space.norm_sq_eq_sum]
    simp only [u₀, NumericalAnalysis.DiscreteL2Space.mk_apply, one_pow, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one, w]
    norm_num
  have hrep : A.deformedNorm (y 1) ^ 2 + ∑ i : Fin 1, a i * C.deformedNorm (yAux i 1) ^ 2 ≤
      A.deformedNorm u₀ ^ 2 +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range 1, τ * (Ring.inverse B).deformedNorm (fσ k) ^ 2 :=
    deformedNorm_sq_add_sum_le_of_isComponentTwoLevelScheme hsch hσ_ge hτ hA hB hC ha hb 0
  have hnot : ¬ (A.deformedNorm (y 1) ^ 2 + ∑ i : Fin 1, a i * C.deformedNorm (yAux i 1) ^ 2 ≤
      ‖u₀‖ ^ 2 +
        (1 / 2 : ℝ) * ∑ _ ∈ Finset.range 1, τ * (Ring.inverse B).deformedNorm (fσ 0) ^ 2) := by
    intro hbad
    have hsch' := (isComponentTwoLevelScheme_iff).mp hsch
    rcases hsch' with ⟨hy0, hyAux0, hmain, haux⟩
    have hm0 := hmain 0
    have ha0 := haux 0 0
    simp only [B, C, a, b, σ, τ, fσ, Fin.sum_univ_one, div_one, one_smul, add_apply,
      one_apply_eq_self, sigmaWeight_one, hy0, hyAux0 0, sub_zero, zero_add] at hm0 ha0
    have h100 : (1 / (1 / 100 : ℝ)) = 100 := by norm_num
    have haux_eq : (101 : ℝ) • yAux 0 1 = (100 : ℝ) • (y 1 - u₀) := by
      have ha0' : (100 : ℝ) • yAux 0 1 + yAux 0 1 - (100 : ℝ) • (y 1 - u₀) = 0 := by
        rw [h100] at ha0; exact ha0
      have h101 : (101 : ℝ) • yAux 0 1 = (100 : ℝ) • yAux 0 1 + yAux 0 1 := by
        rw [show (101 : ℝ) = 100 + 1 by norm_num, add_smul, one_smul]
      rw [h101]
      exact sub_eq_zero.mp ha0'
    have hm0_scaled : (200 : ℝ) • (y 1 - u₀) - (100 : ℝ) • yAux 0 1 + A (y 1) = 0 := by
      rw [h100] at hm0
      have h200 : (100 : ℝ) • (y 1 - u₀) + (100 : ℝ) • (y 1 - u₀) = (200 : ℝ) • (y 1 - u₀) := by
        rw [← two_smul ℝ, smul_smul]; norm_num
      rwa [h200] at hm0
    have heq_y1 : (10200 : ℝ) • y 1 + (101 : ℝ) • A (y 1) = (10200 : ℝ) • u₀ := by
      have h1 := congrArg (fun z : H ↦ (101 : ℝ) • z) hm0_scaled
      simp only [smul_sub, smul_add, smul_zero, smul_smul] at h1
      have h101_sub : ((101 : ℝ) * 100) • yAux 0 1 = (100 : ℝ) • ((101 : ℝ) • yAux 0 1) := by
        rw [smul_smul]; ring_nf
      rw [h101_sub, haux_eq, smul_smul, smul_sub] at h1
      have hfinal : (10200 : ℝ) • y 1 + (101 : ℝ) • A (y 1) - (10200 : ℝ) • u₀ = 0 := by
        convert h1 using 1
        module
      exact sub_eq_zero.mp hfinal
    have hstepOp : (10200 : ℝ) • (1 : H →L[ℝ] H) + (101 : ℝ) • A =
        (101 : ℝ) • (A + (10200 / 101 : ℝ) • (1 : H →L[ℝ] H)) := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [add_apply, smul_apply, one_apply_eq_self]
      module
    have hcoer_step : IsCoerciveSelfAdjoint (A + (10200 / 101 : ℝ) • (1 : H →L[ℝ] H))
        (νA + 10200 / 101) :=
      isCoerciveSelfAdjoint_add hA (isCoerciveSelfAdjoint_smul_id (by norm_num))
    let op : H →L[ℝ] H := A + (10200 / 101 : ℝ) • (1 : H →L[ℝ] H)
    have hop_y1 : op (y 1) = (10200 / 101 : ℝ) • u₀ := by
      have h101_ne : (101 : ℝ) ≠ 0 := by norm_num
      have hop_mul : (101 : ℝ) • op (y 1) = (101 : ℝ) • ((10200 / 101 : ℝ) • u₀) := by
        calc (101 : ℝ) • op (y 1)
            = ((10200 : ℝ) • (1 : H →L[ℝ] H) + (101 : ℝ) • A) (y 1) := by
              rw [hstepOp, smul_apply]
          _ = (10200 : ℝ) • y 1 + (101 : ℝ) • A (y 1) := by simp
          _ = (10200 : ℝ) • u₀ := heq_y1
          _ = (101 : ℝ) • ((10200 / 101 : ℝ) • u₀) := by rw [smul_smul]; norm_num
      exact smul_right_injective H h101_ne hop_mul
    have hop_eig : op ((1700 / 2003 : ℝ) • u₀) = (10200 / 101 : ℝ) • u₀ := by
      dsimp only [op]
      rw [add_apply, smul_apply, one_apply_eq_self, map_smul, hu₀_eig, smul_smul, smul_smul,
        ← add_smul]
      congr 1
      norm_num
    have hdiff_zero : op (y 1 - (1700 / 2003 : ℝ) • u₀) = 0 := by
      rw [map_sub, hop_y1, hop_eig, sub_self]
    have hy1_eq : y 1 = (1700 / 2003 : ℝ) • u₀ := by
      have hinv := DFunLike.congr_fun (Ring.inverse_mul_cancel op hcoer_step.isUnit)
        (y 1 - (1700 / 2003 : ℝ) • u₀)
      change Ring.inverse op (op (y 1 - (1700 / 2003 : ℝ) • u₀)) =
        (1 : H →L[ℝ] H) (y 1 - (1700 / 2003 : ℝ) • u₀) at hinv
      rw [hdiff_zero, map_zero, one_apply_eq_self] at hinv
      exact sub_eq_zero.mp hinv.symm
    have hA_val : A.deformedNorm (y 1) ^ 2 = 8 * (1700 / 2003 : ℝ) ^ 2 := by
      rw [deformedNorm_sq_eq_inner hA.nonneg, hy1_eq, map_smul, hu₀_eig, smul_smul,
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hu₀_norm_sq]
      ring
    have hC_nn : 0 ≤ ∑ i : Fin 1, a i * C.deformedNorm (yAux i 1) ^ 2 := by
      simp only [Fin.sum_univ_one, a, one_mul]
      exact sq_nonneg _
    have hrhs : ‖u₀‖ ^ 2 +
        (1 / 2 : ℝ) * ∑ _ ∈ Finset.range 1, τ * (Ring.inverse B).deformedNorm (fσ 0) ^ 2 =
        4 / 9 := by
      simp [hu₀_norm_sq, fσ]
    rw [hA_val, hrhs] at hbad
    linarith [hC_nn, show (4 / 9 : ℝ) < 8 * (1700 / 2003 : ℝ) ^ 2 by norm_num]
  exact ⟨hA, hB, hC, ha, hb, hσ_ge, hσ_le, hτ, hsch, hrep, hnot⟩

end DiscreteLaplacianCounterexample

end Papers.arxiv_2111_05121
