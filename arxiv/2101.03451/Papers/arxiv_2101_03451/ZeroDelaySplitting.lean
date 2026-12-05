module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Gyuyoung Hwang, Hansol Park,
   "Emergent behaviors of homogeneous Lohe Hermitian sphere particles under time-delayed
   interactions", arXiv:2101.03451 (v1), https://arxiv.org/abs/2101.03451. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Papers.arxiv_2101_03451.Defs

import PaperLib.Analysis.ODE.Razumikhin
import PaperLib.Analysis.ODE.UnitaryPropagator
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Papers.arxiv_2101_03451.WellPosednessSpecial

/-!
# Zero-Delay LHS Solution Splitting and Complete Aggregation

This module formalizes Section 2.3 (`Proposition 2.1`, `\eqref{B-4}`–`\eqref{B-5}`) of
`arXiv:2101.03451v1` under standard Lean axioms:

1. **Unitary propagator and Euclidean-linear calculus**: `toEuclideanLin_mul`,
   `toEuclideanLin_add`, `toEuclideanLin_one`, `inner_toEuclideanLin_unitary`,
   `norm_toEuclideanLin_unitary`, `matrixToRealCLM`, `hasDerivAt_exp_smul_toEuclideanLin`,
   `continuous_matrixToRealCLM_exp_smul`, and `exp_neg_smul_eq_smul_neg`.
2. **Solution splitting (`Proposition 2.1 (2)`)**: unitary conjugation by
   `NormedSpace.exp (-t • Ω)` transforms the homogeneous zero-delay LHS system `\eqref{B-4}` into
   the zero-free-flow reduced system `\eqref{B-5}` (`zeroDelay_solution_splitting`).
3. **Complete aggregation (`Proposition 2.1 (1)`)**: when `N ≥ 3`, `0 < κ₁ < κ₀ / 4`, and
   `ρ(0) > (N - 2) / N`, exponential decay of `1 - ρ(t)^2` yields asymptotic complete aggregation
   for any given solution (`zeroDelay_completeAggregation_of_sol`) and unconditionally from the
   initial state `z0` (`zeroDelay_completeAggregation`, `zeroDelay_splitting_and_aggregation`).

## Main declarations

* `zeroDelay_solution_splitting`, `zeroDelay_completeAggregation_of_sol`,
  `zeroDelay_completeAggregation`, `zeroDelay_splitting_and_aggregation`
* `toEuclideanLin_mul`, `toEuclideanLin_add`, `toEuclideanLin_one`,
  `inner_toEuclideanLin_unitary`, `norm_toEuclideanLin_unitary`, `matrixToRealCLM`,
  `matrixToRealCLM_def`, `matrixToRealCLM_apply`, `hasDerivAt_exp_smul_toEuclideanLin`,
  `continuous_matrixToRealCLM_exp_smul`, `exp_neg_smul_eq_smul_neg`

## Source correspondence

* `arXiv:2101.03451v1`, Section 2.3 (`Proposition 2.1`, `\eqref{B-4}`, `\eqref{B-4-1}`,
  `\eqref{B-5}`): `zeroDelay_solution_splitting`, `zeroDelay_completeAggregation_of_sol`,
  `zeroDelay_completeAggregation`, `zeroDelay_splitting_and_aggregation`.

## Formalization notes

None.
-/

public section

open Filter Finset Function Metric Real Set Topology
open scoped BigOperators ComplexConjugate Matrix NNReal

namespace Papers.arxiv_2101_03451

/-! ### Zero-Delay LHS Solution Splitting and Complete Aggregation -/

section ZeroDelaySplitting

open scoped Matrix.Norms.Operator

/-- Matrix multiplication corresponds to composition under `Matrix.toEuclideanLin`. -/
theorem toEuclideanLin_mul {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) 𝕜) (v : EuclideanSpace 𝕜 (Fin d)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext α; exact (congr_fun (Matrix.mulVec_mulVec v.ofLp A B) α).symm

/-- Matrix addition distributes over vector application under `Matrix.toEuclideanLin`. -/
theorem toEuclideanLin_add {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) 𝕜) (v : EuclideanSpace 𝕜 (Fin d)) :
    (A + B).toEuclideanLin v = A.toEuclideanLin v + B.toEuclideanLin v := by
  ext α; exact congr_fun (Matrix.add_mulVec A B v.ofLp) α

/-- The identity matrix acts as the identity map under `Matrix.toEuclideanLin`. -/
theorem toEuclideanLin_one {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (v : EuclideanSpace 𝕜 (Fin d)) :
    (1 : Matrix (Fin d) (Fin d) 𝕜).toEuclideanLin v = v := by
  ext α; exact congr_fun (Matrix.one_mulVec v.ofLp) α

private lemma toEuclideanLin_zero {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (v : EuclideanSpace 𝕜 (Fin d)) :
    (0 : Matrix (Fin d) (Fin d) 𝕜).toEuclideanLin v = 0 := by
  ext α; exact congr_fun (Matrix.zero_mulVec v.ofLp) α

private lemma inner_toEuclideanLin_conjTranspose {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) 𝕜) (u v : EuclideanSpace 𝕜 (Fin d)) :
    inner 𝕜 (A.toEuclideanLin u) v = inner 𝕜 u (Aᴴ.toEuclideanLin v) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply']
  have h1 : ∀ α : Fin d, (A.toEuclideanLin u) α = ∑ β : Fin d, A α β * u β := fun _ ↦ rfl
  have h2 : ∀ β : Fin d, (Aᴴ.toEuclideanLin v) β =
      ∑ α : Fin d, starRingEnd 𝕜 (A α β) * v α := fun _ ↦ rfl
  simp_rw [h1, h2, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring

/-- Action of a unitary matrix via `Matrix.toEuclideanLin` preserves the inner product on
`EuclideanSpace 𝕜 (Fin d)`. -/
theorem inner_toEuclideanLin_unitary {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {U : Matrix (Fin d) (Fin d) 𝕜} (hU : U ∈ Matrix.unitaryGroup (Fin d) 𝕜)
    (u v : EuclideanSpace 𝕜 (Fin d)) :
    inner 𝕜 (U.toEuclideanLin u) (U.toEuclideanLin v) = inner 𝕜 u v := by
  rw [inner_toEuclideanLin_conjTranspose, ← toEuclideanLin_mul, ← Matrix.star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff'.mp hU, toEuclideanLin_one]

/-- Action of a unitary matrix via `Matrix.toEuclideanLin` preserves the Euclidean norm on
`EuclideanSpace 𝕜 (Fin d)`. -/
theorem norm_toEuclideanLin_unitary {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {U : Matrix (Fin d) (Fin d) 𝕜} (hU : U ∈ Matrix.unitaryGroup (Fin d) 𝕜)
    (u : EuclideanSpace 𝕜 (Fin d)) :
    ‖U.toEuclideanLin u‖ = ‖u‖ := by
  have hsq : ‖U.toEuclideanLin u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), ← inner_self_eq_norm_sq (𝕜 := 𝕜),
      inner_toEuclideanLin_unitary hU]
  nlinarith [norm_nonneg (U.toEuclideanLin u), norm_nonneg u]

/-- Continuous `ℝ`-linear map sending a matrix `M` to its `ℝ`-linear action on
`EuclideanSpace 𝕜 (Fin d)`. -/
noncomputable def matrixToRealCLM {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} :
    Matrix (Fin d) (Fin d) 𝕜 →L[ℝ] (EuclideanSpace 𝕜 (Fin d) →L[ℝ] EuclideanSpace 𝕜 (Fin d)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ (M.toEuclideanLin.toContinuousLinearMap).restrictScalars ℝ
      map_add' := fun A B ↦ by ext v α; exact congr_fun (Matrix.add_mulVec A B v.ofLp) α
      map_smul' := fun r A ↦ by
        ext v α
        change ∑ β : Fin d, (r • A α β) * v β = r • ∑ β : Fin d, A α β * v β
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun β _ ↦ smul_mul_assoc r (A α β) (v β) }

/-- Explicit formula for `matrixToRealCLM` on a matrix `M`. -/
theorem matrixToRealCLM_def {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (M : Matrix (Fin d) (Fin d) 𝕜) :
    matrixToRealCLM M = (M.toEuclideanLin.toContinuousLinearMap).restrictScalars ℝ := by rfl

/-- Evaluation of `matrixToRealCLM M` on a vector `v`. -/
@[simp, grind =]
theorem matrixToRealCLM_apply {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (M : Matrix (Fin d) (Fin d) 𝕜) (v : EuclideanSpace 𝕜 (Fin d)) :
    matrixToRealCLM M v = M.toEuclideanLin v := by rfl

/-- Time derivative of `(NormedSpace.exp (s • A)).toEuclideanLin (u s)` along a differentiable
curve `u`. -/
theorem hasDerivAt_exp_smul_toEuclideanLin {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) 𝕜) {u : ℝ → EuclideanSpace 𝕜 (Fin d)}
    {u' : EuclideanSpace 𝕜 (Fin d)} {t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • A)).toEuclideanLin (u s))
      ((NormedSpace.exp (t • A)).toEuclideanLin (A.toEuclideanLin (u t) + u')) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A))
      (NormedSpace.exp (t • A) * A) t :=
    hasDerivAt_exp_smul_const (𝕂 := ℝ) A t
  have hF := matrixToRealCLM.hasFDerivAt.comp_hasDerivAt t hexp
  refine (hF.clm_apply hu).congr_deriv ?_
  change (NormedSpace.exp (t • A) * A).toEuclideanLin (u t) +
    (NormedSpace.exp (t • A)).toEuclideanLin u' =
    (NormedSpace.exp (t • A)).toEuclideanLin (A.toEuclideanLin (u t) + u')
  rw [toEuclideanLin_mul, map_add]

/-- Continuity of `s ↦ matrixToRealCLM (NormedSpace.exp (s • A))`. -/
theorem continuous_matrixToRealCLM_exp_smul {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) 𝕜) :
    Continuous (fun s : ℝ ↦ matrixToRealCLM (NormedSpace.exp (s • A))) :=
  matrixToRealCLM.continuous.comp (continuous_iff_continuousAt.mpr fun t ↦
    (differentiable_exp_smul_const (𝕂 := ℝ) A t).continuousAt)

/-- Sign-flip identity `NormedSpace.exp (-s • A) = NormedSpace.exp (s • (-A))`. -/
theorem exp_neg_smul_eq_smul_neg {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) 𝕜) (s : ℝ) :
    NormedSpace.exp (-s • A) = NormedSpace.exp (s • (-A)) := by
  rw [neg_smul, smul_neg]

/-- **Solution splitting for homogeneous zero-delay LHS ensembles**: if `Ω` is skew-Hermitian and
`z` is a global solution to the homogeneous zero-delay LHS system with initial state `z0`, then
`w t j := (NormedSpace.exp (-t • Ω)).toEuclideanLin (z t j)` is a global solution to the
zero-free-flow reduced zero-delay LHS system and
`z t j = (NormedSpace.exp (t • Ω)).toEuclideanLin (w t j)` for all `t ≥ 0`. -/
theorem zeroDelay_solution_splitting (κ₀ κ₁ : ℝ) {d N : ℕ} (Ω : Matrix (Fin d) (Fin d) ℂ)
    (hΩ : Ω ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℂ)) (z0 : Ensemble d N) {z : ℝ → Ensemble d N}
    (hz : IsGlobalZeroDelayLHSSol κ₀ κ₁ (fun _ ↦ Ω) z0 z) :
    IsGlobalReducedZeroDelaySol κ₀ κ₁ z0
      (fun t j ↦ (NormedSpace.exp (-t • Ω)).toEuclideanLin (z t j)) ∧
      ∀ t ≥ 0, ∀ j : Fin N,
        z t j = (NormedSpace.exp (t • Ω)).toEuclideanLin
          ((NormedSpace.exp (-t • Ω)).toEuclideanLin (z t j)) := by
  by_cases hd : d = 0
  · subst hd
    rw [isGlobalReducedZeroDelaySol_iff, isGlobalZeroDelayLHSSol_iff]
    refine ⟨⟨funext fun j ↦ Subsingleton.elim _ _, fun j ↦ ?_, fun j t _ ↦ ?_⟩,
      fun t _ j ↦ Subsingleton.elim _ _⟩
    · rw [show (fun t : ℝ ↦ (NormedSpace.exp (-t • Ω)).toEuclideanLin (z t j)) =
        fun _ ↦ (0 : HS 0) from funext fun _ ↦ Subsingleton.elim _ _]
      exact continuousOn_const
    · have h1 : (fun s : ℝ ↦ (NormedSpace.exp (-s • Ω)).toEuclideanLin (z s j)) =
          fun _ ↦ (0 : HS 0) := funext fun _ ↦ Subsingleton.elim _ _
      have h2 : (0 : Matrix (Fin 0) (Fin 0) ℂ).toEuclideanLin
          ((NormedSpace.exp (-t • Ω)).toEuclideanLin (z t j)) +
          ((κ₀ / (N : ℝ) : ℝ) : ℂ) • ∑ k : Fin N,
            (inner ℂ ((NormedSpace.exp (-t • Ω)).toEuclideanLin (z t j))
              ((NormedSpace.exp (-t • Ω)).toEuclideanLin (z t j)) •
              ((NormedSpace.exp (-t • Ω)).toEuclideanLin (z t k)) -
            inner ℂ ((NormedSpace.exp (-t • Ω)).toEuclideanLin (z t k))
              ((NormedSpace.exp (-t • Ω)).toEuclideanLin (z t j)) •
              ((NormedSpace.exp (-t • Ω)).toEuclideanLin (z t j))) +
          ((κ₁ / (N : ℝ) : ℝ) : ℂ) • ∑ k : Fin N,
            (inner ℂ ((NormedSpace.exp (-t • Ω)).toEuclideanLin (z t j))
              ((NormedSpace.exp (-t • Ω)).toEuclideanLin (z t k)) -
            inner ℂ ((NormedSpace.exp (-t • Ω)).toEuclideanLin (z t k))
              ((NormedSpace.exp (-t • Ω)).toEuclideanLin (z t j))) •
              ((NormedSpace.exp (-t • Ω)).toEuclideanLin (z t j)) = (0 : HS 0) :=
        Subsingleton.elim _ _
      rw [h1, h2]
      exact hasDerivAt_const t (0 : HS 0)
  · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    have hinv : ∀ t : ℝ, ∀ v : HS d,
        (NormedSpace.exp (t • Ω)).toEuclideanLin
          ((NormedSpace.exp (-t • Ω)).toEuclideanLin v) = v := fun t v ↦ by
      rw [← toEuclideanLin_mul]
      have hcomm : Commute (t • Ω) (-t • Ω) := ((Commute.refl Ω).smul_left t).smul_right (-t)
      have hexp : NormedSpace.exp (t • Ω) * NormedSpace.exp (-t • Ω) =
          NormedSpace.exp (t • Ω + -t • Ω) := (NormedSpace.exp_add_of_commute hcomm).symm
      rw [hexp, ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero, toEuclideanLin_one]
    refine ⟨?_, fun t _ j ↦ (hinv t (z t j)).symm⟩
    rw [isGlobalReducedZeroDelaySol_iff, isGlobalZeroDelayLHSSol_iff]
    rw [isGlobalZeroDelayLHSSol_iff] at hz
    rcases hz with ⟨hz0, hcont, hderiv⟩
    refine ⟨?_, fun j ↦ ?_, fun j t ht ↦ ?_⟩
    · funext j; simp [hz0, NormedSpace.exp_zero]
    · have hexp_cont : Continuous (fun t : ℝ ↦ matrixToRealCLM (NormedSpace.exp (-t • Ω))) := by
        simp_rw [exp_neg_smul_eq_smul_neg Ω]
        exact continuous_matrixToRealCLM_exp_smul (-Ω)
      exact hexp_cont.continuousOn.clm_apply (hcont j)
    · have hneg : (fun s : ℝ ↦ (NormedSpace.exp (-s • Ω)).toEuclideanLin (z s j)) =
          fun s : ℝ ↦ (NormedSpace.exp (s • (-Ω))).toEuclideanLin (z s j) :=
        funext fun s ↦ by rw [exp_neg_smul_eq_smul_neg]
      rw [hneg]
      refine (hasDerivAt_exp_smul_toEuclideanLin (-Ω) (hderiv j t ht)).congr_deriv ?_
      have hΩ_skew : Ωᴴ = -Ω := by
        simpa [Matrix.star_eq_conjTranspose] using skewAdjoint.mem_iff.mp hΩ
      have hU : NormedSpace.exp (-t • Ω) ∈ Matrix.unitaryGroup (Fin d) ℂ :=
        Matrix.exp_mem_unitaryGroup_of_isSkewAdjoint hΩ_skew (-t)
      rw [← exp_neg_smul_eq_smul_neg]
      simp only [toEuclideanLin_zero, zero_add]
      have hΩ_cancel : (-Ω).toEuclideanLin (z t j) + Ω.toEuclideanLin (z t j) = 0 := by
        rw [← toEuclideanLin_add, neg_add_cancel, toEuclideanLin_zero]
      rw [← add_assoc, ← add_assoc, hΩ_cancel, zero_add]
      simp only [map_add, LinearMap.map_smul, map_sum, map_sub, inner_toEuclideanLin_unitary hU]

private lemma continuousOn_finsetSum {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (f : ι → ℝ → E) (A : Set ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) A) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma norm_eq_one_of_isGlobalReducedZeroDelaySol (κ₀ κ₁ : ℝ) {d N : ℕ}
    (w0 : Ensemble d N) (hw0 : ∀ j : Fin N, ‖w0 j‖ = 1)
    {w : ℝ → Ensemble d N} (hw : IsGlobalReducedZeroDelaySol κ₀ κ₁ w0 w)
    (t : ℝ) (ht : 0 ≤ t) (j : Fin N) :
    ‖w t j‖ = 1 := by
  rw [isGlobalReducedZeroDelaySol_iff, isGlobalZeroDelayLHSSol_iff] at hw
  rcases hw with ⟨hinit, hcont, hderiv⟩
  exact norm_eq_one_of_isGlobalLHSSol κ₀ κ₁ (fun _ _ ↦ 1) (fun _ ↦ 0)
    (fun _ ↦ zero_mem _) (fun _ j ↦ w0 j) 0 le_rfl (fun j _ _ ↦ hw0 j)
    ((isGlobalLHSSol_iff κ₀ κ₁ (fun _ _ ↦ 1) (fun _ ↦ 0) (fun _ j ↦ w0 j) 0 w).mpr
      ⟨fun s hs ↦ by rw [show s = 0 by linarith [hs.1, hs.2], hinit],
       by simpa using hcont, by simpa using hderiv⟩) j t ht

private lemma hasDerivAt_center_norm_sq_reduced (κ₀ κ₁ : ℝ) {d N : ℕ} (hN : 0 < N)
    (w0 : Ensemble d N) (hw0 : ∀ j : Fin N, ‖w0 j‖ = 1)
    {w : ℝ → Ensemble d N} (hw : IsGlobalReducedZeroDelaySol κ₀ κ₁ w0 w)
    {t : ℝ} (ht : t ∈ Set.Ioi 0) :
    HasDerivAt (fun s ↦ ‖ensembleCenter (w s)‖ ^ 2)
      ((2 * κ₀ / (N : ℝ)) * ∑ j : Fin N,
          (‖ensembleCenter (w t)‖ ^ 2 - ‖inner ℂ (ensembleCenter (w t)) (w t j)‖ ^ 2) +
        (4 * (κ₀ + κ₁) / (N : ℝ)) * ∑ j : Fin N,
          ((inner ℂ (ensembleCenter (w t)) (w t j)).im) ^ 2) t := by
  have hw' := hw
  rw [isGlobalReducedZeroDelaySol_iff, isGlobalZeroDelayLHSSol_iff] at hw'
  rcases hw' with ⟨_, _, hderiv⟩
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hN_c : ((N : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN_ne
  let wc : ℝ → HS d := fun s ↦ ensembleCenter (w s)
  let w' : Fin N → HS d := fun j ↦
    (κ₀ : ℂ) • (wc t - inner ℂ (wc t) (w t j) • w t j) +
      (κ₁ : ℂ) • (inner ℂ (w t j) (wc t) - inner ℂ (wc t) (w t j)) • w t j
  have hwc_sum : ∑ k : Fin N, w t k = ((N : ℝ) : ℂ) • wc t := by
    simp only [wc, ensembleCenter_def, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hN_ne,
      Complex.ofReal_one, one_smul]
  have hderiv_j : ∀ j : Fin N, HasDerivAt (fun s ↦ w s j) (w' j) t := fun j ↦ by
    refine (hderiv j t ht).congr_deriv ?_
    have hj_norm : ‖w t j‖ = 1 :=
      norm_eq_one_of_isGlobalReducedZeroDelaySol κ₀ κ₁ w0 hw0 hw t ht.le j
    have hj_self : inner ℂ (w t j) (w t j) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hj_norm]; norm_num
    have hin_left : ∑ k : Fin N, inner ℂ (w t k) (w t j) =
        ((N : ℝ) : ℂ) * inner ℂ (wc t) (w t j) := by
      rw [← sum_inner, hwc_sum, inner_smul_left, Complex.conj_ofReal]
    have hin_right : ∑ k : Fin N, inner ℂ (w t j) (w t k) =
        ((N : ℝ) : ℂ) * inner ℂ (w t j) (wc t) := by
      rw [← inner_sum, hwc_sum, inner_smul_right]
    have hsum1 : ∑ k : Fin N, (inner ℂ (w t j) (w t j) • w t k -
        inner ℂ (w t k) (w t j) • w t j) =
        ((N : ℝ) : ℂ) • (wc t - inner ℂ (wc t) (w t j) • w t j) := by
      simp only [hj_self, one_smul, Finset.sum_sub_distrib, ← Finset.sum_smul, hwc_sum, hin_left,
        smul_sub, smul_smul]
    have hsum2 : ∑ k : Fin N, (inner ℂ (w t j) (w t k) - inner ℂ (w t k) (w t j)) • w t j =
        ((N : ℝ) : ℂ) • ((inner ℂ (w t j) (wc t) - inner ℂ (wc t) (w t j)) • w t j) := by
      rw [← Finset.sum_smul, Finset.sum_sub_distrib, hin_right, hin_left, ← mul_sub, smul_smul]
    simp only [toEuclideanLin_zero, zero_add, hsum1, hsum2, ← smul_assoc, smul_eq_mul]
    have hdiv : ((κ₀ / (N : ℝ) : ℝ) : ℂ) * ((N : ℝ) : ℂ) = (κ₀ : ℂ) := by
      rw [Complex.ofReal_div, div_mul_cancel₀ _ hN_c]
    have hdiv1 : ((κ₁ / (N : ℝ) : ℝ) : ℂ) * ((N : ℝ) : ℂ) = (κ₁ : ℂ) := by
      rw [Complex.ofReal_div, div_mul_cancel₀ _ hN_c]
    rw [hdiv, ← mul_assoc, hdiv1, ← smul_smul]
  have hwc_deriv : HasDerivAt wc ((((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ j : Fin N, w' j) t :=
    (HasDerivAt.fun_sum fun j _ ↦ hderiv_j j).const_smul (((N : ℝ)⁻¹ : ℝ) : ℂ)
  refine (hasDerivAt_norm_sq hwc_deriv).congr_deriv ?_
  rw [inner_smul_right, inner_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.re_sum]
  have hterm : ∀ j : Fin N,
      (inner ℂ (wc t) (w' j)).re =
        κ₀ * (‖wc t‖ ^ 2 - ‖inner ℂ (wc t) (w t j)‖ ^ 2) +
          2 * (κ₀ + κ₁) * ((inner ℂ (wc t) (w t j)).im) ^ 2 := fun j ↦ by
    let c : ℂ := inner ℂ (wc t) (w t j)
    have hconj : inner ℂ (w t j) (wc t) = starRingEnd ℂ c :=
      (inner_conj_symm (w t j) (wc t)).symm
    have hinner : inner ℂ (wc t) (w' j) =
        (κ₀ : ℂ) * (inner ℂ (wc t) (wc t) - c * c) +
          (κ₁ : ℂ) * ((starRingEnd ℂ c - c) * c) := by
      simp only [w', inner_add_right, inner_smul_right, inner_sub_right, hconj]; ring
    rw [hinner, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hself : inner ℂ (wc t) (wc t) = ((‖wc t‖ ^ 2 : ℝ) : ℂ) := by simp
    have hcc : (c * c).re = ‖c‖ ^ 2 - 2 * c.im ^ 2 := by
      have hn : ‖c‖ ^ 2 = c.re * c.re + c.im * c.im := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      rw [Complex.mul_re, hn]; ring
    have hdiff : ((starRingEnd ℂ c - c) * c).re = 2 * c.im ^ 2 := by
      simp [Complex.mul_re]; ring
    rw [hself, Complex.sub_re, Complex.ofReal_re, hcc, hdiff]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

private lemma sum_one_sub_re_sq_ge {N : ℕ} (hN : 3 ≤ N)
    (x : Fin N → ℝ) (hx_le : ∀ j : Fin N, x j ≤ 1) (hx_ge : ∀ j : Fin N, -1 ≤ x j)
    {ρ : ℝ} (hρ_nonneg : 0 ≤ ρ) (hx_sum : ∑ j : Fin N, x j = (N : ℝ) * ρ) :
    min 1 ((N : ℝ) * ρ - ((N : ℝ) - 2)) * (1 - ρ) ≤ ∑ j : Fin N, (1 - x j ^ 2) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hρ_le : ρ ≤ 1 := by
    have hle : ∑ j : Fin N, x j ≤ ∑ _j : Fin N, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hx_le j
    rw [hx_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at hle
    nlinarith
  have hterm_nonneg : ∀ j : Fin N, 0 ≤ 1 - x j ^ 2 := fun j ↦ by nlinarith [hx_le j, hx_ge j]
  by_cases hall : ∀ j : Fin N, 0 ≤ x j
  · have h1 : ∑ j : Fin N, (1 - x j) ≤ ∑ j : Fin N, (1 - x j ^ 2) :=
      Finset.sum_le_sum fun j _ ↦ by
        have hsq : x j ^ 2 ≤ x j := by nlinarith [hall j, hx_le j]
        linarith
    have hsum1 : ∑ j : Fin N, (1 - x j) = (N : ℝ) * (1 - ρ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, hx_sum]
      ring
    have hmin : min 1 ((N : ℝ) * ρ - ((N : ℝ) - 2)) * (1 - ρ) ≤ (N : ℝ) * (1 - ρ) := by
      have hle1 : min 1 ((N : ℝ) * ρ - ((N : ℝ) - 2)) * (1 - ρ) ≤ 1 * (1 - ρ) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr hρ_le)
      nlinarith [sub_nonneg.mpr hρ_le, show (1 : ℝ) ≤ N by exact_mod_cast (by omega : 1 ≤ N)]
    linarith
  · push Not at hall
    obtain ⟨j₀, hj₀⟩ := hall
    have hj₀_lb : (N : ℝ) * ρ - ((N : ℝ) - 1) ≤ x j₀ := by
      have hrest : ∑ j ∈ Finset.univ.erase j₀, x j ≤ (N : ℝ) - 1 := by
        calc
          ∑ j ∈ Finset.univ.erase j₀, x j ≤ ∑ _j ∈ Finset.univ.erase j₀, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ hx_le j
          _ = ((Finset.univ.erase j₀).card : ℝ) := by simp
          _ = (N : ℝ) - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]
            have h1N : 1 ≤ N := by omega
            simp [Nat.cast_sub h1N]
      have hsplit : ∑ j : Fin N, x j = x j₀ + ∑ j ∈ Finset.univ.erase j₀, x j :=
        (Finset.add_sum_erase Finset.univ x (Finset.mem_univ j₀)).symm
      linarith
    have hsingle : 1 - x j₀ ^ 2 ≤ ∑ j : Fin N, (1 - x j ^ 2) :=
      Finset.single_le_sum (fun j _ ↦ hterm_nonneg j) (Finset.mem_univ j₀)
    have hmin_le : min 1 ((N : ℝ) * ρ - ((N : ℝ) - 2)) ≤ 1 + x j₀ :=
      (min_le_right _ _).trans (by linarith)
    have hprod : min 1 ((N : ℝ) * ρ - ((N : ℝ) - 2)) * (1 - ρ) ≤ (1 + x j₀) * (1 - x j₀) := by
      by_cases hpos : 0 ≤ min 1 ((N : ℝ) * ρ - ((N : ℝ) - 2))
      · exact mul_le_mul hmin_le (by linarith) (sub_nonneg.mpr hρ_le) (hpos.trans hmin_le)
      · have hneg : min 1 ((N : ℝ) * ρ - ((N : ℝ) - 2)) ≤ 0 := le_of_not_ge hpos
        have h1 : min 1 ((N : ℝ) * ρ - ((N : ℝ) - 2)) * (1 - ρ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hneg (sub_nonneg.mpr hρ_le)
        nlinarith [hterm_nonneg j₀]
    nlinarith

private lemma deriv_center_norm_sq_lower_bound (κ₀ κ₁ : ℝ) {d N : ℕ} (hN : 3 ≤ N)
    (hκ₁ : 0 < κ₁) (hκ : κ₁ < κ₀ / 4)
    (w0 : Ensemble d N) (hw0 : ∀ j : Fin N, ‖w0 j‖ = 1)
    {w : ℝ → Ensemble d N} (hw : IsGlobalReducedZeroDelaySol κ₀ κ₁ w0 w)
    {t : ℝ} (ht : 0 ≤ t) (hρ_pos : 0 < ‖ensembleCenter (w t)‖) :
    (2 * κ₀ * ‖ensembleCenter (w t)‖ ^ 2 / (N : ℝ)) *
        min 1 ((N : ℝ) * ‖ensembleCenter (w t)‖ - ((N : ℝ) - 2)) *
        (1 - ‖ensembleCenter (w t)‖) ≤
      (2 * κ₀ / (N : ℝ)) * ∑ j : Fin N,
          (‖ensembleCenter (w t)‖ ^ 2 - ‖inner ℂ (ensembleCenter (w t)) (w t j)‖ ^ 2) +
        (4 * (κ₀ + κ₁) / (N : ℝ)) * ∑ j : Fin N,
          ((inner ℂ (ensembleCenter (w t)) (w t j)).im) ^ 2 := by
  set ρ := ‖ensembleCenter (w t)‖
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  let wc := ensembleCenter (w t)
  let u : HS d := ((ρ⁻¹ : ℝ) : ℂ) • wc
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le),
      inv_mul_cancel₀ hρ_pos.ne']
  have hwc_eq : wc = (ρ : ℂ) • u := by
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hρ_pos.ne', Complex.ofReal_one, one_smul]
  let d_vec : Fin N → ℂ := fun j ↦ inner ℂ u (w t j)
  have hc_eq : ∀ j : Fin N, inner ℂ wc (w t j) = (ρ : ℂ) * d_vec j := fun j ↦ by
    rw [hwc_eq, inner_smul_left, Complex.conj_ofReal]
  have hd_norm : ∀ j : Fin N, ‖d_vec j‖ ≤ 1 := fun j ↦
    (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
      (by rw [hu_norm, norm_eq_one_of_isGlobalReducedZeroDelaySol κ₀ κ₁ w0 hw0 hw t ht j, mul_one])
  have hd_sum : ∑ j : Fin N, (d_vec j).re = (N : ℝ) * ρ := by
    have hin : inner ℂ u wc = (ρ : ℂ) := by
      rw [hwc_eq, inner_smul_right, inner_self_eq_norm_sq_to_K, hu_norm]; simp
    have hwc_sum : ∑ k : Fin N, w t k = ((N : ℝ) : ℂ) • wc := by
      simp only [wc, ensembleCenter_def, smul_smul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hN_pos.ne', Complex.ofReal_one, one_smul]
    have hsum_c : ∑ j : Fin N, d_vec j = (N : ℝ) * inner ℂ u wc := by
      rw [← inner_sum, hwc_sum, inner_smul_right]
    have hre := congrArg Complex.re hsum_c
    rwa [Complex.re_sum, hin, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
  have hkey := sum_one_sub_re_sq_ge hN (fun j ↦ (d_vec j).re)
    (fun j ↦ (Complex.re_le_norm _).trans (hd_norm j))
    (fun j ↦ neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans (hd_norm j)))
    hρ_pos.le hd_sum
  have hκ₀_pos : 0 < κ₀ := by linarith
  have hterm_re : ∀ j : Fin N,
      (2 * κ₀ / (N : ℝ)) * (ρ ^ 2 - ‖inner ℂ wc (w t j)‖ ^ 2) +
        (4 * (κ₀ + κ₁) / (N : ℝ)) * ((inner ℂ wc (w t j)).im) ^ 2 =
      (2 * κ₀ * ρ ^ 2 / (N : ℝ)) * (1 - (d_vec j).re ^ 2) +
        (2 * (κ₀ + 2 * κ₁) * ρ ^ 2 / (N : ℝ)) * (d_vec j).im ^ 2 := fun j ↦ by
    rw [hc_eq j]
    have hnorm_sq : ‖(ρ : ℂ) * d_vec j‖ ^ 2 = ρ ^ 2 * ((d_vec j).re ^ 2 + (d_vec j).im ^ 2) := by
      have hn : ‖d_vec j‖ ^ 2 = (d_vec j).re * (d_vec j).re + (d_vec j).im * (d_vec j).im := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, mul_pow, hn]; ring
    have him : ((ρ : ℂ) * d_vec j).im = ρ * (d_vec j).im := by simp
    rw [hnorm_sq, him]; ring
  have him_nonneg : 0 ≤ ∑ j : Fin N, (2 * (κ₀ + 2 * κ₁) * ρ ^ 2 / (N : ℝ)) * (d_vec j).im ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ by positivity
  calc
    (2 * κ₀ * ρ ^ 2 / (N : ℝ)) * min 1 ((N : ℝ) * ρ - ((N : ℝ) - 2)) * (1 - ρ)
        = (2 * κ₀ * ρ ^ 2 / (N : ℝ)) * (min 1 ((N : ℝ) * ρ - ((N : ℝ) - 2)) * (1 - ρ)) := by ring
    _ ≤ (2 * κ₀ * ρ ^ 2 / (N : ℝ)) * ∑ j : Fin N, (1 - (d_vec j).re ^ 2) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
    _ = ∑ j : Fin N, (2 * κ₀ * ρ ^ 2 / (N : ℝ)) * (1 - (d_vec j).re ^ 2) := Finset.mul_sum _ _ _
    _ ≤ ∑ j : Fin N, (2 * κ₀ * ρ ^ 2 / (N : ℝ)) * (1 - (d_vec j).re ^ 2) +
          ∑ j : Fin N, (2 * (κ₀ + 2 * κ₁) * ρ ^ 2 / (N : ℝ)) * (d_vec j).im ^ 2 :=
        le_add_of_nonneg_right him_nonneg
    _ = (2 * κ₀ / (N : ℝ)) * ∑ j : Fin N, (ρ ^ 2 - ‖inner ℂ wc (w t j)‖ ^ 2) +
          (4 * (κ₀ + κ₁) / (N : ℝ)) * ∑ j : Fin N, ((inner ℂ wc (w t j)).im) ^ 2 := by
        rw [← Finset.sum_add_distrib]
        simp_rw [← hterm_re, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma antitoneOn_one_sub_center_norm_sq (κ₀ κ₁ : ℝ) {d N : ℕ} (hN : 3 ≤ N)
    (hκ₁ : 0 < κ₁) (hκ : κ₁ < κ₀ / 4)
    (w0 : Ensemble d N) (hw0 : ∀ j : Fin N, ‖w0 j‖ = 1)
    {w : ℝ → Ensemble d N} (hw : IsGlobalReducedZeroDelaySol κ₀ κ₁ w0 w)
    (hw_norm : ∀ t ≥ 0, ∀ j : Fin N, ‖w t j‖ = 1)
    {a b : ℝ} (ha : 0 < a)
    (hlow : ∀ u ∈ Set.Ico a b, (((N : ℝ) - 2) / (N : ℝ)) ^ 2 < ‖ensembleCenter (w u)‖ ^ 2) :
    AntitoneOn (fun u ↦ 1 - ‖ensembleCenter (w u)‖ ^ 2) (Set.Icc a b) := by
  have hN_pos : 0 < N := by omega
  have hN_real : (0 : ℝ) < N := by exact_mod_cast hN_pos
  have hκ₀_pos : 0 < κ₀ := by linarith
  have hcont : ContinuousOn (fun u ↦ 1 - ‖ensembleCenter (w u)‖ ^ 2) (Set.Icc a b) := by
    have hwc : ContinuousOn (fun t ↦ ensembleCenter (w t)) (Set.Ici 0) :=
      (continuousOn_finsetSum Finset.univ (fun j t ↦ w t j) (Set.Ici 0)
        fun j _ ↦ ((isGlobalReducedZeroDelaySol_iff _ _ _ _).mp hw).2.1 j).const_smul
        (((N : ℝ)⁻¹ : ℝ) : ℂ)
    exact continuousOn_const.sub ((hwc.mono
      fun u hu ↦ Set.mem_Ici.mpr (ha.le.trans (Set.mem_Icc.mp hu).1)).norm.pow 2)
  have hnonneg : ∀ u ∈ Set.Icc a b, 0 ≤ 1 - ‖ensembleCenter (w u)‖ ^ 2 := fun u hu ↦ by
    have hle : ‖ensembleCenter (w u)‖ ≤ 1 := by
      rw [ensembleCenter_def, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hN_real.le)]
      calc
        (N : ℝ)⁻¹ * ‖∑ k : Fin N, w u k‖ ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, ‖w u k‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN_real.le)
        _ = (N : ℝ)⁻¹ * ∑ _k : Fin N, (1 : ℝ) := by simp_rw [hw_norm u (ha.le.trans hu.1)]
        _ = 1 := by simp [inv_mul_cancel₀ hN_real.ne']
    nlinarith [norm_nonneg (ensembleCenter (w u))]
  refine Real.antitoneOn_of_pos_of_upperRightDini_neg_Icc hcont hnonneg fun u hu hVu ↦ ?_
  have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
  have hfu_gt := hlow u hu
  have hρu_pos : 0 < ‖ensembleCenter (w u)‖ := by
    by_contra! hle
    have h0 : ‖ensembleCenter (w u)‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0, zero_pow two_ne_zero] at hfu_gt
    linarith [sq_nonneg (((N : ℝ) - 2) / (N : ℝ))]
  have hρu_gt : ((N : ℝ) - 2) / (N : ℝ) < ‖ensembleCenter (w u)‖ := by
    by_contra! hle
    have hsq := sq_le_sq' (by linarith [norm_nonneg (ensembleCenter (w u))]) hle
    linarith
  have hρu_lt : ‖ensembleCenter (w u)‖ < 1 := by by_contra! hle; nlinarith
  have hd_V := (hasDerivAt_center_norm_sq_reduced κ₀ κ₁ hN_pos w0 hw0 hw hu_pos).const_sub 1
  rw [Real.upperRightDini_eq_of_hasDerivAt hd_V, EReal.coe_neg']
  have hlb := deriv_center_norm_sq_lower_bound κ₀ κ₁ hN hκ₁ hκ w0 hw0 hw hu_pos.le hρu_pos
  have hmin_pos : 0 < min 1 ((N : ℝ) * ‖ensembleCenter (w u)‖ - ((N : ℝ) - 2)) :=
    lt_min zero_lt_one (by rw [div_lt_iff₀ hN_real] at hρu_gt; linarith)
  have hprod_pos : 0 < (2 * κ₀ * ‖ensembleCenter (w u)‖ ^ 2 / (N : ℝ)) *
      min 1 ((N : ℝ) * ‖ensembleCenter (w u)‖ - ((N : ℝ) - 2)) *
      (1 - ‖ensembleCenter (w u)‖) :=
    mul_pos (mul_pos (by positivity) hmin_pos) (sub_pos.mpr hρu_lt)
  exact neg_lt_zero.mpr (lt_of_lt_of_le hprod_pos hlb)

private lemma continuousOn_ge_of_antitoneOn_one_sub {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0))
    {thresh : ℝ} (hf0_gt : thresh ^ 2 < f 0)
    (hanti : ∀ a b : ℝ, 0 < a → (∀ u ∈ Set.Ico a b, thresh ^ 2 < f u) →
      AntitoneOn (fun u ↦ 1 - f u) (Set.Icc a b)) :
    ∀ t ≥ 0, f 0 ≤ f t := by
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact le_rfl
  · obtain ⟨δ, hδ_pos, hball⟩ :=
      Metric.mem_nhdsWithin_iff.mp ((hf_cont 0 self_mem_Ici).eventually (lt_mem_nhds hf0_gt))
    refine le_of_tendsto ((hf_cont 0 self_mem_Ici).mono_left
      (nhdsWithin_mono 0 Ioi_subset_Ici_self)) ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ_pos ht_pos)] with ε hε
    have hε_pos : 0 < ε := hε.1
    have hε_lt_t : ε < t := lt_of_lt_of_le hε.2 (min_le_right δ t)
    have hfε_gt : thresh ^ 2 < f ε := hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact lt_of_lt_of_le hε.2 (min_le_left δ t), hε_pos.le⟩
    let m : ℝ := (thresh ^ 2 + f ε) / 2
    have hm_gt : thresh ^ 2 < m := by dsimp [m]; linarith
    have hm_lt : m < f ε := by dsimp [m]; linarith
    have hsub_Ici : Set.Icc ε t ⊆ Set.Ici 0 := fun s hs ↦ hε_pos.le.trans hs.1
    have hm_le : ∀ s ∈ Set.Icc ε t, m ≤ f s := by
      by_contra! hnot
      let S : Set ℝ := {s ∈ Set.Icc ε t | f s < m}
      obtain ⟨s₁, hs₁, hfs₁⟩ := hnot
      have hS_ne : S.Nonempty := ⟨s₁, hs₁, hfs₁⟩
      have hS_bdd : BddBelow S := ⟨ε, fun _ hu ↦ hu.1.1⟩
      let s₀ : ℝ := sInf S
      have hs₀_ge : ε ≤ s₀ := le_csInf hS_ne fun _ hu ↦ hu.1.1
      have hs₀_le : s₀ ≤ t := (csInf_le hS_bdd (a := s₁) ⟨hs₁, hfs₁⟩).trans hs₁.2
      have hs₀_mem : s₀ ∈ Set.Icc ε t := ⟨hs₀_ge, hs₀_le⟩
      have hs₀_left : ∀ s ∈ Set.Ico ε s₀, m ≤ f s := fun s ⟨h1, h2⟩ ↦ by
        by_contra! hlt
        exact not_le_of_gt h2 (csInf_le hS_bdd ⟨⟨h1, h2.le.trans hs₀_le⟩, hlt⟩)
      have hfs₀_ge : m ≤ f s₀ := by
        rcases hs₀_ge.eq_or_lt with hzero | hpos
        · rw [← hzero]; exact hm_lt.le
        · refine ge_of_tendsto ((hf_cont s₀ (hsub_Ici hs₀_mem)).mono_left <|
            nhdsWithin_le_iff.mpr <| mem_of_superset (Ioo_mem_nhdsLT hpos) fun u hu ↦
              hsub_Ici ⟨hu.1.le, hu.2.le.trans hs₀_le⟩) ?_
          filter_upwards [Ioo_mem_nhdsLT hpos] with u hu
          exact hs₀_left u ⟨hu.1.le, hu.2⟩
      have hfs₀_le : f s₀ ≤ m := by
        by_contra! hgt
        obtain ⟨η, hη_pos, hball_η⟩ := Metric.mem_nhdsWithin_iff.mp
          (((hf_cont.mono hsub_Ici) s₀ hs₀_mem).eventually (lt_mem_nhds hgt))
        obtain ⟨y, hyS, hylt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right s₀ hη_pos)
        have hy_ge : s₀ ≤ y := csInf_le hS_bdd hyS
        refine not_lt_of_gt hyS.2 (hball_η ⟨?_, hyS.1⟩)
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy_ge)]; linarith
      have hs₀_pos : ε < s₀ := lt_of_le_of_ne hs₀_ge fun h ↦ by
        rw [← h] at hfs₀_le; linarith
      have hle := hanti ε s₀ hε_pos (fun u hu ↦ lt_of_lt_of_le hm_gt (hs₀_left u hu))
        (left_mem_Icc.mpr hs₀_pos.le) (right_mem_Icc.mpr hs₀_pos.le) hs₀_pos.le
      linarith
    have hle := hanti ε t hε_pos
      (fun u hu ↦ lt_of_lt_of_le hm_gt (hm_le u (Ico_subset_Icc_self hu)))
      (left_mem_Icc.mpr hε_lt_t.le) (right_mem_Icc.mpr hε_lt_t.le) hε_lt_t.le
    linarith

/-- **Complete aggregation for homogeneous zero-delay LHS systems**: under `N ≥ 3`,
`0 < κ₁ < κ₀ / 4`, skew-Hermitian free-flow matrix `Ω`, unit-sphere initial data `z0`, and initial
order parameter `ensembleOrderParam z0 > (N - 2) / N`, any global solution `z` to the homogeneous
zero-delay LHS system exhibits asymptotic complete aggregation
`Tendsto (fun t ↦ ensembleDiam hN (z t)) atTop (𝓝 0)`. -/
theorem zeroDelay_completeAggregation_of_sol (κ₀ κ₁ : ℝ) {d N : ℕ} (hN : 3 ≤ N)
    (hκ₁ : 0 < κ₁) (hκ : κ₁ < κ₀ / 4)
    (Ω : Matrix (Fin d) (Fin d) ℂ) (hΩ : Ω ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℂ))
    (z0 : Ensemble d N) (hz0 : ∀ j : Fin N, ‖z0 j‖ = 1)
    (hρ : ensembleOrderParam z0 > ((N : ℝ) - 2) / (N : ℝ))
    {z : ℝ → Ensemble d N} (hz : IsGlobalZeroDelayLHSSol κ₀ κ₁ (fun _ ↦ Ω) z0 z) :
    IsCompleteAggregation (by omega : 0 < N) z := by
  have hN_pos : 0 < N := by omega
  have hN_real : (0 : ℝ) < N := by exact_mod_cast hN_pos
  have hd_ne : d ≠ 0 := by
    rintro rfl
    have h0 := hz0 ⟨0, hN_pos⟩
    rw [Subsingleton.elim (z0 ⟨0, hN_pos⟩) 0, norm_zero] at h0
    norm_num at h0
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd_ne⟩⟩
  obtain ⟨hw_sol, hzw⟩ := zeroDelay_solution_splitting κ₀ κ₁ Ω hΩ z0 hz
  let w : ℝ → Ensemble d N := fun t j ↦ (NormedSpace.exp (-t • Ω)).toEuclideanLin (z t j)
  have hw_norm : ∀ t ≥ 0, ∀ j : Fin N, ‖w t j‖ = 1 :=
    norm_eq_one_of_isGlobalReducedZeroDelaySol κ₀ κ₁ z0 hz0 hw_sol
  have hdiam_eq : ∀ t ≥ 0, ensembleDiam hN_pos (z t) = ensembleDiam hN_pos (w t) := by
    intro t ht
    have hΩ_skew : Ωᴴ = -Ω := by
      simpa [Matrix.star_eq_conjTranspose] using skewAdjoint.mem_iff.mp hΩ
    have hU : NormedSpace.exp (t • Ω) ∈ Matrix.unitaryGroup (Fin d) ℂ :=
      Matrix.exp_mem_unitaryGroup_of_isSkewAdjoint hΩ_skew t
    simp only [ensembleDiam_def]
    congr 1; ext p; rw [hzw t ht p.1, hzw t ht p.2, ← map_sub]
    exact norm_toEuclideanLin_unitary hU _
  let f : ℝ → ℝ := fun t ↦ ‖ensembleCenter (w t)‖ ^ 2
  have hf_le_one : ∀ t ≥ 0, f t ≤ 1 := fun t ht ↦ by
    have hwc_le : ‖ensembleCenter (w t)‖ ≤ 1 := by
      rw [ensembleCenter_def, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hN_real.le)]
      calc
        (N : ℝ)⁻¹ * ‖∑ k : Fin N, w t k‖ ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, ‖w t k‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN_real.le)
        _ = (N : ℝ)⁻¹ * ∑ _k : Fin N, (1 : ℝ) := by simp_rw [hw_norm t ht]
        _ = 1 := by simp [inv_mul_cancel₀ hN_real.ne']
    nlinarith [norm_nonneg (ensembleCenter (w t))]
  have hf_cont : ContinuousOn f (Set.Ici 0) :=
    ((continuousOn_finsetSum Finset.univ (fun j t ↦ w t j) (Set.Ici 0)
      fun j _ ↦ ((isGlobalReducedZeroDelaySol_iff _ _ _ _).mp hw_sol).2.1 j).const_smul
      (((N : ℝ)⁻¹ : ℝ) : ℂ)).norm.pow 2
  have hf0 : f 0 = (ensembleOrderParam z0) ^ 2 := by
    have hw0 : w 0 = z0 := ((isGlobalReducedZeroDelaySol_iff _ _ _ _).mp hw_sol).1
    simp [f, hw0, ensembleOrderParam_def]
  have hthresh_nonneg : 0 ≤ ((N : ℝ) - 2) / (N : ℝ) :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : 2 ≤ N))) hN_real.le
  have hf0_gt : (((N : ℝ) - 2) / (N : ℝ)) ^ 2 < f 0 := by
    rw [hf0]; exact sq_lt_sq' (by linarith) hρ
  have hf_ge_f0 : ∀ t ≥ 0, f 0 ≤ f t :=
    continuousOn_ge_of_antitoneOn_one_sub hf_cont hf0_gt
      fun a b ha hlow ↦ antitoneOn_one_sub_center_norm_sq κ₀ κ₁ hN hκ₁ hκ z0 hz0 hw_sol hw_norm
        ha hlow
  let ρ₀ : ℝ := ensembleOrderParam z0
  have hρ₀_pos : 0 < ρ₀ := lt_of_le_of_lt hthresh_nonneg hρ
  have hρ_ge : ∀ t ≥ 0, ρ₀ ≤ ‖ensembleCenter (w t)‖ := fun t ht ↦ by
    have hsq : ρ₀ ^ 2 ≤ ‖ensembleCenter (w t)‖ ^ 2 := by rw [← hf0]; exact hf_ge_f0 t ht
    nlinarith [norm_nonneg (ensembleCenter (w t)), hρ₀_pos]
  let α : ℝ := (κ₀ * ρ₀ ^ 2 / (N : ℝ)) * min 1 ((N : ℝ) * ρ₀ - ((N : ℝ) - 2))
  have hκ₀_pos : 0 < κ₀ := by linarith
  have hρ₀_mul_gt : (N : ℝ) - 2 < (N : ℝ) * ρ₀ := by
    have h := hρ
    change ((N : ℝ) - 2) / (N : ℝ) < ρ₀ at h
    rwa [div_lt_iff₀ hN_real, mul_comm] at h
  have hα_pos : 0 < α :=
    mul_pos (by positivity) (lt_min zero_lt_one (by linarith only [hρ₀_mul_gt]))
  have hdec_exp : ∀ t ≥ 0, 1 - f t ≤ (1 - f 0) * Real.exp (-α * t) := by
    intro t ht
    let H : ℝ → ℝ := fun s ↦ Real.exp (α * s) * (1 - f s)
    have hH_cont : ContinuousOn H (Set.Icc 0 t) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (continuousOn_const.sub (hf_cont.mono Icc_subset_Ici_self))
    have hH_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt H
        (Real.exp (α * s) * (α * (1 - f s) -
          ((2 * κ₀ / (N : ℝ)) * ∑ j : Fin N,
              (‖ensembleCenter (w s)‖ ^ 2 - ‖inner ℂ (ensembleCenter (w s)) (w s j)‖ ^ 2) +
            (4 * (κ₀ + κ₁) / (N : ℝ)) * ∑ j : Fin N,
              ((inner ℂ (ensembleCenter (w s)) (w s j)).im) ^ 2))) s := fun s hs ↦ by
      have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (α * u)) (Real.exp (α * s) * α) s := by
        simpa using ((hasDerivAt_id s).const_mul α).exp
      refine (hexp.mul ((hasDerivAt_center_norm_sq_reduced κ₀ κ₁ hN_pos z0 hz0 hw_sol
        hs.1).const_sub 1)).congr_deriv ?_
      ring
    have hH_anti : AntitoneOn H (Set.Icc 0 t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hH_cont
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact (hH_deriv s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ ?_)
      rw [interior_Icc] at hs
      rw [(hH_deriv s hs).deriv]
      have hρs_ge : ρ₀ ≤ ‖ensembleCenter (w s)‖ := hρ_ge s hs.1.le
      have hρs_pos : 0 < ‖ensembleCenter (w s)‖ := lt_of_lt_of_le hρ₀_pos hρs_ge
      have hlb := deriv_center_norm_sq_lower_bound κ₀ κ₁ hN hκ₁ hκ z0 hz0 hw_sol hs.1.le hρs_pos
      have hρs_le : ‖ensembleCenter (w s)‖ ≤ 1 := by
        have hsq := hf_le_one s hs.1.le
        change ‖ensembleCenter (w s)‖ ^ 2 ≤ 1 at hsq
        nlinarith [norm_nonneg (ensembleCenter (w s))]
      have h1fs_le : 1 - f s ≤ 2 * (1 - ‖ensembleCenter (w s)‖) := by
        change 1 - ‖ensembleCenter (w s)‖ ^ 2 ≤ 2 * (1 - ‖ensembleCenter (w s)‖)
        nlinarith [norm_nonneg (ensembleCenter (w s))]
      have hmin_ge : min 1 ((N : ℝ) * ρ₀ - ((N : ℝ) - 2)) ≤
          min 1 ((N : ℝ) * ‖ensembleCenter (w s)‖ - ((N : ℝ) - 2)) :=
        min_le_min_left 1 (by nlinarith)
      have hsq_ge : ρ₀ ^ 2 ≤ ‖ensembleCenter (w s)‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (ensembleCenter (w s))]) hρs_ge
      have hmin_nonneg : 0 ≤ min 1 ((N : ℝ) * ρ₀ - ((N : ℝ) - 2)) :=
        le_min zero_le_one (by linarith only [hρ₀_mul_gt])
      have hcoeff_ge : 2 * α ≤ (2 * κ₀ * ‖ensembleCenter (w s)‖ ^ 2 / (N : ℝ)) *
          min 1 ((N : ℝ) * ‖ensembleCenter (w s)‖ - ((N : ℝ) - 2)) := by
        dsimp [α]
        calc
          2 * ((κ₀ * ρ₀ ^ 2 / (N : ℝ)) * min 1 ((N : ℝ) * ρ₀ - ((N : ℝ) - 2)))
              = (2 * κ₀ * ρ₀ ^ 2 / (N : ℝ)) * min 1 ((N : ℝ) * ρ₀ - ((N : ℝ) - 2)) := by ring
          _ ≤ (2 * κ₀ * ‖ensembleCenter (w s)‖ ^ 2 / (N : ℝ)) *
                min 1 ((N : ℝ) * ‖ensembleCenter (w s)‖ - ((N : ℝ) - 2)) :=
              mul_le_mul (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsq_ge (by positivity)) hN_real.le)
                hmin_ge hmin_nonneg (by positivity)
      have hα_bound : α * (1 - f s) ≤
          (2 * κ₀ * ‖ensembleCenter (w s)‖ ^ 2 / (N : ℝ)) *
            min 1 ((N : ℝ) * ‖ensembleCenter (w s)‖ - ((N : ℝ) - 2)) *
            (1 - ‖ensembleCenter (w s)‖) := by
        calc
          α * (1 - f s) ≤ α * (2 * (1 - ‖ensembleCenter (w s)‖)) :=
            mul_le_mul_of_nonneg_left h1fs_le hα_pos.le
          _ = (2 * α) * (1 - ‖ensembleCenter (w s)‖) := by ring
          _ ≤ ((2 * κ₀ * ‖ensembleCenter (w s)‖ ^ 2 / (N : ℝ)) *
                min 1 ((N : ℝ) * ‖ensembleCenter (w s)‖ - ((N : ℝ) - 2))) *
                (1 - ‖ensembleCenter (w s)‖) :=
              mul_le_mul_of_nonneg_right hcoeff_ge (sub_nonneg.mpr hρs_le)
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
    have hle := hH_anti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
    dsimp [H] at hle
    rw [mul_zero, Real.exp_zero, one_mul] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-α * t)).le
    calc
      1 - f t = (Real.exp (α * t) * (1 - f t)) * Real.exp (-α * t) := by
        rw [mul_assoc, mul_comm (1 - f t), ← mul_assoc, ← Real.exp_add,
          show α * t + -α * t = 0 by ring, Real.exp_zero, one_mul]
      _ ≤ (1 - f 0) * Real.exp (-α * t) := hmul
  have hdiam_ub : ∀ t ≥ 0,
      ensembleDiam hN_pos (z t) ≤
        2 * Real.sqrt ((N : ℝ) * ((1 - f 0) * Real.exp (-α * t))) := by
    intro t ht
    rw [hdiam_eq t ht]
    refine ensembleDiam_le hN_pos fun i j ↦ ?_
    have hsum_sq : ∑ k : Fin N, ‖w t k - ensembleCenter (w t)‖ ^ 2 = (N : ℝ) * (1 - f t) := by
      have hterm : ∀ k : Fin N,
          ‖w t k - ensembleCenter (w t)‖ ^ 2 =
            1 - 2 * (inner ℂ (ensembleCenter (w t)) (w t k)).re + f t := fun k ↦ by
        rw [norm_sub_sq_real, hw_norm t ht k, one_pow]
        have hre : inner ℝ (w t k) (ensembleCenter (w t)) =
            (inner ℂ (ensembleCenter (w t)) (w t k)).re := by
          simp only [PiLp.inner_apply, Complex.re_sum]
          exact Finset.sum_congr rfl fun β _ ↦ by simp [RCLike.inner_apply, mul_comm]
        rw [hre]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hsum_re :
          ∑ k : Fin N, (inner ℂ (ensembleCenter (w t)) (w t k)).re = (N : ℝ) * f t := by
        have hwc : ∑ k : Fin N, w t k = ((N : ℝ) : ℂ) • ensembleCenter (w t) := by
          simp only [ensembleCenter_def, smul_smul, ← Complex.ofReal_mul,
            mul_inv_cancel₀ hN_real.ne', Complex.ofReal_one, one_smul]
        have hsum_c : ∑ k : Fin N, inner ℂ (ensembleCenter (w t)) (w t k) =
            ((N : ℝ) : ℂ) * inner ℂ (ensembleCenter (w t)) (ensembleCenter (w t)) := by
          rw [← inner_sum, hwc, inner_smul_right]
        have hself :
            inner ℂ (ensembleCenter (w t)) (ensembleCenter (w t)) = ((f t : ℝ) : ℂ) := by
          simp [f]
        rw [hself, ← Complex.ofReal_mul] at hsum_c
        have hre := congrArg Complex.re hsum_c
        rwa [Complex.re_sum, Complex.ofReal_re] at hre
      rw [hsum_re]; ring
    have hk_le : ∀ k : Fin N,
        ‖w t k - ensembleCenter (w t)‖ ≤
          Real.sqrt ((N : ℝ) * ((1 - f 0) * Real.exp (-α * t))) := fun k ↦ by
      have hsingle : ‖w t k - ensembleCenter (w t)‖ ^ 2 ≤
          ∑ m : Fin N, ‖w t m - ensembleCenter (w t)‖ ^ 2 :=
        Finset.single_le_sum (f := fun m : Fin N ↦ ‖w t m - ensembleCenter (w t)‖ ^ 2)
          (fun m _ ↦ sq_nonneg _) (Finset.mem_univ k)
      rw [hsum_sq] at hsingle
      exact Real.le_sqrt_of_sq_le
        (hsingle.trans (mul_le_mul_of_nonneg_left (hdec_exp t ht) hN_real.le))
    calc
      ‖w t i - w t j‖ = ‖(w t i - ensembleCenter (w t)) - (w t j - ensembleCenter (w t))‖ := by
        congr 1; abel
      _ ≤ ‖w t i - ensembleCenter (w t)‖ + ‖w t j - ensembleCenter (w t)‖ := norm_sub_le _ _
      _ ≤ Real.sqrt ((N : ℝ) * ((1 - f 0) * Real.exp (-α * t))) +
            Real.sqrt ((N : ℝ) * ((1 - f 0) * Real.exp (-α * t))) :=
        add_le_add (hk_le i) (hk_le j)
      _ = 2 * Real.sqrt ((N : ℝ) * ((1 - f 0) * Real.exp (-α * t))) := by ring
  rw [isCompleteAggregation_iff]
  have htend_rhs : Tendsto
      (fun t : ℝ ↦ 2 * Real.sqrt ((N : ℝ) * ((1 - f 0) * Real.exp (-α * t)))) atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα_pos))
    simpa using (((hexp.const_mul (1 - f 0)).const_mul (N : ℝ)).sqrt).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
    exact ensembleDiam_nonneg hN_pos (z t)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hdiam_ub t ht

/-- **Complete aggregation for homogeneous zero-delay LHS systems (initial-data form)**:
under `N ≥ 3`, `0 < κ₁ < κ₀ / 4`, skew-Hermitian free-flow matrix `Ω`, unit-sphere initial data
`z0`, and initial order parameter `ensembleOrderParam z0 > (N - 2) / N`, the unique global
solution `z` on `[0, ∞)` exhibits asymptotic complete aggregation. -/
theorem zeroDelay_completeAggregation (κ₀ κ₁ : ℝ) {d N : ℕ} (hN : 3 ≤ N)
    (hκ₁ : 0 < κ₁) (hκ : κ₁ < κ₀ / 4)
    (Ω : Matrix (Fin d) (Fin d) ℂ) (hΩ : Ω ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℂ))
    (z0 : Ensemble d N) (hz0 : ∀ j : Fin N, ‖z0 j‖ = 1)
    (hρ : ensembleOrderParam z0 > ((N : ℝ) - 2) / (N : ℝ)) :
    ∃ z : ℝ → Ensemble d N,
      IsGlobalZeroDelayLHSSol κ₀ κ₁ (fun _ ↦ Ω) z0 z ∧
      (∀ u : ℝ → Ensemble d N, IsGlobalZeroDelayLHSSol κ₀ κ₁ (fun _ ↦ Ω) z0 u →
        Set.EqOn u z (Set.Ici 0)) ∧
      IsCompleteAggregation (by omega : 0 < N) z := by
  obtain ⟨z, hz, huniq⟩ :=
    existsUnique_isGlobalZeroDelayLHSSol κ₀ κ₁ (fun _ ↦ Ω) (fun _ ↦ hΩ) z0
  exact ⟨z, hz, huniq,
    zeroDelay_completeAggregation_of_sol κ₀ κ₁ hN hκ₁ hκ Ω hΩ z0 hz0 hρ hz⟩

/-- **Solution splitting and complete aggregation for homogeneous zero-delay LHS systems
(Proposition 2.1)**: given initial state `z0`, produces the unique global solution `z` on
`[0, ∞)` together with asymptotic complete aggregation and the unitary splitting
`z t j = exp(t Ω) w t j` into the reduced zero-free-flow system. -/
theorem zeroDelay_splitting_and_aggregation (κ₀ κ₁ : ℝ) {d N : ℕ} (hN : 3 ≤ N)
    (hκ₁ : 0 < κ₁) (hκ : κ₁ < κ₀ / 4)
    (Ω : Matrix (Fin d) (Fin d) ℂ) (hΩ : Ω ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℂ))
    (z0 : Ensemble d N) (hz0 : ∀ j : Fin N, ‖z0 j‖ = 1)
    (hρ : ensembleOrderParam z0 > ((N : ℝ) - 2) / (N : ℝ)) :
    ∃ z : ℝ → Ensemble d N,
      IsGlobalZeroDelayLHSSol κ₀ κ₁ (fun _ ↦ Ω) z0 z ∧
      (∀ u : ℝ → Ensemble d N, IsGlobalZeroDelayLHSSol κ₀ κ₁ (fun _ ↦ Ω) z0 u →
        Set.EqOn u z (Set.Ici 0)) ∧
      IsCompleteAggregation (by omega : 0 < N) z ∧
      IsGlobalReducedZeroDelaySol κ₀ κ₁ z0
        (fun t j ↦ (NormedSpace.exp (-t • Ω)).toEuclideanLin (z t j)) ∧
      (∀ t ≥ 0, ∀ j : Fin N,
        z t j = (NormedSpace.exp (t • Ω)).toEuclideanLin
          ((NormedSpace.exp (-t • Ω)).toEuclideanLin (z t j))) := by
  obtain ⟨z, hz, huniq⟩ :=
    existsUnique_isGlobalZeroDelayLHSSol κ₀ κ₁ (fun _ ↦ Ω) (fun _ ↦ hΩ) z0
  obtain ⟨hw_sol, hzw⟩ := zeroDelay_solution_splitting κ₀ κ₁ Ω hΩ z0 hz
  exact ⟨z, hz, huniq,
    zeroDelay_completeAggregation_of_sol κ₀ κ₁ hN hκ₁ hκ Ω hΩ z0 hz0 hρ hz, hw_sol, hzw⟩

end ZeroDelaySplitting

end Papers.arxiv_2101_03451
