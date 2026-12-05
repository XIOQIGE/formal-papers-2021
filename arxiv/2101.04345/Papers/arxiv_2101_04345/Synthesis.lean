module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deyuan Meng, Yuxin Wu, "From Control to
   Mathematics-Part I: Controllability-Based Design for Iterative Methods in Solving Linear
   Equations", arXiv:2101.04345 (v1), https://arxiv.org/abs/2101.04345, DOI:
   https://doi.org/10.1109/TAC.2021.3115455. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2101_04345.Controllability

import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
import Mathlib.Algebra.Order.Star.Real
import TauCeti.LinearAlgebra.Matrix.MulVec
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Controllability-Based Design and Input Learning in ILC (`arXiv:2101.04345v1`)

This module formalizes Section V (trackable-reference synthesis and full-rank corollaries) and
Appendix A of Deyuan Meng and Yuxin Wu, *"From Control to Mathematics--Part I:
Controllability-Based Design for Iterative Methods in Solving Linear Equations"*
(`arXiv:2101.04345v1`, `tilc_s.tex`), under standard Lean axioms.

## Source correspondence

- `` (`\eqref{eq16}`–`\eqref{eq18}`, lines 543–586):
  `trackabilitySubspace_eq_controllabilitySubspace`, `uncontrollableError_eq_init`,
  `isTrackable_iff_forall_uncontrollableError_eq_zero`,
  `not_isTrackable_iff_forall_uncontrollableError_ne_zero`.
- `` (`\eqref{eq19}`–`\eqref{eq23}`, `\eqref{e15}`, lines 592–640):
  `hasReducedGainCondition_mul_F₁_transpose`, `exists_hasSubsystemGainCondition`,
  `exists_hasReducedGainCondition`, `controllableError_ilcInput_succ`,
  `controllableError_ilcInput_succ_of_isTrackable`,
  `controllableError_ilcInput_mul_F₁_transpose_succ`,
  `tendsto_trackingError_of_hasReducedGainCondition`,
  `tendsto_ilcOutput_of_hasReducedGainCondition`, `not_tendsto_ilcOutput_of_not_isTrackable`,
  `exists_gain_tendsto_ilcOutput_iff_isTrackable`, `exists_tendsto_ilcOutput_iff_isTrackable`.
- `` (`\eqref{eq24}`–`\eqref{eq27}`, lines 660–687) & Appendix A
  (`\eqref{eq28}`–`\eqref{eq37}`, lines 1716–1958): `learnedInputLimit`, `learnedInputSet`,
  `F₁_transpose_mul_G_ilcInput_sub_eq_pow`, `ilcOutput_ilcInput_sub_eq_H₁_mul_pow`,
  `ilcInput_sub_learnedInputLimit_eq`, `mulVec_K_mul_H₁_mul_inv_injective`,
  `tendsto_ilcInput_learnedInputLimit`, `convex_learnedInputSet`,
  `learnedInputSet_eq_solutionSet`, `forall_learnedInputSet_eq_singleton_iff_rank_eq`,
  `forall_learnedInputSet_eq_singleton_iff_eq_realizabilitySubspace_of_ne_zero`.
- `` & `` (`\eqref{eq38}`–`\eqref{eq41}`, lines 719–758):
  `fullRowRankInputLimit`, `fullRowRankLearnedSet`, `tendsto_ilcInput_of_isKStable`,
  `tendsto_ilcInput_of_isRealizable`, `forall_tendsto_ilcInput_iff_spectralRadius_lt_one`.

## Formalization Notes

In `tilc_s.tex` (`arXiv:2101.04345v1`), `` (`\eqref{eq27}`, lines 680–686) states
`learnedInputSet d K Y_d = {(Gᵀ * G)⁻¹ *ᵥ (Gᵀ *ᵥ Y_d)}` for all `Y_d ∈ trackabilitySubspace G` iff
`trackabilitySubspace G = realizabilitySubspace G` (citing `` in Appendix A line
1950). When `G = 0` and `q ≥ 1`, `trackabilitySubspace 0 = realizabilitySubspace 0 = ⊥`, yet `0`
is trackable and `learnedInputSet d K 0 = solutionSet 0 0 = Set.univ ≠ {0}`. Both the rank form
`forall_learnedInputSet_eq_singleton_iff_rank_eq` and the `G ≠ 0` subspace form
`forall_learnedInputSet_eq_singleton_iff_eq_realizabilitySubspace_of_ne_zero` are proved here.
-/

public section

namespace Papers.arxiv_2101_04345

open Filter Matrix
open scoped Topology

variable {p q m : ℕ} {G : Matrix (Fin p) (Fin q) ℝ}

/-- The trackability subspace coincides with the controllability subspace of the error system. -/
theorem trackabilitySubspace_eq_controllabilitySubspace (G : Matrix (Fin p) (Fin q) ℝ) :
    trackabilitySubspace G = controllabilitySubspace G := by
  rw [trackabilitySubspace_eq_range, controllabilitySubspace_eq_range]

/-- Projection of the tracking error onto the uncontrollable complement depends only on `Y_d`. -/
theorem uncontrollableError_eq_F₂_transpose_mulVec (d : ColumnSpaceDecomp G m)
    (Y_d : Fin p → ℝ) (U : Fin q → ℝ) :
    d.F₂ᵀ *ᵥ trackingError G Y_d U = d.F₂ᵀ *ᵥ Y_d := by
  rw [trackingError_apply, mulVec_sub, mulVec_mulVec, d.F₂_transpose_mul_G, zero_mulVec, sub_zero]

/-- The uncontrollable tracking-error component equals its initial value across all iterations. -/
theorem uncontrollableError_eq_init (d : ColumnSpaceDecomp G m) (Y_d : Fin p → ℝ)
    (U : ℕ → Fin q → ℝ) (k : ℕ) :
    d.F₂ᵀ *ᵥ trackingError G Y_d (U k) = d.F₂ᵀ *ᵥ trackingError G Y_d (U 0) := by
  rw [trackingError_succ_eq_errorState, F₂_transpose_mulVec_errorState_eq]

/-- `Y_d` is trackable iff the uncontrollable tracking-error component vanishes for all `k`. -/
theorem isTrackable_iff_forall_uncontrollableError_eq_zero (d : ColumnSpaceDecomp G m)
    (Y_d : Fin p → ℝ) (U : ℕ → Fin q → ℝ) :
    IsTrackable G Y_d ↔ ∀ k : ℕ, d.F₂ᵀ *ᵥ trackingError G Y_d (U k) = 0 := by
  simp_rw [uncontrollableError_eq_F₂_transpose_mulVec, isTrackable_iff_F₂_transpose_mulVec d]
  exact ⟨fun h _ ↦ h, fun h ↦ h 0⟩

/-- `Y_d` is untrackable iff the uncontrollable error component is nonzero for all `k`. -/
theorem not_isTrackable_iff_forall_uncontrollableError_ne_zero (d : ColumnSpaceDecomp G m)
    (Y_d : Fin p → ℝ) (U : ℕ → Fin q → ℝ) :
    ¬ IsTrackable G Y_d ↔ ∀ k : ℕ, d.F₂ᵀ *ᵥ trackingError G Y_d (U k) ≠ 0 := by
  simp_rw [uncontrollableError_eq_F₂_transpose_mulVec, isTrackable_iff_F₂_transpose_mulVec d]
  exact ⟨fun h _ ↦ h, fun h ↦ h 0⟩

private lemma tendsto_pow_mulVec_zero_of_spectralRadius_lt_one {n : ℕ}
    {N : Matrix (Fin n) (Fin n) ℝ}
    (hN : spectralRadius ℂ (N.map Complex.ofRealHom) < 1) (v : Fin n → ℝ) :
    Tendsto (fun k : ℕ ↦ N ^ k *ᵥ v) atTop (𝓝 0) := by
  have hK : IsKStable (1 : Matrix (Fin n) (Fin n) ℝ) (1 - N) :=
    isKStable_iff_spectralRadius_lt_one.2 (by simpa [sub_sub_cancel] using hN)
  have hpow : Tendsto (fun k : ℕ ↦ N ^ k) atTop (𝓝 0) := by
    simpa [isKStable_iff, sub_sub_cancel, Matrix.isSchurStable_iff] using hK
  have hcont : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M *ᵥ v) := by fun_prop
  simpa only [Function.comp_def, zero_mulVec] using (hcont.tendsto 0).comp hpow

/-- Designing `K = Khat * d.F₁ᵀ` reduces `HasReducedGainCondition` to
`HasSubsystemGainCondition d Khat`. -/
theorem hasReducedGainCondition_mul_F₁_transpose (d : ColumnSpaceDecomp G m)
    (Khat : Matrix (Fin q) (Fin m) ℝ) :
    HasReducedGainCondition d (Khat * d.F₁ᵀ) ↔ HasSubsystemGainCondition d Khat := by
  have hmul : d.F₁ᵀ * G * (Khat * d.F₁ᵀ) * d.H₁ = d.F₁ᵀ * G * Khat := by
    calc d.F₁ᵀ * G * (Khat * d.F₁ᵀ) * d.H₁ = d.F₁ᵀ * G * Khat * (d.F₁ᵀ * d.H₁) := by
          simp only [Matrix.mul_assoc]
      _ = d.F₁ᵀ * G * Khat := by rw [d.F₁_transpose_mul_H₁, Matrix.mul_one]
  rw [hasReducedGainCondition_iff, hasSubsystemGainCondition_iff, hmul]

/-- Universal existence of a reduced gain `Khat` satisfying `HasSubsystemGainCondition d Khat`. -/
theorem exists_hasSubsystemGainCondition (d : ColumnSpaceDecomp G m) :
    ∃ Khat : Matrix (Fin q) (Fin m) ℝ, HasSubsystemGainCondition d Khat := by
  obtain ⟨Khat, hKhat⟩ := exists_closedLoop_eq_of_rank_eq d.rank_F₁_transpose_mul_G 0
  refine ⟨Khat, hasSubsystemGainCondition_iff.2 ?_⟩
  have hzero : (1 - d.F₁ᵀ * G * Khat).map Complex.ofRealHom = 0 := by rw [hKhat]; ext; simp
  rw [hzero, spectrum.spectralRadius_zero]; exact zero_lt_one

/-- Universal existence of a P-type ILC gain `K` satisfying `HasReducedGainCondition d K`. -/
theorem exists_hasReducedGainCondition (d : ColumnSpaceDecomp G m) :
    ∃ K : Matrix (Fin q) (Fin p) ℝ, HasReducedGainCondition d K :=
  let ⟨Khat, hKhat⟩ := exists_hasSubsystemGainCondition d
  ⟨Khat * d.F₁ᵀ, (hasReducedGainCondition_mul_F₁_transpose d Khat).2 hKhat⟩

/-- Under `HasReducedGainCondition d K`, the reduced matrix `d.F₁ᵀ * G * K * d.H₁` is a unit. -/
theorem isUnit_F₁_transpose_mul_G_mul_K_mul_H₁ {d : ColumnSpaceDecomp G m}
    {K : Matrix (Fin q) (Fin p) ℝ} (hK : HasReducedGainCondition d K) :
    IsUnit (d.F₁ᵀ * G * K * d.H₁) := by
  simpa [sub_sub_cancel] using
    isUnit_one_sub_of_spectralRadius_lt_one (hasReducedGainCondition_iff.1 hK)

private lemma trackingError_ilcInput_succ (G : Matrix (Fin p) (Fin q) ℝ)
    (K : Matrix (Fin q) (Fin p) ℝ) (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) (k : ℕ) :
    trackingError G Y_d (ilcInput G K Y_d U₀ (k + 1)) =
      (1 - G * K) *ᵥ trackingError G Y_d (ilcInput G K Y_d U₀ k) := by
  rw [ilcInput_succ, trackingError_apply, mulVec_add, sub_add_eq_sub_sub,
    ← trackingError_apply G Y_d (ilcInput G K Y_d U₀ k), sub_mulVec, one_mulVec, mulVec_mulVec]

/-- One-step recursion for the controllable component of the tracking error under `ilcInput`. -/
theorem controllableError_ilcInput_succ (d : ColumnSpaceDecomp G m) (K : Matrix (Fin q) (Fin p) ℝ)
    (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) (k : ℕ) :
    d.F₁ᵀ *ᵥ trackingError G Y_d (ilcInput G K Y_d U₀ (k + 1)) =
      (1 - d.F₁ᵀ * G * K * d.H₁) *ᵥ (d.F₁ᵀ *ᵥ trackingError G Y_d (ilcInput G K Y_d U₀ k)) -
        (d.F₁ᵀ * G * K * d.H₂) *ᵥ (d.F₂ᵀ *ᵥ trackingError G Y_d (ilcInput G K Y_d U₀ k)) := by
  set Ek := trackingError G Y_d (ilcInput G K Y_d U₀ k)
  have hdecomp : Ek = d.H₁ *ᵥ (d.F₁ᵀ *ᵥ Ek) + d.H₂ *ᵥ (d.F₂ᵀ *ᵥ Ek) := by
    have h1 : (d.H₁ * d.F₁ᵀ + d.H₂ * d.F₂ᵀ) *ᵥ Ek = Ek := by rw [d.H₁_F₁_add_H₂_F₂, one_mulVec]
    simpa [add_mulVec, ← mulVec_mulVec] using h1.symm
  have hGK : d.F₁ᵀ *ᵥ ((G * K) *ᵥ Ek) =
      (d.F₁ᵀ * G * K * d.H₁) *ᵥ (d.F₁ᵀ *ᵥ Ek) + (d.F₁ᵀ * G * K * d.H₂) *ᵥ (d.F₂ᵀ *ᵥ Ek) := by
    conv_lhs => rw [hdecomp]
    simp only [mulVec_add, mulVec_mulVec, Matrix.mul_assoc]
  rw [trackingError_ilcInput_succ]
  change d.F₁ᵀ *ᵥ ((1 - G * K) *ᵥ Ek) =
    (1 - d.F₁ᵀ * G * K * d.H₁) *ᵥ (d.F₁ᵀ *ᵥ Ek) - (d.F₁ᵀ * G * K * d.H₂) *ᵥ (d.F₂ᵀ *ᵥ Ek)
  rw [sub_mulVec, one_mulVec, mulVec_sub, hGK, sub_mulVec, one_mulVec]; abel

/-- Autonomous controllable-error recursion under `ilcInput` for trackable desired references. -/
theorem controllableError_ilcInput_succ_of_isTrackable (d : ColumnSpaceDecomp G m)
    (K : Matrix (Fin q) (Fin p) ℝ) {Y_d : Fin p → ℝ} (hY : IsTrackable G Y_d)
    (U₀ : Fin q → ℝ) (k : ℕ) :
    d.F₁ᵀ *ᵥ trackingError G Y_d (ilcInput G K Y_d U₀ (k + 1)) =
      (1 - d.F₁ᵀ * G * K * d.H₁) *ᵥ (d.F₁ᵀ *ᵥ trackingError G Y_d (ilcInput G K Y_d U₀ k)) := by
  rw [controllableError_ilcInput_succ,
    (isTrackable_iff_forall_uncontrollableError_eq_zero d Y_d _).1 hY k, mulVec_zero, sub_zero]

private lemma controllableError_ilcInput_eq_pow (d : ColumnSpaceDecomp G m)
    (K : Matrix (Fin q) (Fin p) ℝ) {Y_d : Fin p → ℝ} (hY : IsTrackable G Y_d)
    (U₀ : Fin q → ℝ) (k : ℕ) :
    d.F₁ᵀ *ᵥ trackingError G Y_d (ilcInput G K Y_d U₀ k) =
      (1 - d.F₁ᵀ * G * K * d.H₁) ^ k *ᵥ (d.F₁ᵀ *ᵥ trackingError G Y_d U₀) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [controllableError_ilcInput_succ_of_isTrackable d K hY U₀ k, ih, pow_succ',
      ← mulVec_mulVec]

/-- Controllable-subsystem closed-loop error recursion when `K = Khat * d.F₁ᵀ`. -/
theorem controllableError_ilcInput_mul_F₁_transpose_succ (d : ColumnSpaceDecomp G m)
    (Khat : Matrix (Fin q) (Fin m) ℝ) (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) (k : ℕ) :
    d.F₁ᵀ *ᵥ trackingError G Y_d (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ (k + 1)) =
      (1 - d.F₁ᵀ * G * Khat) *ᵥ
        (d.F₁ᵀ *ᵥ trackingError G Y_d (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k)) := by
  have h1 : d.F₁ᵀ * G * (Khat * d.F₁ᵀ) * d.H₁ = d.F₁ᵀ * G * Khat := by
    calc d.F₁ᵀ * G * (Khat * d.F₁ᵀ) * d.H₁ = d.F₁ᵀ * G * Khat * (d.F₁ᵀ * d.H₁) := by
          simp only [Matrix.mul_assoc]
      _ = d.F₁ᵀ * G * Khat := by rw [d.F₁_transpose_mul_H₁, Matrix.mul_one]
  have h2 : d.F₁ᵀ * G * (Khat * d.F₁ᵀ) * d.H₂ = 0 := by
    calc d.F₁ᵀ * G * (Khat * d.F₁ᵀ) * d.H₂ = d.F₁ᵀ * G * Khat * (d.F₁ᵀ * d.H₂) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [d.F₁_transpose_mul_H₂, Matrix.mul_zero]
  rw [controllableError_ilcInput_succ, h1, h2, zero_mulVec, sub_zero]

/-- For trackable `Y_d` and gain `K` satisfying `HasReducedGainCondition d K`, the tracking error
under `ilcInput` converges to `0` from every initial input `U₀`. -/
theorem tendsto_trackingError_of_hasReducedGainCondition {d : ColumnSpaceDecomp G m}
    {K : Matrix (Fin q) (Fin p) ℝ} {Y_d : Fin p → ℝ} (hY : IsTrackable G Y_d)
    (hK : HasReducedGainCondition d K) (U₀ : Fin q → ℝ) :
    Tendsto (fun k ↦ trackingError G Y_d (ilcInput G K Y_d U₀ k)) atTop (𝓝 0) := by
  have heq : ∀ k : ℕ, trackingError G Y_d (ilcInput G K Y_d U₀ k) =
      d.H₁ *ᵥ ((1 - d.F₁ᵀ * G * K * d.H₁) ^ k *ᵥ (d.F₁ᵀ *ᵥ trackingError G Y_d U₀)) := fun k ↦ by
    set Ek := trackingError G Y_d (ilcInput G K Y_d U₀ k)
    have hnc : d.F₂ᵀ *ᵥ Ek = 0 :=
      (isTrackable_iff_forall_uncontrollableError_eq_zero d Y_d (ilcInput G K Y_d U₀)).1 hY k
    have h1 : (d.H₁ * d.F₁ᵀ + d.H₂ * d.F₂ᵀ) *ᵥ Ek = Ek := by rw [d.H₁_F₁_add_H₂_F₂, one_mulVec]
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hnc, mulVec_zero, add_zero] at h1
    rw [← h1, controllableError_ilcInput_eq_pow d K hY U₀ k]
  simp_rw [heq]
  have hlim := tendsto_pow_mulVec_zero_of_spectralRadius_lt_one (hasReducedGainCondition_iff.1 hK)
    (d.F₁ᵀ *ᵥ trackingError G Y_d U₀)
  have hcont : Continuous (fun v : Fin m → ℝ ↦ d.H₁ *ᵥ v) := by fun_prop
  simpa only [Function.comp_def, mulVec_zero] using (hcont.tendsto 0).comp hlim

/-- For trackable `Y_d` and gain `K` satisfying `HasReducedGainCondition d K`, the output sequence
`ilcOutput G (ilcInput G K Y_d U₀ k)` converges to `Y_d`. -/
theorem tendsto_ilcOutput_of_hasReducedGainCondition {d : ColumnSpaceDecomp G m}
    {K : Matrix (Fin q) (Fin p) ℝ} {Y_d : Fin p → ℝ} (hY : IsTrackable G Y_d)
    (hK : HasReducedGainCondition d K) (U₀ : Fin q → ℝ) :
    Tendsto (fun k ↦ ilcOutput G (ilcInput G K Y_d U₀ k)) atTop (𝓝 Y_d) := by
  have herr := tendsto_trackingError_of_hasReducedGainCondition hY hK U₀
  have hsub : ∀ k : ℕ, ilcOutput G (ilcInput G K Y_d U₀ k) =
      Y_d - trackingError G Y_d (ilcInput G K Y_d U₀ k) := fun k ↦ by
    rw [trackingError_apply, ilcOutput_apply, sub_sub_cancel]
  simp_rw [hsub]
  simpa only [sub_zero] using (tendsto_const_nhds (x := Y_d)).sub herr

/-- When `Y_d` is not trackable, no input sequence `U` can drive `ilcOutput G (U k)` to `Y_d`. -/
theorem not_tendsto_ilcOutput_of_not_isTrackable {Y_d : Fin p → ℝ} (hY : ¬ IsTrackable G Y_d)
    (U : ℕ → Fin q → ℝ) : ¬ Tendsto (fun k ↦ ilcOutput G (U k)) atTop (𝓝 Y_d) := by
  obtain ⟨d⟩ := exists_columnSpaceDecomp G
  intro hlim
  have hcont : Continuous (fun v : Fin p → ℝ ↦ d.F₂ᵀ *ᵥ (Y_d - v)) := by fun_prop
  have hproj := (hcont.tendsto Y_d).comp hlim
  have hconst : (fun v : Fin p → ℝ ↦ d.F₂ᵀ *ᵥ (Y_d - v)) ∘ (fun k ↦ ilcOutput G (U k)) =
      fun _ : ℕ ↦ d.F₂ᵀ *ᵥ Y_d := funext fun k ↦ by
    simpa [Function.comp, trackingError_apply, ilcOutput_apply] using
      uncontrollableError_eq_F₂_transpose_mulVec d Y_d (U k)
  rw [hconst, sub_self, mulVec_zero, tendsto_const_nhds_iff] at hproj
  exact hY ((isTrackable_iff_F₂_transpose_mulVec d).2 hproj)

/-- Necessary and sufficient condition for P-type ILC output tracking: some gain `K` drives the
output to `Y_d` from every initial input `U₀` iff `Y_d` is trackable. -/
theorem exists_gain_tendsto_ilcOutput_iff_isTrackable (G : Matrix (Fin p) (Fin q) ℝ)
    (Y_d : Fin p → ℝ) :
    (∃ K : Matrix (Fin q) (Fin p) ℝ, ∀ U₀ : Fin q → ℝ,
      Tendsto (fun k ↦ ilcOutput G (ilcInput G K Y_d U₀ k)) atTop (𝓝 Y_d)) ↔
      IsTrackable G Y_d := by
  refine ⟨fun ⟨K, hK⟩ ↦ by_contra fun hnot ↦
    not_tendsto_ilcOutput_of_not_isTrackable hnot _ (hK 0), fun hY ↦ ?_⟩
  obtain ⟨d⟩ := exists_columnSpaceDecomp G
  obtain ⟨K, hK⟩ := exists_hasReducedGainCondition d
  exact ⟨K, fun U₀ ↦ tendsto_ilcOutput_of_hasReducedGainCondition hY hK U₀⟩

/-- Arbitrary-input tracking characterization: some input sequence `U` drives `ilcOutput G (U k)`
to `Y_d` iff `Y_d` is trackable. -/
theorem exists_tendsto_ilcOutput_iff_isTrackable (G : Matrix (Fin p) (Fin q) ℝ)
    (Y_d : Fin p → ℝ) :
    (∃ U : ℕ → Fin q → ℝ, Tendsto (fun k ↦ ilcOutput G (U k)) atTop (𝓝 Y_d)) ↔
      IsTrackable G Y_d := by
  refine ⟨fun ⟨U, hU⟩ ↦ by_contra fun hnot ↦
    not_tendsto_ilcOutput_of_not_isTrackable hnot U hU, fun hY ↦ ?_⟩
  obtain ⟨K, hK⟩ := (exists_gain_tendsto_ilcOutput_iff_isTrackable G Y_d).2 hY
  exact ⟨ilcInput G K Y_d 0, hK 0⟩

/-- Asymptotic learned input `U_∞` generated by P-type ILC starting from initial input `U₀`. -/
noncomputable def learnedInputLimit (d : ColumnSpaceDecomp G m) (K : Matrix (Fin q) (Fin p) ℝ)
    (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) : Fin q → ℝ :=
  (1 - K * d.H₁ * (d.F₁ᵀ * G * K * d.H₁)⁻¹ * d.F₁ᵀ * G) *ᵥ U₀ +
    (K * d.H₁ * (d.F₁ᵀ * G * K * d.H₁)⁻¹ * d.F₁ᵀ) *ᵥ Y_d

/-- Unapplied definitional unfolding of `learnedInputLimit`. -/
theorem learnedInputLimit_def (d : ColumnSpaceDecomp G m) (K : Matrix (Fin q) (Fin p) ℝ)
    (Y_d : Fin p → ℝ) :
    learnedInputLimit d K Y_d =
      fun U₀ ↦ (1 - K * d.H₁ * (d.F₁ᵀ * G * K * d.H₁)⁻¹ * d.F₁ᵀ * G) *ᵥ U₀ +
        (K * d.H₁ * (d.F₁ᵀ * G * K * d.H₁)⁻¹ * d.F₁ᵀ) *ᵥ Y_d := by rfl

/-- Evaluation formula for `learnedInputLimit`. -/
@[simp, grind =]
theorem learnedInputLimit_apply (d : ColumnSpaceDecomp G m) (K : Matrix (Fin q) (Fin p) ℝ)
    (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) :
    learnedInputLimit d K Y_d U₀ =
      (1 - K * d.H₁ * (d.F₁ᵀ * G * K * d.H₁)⁻¹ * d.F₁ᵀ * G) *ᵥ U₀ +
        (K * d.H₁ * (d.F₁ᵀ * G * K * d.H₁)⁻¹ * d.F₁ᵀ) *ᵥ Y_d := by rfl

/-- Set of all asymptotic inputs learned by P-type ILC as `U₀` ranges over `Fin q → ℝ`. -/
def learnedInputSet (d : ColumnSpaceDecomp G m) (K : Matrix (Fin q) (Fin p) ℝ)
    (Y_d : Fin p → ℝ) : Set (Fin q → ℝ) :=
  { U | ∃ U₀ : Fin q → ℝ, U = learnedInputLimit d K Y_d U₀ }

/-- Definitional unfolding of `learnedInputSet`. -/
theorem learnedInputSet_def (d : ColumnSpaceDecomp G m) (K : Matrix (Fin q) (Fin p) ℝ)
    (Y_d : Fin p → ℝ) :
    learnedInputSet d K Y_d = { U | ∃ U₀ : Fin q → ℝ, U = learnedInputLimit d K Y_d U₀ } := by rfl

/-- Membership characterization for `learnedInputSet`. -/
@[simp, grind =]
theorem mem_learnedInputSet_iff {d : ColumnSpaceDecomp G m} {K : Matrix (Fin q) (Fin p) ℝ}
    {Y_d : Fin p → ℝ} {U : Fin q → ℝ} :
    U ∈ learnedInputSet d K Y_d ↔ ∃ U₀ : Fin q → ℝ, U = learnedInputLimit d K Y_d U₀ := by rfl

/-- Closed-form power decay of `d.F₁ᵀ *ᵥ (G *ᵥ U_k) - d.F₁ᵀ *ᵥ Y_d` for trackable `Y_d`. -/
theorem F₁_transpose_mul_G_ilcInput_sub_eq_pow {d : ColumnSpaceDecomp G m}
    (K : Matrix (Fin q) (Fin p) ℝ) {Y_d : Fin p → ℝ} (hY : IsTrackable G Y_d)
    (U₀ : Fin q → ℝ) (k : ℕ) :
    d.F₁ᵀ *ᵥ (G *ᵥ ilcInput G K Y_d U₀ k) - d.F₁ᵀ *ᵥ Y_d =
      (1 - d.F₁ᵀ * G * K * d.H₁) ^ k *ᵥ (d.F₁ᵀ *ᵥ (G *ᵥ U₀) - d.F₁ᵀ *ᵥ Y_d) := by
  have hneg : ∀ U : Fin q → ℝ,
      d.F₁ᵀ *ᵥ (G *ᵥ U) - d.F₁ᵀ *ᵥ Y_d = -(d.F₁ᵀ *ᵥ trackingError G Y_d U) := fun U ↦ by
    rw [trackingError_apply, mulVec_sub, neg_sub]
  rw [hneg, hneg, controllableError_ilcInput_eq_pow d K hY U₀ k, mulVec_neg]

private lemma H₁_mulVec_F₁_transpose_mulVec_G (d : ColumnSpaceDecomp G m) (U : Fin q → ℝ) :
    d.H₁ *ᵥ (d.F₁ᵀ *ᵥ (G *ᵥ U)) = G *ᵥ U := by
  rw [mulVec_mulVec, mulVec_mulVec, d.H₁_mul_F₁_transpose_mul_G]

/-- Output residual decomposition for `ilcOutput G (ilcInput G K Y_d U₀ k) - Y_d` when `Y_d` is
trackable. -/
theorem ilcOutput_ilcInput_sub_eq_H₁_mul_pow {d : ColumnSpaceDecomp G m}
    (K : Matrix (Fin q) (Fin p) ℝ) {Y_d : Fin p → ℝ} (hY : IsTrackable G Y_d)
    (U₀ : Fin q → ℝ) (k : ℕ) :
    ilcOutput G (ilcInput G K Y_d U₀ k) - Y_d =
      d.H₁ *ᵥ ((1 - d.F₁ᵀ * G * K * d.H₁) ^ k *ᵥ (d.F₁ᵀ *ᵥ (G *ᵥ U₀) - d.F₁ᵀ *ᵥ Y_d)) := by
  rw [← F₁_transpose_mul_G_ilcInput_sub_eq_pow K hY U₀ k, mulVec_sub,
    H₁_mulVec_F₁_transpose_mulVec_G d, ilcOutput_apply,
    (isTrackable_iff_H₁_mul_F₁_transpose_mulVec d).1 hY]

private lemma proj_complement_mul_K_mul_H₁ {d : ColumnSpaceDecomp G m}
    {K : Matrix (Fin q) (Fin p) ℝ} (hM : IsUnit (d.F₁ᵀ * G * K * d.H₁)) :
    (1 - K * d.H₁ * (d.F₁ᵀ * G * K * d.H₁)⁻¹ * d.F₁ᵀ * G) * (K * d.H₁) = 0 := by
  set M := d.F₁ᵀ * G * K * d.H₁
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 hM
  calc (1 - K * d.H₁ * M⁻¹ * d.F₁ᵀ * G) * (K * d.H₁)
      = K * d.H₁ - K * d.H₁ * (M⁻¹ * M) := by
        rw [Matrix.sub_mul, Matrix.one_mul]; simp only [M, Matrix.mul_assoc]
    _ = 0 := by rw [Matrix.nonsing_inv_mul M hdet, Matrix.mul_one, sub_self]

/-- Coordinate-free iteration-error identity relating `ilcInput G K Y_d U₀ k` and
`learnedInputLimit d K Y_d U₀` when `Y_d` is trackable and `d.F₁ᵀ * G * K * d.H₁` is a unit. -/
theorem ilcInput_sub_learnedInputLimit_eq {d : ColumnSpaceDecomp G m}
    {K : Matrix (Fin q) (Fin p) ℝ} {Y_d : Fin p → ℝ} (hY : IsTrackable G Y_d)
    (hM : IsUnit (d.F₁ᵀ * G * K * d.H₁)) (U₀ : Fin q → ℝ) (k : ℕ) :
    ilcInput G K Y_d U₀ k - learnedInputLimit d K Y_d U₀ =
      (K * d.H₁ * (d.F₁ᵀ * G * K * d.H₁)⁻¹) *ᵥ
        ((1 - d.F₁ᵀ * G * K * d.H₁) ^ k *ᵥ (d.F₁ᵀ *ᵥ (G *ᵥ U₀) - d.F₁ᵀ *ᵥ Y_d)) := by
  set Ω₁ := K * d.H₁ * (d.F₁ᵀ * G * K * d.H₁)⁻¹
  set P := 1 - K * d.H₁ * (d.F₁ᵀ * G * K * d.H₁)⁻¹ * d.F₁ᵀ * G
  have hPK : P * (K * d.H₁) = 0 := proj_complement_mul_K_mul_H₁ hM
  have hinv_k : ∀ j : ℕ, P *ᵥ ilcInput G K Y_d U₀ j = P *ᵥ U₀ := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      have herr : trackingError G Y_d (ilcInput G K Y_d U₀ j) =
          d.H₁ *ᵥ (d.F₁ᵀ *ᵥ Y_d - d.F₁ᵀ *ᵥ (G *ᵥ ilcInput G K Y_d U₀ j)) := by
        rw [trackingError_apply, mulVec_sub, (isTrackable_iff_H₁_mul_F₁_transpose_mulVec d).1 hY,
          H₁_mulVec_F₁_transpose_mulVec_G d]
      rw [ilcInput_succ, mulVec_add, ih, herr, mulVec_mulVec _ K d.H₁,
        mulVec_mulVec _ P (K * d.H₁), hPK, zero_mulVec, add_zero]
  have hsplit : ∀ U : Fin q → ℝ, U = P *ᵥ U + Ω₁ *ᵥ (d.F₁ᵀ *ᵥ (G *ᵥ U)) := fun U ↦ by
    calc U = (P + Ω₁ * d.F₁ᵀ * G) *ᵥ U := by rw [sub_add_cancel 1 (Ω₁ * d.F₁ᵀ * G), one_mulVec]
      _ = P *ᵥ U + Ω₁ *ᵥ (d.F₁ᵀ *ᵥ (G *ᵥ U)) := by
        rw [add_mulVec, ← mulVec_mulVec U (Ω₁ * d.F₁ᵀ) G, ← mulVec_mulVec _ Ω₁ d.F₁ᵀ]
  rw [← F₁_transpose_mul_G_ilcInput_sub_eq_pow K hY U₀ k, learnedInputLimit_apply]
  change ilcInput G K Y_d U₀ k - (P *ᵥ U₀ + (Ω₁ * d.F₁ᵀ) *ᵥ Y_d) =
    Ω₁ *ᵥ (d.F₁ᵀ *ᵥ (G *ᵥ ilcInput G K Y_d U₀ k) - d.F₁ᵀ *ᵥ Y_d)
  conv_lhs => rw [hsplit (ilcInput G K Y_d U₀ k), hinv_k k]
  rw [← mulVec_mulVec Y_d Ω₁ d.F₁ᵀ, mulVec_sub]; abel

/-- Injectivity of `(K * d.H₁ * (d.F₁ᵀ * G * K * d.H₁)⁻¹).mulVec` when `d.F₁ᵀ * G * K * d.H₁` is a
unit. -/
theorem mulVec_K_mul_H₁_mul_inv_injective {d : ColumnSpaceDecomp G m}
    {K : Matrix (Fin q) (Fin p) ℝ} (hM : IsUnit (d.F₁ᵀ * G * K * d.H₁)) :
    Function.Injective (K * d.H₁ * (d.F₁ᵀ * G * K * d.H₁)⁻¹).mulVec := by
  set M := d.F₁ᵀ * G * K * d.H₁
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 hM
  have hleft : (d.F₁ᵀ * G) * (K * d.H₁ * M⁻¹) = 1 := by
    calc (d.F₁ᵀ * G) * (K * d.H₁ * M⁻¹) = M * M⁻¹ := by simp only [M, Matrix.mul_assoc]
      _ = 1 := Matrix.mul_nonsing_inv M hdet
  intro x y hxy
  have h1 : (d.F₁ᵀ * G) *ᵥ ((K * d.H₁ * M⁻¹) *ᵥ x) = (d.F₁ᵀ * G) *ᵥ ((K * d.H₁ * M⁻¹) *ᵥ y) :=
    congrArg (d.F₁ᵀ * G).mulVec hxy
  rwa [mulVec_mulVec, mulVec_mulVec, hleft, one_mulVec, one_mulVec] at h1

/-- Under `IsTrackable G Y_d` and `HasReducedGainCondition d K`, `ilcInput G K Y_d U₀` converges
to `learnedInputLimit d K Y_d U₀`. -/
theorem tendsto_ilcInput_learnedInputLimit {d : ColumnSpaceDecomp G m}
    {K : Matrix (Fin q) (Fin p) ℝ} {Y_d : Fin p → ℝ} (hY : IsTrackable G Y_d)
    (hK : HasReducedGainCondition d K) (U₀ : Fin q → ℝ) :
    Tendsto (ilcInput G K Y_d U₀) atTop (𝓝 (learnedInputLimit d K Y_d U₀)) := by
  have hM := isUnit_F₁_transpose_mul_G_mul_K_mul_H₁ hK
  have heq : ilcInput G K Y_d U₀ = fun k ↦ learnedInputLimit d K Y_d U₀ +
      (K * d.H₁ * (d.F₁ᵀ * G * K * d.H₁)⁻¹) *ᵥ
        ((1 - d.F₁ᵀ * G * K * d.H₁) ^ k *ᵥ (d.F₁ᵀ *ᵥ (G *ᵥ U₀) - d.F₁ᵀ *ᵥ Y_d)) :=
    funext fun k ↦ by rw [← ilcInput_sub_learnedInputLimit_eq hY hM U₀ k, add_sub_cancel]
  rw [heq]
  have hlim := tendsto_pow_mulVec_zero_of_spectralRadius_lt_one (hasReducedGainCondition_iff.1 hK)
    (d.F₁ᵀ *ᵥ (G *ᵥ U₀) - d.F₁ᵀ *ᵥ Y_d)
  have hcont : Continuous (fun v : Fin m → ℝ ↦
      learnedInputLimit d K Y_d U₀ + (K * d.H₁ * (d.F₁ᵀ * G * K * d.H₁)⁻¹) *ᵥ v) := by fun_prop
  simpa only [Function.comp_def, mulVec_zero, add_zero] using (hcont.tendsto 0).comp hlim

private lemma convex_range_affine_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) :
    Convex ℝ { u | ∃ u₀ : Fin n → ℝ, u = A *ᵥ u₀ + c } := by
  rintro _ ⟨u₁, rfl⟩ _ ⟨u₂, rfl⟩ a b _ _ hab
  refine ⟨a • u₁ + b • u₂, ?_⟩
  rw [mulVec_add, mulVec_smul, mulVec_smul]
  calc a • (A *ᵥ u₁ + c) + b • (A *ᵥ u₂ + c)
      = a • (A *ᵥ u₁) + b • (A *ᵥ u₂) + (a + b) • c := by rw [smul_add, smul_add, add_smul]; abel
    _ = a • (A *ᵥ u₁) + b • (A *ᵥ u₂) + c := by rw [hab, one_smul]

/-- The set `learnedInputSet d K Y_d` of asymptotic inputs learned by P-type ILC is convex. -/
theorem convex_learnedInputSet (d : ColumnSpaceDecomp G m) (K : Matrix (Fin q) (Fin p) ℝ)
    (Y_d : Fin p → ℝ) : Convex ℝ (learnedInputSet d K Y_d) := by
  simpa only [learnedInputSet_def, learnedInputLimit_apply] using
    convex_range_affine_mulVec (1 - K * d.H₁ * (d.F₁ᵀ * G * K * d.H₁)⁻¹ * d.F₁ᵀ * G)
      ((K * d.H₁ * (d.F₁ᵀ * G * K * d.H₁)⁻¹ * d.F₁ᵀ) *ᵥ Y_d)

/-- For every trackable reference `Y_d` and stabilizing gain `K`, `learnedInputSet d K Y_d`
coincides with the full LAE solution set `solutionSet G Y_d`. -/
theorem learnedInputSet_eq_solutionSet {d : ColumnSpaceDecomp G m} {K : Matrix (Fin q) (Fin p) ℝ}
    {Y_d : Fin p → ℝ} (hY : IsTrackable G Y_d) (hK : HasReducedGainCondition d K) :
    learnedInputSet d K Y_d = solutionSet G Y_d := by
  set M := d.F₁ᵀ * G * K * d.H₁
  have hdet := (Matrix.isUnit_iff_isUnit_det M).1 (isUnit_F₁_transpose_mul_G_mul_K_mul_H₁ hK)
  ext χ; rw [mem_learnedInputSet_iff, mem_solutionSet_iff]
  refine ⟨?_, fun hχ ↦ ⟨χ, ?_⟩⟩
  · rintro ⟨U₀, rfl⟩; rw [learnedInputLimit_apply]
    have h1 : (d.F₁ᵀ * G) * (1 - K * d.H₁ * M⁻¹ * d.F₁ᵀ * G) = 0 := by
      calc (d.F₁ᵀ * G) * (1 - K * d.H₁ * M⁻¹ * d.F₁ᵀ * G)
          = d.F₁ᵀ * G - M * M⁻¹ * (d.F₁ᵀ * G) := by
            rw [Matrix.mul_sub, Matrix.mul_one]; simp only [M, Matrix.mul_assoc]
        _ = 0 := by rw [Matrix.mul_nonsing_inv M hdet, Matrix.one_mul, sub_self]
    have h2 : (d.F₁ᵀ * G) * (K * d.H₁ * M⁻¹ * d.F₁ᵀ) = d.F₁ᵀ := by
      calc (d.F₁ᵀ * G) * (K * d.H₁ * M⁻¹ * d.F₁ᵀ) = M * M⁻¹ * d.F₁ᵀ := by
            simp only [M, Matrix.mul_assoc]
        _ = d.F₁ᵀ := by rw [Matrix.mul_nonsing_inv M hdet, Matrix.one_mul]
    rw [← H₁_mulVec_F₁_transpose_mulVec_G d, mulVec_mulVec _ d.F₁ᵀ G, mulVec_add,
      mulVec_mulVec, mulVec_mulVec, h1, h2, zero_mulVec, zero_add]
    exact (isTrackable_iff_H₁_mul_F₁_transpose_mulVec d).1 hY
  · rw [learnedInputLimit_apply, ← hχ, sub_mulVec, one_mulVec,
      ← mulVec_mulVec χ (K * d.H₁ * M⁻¹ * d.F₁ᵀ) G]; abel

/-- When `G` has full column rank `G.rank = q`, the Gram matrix `Gᵀ * G` is a unit. -/
theorem isUnit_transpose_mul_self_of_rank_eq (hG : G.rank = q) : IsUnit (Gᵀ * G) := by
  have hcard : G.rank = Fintype.card (Fin q) := by simpa using hG
  simpa using (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card G).2 hcard

private lemma solutionSet_eq_singleton_of_rank_eq (hG : G.rank = q) {Y_d : Fin p → ℝ}
    (hY : IsTrackable G Y_d) : solutionSet G Y_d = {(Gᵀ * G)⁻¹ *ᵥ (Gᵀ *ᵥ Y_d)} := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_transpose_mul_self_of_rank_eq hG)
  have huniq : ∀ U : Fin q → ℝ, G *ᵥ U = Y_d → U = (Gᵀ * G)⁻¹ *ᵥ (Gᵀ *ᵥ Y_d) := fun U hU ↦ by
    calc U = ((Gᵀ * G)⁻¹ * (Gᵀ * G)) *ᵥ U := by rw [Matrix.nonsing_inv_mul _ hdet, one_mulVec]
      _ = (Gᵀ * G)⁻¹ *ᵥ (Gᵀ *ᵥ Y_d) := by
        rw [← mulVec_mulVec U (Gᵀ * G)⁻¹ (Gᵀ * G), ← mulVec_mulVec U Gᵀ G, hU]
  obtain ⟨U_d, hUd⟩ := isTrackable_iff.1 hY
  ext U; rw [mem_solutionSet_iff, Set.mem_singleton_iff]
  exact ⟨huniq U, fun h ↦ by rw [h, ← huniq U_d hUd, hUd]⟩

/-- `learnedInputSet d K Y_d` equals `{(Gᵀ * G)⁻¹ *ᵥ (Gᵀ *ᵥ Y_d)}` for all trackable `Y_d` iff
`G.rank = q`. -/
theorem forall_learnedInputSet_eq_singleton_iff_rank_eq {d : ColumnSpaceDecomp G m}
    {K : Matrix (Fin q) (Fin p) ℝ} (hK : HasReducedGainCondition d K) :
    (∀ Y_d : Fin p → ℝ, IsTrackable G Y_d →
      learnedInputSet d K Y_d = {(Gᵀ * G)⁻¹ *ᵥ (Gᵀ *ᵥ Y_d)}) ↔ G.rank = q := by
  refine ⟨fun h ↦ ?_, fun hG Y_d hY ↦ ?_⟩
  · have h0 : IsTrackable G 0 := isTrackable_iff.2 ⟨0, mulVec_zero G⟩
    have hsol0 : solutionSet G 0 = {0} := by
      rw [← learnedInputSet_eq_solutionSet h0 hK, h 0 h0]; simp
    have hinj : Function.Injective G.mulVec := fun U₁ U₂ h12 ↦ by
      have hsub : U₁ - U₂ ∈ solutionSet G 0 := by
        rw [mem_solutionSet_iff, mulVec_sub, h12, sub_self]
      rwa [hsol0, Set.mem_singleton_iff, sub_eq_zero] at hsub
    simpa using (rank_eq_card_iff_mulVec_injective G).2 hinj
  · rw [learnedInputSet_eq_solutionSet hY hK, solutionSet_eq_singleton_of_rank_eq hG hY]

/-- When `G ≠ 0`, `learnedInputSet d K Y_d` equals `{(Gᵀ * G)⁻¹ *ᵥ (Gᵀ *ᵥ Y_d)}` for all trackable
`Y_d` iff `trackabilitySubspace G = realizabilitySubspace G`. -/
theorem forall_learnedInputSet_eq_singleton_iff_eq_realizabilitySubspace_of_ne_zero
    {d : ColumnSpaceDecomp G m} {K : Matrix (Fin q) (Fin p) ℝ} (hG : G ≠ 0)
    (hK : HasReducedGainCondition d K) :
    (∀ Y_d : Fin p → ℝ, IsTrackable G Y_d →
      learnedInputSet d K Y_d = {(Gᵀ * G)⁻¹ *ᵥ (Gᵀ *ᵥ Y_d)}) ↔
      trackabilitySubspace G = realizabilitySubspace G :=
  (forall_learnedInputSet_eq_singleton_iff_rank_eq hK).trans <|
    (realizabilitySubspace_eq_trackabilitySubspace_iff_of_ne_zero hG).symm.trans
      ⟨Eq.symm, Eq.symm⟩

/-- Asymptotic learned input in the full-row-rank regime `G.rank = p`. -/
noncomputable def fullRowRankInputLimit (G : Matrix (Fin p) (Fin q) ℝ)
    (K : Matrix (Fin q) (Fin p) ℝ) (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) : Fin q → ℝ :=
  (1 - K * (G * K)⁻¹ * G) *ᵥ U₀ + (K * (G * K)⁻¹) *ᵥ Y_d

/-- Unapplied definitional unfolding of `fullRowRankInputLimit`. -/
theorem fullRowRankInputLimit_def (G : Matrix (Fin p) (Fin q) ℝ) (K : Matrix (Fin q) (Fin p) ℝ)
    (Y_d : Fin p → ℝ) : fullRowRankInputLimit G K Y_d =
      fun U₀ ↦ (1 - K * (G * K)⁻¹ * G) *ᵥ U₀ + (K * (G * K)⁻¹) *ᵥ Y_d := by rfl

/-- Evaluation formula for `fullRowRankInputLimit`. -/
@[simp, grind =]
theorem fullRowRankInputLimit_apply (G : Matrix (Fin p) (Fin q) ℝ) (K : Matrix (Fin q) (Fin p) ℝ)
    (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) : fullRowRankInputLimit G K Y_d U₀ =
      (1 - K * (G * K)⁻¹ * G) *ᵥ U₀ + (K * (G * K)⁻¹) *ᵥ Y_d := by rfl

/-- Set of asymptotic inputs learned by P-type ILC in the full-row-rank regime `G.rank = p`. -/
def fullRowRankLearnedSet (G : Matrix (Fin p) (Fin q) ℝ) (K : Matrix (Fin q) (Fin p) ℝ)
    (Y_d : Fin p → ℝ) : Set (Fin q → ℝ) :=
  { U | ∃ U₀ : Fin q → ℝ, U = fullRowRankInputLimit G K Y_d U₀ }

/-- Definitional unfolding of `fullRowRankLearnedSet`. -/
theorem fullRowRankLearnedSet_def (G : Matrix (Fin p) (Fin q) ℝ) (K : Matrix (Fin q) (Fin p) ℝ)
    (Y_d : Fin p → ℝ) : fullRowRankLearnedSet G K Y_d =
      { U | ∃ U₀ : Fin q → ℝ, U = fullRowRankInputLimit G K Y_d U₀ } := by rfl

/-- Membership characterization for `fullRowRankLearnedSet`. -/
@[simp, grind =]
theorem mem_fullRowRankLearnedSet_iff {G : Matrix (Fin p) (Fin q) ℝ}
    {K : Matrix (Fin q) (Fin p) ℝ} {Y_d : Fin p → ℝ} {U : Fin q → ℝ} :
    U ∈ fullRowRankLearnedSet G K Y_d ↔
      ∃ U₀ : Fin q → ℝ, U = fullRowRankInputLimit G K Y_d U₀ := by rfl

/-- Convexity of `fullRowRankLearnedSet G K Y_d`. -/
theorem convex_fullRowRankLearnedSet (G : Matrix (Fin p) (Fin q) ℝ) (K : Matrix (Fin q) (Fin p) ℝ)
    (Y_d : Fin p → ℝ) : Convex ℝ (fullRowRankLearnedSet G K Y_d) := by
  simpa only [fullRowRankLearnedSet_def, fullRowRankInputLimit_apply] using
    convex_range_affine_mulVec (1 - K * (G * K)⁻¹ * G) ((K * (G * K)⁻¹) *ᵥ Y_d)

section ImplicitGK
variable {G : Matrix (Fin p) (Fin q) ℝ} {K : Matrix (Fin q) (Fin p) ℝ}

private def fullRowRankDecomp (hG : G.rank = p) : ColumnSpaceDecomp G p where
  rank_eq := hG
  H₁ := 1; H₂ := 0; F₁ := 1; F₂ := 0
  range_H₁ := by
    rw [← trackabilitySubspace_eq_range G, (trackabilitySubspace_eq_top_iff G).2 hG,
      LinearMap.range_eq_top]
    exact fun y ↦ ⟨y, one_mulVec y⟩
  F₁_transpose_mul_H₁ := by simp
  F₁_transpose_mul_H₂ := by simp
  F₂_transpose_mul_H₁ := by simp
  F₂_transpose_mul_H₂ := by
    have : IsEmpty (Fin (p - p)) := by rw [Nat.sub_self]; infer_instance
    exact Subsingleton.elim _ _
  H₁_F₁_add_H₂_F₂ := by simp

private lemma learnedInputLimit_fullRowRankDecomp (hG : G.rank = p)
    (K : Matrix (Fin q) (Fin p) ℝ) (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) :
    learnedInputLimit (fullRowRankDecomp hG) K Y_d U₀ = fullRowRankInputLimit G K Y_d U₀ := by
  simp [learnedInputLimit_apply, fullRowRankInputLimit_apply, fullRowRankDecomp]

private lemma hasReducedGainCondition_fullRowRankDecomp (hG : G.rank = p) (hK : IsKStable G K) :
    HasReducedGainCondition (fullRowRankDecomp hG) K := by
  rw [hasReducedGainCondition_iff]
  simpa [fullRowRankDecomp] using isKStable_iff_spectralRadius_lt_one.1 hK

/-- Under `IsKStable G K`, `fullRowRankLearnedSet G K Y_d` equals `solutionSet G Y_d`. -/
theorem fullRowRankLearnedSet_eq_solutionSet (hK : IsKStable G K) (Y_d : Fin p → ℝ) :
    fullRowRankLearnedSet G K Y_d = solutionSet G Y_d := by
  have hG : G.rank = p := rank_eq_of_isKStable hK
  have hY : HasTrackabilityProperty G := (hasTrackabilityProperty_iff_rank_eq G).2 hG
  have hset : fullRowRankLearnedSet G K Y_d = learnedInputSet (fullRowRankDecomp hG) K Y_d := by
    ext U; simp_rw [mem_fullRowRankLearnedSet_iff, mem_learnedInputSet_iff,
      learnedInputLimit_fullRowRankDecomp hG]
  rw [hset, learnedInputSet_eq_solutionSet (hasTrackabilityProperty_iff.1 hY Y_d)
    (hasReducedGainCondition_fullRowRankDecomp hG hK)]

/-- Under `IsKStable G K`, `ilcInput G K Y_d U₀` converges to the full-row-rank learned input. -/
theorem tendsto_ilcInput_of_isKStable (hK : IsKStable G K) (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) :
    Tendsto (ilcInput G K Y_d U₀) atTop (𝓝 (fullRowRankInputLimit G K Y_d U₀)) := by
  have hG : G.rank = p := rank_eq_of_isKStable hK
  have hY : HasTrackabilityProperty G := (hasTrackabilityProperty_iff_rank_eq G).2 hG
  rw [← learnedInputLimit_fullRowRankDecomp hG]
  exact tendsto_ilcInput_learnedInputLimit (hasTrackabilityProperty_iff.1 hY Y_d)
    (hasReducedGainCondition_fullRowRankDecomp hG hK) U₀

/-- Under `IsKStable G K`, the ILC output converges to any desired reference `Y_d`. -/
theorem tendsto_ilcOutput_of_isKStable (hK : IsKStable G K) (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) :
    Tendsto (fun k ↦ ilcOutput G (ilcInput G K Y_d U₀ k)) atTop (𝓝 Y_d) := by
  have hG : G.rank = p := rank_eq_of_isKStable hK
  have hY : HasTrackabilityProperty G := (hasTrackabilityProperty_iff_rank_eq G).2 hG
  exact tendsto_ilcOutput_of_hasReducedGainCondition (hasTrackabilityProperty_iff.1 hY Y_d)
    (hasReducedGainCondition_fullRowRankDecomp hG hK) U₀

/-- When `G.rank = p`, there exists a $k$-stabilizing gain `K` achieving universal output tracking
and input convergence into the convex solution set `fullRowRankLearnedSet G K Y_d`. -/
theorem exists_isKStable_and_tendsto_of_rank_eq (hG : G.rank = p) :
    ∃ K : Matrix (Fin q) (Fin p) ℝ, IsKStable G K ∧
      ∀ Y_d : Fin p → ℝ, Convex ℝ (fullRowRankLearnedSet G K Y_d) ∧
        fullRowRankLearnedSet G K Y_d = solutionSet G Y_d ∧ ∀ U₀ : Fin q → ℝ,
          Tendsto (fun k ↦ ilcOutput G (ilcInput G K Y_d U₀ k)) atTop (𝓝 Y_d) ∧
            Tendsto (ilcInput G K Y_d U₀) atTop (𝓝 (fullRowRankInputLimit G K Y_d U₀)) :=
  let ⟨K, hK⟩ := isKStabilizable_iff.1 (isKStabilizable_of_rank_eq hG)
  ⟨K, hK, fun Y_d ↦ ⟨convex_fullRowRankLearnedSet G K Y_d,
    fullRowRankLearnedSet_eq_solutionSet hK Y_d, fun U₀ ↦
      ⟨tendsto_ilcOutput_of_isKStable hK Y_d U₀, tendsto_ilcInput_of_isKStable hK Y_d U₀⟩⟩⟩

/-- Input-error recursion `U_d - U_{k+1} = (1 - K * G) *ᵥ (U_d - U_k)` when `G *ᵥ U_d = Y_d`. -/
theorem sub_ilcInput_succ (K : Matrix (Fin q) (Fin p) ℝ) {Y_d : Fin p → ℝ} {U_d : Fin q → ℝ}
    (hU : G *ᵥ U_d = Y_d) (U₀ : Fin q → ℝ) (k : ℕ) :
    U_d - ilcInput G K Y_d U₀ (k + 1) = (1 - K * G) *ᵥ (U_d - ilcInput G K Y_d U₀ k) := by
  rw [ilcInput_succ, trackingError_apply, ← hU, ← mulVec_sub, mulVec_mulVec _ K G, sub_mulVec,
    one_mulVec]; abel

/-- Power formula `U_d - U_k = (1 - K * G) ^ k *ᵥ (U_d - U₀)` when `G *ᵥ U_d = Y_d`. -/
theorem sub_ilcInput_eq_pow (K : Matrix (Fin q) (Fin p) ℝ) {Y_d : Fin p → ℝ} {U_d : Fin q → ℝ}
    (hU : G *ᵥ U_d = Y_d) (U₀ : Fin q → ℝ) (k : ℕ) :
    U_d - ilcInput G K Y_d U₀ k = (1 - K * G) ^ k *ᵥ (U_d - U₀) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sub_ilcInput_succ K hU U₀ k, ih, pow_succ', ← mulVec_mulVec]

/-- When `G.rank = q`, there exists `K` with `spectralRadius ℂ ((1 - K * G).map _) < 1`. -/
theorem exists_spectralRadius_one_sub_mul_lt_one_of_rank_eq (hG : G.rank = q) :
    ∃ K : Matrix (Fin q) (Fin p) ℝ, spectralRadius ℂ ((1 - K * G).map Complex.ofRealHom) < 1 := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_transpose_mul_self_of_rank_eq hG)
  refine ⟨(Gᵀ * G)⁻¹ * Gᵀ, ?_⟩
  have hKG : ((Gᵀ * G)⁻¹ * Gᵀ) * G = 1 := by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet]
  have hzero : (1 - ((Gᵀ * G)⁻¹ * Gᵀ) * G).map Complex.ofRealHom = 0 := by
    rw [hKG, sub_self]; ext; simp
  rw [hzero, spectrum.spectralRadius_zero]; exact zero_lt_one

/-- Necessary and sufficient spectral-radius condition for P-type ILC input convergence to a
solution `U_d` of `G *ᵥ U_d = Y_d` from all initial inputs `U₀`. -/
theorem forall_tendsto_ilcInput_iff_spectralRadius_lt_one {Y_d : Fin p → ℝ} {U_d : Fin q → ℝ}
    (hU : G *ᵥ U_d = Y_d) :
    (∀ U₀ : Fin q → ℝ, Tendsto (ilcInput G K Y_d U₀) atTop (𝓝 U_d)) ↔
      spectralRadius ℂ ((1 - K * G).map Complex.ofRealHom) < 1 := by
  rw [← isKStable_iff_spectralRadius_lt_one (G := K) (K := G), isKStable_iff,
    Matrix.isSchurStable_iff]
  refine ⟨fun h ↦ ?_, fun hpow U₀ ↦ ?_⟩
  · have hvec : ∀ v : Fin q → ℝ, Tendsto (fun k : ℕ ↦ (1 - K * G) ^ k *ᵥ v) atTop (𝓝 0) :=
      fun v ↦ by
        have heq : ∀ k : ℕ, (1 - K * G) ^ k *ᵥ v = U_d - ilcInput G K Y_d (U_d - v) k :=
          fun k ↦ by simpa [sub_sub_cancel] using (sub_ilcInput_eq_pow K hU (U_d - v) k).symm
        simp_rw [heq]
        simpa only [sub_self] using (tendsto_const_nhds (x := U_d)).sub (h (U_d - v))
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    simpa [mulVec, dotProduct, Pi.single_apply] using tendsto_pi_nhds.mp (hvec (Pi.single j 1)) i
  · have heq : ilcInput G K Y_d U₀ = fun k ↦ U_d - (1 - K * G) ^ k *ᵥ (U_d - U₀) :=
      funext fun k ↦ by rw [← sub_ilcInput_eq_pow K hU U₀ k, sub_sub_cancel]
    rw [heq]
    have hcont : Continuous (fun M : Matrix (Fin q) (Fin q) ℝ ↦ U_d - M *ᵥ (U_d - U₀)) := by
      fun_prop
    simpa only [Function.comp_def, zero_mulVec, sub_zero] using (hcont.tendsto 0).comp hpow

/-- Under `spectralRadius ℂ ((1 - K * G).map Complex.ofRealHom) < 1`, for every realizable `Y_d`
and initial `U₀`, `ilcInput G K Y_d U₀` converges to `(Gᵀ * G)⁻¹ *ᵥ (Gᵀ *ᵥ Y_d)`. -/
theorem tendsto_ilcInput_of_isRealizable {Y_d : Fin p → ℝ} (hY : IsRealizable G Y_d)
    (hK : spectralRadius ℂ ((1 - K * G).map Complex.ofRealHom) < 1) (U₀ : Fin q → ℝ) :
    Tendsto (ilcInput G K Y_d U₀) atTop (𝓝 ((Gᵀ * G)⁻¹ *ᵥ (Gᵀ *ᵥ Y_d))) := by
  obtain ⟨hYT, hG⟩ := isRealizable_iff_isTrackable_and_rank_eq.1 hY
  have hsol : (Gᵀ * G)⁻¹ *ᵥ (Gᵀ *ᵥ Y_d) ∈ solutionSet G Y_d := by
    rw [solutionSet_eq_singleton_of_rank_eq hG hYT]; exact Set.mem_singleton _
  exact (forall_tendsto_ilcInput_iff_spectralRadius_lt_one (mem_solutionSet_iff.1 hsol)).2 hK U₀

/-- Under `spectralRadius ℂ ((1 - K * G).map Complex.ofRealHom) < 1`, for every realizable `Y_d`
and initial `U₀`, `ilcOutput G (ilcInput G K Y_d U₀ k)` converges to `Y_d`. -/
theorem tendsto_ilcOutput_of_isRealizable {Y_d : Fin p → ℝ} (hY : IsRealizable G Y_d)
    (hK : spectralRadius ℂ ((1 - K * G).map Complex.ofRealHom) < 1) (U₀ : Fin q → ℝ) :
    Tendsto (fun k ↦ ilcOutput G (ilcInput G K Y_d U₀ k)) atTop (𝓝 Y_d) := by
  obtain ⟨hYT, hG⟩ := isRealizable_iff_isTrackable_and_rank_eq.1 hY
  have hmem : (Gᵀ * G)⁻¹ *ᵥ (Gᵀ *ᵥ Y_d) ∈ solutionSet G Y_d := by
    rw [solutionSet_eq_singleton_of_rank_eq hG hYT]; exact Set.mem_singleton _
  have hcont : Continuous (fun U : Fin q → ℝ ↦ ilcOutput G U) := by
    simp_rw [ilcOutput_apply]; fun_prop
  simpa only [Function.comp_def, ilcOutput_apply, mem_solutionSet_iff.1 hmem] using
    (hcont.tendsto _).comp (tendsto_ilcInput_of_isRealizable hY hK U₀)

/-- When `G.rank = q`, there exists `K` with `spectralRadius ℂ ((1 - K * G).map _) < 1` achieving
both output tracking and input convergence to `(Gᵀ * G)⁻¹ *ᵥ (Gᵀ *ᵥ Y_d)` for every realizable
`Y_d`. -/
theorem exists_gain_tendsto_ilcInput_of_rank_eq (hG : G.rank = q) :
    ∃ K : Matrix (Fin q) (Fin p) ℝ,
      spectralRadius ℂ ((1 - K * G).map Complex.ofRealHom) < 1 ∧
        ∀ Y_d : Fin p → ℝ, IsRealizable G Y_d → ∀ U₀ : Fin q → ℝ,
          Tendsto (fun k ↦ ilcOutput G (ilcInput G K Y_d U₀ k)) atTop (𝓝 Y_d) ∧
            Tendsto (ilcInput G K Y_d U₀) atTop (𝓝 ((Gᵀ * G)⁻¹ *ᵥ (Gᵀ *ᵥ Y_d))) :=
  let ⟨K, hK⟩ := exists_spectralRadius_one_sub_mul_lt_one_of_rank_eq hG
  ⟨K, hK, fun _ hY U₀ ↦
    ⟨tendsto_ilcOutput_of_isRealizable hY hK U₀, tendsto_ilcInput_of_isRealizable hY hK U₀⟩⟩

/-- Concrete non-degenerate joint-hypothesis witness in the full-row-rank `k`-stable regime with
nonzero closed-loop matrix `1 - G * K ≠ 0`, nonzero reference `Y_d`, and initial input
`U₀ ∉ solutionSet G Y_d`. -/
theorem exists_cor01_nondegenerate_witness :
    ∃ (G : Matrix (Fin 2) (Fin 3) ℝ) (K : Matrix (Fin 3) (Fin 2) ℝ)
      (Y_d : Fin 2 → ℝ) (U₀ : Fin 3 → ℝ),
      G.rank = 2 ∧ IsKStable G K ∧ 1 - G * K ≠ 0 ∧ Y_d ≠ 0 ∧ U₀ ∉ solutionSet G Y_d := by
  obtain ⟨G, K, hK, hcl_ne, hrank⟩ := exists_isKStable_nondegenerate_witness
  let Y_d : Fin 2 → ℝ := ![1, 1]
  let U₀ : Fin 3 → ℝ := 0
  have hY_ne : Y_d ≠ 0 := by
    intro h0
    have h0' : Y_d 0 = 0 := congr_fun h0 0
    norm_num [Y_d] at h0'
  have hU₀ : U₀ ∉ solutionSet G Y_d := by
    rw [mem_solutionSet_iff]
    simp only [U₀, mulVec_zero]
    exact hY_ne.symm
  exact ⟨G, K, Y_d, U₀, hrank, hK, hcl_ne, hY_ne, hU₀⟩

/-- Concrete non-degenerate joint-hypothesis witness in the full-column-rank realizable regime with
contractive nonzero closed-loop matrix `1 - K * G ≠ 0`, nonzero reference `Y_d`, and initial input
`U₀ ∉ solutionSet G Y_d`. -/
theorem exists_cor02_nondegenerate_witness :
    ∃ (G : Matrix (Fin 3) (Fin 2) ℝ) (K : Matrix (Fin 2) (Fin 3) ℝ)
      (Y_d : Fin 3 → ℝ) (U₀ : Fin 2 → ℝ),
      G.rank = 2 ∧ IsRealizable G Y_d ∧
        spectralRadius ℂ ((1 - K * G).map Complex.ofRealHom) < 1 ∧
        1 - K * G ≠ 0 ∧ Y_d ≠ 0 ∧ U₀ ∉ solutionSet G Y_d := by
  let G : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![1, 0]]
  let K : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![(1 / 2 : ℝ), 0, 0], ![0, 1 / 2, 0]]
  let Y_d : Fin 3 → ℝ := ![1, 1, 1]
  let U₀ : Fin 2 → ℝ := ![0, 0]
  have hcl : 1 - K * G = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [G, K] <;> norm_num
  have hcl_ne : 1 - K * G ≠ 0 := by
    intro h0
    have h00 : ((1 : Matrix (Fin 2) (Fin 2) ℝ) - K * G) 0 0 = 0 :=
      congr_fun (congr_fun h0 0) 0
    rw [hcl] at h00
    norm_num at h00
  have hsr : spectralRadius ℂ ((1 - K * G).map Complex.ofRealHom) < 1 := by
    rw [← isKStable_iff_spectralRadius_lt_one (G := K) (K := G), isKStable_iff,
      Matrix.isSchurStable_iff]
    have hpow : ∀ k : ℕ, (1 - K * G) ^ k = ((1 / 2 : ℝ) ^ k) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      intro k
      rw [hcl, smul_pow, one_pow]
    simp_rw [hpow]
    have hlim : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [zero_smul] using hlim.smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hG_inj : Function.Injective G.mulVec := fun u v huv ↦ by
    ext i
    fin_cases i
    · simpa [G, mulVec, dotProduct, Fin.sum_univ_two] using congr_fun huv 0
    · simpa [G, mulVec, dotProduct, Fin.sum_univ_two] using congr_fun huv 1
  have hrank : G.rank = 2 := by
    simpa using (rank_eq_card_iff_mulVec_injective G).2 hG_inj
  have htrack : IsTrackable G Y_d := by
    refine isTrackable_iff.2 ⟨![1, 1], ?_⟩
    ext i
    fin_cases i <;> simp [G, Y_d, mulVec, dotProduct, Fin.sum_univ_two]
  have hreal : IsRealizable G Y_d :=
    isRealizable_iff_isTrackable_and_rank_eq.2 ⟨htrack, hrank⟩
  have hY_ne : Y_d ≠ 0 := by
    intro h0
    have h0' : Y_d 0 = 0 := congr_fun h0 0
    norm_num [Y_d] at h0'
  have hU₀ : U₀ ∉ solutionSet G Y_d := by
    rw [mem_solutionSet_iff]
    intro hsol
    have h0' := congr_fun hsol 0
    simp [G, U₀, Y_d, mulVec, dotProduct, Fin.sum_univ_two] at h0'
  exact ⟨G, K, Y_d, U₀, hrank, hreal, hsr, hcl_ne, hY_ne, hU₀⟩

end ImplicitGK
end Papers.arxiv_2101_04345
