module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa E. Danis, Jue Yan, "A new direct
   discontinuous Galerkin method with interface correction for two-dimensional compressible
   Navier-Stokes equations", arXiv:2104.09767 (v1), https://arxiv.org/abs/2104.09767, DOI:
   https://doi.org/10.1016/j.jcp.2021.110904. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_09767.DiffusionMatrices

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Antiderivative Compatibility and Energy/Sutherland Non-Existence Theorems

Formalization of the antiderivative compatibility condition `∂ B^(l)(Q) / ∂ Q^(m) = A^(lm)(Q)`
(Remark 2), the non-existence of an energy-equation antiderivative `B^(4)(Q)` even under constant
dynamic viscosity `μ ≠ 0` (Remark 3 and Appendix A), and the failure of momentum-equation
compatibility under state-dependent Sutherland viscosity `μ(T)` from Section 2.2.1 and Appendix A
of Mustafa E. Danis and Jue Yan, *A new direct discontinuous Galerkin method with interface
correction for two-dimensional compressible Navier-Stokes equations* (`arXiv:2104.09767v1`).

## Main declarations

- **Compatibility predicate & Schwarz integrability**: `IsCompatibleAntiderivativeAt`,
  `isCompatibleAntiderivativeAt_iff`, `IsCompatibleAntiderivativeOn`,
  `isCompatibleAntiderivativeOn_iff`, `isCompatibleAntiderivativeOn_zero`,
  `isCompatibleAntiderivativeOn_momentumX_const`, `isCompatibleAntiderivativeOn_momentumY_const`,
  `mixed_partial_eq_of_isCompatibleAntiderivativeOn`.
- **Total energy incompatibility (`B^(4)` does not exist)**:
  `fderiv_energy_three_three_00_rho`, `fderiv_energy_three_one_01_ymom`,
  `fderiv_energy_three_two_01_xmom`, `not_exists_energy_antiderivative_const_viscosity`,
  `not_exists_energy_antiderivative_air_const_viscosity`.
- **Sutherland viscosity incompatibility (`B^(2)` and `B^(3)` fail under `μ(T)`)**:
  `not_exists_momentumX_antiderivative_sutherland`,
  `not_exists_momentumY_antiderivative_sutherland`.
- **Non-vacuity witnesses**: `admissibleStateSet`, `isOpen_admissibleStateSet`,
  `witnessState_energy_incompatible`, `witnessState_sutherland_momentumX_incompatible`,
  `witnessState_sutherland_momentumY_incompatible`.

## Source correspondence

- `A_New_DDGIC_method_for_compressible_NS.tex`:
  - Section 2.2.1, Remark 2 & Remark 3 (lines 369–379): `IsCompatibleAntiderivativeAt`,
    `IsCompatibleAntiderivativeOn`, `not_exists_energy_antiderivative_const_viscosity`.
  - Appendix A (``, lines 953–1023):
    `isCompatibleAntiderivativeOn_momentumX_const`,
    `isCompatibleAntiderivativeOn_momentumY_const`,
    `not_exists_energy_antiderivative_air_const_viscosity`.

## Formalization Notes

In Remark 3 (line 378) and Appendix A (lines 953–996), compatibility of the `x`- and `y`-momentum
diffusion matrices (`B^(2)(Q)` and `B^(3)(Q)`) is stated without restricting `μ` to be constant,
whereas Section 2.2 (line 264) sets `μ = μ(T)` via Sutherland's law unless otherwise stated. Under
Sutherland viscosity, `∂ A^(22)_{11} / ∂ E ≠ ∂ A^(24)_{11} / ∂ (ρ u)` and
`∂ A^(33)_{22} / ∂ E ≠ ∂ A^(34)_{22} / ∂ (ρ v)` at every admissible state, so no `C^2`
antiderivative `B^(2)` or `B^(3)` exists (`not_exists_momentumX_antiderivative_sutherland`,
`not_exists_momentumY_antiderivative_sutherland`).
-/

@[expose] public section

namespace Papers.arxiv_2104_09767

open scoped ContDiff Matrix Topology

/-! ### 1. Antiderivative Compatibility Condition and Schwarz Integrability -/

section CompatibilityDefs

/-- Pointwise compatibility `∂ B(Q) / ∂ Q^(m) = A^(lm)(Q)` at state `Q` for equation `l : Fin 4`
under viscosity law `μ : (Fin 4 → ℝ) → ℝ`. -/
def IsCompatibleAntiderivativeAt (γ Pr : ℝ) (μ : (Fin 4 → ℝ) → ℝ) (l : Fin 4)
    (B : (Fin 4 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (Q : Fin 4 → ℝ) : Prop :=
  (∀ a b : Fin 2, DifferentiableAt ℝ (fun q ↦ B q a b) Q) ∧
    ∀ (m : Fin 4) (a b : Fin 2),
      fderiv ℝ (fun q ↦ B q a b) Q (Pi.single m 1) = diffusionMatrix γ Pr (μ Q) Q l m a b

theorem isCompatibleAntiderivativeAt_iff (γ Pr : ℝ) (μ : (Fin 4 → ℝ) → ℝ) (l : Fin 4)
    (B : (Fin 4 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (Q : Fin 4 → ℝ) :
    IsCompatibleAntiderivativeAt γ Pr μ l B Q ↔
      (∀ a b : Fin 2, DifferentiableAt ℝ (fun q ↦ B q a b) Q) ∧
        ∀ (m : Fin 4) (a b : Fin 2),
          fderiv ℝ (fun q ↦ B q a b) Q (Pi.single m 1) = diffusionMatrix γ Pr (μ Q) Q l m a b :=
  Iff.rfl

/-- Compatibility of a `C^2` matrix antiderivative `B : U → ℝ^{2×2}` on a state-space domain `U`:
every entry `q ↦ B q a b` is `C^2` at each `Q ∈ U` and satisfies `∂ B / ∂ Q^(m) = A^(lm)`. -/
def IsCompatibleAntiderivativeOn (γ Pr : ℝ) (μ : (Fin 4 → ℝ) → ℝ) (l : Fin 4)
    (U : Set (Fin 4 → ℝ)) (B : (Fin 4 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ Q ∈ U, (∀ a b : Fin 2, ContDiffAt ℝ 2 (fun q ↦ B q a b) Q) ∧
    ∀ (m : Fin 4) (a b : Fin 2),
      fderiv ℝ (fun q ↦ B q a b) Q (Pi.single m 1) = diffusionMatrix γ Pr (μ Q) Q l m a b

theorem isCompatibleAntiderivativeOn_iff (γ Pr : ℝ) (μ : (Fin 4 → ℝ) → ℝ) (l : Fin 4)
    (U : Set (Fin 4 → ℝ)) (B : (Fin 4 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) :
    IsCompatibleAntiderivativeOn γ Pr μ l U B ↔
      ∀ Q ∈ U, (∀ a b : Fin 2, ContDiffAt ℝ 2 (fun q ↦ B q a b) Q) ∧
        ∀ (m : Fin 4) (a b : Fin 2),
          fderiv ℝ (fun q ↦ B q a b) Q (Pi.single m 1) = diffusionMatrix γ Pr (μ Q) Q l m a b :=
  Iff.rfl

/-- Continuity equation (`l = 0`) is trivially compatible with `B = 0` on any set `U`. -/
theorem isCompatibleAntiderivativeOn_zero (γ Pr : ℝ) (μ : (Fin 4 → ℝ) → ℝ)
    (U : Set (Fin 4 → ℝ)) :
    IsCompatibleAntiderivativeOn γ Pr μ 0 U (fun _ ↦ 0) :=
  fun _ _ ↦ ⟨fun _ _ ↦ contDiffAt_const, fun m a b ↦ by simp [diffusionMatrix_zero_left]⟩

/-- Under constant viscosity `μ₀`, `momentumAntiderivX μ₀` (`B^(2)`) satisfies
`IsCompatibleAntiderivativeOn` on every non-vacuum set `U ⊆ {Q | Q 0 ≠ 0}`. -/
theorem isCompatibleAntiderivativeOn_momentumX_const (γ Pr μ₀ : ℝ) {U : Set (Fin 4 → ℝ)}
    (hU : ∀ Q ∈ U, Q 0 ≠ 0) :
    IsCompatibleAntiderivativeOn γ Pr (fun _ ↦ μ₀) 1 U (momentumAntiderivX μ₀) :=
  fun Q hQ ↦
    ⟨fun a b ↦ (contDiffAt_momentumAntiderivX_entry μ₀ (hU Q hQ) a b).of_le (by simp),
     fun m a b ↦ fderiv_momentumAntiderivX_single γ Pr μ₀ (hU Q hQ) m a b⟩

/-- Under constant viscosity `μ₀`, `momentumAntiderivY μ₀` (`B^(3)`) satisfies
`IsCompatibleAntiderivativeOn` on every non-vacuum set `U ⊆ {Q | Q 0 ≠ 0}`. -/
theorem isCompatibleAntiderivativeOn_momentumY_const (γ Pr μ₀ : ℝ) {U : Set (Fin 4 → ℝ)}
    (hU : ∀ Q ∈ U, Q 0 ≠ 0) :
    IsCompatibleAntiderivativeOn γ Pr (fun _ ↦ μ₀) 2 U (momentumAntiderivY μ₀) :=
  fun Q hQ ↦
    ⟨fun a b ↦ (contDiffAt_momentumAntiderivY_entry μ₀ (hU Q hQ) a b).of_le (by simp),
     fun m a b ↦ fderiv_momentumAntiderivY_single γ Pr μ₀ (hU Q hQ) m a b⟩

/-- Necessary Schwarz mixed-partial condition: if `B` is a `C^2` compatible antiderivative on an
open neighborhood `U` of `Q`, then `∂ A^(lm)_{ab} / ∂ Q^(n) = ∂ A^(ln)_{ab} / ∂ Q^(m)` at `Q`. -/
theorem mixed_partial_eq_of_isCompatibleAntiderivativeOn {γ Pr : ℝ} {μ : (Fin 4 → ℝ) → ℝ}
    {l : Fin 4} {U : Set (Fin 4 → ℝ)} {B : (Fin 4 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {Q : Fin 4 → ℝ} (hU : IsOpen U) (hQ : Q ∈ U)
    (hcompat : IsCompatibleAntiderivativeOn γ Pr μ l U B) (m n : Fin 4) (a b : Fin 2) :
    fderiv ℝ (fun q ↦ diffusionMatrix γ Pr (μ q) q l m a b) Q (Pi.single n 1) =
      fderiv ℝ (fun q ↦ diffusionMatrix γ Pr (μ q) q l n a b) Q (Pi.single m 1) := by
  have hB_c2 : ContDiffAt ℝ 2 (fun q ↦ B q a b) Q := (hcompat Q hQ).1 a b
  have hsymm : IsSymmSndFDerivAt ℝ (fun q ↦ B q a b) Q :=
    hB_c2.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have hev_m : (fun q ↦ fderiv ℝ (fun r ↦ B r a b) q (Pi.single m 1)) =ᶠ[𝓝 Q]
      (fun q ↦ diffusionMatrix γ Pr (μ q) q l m a b) := by
    filter_upwards [hU.mem_nhds hQ] with q hq
    exact (hcompat q hq).2 m a b
  have hev_n : (fun q ↦ fderiv ℝ (fun r ↦ B r a b) q (Pi.single n 1)) =ᶠ[𝓝 Q]
      (fun q ↦ diffusionMatrix γ Pr (μ q) q l n a b) := by
    filter_upwards [hU.mem_nhds hQ] with q hq
    exact (hcompat q hq).2 n a b
  have eval_clm : ∀ v : Fin 4 → ℝ,
      fderiv ℝ (fun q ↦ fderiv ℝ (fun r ↦ B r a b) q v) Q =
        ((ContinuousLinearMap.apply ℝ ℝ v).comp
          (fderiv ℝ (fderiv ℝ (fun r ↦ B r a b)) Q)) := fun v ↦ by
    have hdiff_B' : DifferentiableAt ℝ (fderiv ℝ (fun r ↦ B r a b)) Q :=
      (hB_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact (((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp Q hdiff_B'.hasFDerivAt)).fderiv
  rw [← hev_m.fderiv_eq, ← hev_n.fderiv_eq, eval_clm (Pi.single m 1), eval_clm (Pi.single n 1)]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact hsymm.eq (Pi.single n 1) (Pi.single m 1)

end CompatibilityDefs

/-! ### 2. Non-Existence of Energy Antiderivative `B^(4)` Under Constant Viscosity -/

section EnergyIncompatibility

private lemma hasFDerivAt_coord (i : Fin 4) (Q : Fin 4 → ℝ) :
    HasFDerivAt (fun q : Fin 4 → ℝ ↦ q i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i) Q :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).hasFDerivAt

private lemma hasFDerivAt_inv_coord0 {Q : Fin 4 → ℝ} (hρ : Q 0 ≠ 0) :
    HasFDerivAt (fun q : Fin 4 → ℝ ↦ (q 0)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(Q 0 ^ 2)⁻¹)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0)) Q :=
  (hasFDerivAt_inv hρ).comp Q (hasFDerivAt_coord 0 Q)

/-- Partial derivative `∂ A^(44)_{00} / ∂ Q^(0) = -μ (γ / Pr) / ρ^2` for constant viscosity `μ`. -/
theorem fderiv_energy_three_three_00_rho (γ Pr μ : ℝ) {Q : Fin 4 → ℝ} (hρ : Q 0 ≠ 0) :
    fderiv ℝ (fun q ↦ diffusionMatrix γ Pr μ q 3 3 0 0) Q (Pi.single 0 1) =
      -(μ * (γ / Pr)) / Q 0 ^ 2 := by
  have hfun : (fun q : Fin 4 → ℝ ↦ diffusionMatrix γ Pr μ q 3 3 0 0) =
      fun q ↦ (μ * (γ / Pr)) * (q 0)⁻¹ := by
    ext q; simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
  have hd : HasFDerivAt (fun q : Fin 4 → ℝ ↦ (μ * (γ / Pr)) * (q 0)⁻¹)
      ((μ * (γ / Pr)) • ((ContinuousLinearMap.toSpanSingleton ℝ (-(Q 0 ^ 2)⁻¹)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0))) Q :=
    (hasFDerivAt_inv_coord0 hρ).const_mul (μ * (γ / Pr))
  rw [hfun, hd.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Pi.single_eq_same,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring

private lemma energy_three_one_01_eq (γ Pr μ : ℝ) {Q : Fin 4 → ℝ} :
    diffusionMatrix γ Pr μ Q 3 1 0 1 = μ * Q 2 / Q 0 ^ 2 := by
  simp only [diffusionMatrix_three_one_01, velY_def]
  ring

private lemma energy_three_two_01_eq (γ Pr μ : ℝ) {Q : Fin 4 → ℝ} :
    diffusionMatrix γ Pr μ Q 3 2 0 1 = -(2 / 3 : ℝ) * μ * Q 1 / Q 0 ^ 2 := by
  simp only [diffusionMatrix_three_two_01, velX_def]
  ring

/-- Exact partial derivative `∂ A^(42)_{01} / ∂ Q^(2) = μ / ρ^2` for constant viscosity `μ`. -/
theorem fderiv_energy_three_one_01_ymom (γ Pr μ : ℝ) {Q : Fin 4 → ℝ} (hρ : Q 0 ≠ 0) :
    fderiv ℝ (fun q ↦ diffusionMatrix γ Pr μ q 3 1 0 1) Q (Pi.single 2 1) = μ / Q 0 ^ 2 := by
  have hfun : (fun q : Fin 4 → ℝ ↦ diffusionMatrix γ Pr μ q 3 1 0 1) =
      fun q ↦ (μ * q 2) * ((q 0)⁻¹ * (q 0)⁻¹) := by
    ext q
    rw [energy_three_one_01_eq, div_eq_mul_inv, sq, mul_inv]
  have hd2 : HasFDerivAt (fun q : Fin 4 → ℝ ↦ μ * q 2)
      (μ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2) Q :=
    (hasFDerivAt_coord 2 Q).const_mul μ
  have hinv2 := (hasFDerivAt_inv_coord0 hρ).fun_mul (hasFDerivAt_inv_coord0 hρ)
  rw [hfun, (hd2.fun_mul hinv2).fderiv]
  have hp0 : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0)
      (Pi.single (2 : Fin 4) (1 : ℝ)) = 0 := by simp
  have hp2 : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2)
      (Pi.single (2 : Fin 4) (1 : ℝ)) = 1 := by simp
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, hp0, hp2, map_zero, add_zero, zero_add, smul_eq_mul, mul_zero]
  rw [sq]
  ring

/-- Exact partial derivative `∂ A^(43)_{01} / ∂ Q^(1) = -(2/3) μ / ρ^2` for constant viscosity
`μ`. -/
theorem fderiv_energy_three_two_01_xmom (γ Pr μ : ℝ) {Q : Fin 4 → ℝ} (hρ : Q 0 ≠ 0) :
    fderiv ℝ (fun q ↦ diffusionMatrix γ Pr μ q 3 2 0 1) Q (Pi.single 1 1) =
      -(2 / 3 : ℝ) * μ / Q 0 ^ 2 := by
  have hfun : (fun q : Fin 4 → ℝ ↦ diffusionMatrix γ Pr μ q 3 2 0 1) =
      fun q ↦ (-(2 / 3 : ℝ) * μ * q 1) * ((q 0)⁻¹ * (q 0)⁻¹) := by
    ext q
    rw [energy_three_two_01_eq, div_eq_mul_inv, sq, mul_inv]
  have hd1 : HasFDerivAt (fun q : Fin 4 → ℝ ↦ -(2 / 3 : ℝ) * μ * q 1)
      ((-(2 / 3 : ℝ) * μ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1) Q :=
    (hasFDerivAt_coord 1 Q).const_mul (-(2 / 3 : ℝ) * μ)
  have hinv2 := (hasFDerivAt_inv_coord0 hρ).fun_mul (hasFDerivAt_inv_coord0 hρ)
  rw [hfun, (hd1.fun_mul hinv2).fderiv]
  have hp0 : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0)
      (Pi.single (1 : Fin 4) (1 : ℝ)) = 0 := by simp
  have hp1 : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1)
      (Pi.single (1 : Fin 4) (1 : ℝ)) = 1 := by simp
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, hp0, hp1, map_zero, add_zero, zero_add, smul_eq_mul, mul_zero]
  rw [sq]
  ring

/-- **Energy Antiderivative Non-Existence Theorem** (Remark 3 & Appendix A): for any nonzero
constant viscosity `μ₀ ≠ 0` and any open state-space set `U` containing a state `Q` with `Q 0 ≠ 0`,
no `C^2` matrix antiderivative `B^(4)` satisfies `∂ B^(4) / ∂ Q^(m) = A^(4m)` on `U`. Indeed,
`∂ A^(42)_{01} / ∂ (ρ v) = μ₀ / ρ^2 ≠ -(2/3) μ₀ / ρ^2 = ∂ A^(43)_{01} / ∂ (ρ u)`. -/
theorem not_exists_energy_antiderivative_const_viscosity (γ Pr : ℝ) {μ₀ : ℝ} (hμ : μ₀ ≠ 0)
    {U : Set (Fin 4 → ℝ)} (hU : IsOpen U) {Q : Fin 4 → ℝ} (hQ : Q ∈ U) (hρ : Q 0 ≠ 0) :
    ¬ ∃ B : (Fin 4 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ,
        IsCompatibleAntiderivativeOn γ Pr (fun _ ↦ μ₀) 3 U B := by
  rintro ⟨B, hB⟩
  have hsym := mixed_partial_eq_of_isCompatibleAntiderivativeOn hU hQ hB 1 2 0 1
  rw [fderiv_energy_three_one_01_ymom γ Pr μ₀ hρ,
    fderiv_energy_three_two_01_xmom γ Pr μ₀ hρ] at hsym
  have hsq : Q 0 ^ 2 ≠ 0 := pow_ne_zero 2 hρ
  have hmul : μ₀ = -(2 / 3 : ℝ) * μ₀ := by
    have h1 := congrArg (· * Q 0 ^ 2) hsym
    simpa [div_mul_cancel₀ _ hsq] using h1
  exact hμ (by linarith)

/-- Specialization of `not_exists_energy_antiderivative_const_viscosity` to air (`airGamma`,
`airPrandtl`) on any open set `U` containing an admissible state `Q`. -/
theorem not_exists_energy_antiderivative_air_const_viscosity {μ₀ : ℝ} (hμ : μ₀ ≠ 0)
    {U : Set (Fin 4 → ℝ)} (hU : IsOpen U) {Q : Fin 4 → ℝ} (hQ : Q ∈ U)
    (hadm : IsAdmissibleState Q) :
    ¬ ∃ B : (Fin 4 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ,
        IsCompatibleAntiderivativeOn airGamma airPrandtl (fun _ ↦ μ₀) 3 U B :=
  not_exists_energy_antiderivative_const_viscosity airGamma airPrandtl hμ hU hQ
    hadm.density_ne_zero

end EnergyIncompatibility

/-! ### 3. Incompatibility of Momentum Equations Under Sutherland Viscosity `μ(T)` -/

section SutherlandIncompatibility

private lemma fderiv_viscosity_div_rho_mul_four_thirds {μ_ref T_ref C_s c_v : ℝ}
    (hTref : 0 < T_ref) (hCs : 0 < C_s) (hcv : 0 < c_v)
    {Q : Fin 4 → ℝ} (hadm : IsAdmissibleState Q) :
    fderiv ℝ (fun q : Fin 4 → ℝ ↦
        (sutherlandViscosityState μ_ref T_ref C_s c_v q / q 0) * (4 / 3 : ℝ))
      Q (Pi.single 3 1) =
      ((4 / 3 : ℝ) / Q 0) *
        fderiv ℝ (sutherlandViscosityState μ_ref T_ref C_s c_v) Q (Pi.single 3 1) := by
  have hdiff_μ : DifferentiableAt ℝ (sutherlandViscosityState μ_ref T_ref C_s c_v) Q :=
    (contDiffAt_sutherlandViscosityState μ_ref hTref hCs hcv hadm).differentiableAt (by simp)
  have hd_prod := hdiff_μ.hasFDerivAt.fun_mul (hasFDerivAt_inv_coord0 hadm.density_ne_zero)
  have hd_full := hd_prod.const_mul (4 / 3 : ℝ)
  have hfun : (fun q : Fin 4 → ℝ ↦
      (sutherlandViscosityState μ_ref T_ref C_s c_v q / q 0) * (4 / 3 : ℝ)) =
      fun q ↦ (4 / 3 : ℝ) * (sutherlandViscosityState μ_ref T_ref C_s c_v q * (q 0)⁻¹) := by
    ext q; simp [div_eq_mul_inv, mul_comm]
  have hp0 : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0)
      (Pi.single (3 : Fin 4) (1 : ℝ)) = 0 := by simp
  rw [hfun, hd_full.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_add, Pi.add_apply,
    ContinuousLinearMap.comp_apply, hp0, map_zero, smul_eq_mul, mul_zero, zero_add]
  ring

/-- Under state-dependent Sutherland viscosity `μ = sutherlandViscosityState μ_ref T_ref C_s c_v`
with positive physical parameters, no `C^2` matrix antiderivative `B^(2)` is compatible with the
`x`-momentum diffusion matrices on any open neighborhood `U` of an admissible state `Q`:
`∂ A^(22)_{00} / ∂ E = (4 / (3 ρ)) ∂μ/∂E > 0 = ∂ A^(24)_{00} / ∂ (ρ u)`. -/
theorem not_exists_momentumX_antiderivative_sutherland {μ_ref T_ref C_s c_v : ℝ}
    (hμ : 0 < μ_ref) (hTref : 0 < T_ref) (hCs : 0 < C_s) (hcv : 0 < c_v) (γ Pr : ℝ)
    {U : Set (Fin 4 → ℝ)} (hU : IsOpen U) {Q : Fin 4 → ℝ} (hQ : Q ∈ U)
    (hadm : IsAdmissibleState Q) :
    ¬ ∃ B : (Fin 4 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ,
        IsCompatibleAntiderivativeOn γ Pr (sutherlandViscosityState μ_ref T_ref C_s c_v) 1 U B := by
  rintro ⟨B, hB⟩
  have hsym := mixed_partial_eq_of_isCompatibleAntiderivativeOn hU hQ hB 1 3 0 0
  have hrhs : fderiv ℝ
      (fun q ↦ diffusionMatrix γ Pr (sutherlandViscosityState μ_ref T_ref C_s c_v q) q 1 3 0 0)
      Q (Pi.single 1 1) = 0 := by
    simp [diffusionMatrix_one_three]
  have hlhs : fderiv ℝ
      (fun q ↦ diffusionMatrix γ Pr (sutherlandViscosityState μ_ref T_ref C_s c_v q) q 1 1 0 0)
      Q (Pi.single 3 1) =
      ((4 / 3 : ℝ) / Q 0) *
        fderiv ℝ (sutherlandViscosityState μ_ref T_ref C_s c_v) Q (Pi.single 3 1) :=
    fderiv_viscosity_div_rho_mul_four_thirds hTref hCs hcv hadm
  have hpos : 0 < ((4 / 3 : ℝ) / Q 0) *
      fderiv ℝ (sutherlandViscosityState μ_ref T_ref C_s c_v) Q (Pi.single 3 1) :=
    mul_pos (div_pos (by norm_num) hadm.density_pos)
      (fderiv_sutherlandViscosityState_single_three_pos hμ hTref hCs hcv hadm)
  rw [hlhs, hrhs] at hsym
  exact hpos.ne' hsym

/-- Under state-dependent Sutherland viscosity `μ = sutherlandViscosityState μ_ref T_ref C_s c_v`
with positive physical parameters, no `C^2` matrix antiderivative `B^(3)` is compatible with the
`y`-momentum diffusion matrices on any open neighborhood `U` of an admissible state `Q`:
`∂ A^(33)_{11} / ∂ E = (4 / (3 ρ)) ∂μ/∂E > 0 = ∂ A^(34)_{11} / ∂ (ρ v)`. -/
theorem not_exists_momentumY_antiderivative_sutherland {μ_ref T_ref C_s c_v : ℝ}
    (hμ : 0 < μ_ref) (hTref : 0 < T_ref) (hCs : 0 < C_s) (hcv : 0 < c_v) (γ Pr : ℝ)
    {U : Set (Fin 4 → ℝ)} (hU : IsOpen U) {Q : Fin 4 → ℝ} (hQ : Q ∈ U)
    (hadm : IsAdmissibleState Q) :
    ¬ ∃ B : (Fin 4 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ,
        IsCompatibleAntiderivativeOn γ Pr (sutherlandViscosityState μ_ref T_ref C_s c_v) 2 U B := by
  rintro ⟨B, hB⟩
  have hsym := mixed_partial_eq_of_isCompatibleAntiderivativeOn hU hQ hB 2 3 1 1
  have hrhs : fderiv ℝ
      (fun q ↦ diffusionMatrix γ Pr (sutherlandViscosityState μ_ref T_ref C_s c_v q) q 2 3 1 1)
      Q (Pi.single 2 1) = 0 := by
    simp [diffusionMatrix_two_three]
  have hlhs : fderiv ℝ
      (fun q ↦ diffusionMatrix γ Pr (sutherlandViscosityState μ_ref T_ref C_s c_v q) q 2 2 1 1)
      Q (Pi.single 3 1) =
      ((4 / 3 : ℝ) / Q 0) *
        fderiv ℝ (sutherlandViscosityState μ_ref T_ref C_s c_v) Q (Pi.single 3 1) :=
    fderiv_viscosity_div_rho_mul_four_thirds hTref hCs hcv hadm
  have hpos : 0 < ((4 / 3 : ℝ) / Q 0) *
      fderiv ℝ (sutherlandViscosityState μ_ref T_ref C_s c_v) Q (Pi.single 3 1) :=
    mul_pos (div_pos (by norm_num) hadm.density_pos)
      (fderiv_sutherlandViscosityState_single_three_pos hμ hTref hCs hcv hadm)
  rw [hlhs, hrhs] at hsym
  exact hpos.ne' hsym

end SutherlandIncompatibility

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Open admissible state-space set `{Q | 0 < Q 0 ∧ 0 < internalEnergy Q}` containing
`witnessState`. -/
def admissibleStateSet : Set (Fin 4 → ℝ) := {Q | IsAdmissibleState Q}

theorem isOpen_admissibleStateSet : IsOpen admissibleStateSet := by
  have h0 : Continuous (fun Q : Fin 4 → ℝ ↦ Q 0) := continuous_apply 0
  have h1 : Continuous (fun Q : Fin 4 → ℝ ↦ Q 1) := continuous_apply 1
  have h2 : Continuous (fun Q : Fin 4 → ℝ ↦ Q 2) := continuous_apply 2
  have h3 : Continuous (fun Q : Fin 4 → ℝ ↦ Q 3) := continuous_apply 3
  have heq : admissibleStateSet =
      {Q : Fin 4 → ℝ | 0 < Q 0} ∩
        {Q : Fin 4 → ℝ | Q 1 ^ 2 + Q 2 ^ 2 < 2 * Q 0 * Q 3} := by
    ext Q
    simp only [admissibleStateSet, Set.mem_ofPred_eq, Set.mem_inter_iff, isAdmissibleState_iff]
    refine and_congr_right fun hρ ↦ ?_
    rw [div_lt_iff₀ (mul_pos two_pos hρ)]
    ring_nf
  rw [heq]
  exact (isOpen_lt continuous_const h0).inter
    (isOpen_lt ((h1.pow 2).add (h2.pow 2)) (((continuous_const.mul h0).mul h3)))

/-- Concrete non-vacuity witness on `admissibleStateSet` (`witnessState ∈ admissibleStateSet`):
under constant viscosity `μ = 1`, `momentumAntiderivX 1` and `momentumAntiderivY 1` are compatible,
whereas no `C^2` energy antiderivative `B^(4)` exists. -/
theorem witnessState_energy_incompatible :
    witnessState ∈ admissibleStateSet ∧
      IsCompatibleAntiderivativeOn airGamma airPrandtl (fun _ ↦ 1) 1 admissibleStateSet
        (momentumAntiderivX 1) ∧
      IsCompatibleAntiderivativeOn airGamma airPrandtl (fun _ ↦ 1) 2 admissibleStateSet
        (momentumAntiderivY 1) ∧
      ¬ ∃ B : (Fin 4 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ,
          IsCompatibleAntiderivativeOn airGamma airPrandtl (fun _ ↦ 1) 3 admissibleStateSet B :=
  ⟨witnessState_isAdmissible,
   isCompatibleAntiderivativeOn_momentumX_const airGamma airPrandtl 1
     (fun _ hQ ↦ hQ.density_ne_zero),
   isCompatibleAntiderivativeOn_momentumY_const airGamma airPrandtl 1
     (fun _ hQ ↦ hQ.density_ne_zero),
   not_exists_energy_antiderivative_air_const_viscosity one_ne_zero isOpen_admissibleStateSet
     witnessState_isAdmissible witnessState_isAdmissible⟩

/-- Concrete non-vacuity witness showing `x`-momentum antiderivative incompatibility on
`admissibleStateSet` under Sutherland viscosity `sutherlandViscosityState 1 1 1 1`. -/
theorem witnessState_sutherland_momentumX_incompatible :
    ¬ ∃ B : (Fin 4 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ,
        IsCompatibleAntiderivativeOn airGamma airPrandtl (sutherlandViscosityState 1 1 1 1) 1
          admissibleStateSet B :=
  not_exists_momentumX_antiderivative_sutherland zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    airGamma airPrandtl isOpen_admissibleStateSet witnessState_isAdmissible
    witnessState_isAdmissible

/-- Concrete non-vacuity witness showing `y`-momentum antiderivative incompatibility on
`admissibleStateSet` under Sutherland viscosity `sutherlandViscosityState 1 1 1 1`. -/
theorem witnessState_sutherland_momentumY_incompatible :
    ¬ ∃ B : (Fin 4 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ,
        IsCompatibleAntiderivativeOn airGamma airPrandtl (sutherlandViscosityState 1 1 1 1) 2
          admissibleStateSet B :=
  not_exists_momentumY_antiderivative_sutherland zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    airGamma airPrandtl isOpen_admissibleStateSet witnessState_isAdmissible
    witnessState_isAdmissible

end NonVacuityWitnesses

end Papers.arxiv_2104_09767
