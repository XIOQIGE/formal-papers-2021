module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naomichi Hatano, "What is the resonant
   state in open quantum systems?", arXiv:2106.15068 (v1), https://arxiv.org/abs/2106.15068,
   DOI: https://doi.org/10.1088/1742-6596/2038/1/012013. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2106_15068.FeshbachFormalism
public import Papers.arxiv_2106_15068.SiegertSpectrum

import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
Non-Hermiticity of the Effective Hamiltonian and Green's Functions

Formalization of non-Hermitian Green's functions and effective Feshbach Hamiltonians from
Naomichi Hatano, "What is the resonant state in open quantum systems?" (`arXiv:2106.15068v1`):
retarded/advanced resolvents and effective Hamiltonians on complex Hilbert spaces, flat-space
dispersion poles (`dispRootPlus`, `dispRootMinus`) and approximation erratum (`hatano_approx_sq`,
`erratum_eq457_approx_false`), and operator-valued Fourier contour transforms with `η → 0⁺` limits
and contour-formula errata.

## Source correspondence

Formalizes Section 3.2, Eqs. `(45)`–`(54)` (``–``), of Naomichi Hatano,
*"What is the resonant state in open quantum systems?"*, `arXiv:2106.15068v1`
(`hatano_updated.tex`).

## Formalization Notes

- Eqs. `(48)`–`(49)` (``): `\delta = \epsilon / |k|` yields `2\epsilon` in the
  imaginary part (`hatano_approx_sq`, `erratum_eq457_*`); repaired with `\delta = \epsilon / (2|k|)`
  and exact roots `dispRootPlus`, `dispRootMinus`.
- Eqs. `(51)`–`(52)`: Fourier Green's integrals converge to
  `(\mp i) e^{\mp \eta t / \hbar} e^{-i QHQ t / \hbar}` (`erratum_retarded_fourier_*`,
  `erratum_advanced_fourier_*`), retaining `\mp i` as `\eta \to 0^+`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section
namespace Papers.arxiv_2106_15068

open Complex Filter MeasureTheory Set
open ContinuousLinearMap (adjoint_comp adjoint_inner_left adjoint_inner_right adjoint_adjoint
  star_eq_adjoint isSelfAdjoint_iff' opNorm_le_bound opNorm_comp_le norm_id_le)
open scoped ComplexConjugate InnerProductSpace Interval Topology

section ResolventAndHeff
section Defs
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Retarded Green's function `((E + i η) • 1 - A)⁻¹` of an operator `A`. -/
def retardedResolvent (E η : ℝ) (A : H →L[ℂ] H) : H →L[ℂ] H :=
  Ring.inverse (((E : ℂ) + I * (η : ℂ)) • 1 - A)
/-- Defining equation for `retardedResolvent`. -/
theorem retardedResolvent_def (E η : ℝ) (A : H →L[ℂ] H) :
    retardedResolvent E η A = Ring.inverse (((E : ℂ) + I * (η : ℂ)) • 1 - A) := by
  rw [retardedResolvent]
/-- Pointwise evaluation of `retardedResolvent`. -/
@[simp] theorem retardedResolvent_apply (E η : ℝ) (A : H →L[ℂ] H) (x : H) :
    retardedResolvent E η A x = Ring.inverse (((E : ℂ) + I * (η : ℂ)) • 1 - A) x := by
  rw [retardedResolvent_def]

/-- Advanced Green's function `((E - i η) • 1 - A)⁻¹` of an operator `A`. -/
def advancedResolvent (E η : ℝ) (A : H →L[ℂ] H) : H →L[ℂ] H :=
  Ring.inverse (((E : ℂ) - I * (η : ℂ)) • 1 - A)
/-- Defining equation for `advancedResolvent`. -/
theorem advancedResolvent_def (E η : ℝ) (A : H →L[ℂ] H) :
    advancedResolvent E η A = Ring.inverse (((E : ℂ) - I * (η : ℂ)) • 1 - A) := by
  rw [advancedResolvent]
/-- Pointwise evaluation of `advancedResolvent`. -/
@[simp] theorem advancedResolvent_apply (E η : ℝ) (A : H →L[ℂ] H) (x : H) :
    advancedResolvent E η A x = Ring.inverse (((E : ℂ) - I * (η : ℂ)) • 1 - A) x := by
  rw [advancedResolvent_def]

/-- `advancedResolvent E η A` coincides with `retardedResolvent E (-η) A`. -/
theorem advancedResolvent_eq_retardedResolvent_neg (E η : ℝ) (A : H →L[ℂ] H) :
    advancedResolvent E η A = retardedResolvent E (-η) A := by
  rw [advancedResolvent_def, retardedResolvent_def, ofReal_neg, mul_neg, ← sub_eq_add_neg]

/-- Retarded effective Feshbach Hamiltonian built with `retardedResolvent`. -/
def feshbachHeffRet (P H_op : H →L[ℂ] H) (E η : ℝ) : H →L[ℂ] H :=
  feshbachHeffCLM P H_op (retardedResolvent E η (projOpCLM (compProjCLM P) H_op (compProjCLM P)))
/-- Defining equation for `feshbachHeffRet`. -/
theorem feshbachHeffRet_def (P H_op : H →L[ℂ] H) (E η : ℝ) : feshbachHeffRet P H_op E η =
    feshbachHeffCLM P H_op
      (retardedResolvent E η (projOpCLM (compProjCLM P) H_op (compProjCLM P))) := by
  rw [feshbachHeffRet]
/-- Pointwise evaluation of `feshbachHeffRet`. -/
theorem feshbachHeffRet_apply (P H_op : H →L[ℂ] H) (E η : ℝ) (x : H) :
    feshbachHeffRet P H_op E η x = projOpCLM P H_op P x + projOpCLM P H_op (compProjCLM P)
      (retardedResolvent E η (projOpCLM (compProjCLM P) H_op (compProjCLM P))
        (projOpCLM (compProjCLM P) H_op P x)) := by
  rw [feshbachHeffRet_def, feshbachHeffCLM_apply]

/-- Advanced effective Feshbach Hamiltonian built with `advancedResolvent`. -/
def feshbachHeffAdv (P H_op : H →L[ℂ] H) (E η : ℝ) : H →L[ℂ] H :=
  feshbachHeffCLM P H_op (advancedResolvent E η (projOpCLM (compProjCLM P) H_op (compProjCLM P)))
/-- Defining equation for `feshbachHeffAdv`. -/
theorem feshbachHeffAdv_def (P H_op : H →L[ℂ] H) (E η : ℝ) : feshbachHeffAdv P H_op E η =
    feshbachHeffCLM P H_op
      (advancedResolvent E η (projOpCLM (compProjCLM P) H_op (compProjCLM P))) := by
  rw [feshbachHeffAdv]
/-- Pointwise evaluation of `feshbachHeffAdv`. -/
theorem feshbachHeffAdv_apply (P H_op : H →L[ℂ] H) (E η : ℝ) (x : H) :
    feshbachHeffAdv P H_op E η x = projOpCLM P H_op P x + projOpCLM P H_op (compProjCLM P)
      (advancedResolvent E η (projOpCLM (compProjCLM P) H_op (compProjCLM P))
        (projOpCLM (compProjCLM P) H_op P x)) := by
  rw [feshbachHeffAdv_def, feshbachHeffCLM_apply]

/-- `feshbachHeffAdv P H_op E η` coincides with `feshbachHeffRet P H_op E (-η)`. -/
theorem feshbachHeffAdv_eq_feshbachHeffRet_neg (P H_op : H →L[ℂ] H) (E η : ℝ) :
    feshbachHeffAdv P H_op E η = feshbachHeffRet P H_op E (-η) := by
  rw [feshbachHeffAdv_def, feshbachHeffRet_def, advancedResolvent_eq_retardedResolvent_neg]

/-- First resolvent identity for `Ring.inverse (z • 1 - B)`. -/
theorem resolvent_sub_resolvent_clm {B : H →L[ℂ] H} {z₁ z₂ : ℂ}
    (h₁ : IsUnit (z₁ • 1 - B)) (h₂ : IsUnit (z₂ • 1 - B)) :
    Ring.inverse (z₁ • 1 - B) - Ring.inverse (z₂ • 1 - B) =
      -(z₁ - z₂) • (Ring.inverse (z₁ • 1 - B) ∘L Ring.inverse (z₂ • 1 - B)) := by
  set u₁ := z₁ • (1 : H →L[ℂ] H) - B; set u₂ := z₂ • (1 : H →L[ℂ] H) - B
  have hd : u₂ - u₁ = -(z₁ - z₂) • (1 : H →L[ℂ] H) := by ext x; simp [u₁, u₂]; module
  calc Ring.inverse u₁ - Ring.inverse u₂
      = Ring.inverse u₁ * (u₂ * Ring.inverse u₂) - (Ring.inverse u₁ * u₁) * Ring.inverse u₂ := by
        rw [Ring.mul_inverse_cancel u₂ h₂, mul_one, Ring.inverse_mul_cancel u₁ h₁, one_mul]
    _ = -(z₁ - z₂) • (Ring.inverse u₁ ∘L Ring.inverse u₂) := by
        rw [← mul_assoc, ← sub_mul, ← mul_sub, hd, mul_smul_comm, smul_mul_assoc, mul_one,
          ContinuousLinearMap.mul_def]

/-- Commutativity of resolvents of the same operator `B` at distinct resolvent points. -/
theorem resolvent_comm_clm {B : H →L[ℂ] H} {z₁ z₂ : ℂ}
    (h₁ : IsUnit (z₁ • 1 - B)) (h₂ : IsUnit (z₂ • 1 - B)) :
    Ring.inverse (z₁ • 1 - B) ∘L Ring.inverse (z₂ • 1 - B) =
      Ring.inverse (z₂ • 1 - B) ∘L Ring.inverse (z₁ • 1 - B) := by
  by_cases hz : z₁ = z₂; · subst hz; rfl
  have hsum : -(z₁ - z₂) • (Ring.inverse (z₁ • 1 - B) ∘L Ring.inverse (z₂ • 1 - B)) +
      -(z₂ - z₁) • (Ring.inverse (z₂ • 1 - B) ∘L Ring.inverse (z₁ • 1 - B)) = 0 := by
    rw [← resolvent_sub_resolvent_clm h₁ h₂, ← resolvent_sub_resolvent_clm h₂ h₁]
    exact (sub_add_sub_cancel _ _ _).trans (sub_self _)
  rw [show -(z₂ - z₁) = z₁ - z₂ by ring, neg_smul, neg_add_eq_zero] at hsum
  exact smul_right_injective (H →L[ℂ] H) (sub_ne_zero.mpr hz) hsum
end Defs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `P` and `H_op` are self-adjoint, then `P ∘L H_op ∘L P` is self-adjoint. -/
theorem isSelfAdjoint_projOpCLM {P H_op : H →L[ℂ] H} (hP : IsSelfAdjoint P)
    (hH : IsSelfAdjoint H_op) : IsSelfAdjoint (projOpCLM P H_op P) := by
  rw [projOpCLM_def, isSelfAdjoint_iff', adjoint_comp, adjoint_comp, hP.adjoint_eq, hH.adjoint_eq,
    ContinuousLinearMap.comp_assoc]
/-- If `P` and `H_op` are self-adjoint, `Q ∘L H_op ∘L Q` is self-adjoint. -/
theorem isSelfAdjoint_envBlock {P H_op : H →L[ℂ] H} (hP : IsSelfAdjoint P)
    (hH : IsSelfAdjoint H_op) : IsSelfAdjoint (projOpCLM (compProjCLM P) H_op (compProjCLM P)) :=
  isSelfAdjoint_projOpCLM (isSelfAdjoint_compProjCLM hP) hH
/-- Adjoint of an off-diagonal projected block `A ∘L H_op ∘L B` for self-adjoint factors. -/
theorem adjoint_projOpCLM_cross {A H_op B : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hH : IsSelfAdjoint H_op) (hB : IsSelfAdjoint B) :
    (projOpCLM A H_op B).adjoint = projOpCLM B H_op A := by
  rw [projOpCLM_def, projOpCLM_def, adjoint_comp, adjoint_comp, hA.adjoint_eq, hH.adjoint_eq,
    hB.adjoint_eq, ContinuousLinearMap.comp_assoc]

/-- For a self-adjoint bounded operator `A` and any non-real `z`, `z • 1 - A` is a unit. -/
theorem selfAdjoint_sub_unit {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {z : ℂ} (hz : z.im ≠ 0) :
    IsUnit (z • 1 - A) := by
  rw [← Algebra.algebraMap_eq_smul_one, ← spectrum.notMem_iff]
  exact fun hm ↦ hz (hA.im_eq_zero_of_mem_spectrum hm)

private theorem im_inner_selfAdjoint_self {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (y : H) :
    (⟪y, A y⟫_ℂ).im = 0 :=
  conj_eq_iff_im.mp (by rw [inner_conj_symm, ← adjoint_inner_left, hA.adjoint_eq])

/-- Hilbert-space resolvent norm bound `‖(z • 1 - A)⁻¹‖ ≤ |Im z|⁻¹` for self-adjoint `A`. -/
theorem norm_resolvent_le_inv_im {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {z : ℂ} (hz : z.im ≠ 0) :
    ‖Ring.inverse (z • 1 - A)‖ ≤ |z.im|⁻¹ := by
  refine opNorm_le_bound _ (inv_nonneg.mpr (abs_nonneg _)) fun x ↦ ?_
  set y : H := Ring.inverse (z • 1 - A) x
  by_cases hy : ‖y‖ = 0; · rw [hy]; positivity
  have hmul : (z • (1 : H →L[ℂ] H) - A) y = x :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ (selfAdjoint_sub_unit hA hz)) x
  have him : (⟪y, x⟫_ℂ).im = z.im * ‖y‖ ^ 2 := by
    rw [← hmul, sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, sub_im, im_inner_selfAdjoint_self hA y, sub_zero, mul_im]
    simp [sq]
  have hb : |z.im| * ‖y‖ ^ 2 ≤ ‖y‖ * ‖x‖ := by
    rw [← abs_of_nonneg (sq_nonneg ‖y‖), ← abs_mul, ← him]
    exact (abs_im_le_norm _).trans (norm_inner_le_norm y x)
  exact (le_inv_mul_iff₀ (abs_pos.mpr hz)).mpr
    (by nlinarith [lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)])

/-- Invertibility of `z • 1 - B` for any bounded operator `B` when `‖B‖ < ‖z‖`. -/
theorem isUnit_smul_sub_of_norm_lt {B : H →L[ℂ] H} {z : ℂ} (hz : ‖B‖ < ‖z‖) :
    IsUnit (z • 1 - B) := by
  rw [← Algebra.algebraMap_eq_smul_one, ← spectrum.notMem_iff]; intro hm
  exact not_lt_of_ge ((mul_le_of_le_one_right (norm_nonneg B) norm_id_le).trans'
    (spectrum.norm_le_norm_mul_of_mem hm)) hz

/-- Resolvent norm bound `‖(z • 1 - B)⁻¹‖ ≤ (‖z‖ - ‖B‖)⁻¹` for `‖B‖ < ‖z‖`. -/
theorem norm_resolvent_le_of_norm_gt {B : H →L[ℂ] H} {z : ℂ} (hz : ‖B‖ < ‖z‖) :
    ‖Ring.inverse (z • 1 - B)‖ ≤ (‖z‖ - ‖B‖)⁻¹ := by
  refine opNorm_le_bound _ (inv_nonneg.mpr (sub_pos.mpr hz).le) fun x ↦ ?_
  set y : H := Ring.inverse (z • 1 - B) x
  have hzy : z • y = x + B y := eq_add_of_sub_eq (by
    simpa using DFunLike.congr_fun (Ring.mul_inverse_cancel _ (isUnit_smul_sub_of_norm_lt hz)) x)
  have hb : ‖z‖ * ‖y‖ ≤ ‖x‖ + ‖B‖ * ‖y‖ := by
    rw [← norm_smul z y, hzy]; exact (norm_add_le x _).trans (add_le_add_right (B.le_opNorm y) _)
  exact (le_inv_mul_iff₀ (sub_pos.mpr hz)).mpr (by linarith)

/-- For self-adjoint `A` and `η ≠ 0`, `(E + i η) • 1 - A` is invertible. -/
theorem isUnit_retarded_sub {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    IsUnit (((E : ℂ) + I * (η : ℂ)) • 1 - A) :=
  selfAdjoint_sub_unit hA (by simpa [add_im, mul_im] using hη)
/-- For self-adjoint `A` and `η ≠ 0`, `(E - i η) • 1 - A` is invertible. -/
theorem isUnit_advanced_sub {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    IsUnit (((E : ℂ) - I * (η : ℂ)) • 1 - A) :=
  selfAdjoint_sub_unit hA (by simpa [sub_im, mul_im] using neg_ne_zero.mpr hη)
/-- Right inverse identity for `retardedResolvent`. -/
theorem retardedResolvent_mul_eq_one {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (E : ℝ) {η : ℝ}
    (hη : η ≠ 0) : (((E : ℂ) + I * (η : ℂ)) • 1 - A) ∘L retardedResolvent E η A = 1 :=
  Ring.mul_inverse_cancel _ (isUnit_retarded_sub hA E hη)
/-- Left inverse identity for `retardedResolvent`. -/
theorem mul_retardedResolvent_eq_one {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (E : ℝ) {η : ℝ}
    (hη : η ≠ 0) : retardedResolvent E η A ∘L (((E : ℂ) + I * (η : ℂ)) • 1 - A) = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_retarded_sub hA E hη)
/-- Right inverse identity for `advancedResolvent`. -/
theorem advancedResolvent_mul_eq_one {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (E : ℝ) {η : ℝ}
    (hη : η ≠ 0) : (((E : ℂ) - I * (η : ℂ)) • 1 - A) ∘L advancedResolvent E η A = 1 :=
  Ring.mul_inverse_cancel _ (isUnit_advanced_sub hA E hη)
/-- Left inverse identity for `advancedResolvent`. -/
theorem mul_advancedResolvent_eq_one {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (E : ℝ) {η : ℝ}
    (hη : η ≠ 0) : advancedResolvent E η A ∘L (((E : ℂ) - I * (η : ℂ)) • 1 - A) = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_advanced_sub hA E hη)

/-- Norm bound `‖retardedResolvent E η A‖ ≤ |η|⁻¹` for self-adjoint `A` and `η ≠ 0`. -/
theorem norm_retardedResolvent_le {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (E : ℝ) {η : ℝ}
    (hη : η ≠ 0) : ‖retardedResolvent E η A‖ ≤ |η|⁻¹ := by
  simpa [retardedResolvent_def, add_im, mul_im] using norm_resolvent_le_inv_im hA
    (z := (E : ℂ) + I * (η : ℂ)) (by simpa [add_im, mul_im] using hη)
/-- Norm bound `‖advancedResolvent E η A‖ ≤ |η|⁻¹` for self-adjoint `A` and `η ≠ 0`. -/
theorem norm_advancedResolvent_le {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (E : ℝ) {η : ℝ}
    (hη : η ≠ 0) : ‖advancedResolvent E η A‖ ≤ |η|⁻¹ := by
  rw [advancedResolvent_eq_retardedResolvent_neg, ← abs_neg η]
  exact norm_retardedResolvent_le hA E (neg_ne_zero.mpr hη)

/-- Adjoint duality `(G^ret(E))† = G^adv(E)` for any self-adjoint operator `A`. -/
theorem retardedResolvent_adjoint {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (E η : ℝ) :
    (retardedResolvent E η A).adjoint = advancedResolvent E η A := by
  rw [retardedResolvent_def, advancedResolvent_def, ← star_eq_adjoint, ← Ring.inverse_star]
  congr 1; rw [star_sub, hA.star_eq, star_smul, star_one, star_def, map_add, map_mul,
    conj_ofReal, conj_ofReal, conj_I, neg_mul, ← sub_eq_add_neg]
/-- Adjoint duality `(G^adv(E))† = G^ret(E)` for any self-adjoint operator `A`. -/
theorem advancedResolvent_adjoint {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (E η : ℝ) :
    (advancedResolvent E η A).adjoint = retardedResolvent E η A := by
  rw [← retardedResolvent_adjoint hA E η, adjoint_adjoint]

/-- Difference identity `G^ret - G^adv = (-2 i η) (G^ret ∘L G^adv)`. -/
theorem retardedResolvent_sub_advancedResolvent {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (E : ℝ)
    {η : ℝ} (hη : η ≠ 0) : retardedResolvent E η A - advancedResolvent E η A =
      (-2 * I * (η : ℂ)) • (retardedResolvent E η A ∘L advancedResolvent E η A) := by
  rw [retardedResolvent_def, advancedResolvent_def,
    resolvent_sub_resolvent_clm (isUnit_retarded_sub hA E hη) (isUnit_advanced_sub hA E hη)]
  congr 1; ring
/-- Commutativity `G^ret ∘L G^adv = G^adv ∘L G^ret`. -/
theorem retardedResolvent_comp_advancedResolvent {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (E : ℝ)
    {η : ℝ} (hη : η ≠ 0) : retardedResolvent E η A ∘L advancedResolvent E η A =
      advancedResolvent E η A ∘L retardedResolvent E η A :=
  resolvent_comm_clm (isUnit_retarded_sub hA E hη) (isUnit_advanced_sub hA E hη)

/-- Imaginary part of the diagonal expectation value of the retarded resolvent. -/
theorem im_inner_retardedResolvent {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (E : ℝ) {η : ℝ}
    (hη : η ≠ 0) (ψ : H) :
    (⟪ψ, retardedResolvent E η A ψ⟫_ℂ).im = -η * ‖retardedResolvent E η A ψ‖ ^ 2 := by
  set y : H := retardedResolvent E η A ψ
  have hy : (((E : ℂ) + I * (η : ℂ)) • (1 : H →L[ℂ] H) - A) y = ψ :=
    DFunLike.congr_fun (retardedResolvent_mul_eq_one hA E hη) ψ
  have hAy : (⟪A y, y⟫_ℂ).im = 0 := by
    rw [← adjoint_inner_right, hA.adjoint_eq, im_inner_selfAdjoint_self hA y]
  rw [← hy, sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
    inner_self_eq_norm_sq_to_K, sub_im, hAy, sub_zero, mul_im, conj_im, conj_re]; simp [sq]
/-- Imaginary part of the diagonal expectation value of the advanced resolvent. -/
theorem im_inner_advancedResolvent {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (E : ℝ) {η : ℝ}
    (hη : η ≠ 0) (ψ : H) :
    (⟪ψ, advancedResolvent E η A ψ⟫_ℂ).im = η * ‖advancedResolvent E η A ψ‖ ^ 2 := by
  rw [advancedResolvent_eq_retardedResolvent_neg,
    im_inner_retardedResolvent hA E (neg_ne_zero.mpr hη) ψ, neg_neg]

/-- Adjoint duality `(H_eff^ret(E))† = H_eff^adv(E)` for self-adjoint `P` and `H_op`. -/
theorem feshbachHeffRet_adjoint {P H_op : H →L[ℂ] H} (hP : IsSelfAdjoint P)
    (hH : IsSelfAdjoint H_op) (E η : ℝ) :
    (feshbachHeffRet P H_op E η).adjoint = feshbachHeffAdv P H_op E η := by
  have hQ := isSelfAdjoint_compProjCLM hP
  rw [feshbachHeffRet_def, feshbachHeffAdv_def, feshbachHeffCLM_def, feshbachHeffCLM_def, map_add,
    adjoint_comp, adjoint_comp, (isSelfAdjoint_projOpCLM hP hH).adjoint_eq,
    adjoint_projOpCLM_cross hP hH hQ, adjoint_projOpCLM_cross hQ hH hP,
    retardedResolvent_adjoint (isSelfAdjoint_envBlock hP hH) E η, ContinuousLinearMap.comp_assoc]
/-- Adjoint duality `(H_eff^adv(E))† = H_eff^ret(E)` for self-adjoint `P` and `H_op`. -/
theorem feshbachHeffAdv_adjoint {P H_op : H →L[ℂ] H} (hP : IsSelfAdjoint P)
    (hH : IsSelfAdjoint H_op) (E η : ℝ) :
    (feshbachHeffAdv P H_op E η).adjoint = feshbachHeffRet P H_op E η := by
  rw [← feshbachHeffRet_adjoint hP hH E η, adjoint_adjoint]

/-- Exact imaginary part of `⟪φ, H_eff^ret(E) φ⟫` for self-adjoint `P` and `H_op`. -/
theorem im_inner_feshbachHeffRet {P H_op : H →L[ℂ] H} (hP : IsSelfAdjoint P)
    (hH : IsSelfAdjoint H_op) (E : ℝ) {η : ℝ} (hη : η ≠ 0) (φ : H) :
    (⟪φ, feshbachHeffRet P H_op E η φ⟫_ℂ).im =
      -η * ‖retardedResolvent E η (projOpCLM (compProjCLM P) H_op (compProjCLM P))
        (projOpCLM (compProjCLM P) H_op P φ)‖ ^ 2 := by
  rw [feshbachHeffRet_apply, inner_add_right, add_im,
    im_inner_selfAdjoint_self (isSelfAdjoint_projOpCLM hP hH) φ, zero_add, ← adjoint_inner_left,
    adjoint_projOpCLM_cross hP hH (isSelfAdjoint_compProjCLM hP)]
  exact im_inner_retardedResolvent (isSelfAdjoint_envBlock hP hH) E hη _
/-- Non-positivity of `Im ⟪φ, H_eff^ret(E) φ⟫` when `η > 0`. -/
theorem im_inner_feshbachHeffRet_nonpos {P H_op : H →L[ℂ] H} (hP : IsSelfAdjoint P)
    (hH : IsSelfAdjoint H_op) (E : ℝ) {η : ℝ} (hη : 0 < η) (φ : H) :
    (⟪φ, feshbachHeffRet P H_op E η φ⟫_ℂ).im ≤ 0 := by
  rw [im_inner_feshbachHeffRet hP hH E hη.ne' φ]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le) (sq_nonneg _)
/-- Strict negativity of `Im ⟪φ, H_eff^ret(E) φ⟫` when `η > 0` and `QHP φ ≠ 0`. -/
theorem im_inner_feshbachHeffRet_neg {P H_op : H →L[ℂ] H} (hP : IsSelfAdjoint P)
    (hH : IsSelfAdjoint H_op) (E : ℝ) {η : ℝ} (hη : 0 < η) {φ : H}
    (hφ : projOpCLM (compProjCLM P) H_op P φ ≠ 0) :
    (⟪φ, feshbachHeffRet P H_op E η φ⟫_ℂ).im < 0 := by
  have hne : retardedResolvent E η (projOpCLM (compProjCLM P) H_op (compProjCLM P))
      (projOpCLM (compProjCLM P) H_op P φ) ≠ 0 := fun h0 ↦ by
    have hm := DFunLike.congr_fun (retardedResolvent_mul_eq_one
      (isSelfAdjoint_envBlock hP hH) E hη.ne') (projOpCLM (compProjCLM P) H_op P φ)
    rw [ContinuousLinearMap.comp_apply, h0, map_zero] at hm; exact hφ hm.symm
  rw [im_inner_feshbachHeffRet hP hH E hη.ne' φ]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hη) (sq_pos_of_pos (norm_pos_iff.mpr hne))

/-- Exact imaginary part of `⟪φ, H_eff^adv(E) φ⟫` for self-adjoint `P` and `H_op`. -/
theorem im_inner_feshbachHeffAdv {P H_op : H →L[ℂ] H} (hP : IsSelfAdjoint P)
    (hH : IsSelfAdjoint H_op) (E : ℝ) {η : ℝ} (hη : η ≠ 0) (φ : H) :
    (⟪φ, feshbachHeffAdv P H_op E η φ⟫_ℂ).im =
      η * ‖advancedResolvent E η (projOpCLM (compProjCLM P) H_op (compProjCLM P))
        (projOpCLM (compProjCLM P) H_op P φ)‖ ^ 2 := by
  rw [feshbachHeffAdv_eq_feshbachHeffRet_neg,
    im_inner_feshbachHeffRet hP hH E (neg_ne_zero.mpr hη) φ, neg_neg,
    advancedResolvent_eq_retardedResolvent_neg]
/-- Non-negativity of `Im ⟪φ, H_eff^adv(E) φ⟫` when `η > 0`. -/
theorem im_inner_feshbachHeffAdv_nonneg {P H_op : H →L[ℂ] H} (hP : IsSelfAdjoint P)
    (hH : IsSelfAdjoint H_op) (E : ℝ) {η : ℝ} (hη : 0 < η) (φ : H) :
    0 ≤ (⟪φ, feshbachHeffAdv P H_op E η φ⟫_ℂ).im := by
  rw [im_inner_feshbachHeffAdv hP hH E hη.ne' φ]; positivity

/-- Whenever `η > 0` and `QHP ≠ 0`, `feshbachHeffRet` is not self-adjoint. -/
theorem not_isSelfAdjoint_feshbachHeffRet {P H_op : H →L[ℂ] H} (hP : IsSelfAdjoint P)
    (hH : IsSelfAdjoint H_op) (E : ℝ) {η : ℝ} (hη : 0 < η)
    (hQHP : projOpCLM (compProjCLM P) H_op P ≠ 0) :
    ¬ IsSelfAdjoint (feshbachHeffRet P H_op E η) := by
  intro hsa
  obtain ⟨φ, hφ⟩ : ∃ φ : H, projOpCLM (compProjCLM P) H_op P φ ≠ 0 := by
    by_contra hnone; push Not at hnone; exact hQHP (ContinuousLinearMap.ext hnone)
  linarith [im_inner_feshbachHeffRet_neg hP hH E hη hφ, im_inner_selfAdjoint_self hsa φ]

/-- Concrete two-dimensional witness showing `feshbachHeffRet` is non-self-adjoint. -/
theorem feshbachHeffRet_counterexample_not_selfAdjoint (E : ℝ) {η : ℝ} (hη : 0 < η) :
    ¬ IsSelfAdjoint (feshbachHeffRet counterexampleProj counterexampleHamEnv E η) := by
  refine not_isSelfAdjoint_feshbachHeffRet isSelfAdjoint_counterexampleProj
    isSelfAdjoint_counterexampleHamEnv E hη fun h0 ↦ ?_
  have h := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1)
    (DFunLike.congr_fun h0 (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)))
  simp at h

/-- Explicit complex-eigenvalue witness for `feshbachHeffRet` on `counterexampleHamEnv`:
for any real `E` and `η ≠ 0`, `e₀ = (1, 0)` is an eigenvector with eigenvalue `(E - 1 + i η)⁻¹`;
at `E = 1, η = 1` the eigenvalue is `-i` with strictly negative imaginary part `-1 < 0`. -/
theorem feshbachHeffRet_counterexample_complex_eigenvalue :
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
    e₀ ≠ 0 ∧
      (∀ E : ℝ, ∀ η : ℝ, η ≠ 0 →
        feshbachHeffRet counterexampleProj counterexampleHamEnv E η e₀ =
          ((E : ℂ) - 1 + I * (η : ℂ))⁻¹ • e₀) ∧
      feshbachHeffRet counterexampleProj counterexampleHamEnv 1 1 e₀ = (-I) • e₀ ∧
      (-I).im < 0 := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
  have he₀ : e₀ ≠ 0 := fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by
    simpa [e₀] using congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v (0 : Fin 2)) h)
  have heig : ∀ E η : ℝ, η ≠ 0 →
      feshbachHeffRet counterexampleProj counterexampleHamEnv E η e₀ =
        ((E : ℂ) - 1 + I * (η : ℂ))⁻¹ • e₀ := fun E η hη ↦ by
    let Q := compProjCLM counterexampleProj
    let B := projOpCLM Q counterexampleHamEnv Q
    have hQHP : projOpCLM Q counterexampleHamEnv counterexampleProj e₀ = e₁ := by
      ext i; fin_cases i <;> simp [Q, e₀, e₁]
    have hz : ((E : ℂ) - 1 + I * (η : ℂ)) ≠ 0 := fun h ↦ hη (by
      have := congr_arg Complex.im h; simpa [add_im, sub_im, mul_im] using this)
    have hBe₁ : (((E : ℂ) + I * (η : ℂ)) • 1 - B)
        (((E : ℂ) - 1 + I * (η : ℂ))⁻¹ • e₁) = e₁ := by
      have hB_e₁ : B e₁ = e₁ := by ext i; fin_cases i <;> simp [B, Q, e₁]
      rw [sub_apply, smul_apply, one_apply_eq_self, map_smul, hB_e₁, smul_smul,
        ← sub_smul, show ((E : ℂ) + I * (η : ℂ)) * ((E : ℂ) - 1 + I * (η : ℂ))⁻¹ -
          ((E : ℂ) - 1 + I * (η : ℂ))⁻¹ = 1 by
          rw [← sub_one_mul, show (E : ℂ) + I * (η : ℂ) - 1 = (E : ℂ) - 1 + I * (η : ℂ) by ring,
            mul_inv_cancel₀ hz], one_smul]
    have hres : retardedResolvent E η B e₁ = ((E : ℂ) - 1 + I * (η : ℂ))⁻¹ • e₁ := by
      have h1 := DFunLike.congr_fun (mul_retardedResolvent_eq_one
        (isSelfAdjoint_envBlock isSelfAdjoint_counterexampleProj
          isSelfAdjoint_counterexampleHamEnv) E hη) (((E : ℂ) - 1 + I * (η : ℂ))⁻¹ • e₁)
      change (retardedResolvent E η B ∘L (((E : ℂ) + I * (η : ℂ)) • 1 - B))
          (((E : ℂ) - 1 + I * (η : ℂ))⁻¹ • e₁) = _ at h1
      rwa [ContinuousLinearMap.comp_apply, hBe₁] at h1
    have hPHP : projOpCLM counterexampleProj counterexampleHamEnv counterexampleProj e₀ = 0 := by
      ext i; fin_cases i <;> simp [e₀]
    have hPHQ : projOpCLM counterexampleProj counterexampleHamEnv Q e₁ = e₀ := by
      ext i; fin_cases i <;> simp [Q, e₀, e₁]
    rw [feshbachHeffRet_apply, hPHP, zero_add, hQHP, hres, map_smul, hPHQ]
  refine ⟨he₀, heig, ?_, by simp⟩
  have h1 := heig 1 1 one_ne_zero
  simpa [Complex.inv_I] using h1
end ResolventAndHeff

section FlatSpaceDispersion
private noncomputable def dispModRe (k ε : ℝ) : ℝ :=
  Real.sqrt ((Real.sqrt (k ^ 4 + ε ^ 2) + k ^ 2) / 2)
private noncomputable def dispModIm (k ε : ℝ) : ℝ :=
  Real.sqrt ((Real.sqrt (k ^ 4 + ε ^ 2) - k ^ 2) / 2)
private theorem k_sq_le_sqrt_k4_add_sq (k ε : ℝ) : k ^ 2 ≤ Real.sqrt (k ^ 4 + ε ^ 2) :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ε, show (k ^ 2) ^ 2 = k ^ 4 by ring])
private theorem dispModRe_pos {k ε : ℝ} (hk : k ≠ 0) : 0 < dispModRe k ε :=
  Real.sqrt_pos.mpr (by linarith [sq_pos_of_ne_zero hk, k_sq_le_sqrt_k4_add_sq k ε])
private theorem dispModIm_pos (k : ℝ) {ε : ℝ} (hε : ε ≠ 0) : 0 < dispModIm k ε :=
  Real.sqrt_pos.mpr (by
    have hlt : k ^ 2 < Real.sqrt (k ^ 4 + ε ^ 2) := (Real.lt_sqrt (sq_nonneg k)).mpr
      (by nlinarith [sq_pos_of_ne_zero hε, show (k ^ 2) ^ 2 = k ^ 4 by ring])
    linarith)

/-- Exact complex wave-number root `K` of `K^2 = k^2 + iε` in the first or third quadrant. -/
def dispRootPlus (k ε : ℝ) : ℂ :=
  (if 0 ≤ k then (1 : ℂ) else -1) * ((dispModRe k ε : ℂ) + I * (dispModIm k ε : ℂ))
/-- Defining equation for `dispRootPlus`. -/
theorem dispRootPlus_def (k ε : ℝ) : dispRootPlus k ε = (if 0 ≤ k then (1 : ℂ) else -1) *
    ((Real.sqrt ((Real.sqrt (k ^ 4 + ε ^ 2) + k ^ 2) / 2) : ℂ) +
      I * (Real.sqrt ((Real.sqrt (k ^ 4 + ε ^ 2) - k ^ 2) / 2) : ℂ)) := by
  rw [dispRootPlus, dispModRe, dispModIm]
/-- Real part of `dispRootPlus k ε` for `0 ≤ k`. -/
theorem dispRootPlus_re_of_nonneg {k : ℝ} (hk : 0 ≤ k) (ε : ℝ) :
    (dispRootPlus k ε).re = Real.sqrt ((Real.sqrt (k ^ 4 + ε ^ 2) + k ^ 2) / 2) := by
  rw [dispRootPlus_def, ite_eq_left_iff.mpr (fun h ↦ (h hk).elim), one_mul]; simp
/-- Imaginary part of `dispRootPlus k ε` for `0 ≤ k`. -/
theorem dispRootPlus_im_of_nonneg {k : ℝ} (hk : 0 ≤ k) (ε : ℝ) :
    (dispRootPlus k ε).im = Real.sqrt ((Real.sqrt (k ^ 4 + ε ^ 2) - k ^ 2) / 2) := by
  rw [dispRootPlus_def, ite_eq_left_iff.mpr (fun h ↦ (h hk).elim), one_mul]; simp
/-- Real part of `dispRootPlus k ε` for `k < 0`. -/
theorem dispRootPlus_re_of_neg {k : ℝ} (hk : k < 0) (ε : ℝ) :
    (dispRootPlus k ε).re = -Real.sqrt ((Real.sqrt (k ^ 4 + ε ^ 2) + k ^ 2) / 2) := by
  rw [dispRootPlus_def, ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr hk h).elim), neg_one_mul]; simp
/-- Imaginary part of `dispRootPlus k ε` for `k < 0`. -/
theorem dispRootPlus_im_of_neg {k : ℝ} (hk : k < 0) (ε : ℝ) :
    (dispRootPlus k ε).im = -Real.sqrt ((Real.sqrt (k ^ 4 + ε ^ 2) - k ^ 2) / 2) := by
  rw [dispRootPlus_def, ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr hk h).elim), neg_one_mul]; simp

/-- Exact complex wave-number root `K` of `K^2 = k^2 - iε` in the fourth or second quadrant. -/
def dispRootMinus (k ε : ℝ) : ℂ := starRingEnd ℂ (dispRootPlus k ε)
/-- Defining equation for `dispRootMinus`. -/
theorem dispRootMinus_def (k ε : ℝ) : dispRootMinus k ε = starRingEnd ℂ (dispRootPlus k ε) := by
  rw [dispRootMinus]
/-- Real part of `dispRootMinus k ε`. -/
@[simp] theorem dispRootMinus_re (k ε : ℝ) : (dispRootMinus k ε).re = (dispRootPlus k ε).re := by
  rw [dispRootMinus_def, conj_re]
/-- Imaginary part of `dispRootMinus k ε`. -/
@[simp] theorem dispRootMinus_im (k ε : ℝ) : (dispRootMinus k ε).im = -(dispRootPlus k ε).im := by
  rw [dispRootMinus_def, conj_im]

/-- Exact quadratic identity `(dispRootPlus k ε)^2 = k^2 + iε` for `0 ≤ ε`. -/
theorem dispRootPlus_sq (k : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (dispRootPlus k ε) ^ 2 = (k : ℂ) ^ 2 + I * (ε : ℂ) := by
  let r := Real.sqrt (k ^ 4 + ε ^ 2)
  have hu : (dispModRe k ε) ^ 2 = (r + k ^ 2) / 2 :=
    Real.sq_sqrt (by linarith [sq_nonneg k, k_sq_le_sqrt_k4_add_sq k ε])
  have hv : (dispModIm k ε) ^ 2 = (r - k ^ 2) / 2 :=
    Real.sq_sqrt (by linarith [k_sq_le_sqrt_k4_add_sq k ε])
  have huv : 2 * dispModRe k ε * dispModIm k ε = ε := by
    have hsq : (2 * dispModRe k ε * dispModIm k ε) ^ 2 = ε ^ 2 := by
      rw [show (2 * dispModRe k ε * dispModIm k ε) ^ 2 =
        4 * (dispModRe k ε) ^ 2 * (dispModIm k ε) ^ 2 by ring, hu, hv]
      linarith [Real.sq_sqrt (by positivity : 0 ≤ k ^ 4 + ε ^ 2)]
    have hnn : 0 ≤ 2 * dispModRe k ε * dispModIm k ε :=
      mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    exact (sq_eq_sq₀ hnn hε).mp hsq
  have hsq_uv : ((dispModRe k ε : ℂ) + I * (dispModIm k ε : ℂ)) ^ 2 =
      (((dispModRe k ε) ^ 2 - (dispModIm k ε) ^ 2 : ℝ) : ℂ) +
        I * ((2 * dispModRe k ε * dispModIm k ε : ℝ) : ℂ) := by
    apply Complex.ext <;> [simp [sq]; (simp [sq]; ring)]
  have hsgn : (if 0 ≤ k then (1 : ℂ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
  rw [dispRootPlus, mul_pow, hsgn, one_mul, hsq_uv, hu, hv, huv,
    show (r + k ^ 2) / 2 - (r - k ^ 2) / 2 = k ^ 2 by ring, ofReal_pow]

/-- Exact quadratic identity `(dispRootMinus k ε)^2 = k^2 - iε` for `0 ≤ ε`. -/
theorem dispRootMinus_sq (k : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (dispRootMinus k ε) ^ 2 = (k : ℂ) ^ 2 - I * (ε : ℂ) := by
  rw [dispRootMinus_def, ← map_pow, dispRootPlus_sq k hε]; simp [sub_eq_add_neg]

/-- Connection to `dispersionEnergy`: `E(dispRootPlus k ε) = E(k) + iη`. -/
theorem dispersionEnergy_dispRootPlus {ℏ m η : ℝ} (hℏ : ℏ ≠ 0) (hm : m ≠ 0)
    (hε : 0 ≤ 2 * m * η / ℏ ^ 2) (k : ℝ) :
    dispersionEnergy ℏ m (dispRootPlus k (2 * m * η / ℏ ^ 2)) =
      dispersionEnergy ℏ m (k : ℂ) + I * (η : ℂ) := by
  rw [dispersionEnergy_def, dispersionEnergy_def, dispRootPlus_sq k hε]
  push_cast; field_simp [ofReal_ne_zero.mpr hℏ, ofReal_ne_zero.mpr hm]
/-- Connection to `dispersionEnergy`: `E(dispRootMinus k ε) = E(k) - iη`. -/
theorem dispersionEnergy_dispRootMinus {ℏ m η : ℝ} (hℏ : ℏ ≠ 0) (hm : m ≠ 0)
    (hε : 0 ≤ 2 * m * η / ℏ ^ 2) (k : ℝ) :
    dispersionEnergy ℏ m (dispRootMinus k (2 * m * η / ℏ ^ 2)) =
      dispersionEnergy ℏ m (k : ℂ) - I * (η : ℂ) := by
  rw [dispersionEnergy_def, dispersionEnergy_def, dispRootMinus_sq k hε]
  push_cast; field_simp [ofReal_ne_zero.mpr hℏ, ofReal_ne_zero.mpr hm]

/-- Complete characterization of all roots of `K^2 = k^2 + iε` (`0 ≤ ε`). -/
theorem eq_dispRootPlus_or_neg_iff (K : ℂ) (k : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    K ^ 2 = (k : ℂ) ^ 2 + I * (ε : ℂ) ↔ K = dispRootPlus k ε ∨ K = -dispRootPlus k ε := by
  rw [← dispRootPlus_sq k hε, ← sub_eq_zero,
    show K ^ 2 - dispRootPlus k ε ^ 2 = (K - dispRootPlus k ε) * (K + dispRootPlus k ε) by ring,
    mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
/-- Complete characterization of all roots of `K^2 = k^2 - iε` (`0 ≤ ε`). -/
theorem eq_dispRootMinus_or_neg_iff (K : ℂ) (k : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    K ^ 2 = (k : ℂ) ^ 2 - I * (ε : ℂ) ↔ K = dispRootMinus k ε ∨ K = -dispRootMinus k ε := by
  rw [← dispRootMinus_sq k hε, ← sub_eq_zero, show K ^ 2 - dispRootMinus k ε ^ 2 =
    (K - dispRootMinus k ε) * (K + dispRootMinus k ε) by ring,
    mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- `dispRootPlus k ε` lies in the first quadrant (`Re > 0, Im > 0`) for `k > 0, ε > 0`. -/
theorem dispRootPlus_quad_one {k ε : ℝ} (hk : 0 < k) (hε : 0 < ε) :
    0 < (dispRootPlus k ε).re ∧ 0 < (dispRootPlus k ε).im := by
  rw [dispRootPlus_re_of_nonneg hk.le ε, dispRootPlus_im_of_nonneg hk.le ε]
  exact ⟨dispModRe_pos hk.ne', dispModIm_pos k hε.ne'⟩
/-- `dispRootPlus k ε` lies in the third quadrant (`Re < 0, Im < 0`) for `k < 0, ε > 0`. -/
theorem dispRootPlus_quad_three {k ε : ℝ} (hk : k < 0) (hε : 0 < ε) :
    (dispRootPlus k ε).re < 0 ∧ (dispRootPlus k ε).im < 0 := by
  rw [dispRootPlus_re_of_neg hk ε, dispRootPlus_im_of_neg hk ε]
  exact ⟨neg_lt_zero.mpr (dispModRe_pos hk.ne), neg_lt_zero.mpr (dispModIm_pos k hε.ne')⟩
/-- `dispRootMinus k ε` lies in the fourth quadrant (`Re > 0, Im < 0`) for `k > 0, ε > 0`. -/
theorem dispRootMinus_quad_four {k ε : ℝ} (hk : 0 < k) (hε : 0 < ε) :
    0 < (dispRootMinus k ε).re ∧ (dispRootMinus k ε).im < 0 := by
  have h := dispRootPlus_quad_one hk hε; simp [h.1, neg_lt_zero.mpr h.2]
/-- `dispRootMinus k ε` lies in the second quadrant (`Re < 0, Im > 0`) for `k < 0, ε > 0`. -/
theorem dispRootMinus_quad_two {k ε : ℝ} (hk : k < 0) (hε : 0 < ε) :
    (dispRootMinus k ε).re < 0 ∧ 0 < (dispRootMinus k ε).im := by
  have h := dispRootPlus_quad_three hk hε; simp [h.1, neg_pos.mpr h.2]

/-- Any root of `K^2 = k^2 + iε` (`ε > 0`) satisfies `2 Re(K) Im(K) = ε > 0` in Q1/Q3. -/
theorem quadrant_of_sq_eq_add_I_mul {K : ℂ} {k ε : ℝ} (hε : 0 < ε)
    (hK : K ^ 2 = (k : ℂ) ^ 2 + I * (ε : ℂ)) :
    2 * K.re * K.im = ε ∧ ((0 < K.re ∧ 0 < K.im) ∨ (K.re < 0 ∧ K.im < 0)) := by
  have him : 2 * K.re * K.im = ε := by
    have := congr_arg Complex.im hK; simp [sq] at this; linarith
  exact ⟨him, mul_pos_iff.mp (by linarith)⟩
/-- Any root of `K^2 = k^2 - iε` (`ε > 0`) satisfies `2 Re(K) Im(K) = -ε < 0` in Q4/Q2. -/
theorem quadrant_of_sq_eq_sub_I_mul {K : ℂ} {k ε : ℝ} (hε : 0 < ε)
    (hK : K ^ 2 = (k : ℂ) ^ 2 - I * (ε : ℂ)) :
    2 * K.re * K.im = -ε ∧ ((0 < K.re ∧ K.im < 0) ∨ (K.re < 0 ∧ 0 < K.im)) := by
  have him : 2 * K.re * K.im = -ε := by
    have := congr_arg Complex.im hK; simp [sq] at this; linarith
  exact ⟨him, mul_neg_iff.mp (by linarith)⟩

/-- The plane wave `x ↦ exp(i K x)` solves the free-space Schrödinger equation. -/
theorem hasDerivAt_plane_wave_schrodinger (ℏ m : ℝ) (K : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (I * K) * exp (I * K * (y : ℂ)))
      (-(K ^ 2) * exp (I * K * (x : ℂ))) x ∧
    -(((ℏ : ℂ) ^ 2) / (2 * (m : ℂ))) * (-(K ^ 2) * exp (I * K * (x : ℂ))) =
      dispersionEnergy ℏ m K * exp (I * K * (x : ℂ)) := by
  have hd : HasDerivAt (fun y : ℝ ↦ exp (I * K * (y : ℂ))) ((I * K) * exp (I * K * (x : ℂ))) x := by
    simpa [mul_comm] using ((ofRealCLM.hasDerivAt (x := x)).const_mul (I * K)).cexp
  refine ⟨?_, by rw [dispersionEnergy_def]; ring⟩
  convert hd.const_mul (I * K) using 1
  linear_combination -exp (I * K * (x : ℂ)) * K ^ 2 * I_sq

private theorem norm_exp_I_mul_ofReal (K : ℂ) (x : ℝ) :
    ‖exp (I * K * (x : ℂ))‖ = Real.exp (-K.im * x) := by rw [Complex.norm_exp]; simp [mul_re]

private theorem tendsto_norm_exp_of_im_pos {K : ℂ} (hK : 0 < K.im) :
    Tendsto (fun x : ℝ ↦ ‖exp (I * K * (x : ℂ))‖) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ ↦ ‖exp (I * K * (x : ℂ))‖) atBot atTop := by
  simp_rw [norm_exp_I_mul_ofReal]
  exact ⟨Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hK)),
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atBot_of_neg (neg_lt_zero.mpr hK))⟩
private theorem tendsto_norm_exp_of_im_neg {K : ℂ} (hK : K.im < 0) :
    Tendsto (fun x : ℝ ↦ ‖exp (I * K * (x : ℂ))‖) atBot (𝓝 0) ∧
    Tendsto (fun x : ℝ ↦ ‖exp (I * K * (x : ℂ))‖) atTop atTop := by
  simp_rw [norm_exp_I_mul_ofReal]
  exact ⟨Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (neg_pos.mpr hK)),
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (neg_pos.mpr hK))⟩
private theorem tendsto_norm_exp_iff_im {K : ℂ} (hK : K.im ≠ 0) :
    (Tendsto (fun x : ℝ ↦ ‖exp (I * K * (x : ℂ))‖) atTop (𝓝 0) ↔ 0 < K.im) ∧
    (Tendsto (fun x : ℝ ↦ ‖exp (I * K * (x : ℂ))‖) atBot (𝓝 0) ↔ K.im < 0) := by
  rcases hK.lt_or_gt with h | h
  · exact ⟨⟨fun ht ↦ (not_tendsto_atTop_of_tendsto_nhds ht (tendsto_norm_exp_of_im_neg h).2).elim,
      fun h0 ↦ (h.asymm h0).elim⟩, ⟨fun _ ↦ h, fun _ ↦ (tendsto_norm_exp_of_im_neg h).1⟩⟩
  · exact ⟨⟨fun _ ↦ h, fun _ ↦ (tendsto_norm_exp_of_im_pos h).1⟩,
      ⟨fun ht ↦ (not_tendsto_atTop_of_tendsto_nhds ht (tendsto_norm_exp_of_im_pos h).2).elim,
      fun h0 ↦ (h.asymm h0).elim⟩⟩

/-- Outgoing spatial selection for `dispRootPlus` when `k > 0`. -/
theorem tendsto_norm_exp_dispRootPlus_pos {k ε : ℝ} (hk : 0 < k) (hε : 0 < ε) :
    Tendsto (fun x : ℝ ↦ ‖exp (I * dispRootPlus k ε * (x : ℂ))‖) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ ↦ ‖exp (I * dispRootPlus k ε * (x : ℂ))‖) atBot atTop :=
  tendsto_norm_exp_of_im_pos (dispRootPlus_quad_one hk hε).2
/-- Outgoing spatial selection for `dispRootPlus` when `k < 0`. -/
theorem tendsto_norm_exp_dispRootPlus_neg {k ε : ℝ} (hk : k < 0) (hε : 0 < ε) :
    Tendsto (fun x : ℝ ↦ ‖exp (I * dispRootPlus k ε * (x : ℂ))‖) atBot (𝓝 0) ∧
    Tendsto (fun x : ℝ ↦ ‖exp (I * dispRootPlus k ε * (x : ℂ))‖) atTop atTop :=
  tendsto_norm_exp_of_im_neg (dispRootPlus_quad_three hk hε).2
/-- Incoming spatial selection for `dispRootMinus` when `k > 0`. -/
theorem tendsto_norm_exp_dispRootMinus_pos {k ε : ℝ} (hk : 0 < k) (hε : 0 < ε) :
    Tendsto (fun x : ℝ ↦ ‖exp (I * dispRootMinus k ε * (x : ℂ))‖) atBot (𝓝 0) ∧
    Tendsto (fun x : ℝ ↦ ‖exp (I * dispRootMinus k ε * (x : ℂ))‖) atTop atTop :=
  tendsto_norm_exp_of_im_neg (dispRootMinus_quad_four hk hε).2
/-- Incoming spatial selection for `dispRootMinus` when `k < 0`. -/
theorem tendsto_norm_exp_dispRootMinus_neg {k ε : ℝ} (hk : k < 0) (hε : 0 < ε) :
    Tendsto (fun x : ℝ ↦ ‖exp (I * dispRootMinus k ε * (x : ℂ))‖) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ ↦ ‖exp (I * dispRootMinus k ε * (x : ℂ))‖) atBot atTop :=
  tendsto_norm_exp_of_im_pos (dispRootMinus_quad_two hk hε).2

/-- Outgoing-wave selection from spatial decay for roots of `K^2 = k^2 + iε`. -/
theorem outgoing_wave_of_sq_eq_add_I {K : ℂ} {k ε : ℝ} (hε : 0 < ε)
    (hK : K ^ 2 = (k : ℂ) ^ 2 + I * (ε : ℂ)) :
    (Tendsto (fun x : ℝ ↦ ‖exp (I * K * (x : ℂ))‖) atTop (𝓝 0) ↔ 0 < K.re) ∧
    (Tendsto (fun x : ℝ ↦ ‖exp (I * K * (x : ℂ))‖) atBot (𝓝 0) ↔ K.re < 0) := by
  have hq := (quadrant_of_sq_eq_add_I_mul hε hK).2
  have him0 : K.im ≠ 0 := by rcases hq with ⟨_, hi⟩ | ⟨_, hi⟩ <;> [exact hi.ne'; exact hi.ne]
  exact ⟨(tendsto_norm_exp_iff_im him0).1.trans
      (by rcases hq with ⟨_, _⟩ | ⟨_, _⟩ <;> constructor <;> intro _ <;> linarith),
    (tendsto_norm_exp_iff_im him0).2.trans
      (by rcases hq with ⟨_, _⟩ | ⟨_, _⟩ <;> constructor <;> intro _ <;> linarith)⟩
/-- Incoming-wave selection from spatial decay for roots of `K^2 = k^2 - iε`. -/
theorem incoming_wave_of_sq_eq_sub_I {K : ℂ} {k ε : ℝ} (hε : 0 < ε)
    (hK : K ^ 2 = (k : ℂ) ^ 2 - I * (ε : ℂ)) :
    (Tendsto (fun x : ℝ ↦ ‖exp (I * K * (x : ℂ))‖) atTop (𝓝 0) ↔ K.re < 0) ∧
    (Tendsto (fun x : ℝ ↦ ‖exp (I * K * (x : ℂ))‖) atBot (𝓝 0) ↔ 0 < K.re) := by
  have hq := (quadrant_of_sq_eq_sub_I_mul hε hK).2
  have him0 : K.im ≠ 0 := by rcases hq with ⟨_, hi⟩ | ⟨_, hi⟩ <;> [exact hi.ne; exact hi.ne']
  exact ⟨(tendsto_norm_exp_iff_im him0).1.trans
      (by rcases hq with ⟨_, _⟩ | ⟨_, _⟩ <;> constructor <;> intro _ <;> linarith),
    (tendsto_norm_exp_iff_im him0).2.trans
      (by rcases hq with ⟨_, _⟩ | ⟨_, _⟩ <;> constructor <;> intro _ <;> linarith)⟩

private theorem approx_sq_formula {k c : ℝ} (hk : k ≠ 0) (ε : ℝ) :
    ((k : ℂ) + I * ((ε / (c * |k|) : ℝ) : ℂ) * (Real.sign k : ℂ)) ^ 2 =
      ((k ^ 2 - ε ^ 2 / (c ^ 2 * k ^ 2) : ℝ) : ℂ) + I * ((2 * ε / c : ℝ) : ℂ) := by
  have hs : k * Real.sign k = |k| ∧ Real.sign k ^ 2 = 1 := by
    rcases hk.lt_or_gt with h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]; exact ⟨by ring, by norm_num⟩
    · rw [Real.sign_of_pos h, abs_of_pos h]; exact ⟨by ring, by norm_num⟩
  have h1 : k * (ε / (c * |k|) * Real.sign k) = ε / c := by
    rw [show k * (ε / (c * |k|) * Real.sign k) = ε / c * ((k * Real.sign k) / |k|) by ring,
      hs.1, div_self (abs_ne_zero.mpr hk), mul_one]
  have h2 : (ε / (c * |k|) * Real.sign k) ^ 2 = ε ^ 2 / (c ^ 2 * k ^ 2) := by
    rw [mul_pow, hs.2, mul_one, div_pow, mul_pow, sq_abs]
  calc ((k : ℂ) + I * ((ε / (c * |k|) : ℝ) : ℂ) * (Real.sign k : ℂ)) ^ 2
      = (k : ℂ) ^ 2 + 2 * I * ((k * (ε / (c * |k|) * Real.sign k) : ℝ) : ℂ) +
          I ^ 2 * (((ε / (c * |k|) * Real.sign k) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    _ = _ := by rw [h1, h2, I_sq]; push_cast; ring

/-- Exact square of `k + i (ε / |k|) sgn k`, showing the `2ε` imaginary factor error. -/
theorem hatano_approx_sq {k : ℝ} (hk : k ≠ 0) (ε : ℝ) :
    ((k : ℂ) + I * ((ε / |k| : ℝ) : ℂ) * (Real.sign k : ℂ)) ^ 2 =
      ((k ^ 2 - ε ^ 2 / k ^ 2 : ℝ) : ℂ) + I * ((2 * ε : ℝ) : ℂ) := by
  simpa using approx_sq_formula (c := 1) hk ε
/-- Erratum refutation: `K = k + i (ε/|k|) sgn k` fails to solve `K^2 = k^2 + iε`. -/
theorem erratum_eq457_approx_false :
    ¬ ∀ k ε : ℝ, k ≠ 0 → 0 < ε →
      let δ := ε / |k|
      ((k : ℂ) + I * (δ : ℂ) * (Real.sign k : ℂ)) ^ 2 = (k : ℂ) ^ 2 + I * (ε : ℂ) := by
  intro hall; have him := congr_arg Complex.im (hall 1 1 one_ne_zero one_pos)
  rw [hatano_approx_sq one_ne_zero 1] at him; simp at him
/-- Even at first order in `ε`, `δ = ε / |k|` gives `Im(K^2) = 2ε ≠ ε`. -/
theorem erratum_eq457_first_order_false {k ε : ℝ} (hk : k ≠ 0) (hε : ε ≠ 0) :
    (((k : ℂ) + I * ((ε / |k| : ℝ) : ℂ) * (Real.sign k : ℂ)) ^ 2).im = 2 * ε ∧
      (((k : ℂ) + I * ((ε / |k| : ℝ) : ℂ) * (Real.sign k : ℂ)) ^ 2).im ≠ ε := by
  rw [hatano_approx_sq hk ε, add_im, ofReal_im, zero_add, mul_im, I_re, I_im, ofReal_re,
    ofReal_im, zero_mul, one_mul, zero_add]
  exact ⟨rfl, fun h ↦ hε (by linarith)⟩
/-- Sharp residual of the corrected first-order approximation `k + i (ε / (2|k|)) sgn k`. -/
theorem dispRootPlus_corrected_approx_sq {k : ℝ} (hk : k ≠ 0) (ε : ℝ) :
    ((k : ℂ) + I * ((ε / (2 * |k|) : ℝ) : ℂ) * (Real.sign k : ℂ)) ^ 2 -
        ((k : ℂ) ^ 2 + I * (ε : ℂ)) = -((ε ^ 2 / (4 * k ^ 2) : ℝ) : ℂ) ∧
    ‖((k : ℂ) + I * ((ε / (2 * |k|) : ℝ) : ℂ) * (Real.sign k : ℂ)) ^ 2 -
        ((k : ℂ) ^ 2 + I * (ε : ℂ))‖ = ε ^ 2 / (4 * k ^ 2) := by
  have heq : ((k : ℂ) + I * ((ε / (2 * |k|) : ℝ) : ℂ) * (Real.sign k : ℂ)) ^ 2 -
      ((k : ℂ) ^ 2 + I * (ε : ℂ)) = -((ε ^ 2 / (4 * k ^ 2) : ℝ) : ℂ) := by
    rw [approx_sq_formula hk ε]; push_cast; ring
  exact ⟨heq, by rw [heq, norm_neg, norm_real, Real.norm_of_nonneg (by positivity)]⟩
/-- Sharp approximation bound between `dispRootPlus k ε` and `k + i (ε / (2|k|)) sgn k`. -/
theorem dispRootPlus_corrected_approx_bound {k ε : ℝ} (hk : k ≠ 0) (hε : 0 ≤ ε) :
    ‖dispRootPlus k ε - ((k : ℂ) + I * ((ε / (2 * |k|) : ℝ) : ℂ) * (Real.sign k : ℂ))‖ ≤
      ε ^ 2 / (8 * |k| ^ 3) := by
  set K₀ : ℂ := (k : ℂ) + I * ((ε / (2 * |k|) : ℝ) : ℂ) * (Real.sign k : ℂ)
  have hdiff_sq : (dispRootPlus k ε - K₀) * (dispRootPlus k ε + K₀) =
      ((ε ^ 2 / (4 * k ^ 2) : ℝ) : ℂ) := by
    linear_combination (dispRootPlus_sq k hε) - (dispRootPlus_corrected_approx_sq hk ε).1
  have hK₀_re : K₀.re = k := by
    dsimp only [K₀]
    rw [add_re, ofReal_re, mul_assoc, ← ofReal_mul, mul_re, I_re, I_im, ofReal_re, ofReal_im]
    ring
  have hmod : |k| ≤ dispModRe k ε :=
    Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [k_sq_le_sqrt_k4_add_sq k ε])
  have hsum : 2 * |k| ≤ ‖dispRootPlus k ε + K₀‖ := by
    rcases hk.lt_or_gt with hlt | hgt
    · rw [abs_of_neg hlt] at hmod ⊢
      have hre : 2 * -k ≤ -(dispRootPlus k ε + K₀).re := by
        rw [add_re, dispRootPlus_re_of_neg hlt ε, hK₀_re]
        change 2 * -k ≤ -(-dispModRe k ε + k)
        linarith
      exact hre.trans ((neg_le_abs _).trans (abs_re_le_norm _))
    · rw [abs_of_pos hgt] at hmod ⊢
      have hre : 2 * k ≤ (dispRootPlus k ε + K₀).re := by
        rw [add_re, dispRootPlus_re_of_nonneg hgt.le ε, hK₀_re]
        change 2 * k ≤ dispModRe k ε + k
        linarith
      exact hre.trans ((le_abs_self _).trans (abs_re_le_norm _))
  have hp : ‖dispRootPlus k ε - K₀‖ * (2 * |k|) ≤ ε ^ 2 / (4 * k ^ 2) :=
    (mul_le_mul_of_nonneg_left hsum (norm_nonneg _)).trans_eq <| by
      rw [← norm_mul, hdiff_sq, norm_real, Real.norm_of_nonneg (by positivity)]
  refine ((le_div_iff₀ (by positivity)).mpr hp).trans_eq ?_
  rw [show k ^ 2 = |k| ^ 2 from (sq_abs k).symm]; ring
end FlatSpaceDispersion

section FourierContourGreensFunctions
section IntDefs
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
/-- Truncated Fourier integral `(2π)⁻¹ ∫_{-X}^X exp(-i E t / ℏ) G^ret(E) dE`. -/
def retardedGreensInt (η ℏ t : ℝ) (A : H →L[ℂ] H) (X : ℝ) : H →L[ℂ] H :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) • ∫ E in (-X)..X,
    exp (-(I * (E : ℂ) * (t : ℂ) / (ℏ : ℂ))) • retardedResolvent E η A
/-- Defining equation for `retardedGreensInt`. -/
theorem retardedGreensInt_def (η ℏ t : ℝ) (A : H →L[ℂ] H) (X : ℝ) :
    retardedGreensInt η ℏ t A X = ((1 / (2 * Real.pi) : ℝ) : ℂ) • ∫ E in (-X)..X,
      exp (-(I * (E : ℂ) * (t : ℂ) / (ℏ : ℂ))) • retardedResolvent E η A := by
  rw [retardedGreensInt]
/-- Truncated Fourier integral `(2π)⁻¹ ∫_{-X}^X exp(-i E t / ℏ) G^adv(E) dE`. -/
def advancedGreensInt (η ℏ t : ℝ) (A : H →L[ℂ] H) (X : ℝ) : H →L[ℂ] H :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) • ∫ E in (-X)..X,
    exp (-(I * (E : ℂ) * (t : ℂ) / (ℏ : ℂ))) • advancedResolvent E η A
/-- Defining equation for `advancedGreensInt`. -/
theorem advancedGreensInt_def (η ℏ t : ℝ) (A : H →L[ℂ] H) (X : ℝ) :
    advancedGreensInt η ℏ t A X = ((1 / (2 * Real.pi) : ℝ) : ℂ) • ∫ E in (-X)..X,
      exp (-(I * (E : ℂ) * (t : ℂ) / (ℏ : ℂ))) • advancedResolvent E η A := by
  rw [advancedGreensInt]
private noncomputable def shiftOp (η : ℝ) (A : H →L[ℂ] H) : H →L[ℂ] H :=
  A - (I * (η : ℂ)) • (1 : H →L[ℂ] H)
private theorem shiftOp_sub_eq (z : ℂ) (η : ℝ) (A : H →L[ℂ] H) :
    z • (1 : H →L[ℂ] H) - shiftOp η A = (z + I * (η : ℂ)) • 1 - A := by rw [shiftOp, add_smul]; abel
private theorem retardedResolvent_eq_inverse_shiftOp (E η : ℝ) (A : H →L[ℂ] H) :
    retardedResolvent E η A = Ring.inverse ((E : ℂ) • 1 - shiftOp η A) := by
  rw [retardedResolvent_def, shiftOp_sub_eq]
end IntDefs

section ContourProofs
private noncomputable def rectSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (x₀ x₁ y₀ y₁ : ℝ) : E :=
  ((∫ x : ℝ in x₀..x₁, f ((x : ℂ) + (y₀ : ℂ) * I)) -
    (∫ x : ℝ in x₀..x₁, f ((x : ℂ) + (y₁ : ℂ) * I))) +
    I • (∫ y : ℝ in y₀..y₁, f ((x₁ : ℂ) + (y : ℂ) * I)) -
    I • (∫ y : ℝ in y₀..y₁, f ((x₀ : ℂ) + (y : ℂ) * I))
private theorem rectSum_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {x₀ x₁ y₀ y₁ : ℝ} (hf : DifferentiableOn ℂ f ([[x₀, x₁]] ×ℂ [[y₀, y₁]])) :
    rectSum f x₀ x₁ y₀ y₁ = 0 :=
  integral_boundary_rect_eq_zero_of_differentiableOn f { re := x₀, im := y₀ }
    { re := x₁, im := y₁ } hf
private theorem ii_horiz {E : Type*} [NormedAddCommGroup E] {h : ℂ → E}
    {S : Set ℂ} (hh : ContinuousOn h S) {y x₀ x₁ : ℝ}
    (hm : ∀ x : ℝ, ((x : ℂ) + (y : ℂ) * I) ∈ S) :
    IntervalIntegrable (fun x : ℝ ↦ h ((x : ℂ) + (y : ℂ) * I)) volume x₀ x₁ :=
  (hh.comp (continuous_ofReal.add continuous_const).continuousOn
    (fun x _ ↦ hm x)).intervalIntegrable
private theorem ii_vert {E : Type*} [NormedAddCommGroup E] {h : ℂ → E}
    {S : Set ℂ} (hh : ContinuousOn h S) {x y₀ y₁ : ℝ}
    (hm : ∀ y : ℝ, ((x : ℂ) + (y : ℂ) * I) ∈ S) :
    IntervalIntegrable (fun y : ℝ ↦ h ((x : ℂ) + (y : ℂ) * I)) volume y₀ y₁ :=
  (hh.comp (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn
    (fun y _ ↦ hm y)).intervalIntegrable
private theorem rectSum_sub_of_continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℂ → E} {x₀ x₁ y₀ y₁ : ℝ} {Sf Sg : Set ℂ} (hf : ContinuousOn f Sf)
    (hg : ContinuousOn g Sg)
    (hf_h : ∀ y ∈ ({y₀, y₁} : Set ℝ), ∀ x : ℝ, ((x : ℂ) + (y : ℂ) * I) ∈ Sf)
    (hf_v : ∀ x ∈ ({x₀, x₁} : Set ℝ), ∀ y : ℝ, ((x : ℂ) + (y : ℂ) * I) ∈ Sf)
    (hg_h : ∀ y ∈ ({y₀, y₁} : Set ℝ), ∀ x : ℝ, ((x : ℂ) + (y : ℂ) * I) ∈ Sg)
    (hg_v : ∀ x ∈ ({x₀, x₁} : Set ℝ), ∀ y : ℝ, ((x : ℂ) + (y : ℂ) * I) ∈ Sg) :
    rectSum (fun z ↦ f z - g z) x₀ x₁ y₀ y₁ = rectSum f x₀ x₁ y₀ y₁ - rectSum g x₀ x₁ y₀ y₁ := by
  have ih₀ := intervalIntegral.integral_sub
    (ii_horiz hf (hf_h y₀ (by simp)) (x₀ := x₀) (x₁ := x₁))
    (ii_horiz hg (hg_h y₀ (by simp)) (x₀ := x₀) (x₁ := x₁))
  have ih₁ := intervalIntegral.integral_sub
    (ii_horiz hf (hf_h y₁ (by simp)) (x₀ := x₀) (x₁ := x₁))
    (ii_horiz hg (hg_h y₁ (by simp)) (x₀ := x₀) (x₁ := x₁))
  have iv₁ := intervalIntegral.integral_sub
    (ii_vert hf (hf_v x₁ (by simp)) (y₀ := y₀) (y₁ := y₁))
    (ii_vert hg (hg_v x₁ (by simp)) (y₀ := y₀) (y₁ := y₁))
  have iv₀ := intervalIntegral.integral_sub
    (ii_vert hf (hf_v x₀ (by simp)) (y₀ := y₀) (y₁ := y₁))
    (ii_vert hg (hg_v x₀ (by simp)) (y₀ := y₀) (y₁ := y₁))
  simp only [rectSum, ih₀, ih₁, iv₁, iv₀, smul_sub]; abel
private theorem rectSum_vadd_of_continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {S : Set ℂ} (hf : ContinuousOn f S) (x₀ x₁ y₀ ym y₁ : ℝ)
    (hx₁ : ∀ y : ℝ, ((x₁ : ℂ) + (y : ℂ) * I) ∈ S) (hx₀ : ∀ y : ℝ, ((x₀ : ℂ) + (y : ℂ) * I) ∈ S) :
    rectSum f x₀ x₁ y₀ ym + rectSum f x₀ x₁ ym y₁ = rectSum f x₀ x₁ y₀ y₁ := by
  have iv1 := intervalIntegral.integral_add_adjacent_intervals
    (ii_vert hf hx₁ (y₀ := y₀) (y₁ := ym)) (ii_vert hf hx₁ (y₀ := ym) (y₁ := y₁))
  have iv0 := intervalIntegral.integral_add_adjacent_intervals
    (ii_vert hf hx₀ (y₀ := y₀) (y₁ := ym)) (ii_vert hf hx₀ (y₀ := ym) (y₁ := y₁))
  simp only [rectSum]
  rw [← iv1, ← iv0, smul_add, smul_add]
  abel
private theorem rectSum_smul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (f : ℂ → ℂ) (c : E) (x₀ x₁ y₀ y₁ : ℝ) :
    rectSum (fun z ↦ f z • c) x₀ x₁ y₀ y₁ = rectSum f x₀ x₁ y₀ y₁ • c := by
  simp only [rectSum, intervalIntegral.integral_smul_const, ← smul_assoc, smul_eq_mul,
    ← sub_smul, ← add_smul]
private theorem rect_inv_eq {X : ℝ} (hX : 0 < X) :
    rectSum (·⁻¹) (-X) X (-X) X = 2 * (Real.pi : ℂ) * I := by
  have hne : ∀ a b : ℝ, a ≠ 0 → ((a : ℂ) + (b : ℂ) * I ≠ 0 ∧ (b : ℂ) + (a : ℂ) * I ≠ 0) :=
    fun a b ha ↦ ⟨fun h ↦ ha (by simpa using congr_arg Complex.re h),
      fun h ↦ ha (by simpa using congr_arg Complex.im h)⟩
  have hint_c : IntervalIntegrable (fun u : ℝ ↦ X / (X ^ 2 + u ^ 2)) volume (-X) X :=
    (continuous_const.div (continuous_const.add (continuous_pow 2)) fun u ↦
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos hX) (sq_nonneg u)).ne').intervalIntegrable _ _
  have hpi2 : ∀ w : ℂ, (∫ u : ℝ in (-X)..X, w * ofRealCLM (X / (X ^ 2 + u ^ 2))) =
      w * ((Real.pi / 2 : ℝ) : ℂ) := fun w ↦ by
    rw [intervalIntegral.integral_const_mul, ofRealCLM.intervalIntegral_comp_comm hint_c,
      integral_div_sq_add_sq, div_self hX.ne', neg_div, div_self hX.ne', Real.arctan_neg,
      Real.arctan_one]
    congr 1; push_cast; simp; ring
  have hhoriz : (∫ x : ℝ in (-X)..X, ((x : ℂ) + ((-X : ℝ) : ℂ) * I)⁻¹) -
      (∫ x : ℝ in (-X)..X, ((x : ℂ) + (X : ℂ) * I)⁻¹) = (Real.pi : ℂ) * I := by
    have hi1 : IntervalIntegrable (fun x : ℝ ↦ ((x : ℂ) + ((-X : ℝ) : ℂ) * I)⁻¹) volume (-X) X :=
      ((continuous_ofReal.add continuous_const).inv₀
        fun x ↦ (hne _ x (neg_ne_zero.mpr hX.ne')).2).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x : ℝ ↦ ((x : ℂ) + (X : ℂ) * I)⁻¹) volume (-X) X :=
      ((continuous_ofReal.add continuous_const).inv₀
        fun x ↦ (hne X x hX.ne').2).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hi1 hi2,
      show (fun x : ℝ ↦ ((x : ℂ) + ((-X : ℝ) : ℂ) * I)⁻¹ - ((x : ℂ) + (X : ℂ) * I)⁻¹) =
        fun x : ℝ ↦ (2 * I) * ofRealCLM (X / (X ^ 2 + x ^ 2)) from funext fun x ↦ by
        rw [inv_sub_inv (hne _ x (neg_ne_zero.mpr hX.ne')).2 (hne X x hX.ne').2,
          show ((x : ℂ) + ((-X : ℝ) : ℂ) * I) * ((x : ℂ) + (X : ℂ) * I) =
            ((X ^ 2 + x ^ 2 : ℝ) : ℂ) by push_cast; linear_combination -((X : ℂ) ^ 2) * I_sq,
          ofRealCLM_apply]; push_cast; ring, hpi2]; push_cast; ring
  have hvert : (∫ y : ℝ in (-X)..X, ((X : ℂ) + (y : ℂ) * I)⁻¹) -
      (∫ y : ℝ in (-X)..X, (((-X : ℝ) : ℂ) + (y : ℂ) * I)⁻¹) = (Real.pi : ℂ) := by
    have hi1 : IntervalIntegrable (fun y : ℝ ↦ ((X : ℂ) + (y : ℂ) * I)⁻¹) volume (-X) X :=
      ((continuous_const.add (continuous_ofReal.mul continuous_const)).inv₀
        fun y ↦ (hne X y hX.ne').1).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun y : ℝ ↦ (((-X : ℝ) : ℂ) + (y : ℂ) * I)⁻¹) volume (-X) X :=
      ((continuous_const.add (continuous_ofReal.mul continuous_const)).inv₀
        fun y ↦ (hne _ y (neg_ne_zero.mpr hX.ne')).1).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hi1 hi2,
      show (fun y : ℝ ↦ ((X : ℂ) + (y : ℂ) * I)⁻¹ - (((-X : ℝ) : ℂ) + (y : ℂ) * I)⁻¹) =
        fun y : ℝ ↦ (2 : ℂ) * ofRealCLM (X / (X ^ 2 + y ^ 2)) from funext fun y ↦ by
        rw [inv_sub_inv (hne X y hX.ne').1 (hne _ y (neg_ne_zero.mpr hX.ne')).1,
          show ((X : ℂ) + (y : ℂ) * I) * (((-X : ℝ) : ℂ) + (y : ℂ) * I) =
            -((X ^ 2 + y ^ 2 : ℝ) : ℂ) by push_cast; linear_combination (y : ℂ) ^ 2 * I_sq,
          div_neg, ofRealCLM_apply]; push_cast; ring, hpi2]; push_cast; ring
  rw [rectSum, hhoriz, add_sub_assoc, ← smul_sub, hvert, smul_eq_mul]; ring
private theorem tendsto_inv_sub_mul_zero (b M : ℝ) :
    Tendsto (fun X : ℝ ↦ (X - b)⁻¹ * M) atTop (𝓝 0) := by
  simpa [Function.comp_def, id_eq, sub_eq_add_neg] using (tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop (-b) tendsto_id)).mul_const M
private theorem tendsto_mul_exp_neg_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun X : ℝ ↦ X * Real.exp (-a * X)) atTop (𝓝 0) := by
  have hc := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop ha)).const_mul a⁻¹
  simpa only [mul_zero] using hc.congr fun X ↦ by
    dsimp only [Function.comp_def, id_eq]
    rw [pow_one, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul, neg_mul]
private theorem integral_exp_mul_neg_le {a : ℝ} (ha : 0 < a) (X : ℝ) :
    ∫ y : ℝ in (0 : ℝ)..X, Real.exp (a * -y) ≤ a⁻¹ := by
  have hd : ∀ y ∈ [[(0 : ℝ), X]],
      HasDerivAt (fun s : ℝ ↦ -Real.exp (-a * s) / a) (Real.exp (a * -y)) y := fun y _ ↦
    (((hasDerivAt_id y).const_mul (-a)).exp.neg.div_const a).congr_deriv (by
      simp [mul_div_cancel_right₀ _ ha.ne', mul_comm a])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul continuous_neg).rexp.intervalIntegrable 0 X), mul_zero, Real.exp_zero,
    show -Real.exp (-a * X) / a - -1 / a = (1 - Real.exp (-a * X)) / a by ring]
  exact (div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-a * X)]) ha.le).trans_eq
    (one_div a)
private theorem integral_exp_pos_mul_le {a : ℝ} (ha : 0 < a) (X : ℝ) :
    ∫ y : ℝ in (-X)..0, Real.exp (a * y) ≤ a⁻¹ := by
  have h : (∫ y : ℝ in (-X)..0, Real.exp (a * y)) = ∫ y : ℝ in (0 : ℝ)..X, Real.exp (a * -y) := by
    simpa [neg_zero] using (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := X)
      (f := fun y : ℝ ↦ Real.exp (a * y))).symm
  exact h ▸ integral_exp_mul_neg_le ha X

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private theorem isUnit_shiftOp_of_im_gt {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {η : ℝ}
    {z : ℂ} (hz : -η < z.im) : IsUnit (z • 1 - shiftOp η A) := by
  rw [shiftOp_sub_eq]; exact selfAdjoint_sub_unit hA (by simp [add_im, mul_im]; linarith)
private theorem norm_inverse_shiftOp_le_of_im_nonneg {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {η : ℝ} (hη : 0 < η) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖Ring.inverse (z • 1 - shiftOp η A)‖ ≤ η⁻¹ := by
  rw [shiftOp_sub_eq]
  have him : (z + I * (η : ℂ)).im = z.im + η := by simp [add_im, mul_im]
  refine (norm_resolvent_le_inv_im hA (by rw [him]; linarith)).trans ?_
  rw [him, abs_of_pos (by linarith)]; exact inv_anti₀ hη (by linarith)
private theorem continuousOn_inverse_shiftOp (B : H →L[ℂ] H) {S : Set ℂ}
    (hS : ∀ z ∈ S, IsUnit (z • 1 - B)) : ContinuousOn (fun z : ℂ ↦ Ring.inverse (z • 1 - B)) S :=
  fun z hz ↦ ((((differentiableAt_id (𝕜 := ℂ) (x := z)).smul_const (1 : H →L[ℂ] H)).sub_const
    B).inverse (hS z hz)).continuousAt.continuousWithinAt
private theorem continuous_inverse_vert (B : H →L[ℂ] H) (x : ℝ)
    (hunit : ∀ y : ℝ, IsUnit (((x : ℂ) + (y : ℂ) * I) • 1 - B)) :
    Continuous (fun y : ℝ ↦ Ring.inverse (((x : ℂ) + (y : ℂ) * I) • 1 - B)) :=
  (continuousOn_inverse_shiftOp B (S := Set.range fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * I)
    (fun _ ⟨y, he⟩ ↦ he ▸ hunit y)).comp_continuous
    (continuous_const.add (continuous_ofReal.mul continuous_const)) (fun y ↦ ⟨y, rfl⟩)
private theorem norm_cexp_fourierWeight (ℏ t : ℝ) (z : ℂ) :
    ‖exp (-(I * (t : ℂ) / (ℏ : ℂ)) * z)‖ = Real.exp (z.im * t / ℏ) := by
  rw [Complex.norm_exp]; congr 1
  rw [neg_mul, neg_re, mul_re, div_ofReal_re, div_ofReal_im]; simp; ring
private theorem norm_cexp_fourier_vert (ℏ t x y : ℝ) :
    ‖exp (-(I * (t : ℂ) / (ℏ : ℂ)) * ((x : ℂ) + (y : ℂ) * I))‖ =
      Real.exp ((-(I * (t : ℂ) / (ℏ : ℂ))).im * -y) := by
  rw [norm_cexp_fourierWeight]; simp [add_im, mul_im]; ring_nf
omit [CompleteSpace H] in
private theorem retardedGreensInt_eq_shiftOp (η ℏ t : ℝ) (A : H →L[ℂ] H) :
    (fun X : ℝ ↦ retardedGreensInt η ℏ t A X) = fun X : ℝ ↦ ((1 / (2 * Real.pi) : ℝ) : ℂ) •
      ∫ x : ℝ in (-X)..X, exp ((-(I * (t : ℂ) / (ℏ : ℂ))) * (x : ℂ)) •
        Ring.inverse ((x : ℂ) • 1 - shiftOp η A) := by
  funext X; rw [retardedGreensInt_def]
  refine congr_arg (((1 / (2 * Real.pi) : ℝ) : ℂ) • ·)
    (intervalIntegral.integral_congr fun x _ ↦ ?_)
  rw [retardedResolvent_eq_inverse_shiftOp x η A]; congr 2; ring
private theorem tendsto_vert_fourier_resolvent (B : H →L[ℂ] H) (c : ℂ) (a b : ℝ → ℝ) (M : ℝ)
    (hab : ∀ X : ℝ, 0 ≤ X → a X ≤ b X)
    (hintM : ∀ X : ℝ, 0 ≤ X → (∫ y : ℝ in a X..b X, Real.exp (c.im * -y)) ≤ M)
    (hweight : ∀ x y : ℝ, ‖exp (c * ((x : ℂ) + (y : ℂ) * I))‖ = Real.exp (c.im * -y))
    (sgn : ℝ) (hsgn : |sgn| = 1) :
    Tendsto (fun X : ℝ ↦ ∫ y : ℝ in a X..b X, exp (c * (((sgn * X : ℝ) : ℂ) + (y : ℂ) * I)) •
      Ring.inverse ((((sgn * X : ℝ) : ℂ) + (y : ℂ) * I) • 1 - B)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (g := fun X : ℝ ↦ (X - ‖B‖)⁻¹ * M)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (tendsto_inv_sub_mul_zero ‖B‖ M)
  filter_upwards [eventually_gt_atTop (‖B‖ + 1)] with X hX
  have hX0 : 0 < X := by linarith [norm_nonneg B]
  have habs : |sgn * X| = X := by rw [abs_mul, hsgn, one_mul, abs_of_pos hX0]
  have hx_gt : ‖B‖ < |sgn * X| := by rw [habs]; linarith
  have hre : ∀ y : ℝ, |sgn * X| ≤ ‖((sgn * X : ℝ) : ℂ) + (y : ℂ) * I‖ := fun y ↦ by
    simpa [add_re, mul_re] using abs_re_le_norm (((sgn * X : ℝ) : ℂ) + (y : ℂ) * I)
  have hcont : ContinuousOn (fun y : ℝ ↦ exp (c * (((sgn * X : ℝ) : ℂ) + (y : ℂ) * I)) •
      Ring.inverse ((((sgn * X : ℝ) : ℂ) + (y : ℂ) * I) • 1 - B)) (Icc (a X) (b X)) :=
    ((continuous_const.mul (continuous_const.add (continuous_ofReal.mul
      continuous_const))).cexp.smul (continuous_inverse_vert B (sgn * X) fun y ↦
      isUnit_smul_sub_of_norm_lt (hx_gt.trans_le (hre y)))).continuousOn
  have hint2 : IntervalIntegrable (fun y : ℝ ↦ (|sgn * X| - ‖B‖)⁻¹ * Real.exp (c.im * -y))
      volume (a X) (b X) := ((continuous_const.mul
    (continuous_const.mul continuous_neg).rexp).continuousOn).intervalIntegrable_of_Icc
    (hab X hX0.le)
  refine (intervalIntegral.norm_integral_le_integral_norm (hab X hX0.le)).trans
    (((intervalIntegral.integral_mono_on (hab X hX0.le)
      (hcont.norm.intervalIntegrable_of_Icc (hab X hX0.le)) hint2 fun y _ ↦ ?_).trans_eq
      (intervalIntegral.integral_const_mul _ _)).trans ?_)
  · have hR := (norm_resolvent_le_of_norm_gt (hx_gt.trans_le (hre y))).trans
      (inv_anti₀ (sub_pos.mpr hx_gt) (sub_le_sub_right (hre y) ‖B‖))
    rw [norm_smul, hweight (sgn * X) y, mul_comm]; gcongr
  · rw [habs]; exact mul_le_mul_of_nonneg_left (hintM X hX0.le) (inv_nonneg.mpr (by linarith))

/-- For `t < 0`, the retarded Fourier contour integral converges in operator norm to `0`. -/
theorem tendsto_retardedGreensInt_of_neg {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {η ℏ t : ℝ} (hη : 0 < η) (hℏ : 0 < ℏ) (ht : t < 0) :
    Tendsto (fun X : ℝ ↦ retardedGreensInt η ℏ t A X) atTop (𝓝 0) := by
  let B := shiftOp η A; let c : ℂ := -(I * (t : ℂ) / (ℏ : ℂ))
  let f : ℂ → H →L[ℂ] H := fun z ↦ exp (c * z) • Ring.inverse (z • 1 - B)
  have hc_im : c.im = -t / ℏ := by simp [c, neg_im, div_ofReal_im, neg_div]
  have hCauchy : ∀ X : ℝ, 0 ≤ X → (∫ x : ℝ in (-X)..X, f (x : ℂ)) =
      (∫ x : ℝ in (-X)..X, f ((x : ℂ) + (X : ℂ) * I)) -
        I • (∫ y : ℝ in (0 : ℝ)..X, f ((X : ℂ) + (y : ℂ) * I)) +
        I • (∫ y : ℝ in (0 : ℝ)..X, f (((-X : ℝ) : ℂ) + (y : ℂ) * I)) := fun X hX ↦ by
    have hrect : rectSum f (-X) X 0 X = 0 := rectSum_eq_zero fun z hz ↦ by
      have him : 0 ≤ z.im := by
        have hz2 := (mem_reProdIm.mp hz).2; rw [uIcc_of_le hX] at hz2; exact hz2.1
      exact (((differentiableAt_id.const_mul c).cexp).smul
        (((differentiableAt_id.smul_const (1 : H →L[ℂ] H)).sub_const B).inverse
          (isUnit_shiftOp_of_im_gt hA (by linarith)))).differentiableWithinAt
    simp only [rectSum, ofReal_zero, zero_mul, add_zero, sub_eq_zero] at hrect
    rw [← hrect]; abel
  have htop : Tendsto (fun X : ℝ ↦ ∫ x : ℝ in (-X)..X, f ((x : ℂ) + (X : ℂ) * I))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun X : ℝ ↦ 2 * η⁻¹ * (X * Real.exp (-(-t / ℏ) * X)))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by simpa only [mul_zero] using
        (tendsto_mul_exp_neg_atTop (div_pos (neg_pos.mpr ht) hℏ)).const_mul (2 * η⁻¹))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C :=
        Real.exp (X * t / ℏ) * η⁻¹) fun x _ ↦ ?_).trans_eq ?_
    · rw [norm_smul, norm_cexp_fourierWeight]
      have him : ((x : ℂ) + (X : ℂ) * I).im = X := by simp
      rw [him]; exact mul_le_mul_of_nonneg_left
        (norm_inverse_shiftOp_le_of_im_nonneg hA hη (by rw [him]; exact hX)) (Real.exp_pos _).le
    · rw [abs_of_nonneg (by linarith), show -(-t / ℏ) * X = X * t / ℏ by ring]; ring
  have hintM : ∀ X : ℝ, 0 ≤ X → (∫ y : ℝ in (0 : ℝ)..X, Real.exp (c.im * -y)) ≤ (-t / ℏ)⁻¹ :=
    fun X _ ↦ by simpa [hc_im] using integral_exp_mul_neg_le (div_pos (neg_pos.mpr ht) hℏ) X
  have hright : Tendsto (fun X : ℝ ↦ ∫ y : ℝ in (0 : ℝ)..X, f ((X : ℂ) + (y : ℂ) * I))
      atTop (𝓝 0) :=
    (tendsto_vert_fourier_resolvent B c (fun _ ↦ 0) (fun X ↦ X) (-t / ℏ)⁻¹
      (fun _ hX ↦ hX) hintM (norm_cexp_fourier_vert ℏ t) 1 (by simp)).congr fun X ↦ by
        dsimp only [f]; simp only [one_mul]
  have hleft : Tendsto (fun X : ℝ ↦ ∫ y : ℝ in (0 : ℝ)..X, f (((-X : ℝ) : ℂ) + (y : ℂ) * I))
      atTop (𝓝 0) :=
    (tendsto_vert_fourier_resolvent B c (fun _ ↦ 0) (fun X ↦ X) (-t / ℏ)⁻¹
      (fun _ hX ↦ hX) hintM (norm_cexp_fourier_vert ℏ t) (-1) (by simp)).congr fun X ↦ by
        dsimp only [f]; simp only [neg_one_mul]
  have hcomb := (htop.sub (hright.const_smul I)).add (hleft.const_smul I)
  simp only [smul_zero, sub_zero, add_zero] at hcomb
  rw [retardedGreensInt_eq_shiftOp]
  simpa [f, B, c, neg_mul] using (hcomb.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun X hX ↦
    (hCauchy X hX).symm)).const_smul ((1 / (2 * Real.pi) : ℝ) : ℂ)

private noncomputable def diffQuotPhi (c : ℂ) (B : H →L[ℂ] H) (z : ℂ) : H →L[ℂ] H :=
  ∫ s in (0 : ℝ)..1, (c * exp ((1 - (s : ℂ)) * c * z)) • NormedSpace.exp (s • (c • B))
private theorem continuous_exp_smul_op (B : H →L[ℂ] H) :
    Continuous (fun s : ℝ ↦ NormedSpace.exp (s • B)) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_exp_smul_const B s).continuousAt
private theorem continuous_diffQuotIntegrand (c : ℂ) (B : H →L[ℂ] H) (z : ℂ) :
    Continuous (fun s : ℝ ↦ (c * exp ((1 - (s : ℂ)) * c * z)) • NormedSpace.exp (s • (c • B))) :=
  (continuous_const.mul ((((continuous_const.sub continuous_ofReal).mul continuous_const).mul
    continuous_const).cexp)).smul (continuous_exp_smul_op (c • B))
private theorem differentiable_diffQuotPhi (c : ℂ) (B : H →L[ℂ] H) :
    Differentiable ℂ (diffQuotPhi c B) := fun z₀ ↦ by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_exp_smul_op (c • B)).continuousOn
  let F' : ℂ → ℝ → H →L[ℂ] H := fun z s ↦
    ((1 - (s : ℂ)) * c ^ 2 * exp ((1 - (s : ℂ)) * c * z)) • NormedSpace.exp (s • (c • B))
  have hcont_F' : Continuous (F' z₀) :=
    ((((continuous_const.sub continuous_ofReal).mul continuous_const).mul
      ((((continuous_const.sub continuous_ofReal).mul continuous_const).mul
        continuous_const).cexp))).smul (continuous_exp_smul_op (c • B))
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := 0) (b := 1) (bound := fun _ ↦ ‖c‖ ^ 2 * Real.exp (‖c‖ * (‖z₀‖ + 1)) * M)
    (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z ↦ (continuous_diffQuotIntegrand c B z).aestronglyMeasurable)
    ((continuous_diffQuotIntegrand c B z₀).intervalIntegrable 0 1) hcont_F'.aestronglyMeasurable
    (Eventually.of_forall fun s hs z hz ↦ by
      have hs_icc : s ∈ Icc (0 : ℝ) 1 := by
        rw [uIoc_of_le zero_le_one] at hs; exact Ioc_subset_Icc_self hs
      have h1s : ‖(1 : ℂ) - (s : ℂ)‖ ≤ 1 := by
        rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith [hs_icc.2], by linarith [hs_icc.1]⟩
      have hzn : ‖z‖ ≤ ‖z₀‖ + 1 := by
        have := norm_sub_norm_le z z₀; rw [← dist_eq_norm] at this
        linarith [Metric.mem_ball.mp hz]
      have hre : ((1 - (s : ℂ)) * c * z).re ≤ ‖c‖ * (‖z₀‖ + 1) := (re_le_norm _).trans <| by
        calc ‖(1 - (s : ℂ)) * c * z‖ = ‖(1 : ℂ) - (s : ℂ)‖ * ‖c‖ * ‖z‖ := by
              rw [norm_mul, norm_mul]
          _ ≤ 1 * ‖c‖ * (‖z₀‖ + 1) := by gcongr
          _ = ‖c‖ * (‖z₀‖ + 1) := by rw [one_mul]
      rw [norm_smul, norm_mul, norm_mul, norm_pow, Complex.norm_exp]
      exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right h1s (by positivity))
        (Real.exp_le_exp.mpr hre) (by positivity) (by positivity))
        (hM s hs_icc) (by positivity) (by positivity)).trans_eq (by rw [one_mul]))
    intervalIntegrable_const (Eventually.of_forall fun s _ z _ ↦ by
      have hcexp : HasDerivAt (fun w : ℂ ↦ exp ((1 - (s : ℂ)) * c * w))
          (((1 - (s : ℂ)) * c) * exp ((1 - (s : ℂ)) * c * z)) z := by
        simpa [mul_comm] using ((hasDerivAt_id z).const_mul ((1 - (s : ℂ)) * c)).cexp
      refine ((hcexp.const_mul c).smul_const (NormedSpace.exp (s • (c • B)))).congr_deriv ?_
      dsimp only [F']; congr 1; ring)).2.differentiableAt
private theorem mul_diffQuotPhi_eq (c : ℂ) (B : H →L[ℂ] H) (z : ℂ) :
    (z • 1 - B) ∘L diffQuotPhi c B z =
      exp (c * z) • (1 : H →L[ℂ] H) - NormedSpace.exp (c • B) := by
  let L := ContinuousLinearMap.mul ℂ (H →L[ℂ] H) (z • 1 - B)
  have hcont_F := continuous_diffQuotIntegrand c B z
  let G : ℝ → H →L[ℂ] H := fun s ↦ exp ((1 - (s : ℂ)) * c * z) • NormedSpace.exp (s • (c • B))
  have hderiv : ∀ s ∈ [[(0 : ℝ), 1]], HasDerivAt G (-(L ((c * exp ((1 - (s : ℂ)) * c * z)) •
      NormedSpace.exp (s • (c • B))))) s := fun s _ ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ (1 - (u : ℂ)) * c * z) (-(c * z)) s := by
      have hd := (((hasDerivAt_const s (1 : ℂ)).sub ofRealCLM.hasDerivAt).mul_const c).mul_const z
      simpa using hd
    refine (hlin.cexp.smul (hasDerivAt_exp_smul_const' (c • B) s)).congr_deriv ?_
    simp only [L, ContinuousLinearMap.mul_apply', map_smul, sub_mul, smul_mul_assoc, one_mul,
      smul_smul]
    rw [smul_sub, neg_sub, smul_smul]
    refine eq_sub_iff_add_eq.mpr ?_
    rw [add_assoc, ← add_smul, show exp (c * z - (s : ℂ) * c * z) * -(c * z) +
        c * exp (c * z - (s : ℂ) * c * z) * z = 0 by ring, zero_smul, add_zero]
    congr 1; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((L.continuous.comp hcont_F).neg.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_neg, neg_eq_iff_eq_neg] at hftc
  change L (diffQuotPhi c B z) = _
  rw [diffQuotPhi, ← L.intervalIntegral_comp_comm (hcont_F.intervalIntegrable 0 1), hftc]
  simp only [G, ofReal_zero, sub_zero, one_mul, zero_smul, NormedSpace.exp_zero, ofReal_one,
    sub_self, zero_mul, exp_zero, one_smul, neg_sub]
private theorem tendsto_rectSum_resolvent_diff (B E₀ : H →L[ℂ] H) :
    Tendsto (fun X : ℝ ↦ rectSum (fun z : ℂ ↦ Ring.inverse (z • 1 - B) ∘L E₀ - z⁻¹ • E₀)
      (-X) X (-X) X) atTop (𝓝 0) := by
  let R : ℂ → H →L[ℂ] H := fun z ↦ Ring.inverse (z • 1 - B)
  let D : ℂ → H →L[ℂ] H := fun z ↦ R z ∘L E₀ - z⁻¹ • E₀
  have hside : ∀ g : ℝ → ℝ → H →L[ℂ] H,
      (∀ X : ℝ, ‖B‖ < X → ∀ s ∈ [[-X, X]], ‖g X s‖ ≤ (X - ‖B‖)⁻¹ * X⁻¹ * ‖B‖ * ‖E₀‖) →
      Tendsto (fun X : ℝ ↦ ∫ s : ℝ in (-X)..X, g X s) atTop (𝓝 0) := fun g hg ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun X : ℝ ↦ (X - ‖B‖)⁻¹ * (2 * ‖B‖ * ‖E₀‖))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (tendsto_inv_sub_mul_zero ‖B‖ _)
    filter_upwards [eventually_gt_atTop (max (‖B‖ + 1) 1)] with X hX
    have hXB : ‖B‖ < X := by linarith [le_max_left (‖B‖ + 1) 1]
    have hX0 : 0 < X := (zero_lt_one.trans_le (le_max_right (‖B‖ + 1) 1)).trans hX
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C :=
        (X - ‖B‖)⁻¹ * X⁻¹ * ‖B‖ * ‖E₀‖)
        fun s hs ↦ hg X hXB s (uIoc_subset_uIcc hs)).trans_eq ?_
    rw [abs_of_nonneg (by linarith), show X - -X = 2 * X by ring]; field_simp [hX0.ne']
  have hD : ∀ z : ℂ, ∀ X : ℝ, ‖B‖ < X → X ≤ ‖z‖ →
      ‖D z‖ ≤ (X - ‖B‖)⁻¹ * X⁻¹ * ‖B‖ * ‖E₀‖ := fun z X hX hzn ↦ by
    have hX0 : 0 < X := by linarith [norm_nonneg B]
    have hz_gt : ‖B‖ < ‖z‖ := hX.trans_le hzn
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hdiff : R z - z⁻¹ • (1 : H →L[ℂ] H) = z⁻¹ • (B ∘L R z) := by
      have hm := Ring.mul_inverse_cancel _ (isUnit_smul_sub_of_norm_lt hz_gt)
      rw [sub_mul, smul_mul_assoc, one_mul, ContinuousLinearMap.mul_def] at hm
      change z • R z - B ∘L R z = 1 at hm
      have hBR : z • R z - (1 : H →L[ℂ] H) = B ∘L R z :=
        sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp hm).trans (add_comm _ _))
      have hsm := congr_arg (fun T : H →L[ℂ] H ↦ z⁻¹ • T) hBR
      rwa [smul_sub, smul_smul, inv_mul_cancel₀ hz0, one_smul] at hsm
    rw [show D z = (R z - z⁻¹ • (1 : H →L[ℂ] H)) ∘L E₀ by ext v; simp [D],
      hdiff, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc, norm_smul, norm_inv]
    have hR := (norm_resolvent_le_of_norm_gt hz_gt).trans
      (inv_anti₀ (sub_pos.mpr hX) (sub_le_sub_right hzn ‖B‖))
    have hinv := inv_anti₀ hX0 hzn
    refine (mul_le_mul_of_nonneg_left ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
      (opNorm_comp_le _ _) (norm_nonneg _))) (by positivity)).trans ?_
    calc ‖z‖⁻¹ * (‖B‖ * (‖R z‖ * ‖E₀‖)) ≤ X⁻¹ * (‖B‖ * ((X - ‖B‖)⁻¹ * ‖E₀‖)) := by gcongr
      _ = _ := by ring
  have hhor : ∀ sgn : ℝ, |sgn| = 1 → Tendsto (fun X : ℝ ↦
      ∫ x : ℝ in (-X)..X, D ((x : ℂ) + ((sgn * X : ℝ) : ℂ) * I)) atTop (𝓝 0) := fun sgn hs ↦
    hside _ fun X hX x _ ↦ hD _ X hX (by
      simpa [abs_mul, hs, abs_of_pos (by linarith [norm_nonneg B] : 0 < X)] using
        abs_im_le_norm ((x : ℂ) + ((sgn * X : ℝ) : ℂ) * I))
  have hvert : ∀ sgn : ℝ, |sgn| = 1 → Tendsto (fun X : ℝ ↦
      ∫ y : ℝ in (-X)..X, D (((sgn * X : ℝ) : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := fun sgn hs ↦
    hside _ fun X hX y _ ↦ hD _ X hX (by
      simpa [abs_mul, hs, abs_of_pos (by linarith [norm_nonneg B] : 0 < X)] using
        abs_re_le_norm (((sgn * X : ℝ) : ℂ) + (y : ℂ) * I))
  simpa [rectSum, D, R, neg_one_mul, one_mul] using
    ((((hhor (-1) (by simp)).sub (hhor 1 (by simp))).add
      ((hvert 1 (by simp)).const_smul I)).sub ((hvert (-1) (by simp)).const_smul I))
private theorem exp_shiftOp_eq (A : H →L[ℂ] H) (η ℏ t : ℝ) :
    NormedSpace.exp ((-(I * (t : ℂ) / (ℏ : ℂ))) • shiftOp η A) =
      Real.exp (-η * t / ℏ) • NormedSpace.exp ((-(I * (t : ℂ) / (ℏ : ℂ))) • A) := by
  let c : ℂ := -(I * (t : ℂ) / (ℏ : ℂ))
  have hsc : -(c * (I * (η : ℂ))) = ((-η * t / ℏ : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [c]; ring
    · simp [c]
  have hsplit : c • shiftOp η A = c • A + ((-η * t / ℏ : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    rw [shiftOp, smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul, hsc]
  let _ : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ (H →L[ℂ] H)
  have hexp1 : NormedSpace.exp (((-η * t / ℏ : ℝ) : ℂ) • (1 : H →L[ℂ] H)) =
      Real.exp (-η * t / ℏ) • (1 : H →L[ℂ] H) := by
    have hm := NormedSpace.map_exp (algebraMap ℂ (H →L[ℂ] H))
      (continuous_algebraMap ℂ (H →L[ℂ] H)) ((-η * t / ℏ : ℝ) : ℂ)
    rw [Algebra.algebraMap_eq_smul_one, ← exp_eq_exp_ℂ, ← ofReal_exp, coe_smul] at hm
    exact hm.symm
  rw [hsplit, NormedSpace.exp_add_of_commute ((Commute.one_right (c • A)).smul_right _),
    hexp1, mul_smul_comm, mul_one]

/-- For `t > 0`, the retarded Fourier contour integral converges in operator norm to
`(-i) exp(-η t / ℏ) exp(-i t A / ℏ)`. -/
theorem tendsto_retardedGreensInt_of_pos {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {η ℏ t : ℝ} (hη : 0 < η) (hℏ : 0 < ℏ) (ht : 0 < t) :
    Tendsto (fun X : ℝ ↦ retardedGreensInt η ℏ t A X) atTop
      (𝓝 ((-I) • (Real.exp (-η * t / ℏ) •
        NormedSpace.exp ((-(I * (t : ℂ) / (ℏ : ℂ))) • A)))) := by
  let B := shiftOp η A; let c : ℂ := -(I * (t : ℂ) / (ℏ : ℂ))
  let E₀ : H →L[ℂ] H := NormedSpace.exp (c • B)
  let R : ℂ → H →L[ℂ] H := fun z ↦ Ring.inverse (z • 1 - B)
  let U : ℂ → H →L[ℂ] H := fun z ↦ exp (c * z) • R z
  let V : ℂ → H →L[ℂ] H := fun z ↦ R z ∘L E₀
  let D : ℂ → H →L[ℂ] H := fun z ↦ V z - z⁻¹ • E₀
  have hc_im : c.im = -t / ℏ := by simp [c, neg_im, div_ofReal_im, neg_div]
  have hPhi_eq : ∀ z : ℂ, IsUnit (z • 1 - B) → diffQuotPhi c B z = U z - V z := fun z hz ↦ by
    have hm : R z ∘L ((z • 1 - B) ∘L diffQuotPhi c B z) = diffQuotPhi c B z := by
      rw [← ContinuousLinearMap.mul_def (R z), ← ContinuousLinearMap.mul_def _ _,
        ← mul_assoc, Ring.inverse_mul_cancel _ hz, one_mul]
    rw [← hm, mul_diffQuotPhi_eq c B z, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.comp_smul, ← ContinuousLinearMap.mul_def, mul_one]
  let S : Set ℂ := {z : ℂ | -η < z.im ∨ ‖B‖ < ‖z‖}
  have hS : ∀ z ∈ S, IsUnit (z • 1 - B) := fun z hz ↦
    hz.elim (isUnit_shiftOp_of_im_gt hA) isUnit_smul_sub_of_norm_lt
  have hR_cont := continuousOn_inverse_shiftOp B hS
  have hU_cont : ContinuousOn U S :=
    (continuous_const.mul continuous_id).cexp.continuousOn.smul hR_cont
  have hV_cont : ContinuousOn V S :=
    ((ContinuousLinearMap.mul ℂ (H →L[ℂ] H)).flip E₀).continuous.comp_continuousOn hR_cont
  have hdecomp : ∀ X : ℝ, ‖B‖ < X → (∫ x : ℝ in (-X)..X, U (x : ℂ)) =
      ((∫ x : ℝ in (-X)..X, U ((x : ℂ) + ((-X : ℝ) : ℂ) * I)) +
        I • (∫ y : ℝ in (-X)..0, U ((X : ℂ) + (y : ℂ) * I)) -
        I • (∫ y : ℝ in (-X)..0, U (((-X : ℝ) : ℂ) + (y : ℂ) * I))) -
      rectSum D (-X) X (-X) X - (2 * (Real.pi : ℂ) * I) • E₀ := fun X hX ↦ by
    have hX0 : 0 < X := by linarith [norm_nonneg B]
    have hedge : ∀ x y : ℝ, (|x| = X ∨ |y| = X) →
        ((x : ℂ) + (y : ℂ) * I) ∈ S ∧ ((x : ℂ) + (y : ℂ) * I) ≠ 0 := fun x y hxy ↦ by
      have hnz : X ≤ ‖(x : ℂ) + (y : ℂ) * I‖ := hxy.elim
        (fun hx ↦ hx ▸ by simpa [add_re, mul_re] using abs_re_le_norm ((x : ℂ) + (y : ℂ) * I))
        (fun hy ↦ hy ▸ by simpa [add_im, mul_im] using abs_im_le_norm ((x : ℂ) + (y : ℂ) * I))
      exact ⟨Or.inr (hX.trans_le hnz), norm_ne_zero_iff.mp (by linarith)⟩
    have hhS : ∀ y ∈ ({-X, 0} : Set ℝ), ∀ x : ℝ, ((x : ℂ) + (y : ℂ) * I) ∈ S := fun y hy x ↦ by
      rcases hy with rfl | rfl
      · exact (hedge x (-X) (Or.inr (abs_neg X ▸ abs_of_pos hX0))).1
      · exact Or.inl (by simp [hη])
    have hhX : ∀ y ∈ ({-X, X} : Set ℝ), ∀ x : ℝ, ((x : ℂ) + (y : ℂ) * I) ≠ 0 := fun y hy x ↦
      (hedge x y (Or.inr (by rcases hy with rfl | rfl <;> simp [abs_of_pos hX0]))).2
    have hvX : ∀ x ∈ ({-X, X} : Set ℝ), ∀ y : ℝ, ((x : ℂ) + (y : ℂ) * I) ≠ 0 := fun x hx y ↦
      (hedge x y (Or.inl (by rcases hx with rfl | rfl <;> simp [abs_of_pos hX0]))).2
    have hvS : ∀ x ∈ ({-X, X} : Set ℝ), ∀ y : ℝ, ((x : ℂ) + (y : ℂ) * I) ∈ S := fun x hx y ↦
      (hedge x y (Or.inl (by rcases hx with rfl | rfl <;> simp [abs_of_pos hX0]))).1
    have hrect_Phi := rectSum_eq_zero (differentiable_diffQuotPhi c B).differentiableOn
      (x₀ := -X) (x₁ := X) (y₀ := -X) (y₁ := 0)
    have hrect_V : rectSum V (-X) X 0 X = 0 := rectSum_eq_zero fun z hz ↦ by
      have him : 0 ≤ z.im := by
        have hz2 := (mem_reProdIm.mp hz).2; rw [uIcc_of_le hX0.le] at hz2; exact hz2.1
      exact (((ContinuousLinearMap.mul ℂ (H →L[ℂ] H)).flip E₀).differentiableAt.comp z
        (((differentiableAt_id.smul_const (1 : H →L[ℂ] H)).sub_const B).inverse
          (isUnit_shiftOp_of_im_gt hA (by linarith)))).differentiableWithinAt
    have hPhi_uv : rectSum (diffQuotPhi c B) (-X) X (-X) 0 =
        rectSum (fun z ↦ U z - V z) (-X) X (-X) 0 := by
      simp only [rectSum]
      rw [intervalIntegral.integral_congr fun x _ ↦ hPhi_eq _ (hS _ (hhS (-X) (by simp) x)),
        intervalIntegral.integral_congr fun x _ ↦ hPhi_eq _ (hS _ (hhS 0 (by simp) x)),
        intervalIntegral.integral_congr fun y _ ↦ hPhi_eq _ (hS _ (hvS X (by simp) y)),
        intervalIntegral.integral_congr fun y _ ↦ hPhi_eq _ (hS _ (hvS (-X) (by simp) y))]
    have hsub1 := rectSum_sub_of_continuousOn hU_cont hV_cont hhS hvS hhS hvS
    have hvadd := rectSum_vadd_of_continuousOn hV_cont (-X) X (-X) 0 X
      (hvS X (by simp)) (hvS (-X) (by simp))
    have hD_sub := rectSum_sub_of_continuousOn hV_cont
      ((continuousOn_inv₀ : ContinuousOn (·⁻¹) ({0}ᶜ : Set ℂ)).smul
        (continuousOn_const (c := E₀)))
      (fun y hy x ↦ (hedge x y (Or.inr (by
        rcases hy with rfl | rfl <;> simp [abs_of_pos hX0]))).1) hvS hhX hvX
    have htot : rectSum U (-X) X (-X) 0 =
        rectSum D (-X) X (-X) X + (2 * (Real.pi : ℂ) * I) • E₀ := by
      rw [sub_eq_zero.mp (hsub1.symm.trans (hPhi_uv.symm.trans hrect_Phi)),
        eq_sub_of_add_eq hvadd, hrect_V, sub_zero, show rectSum D (-X) X (-X) X =
          rectSum V (-X) X (-X) X - rectSum (fun z ↦ z⁻¹ • E₀) (-X) X (-X) X from hD_sub,
        rectSum_smul_const, rect_inv_eq hX0, sub_add_cancel]
    apply eq_of_sub_eq_zero
    rw [show (∫ x : ℝ in (-X)..X, U (x : ℂ)) -
        (((∫ x : ℝ in (-X)..X, U ((x : ℂ) + ((-X : ℝ) : ℂ) * I)) +
          I • (∫ y : ℝ in (-X)..0, U ((X : ℂ) + (y : ℂ) * I)) -
          I • (∫ y : ℝ in (-X)..0, U (((-X : ℝ) : ℂ) + (y : ℂ) * I))) -
        rectSum D (-X) X (-X) X - (2 * (Real.pi : ℂ) * I) • E₀) =
        (rectSum D (-X) X (-X) X + (2 * (Real.pi : ℂ) * I) • E₀) - rectSum U (-X) X (-X) 0 by
      simp only [rectSum, ofReal_zero, zero_mul, add_zero]; abel, htot, sub_self]
  have hU_bot : Tendsto (fun X : ℝ ↦
      ∫ x : ℝ in (-X)..X, U ((x : ℂ) + ((-X : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim_rhs : Tendsto (fun X : ℝ ↦ 2 * (X * Real.exp (-(t / ℏ) * X)) * (X - ‖B‖)⁻¹)
        atTop (𝓝 0) := by
      simpa only [mul_one, mul_zero] using
        ((tendsto_mul_exp_neg_atTop (div_pos ht hℏ)).const_mul 2).mul
          (tendsto_inv_sub_mul_zero ‖B‖ 1)
    refine squeeze_zero' (g := fun X : ℝ ↦ 2 * (X * Real.exp (-(t / ℏ) * X)) * (X - ‖B‖)⁻¹)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_rhs
    filter_upwards [eventually_gt_atTop (‖B‖ + 1)] with X hX
    have hX0 : 0 < X := by linarith [norm_nonneg B]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C :=
        Real.exp (-X * t / ℏ) * (X - ‖B‖)⁻¹) fun x _ ↦ ?_).trans_eq
      (by rw [abs_of_nonneg (by linarith), show -(t / ℏ) * X = -X * t / ℏ by ring]; ring)
    rw [norm_smul, norm_cexp_fourierWeight]
    have him : ((x : ℂ) + ((-X : ℝ) : ℂ) * I).im = -X := by simp
    have hnz : X ≤ ‖(x : ℂ) + ((-X : ℝ) : ℂ) * I‖ := by
      simpa [him, abs_neg, abs_of_pos hX0] using abs_im_le_norm ((x : ℂ) + ((-X : ℝ) : ℂ) * I)
    have hR := (norm_resolvent_le_of_norm_gt ((by linarith : ‖B‖ < X).trans_le hnz)).trans
      (inv_anti₀ (by linarith) (sub_le_sub_right hnz ‖B‖))
    rw [him, show -X * t / ℏ = -(X * t / ℏ) by ring]
    exact mul_le_mul_of_nonneg_left hR (Real.exp_pos _).le
  have hintM : ∀ X : ℝ, 0 ≤ X → (∫ y : ℝ in (-X)..0, Real.exp (c.im * -y)) ≤ (t / ℏ)⁻¹ :=
    fun X _ ↦ by
      rw [show (fun y : ℝ ↦ Real.exp (c.im * -y)) = fun y ↦ Real.exp ((t / ℏ) * y) by
        ext y; rw [hc_im]; ring_nf]
      exact integral_exp_pos_mul_le (div_pos ht hℏ) X
  have hU_R : Tendsto (fun X : ℝ ↦ ∫ y : ℝ in (-X)..0, U ((X : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) :=
    (tendsto_vert_fourier_resolvent B c (fun X ↦ -X) (fun _ ↦ 0) (t / ℏ)⁻¹
      (fun _ hX ↦ by linarith) hintM (norm_cexp_fourier_vert ℏ t) 1 (by simp)).congr
      fun X ↦ by dsimp only [U, R]; simp only [one_mul]
  have hU_L : Tendsto (fun X : ℝ ↦ ∫ y : ℝ in (-X)..0, U (((-X : ℝ) : ℂ) + (y : ℂ) * I))
      atTop (𝓝 0) :=
    (tendsto_vert_fourier_resolvent B c (fun X ↦ -X) (fun _ ↦ 0) (t / ℏ)⁻¹
      (fun _ hX ↦ by linarith) hintM (norm_cexp_fourier_vert ℏ t) (-1) (by simp)).congr
      fun X ↦ by dsimp only [U, R]; simp only [neg_one_mul]
  have hcomb := (((hU_bot.add (hU_R.const_smul I)).sub (hU_L.const_smul I)).sub
    (tendsto_rectSum_resolvent_diff B E₀)).sub
    (tendsto_const_nhds (x := (2 * (Real.pi : ℂ) * I) • E₀))
  simp only [smul_zero, add_zero, sub_zero, zero_sub] at hcomb
  have heq : ((1 / (2 * Real.pi) : ℝ) : ℂ) • -((2 * (Real.pi : ℂ) * I) • E₀) =
      (-I) • (Real.exp (-η * t / ℏ) • NormedSpace.exp ((-(I * (t : ℂ) / (ℏ : ℂ))) • A)) := by
    rw [smul_neg, smul_smul, ← neg_smul, show E₀ = _ from exp_shiftOp_eq A η ℏ t]; congr 1
    push_cast; field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]
  rw [retardedGreensInt_eq_shiftOp, ← heq]
  exact (hcomb.congr' ((eventually_gt_atTop (‖B‖)).mono fun X hX ↦
    (hdecomp X hX).symm)).const_smul ((1 / (2 * Real.pi) : ℝ) : ℂ)

/-- Exact adjoint symmetry between `retardedGreensInt` at `-t` and `advancedGreensInt` at `t`. -/
theorem retardedGreensInt_neg_adjoint {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {η : ℝ} (hη : η ≠ 0) (ℏ t X : ℝ) :
    (retardedGreensInt η ℏ (-t) A X).adjoint = advancedGreensInt η ℏ t A X := by
  let adjR : (H →L[ℂ] H) →L[ℝ] (H →L[ℂ] H) :=
    { toFun := ContinuousLinearMap.adjoint, map_add' := map_add _,
      map_smul' := fun r x ↦ by simp only [RingHom.id_apply, ← coe_smul, ← star_eq_adjoint,
        star_smul, star_def, conj_ofReal], cont := ContinuousLinearMap.adjoint.continuous }
  have hcont_R : Continuous (fun E : ℝ ↦ retardedResolvent E η A) := by
    rw [show (fun E : ℝ ↦ retardedResolvent E η A) =
      fun E : ℝ ↦ Ring.inverse ((E : ℂ) • 1 - shiftOp η A) from
      funext fun E ↦ retardedResolvent_eq_inverse_shiftOp E η A]
    exact (continuousOn_inverse_shiftOp (shiftOp η A) (S := {z : ℂ | z.im = 0})
      fun z (hz : z.im = 0) ↦ by
        rw [show z = (z.re : ℂ) from Complex.ext rfl hz, shiftOp_sub_eq]
        exact isUnit_retarded_sub hA z.re hη).comp_continuous continuous_ofReal ofReal_im
  have hint : IntervalIntegrable (fun E : ℝ ↦
      exp (-(I * (E : ℂ) * ((-t : ℝ) : ℂ) / (ℏ : ℂ))) • retardedResolvent E η A) volume (-X) X :=
    (((((continuous_const.mul continuous_ofReal).mul
      continuous_const).div_const _).neg).cexp.smul hcont_R).intervalIntegrable (-X) X
  rw [retardedGreensInt_def, advancedGreensInt_def]
  change adjR (((1 / (2 * Real.pi) : ℝ) : ℂ) • ∫ E in (-X)..X,
    exp (-(I * (E : ℂ) * ((-t : ℝ) : ℂ) / (ℏ : ℂ))) • retardedResolvent E η A) = _
  rw [coe_smul, map_smul, ← adjR.intervalIntegral_comp_comm hint, ← coe_smul]
  congr 1; refine intervalIntegral.integral_congr fun E _ ↦ ?_
  change (exp (-(I * (E : ℂ) * ((-t : ℝ) : ℂ) / (ℏ : ℂ))) • retardedResolvent E η A).adjoint = _
  rw [← star_eq_adjoint, star_smul, star_eq_adjoint, retardedResolvent_adjoint hA E η, star_def,
    ← exp_conj]
  congr 2; rw [map_neg, map_div₀, map_mul, map_mul, conj_I, conj_ofReal, conj_ofReal, conj_ofReal,
    ofReal_neg]; ring

/-- For `t > 0`, the advanced Fourier contour integral converges in operator norm to `0`. -/
theorem tendsto_advancedGreensInt_of_pos {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {η ℏ t : ℝ} (hη : 0 < η) (hℏ : 0 < ℏ) (ht : 0 < t) :
    Tendsto (fun X : ℝ ↦ advancedGreensInt η ℏ t A X) atTop (𝓝 0) := by
  have hret := (ContinuousLinearMap.adjoint.continuous.continuousAt.tendsto.comp
    (tendsto_retardedGreensInt_of_neg hA hη hℏ (neg_lt_zero.mpr ht))).congr
    fun X ↦ retardedGreensInt_neg_adjoint hA hη.ne' ℏ t X
  simpa only [Function.comp_def, map_zero] using hret

/-- For `t < 0`, the advanced Fourier contour integral converges in operator norm to
`(+i) exp(η t / ℏ) exp(-i t A / ℏ)`. -/
theorem tendsto_advancedGreensInt_of_neg {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {η ℏ t : ℝ} (hη : 0 < η) (hℏ : 0 < ℏ) (ht : t < 0) :
    Tendsto (fun X : ℝ ↦ advancedGreensInt η ℏ t A X) atTop
      (𝓝 (I • (Real.exp (η * t / ℏ) • NormedSpace.exp ((-(I * (t : ℂ) / (ℏ : ℂ))) • A)))) := by
  have hret := (ContinuousLinearMap.adjoint.continuous.continuousAt.tendsto.comp
    (tendsto_retardedGreensInt_of_pos hA hη hℏ (neg_pos.mpr ht))).congr
    fun X ↦ retardedGreensInt_neg_adjoint hA hη.ne' ℏ t X
  have heq : ((-I) • (Real.exp (-η * -t / ℏ) •
        NormedSpace.exp ((-(I * ((-t : ℝ) : ℂ) / (ℏ : ℂ))) • A))).adjoint =
      I • (Real.exp (η * t / ℏ) • NormedSpace.exp ((-(I * (t : ℂ) / (ℏ : ℂ))) • A)) := by
    rw [← star_eq_adjoint, star_smul, star_smul, star_neg, star_def, conj_I, neg_neg,
      star_trivial (Real.exp _), NormedSpace.star_exp, star_smul, star_eq_adjoint, hA.adjoint_eq,
      show -η * -t / ℏ = η * t / ℏ by ring]
    congr 3; rw [star_def, map_neg, map_div₀, map_mul, conj_I, conj_ofReal, conj_ofReal,
      ofReal_neg]; ring
  exact heq ▸ hret
end ContourProofs

section EtaLimitsAndErrata
private theorem smul_exp_ne_exp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] {c : ℂ} (hc : c ≠ 1) (X : H →L[ℂ] H) :
    c • NormedSpace.exp X ≠ NormedSpace.exp X := by
  intro heq
  let _ : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ (H →L[ℂ] H)
  have hm := congr_arg (· * NormedSpace.exp (-X)) heq
  rw [smul_mul_assoc, ← NormedSpace.exp_add_of_commute (Commute.neg_right rfl), add_neg_cancel,
    NormedSpace.exp_zero] at hm
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  exact hc (smul_left_injective ℂ hv (by simpa [one_smul] using DFunLike.congr_fun hm v))

/-- Erratum refutation: for every nontrivial Hilbert space and `IsSelfAdjoint A`, the
retarded Fourier contour integral for `t > 0` does not converge to `exp(-i t A / ℏ)`. -/
theorem erratum_retarded_fourier_false {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {A : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) {η ℏ t : ℝ} (hη : 0 < η) (hℏ : 0 < ℏ) (ht : 0 < t) :
    ¬ Tendsto (fun X : ℝ ↦ retardedGreensInt η ℏ t A X) atTop
      (𝓝 (NormedSpace.exp ((-(I * (t : ℂ) / (ℏ : ℂ))) • A))) := by
  intro hlim
  have heq := tendsto_nhds_unique (tendsto_retardedGreensInt_of_pos hA hη hℏ ht) hlim
  rw [← coe_smul, smul_smul] at heq
  exact smul_exp_ne_exp (fun hsc ↦ by
    have hre := congr_arg Complex.re hsc
    rw [mul_re, neg_re, neg_im, I_re, I_im, ofReal_re, ofReal_im, one_re] at hre
    linarith) _ heq
/-- Erratum refutation: for every nontrivial Hilbert space and `IsSelfAdjoint A`, the
advanced Fourier contour integral for `t < 0` does not converge to `exp(-i t A / ℏ)`. -/
theorem erratum_advanced_fourier_false {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {A : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) {η ℏ t : ℝ} (hη : 0 < η) (hℏ : 0 < ℏ) (ht : t < 0) :
    ¬ Tendsto (fun X : ℝ ↦ advancedGreensInt η ℏ t A X) atTop
      (𝓝 (NormedSpace.exp ((-(I * (t : ℂ) / (ℏ : ℂ))) • A))) := by
  intro hlim
  have heq := tendsto_nhds_unique (tendsto_advancedGreensInt_of_neg hA hη hℏ ht) hlim
  rw [← coe_smul, smul_smul] at heq
  exact smul_exp_ne_exp (fun hsc ↦ by
    have hre := congr_arg Complex.re hsc
    rw [mul_re, I_re, I_im, ofReal_re, ofReal_im, one_re] at hre
    linarith) _ heq

private theorem tendsto_exp_smul_eta_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (s : ℝ) (w : ℂ) (T : H →L[ℂ] H) :
    Tendsto (fun η : ℝ ↦ w • (Real.exp (s * η) • T)) (𝓝[>] 0) (𝓝 (w • T)) := by
  have h0 : Tendsto (fun η : ℝ ↦ s * η) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero, id_eq] using
      (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).const_mul s
  have hl : Tendsto (fun η : ℝ ↦ Real.exp (s * η)) (𝓝 (0 : ℝ)) (𝓝 1) :=
    Real.exp_zero ▸ (Real.continuous_exp.continuousAt (x := (0 : ℝ))).tendsto.comp h0
  simpa only [one_smul] using ((hl.smul_const T).const_smul w).mono_left nhdsWithin_le_nhds

/-- As `η → 0⁺`, the `t > 0` retarded Fourier value converges to `(-i) exp(-i t A / ℏ)`. -/
theorem tendsto_retardedGreens_eta_zero_of_pos {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (A : H →L[ℂ] H) (ℏ t : ℝ) :
    Tendsto (fun η : ℝ ↦ (-I) • (Real.exp (-η * t / ℏ) •
      NormedSpace.exp ((-(I * (t : ℂ) / (ℏ : ℂ))) • A))) (𝓝[>] 0)
      (𝓝 ((-I) • NormedSpace.exp ((-(I * (t : ℂ) / (ℏ : ℂ))) • A))) := by
  have heq : (fun η : ℝ ↦ (-I) • (Real.exp (-η * t / ℏ) •
      NormedSpace.exp ((-(I * (t : ℂ) / (ℏ : ℂ))) • A))) =
      fun η : ℝ ↦ (-I) • (Real.exp ((-t / ℏ) * η) •
        NormedSpace.exp ((-(I * (t : ℂ) / (ℏ : ℂ))) • A)) := by
    ext η; congr 3; ring
  rw [heq]; exact tendsto_exp_smul_eta_zero (-t / ℏ) (-I) _
/-- As `η → 0⁺`, the `t < 0` advanced Fourier value converges to `(+i) exp(-i t A / ℏ)`. -/
theorem tendsto_advancedGreens_eta_zero_of_neg {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (A : H →L[ℂ] H) (ℏ t : ℝ) :
    Tendsto (fun η : ℝ ↦ I • (Real.exp (η * t / ℏ) •
      NormedSpace.exp ((-(I * (t : ℂ) / (ℏ : ℂ))) • A))) (𝓝[>] 0)
      (𝓝 (I • NormedSpace.exp ((-(I * (t : ℂ) / (ℏ : ℂ))) • A))) := by
  have heq : (fun η : ℝ ↦ I • (Real.exp (η * t / ℏ) •
      NormedSpace.exp ((-(I * (t : ℂ) / (ℏ : ℂ))) • A))) =
      fun η : ℝ ↦ I • (Real.exp ((t / ℏ) * η) •
        NormedSpace.exp ((-(I * (t : ℂ) / (ℏ : ℂ))) • A)) := by
    ext η; congr 3; ring
  rw [heq]; exact tendsto_exp_smul_eta_zero (t / ℏ) I _

/-- Even in the `η → 0⁺` limit, `(-i) exp(-i t A / ℏ) ≠ exp(-i t A / ℏ)`. -/
theorem erratum_retarded_fourier_eta_limit_false {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [CompleteSpace H] [Nontrivial H] (A : H →L[ℂ] H) (ℏ t : ℝ) :
    (-I) • NormedSpace.exp ((-(I * (t : ℂ) / (ℏ : ℂ))) • A) ≠
      NormedSpace.exp ((-(I * (t : ℂ) / (ℏ : ℂ))) • A) :=
  smul_exp_ne_exp (by intro h; have := congr_arg Complex.re h; simp at this) _
/-- Even in the `η → 0⁺` limit, `(+i) exp(-i t A / ℏ) ≠ exp(-i t A / ℏ)`. -/
theorem erratum_advanced_fourier_eta_limit_false {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [CompleteSpace H] [Nontrivial H] (A : H →L[ℂ] H) (ℏ t : ℝ) :
    I • NormedSpace.exp ((-(I * (t : ℂ) / (ℏ : ℂ))) • A) ≠
      NormedSpace.exp ((-(I * (t : ℂ) / (ℏ : ℂ))) • A) :=
  smul_exp_ne_exp (by intro h; have := congr_arg Complex.re h; simp at this) _
end EtaLimitsAndErrata
end FourierContourGreensFunctions
end Papers.arxiv_2106_15068
end
