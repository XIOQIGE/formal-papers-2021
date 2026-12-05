module

public import PaperLib.RepresentationTheory.Lie.Lorentz.PrincipalLog
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.Algebra.Algebra.Rat
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.NilpotentExponential
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.RingTheory.Nilpotent.Exp.Basic
import TauCeti.RingTheory.Nilpotent.Log

/-!
# Fractional Powers of Matrices via the Principal Logarithm and Balakrishnan's Formula

This module formalizes Section 2.1 of Bezerra and Santos (*Euler-Rodrigues formula for
three-dimensional rotation via fractional powers of matrices*, `arXiv:2107.04149`), defining
fractional powers `A ^ α = exp(α log A)` for square matrices with no eigenvalues on `(-∞, 0]` and
proving both the composition law `(A ^ α) ^ β = A ^ (α * β)` and Balakrishnan's resolvent
integral formula for `0 < α < 1`.

## Main declarations

- `Papers.arxiv_2107_04149.HasNoNonposRealEigenvalues`: spectral condition that every complex
  eigenvalue of `A : Matrix m m ℂ` lies in `Complex.slitPlane` (off `(-∞, 0]`).
- `Papers.arxiv_2107_04149.complexMatrixRpow`: principal fractional power `exp(α • log A)` on
  `Matrix m m ℂ`.
- `Papers.arxiv_2107_04149.realMatrixRpow`: real-matrix fractional power obtained from
  `complexMatrixRpow (A.map Complex.ofReal) α`.
- `Papers.arxiv_2107_04149.complexMatrixRpow_rpow`: power composition `(A ^ α) ^ β = A ^ (α * β)`
  for `0 < α < 1` and `β : ℝ`.
- `Papers.arxiv_2107_04149.balakrishnan_integral_formula`: Balakrishnan's integral representation
  `A ^ α = (sin(απ) / π) • ∫ λ in Ioi 0, λ ^ (α - 1) • A * (λ I + A)⁻¹` for `0 < α < 1`.

## Source correspondence

- `main.tex` (`arXiv:2107.04149`):
  - Definition 2.1 (`main.tex:79-81`): `HasNoNonposRealEigenvalues`, `complexMatrixRpow`,
    `realMatrixRpow`.
  - Proposition 2.2(i) (`main.tex:86-92`, ``): `balakrishnan_integral_formula`,
    `balakrishnan_integral_entry`.
  - Proposition 2.2(ii) (`main.tex:93-97`): `complexMatrixRpow_rpow`.

## Formalization Notes

None.
-/

public section

open Filter Matrix MeasureTheory Metric NormedSpace PaperLib Set Topology

namespace Papers.arxiv_2107_04149

/-! ### 1. Spectral condition and definition of fractional powers -/

section Definitions

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Spectral domain condition for principal fractional powers: every complex eigenvalue `μ` of
`A : Matrix m m ℂ` lies in `Complex.slitPlane`, i.e., `A` has no eigenvalues on `(-∞, 0]`. -/
@[expose] def HasNoNonposRealEigenvalues (A : Matrix m m ℂ) : Prop :=
  ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLinAlgEquiv' A : Module.End ℂ (m → ℂ)) μ →
    μ ∈ Complex.slitPlane

@[simp]
theorem hasNoNonposRealEigenvalues_iff {A : Matrix m m ℂ} :
    HasNoNonposRealEigenvalues A ↔
      ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLinAlgEquiv' A : Module.End ℂ (m → ℂ)) μ →
        μ ∈ Complex.slitPlane :=
  Iff.rfl

/-- Every matrix `A : Matrix m m ℂ` with no eigenvalues on `(-∞, 0]` is invertible. -/
theorem HasNoNonposRealEigenvalues.isUnit {A : Matrix m m ℂ} (hA : HasNoNonposRealEigenvalues A) :
    IsUnit A := by
  rw [← Matrix.isUnit_toLin'_iff, LinearMap.isUnit_iff_ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  by_contra hv0
  have h0 : Module.End.HasEigenvalue (Matrix.toLinAlgEquiv' A : Module.End ℂ (m → ℂ)) 0 := by
    rw [Module.End.hasEigenvalue_iff]
    refine (Submodule.ne_bot_iff _).mpr ⟨v, ?_, hv0⟩
    rw [Module.End.mem_eigenspace_iff, zero_smul]
    exact LinearMap.mem_ker.mp hv
  exact Complex.zero_notMem_slitPlane (hA 0 h0)

/-- If `A` has no eigenvalues on `(-∞, 0]` and `0 ≤ lam`, then `lam • 1 + A` is invertible. -/
theorem HasNoNonposRealEigenvalues.add_ofReal_isUnit {A : Matrix m m ℂ}
    (hA : HasNoNonposRealEigenvalues A) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsUnit ((lam : ℂ) • (1 : Matrix m m ℂ) + A) := by
  rw [← Matrix.isUnit_toLin'_iff, LinearMap.isUnit_iff_ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  by_contra hv_ne
  rw [LinearMap.mem_ker] at hv
  have hAv : (Matrix.toLinAlgEquiv' A : Module.End ℂ (m → ℂ)) v = (-(lam : ℂ)) • v := by
    have hsum : (lam : ℂ) • v + A *ᵥ v = 0 := by
      simpa [Matrix.add_mulVec, Matrix.smul_mulVec] using hv
    rw [add_eq_zero_iff_eq_neg] at hsum
    calc (Matrix.toLinAlgEquiv' A : Module.End ℂ (m → ℂ)) v = A *ᵥ v := rfl
      _ = -(-(A *ᵥ v)) := (neg_neg _).symm
      _ = -((lam : ℂ) • v) := by rw [← hsum]
      _ = (-(lam : ℂ)) • v := (neg_smul _ _).symm
  have heig : Module.End.HasEigenvalue (Matrix.toLinAlgEquiv' A : Module.End ℂ (m → ℂ))
      (-(lam : ℂ)) :=
    Module.End.hasEigenvalue_iff.mpr
      ((Submodule.ne_bot_iff _).mpr ⟨v, Module.End.mem_eigenspace_iff.mpr hAv, hv_ne⟩)
  have hslit := hA (-(lam : ℂ)) heig
  rw [Complex.mem_slitPlane_iff] at hslit
  rcases hslit with hre | him
  · simp only [Complex.neg_re, Complex.ofReal_re, Left.neg_pos_iff] at hre
    linarith
  · simp at him

/-- Principal fractional power `A ^ α := exp(α • log A)` of a complex square matrix `A` via
`LieAlgebra.principalMatrixLog`. -/
@[expose] noncomputable def complexMatrixRpow (A : Matrix m m ℂ) (α : ℝ) : Matrix m m ℂ :=
  NormedSpace.exp ((α : ℂ) • LieAlgebra.principalMatrixLog A)

/-- Definitional unfolding of `complexMatrixRpow`. -/
theorem complexMatrixRpow_def (A : Matrix m m ℂ) (α : ℝ) :
    complexMatrixRpow A α = NormedSpace.exp ((α : ℂ) • LieAlgebra.principalMatrixLog A) :=
  rfl

@[simp]
theorem complexMatrixRpow_zero (A : Matrix m m ℂ) : complexMatrixRpow A 0 = 1 := by
  simp [complexMatrixRpow_def, NormedSpace.exp_zero]

theorem complexMatrixRpow_one {A : Matrix m m ℂ} (hA : IsUnit A) :
    complexMatrixRpow A 1 = A := by
  rw [complexMatrixRpow_def]
  simp [LieAlgebra.exp_principalMatrixLog_of_isUnit hA]

theorem complexMatrixRpow_add (A : Matrix m m ℂ) (α β : ℝ) :
    complexMatrixRpow A (α + β) = complexMatrixRpow A α * complexMatrixRpow A β := by
  rw [complexMatrixRpow_def, complexMatrixRpow_def, complexMatrixRpow_def, Complex.ofReal_add,
    add_smul]
  refine Matrix.exp_add_of_commute _ _ ?_
  exact ((Commute.refl (LieAlgebra.principalMatrixLog A)).smul_left (α : ℂ)).smul_right (β : ℂ)

theorem complexMatrixRpow_neg (A : Matrix m m ℂ) (α : ℝ) :
    complexMatrixRpow A (-α) = (complexMatrixRpow A α)⁻¹ := by
  have h1 : complexMatrixRpow A α * complexMatrixRpow A (-α) = 1 := by
    rw [← complexMatrixRpow_add, add_neg_cancel, complexMatrixRpow_zero]
  exact (Matrix.inv_eq_right_inv h1).symm

theorem complexMatrixRpow_conj {g A : Matrix m m ℂ} (hg : IsUnit g) (α : ℝ) :
    complexMatrixRpow (g * A * g⁻¹) α = g * complexMatrixRpow A α * g⁻¹ := by
  rw [complexMatrixRpow_def, complexMatrixRpow_def, LieAlgebra.principalMatrixLog_conj g A hg]
  obtain ⟨u, rfl⟩ := hg
  simp only [← Matrix.coe_units_inv]
  let φ : Matrix m m ℂ →+* Matrix m m ℂ :=
    { toFun := fun M ↦ (u : Matrix m m ℂ) * M * ((u⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ)
      map_one' := by simp
      map_mul' := fun M N ↦ by
        simp only [Matrix.mul_assoc]
        congr 2
        rw [← Matrix.mul_assoc ((u⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ), Units.inv_mul, one_mul]
      map_zero' := by simp
      map_add' := fun M N ↦ by simp [Matrix.mul_add, Matrix.add_mul] }
  have hcont : Continuous φ := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    change Continuous fun M : Matrix m m ℂ ↦
      ∑ k : m, (∑ l : m, (u : Matrix m m ℂ) i l * M l k) *
        ((u⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) k j
    fun_prop
  open scoped Matrix.Norms.Operator in
  let _ : NormedAlgebra ℚ (Matrix m m ℂ) := TauCeti.normedAlgebraRatOfReal
  have hexp := NormedSpace.map_exp φ hcont ((α : ℂ) • LieAlgebra.principalMatrixLog A)
  have harg : φ ((α : ℂ) • LieAlgebra.principalMatrixLog A) =
      (α : ℂ) • ((u : Matrix m m ℂ) * LieAlgebra.principalMatrixLog A *
        ((u⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ)) := by
    ext i j
    simp [φ]
  rw [harg] at hexp
  exact hexp.symm

/-- Real-matrix fractional power `A ^ α` obtained as the real part of
`complexMatrixRpow (A.map Complex.ofReal) α`. -/
@[expose] noncomputable def realMatrixRpow (A : Matrix m m ℝ) (α : ℝ) : Matrix m m ℝ :=
  (complexMatrixRpow (A.map Complex.ofReal) α).map Complex.re

/-- Definitional unfolding of `realMatrixRpow`. -/
theorem realMatrixRpow_def (A : Matrix m m ℝ) (α : ℝ) :
    realMatrixRpow A α = (complexMatrixRpow (A.map Complex.ofReal) α).map Complex.re :=
  rfl

@[simp]
theorem realMatrixRpow_zero (A : Matrix m m ℝ) : realMatrixRpow A 0 = 1 := by
  rw [realMatrixRpow_def, complexMatrixRpow_zero]
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

end Definitions

/-! ### 2. Composition law `(A ^ α) ^ β = A ^ (α * β)` (Proposition 2.2(ii)) -/

section PowerComposition

variable {m : Type*} [Fintype m] [DecidableEq m]

private lemma eigenvalue_principalEndLog_mem {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Module ℚ V] [IsScalarTower ℚ ℂ V]
    {f : Module.End ℂ V} (hf : ∀ μ : ℂ, f.HasEigenvalue μ → μ ∈ Complex.slitPlane)
    {ν : ℂ} (hν : (LieAlgebra.principalEndLog f).HasEigenvalue ν) :
    ∃ μ : ℂ, f.HasEigenvalue μ ∧ ν = Complex.log μ := by
  classical
  set S := LieAlgebra.jcSemisimple f
  set N := LieAlgebra.jcNilpotent f
  have hS_unit : IsUnit S := by
    rw [LinearMap.isUnit_iff_ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    have h0 : S.HasEigenvalue 0 := by
      rw [Module.End.hasEigenvalue_iff]
      refine (Submodule.ne_bot_iff _).mpr ⟨v, ?_, hv0⟩
      rw [Module.End.mem_eigenspace_iff, zero_smul]
      exact LinearMap.mem_ker.mp hv
    exact Complex.zero_notMem_slitPlane
      (hf 0 (LieAlgebra.hasEigenvalue_of_hasEigenvalue_jcSemisimple h0))
  have hf_unit : IsUnit f := (LieAlgebra.isUnit_iff_isUnit_jcSemisimple f).mpr hS_unit
  set L_S := LieAlgebra.semisimpleFunctionalCalc S Complex.log
  set U := Ring.inverse S * N
  set L_N := IsNilpotent.log (1 + U)
  have hU_nil : IsNilpotent U := by
    obtain ⟨u, hu⟩ := hS_unit
    rw [show U = (u⁻¹ : (Module.End ℂ V)ˣ).val * N by simp only [U, ← hu, Ring.inverse_unit]]
    have hSu : Commute (u : Module.End ℂ V) N := by
      rw [hu]; exact (LieAlgebra.jcNilpotent_commute_jcSemisimple f).symm
    exact hSu.units_inv_left.isNilpotent_mul_left (LieAlgebra.jcNilpotent_isNilpotent f)
  have hLN_nil : IsNilpotent L_N :=
    IsNilpotent.isNilpotent_log (by simpa using hU_nil)
  have hU_comm_S : Commute S U := by
    obtain ⟨u, hu⟩ := hS_unit
    have h1 : Commute (u : Module.End ℂ V) (u⁻¹ : (Module.End ℂ V)ˣ).val := by
      simp [Commute, SemiconjBy]
    have h2 : Commute (u : Module.End ℂ V) N := by
      rw [hu]; exact (LieAlgebra.jcNilpotent_commute_jcSemisimple f).symm
    simpa only [U, ← hu, Ring.inverse_unit] using h1.mul_right h2
  have hLS_comm_LN : Commute L_S L_N := by
    have hS_comm_LN : Commute S L_N := by
      rw [show L_N = IsNilpotent.log (1 + U) from rfl, IsNilpotent.log_def]
      apply Commute.sum_right
      intro i _
      have hsub : (1 + U) - 1 = U := add_sub_cancel_left 1 U
      rw [hsub]
      exact (hU_comm_S.pow_right i).smul_right _
    exact LieAlgebra.semisimpleFunctionalCalc_commute_of_commute Complex.log hS_comm_LN
  have hLS_ss : L_S.IsSemisimple :=
    LieAlgebra.semisimpleFunctionalCalc_isSemisimple (LieAlgebra.jcSemisimple_isSemisimple f)
      Complex.log
  have hlog_eq : LieAlgebra.principalEndLog f = L_N + L_S := by
    rw [LieAlgebra.principalEndLog_of_isUnit hf_unit, add_comm]
  have hjc := LieAlgebra.jc_eq_of_decomp hLN_nil hLS_ss hLS_comm_LN.symm hlog_eq.symm
  have hν_LS : L_S.HasEigenvalue ν := by
    obtain ⟨v, hv_mem, hv_ne⟩ := (Submodule.ne_bot_iff _).mp hν
    obtain ⟨k, hk⟩ := hLN_nil
    have hex : ∃ m : ℕ, (L_N ^ m) v = 0 := ⟨k, by rw [hk]; rfl⟩
    set m := Nat.find hex with hm_def
    have hm_zero : (L_N ^ m) v = 0 := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
      rw [hm0, pow_zero] at hm_zero
      exact hv_ne hm_zero
    set w := (L_N ^ (m - 1)) v
    have hw_ne : w ≠ 0 := Nat.find_min hex (hm_def ▸ Nat.sub_lt hm_pos zero_lt_one)
    have hLSw : L_S w = ν • w := by
      have hcomm : L_S * L_N ^ (m - 1) = L_N ^ (m - 1) * L_S :=
        (hLS_comm_LN.pow_right (m - 1)).eq
      calc L_S w = (L_S * L_N ^ (m - 1)) v := rfl
        _ = (L_N ^ (m - 1) * L_S) v := by rw [hcomm]
        _ = (L_N ^ (m - 1)) (L_S v) := rfl
        _ = (L_N ^ (m - 1)) (ν • v) := by
            have hfv : (L_N + L_S) v = ν • v := by
              rw [← hlog_eq]
              exact Module.End.mem_eigenspace_iff.mp hv_mem
            have hLNv : (L_N ^ (m - 1)) (L_N v) = 0 := by
              change (L_N ^ (m - 1) * L_N) v = 0
              rw [← pow_succ, Nat.sub_add_cancel hm_pos]
              exact hm_zero
            calc (L_N ^ (m - 1)) (L_S v) =
                  (L_N ^ (m - 1)) (L_N v + L_S v) - (L_N ^ (m - 1)) (L_N v) := by
                    rw [map_add, add_sub_cancel_left]
              _ = (L_N ^ (m - 1)) ((L_N + L_S) v) := by rw [hLNv, sub_zero]; rfl
              _ = (L_N ^ (m - 1)) (ν • v) := by rw [hfv]
        _ = ν • w := map_smul _ _ _
    exact Module.End.hasEigenvalue_iff.mpr
      ((Submodule.ne_bot_iff _).mpr ⟨w, Module.End.mem_eigenspace_iff.mpr hLSw, hw_ne⟩)
  obtain ⟨v, hv_mem, hv_ne⟩ := (Submodule.ne_bot_iff _).mp hν_LS
  let W : Submodule ℂ V := L_S.eigenspace ν
  have hmaps : MapsTo S W W := by
    intro x hx
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at hx ⊢
    have hcomm : Commute S L_S :=
      (LieAlgebra.semisimpleFunctionalCalc_commute_of_commute Complex.log (Commute.refl S)).symm
    calc L_S (S x) = (L_S * S) x := rfl
      _ = (S * L_S) x := by rw [hcomm.eq]
      _ = S (L_S x) := rfl
      _ = S (ν • x) := by rw [hx]
      _ = ν • S x := map_smul _ _ _
  have hW_nontriv : Nontrivial W := ⟨⟨⟨v, hv_mem⟩, 0, fun h ↦ hv_ne (congrArg Subtype.val h)⟩⟩
  obtain ⟨μ, hμ_W⟩ := Module.End.exists_eigenvalue (S.restrict hmaps)
  obtain ⟨⟨w, hw_W⟩, hw_eig, hw_ne_sub⟩ := (Submodule.ne_bot_iff _).mp hμ_W
  have hw_ne : w ≠ 0 := fun h ↦ hw_ne_sub (Subtype.ext h)
  have hSw : w ∈ S.eigenspace μ := by
    rw [Module.End.mem_eigenspace_iff]
    exact congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hw_eig)
  have hμ_f : f.HasEigenvalue μ :=
    LieAlgebra.hasEigenvalue_of_hasEigenvalue_jcSemisimple
      (Module.End.hasEigenvalue_iff.mpr ((Submodule.ne_bot_iff _).mpr ⟨w, hSw, hw_ne⟩))
  have hLSw : L_S w = Complex.log μ • w :=
    LieAlgebra.semisimpleFunctionalCalc_apply_of_mem_eigenspace S Complex.log hSw
  have hνw : L_S w = ν • w := Module.End.mem_eigenspace_iff.mp hw_W
  have hν_eq : ν = Complex.log μ := by
    have h0 : (ν - Complex.log μ) • w = 0 := by
      rw [sub_smul, sub_eq_zero, ← hνw, hLSw]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hw_ne)
  exact ⟨μ, hμ_f, hν_eq⟩

/-- **Composition law for fractional powers** (Proposition 2.2(ii) of `arXiv:2107.04149`):
for `0 < α < 1`, `β : ℝ`, and `A : Matrix m m ℂ` with no eigenvalues on `(-∞, 0]`,
`(A ^ α) ^ β = A ^ (α * β)`. -/
theorem complexMatrixRpow_rpow {A : Matrix m m ℂ} (hA : HasNoNonposRealEigenvalues A)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (β : ℝ) :
    complexMatrixRpow (complexMatrixRpow A α) β = complexMatrixRpow A (α * β) := by
  have hlog : LieAlgebra.principalMatrixLog (complexMatrixRpow A α) =
      (α : ℂ) • LieAlgebra.principalMatrixLog A := by
    rw [complexMatrixRpow_def]
    refine LieAlgebra.principalMatrixLog_exp_of_eigenvalue_im fun lam hlam ↦ ?_
    obtain ⟨v, hv_mem, hv_ne⟩ := (Submodule.ne_bot_iff _).mp hlam
    rw [Module.End.mem_eigenspace_iff, LieAlgebra.principalMatrixLog_def, map_smul,
      Matrix.toLinAlgEquiv'_toMatrixAlgEquiv'] at hv_mem
    have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα₀.ne'
    have hν_eig : (LieAlgebra.principalEndLog
        (Matrix.toLinAlgEquiv' A : Module.End ℂ (m → ℂ))).HasEigenvalue ((α : ℂ)⁻¹ * lam) := by
      rw [Module.End.hasEigenvalue_iff]
      refine (Submodule.ne_bot_iff _).mpr ⟨v, ?_, hv_ne⟩
      rw [Module.End.mem_eigenspace_iff]
      rw [LinearMap.smul_apply] at hv_mem
      calc LieAlgebra.principalEndLog (Matrix.toLinAlgEquiv' A : Module.End ℂ (m → ℂ)) v =
            ((α : ℂ)⁻¹ * (α : ℂ)) •
              LieAlgebra.principalEndLog (Matrix.toLinAlgEquiv' A : Module.End ℂ (m → ℂ)) v := by
              rw [inv_mul_cancel₀ hα_ne, one_smul]
        _ = (α : ℂ)⁻¹ • ((α : ℂ) •
              LieAlgebra.principalEndLog (Matrix.toLinAlgEquiv' A : Module.End ℂ (m → ℂ)) v) :=
              (smul_smul _ _ _).symm
        _ = ((α : ℂ)⁻¹ * lam) • v := by rw [hv_mem, smul_smul]
    obtain ⟨μ, hμ, hν_eq⟩ := eigenvalue_principalEndLog_mem hA hν_eig
    have hlam_eq : lam = (α : ℂ) * Complex.log μ := by
      calc lam = (α : ℂ) * ((α : ℂ)⁻¹ * lam) := by
            rw [← mul_assoc, mul_inv_cancel₀ hα_ne, one_mul]
        _ = (α : ℂ) * Complex.log μ := by rw [hν_eq]
    have him : lam.im = α * μ.arg := by
      rw [hlam_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.log_im]
    have harg1 : -Real.pi < μ.arg := Complex.neg_pi_lt_arg μ
    have harg2 : μ.arg < Real.pi :=
      lt_of_le_of_ne (Complex.arg_le_pi μ) (Complex.slitPlane_arg_ne_pi (hA μ hμ))
    rw [him]
    constructor
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  rw [complexMatrixRpow_def, hlog, smul_smul, ← Complex.ofReal_mul, mul_comm β α,
    complexMatrixRpow_def]

end PowerComposition

/-! ### 3. Balakrishnan's integral formula (Proposition 2.2(i)) -/

section BalakrishnanIntegral

open scoped Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace

variable {m : Type*} [Fintype m] [DecidableEq m]

private noncomputable def complexBinom (z : ℂ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => complexBinom z k * (z - k) / (k + 1 : ℕ)

private lemma complexBinom_pascal (z : ℂ) (k : ℕ) :
    complexBinom (z - 1) (k + 1) + complexBinom (z - 1) k = complexBinom z (k + 1) := by
  induction k with
  | zero =>
      simp only [complexBinom, Nat.cast_zero, sub_zero]
      ring
  | succ k ih =>
      have hcast1 : ((k + 1 : ℕ) : ℂ) = (k : ℂ) + 1 := by push_cast; ring
      have hcast2 : ((k + 2 : ℕ) : ℂ) = (k : ℂ) + 2 := by push_cast; ring
      have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hk2 : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 1)
      have h1 : complexBinom z (k + 2) =
          complexBinom z (k + 1) * (z - (k + 1 : ℕ)) / (k + 2 : ℕ) := rfl
      rw [h1, ← ih]
      have h2 : complexBinom (z - 1) (k + 2) =
          complexBinom (z - 1) (k + 1) * (z - 1 - (k + 1 : ℕ)) / (k + 2 : ℕ) := rfl
      have h3 : complexBinom (z - 1) (k + 1) =
          complexBinom (z - 1) k * (z - 1 - k) / (k + 1 : ℕ) := rfl
      rw [h2, h3, hcast1, hcast2]
      field_simp [hk1, hk2]
      ring

private lemma complexBinom_natCast (n k : ℕ) :
    complexBinom (n : ℂ) k = (Nat.choose n k : ℂ) := by
  induction n generalizing k with
  | zero =>
      cases k with
      | zero => simp [complexBinom]
      | succ k =>
          induction k with
          | zero => simp [complexBinom]
          | succ k ihk =>
              simp only [Nat.cast_zero, Nat.choose_zero_succ] at ihk ⊢
              rw [complexBinom, ihk, zero_mul, zero_div]
  | succ m ih =>
      cases k with
      | zero => simp [complexBinom]
      | succ k =>
          have hstep : complexBinom ((m + 1 : ℕ) : ℂ) (k + 1) =
              complexBinom (m : ℂ) (k + 1) + complexBinom (m : ℂ) k := by
            simpa using (complexBinom_pascal ((m + 1 : ℕ) : ℂ) k).symm
          rw [hstep, ih (k + 1), ih k, Nat.choose_succ_succ, Nat.cast_add]
          ring

private lemma exp_smul_nilpotentLog_one_add {U : Matrix m m ℂ} {d : ℕ} (hd : U ^ d = 0)
    (α : ℝ) :
    NormedSpace.exp ((α : ℂ) • IsNilpotent.log (1 + U)) =
      ∑ k ∈ Finset.range d, complexBinom (α : ℂ) k • U ^ k := by
  have hU_nil : IsNilpotent U := ⟨d, hd⟩
  have h1U : IsNilpotent ((1 + U) - 1) := by simpa using hU_nil
  set L := IsNilpotent.log (1 + U)
  have hL_nil : IsNilpotent L := IsNilpotent.isNilpotent_log h1U
  obtain ⟨M, hM⟩ := hL_nil
  ext i j
  let P : Polynomial ℂ :=
    ∑ r ∈ Finset.range M, Polynomial.monomial r (((r.factorial : ℂ)⁻¹) * (L ^ r) i j)
  let Q : Polynomial ℂ :=
    ∑ k ∈ Finset.range d,
      (∏ s ∈ Finset.range k, (Polynomial.X - Polynomial.C (s : ℂ))) *
        Polynomial.C (((k.factorial : ℂ)⁻¹) * (U ^ k) i j)
  have hEvalP : ∀ z : ℂ, P.eval z = (NormedSpace.exp (z • L)) i j := by
    intro z
    have hzM : (z • L) ^ M = 0 := by rw [smul_pow, hM, smul_zero]
    rw [IsNilpotent.normedSpace_exp_eq_exp ⟨M, hzM⟩, IsNilpotent.exp_eq_sum hzM,
      Matrix.sum_apply]
    dsimp only [P]
    have heval_sum : ∀ s : Finset ℕ,
        (∑ r ∈ s, Polynomial.monomial r (((r.factorial : ℂ)⁻¹) * (L ^ r) i j)).eval z =
          ∑ r ∈ s, (Polynomial.monomial r (((r.factorial : ℂ)⁻¹) * (L ^ r) i j)).eval z := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ihs =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ihs]
    rw [heval_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Polynomial.eval_monomial, Matrix.smul_apply, smul_pow, Matrix.smul_apply,
      Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]
    ring
  have hEvalQ : ∀ z : ℂ, Q.eval z =
      (∑ k ∈ Finset.range d, complexBinom z k • U ^ k) i j := by
    intro z
    have hcb : ∀ k : ℕ, complexBinom z k =
        (∏ s ∈ Finset.range k, (z - (s : ℂ))) * (k.factorial : ℂ)⁻¹ := by
      intro k
      induction k with
      | zero => simp [complexBinom]
      | succ k ihk =>
          rw [complexBinom, ihk, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul,
            mul_inv, div_eq_mul_inv]
          ring
    rw [Matrix.sum_apply]
    dsimp only [Q]
    have heval_sum : ∀ s : Finset ℕ,
        (∑ k ∈ s,
          (∏ r ∈ Finset.range k, (Polynomial.X - Polynomial.C (r : ℂ))) *
            Polynomial.C (((k.factorial : ℂ)⁻¹) * (U ^ k) i j)).eval z =
          ∑ k ∈ s,
            ((∏ r ∈ Finset.range k, (Polynomial.X - Polynomial.C (r : ℂ))) *
              Polynomial.C (((k.factorial : ℂ)⁻¹) * (U ^ k) i j)).eval z := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ihs =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ihs]
    rw [heval_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hprod : (∏ s ∈ Finset.range k, (Polynomial.X - Polynomial.C (s : ℂ)).eval z) =
        ∏ s ∈ Finset.range k, (z - (s : ℂ)) := by
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      simp
    rw [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_C, Matrix.smul_apply,
      smul_eq_mul, hprod, hcb k]
    ring
  have hPQ : P = Q := by
    refine Polynomial.eq_of_infinite_eval_eq P Q
      ((Set.infinite_range_of_injective Nat.cast_injective).mono ?_)
    rintro _ ⟨n, rfl⟩
    rw [Set.mem_ofPred_eq, hEvalP (n : ℂ), hEvalQ (n : ℂ)]
    have hexp_n : NormedSpace.exp (((n : ℕ) : ℂ) • L) = (1 + U) ^ n := by
      let _ : NormedAlgebra ℚ (Matrix m m ℂ) := TauCeti.normedAlgebraRatOfReal
      induction n with
      | zero => simp [NormedSpace.exp_zero]
      | succ n ih =>
          rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul ℂ L]
          have hcomm_n : Commute (((n : ℕ) : ℂ) • L) L :=
            (Commute.refl L).smul_left ((n : ℕ) : ℂ)
          have hexp_L : NormedSpace.exp L = 1 + U := by
            rw [IsNilpotent.normedSpace_exp_eq_exp ⟨M, hM⟩]
            exact IsNilpotent.exp_log h1U
          rw [NormedSpace.exp_add_of_commute hcomm_n, ih, pow_succ, hexp_L]
    have hpow_add : (1 + U) ^ n = ∑ k ∈ Finset.range d, complexBinom (n : ℂ) k • U ^ k := by
      rw [add_comm 1 U, (Commute.one_right U).add_pow n]
      simp only [one_pow, mul_one]
      have h1 : (∑ k ∈ Finset.range (n + 1), U ^ k * (Nat.choose n k : Matrix m m ℂ)) =
          ∑ k ∈ Finset.range (max (n + 1) d), (Nat.choose n k : ℂ) • U ^ k := by
        rw [← Finset.sum_subset (Finset.range_mono (Nat.le_max_left (n + 1) d))]
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          ext a b
          simp [Matrix.mul_apply, Matrix.natCast_apply, mul_comm]
        · intro k _ hk
          rw [Finset.mem_range, not_lt] at hk
          rw [Nat.choose_eq_zero_of_lt hk]
          simp
      have h2 : (∑ k ∈ Finset.range d, complexBinom (n : ℂ) k • U ^ k) =
          ∑ k ∈ Finset.range (max (n + 1) d), (Nat.choose n k : ℂ) • U ^ k := by
        rw [← Finset.sum_subset (Finset.range_mono (Nat.le_max_right (n + 1) d))]
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [complexBinom_natCast]
        · intro k _ hk
          rw [Finset.mem_range, not_lt] at hk
          rw [pow_eq_zero_of_le hk hd, smul_zero]
      rw [h1, h2]
    rw [hexp_n, hpow_add]
  have heval := congrArg (fun R : Polynomial ℂ ↦ R.eval (α : ℂ)) hPQ
  rw [hEvalP (α : ℂ), hEvalQ (α : ℂ)] at heval
  exact heval

private lemma slitPlane_ball_lower_bound {μ : ℂ} (hμ : μ ∈ Complex.slitPlane) :
    ∃ r > 0, ∃ c > 0, (∀ w ∈ Metric.ball μ r, w ∈ Complex.slitPlane) ∧
      ∀ w ∈ Metric.ball μ r, ∀ lam : ℝ, 0 < lam →
        c * (lam + 1) ≤ ‖(lam : ℂ) + w‖ := by
  rw [Complex.mem_slitPlane_iff] at hμ
  rcases hμ with hre | him
  · refine ⟨μ.re / 2, half_pos hre, min 1 (μ.re / 2), lt_min zero_lt_one (half_pos hre), ?_, ?_⟩
    · intro w hw
      rw [Metric.mem_ball, Complex.dist_eq] at hw
      have habs : |w.re - μ.re| ≤ ‖w - μ‖ := by simpa using Complex.abs_re_le_norm (w - μ)
      have hw_re : μ.re / 2 < w.re := by linarith [(abs_lt.mp (habs.trans_lt hw)).1]
      exact Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))
    · intro w hw lam hlam
      rw [Metric.mem_ball, Complex.dist_eq] at hw
      have hw_re : μ.re / 2 < w.re := by
        have habs : |w.re - μ.re| ≤ ‖w - μ‖ := by simpa using Complex.abs_re_le_norm (w - μ)
        linarith [(abs_lt.mp (habs.trans_lt hw)).1]
      have hnorm : lam + μ.re / 2 ≤ ‖(lam : ℂ) + w‖ := by
        have habs : |((lam : ℂ) + w).re| ≤ ‖(lam : ℂ) + w‖ := Complex.abs_re_le_norm _
        have hpos : 0 < lam + w.re := by linarith
        calc lam + μ.re / 2 ≤ lam + w.re := by linarith
          _ = |((lam : ℂ) + w).re| := by
              rw [Complex.add_re, Complex.ofReal_re, abs_of_pos hpos]
          _ ≤ ‖(lam : ℂ) + w‖ := habs
      have hmin1 : min 1 (μ.re / 2) ≤ 1 := min_le_left _ _
      have hmin2 : min 1 (μ.re / 2) ≤ μ.re / 2 := min_le_right _ _
      have hmin_nonneg : 0 ≤ min 1 (μ.re / 2) := le_min zero_le_one (half_pos hre).le
      nlinarith
  · set r : ℝ := |μ.im| / 2
    have hr : 0 < r := half_pos (abs_pos.mpr him)
    set M : ℝ := 2 * (|μ.re| + r) + 2
    have hM : 0 < M := by positivity
    set c : ℝ := min (1 / 2) (r / M)
    have hc : 0 < c := lt_min (by norm_num) (div_pos hr hM)
    refine ⟨r, hr, c, hc, ?_, ?_⟩
    · intro w hw
      rw [Metric.mem_ball, Complex.dist_eq] at hw
      have habs : |w.im - μ.im| ≤ ‖w - μ‖ := by simpa using Complex.abs_im_le_norm (w - μ)
      have htri : |μ.im| - |w.im| ≤ |w.im - μ.im| := by
        simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub μ.im w.im
      have hlt : |w.im - μ.im| < r := habs.trans_lt hw
      have h2r : |μ.im| = 2 * r := by dsimp only [r]; ring
      exact Complex.mem_slitPlane_iff.mpr (Or.inr (abs_pos.mp (by linarith)))
    · intro w hw lam hlam
      rw [Metric.mem_ball, Complex.dist_eq] at hw
      have hw_im : r < |w.im| := by
        have habs : |w.im - μ.im| ≤ ‖w - μ‖ := by simpa using Complex.abs_im_le_norm (w - μ)
        have htri : |μ.im| - |w.im| ≤ |w.im - μ.im| := by
          simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub μ.im w.im
        have hlt : |w.im - μ.im| < r := habs.trans_lt hw
        have h2r : |μ.im| = 2 * r := by dsimp only [r]; ring
        linarith
      have hw_re : |w.re| ≤ |μ.re| + r := by
        have habs : |w.re - μ.re| ≤ ‖w - μ‖ := by simpa using Complex.abs_re_le_norm (w - μ)
        have htri : |w.re| - |μ.re| ≤ |w.re - μ.re| := abs_sub_abs_le_abs_sub w.re μ.re
        have hlt : |w.re - μ.re| < r := habs.trans_lt hw
        linarith
      by_cases hlam_big : M - 1 ≤ lam
      · have h1 : (1 / 2 : ℝ) * (lam + 1) ≤ ‖(lam : ℂ) + w‖ := by
          have habs : |((lam : ℂ) + w).re| ≤ ‖(lam : ℂ) + w‖ := Complex.abs_re_le_norm _
          have hre_ge : (1 / 2 : ℝ) * (lam + 1) ≤ lam + w.re := by
            have := (abs_le.mp hw_re).1
            linarith
          calc (1 / 2 : ℝ) * (lam + 1) ≤ lam + w.re := hre_ge
            _ ≤ |lam + w.re| := le_abs_self _
            _ = |((lam : ℂ) + w).re| := by simp
            _ ≤ ‖(lam : ℂ) + w‖ := habs
        have hc1 : c ≤ 1 / 2 := min_le_left _ _
        nlinarith
      · push Not at hlam_big
        have h2 : (r / M) * (lam + 1) ≤ ‖(lam : ℂ) + w‖ := by
          have habs : |((lam : ℂ) + w).im| ≤ ‖(lam : ℂ) + w‖ := Complex.abs_im_le_norm _
          have him_eq : |((lam : ℂ) + w).im| = |w.im| := by simp
          have hdiv : (r / M) * (lam + 1) ≤ r := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hM]
            nlinarith
          linarith
        have hc2 : c ≤ r / M := min_le_right _ _
        nlinarith

private noncomputable def scalarResolventPow (α : ℝ) (k : ℕ) (μ : ℂ) (lam : ℝ) : ℂ :=
  ((lam ^ (α - 1) : ℝ) : ℂ) * ((lam : ℂ) + μ)⁻¹ ^ (k + 1)

private noncomputable def scalarMellinResolvent (α : ℝ) (k : ℕ) (μ : ℂ) : ℂ :=
  ∫ lam in Set.Ioi (0 : ℝ), scalarResolventPow α k μ lam

private lemma integrableOn_scalarResolventPow {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {μ : ℂ} (hμ : μ ∈ Complex.slitPlane) (k : ℕ) :
    IntegrableOn (scalarResolventPow α k μ) (Set.Ioi (0 : ℝ)) := by
  obtain ⟨r, hr, c, hc, _, hbound⟩ := slitPlane_ball_lower_bound hμ
  have hbase : IntegrableOn (fun lam : ℝ ↦ (1 / c ^ (k + 1)) * (lam ^ (α - 1) / (lam + 1)))
      (Set.Ioi (0 : ℝ)) :=
    (TauCeti.integrableOn_rpow_div_add α 1 hα₀ hα₁ zero_lt_one).const_mul (1 / c ^ (k + 1))
  refine hbase.mono' ?_ ?_
  · refine AEStronglyMeasurable.mul ?_ ?_
    · exact Complex.continuous_ofReal.measurable.comp_aemeasurable
        ((measurable_id.pow_const (α - 1)).aemeasurable) |>.aestronglyMeasurable
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine ContinuousOn.pow ?_ (k + 1)
      refine ContinuousOn.inv₀ (by fun_prop) fun lam hlam ↦ ?_
      exact Complex.slitPlane_ne_zero (TauCeti.ofReal_add_mem_slitPlane hμ (le_of_lt hlam))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
    have hlam_pos : 0 < lam := hlam
    have hlow : c * (lam + 1) ≤ ‖(lam : ℂ) + μ‖ :=
      hbound μ (Metric.mem_ball_self hr) lam hlam_pos
    have hlow_pos : 0 < c * (lam + 1) := by positivity
    rw [scalarResolventPow, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (Real.rpow_nonneg hlam_pos.le _), norm_pow, norm_inv]
    have hpow_ge : 1 ≤ (lam + 1) ^ k := one_le_pow₀ (by linarith)
    have hinv_le : ((lam + 1) ^ k * (lam + 1))⁻¹ ≤ (lam + 1)⁻¹ := by
      refine inv_anti₀ (by positivity) ?_
      nlinarith
    have hrpow_nn : 0 ≤ lam ^ (α - 1) := Real.rpow_nonneg hlam_pos.le _
    have hc_nn : 0 ≤ (c ^ (k + 1))⁻¹ := by positivity
    calc lam ^ (α - 1) * (‖(lam : ℂ) + μ‖⁻¹) ^ (k + 1) ≤
          lam ^ (α - 1) * ((c * (lam + 1))⁻¹) ^ (k + 1) := by gcongr
      _ = (lam ^ (α - 1) * ((lam + 1) ^ k * (lam + 1))⁻¹) * (c ^ (k + 1))⁻¹ := by
            have hinv_eq : ((c * (lam + 1))⁻¹) ^ (k + 1) =
                ((lam + 1) ^ k * (lam + 1))⁻¹ * (c ^ (k + 1))⁻¹ := by
              rw [mul_inv, mul_pow, inv_pow, inv_pow, mul_comm (c ^ (k + 1))⁻¹, pow_succ]
            rw [hinv_eq, mul_assoc]
      _ ≤ (lam ^ (α - 1) * (lam + 1)⁻¹) * (c ^ (k + 1))⁻¹ := by gcongr
      _ = (1 / c ^ (k + 1)) * (lam ^ (α - 1) / (lam + 1)) := by
            rw [one_div, div_eq_mul_inv]
            ring

private lemma hasDerivAt_scalarMellinResolvent {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {μ : ℂ} (hμ : μ ∈ Complex.slitPlane) (k : ℕ) :
    HasDerivAt (scalarMellinResolvent α k)
      (-((k + 1 : ℕ) : ℂ) * scalarMellinResolvent α (k + 1) μ) μ := by
  obtain ⟨r, hr, c, hc, hball_slit, hbound⟩ := slitPlane_ball_lower_bound hμ
  let bound : ℝ → ℝ := fun lam ↦ ((k + 1 : ℕ) / c ^ (k + 2)) * (lam ^ (α - 1) / (lam + 1))
  have hbound_int : IntegrableOn bound (Set.Ioi (0 : ℝ)) :=
    (TauCeti.integrableOn_rpow_div_add α 1 hα₀ hα₁ zero_lt_one).const_mul _
  have hderiv_int :
      ∫ lam in Set.Ioi (0 : ℝ), (-((k + 1 : ℕ) : ℂ) * scalarResolventPow α (k + 1) μ lam) =
        -((k + 1 : ℕ) : ℂ) * scalarMellinResolvent α (k + 1) μ := by
    rw [integral_const_mul]
    rfl
  rw [← hderiv_int]
  change HasDerivAt (fun z : ℂ ↦ ∫ lam in Set.Ioi (0 : ℝ), scalarResolventPow α k z lam) _ μ
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (E := ℂ)
    (F := fun w lam ↦ scalarResolventPow α k w lam)
    (F' := fun w lam ↦ -((k + 1 : ℕ) : ℂ) * scalarResolventPow α (k + 1) w lam)
    (x₀ := μ) (Metric.ball_mem_nhds μ hr) ?_ ?_ ?_ ?_ hbound_int ?_).2
  · filter_upwards [Metric.ball_mem_nhds μ hr] with w hw
    exact (integrableOn_scalarResolventPow hα₀ hα₁ (hball_slit w hw) k).aestronglyMeasurable
  · exact integrableOn_scalarResolventPow hα₀ hα₁ hμ k
  · exact ((integrableOn_scalarResolventPow hα₀ hα₁ hμ (k + 1)).const_mul
      (-((k + 1 : ℕ) : ℂ))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam w hw
    have hlam_pos : 0 < lam := hlam
    have hlow : c * (lam + 1) ≤ ‖(lam : ℂ) + w‖ := hbound w hw lam hlam_pos
    have hlow_pos : 0 < c * (lam + 1) := by positivity
    rw [norm_mul, norm_neg, Complex.norm_natCast, scalarResolventPow, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hlam_pos.le _), norm_pow, norm_inv]
    have hpow_ge : 1 ≤ (lam + 1) ^ (k + 1) := one_le_pow₀ (by linarith)
    have hinv2 : ((lam + 1) ^ (k + 1) * (lam + 1))⁻¹ ≤ (lam + 1)⁻¹ := by
      refine inv_anti₀ (by positivity) ?_
      nlinarith
    have hrpow_nn : 0 ≤ lam ^ (α - 1) := Real.rpow_nonneg hlam_pos.le _
    have hc_nn : 0 ≤ (c ^ (k + 2))⁻¹ := by positivity
    have hk_nn : (0 : ℝ) ≤ (k + 1 : ℕ) := Nat.cast_nonneg _
    dsimp only [bound]
    calc ((k + 1 : ℕ) : ℝ) * (lam ^ (α - 1) * (‖(lam : ℂ) + w‖⁻¹) ^ (k + 2)) ≤
          ((k + 1 : ℕ) : ℝ) * (lam ^ (α - 1) * ((c * (lam + 1))⁻¹) ^ (k + 2)) := by gcongr
      _ = ((k + 1 : ℕ) : ℝ) * ((lam ^ (α - 1) * ((lam + 1) ^ (k + 1) * (lam + 1))⁻¹) *
            (c ^ (k + 2))⁻¹) := by
            have hinv_eq : ((c * (lam + 1))⁻¹) ^ (k + 2) =
                ((lam + 1) ^ (k + 1) * (lam + 1))⁻¹ * (c ^ (k + 2))⁻¹ := by
              rw [mul_inv, mul_pow, inv_pow, inv_pow, mul_comm (c ^ (k + 2))⁻¹, pow_succ]
            rw [hinv_eq, mul_assoc]
      _ ≤ ((k + 1 : ℕ) : ℝ) * ((lam ^ (α - 1) * (lam + 1)⁻¹) * (c ^ (k + 2))⁻¹) := by gcongr
      _ = ((k + 1 : ℕ) / c ^ (k + 2)) * (lam ^ (α - 1) / (lam + 1)) := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam w hw
    have hlam_pos : 0 < lam := hlam
    have hlow : c * (lam + 1) ≤ ‖(lam : ℂ) + w‖ := hbound w hw lam hlam_pos
    have hne : (lam : ℂ) + w ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hlow
      linarith [show 0 < c * (lam + 1) by positivity]
    have h1 : HasDerivAt (fun z : ℂ ↦ (lam : ℂ) + z) 1 w := (hasDerivAt_id w).const_add _
    have h2 : HasDerivAt (fun z : ℂ ↦ ((lam : ℂ) + z)⁻¹) (-1 / ((lam : ℂ) + w) ^ 2) w :=
      h1.inv hne
    have h3 : HasDerivAt (fun z : ℂ ↦ (((lam : ℂ) + z)⁻¹) ^ (k + 1))
        (((k + 1 : ℕ) : ℂ) * (((lam : ℂ) + w)⁻¹) ^ k * (-1 / ((lam : ℂ) + w) ^ 2)) w :=
      h2.pow (k + 1)
    have h4 : HasDerivAt (scalarResolventPow α k · lam)
        (((lam ^ (α - 1) : ℝ) : ℂ) *
          (((k + 1 : ℕ) : ℂ) * (((lam : ℂ) + w)⁻¹) ^ k * (-1 / ((lam : ℂ) + w) ^ 2))) w :=
      h3.const_mul _
    convert h4 using 1
    simp only [scalarResolventPow]
    rw [inv_pow, inv_pow, pow_succ' ((lam : ℂ) + w), pow_succ' ((lam : ℂ) + w)]
    field_simp [hne]

private lemma isPreconnected_slitPlane : IsPreconnected Complex.slitPlane := by
  refine isPreconnected_of_forall (1 : ℂ) fun y hy ↦ ?_
  refine ⟨segment ℝ (1 : ℂ) y, Complex.starConvex_one_slitPlane.segment_subset hy,
    left_mem_segment ℝ 1 y, right_mem_segment ℝ 1 y, (convex_segment (1 : ℂ) y).isPreconnected⟩

private lemma scalarMellinResolvent_zero {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {μ : ℂ} (hμ : μ ∈ Complex.slitPlane) :
    scalarMellinResolvent α 0 μ =
      ((Real.pi / Real.sin (α * Real.pi) : ℝ) : ℂ) *
        Complex.exp (((α - 1 : ℝ) : ℂ) * Complex.log μ) := by
  let lhs : ℂ → ℂ := scalarMellinResolvent α 0
  let rhs : ℂ → ℂ := fun z ↦
    ((Real.pi / Real.sin (α * Real.pi) : ℝ) : ℂ) *
      Complex.exp (((α - 1 : ℝ) : ℂ) * Complex.log z)
  have hlhs_an : AnalyticOnNhd ℂ lhs Complex.slitPlane := by
    refine DifferentiableOn.analyticOnNhd ?_ Complex.isOpen_slitPlane
    intro z hz
    exact (hasDerivAt_scalarMellinResolvent hα₀ hα₁ hz 0).differentiableAt.differentiableWithinAt
  have hrhs_an : AnalyticOnNhd ℂ rhs Complex.slitPlane := by
    refine DifferentiableOn.analyticOnNhd ?_ Complex.isOpen_slitPlane
    intro z hz
    have hlog : DifferentiableAt ℂ Complex.log z := (Complex.hasDerivAt_log hz).differentiableAt
    exact ((hlog.const_mul _).cexp.const_mul _).differentiableWithinAt
  have hreal : ∀ a : ℝ, 0 < a → lhs (a : ℂ) = rhs (a : ℂ) := by
    intro a ha
    have hint := TauCeti.integral_rpow_div_add α a hα₀ hα₁ ha
    have hcast : lhs (a : ℂ) =
        ((∫ lam in Set.Ioi (0 : ℝ), lam ^ (α - 1) / (lam + a) : ℝ) : ℂ) := by
      dsimp only [lhs, scalarMellinResolvent, scalarResolventPow]
      have hcongr : (fun lam : ℝ ↦ ((lam ^ (α - 1) : ℝ) : ℂ) * ((lam : ℂ) + (a : ℂ))⁻¹ ^ 1) =
          fun lam : ℝ ↦ ((lam ^ (α - 1) / (lam + a) : ℝ) : ℂ) := by
        ext lam
        simp [div_eq_mul_inv]
      rw [hcongr]
      exact integral_ofReal
    rw [hcast, hint]
    dsimp only [rhs]
    rw [← Complex.ofReal_log ha.le, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
      Real.rpow_def_of_pos ha, mul_comm (Real.log a) (α - 1), mul_comm Real.pi α,
      ← Complex.ofReal_mul, mul_comm (Real.exp ((α - 1) * Real.log a))]
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), lhs z = rhs z := by
    rw [frequently_nhdsWithin_iff, Metric.nhds_basis_ball.frequently_iff]
    intro ε hε
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
    refine ⟨((1 + δ : ℝ) : ℂ), ?_, hreal (1 + δ) (by linarith), ?_⟩
    · rw [Metric.mem_ball, Complex.dist_eq]
      have hsub : ((1 + δ : ℝ) : ℂ) - 1 = (δ : ℂ) := by push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_of_nonneg hδ.le]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    · intro h1
      have h1' : (1 + δ : ℝ) = 1 := Complex.ofReal_injective h1
      linarith
  exact hlhs_an.eqOn_of_preconnected_of_frequently_eq hrhs_an
    isPreconnected_slitPlane Complex.one_mem_slitPlane hfreq hμ

private lemma scalarMellinResolvent_eq {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {μ : ℂ} (hμ : μ ∈ Complex.slitPlane) (k : ℕ) :
    ((-1 : ℂ) ^ k) * scalarMellinResolvent α k μ =
      ((Real.pi / Real.sin (α * Real.pi) : ℝ) : ℂ) * complexBinom ((α - 1 : ℝ) : ℂ) k *
        Complex.exp (((α - 1 - k : ℝ) : ℂ) * Complex.log μ) := by
  induction k generalizing μ with
  | zero =>
      simp [complexBinom, scalarMellinResolvent_zero hα₀ hα₁ hμ]
  | succ k ih =>
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hL : HasDerivAt (fun z : ℂ ↦ ((-1 : ℂ) ^ k) * scalarMellinResolvent α k z)
          (((k + 1 : ℕ) : ℂ) * (((-1 : ℂ) ^ (k + 1)) * scalarMellinResolvent α (k + 1) μ)) μ := by
        convert (hasDerivAt_scalarMellinResolvent hα₀ hα₁ hμ k).const_mul ((-1 : ℂ) ^ k) using 1
        rw [pow_succ']
        ring
      have hR : HasDerivAt
          (fun z : ℂ ↦ ((Real.pi / Real.sin (α * Real.pi) : ℝ) : ℂ) *
            complexBinom ((α - 1 : ℝ) : ℂ) k *
            Complex.exp (((α - 1 - k : ℝ) : ℂ) * Complex.log z))
          (((k + 1 : ℕ) : ℂ) *
            (((Real.pi / Real.sin (α * Real.pi) : ℝ) : ℂ) *
              complexBinom ((α - 1 : ℝ) : ℂ) (k + 1) *
              Complex.exp (((α - 1 - (k + 1 : ℕ) : ℝ) : ℂ) * Complex.log μ))) μ := by
        have hlog : HasDerivAt Complex.log μ⁻¹ μ := Complex.hasDerivAt_log hμ
        have hexp : HasDerivAt
            (fun z : ℂ ↦ Complex.exp (((α - 1 - k : ℝ) : ℂ) * Complex.log z))
            (Complex.exp (((α - 1 - k : ℝ) : ℂ) * Complex.log μ) *
              (((α - 1 - k : ℝ) : ℂ) * μ⁻¹)) μ :=
          (hlog.const_mul _).cexp
        convert hexp.const_mul (((Real.pi / Real.sin (α * Real.pi) : ℝ) : ℂ) *
          complexBinom ((α - 1 : ℝ) : ℂ) k) using 1
        have hμ_ne : μ ≠ 0 := Complex.slitPlane_ne_zero hμ
        have hsplit : ((α - 1 - k : ℝ) : ℂ) * Complex.log μ =
            ((α - 1 - (k + 1 : ℕ) : ℝ) : ℂ) * Complex.log μ + Complex.log μ := by
          push_cast
          ring
        rw [hsplit, Complex.exp_add, Complex.exp_log hμ_ne]
        have hcb : complexBinom ((α - 1 : ℝ) : ℂ) (k + 1) =
            complexBinom ((α - 1 : ℝ) : ℂ) k * (((α - 1 : ℝ) : ℂ) - k) / (k + 1 : ℕ) := rfl
        rw [hcb]
        push_cast
        field_simp [hk1, hμ_ne]
      have heq_on : EqOn (fun z : ℂ ↦ ((-1 : ℂ) ^ k) * scalarMellinResolvent α k z)
          (fun z : ℂ ↦ ((Real.pi / Real.sin (α * Real.pi) : ℝ) : ℂ) *
            complexBinom ((α - 1 : ℝ) : ℂ) k *
            Complex.exp (((α - 1 - k : ℝ) : ℂ) * Complex.log z)) Complex.slitPlane :=
        fun z hz ↦ ih hz
      have hderiv_eq := (hL.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Complex.isOpen_slitPlane.mem_nhds hμ) heq_on).symm).unique hR
      exact mul_left_cancel₀ hk1 hderiv_eq

private lemma resolvent_apply_of_mem_eigenspace {A : Matrix m m ℂ}
    (hA : HasNoNonposRealEigenvalues A) {lam : ℝ} (hlam : 0 ≤ lam)
    {μ : ℂ} (hμ_slit : μ ∈ Complex.slitPlane) {w : m → ℂ}
    (hw : w ∈
      (LieAlgebra.jcSemisimple (Matrix.toLinAlgEquiv' A : Module.End ℂ (m → ℂ))).eigenspace μ)
    {d : ℕ}
    (hd : LieAlgebra.jcNilpotent (Matrix.toLinAlgEquiv' A : Module.End ℂ (m → ℂ)) ^ d = 0) :
    (Matrix.toLinAlgEquiv' ((lam : ℂ) • (1 : Matrix m m ℂ) + A)⁻¹ : Module.End ℂ (m → ℂ)) w =
      ∑ k ∈ Finset.range d,
        ((-1 : ℂ) ^ k * ((lam : ℂ) + μ)⁻¹ ^ (k + 1)) •
          (LieAlgebra.jcNilpotent (Matrix.toLinAlgEquiv' A : Module.End ℂ (m → ℂ)) ^ k) w := by
  set f : Module.End ℂ (m → ℂ) := Matrix.toLinAlgEquiv' A
  set S : Module.End ℂ (m → ℂ) := LieAlgebra.jcSemisimple f
  set N : Module.End ℂ (m → ℂ) := LieAlgebra.jcNilpotent f
  have hNS_comm : Commute N S := LieAlgebra.jcNilpotent_commute_jcSemisimple f
  have hf_decomp : N + S = f := LieAlgebra.jcNilpotent_add_jcSemisimple f
  have hSNk : ∀ k : ℕ, (N ^ k) w ∈ S.eigenspace μ := by
    intro k
    rw [Module.End.mem_eigenspace_iff]
    have hcomm : S * N ^ k = N ^ k * S := (hNS_comm.pow_left k).symm.eq
    calc S ((N ^ k) w) = (S * N ^ k) w := rfl
      _ = (N ^ k * S) w := by rw [hcomm]
      _ = (N ^ k) (S w) := rfl
      _ = (N ^ k) (μ • w) := by rw [Module.End.mem_eigenspace_iff.mp hw]
      _ = μ • (N ^ k) w := map_smul _ _ _
  obtain ⟨u, hu⟩ := hA.add_ofReal_isUnit hlam
  have hleft : (Matrix.toLinAlgEquiv' ((lam : ℂ) • (1 : Matrix m m ℂ) + A) :
      Module.End ℂ (m → ℂ))
      (∑ k ∈ Finset.range d, ((-1 : ℂ) ^ k * ((lam : ℂ) + μ)⁻¹ ^ (k + 1)) • (N ^ k) w) = w := by
    have hlin : (Matrix.toLinAlgEquiv' ((lam : ℂ) • (1 : Matrix m m ℂ) + A) :
        Module.End ℂ (m → ℂ)) = (lam : ℂ) • (1 : Module.End ℂ (m → ℂ)) + S + N := by
      rw [map_add, map_smul, map_one]
      change (lam : ℂ) • 1 + f = _
      rw [← hf_decomp]
      abel
    rw [hlin, map_sum]
    have hterm : ∀ k ∈ Finset.range d,
        ((lam : ℂ) • (1 : Module.End ℂ (m → ℂ)) + S + N)
          (((-1 : ℂ) ^ k * ((lam : ℂ) + μ)⁻¹ ^ (k + 1)) • (N ^ k) w) =
          ((-1 : ℂ) ^ k * ((lam : ℂ) + μ)⁻¹ ^ k) • (N ^ k) w -
            ((-1 : ℂ) ^ (k + 1) * ((lam : ℂ) + μ)⁻¹ ^ (k + 1)) • (N ^ (k + 1)) w := by
      intro k _
      have hne : (lam : ℂ) + μ ≠ 0 :=
        Complex.slitPlane_ne_zero (TauCeti.ofReal_add_mem_slitPlane hμ_slit hlam)
      have hN_step : N ((N ^ k) w) = (N ^ (k + 1)) w := by
        change (N * N ^ k) w = _
        rw [← pow_succ']
      simp only [map_smul, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
        Module.End.mem_eigenspace_iff.mp (hSNk k), hN_step, smul_add, smul_smul, ← add_smul]
      have hsc : ((-1 : ℂ) ^ k * ((lam : ℂ) + μ)⁻¹ ^ (k + 1)) * ((lam : ℂ) + μ) =
          (-1 : ℂ) ^ k * ((lam : ℂ) + μ)⁻¹ ^ k := by
        rw [pow_succ' (((lam : ℂ) + μ)⁻¹)]
        field_simp [hne]
      rw [hsc, sub_eq_add_neg, ← neg_smul]
      congr 2
      rw [pow_succ']
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub' (fun k ↦
      ((-1 : ℂ) ^ k * ((lam : ℂ) + μ)⁻¹ ^ k) • (N ^ k) w)]
    have hNd : N ^ d = 0 := hd
    simp [hNd]
  have hdet_u : IsUnit (((lam : ℂ) • (1 : Matrix m m ℂ) + A).det) := by
    rw [← hu]
    exact u.isUnit.map (Matrix.detMonoidHom : Matrix m m ℂ →* ℂ)
  have hmul_id : ((lam : ℂ) • (1 : Matrix m m ℂ) + A)⁻¹ *
      ((lam : ℂ) • (1 : Matrix m m ℂ) + A) = 1 :=
    Matrix.nonsing_inv_mul _ hdet_u
  calc (Matrix.toLinAlgEquiv' ((lam : ℂ) • (1 : Matrix m m ℂ) + A)⁻¹ :
          Module.End ℂ (m → ℂ)) w
      = (Matrix.toLinAlgEquiv' ((lam : ℂ) • (1 : Matrix m m ℂ) + A)⁻¹ :
          Module.End ℂ (m → ℂ))
          ((Matrix.toLinAlgEquiv' ((lam : ℂ) • (1 : Matrix m m ℂ) + A) :
            Module.End ℂ (m → ℂ))
            (∑ k ∈ Finset.range d,
              ((-1 : ℂ) ^ k * ((lam : ℂ) + μ)⁻¹ ^ (k + 1)) • (N ^ k) w)) := by
          rw [hleft]
    _ = (Matrix.toLinAlgEquiv' (((lam : ℂ) • (1 : Matrix m m ℂ) + A)⁻¹ *
          ((lam : ℂ) • (1 : Matrix m m ℂ) + A)) : Module.End ℂ (m → ℂ))
          (∑ k ∈ Finset.range d,
            ((-1 : ℂ) ^ k * ((lam : ℂ) + μ)⁻¹ ^ (k + 1)) • (N ^ k) w) := by
          rw [map_mul]; rfl
    _ = ∑ k ∈ Finset.range d, ((-1 : ℂ) ^ k * ((lam : ℂ) + μ)⁻¹ ^ (k + 1)) • (N ^ k) w := by
          rw [hmul_id, map_one]; rfl

private lemma integrableOn_finset_sum {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → ℝ → E} {t : Set ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) t) :
    IntegrableOn (fun lam : ℝ ↦ ∑ i ∈ s, f i lam) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have heq : (fun lam : ℝ ↦ ∑ i ∈ insert a s, f i lam) =
          fun lam : ℝ ↦ f a lam + ∑ i ∈ s, f i lam := by
        ext lam
        exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_sum {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℝ → E} {t : Set ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) t) :
    ∫ lam in t, ∑ i ∈ s, f i lam = ∑ i ∈ s, ∫ lam in t, f i lam := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have heq : (fun lam : ℝ ↦ ∑ i ∈ insert a s, f i lam) =
          fun lam : ℝ ↦ f a lam + ∑ i ∈ s, f i lam := by
        ext lam
        exact Finset.sum_insert ha
      rw [heq, integral_add (hf a (Finset.mem_insert_self a s))
        (integrableOn_finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrableOn_balakrishnan_integrand {A : Matrix m m ℂ}
    (hA : HasNoNonposRealEigenvalues A) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    IntegrableOn
      (fun lam : ℝ ↦ ((lam ^ (α - 1) : ℝ) : ℂ) • (A * ((lam : ℂ) • (1 : Matrix m m ℂ) + A)⁻¹))
      (Set.Ioi (0 : ℝ)) := by
  classical
  set f : Module.End ℂ (m → ℂ) := Matrix.toLinAlgEquiv' A
  set S : Module.End ℂ (m → ℂ) := LieAlgebra.jcSemisimple f
  set N : Module.End ℂ (m → ℂ) := LieAlgebra.jcNilpotent f
  have hS_ss : S.IsSemisimple := LieAlgebra.jcSemisimple_isSemisimple f
  have hNS_comm : Commute N S := LieAlgebra.jcNilpotent_commute_jcSemisimple f
  have hf_decomp : N + S = f := LieAlgebra.jcNilpotent_add_jcSemisimple f
  obtain ⟨d, hd⟩ := LieAlgebra.jcNilpotent_isNilpotent f
  have hentry_int : ∀ i j : m, IntegrableOn
      (fun lam : ℝ ↦
        (((lam ^ (α - 1) : ℝ) : ℂ) • (A * ((lam : ℂ) • (1 : Matrix m m ℂ) + A)⁻¹)) i j)
      (Set.Ioi (0 : ℝ)) := by
    intro i j
    have hmem : (Pi.single j (1 : ℂ) : m → ℂ) ∈ ⨆ μ : ℂ, S.eigenspace μ := by
      rw [hS_ss.iSup_eigenspace_eq_top]
      trivial
    obtain ⟨s₀, hs₀⟩ := Submodule.exists_finset_of_mem_iSup (fun μ : ℂ ↦ S.eigenspace μ) hmem
    have hdecomp : ∀ (t : Finset ℂ) (x : m → ℂ), x ∈ ⨆ μ ∈ t, S.eigenspace μ →
        ∃ w : ℂ → (m → ℂ), (∀ μ, w μ ∈ S.eigenspace μ) ∧ ∑ μ ∈ t, w μ = x := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
          intro x hx
          simp only [Finset.notMem_empty, iSup_false, iSup_bot, Submodule.mem_bot] at hx
          exact ⟨fun _ ↦ 0, fun _ ↦ Submodule.zero_mem _, by simp [hx]⟩
      | @insert a t ha iht =>
          intro x hx
          simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left] at hx
          obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
          obtain ⟨w, hw_eig, hw_sum⟩ := iht z hz
          refine ⟨Function.update w a y, fun μ ↦ ?_, ?_⟩
          · by_cases hμa : μ = a
            · subst hμa; simpa using hy
            · simp [hμa, hw_eig μ]
          · rw [Finset.sum_insert ha, Function.update_self]
            have hrest : ∑ μ ∈ t, Function.update w a y μ = ∑ μ ∈ t, w μ := by
              refine Finset.sum_congr rfl fun μ hμ ↦ ?_
              have hne : μ ≠ a := fun h ↦ ha (h ▸ hμ)
              simp [hne]
            rw [hrest, hw_sum]
    obtain ⟨w, hw_eig, hw_sum₀⟩ := hdecomp s₀ (Pi.single j 1) hs₀
    let s : Finset ℂ := s₀.filter (fun μ ↦ w μ ≠ 0)
    have hw_sum : ∑ μ ∈ s, w μ = Pi.single j (1 : ℂ) :=
      (Finset.sum_filter_of_ne fun _ _ h ↦ h).trans hw_sum₀
    have hμ_slit : ∀ μ ∈ s, μ ∈ Complex.slitPlane := by
      intro μ hμ
      have hne : w μ ≠ 0 := (Finset.mem_filter.mp hμ).2
      exact hA μ (LieAlgebra.hasEigenvalue_of_hasEigenvalue_jcSemisimple
        (Module.End.hasEigenvalue_iff.mpr
          ((Submodule.ne_bot_iff _).mpr ⟨w μ, hw_eig μ, hne⟩)))
    refine (integrableOn_finset_sum s
      (f := fun μ lam ↦ ∑ k ∈ Finset.range d,
        (((-1 : ℂ) ^ k * μ * ((N ^ k) (w μ) i)) * scalarResolventPow α k μ lam +
        ((-1 : ℂ) ^ k * ((N ^ (k + 1)) (w μ) i)) * scalarResolventPow α k μ lam))
      fun μ hμ ↦
      integrableOn_finset_sum (Finset.range d) fun k _ ↦
        ((integrableOn_scalarResolventPow hα₀ hα₁ (hμ_slit μ hμ) k).const_mul _).add
          ((integrableOn_scalarResolventPow hα₀ hα₁ (hμ_slit μ hμ) k).const_mul _)).congr_fun ?_
      measurableSet_Ioi
    intro lam hlam
    have hlam_pos : 0 < lam := hlam
    have hej : (A * ((lam : ℂ) • (1 : Matrix m m ℂ) + A)⁻¹) i j =
        (f ((Matrix.toLinAlgEquiv' ((lam : ℂ) • (1 : Matrix m m ℂ) + A)⁻¹ :
          Module.End ℂ (m → ℂ)) (Pi.single j 1))) i := by
      have hcol : ((A * ((lam : ℂ) • (1 : Matrix m m ℂ) + A)⁻¹) *ᵥ Pi.single j 1) i =
          (A * ((lam : ℂ) • (1 : Matrix m m ℂ) + A)⁻¹) i j := by
        simp [Matrix.mulVec_single]
      rw [← hcol, ← Matrix.mulVec_mulVec]
      rfl
    dsimp only
    rw [Matrix.smul_apply, smul_eq_mul, hej, ← hw_sum, map_sum, map_sum,
      Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    rw [resolvent_apply_of_mem_eigenspace hA hlam_pos.le (hμ_slit μ hμ) (hw_eig μ) hd,
      map_sum, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfNk : f ((N ^ k) (w μ)) = μ • (N ^ k) (w μ) + (N ^ (k + 1)) (w μ) := by
      rw [← hf_decomp]
      have hSNk : S ((N ^ k) (w μ)) = μ • (N ^ k) (w μ) := by
        have hcomm : S * N ^ k = N ^ k * S := (hNS_comm.pow_left k).symm.eq
        calc S ((N ^ k) (w μ)) = (S * N ^ k) (w μ) := rfl
          _ = (N ^ k * S) (w μ) := by rw [hcomm]
          _ = (N ^ k) (S (w μ)) := rfl
          _ = (N ^ k) (μ • w μ) := by rw [Module.End.mem_eigenspace_iff.mp (hw_eig μ)]
          _ = μ • (N ^ k) (w μ) := map_smul _ _ _
      have hN_step : N ((N ^ k) (w μ)) = (N ^ (k + 1)) (w μ) := by
        change (N * N ^ k) (w μ) = _
        rw [← pow_succ']
      change N ((N ^ k) (w μ)) + S ((N ^ k) (w μ)) = _
      rw [hSNk, hN_step, add_comm]
    change _ = ((lam ^ (α - 1) : ℝ) : ℂ) *
        (f (((-1 : ℂ) ^ k * ((lam : ℂ) + μ)⁻¹ ^ (k + 1)) • (N ^ k) (w μ))) i
    rw [map_smul, hfNk, Pi.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    dsimp only [scalarResolventPow]
    ring
  refine (integrableOn_finset_sum Finset.univ fun i _ ↦
    integrableOn_finset_sum Finset.univ fun j _ ↦
      (hentry_int i j).smul_const (Matrix.single i j (1 : ℂ))).congr_fun ?_ measurableSet_Ioi
  intro lam _
  set M : Matrix m m ℂ :=
    ((lam ^ (α - 1) : ℝ) : ℂ) • (A * ((lam : ℂ) • (1 : Matrix m m ℂ) + A)⁻¹)
  ext a b'
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b']
  · simp
  · intro j _ hj; simp [hj]
  · intro hb'; exact absurd (Finset.mem_univ b') hb'
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [hi]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- **Balakrishnan's integral formula** (Proposition 2.2(i), `\eqref{fracpos}` of
`arXiv:2107.04149`): for `0 < α < 1` and `A : Matrix m m ℂ` with no eigenvalues on `(-∞, 0]`,
`A ^ α = (sin(απ) / π) • ∫ λ in Ioi 0, λ ^ (α - 1) • A * (λ I + A)⁻¹`. -/
theorem balakrishnan_integral_formula {A : Matrix m m ℂ} (hA : HasNoNonposRealEigenvalues A)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    complexMatrixRpow A α =
      ((Real.sin (α * Real.pi) / Real.pi : ℝ) : ℂ) •
        ∫ lam in Set.Ioi (0 : ℝ),
          ((lam ^ (α - 1) : ℝ) : ℂ) • (A * ((lam : ℂ) • (1 : Matrix m m ℂ) + A)⁻¹) := by
  classical
  have : IsScalarTower ℚ ℂ (m → ℂ) :=
    ⟨fun q c v ↦ funext fun i ↦ by simp [Rat.smul_def, mul_assoc]⟩
  have : IsScalarTower ℚ (Module.End ℂ (m → ℂ)) (Module.End ℂ (m → ℂ)) :=
    ⟨fun q f g ↦ LinearMap.ext fun v ↦ by simp⟩
  set f : Module.End ℂ (m → ℂ) := Matrix.toLinAlgEquiv' A
  set S : Module.End ℂ (m → ℂ) := LieAlgebra.jcSemisimple f
  set N : Module.End ℂ (m → ℂ) := LieAlgebra.jcNilpotent f
  have hS_ss : S.IsSemisimple := LieAlgebra.jcSemisimple_isSemisimple f
  have hNS_comm : Commute N S := LieAlgebra.jcNilpotent_commute_jcSemisimple f
  have hf_decomp : N + S = f := LieAlgebra.jcNilpotent_add_jcSemisimple f
  obtain ⟨d, hd⟩ := LieAlgebra.jcNilpotent_isNilpotent f
  have hsin_pos : 0 < Real.sin (α * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hfactor : ((Real.sin (α * Real.pi) / Real.pi : ℝ) : ℂ) *
      ((Real.pi / Real.sin (α * Real.pi) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]
    have hreal_prod :
        (Real.sin (α * Real.pi) / Real.pi) * (Real.pi / Real.sin (α * Real.pi)) = 1 := by
      field_simp [Real.pi_ne_zero, hsin_pos.ne']
    rw [hreal_prod, Complex.ofReal_one]
  have hint_mat : IntegrableOn
      (fun lam : ℝ ↦ ((lam ^ (α - 1) : ℝ) : ℂ) • (A * ((lam : ℂ) • (1 : Matrix m m ℂ) + A)⁻¹))
      (Set.Ioi (0 : ℝ)) :=
    integrableOn_balakrishnan_integrand hA hα₀ hα₁
  apply Matrix.toLinAlgEquiv'.injective
  apply LinearMap.ext
  intro v
  have hle : (⨆ μ : ℂ, S.eigenspace μ) ≤
      LinearMap.eqLocus
        (Matrix.toLinAlgEquiv' (complexMatrixRpow A α) : Module.End ℂ (m → ℂ))
        (Matrix.toLinAlgEquiv'
          (((Real.sin (α * Real.pi) / Real.pi : ℝ) : ℂ) •
            ∫ lam in Set.Ioi (0 : ℝ),
              ((lam ^ (α - 1) : ℝ) : ℂ) • (A * ((lam : ℂ) • (1 : Matrix m m ℂ) + A)⁻¹)) :
          Module.End ℂ (m → ℂ)) := by
    refine iSup_le fun μ w hw ↦ ?_
    rw [LinearMap.mem_eqLocus]
    by_cases hw0 : w = 0
    · simp [hw0]
    have hμ_S : S.HasEigenvalue μ :=
      Module.End.hasEigenvalue_iff.mpr ((Submodule.ne_bot_iff _).mpr ⟨w, hw, hw0⟩)
    have hμ_slit : μ ∈ Complex.slitPlane :=
      hA μ (LieAlgebra.hasEigenvalue_of_hasEigenvalue_jcSemisimple hμ_S)
    have hμ_ne : μ ≠ 0 := Complex.slitPlane_ne_zero hμ_slit
    have hf_unit : IsUnit f := Matrix.isUnit_toLin'_iff.mpr hA.isUnit
    have hS_unit : IsUnit S := (LieAlgebra.isUnit_iff_isUnit_jcSemisimple f).mp hf_unit
    have hSNk : ∀ k : ℕ, (N ^ k) w ∈ S.eigenspace μ := by
      intro k
      rw [Module.End.mem_eigenspace_iff]
      have hcomm : S * N ^ k = N ^ k * S := (hNS_comm.pow_left k).symm.eq
      calc S ((N ^ k) w) = (S * N ^ k) w := rfl
        _ = (N ^ k * S) w := by rw [hcomm]
        _ = (N ^ k) (S w) := rfl
        _ = (N ^ k) (μ • w) := by rw [Module.End.mem_eigenspace_iff.mp hw]
        _ = μ • (N ^ k) w := map_smul _ _ _
    set L_S := LieAlgebra.semisimpleFunctionalCalc S Complex.log
    set U := Ring.inverse S * N
    set L_N := IsNilpotent.log (1 + U)
    have hcomm_inv : Commute (Ring.inverse S) N := by
      obtain ⟨u, hu⟩ := hS_unit
      rw [← hu, Ring.inverse_unit]
      have hSu : Commute (u : Module.End ℂ (m → ℂ)) N := by rw [hu]; exact hNS_comm.symm
      exact hSu.units_inv_left
    have hU_comm_S : Commute S U := by
      obtain ⟨u, hu⟩ := hS_unit
      have h1 : Commute (u : Module.End ℂ (m → ℂ)) (u⁻¹ : (Module.End ℂ (m → ℂ))ˣ).val := by
        simp [Commute, SemiconjBy]
      have h2 : Commute (u : Module.End ℂ (m → ℂ)) N := by rw [hu]; exact hNS_comm.symm
      simpa only [U, ← hu, Ring.inverse_unit] using h1.mul_right h2
    have hLS_comm_LN : Commute L_S L_N := by
      have hS_comm_LN : Commute S L_N := by
        rw [show L_N = IsNilpotent.log (1 + U) from rfl, IsNilpotent.log_def]
        apply Commute.sum_right
        intro i _
        rw [add_sub_cancel_left]
        exact (hU_comm_S.pow_right i).smul_right (((-1 : ℚ) ^ (i + 1)) / (i : ℚ))
      exact LieAlgebra.semisimpleFunctionalCalc_commute_of_commute Complex.log hS_comm_LN
    have hUd : LinearMap.toMatrixAlgEquiv' U ^ d = 0 := by
      have hUd_end : U ^ d = 0 := by
        rw [show U = Ring.inverse S * N from rfl, hcomm_inv.mul_pow, hd, mul_zero]
      apply Matrix.toLinAlgEquiv'.injective
      rw [map_pow, map_zero, Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
      exact hUd_end
    have hLHS_w : (Matrix.toLinAlgEquiv' (complexMatrixRpow A α) : Module.End ℂ (m → ℂ)) w =
        ∑ k ∈ Finset.range d,
          (complexBinom (α : ℂ) k *
            Complex.exp (((α - k : ℝ) : ℂ) * Complex.log μ)) • (N ^ k) w := by
      rw [complexMatrixRpow_def, LieAlgebra.principalMatrixLog_def,
        LieAlgebra.principalEndLog_of_isUnit hf_unit, map_add, smul_add]
      set M_S := (α : ℂ) • LinearMap.toMatrixAlgEquiv' L_S
      set M_N := (α : ℂ) • LinearMap.toMatrixAlgEquiv' L_N
      have hcomm_M : Commute M_S M_N := by
        have h1 : Commute (LinearMap.toMatrixAlgEquiv' L_S) (LinearMap.toMatrixAlgEquiv' L_N) :=
          hLS_comm_LN.map LinearMap.toMatrixAlgEquiv'.toRingHom
        exact (h1.smul_left (α : ℂ)).smul_right (α : ℂ)
      rw [Matrix.exp_add_of_commute M_S M_N hcomm_M, map_mul]
      change (Matrix.toLinAlgEquiv' (NormedSpace.exp M_S) : Module.End ℂ (m → ℂ))
        ((Matrix.toLinAlgEquiv' (NormedSpace.exp M_N) : Module.End ℂ (m → ℂ)) w) = _
      have hMN_eq : M_N = (α : ℂ) • IsNilpotent.log (1 + LinearMap.toMatrixAlgEquiv' U) := by
        dsimp only [M_N, L_N]
        congr 1
        have h1U_mat : IsNilpotent ((1 + LinearMap.toMatrixAlgEquiv' U) - 1) := by
          rw [add_sub_cancel_left]; exact ⟨d, hUd⟩
        have hmap : Matrix.toLinAlgEquiv' (IsNilpotent.log (1 + LinearMap.toMatrixAlgEquiv' U)) =
            IsNilpotent.log (Matrix.toLinAlgEquiv' (1 + LinearMap.toMatrixAlgEquiv' U)) :=
          IsNilpotent.map_log h1U_mat Matrix.toLinAlgEquiv'.toRingHom
        apply Matrix.toLinAlgEquiv'.injective
        rw [Matrix.toLinAlgEquiv'_toMatrixAlgEquiv', hmap, map_add, map_one,
          Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
      rw [hMN_eq, exp_smul_nilpotentLog_one_add hUd α, map_sum, LinearMap.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, LinearMap.smul_apply, map_pow, Matrix.toLinAlgEquiv'_toMatrixAlgEquiv',
        map_smul]
      have hUk : (U ^ k) w = (μ⁻¹ ^ k) • (N ^ k) w := by
        have hinvS : ∀ y ∈ S.eigenspace μ, (Ring.inverse S) y = μ⁻¹ • y := by
          intro y hy
          obtain ⟨u, hu⟩ := hS_unit
          rw [← hu, Ring.inverse_unit]
          have huy : (u : Module.End ℂ (m → ℂ)) y = μ • y := by
            rw [hu]; exact Module.End.mem_eigenspace_iff.mp hy
          have h1 : (u⁻¹ : (Module.End ℂ (m → ℂ))ˣ).val ((u : Module.End ℂ (m → ℂ)) y) = y := by
            change ((u⁻¹ * u : (Module.End ℂ (m → ℂ))ˣ) : Module.End ℂ (m → ℂ)) y = y
            rw [inv_mul_cancel, Units.val_one, one_apply_eq_self]
          have h2 : μ • (u⁻¹ : (Module.End ℂ (m → ℂ))ˣ).val y = y := by
            rw [← map_smul, ← huy, h1]
          calc (u⁻¹ : (Module.End ℂ (m → ℂ))ˣ).val y
              = μ⁻¹ • (μ • (u⁻¹ : (Module.End ℂ (m → ℂ))ˣ).val y) := by
                  rw [smul_smul, inv_mul_cancel₀ hμ_ne, one_smul]
            _ = μ⁻¹ • y := by rw [h2]
        rw [show U = Ring.inverse S * N from rfl, hcomm_inv.mul_pow]
        change (Ring.inverse S ^ k) ((N ^ k) w) = _
        have hpow_inv : ∀ r : ℕ, (Ring.inverse S ^ r) ((N ^ k) w) = (μ⁻¹ ^ r) • (N ^ k) w := by
          intro r
          induction r with
          | zero => simp
          | succ r ihr =>
              rw [pow_succ']
              change (Ring.inverse S) ((Ring.inverse S ^ r) ((N ^ k) w)) = _
              rw [ihr, map_smul, hinvS _ (hSNk k), smul_smul, mul_comm, pow_succ']
        exact hpow_inv k
      rw [hUk, map_smul]
      have hMS_apply : ∀ y ∈ S.eigenspace μ,
          (Matrix.toLinAlgEquiv' (NormedSpace.exp M_S) : Module.End ℂ (m → ℂ)) y =
            Complex.exp ((α : ℂ) * Complex.log μ) • y := by
        intro y hy
        have hy_MS : M_S *ᵥ y = ((α : ℂ) * Complex.log μ) • y := by
          change (Matrix.toLinAlgEquiv' M_S : Module.End ℂ (m → ℂ)) y = _
          dsimp only [M_S]
          rw [map_smul, Matrix.toLinAlgEquiv'_toMatrixAlgEquiv', LinearMap.smul_apply,
            LieAlgebra.semisimpleFunctionalCalc_apply_of_mem_eigenspace S Complex.log hy, smul_smul]
        have hsum : HasSum (fun r : ℕ ↦ (r.factorial : ℂ)⁻¹ • (M_S ^ r)) (NormedSpace.exp M_S) :=
          NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) M_S
        have hpow : ∀ r : ℕ, (M_S ^ r) *ᵥ y = ((α : ℂ) * Complex.log μ) ^ r • y := by
          intro r
          induction r with
          | zero => simp
          | succ r ihr =>
              rw [pow_succ', ← Matrix.mulVec_mulVec, ihr, Matrix.mulVec_smul, hy_MS, smul_smul,
                mul_comm, pow_succ']
        let L : Matrix m m ℂ →ₗ[ℂ] (m → ℂ) :=
          { toFun := fun M ↦ M *ᵥ y
            map_add' := fun M N ↦ Matrix.add_mulVec M N y
            map_smul' := fun c M ↦ Matrix.smul_mulVec c M y }
        have hLcont : Continuous L := by
          change Continuous (fun M : Matrix m m ℂ ↦ M *ᵥ y)
          refine continuous_pi fun i ↦ ?_
          change Continuous (fun M : Matrix m m ℂ ↦ ∑ j : m, M i j * y j)
          fun_prop
        have hLsum : HasSum (fun r : ℕ ↦ ((r.factorial : ℂ)⁻¹ * ((α : ℂ) * Complex.log μ) ^ r) • y)
            ((NormedSpace.exp M_S) *ᵥ y) := by
          refine (hsum.map L.toAddMonoidHom hLcont).congr_fun fun r ↦ ?_
          change ((r.factorial : ℂ)⁻¹ * ((α : ℂ) * Complex.log μ) ^ r) • y =
            ((r.factorial : ℂ)⁻¹ • (M_S ^ r)) *ᵥ y
          rw [Matrix.smul_mulVec, hpow r, smul_smul]
        have hexp_c : HasSum (fun r : ℕ ↦ (r.factorial : ℂ)⁻¹ * ((α : ℂ) * Complex.log μ) ^ r)
            (Complex.exp ((α : ℂ) * Complex.log μ)) := by
          have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((α : ℂ) * Complex.log μ)
          rw [← Complex.exp_eq_exp_ℂ] at h
          simpa [smul_eq_mul] using h
        exact hLsum.unique (hexp_c.smul_const y)
      rw [hMS_apply _ (hSNk k), smul_smul, smul_smul]
      congr 1
      have hsplit : ((α : ℂ) * Complex.log μ) =
          ((α - k : ℝ) : ℂ) * Complex.log μ + (k : ℂ) * Complex.log μ := by
        push_cast; ring
      rw [hsplit, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_log hμ_ne]
      calc complexBinom (α : ℂ) k * μ⁻¹ ^ k *
              (Complex.exp (((α - k : ℝ) : ℂ) * Complex.log μ) * μ ^ k) =
            complexBinom (α : ℂ) k * Complex.exp (((α - k : ℝ) : ℂ) * Complex.log μ) *
              (μ⁻¹ * μ) ^ k := by rw [mul_pow]; ring
        _ = complexBinom (α : ℂ) k * Complex.exp (((α - k : ℝ) : ℂ) * Complex.log μ) := by
              rw [inv_mul_cancel₀ hμ_ne, one_pow, mul_one]
    let evalW : Matrix m m ℂ →L[ℂ] (m → ℂ) :=
      { toFun := fun M ↦ M *ᵥ w
        map_add' := fun M N ↦ Matrix.add_mulVec M N w
        map_smul' := fun c M ↦ Matrix.smul_mulVec c M w
        cont := continuous_pi fun i ↦ by
          change Continuous (fun M : Matrix m m ℂ ↦ ∑ j : m, M i j * w j)
          fun_prop }
    have hRHS_w : (Matrix.toLinAlgEquiv'
        (((Real.sin (α * Real.pi) / Real.pi : ℝ) : ℂ) •
          ∫ lam in Set.Ioi (0 : ℝ),
            ((lam ^ (α - 1) : ℝ) : ℂ) • (A * ((lam : ℂ) • (1 : Matrix m m ℂ) + A)⁻¹)) :
        Module.End ℂ (m → ℂ)) w =
        ((Real.sin (α * Real.pi) / Real.pi : ℝ) : ℂ) •
          ∫ lam in Set.Ioi (0 : ℝ),
            evalW (((lam ^ (α - 1) : ℝ) : ℂ) • (A * ((lam : ℂ) • (1 : Matrix m m ℂ) + A)⁻¹)) := by
      change (((Real.sin (α * Real.pi) / Real.pi : ℝ) : ℂ) •
        ∫ lam in Set.Ioi (0 : ℝ),
          ((lam ^ (α - 1) : ℝ) : ℂ) • (A * ((lam : ℂ) • (1 : Matrix m m ℂ) + A)⁻¹)) *ᵥ w = _
      rw [Matrix.smul_mulVec]
      exact congrArg (((Real.sin (α * Real.pi) / Real.pi : ℝ) : ℂ) • ·)
        (evalW.integral_comp_comm hint_mat).symm
    have hintegrand_w : EqOn
        (fun lam : ℝ ↦
          evalW (((lam ^ (α - 1) : ℝ) : ℂ) • (A * ((lam : ℂ) • (1 : Matrix m m ℂ) + A)⁻¹)))
        (fun lam : ℝ ↦
          ∑ k ∈ Finset.range d,
            (((-1 : ℂ) ^ k * μ * scalarResolventPow α k μ lam) • (N ^ k) w +
            ((-1 : ℂ) ^ k * scalarResolventPow α k μ lam) • (N ^ (k + 1)) w))
        (Set.Ioi (0 : ℝ)) := by
      intro lam hlam
      have hlam_pos : 0 < lam := hlam
      change (((lam ^ (α - 1) : ℝ) : ℂ) • (A * ((lam : ℂ) • (1 : Matrix m m ℂ) + A)⁻¹)) *ᵥ w = _
      rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
      change ((lam ^ (α - 1) : ℝ) : ℂ) •
        (f ((Matrix.toLinAlgEquiv' ((lam : ℂ) • (1 : Matrix m m ℂ) + A)⁻¹ :
          Module.End ℂ (m → ℂ)) w)) = _
      rw [resolvent_apply_of_mem_eigenspace hA hlam_pos.le hμ_slit hw hd, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change ((lam ^ (α - 1) : ℝ) : ℂ) •
        (f (((-1 : ℂ) ^ k * ((lam : ℂ) + μ)⁻¹ ^ (k + 1)) • (N ^ k) w)) = _
      have hfNk : f ((N ^ k) w) = μ • (N ^ k) w + (N ^ (k + 1)) w := by
        rw [← hf_decomp]
        have hN_step : N ((N ^ k) w) = (N ^ (k + 1)) w := by
          change (N * N ^ k) w = _
          rw [← pow_succ']
        change N ((N ^ k) w) + S ((N ^ k) w) = _
        rw [Module.End.mem_eigenspace_iff.mp (hSNk k), hN_step, add_comm]
      simp only [map_smul, hfNk, smul_add, smul_smul, scalarResolventPow]
      congr 2 <;> ring
    rw [hLHS_w, hRHS_w, setIntegral_congr_fun measurableSet_Ioi hintegrand_w]
    rw [setIntegral_finset_sum (Finset.range d)
      (f := fun k lam ↦
        ((-1 : ℂ) ^ k * μ * scalarResolventPow α k μ lam) • (N ^ k) w +
        ((-1 : ℂ) ^ k * scalarResolventPow α k μ lam) • (N ^ (k + 1)) w)
      (fun k _ ↦
        (((integrableOn_scalarResolventPow hα₀ hα₁ hμ_slit k).const_mul _).smul_const
          ((N ^ k) w)).add
          (((integrableOn_scalarResolventPow hα₀ hα₁ hμ_slit k).const_mul _).smul_const
            ((N ^ (k + 1)) w))),
      Finset.smul_sum]
    have hterm_int : ∀ k ∈ Finset.range d,
        ((Real.sin (α * Real.pi) / Real.pi : ℝ) : ℂ) •
          ∫ lam in Set.Ioi (0 : ℝ),
            (((-1 : ℂ) ^ k * μ * scalarResolventPow α k μ lam) • (N ^ k) w +
             ((-1 : ℂ) ^ k * scalarResolventPow α k μ lam) • (N ^ (k + 1)) w) =
          (complexBinom ((α - 1 : ℝ) : ℂ) k *
            Complex.exp (((α - k : ℝ) : ℂ) * Complex.log μ)) • (N ^ k) w +
          (complexBinom ((α - 1 : ℝ) : ℂ) k *
            Complex.exp (((α - 1 - k : ℝ) : ℂ) * Complex.log μ)) • (N ^ (k + 1)) w := by
      intro k _
      rw [integral_add
        (((integrableOn_scalarResolventPow hα₀ hα₁ hμ_slit k).const_mul _).smul_const ((N ^ k) w))
        (((integrableOn_scalarResolventPow hα₀ hα₁ hμ_slit k).const_mul _).smul_const
          ((N ^ (k + 1)) w)),
        integral_smul_const, integral_smul_const, integral_const_mul, integral_const_mul,
        smul_add, smul_smul, smul_smul]
      have hJ := scalarMellinResolvent_eq hα₀ hα₁ hμ_slit k
      change (((Real.sin (α * Real.pi) / Real.pi : ℝ) : ℂ) *
          ((-1 : ℂ) ^ k * μ * scalarMellinResolvent α k μ)) • (N ^ k) w +
        (((Real.sin (α * Real.pi) / Real.pi : ℝ) : ℂ) *
          ((-1 : ℂ) ^ k * scalarMellinResolvent α k μ)) • (N ^ (k + 1)) w = _
      have hsc1 : ((Real.sin (α * Real.pi) / Real.pi : ℝ) : ℂ) *
          ((-1 : ℂ) ^ k * μ * scalarMellinResolvent α k μ) =
          complexBinom ((α - 1 : ℝ) : ℂ) k *
            Complex.exp (((α - k : ℝ) : ℂ) * Complex.log μ) := by
        calc ((Real.sin (α * Real.pi) / Real.pi : ℝ) : ℂ) *
              ((-1 : ℂ) ^ k * μ * scalarMellinResolvent α k μ) =
            μ * (((Real.sin (α * Real.pi) / Real.pi : ℝ) : ℂ) *
              (((-1 : ℂ) ^ k) * scalarMellinResolvent α k μ)) := by ring
          _ = μ * (((Real.sin (α * Real.pi) / Real.pi : ℝ) : ℂ) *
              (((Real.pi / Real.sin (α * Real.pi) : ℝ) : ℂ) * complexBinom ((α - 1 : ℝ) : ℂ) k *
                Complex.exp (((α - 1 - k : ℝ) : ℂ) * Complex.log μ))) := by rw [hJ]
          _ = complexBinom ((α - 1 : ℝ) : ℂ) k *
              (Complex.exp (((α - 1 - k : ℝ) : ℂ) * Complex.log μ) * μ) := by
            rw [← mul_assoc ((Real.sin (α * Real.pi) / Real.pi : ℝ) : ℂ),
              ← mul_assoc ((Real.sin (α * Real.pi) / Real.pi : ℝ) : ℂ), hfactor, one_mul]
            ring
          _ = complexBinom ((α - 1 : ℝ) : ℂ) k *
              Complex.exp (((α - k : ℝ) : ℂ) * Complex.log μ) := by
            congr 1
            have hsplit : ((α - k : ℝ) : ℂ) * Complex.log μ =
                ((α - 1 - k : ℝ) : ℂ) * Complex.log μ + Complex.log μ := by
              push_cast; ring
            rw [hsplit, Complex.exp_add, Complex.exp_log hμ_ne]
      have hsc2 : ((Real.sin (α * Real.pi) / Real.pi : ℝ) : ℂ) *
          ((-1 : ℂ) ^ k * scalarMellinResolvent α k μ) =
          complexBinom ((α - 1 : ℝ) : ℂ) k *
            Complex.exp (((α - 1 - k : ℝ) : ℂ) * Complex.log μ) := by
        rw [hJ, ← mul_assoc, ← mul_assoc, hfactor, one_mul]
      rw [hsc1, hsc2]
    rw [Finset.sum_congr rfl hterm_int]
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · have hNd : N ^ 0 = 0 := hd
      rw [pow_zero] at hNd
      exact absurd (by simpa using LinearMap.congr_fun hNd w) hw0
    · obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
      rw [Finset.sum_add_distrib]
      have hsplit1 := Finset.sum_range_succ'
        (fun k ↦ (complexBinom ((α - 1 : ℝ) : ℂ) k *
          Complex.exp (((α - k : ℝ) : ℂ) * Complex.log μ)) • (N ^ k) w) d'
      have hsplit2 := Finset.sum_range_succ
        (fun k ↦ (complexBinom ((α - 1 : ℝ) : ℂ) k *
          Complex.exp (((α - 1 - k : ℝ) : ℂ) * Complex.log μ)) • (N ^ (k + 1)) w) d'
      rw [hsplit1, hsplit2]
      have hNd : N ^ (d' + 1) = 0 := hd
      have hlast : (complexBinom ((α - 1 : ℝ) : ℂ) d' *
          Complex.exp (((α - 1 - d' : ℝ) : ℂ) * Complex.log μ)) • (N ^ (d' + 1)) w = 0 := by
        rw [hNd]; simp
      rw [hlast, add_zero, add_assoc,
        add_comm ((complexBinom ((α - 1 : ℝ) : ℂ) 0 *
          Complex.exp (((α - (0 : ℕ) : ℝ) : ℂ) * Complex.log μ)) • (N ^ 0) w),
        ← add_assoc, ← Finset.sum_add_distrib,
        Finset.sum_range_succ' (fun k ↦ (complexBinom (α : ℂ) k *
          Complex.exp (((α - k : ℝ) : ℂ) * Complex.log μ)) • (N ^ k) w) d']
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcast : ((α - 1 - (k : ℝ) : ℝ) : ℂ) = ((α - ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, ← add_smul, ← add_mul]
      congr 2
      have hcb := (complexBinom_pascal (α : ℂ) k).symm
      push_cast
      exact hcb
  rw [hS_ss.iSup_eigenspace_eq_top, top_le_iff] at hle
  have hv : v ∈ LinearMap.eqLocus
      (Matrix.toLinAlgEquiv' (complexMatrixRpow A α) : Module.End ℂ (m → ℂ))
      (Matrix.toLinAlgEquiv'
        (((Real.sin (α * Real.pi) / Real.pi : ℝ) : ℂ) •
          ∫ lam in Set.Ioi (0 : ℝ),
            ((lam ^ (α - 1) : ℝ) : ℂ) • (A * ((lam : ℂ) • (1 : Matrix m m ℂ) + A)⁻¹)) :
        Module.End ℂ (m → ℂ)) := hle ▸ trivial
  exact hv

/-- Entrywise form of Balakrishnan's integral formula (`\eqref{fracpos}` of `arXiv:2107.04149`). -/
theorem balakrishnan_integral_entry {A : Matrix m m ℂ} (hA : HasNoNonposRealEigenvalues A)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (i j : m) :
    complexMatrixRpow A α i j =
      ((Real.sin (α * Real.pi) / Real.pi : ℝ) : ℂ) *
        ∫ lam in Set.Ioi (0 : ℝ),
          ((lam ^ (α - 1) : ℝ) : ℂ) * (A * ((lam : ℂ) • (1 : Matrix m m ℂ) + A)⁻¹) i j := by
  rw [balakrishnan_integral_formula hA hα₀ hα₁, Matrix.smul_apply, smul_eq_mul]
  congr 1
  let proj : Matrix m m ℂ →L[ℂ] ℂ :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (continuous_apply j).comp (continuous_apply i) }
  change proj (∫ lam in Set.Ioi (0 : ℝ),
    ((lam ^ (α - 1) : ℝ) : ℂ) • (A * ((lam : ℂ) • (1 : Matrix m m ℂ) + A)⁻¹)) = _
  rw [← proj.integral_comp_comm (integrableOn_balakrishnan_integrand hA hα₀ hα₁)]
  rfl

end BalakrishnanIntegral

end Papers.arxiv_2107_04149
