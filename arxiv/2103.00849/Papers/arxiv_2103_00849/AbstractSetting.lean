module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomáš Gergelits, Bjørn Fredrik Nielsen,
   Zdeněk Strakoš, "Numerical approximation of the spectrum of self-adjoint continuously
   invertible operators", arXiv:2103.00849, https://arxiv.org/abs/2103.00849. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

/-!
# Abstract Hilbert Space Setting and Kato--Chatelin Spectral Approximation

This module formalizes Section 4 (up to Theorem 4.1), the abstract Rayleigh quotient spectral
enclosure from Section 3, and Appendix A of Tomáš Gergelits, Bjørn Fredrik Nielsen, and
Zdeněk Strakoš, *"Numerical approximation of the spectrum of self-adjoint continuously
invertible operators"* (`arXiv:2103.00849v1`).

All results are proved under standard Lean axioms.

## Main Definitions and Results

* `IsDualitySelfAdjoint`: self-adjointness of a bounded operator `A : V →L[ℝ] StrongDual ℝ V`
  with respect to the duality pairing, and equivalence to symmetry of `τ ∘ A`.
* `preconditionedOperator`: the preconditioned operator `B⁻¹ A : V →L[ℝ] V` defined via
  Lax--Milgram (`IsCoercive.solutionOfFunctional`), together with continuous invertibility
  (`preconditionedEquiv`, `isUnit_preconditionedOperator`) and `B`-self-adjointness.
* `EnergySpace`, `toEnergySpace`: the Hilbert space `V` equipped with the `B`-inner product
  `(u, v)_B = ⟨B u, v⟩`, norm equivalence with `‖·‖`, and spectral invariance under
  conjugation by `toEnergySpace`.
* `spectrum_subset_Icc_rayleighQuotient`, `iInf_rayleighQuotient_mem_spectrum`,
  `iSup_rayleighQuotient_mem_spectrum`, `spectrum_preconditionedOperator_subset_Icc`:
  Rayleigh quotient spectral interval enclosure and endpoint membership.
* `ConvergesPointwise`, `ConvergesUniformly`, `ConvergesStably`, and
  `convergesStably_shift_iff`: operator convergence modes and Appendix A equivalence.
* `kato_chatelin_spectrum_approximation`, `kato_chatelin_spectrum_approximation_ball`,
  `kato_chatelin_spectrum_approximation_of_dualitySelfAdjoint`: Theorem 4.1 / Theorem A.1
  on spectral approximation under pointwise convergence of self-adjoint operators.
-/

public section

namespace Papers.arxiv_2103_00849

open ContinuousLinearMap InnerProductSpace Filter Topology
open scoped InnerProductSpace NNReal ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-! ### Duality Self-Adjointness and Preconditioned Operators -/

/-- A continuous linear operator `A : V →L[ℝ] StrongDual ℝ V` into the topological dual is
self-adjoint with respect to the duality pairing if `⟨A u, v⟩ = ⟨A v, u⟩` for all `u, v ∈ V`. -/
def IsDualitySelfAdjoint (A : V →L[ℝ] StrongDual ℝ V) : Prop :=
  ∀ u v : V, A u v = A v u

omit [CompleteSpace V] in
@[simp]
theorem isDualitySelfAdjoint_iff (A : V →L[ℝ] StrongDual ℝ V) :
    IsDualitySelfAdjoint A ↔ ∀ u v : V, A u v = A v u := Iff.rfl

omit [CompleteSpace V] in
theorem isDualitySelfAdjoint_def (A : V →L[ℝ] StrongDual ℝ V) :
    IsDualitySelfAdjoint A = ∀ u v : V, A u v = A v u :=
  propext (isDualitySelfAdjoint_iff A)

variable (V) in
/-- The Riesz representation map `τ : StrongDual ℝ V ≃ₗᵢ[ℝ] V` satisfying `⟨f, v⟩ = ⟪τ f, v⟫_ℝ`. -/
noncomputable def rieszMap : StrongDual ℝ V ≃ₗᵢ[ℝ] V :=
  (InnerProductSpace.toDual ℝ V).symm

variable (V) in
theorem rieszMap_def :
    rieszMap V = (InnerProductSpace.toDual ℝ V).symm :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

@[simp]
theorem inner_rieszMap_apply (f : StrongDual ℝ V) (v : V) :
    ⟪rieszMap V f, v⟫_ℝ = f v :=
  InnerProductSpace.toDual_symm_apply

/-- Duality self-adjointness of `A : V →L[ℝ] StrongDual ℝ V` is equivalent to symmetry of the
Riesz-represented operator `τ ∘ A : V →L[ℝ] V`. -/
theorem isDualitySelfAdjoint_iff_isSymmetric (A : V →L[ℝ] StrongDual ℝ V) :
    IsDualitySelfAdjoint A ↔
      (((rieszMap V).toContinuousLinearEquiv.toContinuousLinearMap.comp A :
        V →L[ℝ] V) : V →ₗ[ℝ] V).IsSymmetric := by
  rw [isDualitySelfAdjoint_iff, LinearMap.IsSymmetric]
  constructor <;> intro h u v
  · simp only [coe_comp, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, Function.comp_apply,
      coe_coe, inner_rieszMap_apply]
    rw [real_inner_comm, inner_rieszMap_apply, h u v]
  · have huv := h u v
    simp only [coe_comp, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, Function.comp_apply,
      coe_coe, inner_rieszMap_apply] at huv
    rwa [real_inner_comm, inner_rieszMap_apply] at huv

/-- Duality self-adjointness of `A` is equivalent to self-adjointness of `τ ∘ A : V →L[ℝ] V`. -/
theorem isDualitySelfAdjoint_iff_isSelfAdjoint (A : V →L[ℝ] StrongDual ℝ V) :
    IsDualitySelfAdjoint A ↔
      IsSelfAdjoint ((rieszMap V).toContinuousLinearEquiv.toContinuousLinearMap.comp A) :=
  (isDualitySelfAdjoint_iff_isSymmetric A).trans
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.symm

/-- The preconditioned operator `Z = B⁻¹ A : V →L[ℝ] V` associated with a coercive operator
`B : V →L[ℝ] StrongDual ℝ V` and a bounded operator `A : V →L[ℝ] StrongDual ℝ V`. -/
@[expose]
noncomputable def preconditionedOperator {B : V →L[ℝ] StrongDual ℝ V} (hB : IsCoercive B)
    (A : V →L[ℝ] StrongDual ℝ V) : V →L[ℝ] V :=
  hB.solutionOfFunctional.comp A

theorem preconditionedOperator_def {B : V →L[ℝ] StrongDual ℝ V} (hB : IsCoercive B)
    (A : V →L[ℝ] StrongDual ℝ V) :
    preconditionedOperator hB A = hB.solutionOfFunctional.comp A :=
  ContinuousLinearMap.ext fun _ ↦ rfl

@[simp]
theorem preconditionedOperator_apply {B : V →L[ℝ] StrongDual ℝ V} (hB : IsCoercive B)
    (A : V →L[ℝ] StrongDual ℝ V) (u : V) :
    preconditionedOperator hB A u = hB.solutionOfFunctional (A u) := rfl

/-- The preconditioned operator `B⁻¹ A` satisfies `⟨B (B⁻¹ A u), v⟩ = ⟨A u, v⟩`. -/
theorem apply_preconditionedOperator {B : V →L[ℝ] StrongDual ℝ V} (hB : IsCoercive B)
    (A : V →L[ℝ] StrongDual ℝ V) (u v : V) :
    B (preconditionedOperator hB A u) v = A u v := by
  rw [preconditionedOperator_apply, hB.apply_solutionOfFunctional_eq]

/-- Uniqueness characterization of `preconditionedOperator hB A u`. -/
theorem eq_preconditionedOperator {B : V →L[ℝ] StrongDual ℝ V} (hB : IsCoercive B)
    (A : V →L[ℝ] StrongDual ℝ V) {u w : V} (hw : ∀ v : V, B w v = A u v) :
    w = preconditionedOperator hB A u :=
  hB.eq_solutionOfFunctional hw

/-- If `A` and `B` are duality self-adjoint, then `preconditionedOperator hB A` is `B`-symmetric. -/
theorem preconditionedOperator_symm_of_isDualitySelfAdjoint {B A : V →L[ℝ] StrongDual ℝ V}
    (hB : IsCoercive B) (hBsym : IsDualitySelfAdjoint B) (hAsym : IsDualitySelfAdjoint A)
    (u v : V) :
    B (preconditionedOperator hB A u) v = B u (preconditionedOperator hB A v) := by
  rw [apply_preconditionedOperator, hBsym u _, apply_preconditionedOperator, hAsym u v]

/-- Composition of `preconditionedOperator hA B` and `preconditionedOperator hB A` is the identity
when both `A` and `B` are coercive. -/
@[simp]
theorem preconditionedOperator_comp_self {B A : V →L[ℝ] StrongDual ℝ V}
    (hB : IsCoercive B) (hA : IsCoercive A) :
    (preconditionedOperator hA B).comp (preconditionedOperator hB A) =
      ContinuousLinearMap.id ℝ V := by
  ext u
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  exact (eq_preconditionedOperator hA B fun v ↦ by
    rw [apply_preconditionedOperator]).symm

/-- When both `B` and `A` are coercive, `preconditionedOperator hB A` is a continuous linear
equivalence `V ≃L[ℝ] V` with inverse `preconditionedOperator hA B`. -/
@[expose]
noncomputable def preconditionedEquiv {B A : V →L[ℝ] StrongDual ℝ V}
    (hB : IsCoercive B) (hA : IsCoercive A) : V ≃L[ℝ] V :=
  ContinuousLinearEquiv.equivOfInverse
    (preconditionedOperator hB A) (preconditionedOperator hA B)
    (fun _ ↦ (eq_preconditionedOperator hA B fun _ ↦ by rw [apply_preconditionedOperator]).symm)
    (fun _ ↦ (eq_preconditionedOperator hB A fun _ ↦ by rw [apply_preconditionedOperator]).symm)

@[simp]
theorem preconditionedEquiv_apply {B A : V →L[ℝ] StrongDual ℝ V}
    (hB : IsCoercive B) (hA : IsCoercive A) (u : V) :
    preconditionedEquiv hB hA u = preconditionedOperator hB A u := rfl

@[simp]
theorem preconditionedEquiv_symm_apply {B A : V →L[ℝ] StrongDual ℝ V}
    (hB : IsCoercive B) (hA : IsCoercive A) (u : V) :
    (preconditionedEquiv hB hA).symm u = preconditionedOperator hA B u := rfl

/-- When both `B` and `A` are coercive, `preconditionedOperator hB A` is a unit in `V →L[ℝ] V`. -/
theorem isUnit_preconditionedOperator {B A : V →L[ℝ] StrongDual ℝ V}
    (hB : IsCoercive B) (hA : IsCoercive A) :
    IsUnit (preconditionedOperator hB A) :=
  ⟨(preconditionedEquiv hB hA).toUnit, rfl⟩

/-! ### The Energy Inner Product Space `(V, (·, ·)_B)` -/

/-- The space `V` equipped with the energy inner product `(u, v)_B = ⟨B u, v⟩` induced by a
coercive duality-self-adjoint operator `B : V →L[ℝ] StrongDual ℝ V`. -/
structure EnergySpace (B : V →L[ℝ] StrongDual ℝ V) where
  /-- The underlying vector in `V`. -/
  ofEnergy : V

namespace EnergySpace

variable {B : V →L[ℝ] StrongDual ℝ V}

omit [CompleteSpace V] in
@[ext]
theorem ext {x y : EnergySpace B} (h : x.ofEnergy = y.ofEnergy) : x = y := by
  cases x; cases y; simp_all

@[reducible]
instance instAddCommGroup : AddCommGroup (EnergySpace B) where
  zero := ⟨0⟩
  add x y := ⟨x.ofEnergy + y.ofEnergy⟩
  neg x := ⟨-x.ofEnergy⟩
  sub x y := ⟨x.ofEnergy - y.ofEnergy⟩
  nsmul n x := ⟨n • x.ofEnergy⟩
  zsmul n x := ⟨n • x.ofEnergy⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _)

omit [CompleteSpace V] in
@[simp] theorem ofEnergy_zero : (0 : EnergySpace B).ofEnergy = 0 := rfl

omit [CompleteSpace V] in
@[simp] theorem ofEnergy_add (x y : EnergySpace B) :
    (x + y).ofEnergy = x.ofEnergy + y.ofEnergy := rfl

omit [CompleteSpace V] in
@[simp] theorem ofEnergy_neg (x : EnergySpace B) : (-x).ofEnergy = -x.ofEnergy := rfl

omit [CompleteSpace V] in
@[simp] theorem ofEnergy_sub (x y : EnergySpace B) :
    (x - y).ofEnergy = x.ofEnergy - y.ofEnergy := rfl

@[reducible]
instance instModule : Module ℝ (EnergySpace B) where
  smul r x := ⟨r • x.ofEnergy⟩
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)

omit [CompleteSpace V] in
@[simp] theorem ofEnergy_smul (r : ℝ) (x : EnergySpace B) :
    (r • x).ofEnergy = r • x.ofEnergy := rfl

instance instSubsingleton [Subsingleton V] : Subsingleton (EnergySpace B) :=
  ⟨fun _ _ ↦ ext (Subsingleton.elim _ _)⟩

instance instNontrivial [Nontrivial V] : Nontrivial (EnergySpace B) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  exact ⟨⟨x⟩, ⟨y⟩, fun h ↦ hxy (congrArg ofEnergy h)⟩

/-- The energy inner product on `EnergySpace B`: `(u, v)_B = ⟨B u, v⟩` when `B` is coercive
and duality self-adjoint, falling back to `⟪u, v⟫_ℝ` otherwise. -/
@[expose, reducible]
noncomputable def energyInner (B : V →L[ℝ] StrongDual ℝ V) (x y : EnergySpace B) : ℝ :=
  by
    classical
    exact if IsCoercive B ∧ IsDualitySelfAdjoint B then B x.ofEnergy y.ofEnergy
      else ⟪x.ofEnergy, y.ofEnergy⟫_ℝ

/-- `InnerProductSpace.Core` for `EnergySpace B`, using `(u, v)_B = ⟨B u, v⟩` whenever `B` is
coercive and duality self-adjoint. -/
@[reducible]
noncomputable instance instInnerProductSpaceCore : InnerProductSpace.Core ℝ (EnergySpace B) where
  inner := energyInner B
  conj_inner_symm x y := by
    dsimp [energyInner]; split_ifs with h
    · exact h.2 y.ofEnergy x.ofEnergy
    · exact real_inner_comm x.ofEnergy y.ofEnergy
  re_inner_nonneg x := by
    dsimp [energyInner]; split_ifs with h
    · exact h.1.apply_self_nonneg x.ofEnergy
    · exact real_inner_self_nonneg
  add_left x y z := by
    dsimp [energyInner]; split_ifs with h
    · simp [map_add]
    · exact inner_add_left _ _ _
  smul_left x y r := by
    dsimp [energyInner]; split_ifs with h
    · simp [map_smul]
    · exact real_inner_smul_left _ _ _
  definite x hx := by
    dsimp [energyInner] at hx
    apply EnergySpace.ext; change x.ofEnergy = 0
    split_ifs at hx with h
    · obtain ⟨C, hC, hcoer⟩ := h.1
      have h0 : C * ‖x.ofEnergy‖ * ‖x.ofEnergy‖ ≤ 0 := hx ▸ hcoer x.ofEnergy
      by_contra hne
      have hpos : 0 < ‖x.ofEnergy‖ := norm_pos_iff.mpr hne
      linarith [mul_pos (mul_pos hC hpos) hpos]
    · exact inner_self_eq_zero.mp hx

@[reducible]
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (EnergySpace B) :=
  instInnerProductSpaceCore.toNormedAddCommGroup

@[reducible]
noncomputable instance instInnerProductSpace : InnerProductSpace ℝ (EnergySpace B) :=
  InnerProductSpace.ofCore instInnerProductSpaceCore.toCore

omit [CompleteSpace V] in
theorem inner_apply (hB : IsCoercive B) (hBsym : IsDualitySelfAdjoint B) (x y : EnergySpace B) :
    ⟪x, y⟫_ℝ = B x.ofEnergy y.ofEnergy := by
  classical
  change energyInner B x y = B x.ofEnergy y.ofEnergy
  dsimp [energyInner]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hB, hBsym⟩ h

omit [CompleteSpace V] in
private theorem inner_apply_of_not (h : ¬(IsCoercive B ∧ IsDualitySelfAdjoint B))
    (x y : EnergySpace B) : ⟪x, y⟫_ℝ = ⟪x.ofEnergy, y.ofEnergy⟫_ℝ := by
  classical
  change energyInner B x y = ⟪x.ofEnergy, y.ofEnergy⟫_ℝ
  dsimp [energyInner]
  exact ite_eq_right_iff.mpr fun h' ↦ absurd h' h

omit [CompleteSpace V] in
theorem norm_eq_sqrt (hB : IsCoercive B) (hBsym : IsDualitySelfAdjoint B) (x : EnergySpace B) :
    ‖x‖ = Real.sqrt (B x.ofEnergy x.ofEnergy) := by
  rw [norm_eq_sqrt_real_inner, inner_apply hB hBsym]

omit [CompleteSpace V] in
theorem norm_sq_eq (hB : IsCoercive B) (hBsym : IsDualitySelfAdjoint B) (x : EnergySpace B) :
    ‖x‖ ^ 2 = B x.ofEnergy x.ofEnergy := by
  rw [← real_inner_self_eq_norm_sq, inner_apply hB hBsym]

omit [CompleteSpace V] in
/-- The energy norm `‖x‖_B = √⟨B x, x⟩` is bounded above by `√‖B‖ * ‖x‖`. -/
theorem norm_le_sqrt_norm_mul (hB : IsCoercive B) (hBsym : IsDualitySelfAdjoint B)
    (x : EnergySpace B) : ‖x‖ ≤ Real.sqrt ‖B‖ * ‖x.ofEnergy‖ := by
  rw [norm_eq_sqrt hB hBsym]
  have h1 : B x.ofEnergy x.ofEnergy ≤ ‖B‖ * ‖x.ofEnergy‖ ^ 2 := by
    calc B x.ofEnergy x.ofEnergy ≤ ‖B x.ofEnergy x.ofEnergy‖ := le_abs_self _
      _ ≤ ‖B x.ofEnergy‖ * ‖x.ofEnergy‖ :=
        ContinuousLinearMap.le_opNorm (B x.ofEnergy) x.ofEnergy
      _ ≤ (‖B‖ * ‖x.ofEnergy‖) * ‖x.ofEnergy‖ := by
        gcongr; exact ContinuousLinearMap.le_opNorm B x.ofEnergy
      _ = ‖B‖ * ‖x.ofEnergy‖ ^ 2 := by ring
  calc Real.sqrt (B x.ofEnergy x.ofEnergy)
      ≤ Real.sqrt (‖B‖ * ‖x.ofEnergy‖ ^ 2) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt ‖B‖ * Real.sqrt (‖x.ofEnergy‖ ^ 2) := Real.sqrt_mul (norm_nonneg B) _
    _ = Real.sqrt ‖B‖ * ‖x.ofEnergy‖ := by rw [Real.sqrt_sq (norm_nonneg _)]

omit [CompleteSpace V] in
/-- Coercivity gives a lower bound `√C * ‖x‖ ≤ ‖x‖_B` for the energy norm. -/
theorem exists_sqrt_mul_le_norm (hB : IsCoercive B) (hBsym : IsDualitySelfAdjoint B) :
    ∃ C > 0, ∀ x : EnergySpace B, Real.sqrt C * ‖x.ofEnergy‖ ≤ ‖x‖ := by
  have hB' := hB
  obtain ⟨C, hC, hcoer⟩ := hB
  refine ⟨C, hC, fun x ↦ ?_⟩
  calc Real.sqrt C * ‖x.ofEnergy‖
      = Real.sqrt C * Real.sqrt (‖x.ofEnergy‖ ^ 2) := by rw [Real.sqrt_sq (norm_nonneg _)]
    _ = Real.sqrt (C * ‖x.ofEnergy‖ ^ 2) := (Real.sqrt_mul hC.le _).symm
    _ ≤ Real.sqrt (B x.ofEnergy x.ofEnergy) :=
        Real.sqrt_le_sqrt (by simpa [sq, mul_assoc] using hcoer x.ofEnergy)
    _ = ‖x‖ := (norm_eq_sqrt hB' hBsym x).symm

end EnergySpace

/-- The linear equivalence between `V` and `EnergySpace B`. -/
@[expose]
def toEnergyLinearEquiv (B : V →L[ℝ] StrongDual ℝ V) : V ≃ₗ[ℝ] EnergySpace B where
  toFun u := ⟨u⟩
  invFun x := x.ofEnergy
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The canonical continuous linear equivalence `V ≃L[ℝ] EnergySpace B` witnessing the
equivalence between the ambient Hilbert norm `‖·‖` and the energy norm `‖·‖_B`. -/
@[expose]
noncomputable def toEnergySpace {B : V →L[ℝ] StrongDual ℝ V}
    (hB : IsCoercive B) (hBsym : IsDualitySelfAdjoint B) : V ≃L[ℝ] EnergySpace B :=
  ContinuousLinearEquiv.equivOfInverse
    ((toEnergyLinearEquiv B).toLinearMap.mkContinuous (Real.sqrt ‖B‖) fun u ↦
      EnergySpace.norm_le_sqrt_norm_mul hB hBsym ⟨u⟩)
    ((toEnergyLinearEquiv B).symm.toLinearMap.mkContinuous
      (Real.sqrt (EnergySpace.exists_sqrt_mul_le_norm hB hBsym).choose)⁻¹ fun x ↦ by
      have hC := (EnergySpace.exists_sqrt_mul_le_norm hB hBsym).choose_spec
      have hpos : 0 < Real.sqrt (EnergySpace.exists_sqrt_mul_le_norm hB hBsym).choose :=
        Real.sqrt_pos.mpr hC.1
      exact (le_inv_mul_iff₀ hpos).mpr (hC.2 x))
    (fun _ ↦ rfl) (fun _ ↦ EnergySpace.ext rfl)

omit [CompleteSpace V] in
theorem toEnergySpace_def {B : V →L[ℝ] StrongDual ℝ V}
    (hB : IsCoercive B) (hBsym : IsDualitySelfAdjoint B) (u : V) :
    toEnergySpace hB hBsym u = ⟨u⟩ :=
  EnergySpace.ext rfl

omit [CompleteSpace V] in
@[simp]
theorem ofEnergy_toEnergySpace {B : V →L[ℝ] StrongDual ℝ V}
    (hB : IsCoercive B) (hBsym : IsDualitySelfAdjoint B) (u : V) :
    (toEnergySpace hB hBsym u).ofEnergy = u := rfl

omit [CompleteSpace V] in
@[simp]
theorem toEnergySpace_symm_apply {B : V →L[ℝ] StrongDual ℝ V}
    (hB : IsCoercive B) (hBsym : IsDualitySelfAdjoint B) (x : EnergySpace B) :
    (toEnergySpace hB hBsym).symm x = x.ofEnergy := rfl

omit [CompleteSpace V] in
@[simp]
theorem inner_toEnergySpace {B : V →L[ℝ] StrongDual ℝ V}
    (hB : IsCoercive B) (hBsym : IsDualitySelfAdjoint B) (u v : V) :
    ⟪toEnergySpace hB hBsym u, toEnergySpace hB hBsym v⟫_ℝ = B u v := by
  rw [toEnergySpace_def, toEnergySpace_def, EnergySpace.inner_apply hB hBsym]

omit [CompleteSpace V] in
@[simp]
theorem norm_toEnergySpace_sq {B : V →L[ℝ] StrongDual ℝ V}
    (hB : IsCoercive B) (hBsym : IsDualitySelfAdjoint B) (u : V) :
    ‖toEnergySpace hB hBsym u‖ ^ 2 = B u u := by
  rw [toEnergySpace_def, EnergySpace.norm_sq_eq hB hBsym]

instance EnergySpace.instCompleteSpace (B : V →L[ℝ] StrongDual ℝ V) :
    CompleteSpace (EnergySpace B) := by
  classical
  by_cases h : IsCoercive B ∧ IsDualitySelfAdjoint B
  · let e : V ≃ᵤ EnergySpace B :=
      { toEquiv := (toEnergySpace h.1 h.2).toEquiv
        uniformContinuous_toFun :=
          (toEnergySpace h.1 h.2 : V →L[ℝ] EnergySpace B).uniformContinuous
        uniformContinuous_invFun :=
          ((toEnergySpace h.1 h.2).symm : EnergySpace B →L[ℝ] V).uniformContinuous }
    exact e.completeSpace_iff.mp (inferInstance : CompleteSpace V)
  · have hnorm : ∀ x : EnergySpace B, ‖x‖ = ‖x.ofEnergy‖ := fun x ↦ by
      rw [norm_eq_sqrt_real_inner, EnergySpace.inner_apply_of_not h, ← norm_eq_sqrt_real_inner]
    let e : V ≃ₗᵢ[ℝ] EnergySpace B := { toEnergyLinearEquiv B with norm_map' := fun u ↦ hnorm ⟨u⟩ }
    exact e.toIsometryEquiv.completeSpace_iff.mp (inferInstance : CompleteSpace V)

/-- Conjugating an operator `T : V →L[ℝ] V` into `EnergySpace B` via `toEnergySpace`. -/
@[expose]
noncomputable def toEnergyOperator {B : V →L[ℝ] StrongDual ℝ V}
    (hB : IsCoercive B) (hBsym : IsDualitySelfAdjoint B) (T : V →L[ℝ] V) :
    EnergySpace B →L[ℝ] EnergySpace B :=
  (toEnergySpace hB hBsym).conjContinuousAlgEquiv T

omit [CompleteSpace V] in
theorem toEnergyOperator_def {B : V →L[ℝ] StrongDual ℝ V}
    (hB : IsCoercive B) (hBsym : IsDualitySelfAdjoint B) (T : V →L[ℝ] V) :
    toEnergyOperator hB hBsym T = (toEnergySpace hB hBsym).conjContinuousAlgEquiv T :=
  ContinuousLinearMap.ext fun _ ↦ rfl

omit [CompleteSpace V] in
@[simp]
theorem ofEnergy_toEnergyOperator_apply {B : V →L[ℝ] StrongDual ℝ V}
    (hB : IsCoercive B) (hBsym : IsDualitySelfAdjoint B) (T : V →L[ℝ] V) (x : EnergySpace B) :
    (toEnergyOperator hB hBsym T x).ofEnergy = T x.ofEnergy := rfl

omit [CompleteSpace V] in
@[simp]
theorem toEnergyOperator_apply {B : V →L[ℝ] StrongDual ℝ V}
    (hB : IsCoercive B) (hBsym : IsDualitySelfAdjoint B) (T : V →L[ℝ] V) (x : EnergySpace B) :
    toEnergyOperator hB hBsym T x =
      toEnergySpace hB hBsym (T ((toEnergySpace hB hBsym).symm x)) :=
  EnergySpace.ext rfl

omit [CompleteSpace V] in
/-- Conjugating `T` to `EnergySpace B` preserves the real spectrum. -/
@[simp]
theorem spectrum_toEnergyOperator {B : V →L[ℝ] StrongDual ℝ V}
    (hB : IsCoercive B) (hBsym : IsDualitySelfAdjoint B) (T : V →L[ℝ] V) :
    spectrum ℝ (toEnergyOperator hB hBsym T) = spectrum ℝ T :=
  AlgEquiv.spectrum_eq (toEnergySpace hB hBsym).conjContinuousAlgEquiv.toAlgEquiv T

/-- An operator `T : V →L[ℝ] V` is `B`-symmetric if and only if `toEnergyOperator hB hBsym T`
is self-adjoint on `EnergySpace B`. -/
theorem isSelfAdjoint_toEnergyOperator_iff {B : V →L[ℝ] StrongDual ℝ V}
    (hB : IsCoercive B) (hBsym : IsDualitySelfAdjoint B) (T : V →L[ℝ] V) :
    IsSelfAdjoint (toEnergyOperator hB hBsym T) ↔ ∀ u v : V, B (T u) v = B u (T v) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric, LinearMap.IsSymmetric]
  constructor
  · intro h u v; simpa [EnergySpace.inner_apply hB hBsym] using h ⟨u⟩ ⟨v⟩
  · intro h ⟨u⟩ ⟨v⟩; simpa [EnergySpace.inner_apply hB hBsym] using h u v

/-- When `B` and `A` are duality self-adjoint and `B` is coercive, `B⁻¹ A` is self-adjoint on
`EnergySpace B`. -/
theorem isSelfAdjoint_toEnergyOperator_preconditionedOperator {B A : V →L[ℝ] StrongDual ℝ V}
    (hB : IsCoercive B) (hBsym : IsDualitySelfAdjoint B) (hAsym : IsDualitySelfAdjoint A) :
    IsSelfAdjoint (toEnergyOperator hB hBsym (preconditionedOperator hB A)) :=
  (isSelfAdjoint_toEnergyOperator_iff hB hBsym _).mpr
    (preconditionedOperator_symm_of_isDualitySelfAdjoint hB hBsym hAsym)

/-- The Rayleigh quotient of `toEnergyOperator hB hBsym (preconditionedOperator hB A)` at `x`
equals `⟨A x, x⟩ / ⟨B x, x⟩`. -/
theorem rayleighQuotient_toEnergyOperator_preconditionedOperator {B A : V →L[ℝ] StrongDual ℝ V}
    (hB : IsCoercive B) (hBsym : IsDualitySelfAdjoint B) (x : EnergySpace B) :
    (toEnergyOperator hB hBsym (preconditionedOperator hB A)).rayleighQuotient x =
      A x.ofEnergy x.ofEnergy / B x.ofEnergy x.ofEnergy := by
  rw [ContinuousLinearMap.rayleighQuotient, reApplyInnerSelf_apply, RCLike.re_to_real,
    EnergySpace.inner_apply hB hBsym, EnergySpace.norm_sq_eq hB hBsym,
    ofEnergy_toEnergyOperator_apply, apply_preconditionedOperator]

/-! ### Rayleigh Quotient Spectral Interval Enclosure -/

omit [CompleteSpace V] in
/-- The Rayleigh quotient of `T : V →L[ℝ] V` is bounded below by `-‖T‖`. -/
theorem bddBelow_range_rayleighQuotient (T : V →L[ℝ] V) :
    BddBelow (Set.range fun u : {u : V // u ≠ 0} ↦ T.rayleighQuotient u) :=
  ⟨-‖T‖, by rintro _ ⟨u, rfl⟩; exact neg_le_of_abs_le (T.rayleighQuotient_le_norm u)⟩

omit [CompleteSpace V] in
/-- The Rayleigh quotient of `T : V →L[ℝ] V` is bounded above by `‖T‖`. -/
theorem bddAbove_range_rayleighQuotient (T : V →L[ℝ] V) :
    BddAbove (Set.range fun u : {u : V // u ≠ 0} ↦ T.rayleighQuotient u) :=
  ⟨‖T‖, by rintro _ ⟨u, rfl⟩; exact le_of_abs_le (T.rayleighQuotient_le_norm u)⟩

/-- If `T : V →L[ℝ] V` satisfies `c * ‖x‖ * ‖x‖ ≤ ⟪T x, x⟫_ℝ` for `c > 0`, then `T` is a unit. -/
private theorem isUnit_of_coercive_inner {T : V →L[ℝ] V} {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ x : V, c * ‖x‖ * ‖x‖ ≤ ⟪T x, x⟫_ℝ) : IsUnit T := by
  let B : V →L[ℝ] V →L[ℝ] ℝ := (innerSL ℝ).comp T
  have hB : IsCoercive B := ⟨c, hc, fun u ↦ hcoer u⟩
  have hTeq : T = (hB.continuousLinearEquivOfBilin : V →L[ℝ] V) := by
    ext u; apply ext_inner_right ℝ; intro v
    rw [ContinuousLinearEquiv.coe_coe, hB.continuousLinearEquivOfBilin_apply]; rfl
  exact hTeq ▸ ⟨hB.continuousLinearEquivOfBilin.toUnit, rfl⟩

/-- The real spectrum of a bounded linear operator `T` on a complete real Hilbert space
is contained in the closed interval between the infimum and supremum of its Rayleigh quotient. -/
theorem spectrum_subset_Icc_rayleighQuotient (T : V →L[ℝ] V) :
    spectrum ℝ T ⊆
      Set.Icc (⨅ u : {u : V // u ≠ 0}, T.rayleighQuotient u)
        (⨆ u : {u : V // u ≠ 0}, T.rayleighQuotient u) := by
  intro μ hμ; rw [Set.mem_Icc]
  set m := ⨅ u : {u : V // u ≠ 0}, T.rayleighQuotient u
  set M := ⨆ u : {u : V // u ≠ 0}, T.rayleighQuotient u
  constructor
  · by_contra! hlt
    have hunit : IsUnit (T - algebraMap ℝ (V →L[ℝ] V) μ) := by
      refine isUnit_of_coercive_inner (sub_pos.mpr hlt) fun x ↦ ?_
      by_cases hx : x = 0
      · simp [hx]
      · have hle : m ≤ T.rayleighQuotient x :=
          ciInf_le (bddBelow_range_rayleighQuotient T) ⟨x, hx⟩
        have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
        rw [ContinuousLinearMap.rayleighQuotient, reApplyInnerSelf_apply, RCLike.re_to_real,
          le_div_iff₀ hpos] at hle
        rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
          inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
        nlinarith
    apply hμ
    rw [spectrum.mem_resolventSet_iff]
    simpa using hunit.neg
  · by_contra! hgt
    have hunit : IsUnit (algebraMap ℝ (V →L[ℝ] V) μ - T) := by
      refine isUnit_of_coercive_inner (sub_pos.mpr hgt) fun x ↦ ?_
      by_cases hx : x = 0
      · simp [hx]
      · have hle : T.rayleighQuotient x ≤ M :=
          le_ciSup (bddAbove_range_rayleighQuotient T) ⟨x, hx⟩
        have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
        rw [ContinuousLinearMap.rayleighQuotient, reApplyInnerSelf_apply, RCLike.re_to_real,
          div_le_iff₀ hpos] at hle
        rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
          inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
        nlinarith
    exact hμ hunit

/-- The supremum of the Rayleigh quotient of a self-adjoint operator on a nontrivial real Hilbert
space belongs to its spectrum. -/
theorem iSup_rayleighQuotient_mem_spectrum [Nontrivial V] {T : V →L[ℝ] V}
    (hT : IsSelfAdjoint T) :
    (⨆ u : {u : V // u ≠ 0}, T.rayleighQuotient u) ∈ spectrum ℝ T := by
  set m := ⨅ u : {u : V // u ≠ 0}, T.rayleighQuotient u
  set M := ⨆ u : {u : V // u ≠ 0}, T.rayleighQuotient u
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : V)
  have : Nonempty {u : V // u ≠ 0} := ⟨⟨u₀, hu₀⟩⟩
  have hmM : m ≤ M :=
    (ciInf_le (bddBelow_range_rayleighQuotient T) ⟨u₀, hu₀⟩).trans
      (le_ciSup (bddAbove_range_rayleighQuotient T) ⟨u₀, hu₀⟩)
  let S : V →L[ℝ] V := T - algebraMap ℝ (V →L[ℝ] V) m
  have hS : IsSelfAdjoint S := hT.sub ((IsSelfAdjoint.all m).algebraMap (V →L[ℝ] V))
  have hS_ray {x : V} (hx : x ≠ 0) : S.rayleighQuotient x = T.rayleighQuotient x - m := by
    have hpos : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
    simp only [S, ContinuousLinearMap.rayleighQuotient, reApplyInnerSelf_apply,
      RCLike.re_to_real, sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply,
      one_apply_eq_self, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [sub_div, mul_div_cancel_right₀ _ hpos]
  have hS_nonneg (x : V) : 0 ≤ S.rayleighQuotient x := by
    by_cases hx : x = 0
    · simp [hx]
    · rw [hS_ray hx, sub_nonneg]
      exact ciInf_le (bddBelow_range_rayleighQuotient T) ⟨x, hx⟩
  have hS_norm : ‖S‖ = M - m := by
    rw [S.norm_eq_iSup_rayleighQuotient hS.isSymmetric]
    apply le_antisymm
    · refine ciSup_le fun x ↦ ?_
      rw [abs_of_nonneg (hS_nonneg x)]
      by_cases hx : x = 0
      · simp [hx, sub_nonneg.mpr hmM]
      · rw [hS_ray hx]
        exact sub_le_sub_right (le_ciSup (bddAbove_range_rayleighQuotient T) ⟨x, hx⟩) m
    · rw [sub_le_iff_le_add]
      refine ciSup_le fun u : {u : V // u ≠ 0} ↦ ?_
      have hle : S.rayleighQuotient u.1 ≤ ⨆ x, |S.rayleighQuotient x| :=
        (le_abs_self _).trans (le_ciSup S.bddAbove_rayleighQuotient u.1)
      linarith [hS_ray u.2]
  have hmemS : ‖S‖ ∈ spectrum ℝ S := by
    by_contra hnot
    obtain ⟨ε, hε, hle⟩ :=
      S.rayleighQuotient_le_of_norm_mem_resolventSet (spectrum.notMem_iff.mp hnot)
    have hM_le : M - m ≤ ‖S‖ - ε := by
      rw [sub_le_iff_le_add]
      refine ciSup_le fun u : {u : V // u ≠ 0} ↦ ?_
      linarith [hle u.1, hS_ray u.2]
    linarith [hS_norm]
  rw [hS_norm] at hmemS
  intro hunit
  apply hmemS
  rw [spectrum.mem_resolventSet_iff] at hunit ⊢
  have heq : algebraMap ℝ (V →L[ℝ] V) (M - m) - S = algebraMap ℝ (V →L[ℝ] V) M - T := by
    simp only [S, map_sub]; abel
  rwa [heq]

/-- The infimum of the Rayleigh quotient of a self-adjoint operator on a nontrivial real Hilbert
space belongs to its spectrum. -/
theorem iInf_rayleighQuotient_mem_spectrum [Nontrivial V] {T : V →L[ℝ] V}
    (hT : IsSelfAdjoint T) :
    (⨅ u : {u : V // u ≠ 0}, T.rayleighQuotient u) ∈ spectrum ℝ T := by
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : V)
  have : Nonempty {u : V // u ≠ 0} := ⟨⟨u₀, hu₀⟩⟩
  have hmem := iSup_rayleighQuotient_mem_spectrum hT.neg
  have h_eq : (⨆ u : {u : V // u ≠ 0}, (-T).rayleighQuotient u) =
      -(⨅ u : {u : V // u ≠ 0}, T.rayleighQuotient u) := by
    apply le_antisymm
    · refine ciSup_le fun u ↦ ?_
      rw [rayleighQuotient_neg_apply, neg_le_neg_iff]
      exact ciInf_le (bddBelow_range_rayleighQuotient T) u
    · rw [neg_le]
      refine le_ciInf fun u ↦ ?_
      rw [neg_le, ← rayleighQuotient_neg_apply]
      exact le_ciSup (bddAbove_range_rayleighQuotient (-T)) u
  rw [h_eq] at hmem
  intro hunit
  apply hmem
  rw [spectrum.mem_resolventSet_iff] at hunit ⊢
  have heq : algebraMap ℝ (V →L[ℝ] V) (-(⨅ u : {u : V // u ≠ 0}, T.rayleighQuotient u)) - (-T) =
      -(algebraMap ℝ (V →L[ℝ] V) (⨅ u : {u : V // u ≠ 0}, T.rayleighQuotient u) - T) := by
    simp only [map_neg]; abel
  rw [heq]
  exact hunit.neg

/-- Equation (17): The spectrum of the preconditioned operator `B⁻¹ A` is
contained in `[inf_{u ≠ 0} ⟨A u, u⟩ / ⟨B u, u⟩, sup_{u ≠ 0} ⟨A u, u⟩ / ⟨B u, u⟩]`, and both
endpoints belong to the spectrum. -/
theorem spectrum_preconditionedOperator_subset_Icc [Nontrivial V]
    {B A : V →L[ℝ] StrongDual ℝ V} (hB : IsCoercive B) (hBsym : IsDualitySelfAdjoint B)
    (hAsym : IsDualitySelfAdjoint A) :
    spectrum ℝ (preconditionedOperator hB A) ⊆
      Set.Icc (⨅ u : {u : V // u ≠ 0}, A u u / B u u)
        (⨆ u : {u : V // u ≠ 0}, A u u / B u u) ∧
    (⨅ u : {u : V // u ≠ 0}, A u u / B u u) ∈ spectrum ℝ (preconditionedOperator hB A) ∧
    (⨆ u : {u : V // u ≠ 0}, A u u / B u u) ∈ spectrum ℝ (preconditionedOperator hB A) := by
  let Z_B := toEnergyOperator hB hBsym (preconditionedOperator hB A)
  have hZ : IsSelfAdjoint Z_B :=
    isSelfAdjoint_toEnergyOperator_preconditionedOperator hB hBsym hAsym
  let e : {u : V // u ≠ 0} ≃ {x : EnergySpace B // x ≠ 0} :=
    { toFun := fun u ↦ ⟨⟨u.1⟩, fun h ↦ u.2 (congrArg EnergySpace.ofEnergy h)⟩
      invFun := fun x ↦ ⟨x.1.ofEnergy, fun h ↦ x.2 (EnergySpace.ext h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hInf : (⨅ x : {x : EnergySpace B // x ≠ 0}, Z_B.rayleighQuotient x.1) =
      ⨅ u : {u : V // u ≠ 0}, A u u / B u u := by
    rw [← e.iInf_comp]; congr 1; ext u
    exact rayleighQuotient_toEnergyOperator_preconditionedOperator hB hBsym ⟨u.1⟩
  have hSup : (⨆ x : {x : EnergySpace B // x ≠ 0}, Z_B.rayleighQuotient x.1) =
      ⨆ u : {u : V // u ≠ 0}, A u u / B u u := by
    rw [← e.iSup_comp]; congr 1; ext u
    exact rayleighQuotient_toEnergyOperator_preconditionedOperator hB hBsym ⟨u.1⟩
  rw [← spectrum_toEnergyOperator hB hBsym (preconditionedOperator hB A), ← hInf, ← hSup]
  exact ⟨spectrum_subset_Icc_rayleighQuotient Z_B,
    iInf_rayleighQuotient_mem_spectrum hZ,
    iSup_rayleighQuotient_mem_spectrum hZ⟩

/-! ### Operator Convergence Modes and Appendix A Equivalence (43) -/

/-- A sequence of bounded linear operators `G_n` converges pointwise (strongly) to `G` if
`G_n x → G x` for every `x ∈ V`. -/
def ConvergesPointwise (G_n : ℕ → V →L[ℝ] V) (G : V →L[ℝ] V) : Prop :=
  ∀ x : V, Tendsto (fun n ↦ G_n n x) atTop (𝓝 (G x))

omit [CompleteSpace V] in
@[simp]
theorem convergesPointwise_iff (G_n : ℕ → V →L[ℝ] V) (G : V →L[ℝ] V) :
    ConvergesPointwise G_n G ↔ ∀ x : V, Tendsto (fun n ↦ G_n n x) atTop (𝓝 (G x)) := Iff.rfl

omit [CompleteSpace V] in
theorem convergesPointwise_def (G_n : ℕ → V →L[ℝ] V) (G : V →L[ℝ] V) :
    ConvergesPointwise G_n G = ∀ x : V, Tendsto (fun n ↦ G_n n x) atTop (𝓝 (G x)) :=
  propext (convergesPointwise_iff G_n G)

omit [CompleteSpace V] in
/-- Characterization of pointwise convergence in terms of norm convergence `‖G x - G_n x‖ → 0`. -/
theorem convergesPointwise_iff_norm_tendsto_zero (G_n : ℕ → V →L[ℝ] V) (G : V →L[ℝ] V) :
    ConvergesPointwise G_n G ↔
      ∀ x : V, Tendsto (fun n ↦ ‖G x - G_n n x‖) atTop (𝓝 0) := by
  rw [convergesPointwise_iff]
  refine forall_congr' fun x ↦ ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [norm_sub_rev _ (G x)]

/-- A sequence of bounded linear operators `G_n` converges uniformly (in operator norm) to `G`
if `‖G - G_n‖ → 0`. -/
def ConvergesUniformly (G_n : ℕ → V →L[ℝ] V) (G : V →L[ℝ] V) : Prop :=
  Tendsto (fun n ↦ ‖G - G_n n‖) atTop (𝓝 0)

omit [CompleteSpace V] in
@[simp]
theorem convergesUniformly_iff (G_n : ℕ → V →L[ℝ] V) (G : V →L[ℝ] V) :
    ConvergesUniformly G_n G ↔ Tendsto (fun n ↦ ‖G - G_n n‖) atTop (𝓝 0) := Iff.rfl

omit [CompleteSpace V] in
theorem convergesUniformly_def (G_n : ℕ → V →L[ℝ] V) (G : V →L[ℝ] V) :
    ConvergesUniformly G_n G = Tendsto (fun n ↦ ‖G - G_n n‖) atTop (𝓝 0) :=
  propext (convergesUniformly_iff G_n G)

omit [CompleteSpace V] in
/-- Uniform operator convergence implies pointwise convergence. -/
theorem ConvergesUniformly.convergesPointwise {G_n : ℕ → V →L[ℝ] V} {G : V →L[ℝ] V}
    (h : ConvergesUniformly G_n G) : ConvergesPointwise G_n G := by
  rw [convergesPointwise_iff_norm_tendsto_zero]
  intro x
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using h.mul_const ‖x‖)
  simpa [sub_apply] using ContinuousLinearMap.le_opNorm (G - G_n n) x

/-- A sequence of bounded linear operators `G_n` converges stably to `G` if `G_n` converges
pointwise to `G`, each `G_n` is invertible, and the inverses `(G_n)⁻¹` are uniformly bounded. -/
def ConvergesStably (G_n : ℕ → V →L[ℝ] V) (G : V →L[ℝ] V) : Prop :=
  ConvergesPointwise G_n G ∧ (∀ n, IsUnit (G_n n)) ∧
    ∃ C > 0, ∀ n, ‖Ring.inverse (G_n n)‖ ≤ C

omit [CompleteSpace V] in
@[simp]
theorem convergesStably_iff (G_n : ℕ → V →L[ℝ] V) (G : V →L[ℝ] V) :
    ConvergesStably G_n G ↔
      ConvergesPointwise G_n G ∧ (∀ n, IsUnit (G_n n)) ∧
        ∃ C > 0, ∀ n, ‖Ring.inverse (G_n n)‖ ≤ C := Iff.rfl

omit [CompleteSpace V] in
theorem convergesStably_def (G_n : ℕ → V →L[ℝ] V) (G : V →L[ℝ] V) :
    ConvergesStably G_n G =
      (ConvergesPointwise G_n G ∧ (∀ n, IsUnit (G_n n)) ∧
        ∃ C > 0, ∀ n, ‖Ring.inverse (G_n n)‖ ≤ C) :=
  propext (convergesStably_iff G_n G)

omit [CompleteSpace V] in
/-- The second resolvent identity:
`R_n(μ) - R(μ) = R_n(μ) (G_n - G) R(μ)` for `R(μ) = (μ I - G)⁻¹`. -/
theorem resolvent_sub_resolvent_identity {G_n G : V →L[ℝ] V} {μ : ℝ}
    (hG : μ ∈ resolventSet ℝ G) (hGn : μ ∈ resolventSet ℝ G_n) :
    Ring.inverse (algebraMap ℝ (V →L[ℝ] V) μ - G_n) -
        Ring.inverse (algebraMap ℝ (V →L[ℝ] V) μ - G) =
      Ring.inverse (algebraMap ℝ (V →L[ℝ] V) μ - G_n) * (G_n - G) *
        Ring.inverse (algebraMap ℝ (V →L[ℝ] V) μ - G) := by
  set A := algebraMap ℝ (V →L[ℝ] V) μ - G
  set A_n := algebraMap ℝ (V →L[ℝ] V) μ - G_n
  have hdiff : G_n - G = A - A_n := by simp [A, A_n]
  rw [hdiff, mul_sub, sub_mul, mul_assoc, Ring.mul_inverse_cancel A hG,
    Ring.inverse_mul_cancel A_n hGn, mul_one, one_mul]

/-- Appendix A equivalence (43):
For `μ ∈ ρ(G)` with `μ ∈ ρ(G_n)` for all `n`, the shifted operators `μ I - G_n` converge stably
to `μ I - G` if and only if `G_n → G` pointwise and the resolvents `(μ I - G_n)⁻¹` converge
pointwise to `(μ I - G)⁻¹`. -/
theorem convergesStably_shift_iff {G_n : ℕ → V →L[ℝ] V} {G : V →L[ℝ] V} {μ : ℝ}
    (hG : μ ∈ resolventSet ℝ G) (hGn : ∀ n, μ ∈ resolventSet ℝ (G_n n)) :
    ConvergesStably (fun n ↦ algebraMap ℝ (V →L[ℝ] V) μ - G_n n)
        (algebraMap ℝ (V →L[ℝ] V) μ - G) ↔
      ConvergesPointwise G_n G ∧
        ConvergesPointwise (fun n ↦ Ring.inverse (algebraMap ℝ (V →L[ℝ] V) μ - G_n n))
          (Ring.inverse (algebraMap ℝ (V →L[ℝ] V) μ - G)) := by
  have hshift_pw :
      ConvergesPointwise (fun n ↦ algebraMap ℝ (V →L[ℝ] V) μ - G_n n)
        (algebraMap ℝ (V →L[ℝ] V) μ - G) ↔ ConvergesPointwise G_n G := by
    rw [convergesPointwise_iff_norm_tendsto_zero, convergesPointwise_iff_norm_tendsto_zero]
    refine forall_congr' fun x ↦ ?_
    simp_rw [sub_apply, sub_sub_sub_cancel_left, norm_sub_rev _ (G x)]
  rw [convergesStably_iff, hshift_pw]
  constructor
  · rintro ⟨hpw, _, ⟨C, _, hC⟩⟩
    refine ⟨hpw, ?_⟩
    rw [convergesPointwise_iff_norm_tendsto_zero]
    intro x
    let y := Ring.inverse (algebraMap ℝ (V →L[ℝ] V) μ - G) x
    have hx := (convergesPointwise_iff_norm_tendsto_zero G_n G).mp hpw y
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using hx.const_mul C)
    rw [norm_sub_rev, ← sub_apply, resolvent_sub_resolvent_identity hG (hGn n)]
    change ‖Ring.inverse (algebraMap ℝ (V →L[ℝ] V) μ - G_n n) ((G_n n - G) y)‖ ≤ _
    calc ‖Ring.inverse (algebraMap ℝ (V →L[ℝ] V) μ - G_n n) ((G_n n - G) y)‖
        ≤ ‖Ring.inverse (algebraMap ℝ (V →L[ℝ] V) μ - G_n n)‖ * ‖(G_n n - G) y‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * ‖G y - G_n n y‖ := by
          rw [sub_apply, norm_sub_rev]; gcongr; exact hC n
  · rintro ⟨hpw, hres⟩
    refine ⟨hpw, hGn, ?_⟩
    have h_bdd : ∀ x : V, ∃ M : ℝ, ∀ n : ℕ,
        ‖Ring.inverse (algebraMap ℝ (V →L[ℝ] V) μ - G_n n) x‖ ≤ M := by
      intro x
      obtain ⟨M, hM⟩ := (hres x).norm.bddAbove_range
      exact ⟨M, fun n ↦ hM (Set.mem_range_self n)⟩
    obtain ⟨C', hC'⟩ := banach_steinhaus h_bdd
    exact ⟨max C' 1, by positivity, fun n ↦ (hC' n).trans (le_max_left _ _)⟩

/-! ### Self-Adjoint Resolvent Distance Bounds and Theorem 4.1 (Kato--Chatelin) -/

/-- If a self-adjoint operator `T : V →L[ℝ] V` is bounded below by `c > 0`, i.e.,
`c * ‖x‖ ≤ ‖T x‖` for all `x`, then `T` is invertible and `‖T⁻¹‖ ≤ c⁻¹`. -/
theorem isUnit_and_norm_inverse_le_of_isSelfAdjoint_of_bound {T : V →L[ℝ] V}
    (hT : IsSelfAdjoint T) {c : ℝ} (hc : 0 < c) (hbound : ∀ x : V, c * ‖x‖ ≤ ‖T x‖) :
    IsUnit T ∧ ‖Ring.inverse T‖ ≤ c⁻¹ := by
  have hanti : AntilipschitzWith (Real.toNNReal c⁻¹) T := by
    refine T.antilipschitz_of_bound fun x ↦ ?_
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hc.le), ← inv_mul_le_iff₀ (inv_pos.mpr hc), inv_inv]
    exact hbound x
  have hker : LinearMap.ker (T : V →ₗ[ℝ] V) = ⊥ := LinearMap.ker_eq_bot.mpr hanti.injective
  have hclosed : IsClosed (LinearMap.range (T : V →ₗ[ℝ] V) : Set V) :=
    hanti.isClosed_range T.uniformContinuous
  have hrange : LinearMap.range (T : V →ₗ[ℝ] V) = ⊤ := by
    have : CompleteSpace (LinearMap.range (T : V →ₗ[ℝ] V)) := hclosed.completeSpace_coe
    rw [← (LinearMap.range (T : V →ₗ[ℝ] V)).orthogonal_orthogonal,
      hT.isSymmetric.orthogonal_range, hker, Submodule.bot_orthogonal_eq_top]
  let e : V ≃L[ℝ] V := ContinuousLinearEquiv.ofBijective T hker hrange
  refine ⟨⟨e.toUnit, rfl⟩, ?_⟩
  have hinv : Ring.inverse T = (e.symm : V →L[ℝ] V) := by
    change Ring.inverse (e.toUnit : V →L[ℝ] V) = _; rw [Ring.inverse_unit]; rfl
  rw [hinv]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le) fun y ↦ ?_
  rw [← inv_mul_le_iff₀ (inv_pos.mpr hc), inv_inv]
  have hy := hbound (e.symm y)
  rwa [show T (e.symm y) = y from e.apply_symm_apply y] at hy

/-- If `λ` belongs to the real spectrum of a self-adjoint operator `Z : V →L[ℝ] V`, then for every
`ε > 0` there exists a unit vector `x ∈ V` (`‖x‖ = 1`) such that `‖(λ I - Z) x‖ < ε`. -/
theorem exists_norm_eq_one_apply_lt_of_mem_spectrum {Z : V →L[ℝ] V} (hZ : IsSelfAdjoint Z)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ Z) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : V, ‖x‖ = 1 ∧ ‖(algebraMap ℝ (V →L[ℝ] V) μ - Z) x‖ < ε := by
  by_contra! h
  have hbound : ∀ x : V, ε * ‖x‖ ≤ ‖(algebraMap ℝ (V →L[ℝ] V) μ - Z) x‖ := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · have hnorm : ‖‖x‖⁻¹ • x‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
      have hx1 := h (‖x‖⁻¹ • x) hnorm
      rw [map_smul, norm_smul, norm_inv, norm_norm,
        le_inv_mul_iff₀ (norm_pos_iff.mpr hx), mul_comm] at hx1
      exact hx1
  have hT : IsSelfAdjoint (algebraMap ℝ (V →L[ℝ] V) μ - Z) :=
    ((IsSelfAdjoint.all μ).algebraMap (V →L[ℝ] V)).sub hZ
  exact hμ (isUnit_and_norm_inverse_le_of_isSelfAdjoint_of_bound hT hε hbound).1

/-- If `S : V →L[ℝ] V` is self-adjoint and `‖(λ I - S) x‖ < ε` for a unit vector `x` (`‖x‖ = 1`),
then there exists a point `ν ∈ spectrum ℝ S` with `|ν - λ| < ε`. -/
theorem exists_mem_spectrum_abs_sub_lt_of_apply_lt {S : V →L[ℝ] V} (hS : IsSelfAdjoint S)
    {μ ε : ℝ} {x : V} (hx : ‖x‖ = 1)
    (hlt : ‖(algebraMap ℝ (V →L[ℝ] V) μ - S) x‖ < ε) :
    ∃ ν ∈ spectrum ℝ S, |ν - μ| < ε := by
  have hε : 0 < ε := (norm_nonneg _).trans_lt hlt
  by_contra! hfar
  set T := algebraMap ℝ (V →L[ℝ] V) μ - S
  have hT : IsSelfAdjoint T := ((IsSelfAdjoint.all μ).algebraMap (V →L[ℝ] V)).sub hS
  have h0 : (0 : ℝ) ∉ spectrum ℝ T := by
    intro h0mem
    have hμS : μ ∈ spectrum ℝ S := by
      intro hunit
      apply h0mem
      rw [spectrum.mem_resolventSet_iff] at hunit ⊢
      simpa [T] using hunit.neg
    have h0le := hfar μ hμS
    rw [sub_self, abs_zero] at h0le
    linarith
  have hunit : IsUnit T := by
    rw [spectrum.mem_iff, not_not, map_zero, zero_sub] at h0
    simpa using h0.neg
  let u : (V →L[ℝ] V)ˣ := hunit.unit
  have hu_eq : (u : V →L[ℝ] V) = T := hunit.unit_spec
  have hu_inv_sa : IsSelfAdjoint ((u⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) := by
    have hmul : star ((u⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) * T = 1 := by
      rw [← hT.star_eq, ← star_mul, ← hu_eq, u.mul_inv, star_one]
    calc star ((u⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V)
        = star ((u⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) * (T * ((u⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V)) := by
          rw [← hu_eq, u.mul_inv, mul_one]
      _ = (star ((u⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) * T) * ((u⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) :=
          (mul_assoc _ _ _).symm
      _ = ((u⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) := by rw [hmul, one_mul]
  have hrad : (‖((u⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V)‖₊ : ℝ≥0∞) ≤
      (Real.toNNReal ε⁻¹ : ℝ≥0∞) := by
    rw [← ContinuousLinearMap.spectralRadius_eq_nnNorm _ hu_inv_sa,
      spectralRadius_eq_of_unital]
    refine iSup₂_le fun r hr ↦ ?_
    rw [← spectrum.inv₀_mem_iff, hu_eq] at hr
    have hμr : μ - r⁻¹ ∈ spectrum ℝ S := by
      intro hunit'
      apply hr
      rw [spectrum.mem_resolventSet_iff] at hunit' ⊢
      have heq : algebraMap ℝ (V →L[ℝ] V) r⁻¹ - T =
          -(algebraMap ℝ (V →L[ℝ] V) (μ - r⁻¹) - S) := by
        simp only [T, map_sub]; abel
      rw [heq]
      exact hunit'.neg
    have hle : ε ≤ |r⁻¹| := by
      have h1 := hfar (μ - r⁻¹) hμr
      rwa [sub_sub_cancel_left, abs_neg] at h1
    have hrinv : |r| ≤ ε⁻¹ := by
      rw [abs_inv] at hle
      exact le_inv_of_le_inv₀ hε hle
    rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity)]
    exact hrinv
  rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm,
     Real.coe_toNNReal _ (by positivity)] at hrad
  have hx1 : 1 ≤ ε⁻¹ * ‖T x‖ := by
    calc (1 : ℝ) = ‖x‖ := hx.symm
      _ = ‖((u⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) (T x)‖ := by
        have hmul : ((u⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) * T = 1 := hu_eq ▸ u.inv_mul
        exact congrArg norm (by simpa using (DFunLike.congr_fun hmul x).symm)
      _ ≤ ‖((u⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V)‖ * ‖T x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ε⁻¹ * ‖T x‖ := by gcongr
  have hx2 : ε⁻¹ * ‖T x‖ < 1 := by rwa [inv_mul_lt_iff₀ hε, mul_one]
  linarith

/-- **Theorem 4.1 / Theorem A.1** (Kato--Chatelin spectral approximation, metric form):
If `{Z_n}` is a sequence of self-adjoint operators on a Hilbert space `V` converging pointwise
to a self-adjoint operator `Z`, then for any `λ ∈ spectrum ℝ Z` and any `ε > 0`, there exists
`j : ℕ` and `μ ∈ spectrum ℝ (Z_n j)` such that `|λ - μ| < ε`. -/
theorem kato_chatelin_spectrum_approximation_ball {Z_n : ℕ → V →L[ℝ] V} {Z : V →L[ℝ] V}
    (hZ : IsSelfAdjoint Z) (hZn : ∀ n, IsSelfAdjoint (Z_n n))
    (hconv : ConvergesPointwise Z_n Z) {μ : ℝ} (hμ : μ ∈ spectrum ℝ Z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ j : ℕ, ∃ ν ∈ spectrum ℝ (Z_n j), |μ - ν| < ε := by
  obtain ⟨x, hx1, hxlt⟩ := exists_norm_eq_one_apply_lt_of_mem_spectrum hZ hμ (half_pos hε)
  have hlim : Tendsto (fun n ↦ ‖Z x - Z_n n x‖) atTop (𝓝 0) :=
    (convergesPointwise_iff_norm_tendsto_zero Z_n Z).mp hconv x
  obtain ⟨j, hj⟩ := (hlim.eventually (gt_mem_nhds (half_pos hε))).exists
  have hZj : ‖(algebraMap ℝ (V →L[ℝ] V) μ - Z_n j) x‖ < ε := by
    have hsplit : (algebraMap ℝ (V →L[ℝ] V) μ - Z_n j) x =
        (algebraMap ℝ (V →L[ℝ] V) μ - Z) x + (Z x - Z_n j x) := by
      simp only [sub_apply]; abel
    rw [hsplit]
    calc ‖(algebraMap ℝ (V →L[ℝ] V) μ - Z) x + (Z x - Z_n j x)‖
        ≤ ‖(algebraMap ℝ (V →L[ℝ] V) μ - Z) x‖ + ‖Z x - Z_n j x‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hxlt hj
      _ = ε := add_halves ε
  obtain ⟨ν, hν, hνlt⟩ := exists_mem_spectrum_abs_sub_lt_of_apply_lt (hZn j) hx1 hZj
  exact ⟨j, ν, hν, by rwa [abs_sub_comm]⟩

/-- **Theorem 4.1 / Theorem A.1** (neighborhood form):
Let `Z` be a self-adjoint operator on a Hilbert space `V` and `{Z_n}` be a sequence of
self-adjoint operators on `V` converging to `Z` pointwise. Then for any `λ ∈ spectrum ℝ Z`
and any neighborhood `U ∈ 𝓝 λ`, there exists `j : ℕ` such that
`(spectrum ℝ (Z_n j) ∩ U).Nonempty`. -/
theorem kato_chatelin_spectrum_approximation {Z_n : ℕ → V →L[ℝ] V} {Z : V →L[ℝ] V}
    (hZ : IsSelfAdjoint Z) (hZn : ∀ n, IsSelfAdjoint (Z_n n))
    (hconv : ConvergesPointwise Z_n Z) {μ : ℝ} (hμ : μ ∈ spectrum ℝ Z)
    {U : Set ℝ} (hU : U ∈ 𝓝 μ) :
    ∃ j : ℕ, (spectrum ℝ (Z_n j) ∩ U).Nonempty := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨j, ν, hν, hdist⟩ := kato_chatelin_spectrum_approximation_ball hZ hZn hconv hμ hε
  refine ⟨j, ν, hν, hball ?_⟩
  rwa [Metric.mem_ball, Real.dist_eq, abs_sub_comm]

/-- Theorem 4.1 transferred to `B`-self-adjoint operators on `(V, B)` via `toEnergySpace`:
If `Z` and `Z_n` are `B`-self-adjoint operators on `V` and `Z_n → Z` pointwise, then every
point in `spectrum ℝ Z` is approximated by points in `spectrum ℝ (Z_n j)`. -/
theorem kato_chatelin_spectrum_approximation_of_dualitySelfAdjoint
    {B : V →L[ℝ] StrongDual ℝ V} (hB : IsCoercive B) (hBsym : IsDualitySelfAdjoint B)
    {Z_n : ℕ → V →L[ℝ] V} {Z : V →L[ℝ] V}
    (hZ : ∀ u v : V, B (Z u) v = B u (Z v))
    (hZn : ∀ n u v, B (Z_n n u) v = B u (Z_n n v))
    (hconv : ConvergesPointwise Z_n Z) {μ : ℝ} (hμ : μ ∈ spectrum ℝ Z)
    {U : Set ℝ} (hU : U ∈ 𝓝 μ) :
    ∃ j : ℕ, (spectrum ℝ (Z_n j) ∩ U).Nonempty := by
  have hZ_E : IsSelfAdjoint (toEnergyOperator hB hBsym Z) :=
     (isSelfAdjoint_toEnergyOperator_iff hB hBsym Z).mpr hZ
  have hZn_E : ∀ n, IsSelfAdjoint (toEnergyOperator hB hBsym (Z_n n)) := fun n ↦
    (isSelfAdjoint_toEnergyOperator_iff hB hBsym (Z_n n)).mpr (hZn n)
  have hconv_E : ConvergesPointwise (fun n ↦ toEnergyOperator hB hBsym (Z_n n))
      (toEnergyOperator hB hBsym Z) := by
    intro x
    simpa [toEnergyOperator_apply, Function.comp_def] using
      (toEnergySpace hB hBsym).continuous.continuousAt.tendsto.comp
        (hconv ((toEnergySpace hB hBsym).symm x))
  rw [← spectrum_toEnergyOperator hB hBsym Z] at hμ
  obtain ⟨j, hne⟩ := kato_chatelin_spectrum_approximation hZ_E hZn_E hconv_E hμ hU
  rw [spectrum_toEnergyOperator hB hBsym (Z_n j)] at hne
  exact ⟨j, hne⟩

/-- Non-vacuity witness for Theorem 4.1 on `ℝ`: the constant sequence `Z_n = 1` of self-adjoint
operators converges pointwise to `Z = 1`, and `1 ∈ spectrum ℝ 1` is approximated in any
neighborhood. -/
theorem kato_chatelin_nonvacuity_witness :
    ∃ (Z_n : ℕ → ℝ →L[ℝ] ℝ) (Z : ℝ →L[ℝ] ℝ),
      IsSelfAdjoint Z ∧ (∀ n, IsSelfAdjoint (Z_n n)) ∧
      ConvergesPointwise Z_n Z ∧ (1 : ℝ) ∈ spectrum ℝ Z ∧
      ∀ U ∈ 𝓝 (1 : ℝ), ∃ j : ℕ, (spectrum ℝ (Z_n j) ∩ U).Nonempty := by
  have h1 : (1 : ℝ) ∈ spectrum ℝ (1 : ℝ →L[ℝ] ℝ) := by
    rw [spectrum.one_eq]; exact Set.mem_singleton 1
  refine ⟨fun _ ↦ 1, 1, IsSelfAdjoint.one (ℝ →L[ℝ] ℝ), fun _ ↦ IsSelfAdjoint.one (ℝ →L[ℝ] ℝ),
    fun _ ↦ tendsto_const_nhds, h1, fun U hU ↦ ?_⟩
  exact kato_chatelin_spectrum_approximation (IsSelfAdjoint.one (ℝ →L[ℝ] ℝ))
    (fun _ ↦ IsSelfAdjoint.one (ℝ →L[ℝ] ℝ)) (fun _ ↦ tendsto_const_nhds) h1 hU

end Papers.arxiv_2103_00849

end
