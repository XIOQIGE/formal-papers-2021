module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junche Yu, Dexue Zhang, "Continuous
   [0,1]-lattices and injective [0,1]-approach spaces", arXiv:2102.02939,
   https://arxiv.org/abs/2102.02939. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.ContinuousTNorm
public import PaperLib.Order.Lattice.MostertShields
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Monad.Monadicity
public import Papers.arxiv_2102_02939.AlgebraicExamples
public import Papers.arxiv_2102_02939.ContinuousLatticeCat
public import Papers.arxiv_2102_02939.ForwardCauchy
public import Papers.arxiv_2102_02939.QuantaleOrder
public import Papers.arxiv_2102_02939.UnitDomain

/-!
# Power Retracts of `([0,1], α_L)`, Completeness of `D X`, and Monadicity of `[0,1]-ConLat`

This module formalizes the power-retract characterization of continuous `[0,1]`-lattices, the
completeness criterion for spaces of forward Cauchy weights, and the monadicity of `[0,1]-ConLat`
over `Set` from `arXiv:2102.02939`:

1. **Retracts of powers of `([0,1], α_L)`**: every continuous `[0,1]`-lattice `(X, α)` is a
   `[0,1]`-Scott continuous retract of `([0,1], α_L)^X`
   (`retract_power_alphaL_of_isContinuousUnitLattice`), and under Condition `(S)` a `[0,1]`-ordered
   set is a continuous `[0,1]`-lattice if and only if it is a `[0,1]`-Scott continuous retract of a
   power of `([0,1], α_L)` (`isContinuousUnitLattice_iff_retract_power_alphaL`).
2. **Completeness of `D W` under Condition `(S)`**: for any complete `[0,1]`-lattice `(W, αW)`,
   `UnderlyingOrder (dWeightOrder αW)` is a complete lattice
   (`completeLatticeUnderlyingOrderDWeight`), and `dWeightOrder αW` is a complete (hence
   continuous) `[0,1]`-lattice for every complete `[0,1]`-lattice `W` if and only if `T` satisfies
   Condition `(S)` (`dWeightOrder_isCompleteQLattice`, `dWeightOrder_isContinuousUnitLattice`,
   `isCompleteQLattice_dWeightOrder_forall_iff`).
3. **Free continuous `[0,1]`-lattices and Beck monadicity**: under Condition `(S)`, the forgetful
   functor `[0,1]-ConLat ⥤ Type u` admits an explicit left adjoint `freeConLat T hS` sending `S` to
   `D(([0,1], α_R)^S)` (`freeConLatAdjunction`), and `[0,1]-ConLat` is monadic over `Type u`
   (`monadicRightAdjoint_forgetConLat`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_02939

open CategoryTheory
open scoped Quantale

universe u v

/-! ### Internal quantale and lattice helpers -/

section InternalHelpers

private theorem quantale_bot_mul {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    (x : Q) : (⊥ : Q) * x = ⊥ := by
  rw [← sSup_empty, IsQuantale.sSup_mul_distrib]
  simp

private theorem iSup_mul_distrib_sort {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    {ι : Sort*} (f : ι → Q) (x : Q) :
    (⨆ i, f i) * x = ⨆ i, f i * x := by
  apply le_antisymm
  · rw [iSup, IsQuantale.sSup_mul_distrib]
    exact iSup₂_le fun y ⟨i, hi⟩ ↦ hi ▸ le_iSup (fun j ↦ f j * x) i
  · exact iSup_le fun i ↦ mul_le_mul' (le_iSup f i) le_rfl

private theorem mul_iSup_distrib_sort {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    {ι : Sort*} (x : Q) (f : ι → Q) :
    x * (⨆ i, f i) = ⨆ i, x * f i := by
  simp_rw [mul_comm x, iSup_mul_distrib_sort]

private theorem iInf_biInf_comm {Q : Type*} [CompleteLattice Q] {ι α : Type*} {s : Set α}
    (f : ι → α → Q) :
    (⨅ i : ι, ⨅ a ∈ s, f i a) = ⨅ a ∈ s, ⨅ i : ι, f i a :=
  le_antisymm
    (le_iInf₂ fun a ha ↦ le_iInf fun i ↦ iInf_le_of_le i (iInf₂_le a ha))
    (le_iInf fun i ↦ le_iInf₂ fun a ha ↦ iInf₂_le_of_le a ha (iInf_le _ i))

private def uliftQOrder {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    {A : Type*} (α : QOrder Q A) : QOrder Q (ULift.{u} A) where
  hom x y := α x.down y.down
  refl_ge_one' x := α.refl_ge_one x.down
  trans_mul_le' x y z := α.trans_mul_le x.down y.down z.down

private theorem uliftQOrder_up_down_isQAdjunction {Q : Type*} [CommMonoid Q] [CompleteLattice Q]
    [IsQuantale Q] {A : Type*} (α : QOrder Q A) :
    IsQAdjunction α (uliftQOrder.{u} α) ULift.up ULift.down :=
  isQAdjunction_iff_eq.mpr fun _ _ ↦ rfl

private theorem uliftQOrder_down_up_isQAdjunction {Q : Type*} [CommMonoid Q] [CompleteLattice Q]
    [IsQuantale Q] {A : Type*} (α : QOrder Q A) :
    IsQAdjunction (uliftQOrder.{u} α) α ULift.down ULift.up :=
  isQAdjunction_iff_eq.mpr fun _ _ ↦ rfl

end InternalHelpers

/-! ### Retracts of powers of `([0,1], α_L)` -/

section PowerAlphaLRetracts

variable {T : Order.ContinuousTNorm} {X : Type u}

/-- The supremum map `dSup α hdc : ForwardCauchyWeight α → X` on a `D`-cocomplete `[0,1]`-ordered
set is `[0,1]`-Scott continuous because it is left adjoint to `yonedaDWeight α`. -/
theorem dSup_isQScottContinuous {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (hdc : IsDCocomplete α) : IsQScottContinuous (dWeightOrder α) α (dSup α hdc) :=
  (dSup_isQAdjunction α hdc).left_isQScottContinuous

/-- The weighted supremum map `weightedSup α h : Weight α → X` on a `[0,1]`-cocomplete
`[0,1]`-ordered set is `[0,1]`-Scott continuous because it is left adjoint to `yonedaWeight α`. -/
theorem weightedSup_isQScottContinuous {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (h : IsQCocomplete α) : IsQScottContinuous (weightOrder α) α (weightedSup α h) :=
  (weightedSup_isQAdjunction α h).left_isQScottContinuous

/-- The canonical inclusion `ForwardCauchyWeight α → Weight α` preserves `[0,1]`-order. -/
theorem toWeight_isQOrderPreserving (α : QOrder (Order.TNormQuantale T.toTNorm) X) :
    IsQOrderPreserving (dWeightOrder α) (weightOrder α) ForwardCauchyWeight.toWeight :=
  isQOrderPreserving_iff.mpr fun φ ψ ↦ (dWeightOrder_apply α φ ψ).le

/-- The canonical inclusion `ForwardCauchyWeight α → Weight α` is `[0,1]`-Scott continuous, since
forward Cauchy suprema in `dWeightOrder α` and weighted suprema in `weightOrder α` are both
computed pointwise. -/
theorem toWeight_isQScottContinuous (α : QOrder (Order.TNormQuantale T.toTNorm) X) :
    IsQScottContinuous (dWeightOrder α) (weightOrder α) ForwardCauchyWeight.toWeight := by
  rw [isQScottContinuous_def]
  refine ⟨toWeight_isQOrderPreserving α, fun Φ ψ hψ ↦ ?_⟩
  have hψ_eq : ψ = dWeightJoin α Φ :=
    hψ.unique (dWeightOrder_isSeparated α) (isWeightedSup_dWeightOrder_dWeightJoin α Φ)
  subst hψ_eq
  rw [dWeightMap_toWeight]
  have hjoin_eq :
      (dWeightJoin α Φ).toWeight =
        yonedaPullback α (weightMap ForwardCauchyWeight.toWeight
          (toWeight_isQOrderPreserving α) Φ.toWeight) := by
    apply Weight.ext; funext x
    rw [dWeightJoin_apply_eq_iSup α Φ x, yonedaPullback_apply, weightMap_apply]
    exact iSup_congr fun θ ↦ by rw [weightOrder_yonedaWeight]
  rw [hjoin_eq]
  exact isWeightedSup_weightOrder_yonedaPullback α _

/-- Left Kan weightification `(X → [0,1]) → Weight α` sending `f` to `z ↦ ⨆ x : X, f x * α z x`. -/
noncomputable def powerAlphaLToWeight (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (f : X → Order.TNormQuantale T.toTNorm) : Weight α where
  toFun z := ⨆ x : X, f x * α z x
  isWeight' := isWeight_iff.mpr fun z₁ z₂ ↦ by
    rw [iSup_mul_distrib_sort]
    refine iSup_le fun x ↦ le_iSup_of_le x ?_
    calc (f x * α z₂ x) * α z₁ z₂
        = f x * (α z₂ x * α z₁ z₂) := by ac_rfl
      _ ≤ f x * α z₁ x := mul_le_mul' le_rfl (α.trans_mul_le z₁ z₂ x)

theorem powerAlphaLToWeight_def (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (f : X → Order.TNormQuantale T.toTNorm) (z : X) :
    powerAlphaLToWeight α f z = ⨆ x : X, f x * α z x := by
  rfl

@[simp, grind =]
theorem powerAlphaLToWeight_apply (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (f : X → Order.TNormQuantale T.toTNorm) (z : X) :
    powerAlphaLToWeight α f z = ⨆ x : X, f x * α z x := by
  rfl

/-- Left Kan weightification `powerAlphaLToWeight α` is left adjoint to the forgetful inclusion
`Weight α → (X → [0,1])` equipped with `piQOrder (fun _ : X ↦ alphaL _)`. -/
theorem powerAlphaLToWeight_isQAdjunction (α : QOrder (Order.TNormQuantale T.toTNorm) X) :
    IsQAdjunction
      (piQOrder fun _ : X ↦ alphaL (Order.TNormQuantale T.toTNorm))
      (weightOrder α)
      (powerAlphaLToWeight α)
      (fun φ x ↦ φ x) := by
  refine isQAdjunction_iff_eq.mpr fun f φ ↦ ?_
  rw [weightOrder_apply, piQOrder_apply]
  apply le_antisymm
  · refine le_iInf fun x ↦ ?_
    rw [alphaL_apply]
    refine (iInf_le _ x).trans ?_
    rw [powerAlphaLToWeight_apply]
    have hx : f x ≤ ⨆ y : X, f y * α x y :=
      le_iSup_of_le x ((mul_one (f x)).symm.trans_le (mul_le_mul' le_rfl (α.refl_ge_one x)))
    exact mul_le_iff_le_rightMulResiduation.mp
      ((mul_le_mul' hx le_rfl).trans (mul_le_iff_le_rightMulResiduation.mpr le_rfl))
  · refine le_iInf fun z ↦ ?_
    rw [powerAlphaLToWeight_apply, iSup_rightMulResiduation]
    refine le_iInf fun x ↦ mul_le_iff_le_rightMulResiduation.mp ?_
    have hfx : (⨅ y : X, alphaL (Order.TNormQuantale T.toTNorm) (f y) (φ y)) ≤ f x ⇨ᵣ φ x := by
      simpa [alphaL_apply] using iInf_le
        (fun y : X ↦ alphaL (Order.TNormQuantale T.toTNorm) (f y) (φ y)) x
    calc (f x * α z x) * (⨅ y : X, alphaL (Order.TNormQuantale T.toTNorm) (f y) (φ y))
        ≤ (f x * α z x) * (f x ⇨ᵣ φ x) := mul_le_mul' le_rfl hfx
      _ = (f x * (f x ⇨ᵣ φ x)) * α z x := by ac_rfl
      _ ≤ φ x * α z x := mul_le_mul' (mul_le_iff_le_rightMulResiduation.mpr le_rfl) le_rfl
      _ ≤ φ z := isWeight_iff.mp φ.isWeight z x

/-- Weightification restricts to the identity on genuine weights `φ : Weight α`. -/
@[simp]
theorem powerAlphaLToWeight_coe (α : QOrder (Order.TNormQuantale T.toTNorm) X) (φ : Weight α) :
    powerAlphaLToWeight α (fun x ↦ φ x) = φ := by
  apply Weight.ext; funext z
  rw [powerAlphaLToWeight_apply]
  exact le_antisymm
    (iSup_le fun x ↦ isWeight_iff.mp φ.isWeight z x)
    (le_iSup_of_le z ((mul_one (φ z)).symm.trans_le (mul_le_mul' le_rfl (α.refl_ge_one z))))

private noncomputable def powerAlphaLRightAdjoint (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (g : X → Order.TNormQuantale T.toTNorm) : Weight α where
  toFun z := ⨅ x : X, α x z ⇨ᵣ g x
  isWeight' := isWeight_iff.mpr fun z₁ z₂ ↦ by
    refine le_iInf fun x ↦ mul_le_iff_le_rightMulResiduation.mp ?_
    have hx : (⨅ y : X, α y z₂ ⇨ᵣ g y) ≤ α x z₂ ⇨ᵣ g x := iInf_le _ x
    calc α x z₁ * ((⨅ y : X, α y z₂ ⇨ᵣ g y) * α z₁ z₂)
        = (α z₁ z₂ * α x z₁) * (⨅ y : X, α y z₂ ⇨ᵣ g y) := by ac_rfl
      _ ≤ α x z₂ * (α x z₂ ⇨ᵣ g x) := mul_le_mul' (α.trans_mul_le x z₁ z₂) hx
      _ ≤ g x := mul_le_iff_le_rightMulResiduation.mpr le_rfl

private theorem weightToPowerAlphaL_rightAdjoint_isQAdjunction
    (α : QOrder (Order.TNormQuantale T.toTNorm) X) :
    IsQAdjunction (weightOrder α)
      (piQOrder fun _ : X ↦ alphaL (Order.TNormQuantale T.toTNorm))
      (fun φ x ↦ φ x) (powerAlphaLRightAdjoint α) := by
  refine isQAdjunction_iff_eq.mpr fun φ g ↦ ?_
  rw [piQOrder_apply, weightOrder_apply]
  apply le_antisymm
  · refine le_iInf fun z ↦ mul_le_iff_le_rightMulResiduation.mp ?_
    change φ z * (⨅ x : X, alphaL _ (φ x) (g x)) ≤ ⨅ x : X, α x z ⇨ᵣ g x
    refine le_iInf fun x ↦ mul_le_iff_le_rightMulResiduation.mp ?_
    have hx : (⨅ y : X, alphaL (Order.TNormQuantale T.toTNorm) (φ y) (g y)) ≤ φ x ⇨ᵣ g x := by
      simpa [alphaL_apply] using iInf_le
        (fun y : X ↦ alphaL (Order.TNormQuantale T.toTNorm) (φ y) (g y)) x
    calc α x z * (φ z * (⨅ y : X, alphaL (Order.TNormQuantale T.toTNorm) (φ y) (g y)))
        = (φ z * α x z) * (⨅ y : X, alphaL (Order.TNormQuantale T.toTNorm) (φ y) (g y)) := by
          ac_rfl
      _ ≤ φ x * (φ x ⇨ᵣ g x) := mul_le_mul' (isWeight_iff.mp φ.isWeight x z) hx
      _ ≤ g x := mul_le_iff_le_rightMulResiduation.mpr le_rfl
  · refine le_iInf fun x ↦ ?_
    rw [alphaL_apply]
    refine mul_le_iff_le_rightMulResiduation.mp ?_
    have hz : (⨅ y : X, φ y ⇨ᵣ powerAlphaLRightAdjoint α g y) ≤
        φ x ⇨ᵣ powerAlphaLRightAdjoint α g x := iInf_le _ x
    have hxx : powerAlphaLRightAdjoint α g x ≤ g x := by
      refine (iInf_le (fun y : X ↦ α y x ⇨ᵣ g y) x).trans ?_
      exact (one_mul (α x x ⇨ᵣ g x)).symm.trans_le
        ((mul_le_mul' (α.refl_ge_one x) le_rfl).trans
          (mul_le_iff_le_rightMulResiduation.mpr le_rfl))
    calc φ x * (⨅ y : X, φ y ⇨ᵣ powerAlphaLRightAdjoint α g y)
        ≤ φ x * (φ x ⇨ᵣ powerAlphaLRightAdjoint α g x) := mul_le_mul' le_rfl hz
      _ ≤ powerAlphaLRightAdjoint α g x := mul_le_iff_le_rightMulResiduation.mpr le_rfl
      _ ≤ g x := hxx

/-- The underlying-function embedding `Weight α → (X → [0,1])` into the power of `([0,1], α_L)`
has a right adjoint (making `Weight α` a retract of `([0,1], α_L)^X` in `[0,1]-Sup`) and is
therefore `[0,1]`-Scott continuous. -/
theorem weightToPowerAlphaL_isQScottContinuous (α : QOrder (Order.TNormQuantale T.toTNorm) X) :
    IsQScottContinuous (weightOrder α)
      (piQOrder fun _ : X ↦ alphaL (Order.TNormQuantale T.toTNorm))
      (fun φ x ↦ φ x) :=
  (weightToPowerAlphaL_rightAdjoint_isQAdjunction α).left_isQScottContinuous

/-- Unconditional necessity of the power-retract characterization: for any continuous t-norm `T`,
every continuous `[0,1]`-lattice `(X, α)` is a retract of `([0,1], α_L)^X` in `[0,1]-Ord^↑`. -/
theorem retract_power_alphaL_of_isContinuousUnitLattice
    {α : QOrder (Order.TNormQuantale T.toTNorm) X} (hX : IsContinuousUnitLattice α) :
    ∃ (s : X → (X → Order.TNormQuantale T.toTNorm))
      (r : (X → Order.TNormQuantale T.toTNorm) → X),
      IsQScottContinuous α
        (piQOrder fun _ : X ↦ alphaL (Order.TNormQuantale T.toTNorm)) s ∧
      IsQScottContinuous
        (piQOrder fun _ : X ↦ alphaL (Order.TNormQuantale T.toTNorm)) α r ∧
      ∀ x : X, r (s x) = x := by
  let s : X → (X → Order.TNormQuantale T.toTNorm) :=
    (fun φ z ↦ φ z) ∘ ForwardCauchyWeight.toWeight ∘ unitDomainDWeight hX.isUnitDomain
  let r : (X → Order.TNormQuantale T.toTNorm) → X :=
    weightedSup α hX.isCompleteQLattice.isQCocomplete ∘ powerAlphaLToWeight α
  refine ⟨s, r, ?_, ?_, fun x ↦ ?_⟩
  · exact (weightToPowerAlphaL_isQScottContinuous α).comp
      ((toWeight_isQScottContinuous α).comp
        (unitDomainDWeight_isQAdjunction hX.isUnitDomain).left_isQScottContinuous)
  · exact (weightedSup_isQScottContinuous hX.isCompleteQLattice.isQCocomplete).comp
      (powerAlphaLToWeight_isQAdjunction α).left_isQScottContinuous
  · dsimp [r, s]
    rw [powerAlphaLToWeight_coe α (unitDomainDWeight hX.isUnitDomain x).toWeight]
    exact ((isWeightedSup_unitDomainDWeight hX.isUnitDomain x).eq_weightedSup
      hX.isCompleteQLattice.isSeparated hX.isCompleteQLattice.isQCocomplete).symm

/-- For a continuous t-norm `T` satisfying Condition `(S)`, a `[0,1]`-ordered set `(X, α)` is a
continuous `[0,1]`-lattice if and only if it is a retract of some power of `([0,1], α_L)` in
`[0,1]-Ord^↑`. -/
theorem isContinuousUnitLattice_iff_retract_power_alphaL (hS : SatisfiesConditionS T)
    (α : QOrder (Order.TNormQuantale T.toTNorm) X) :
    IsContinuousUnitLattice α ↔
      ∃ (I : Type u) (s : X → (I → Order.TNormQuantale T.toTNorm))
        (r : (I → Order.TNormQuantale T.toTNorm) → X),
        IsQScottContinuous α
          (piQOrder fun _ : I ↦ alphaL (Order.TNormQuantale T.toTNorm)) s ∧
        IsQScottContinuous
          (piQOrder fun _ : I ↦ alphaL (Order.TNormQuantale T.toTNorm)) α r ∧
        ∀ x : X, r (s x) = x := by
  let Q := Order.TNormQuantale T.toTNorm
  constructor
  · intro hX
    obtain ⟨s, r, hs, hr, hrs⟩ := retract_power_alphaL_of_isContinuousUnitLattice hX
    exact ⟨X, s, r, hs, hr, hrs⟩
  · rintro ⟨I, s, r, hs, hr, hrs⟩
    have hL : IsContinuousUnitLattice (alphaL Q) := (isContinuousUnitLattice_alphaL_iff T).mpr hS
    have hLU : IsContinuousUnitLattice (uliftQOrder.{u} (alphaL Q)) :=
      retract_isContinuousUnitLattice hL
        (uliftQOrder_down_up_isQAdjunction.{u} (alphaL Q)).left_isQScottContinuous
        (uliftQOrder_up_down_isQAdjunction.{u} (alphaL Q)).left_isQScottContinuous
        fun _ ↦ rfl
    have hpiU : IsContinuousUnitLattice (piQOrder fun _ : I ↦ uliftQOrder.{u} (alphaL Q)) :=
      piQOrder_isContinuousUnitLattice fun _ : I ↦ hLU
    have hup_dn : IsQAdjunction (piQOrder fun _ : I ↦ alphaL Q)
        (piQOrder fun _ : I ↦ uliftQOrder.{u} (alphaL Q))
        (fun f i ↦ ULift.up (f i)) (fun g i ↦ (g i).down) :=
      isQAdjunction_iff_eq.mpr fun f g ↦ by rw [piQOrder_apply, piQOrder_apply]; rfl
    have hdn_up : IsQAdjunction (piQOrder fun _ : I ↦ uliftQOrder.{u} (alphaL Q))
        (piQOrder fun _ : I ↦ alphaL Q)
        (fun g i ↦ (g i).down) (fun f i ↦ ULift.up (f i)) :=
      isQAdjunction_iff_eq.mpr fun g f ↦ by rw [piQOrder_apply, piQOrder_apply]; rfl
    have hpi : IsContinuousUnitLattice (piQOrder fun _ : I ↦ alphaL Q) :=
      retract_isContinuousUnitLattice hpiU
        hup_dn.left_isQScottContinuous hdn_up.left_isQScottContinuous fun _ ↦ rfl
    exact retract_isContinuousUnitLattice hpi hs hr hrs

end PowerAlphaLRetracts

/-! ### Completeness of `D W` under Condition `(S)` -/

section CompletenessOfDWeightOrder

variable {T : Order.ContinuousTNorm} {W : Type u}

/-- On a complete `[0,1]`-lattice `(W, αW)`, the `[0,1]`-order between forward Cauchy weights is
given by `dWeightOrder αW Φ Ψ = ⨅ a ∈ idealOfForwardCauchy αW hW Φ, Ψ a.val`. -/
theorem dWeightOrder_eq_biInf_idealOfForwardCauchy
    {αW : QOrder (Order.TNormQuantale T.toTNorm) W} (hW : IsCompleteQLattice αW)
    (Φ Ψ : ForwardCauchyWeight αW) :
    dWeightOrder αW Φ Ψ = ⨅ a ∈ idealOfForwardCauchy αW hW Φ, Ψ a.val := by
  rw [dWeightOrder_apply, weightOrder_apply]
  have hstep : ∀ z : W,
      (Φ.toWeight z ⇨ᵣ Ψ.toWeight z) =
        ⨅ a ∈ (idealOfForwardCauchy αW hW Φ : Set (UnderlyingOrder αW)),
          yonedaWeight αW a.val z ⇨ᵣ Ψ.toWeight z := fun z ↦ by
    rw [forwardCauchyWeight_eq_iSup_idealOfForwardCauchy αW hW Φ z]
    simp only [SetLike.mem_coe, iSup_rightMulResiduation, yonedaWeight_apply]
  simp_rw [hstep]
  rw [iInf_biInf_comm]
  refine iInf_congr fun a ↦ iInf_congr fun _ ↦ ?_
  rw [← weightOrder_apply, weightOrder_yonedaWeight]

private theorem forwardCauchyWeight_qSetSup_empty_eq_one
    {αW : QOrder (Order.TNormQuantale T.toTNorm) W} (hW : IsCompleteQLattice αW)
    (Ψ : ForwardCauchyWeight αW) :
    Ψ (qSetSup αW hW ∅) = 1 := by
  obtain ⟨u, hu⟩ := (idealOfForwardCauchy αW hW Ψ).nonempty
  have hle : (⟨qSetSup αW hW ∅⟩ : UnderlyingOrder αW) ≤ u := by
    rw [UnderlyingOrder.le_iff, hom_qSetSup]
    simp [tnormQuantale_one_eq_top]
  exact (mem_idealOfForwardCauchy_iff αW hW Ψ ⟨qSetSup αW hW ∅⟩).mp
    ((idealOfForwardCauchy αW hW Ψ).lower hle hu)

private theorem exists_lub_dWeightOrder
    {αW : QOrder (Order.TNormQuantale T.toTNorm) W} (hW : IsCompleteQLattice αW)
    (S : Set (ForwardCauchyWeight αW)) :
    ∃ Θ : ForwardCauchyWeight αW, ∀ Ψ : ForwardCauchyWeight αW,
      (1 : Order.TNormQuantale T.toTNorm) ≤ dWeightOrder αW Θ Ψ ↔
        ∀ Φ ∈ S, (1 : Order.TNormQuantale T.toTNorm) ≤ dWeightOrder αW Φ Ψ := by
  classical
  let B : Set W := {a : W | ∃ Φ ∈ S, Φ a = 1}
  let supFin : Finset B → UnderlyingOrder αW :=
    fun F ↦ ⟨qSetSup αW hW ((Subtype.val : B → W) '' (F : Set B))⟩
  have hmono_fin : ∀ {F₁ F₂ : Finset B}, F₁ ⊆ F₂ → supFin F₁ ≤ supFin F₂ :=
    fun {F₁ F₂} hsub ↦ by
      rw [UnderlyingOrder.le_iff, hom_qSetSup]
      refine le_iInf₂ fun s hs ↦ ?_
      have hs₂ : s ∈ (Subtype.val : B → W) '' (F₂ : Set B) := by
        rcases hs with ⟨b, hb, rfl⟩
        exact ⟨b, Finset.mem_coe.mpr (hsub (Finset.mem_coe.mp hb)), rfl⟩
      have hrefl := αW.refl_ge_one (supFin F₂).val
      rw [hom_qSetSup] at hrefl
      exact hrefl.trans (iInf₂_le s hs₂)
  have hne : (Set.range supFin).Nonempty := ⟨supFin ∅, ∅, rfl⟩
  have hdir : DirectedOn (· ≤ ·) (Set.range supFin) := by
    rintro _ ⟨F₁, rfl⟩ _ ⟨F₂, rfl⟩
    exact ⟨supFin (F₁ ∪ F₂), ⟨F₁ ∪ F₂, rfl⟩,
      hmono_fin Finset.subset_union_left, hmono_fin Finset.subset_union_right⟩
  let Θ := directedSetDWeight αW (Set.range supFin) hne hdir
  refine ⟨Θ, fun Ψ ↦ ⟨fun hΘ Φ hΦS ↦ ?_, fun hS_le ↦ ?_⟩⟩
  · rw [dWeightOrder_eq_biInf_idealOfForwardCauchy hW Φ Ψ]
    refine le_iInf₂ fun a ha ↦ ?_
    have ha1 : Φ a.val = 1 := (mem_idealOfForwardCauchy_iff αW hW Φ a).mp ha
    let b : B := ⟨a.val, ⟨Φ, hΦS, ha1⟩⟩
    have ha_le : (1 : Order.TNormQuantale T.toTNorm) ≤ αW a.val (supFin {b}).val := by
      have hrefl := αW.refl_ge_one (supFin {b}).val
      rw [hom_qSetSup] at hrefl
      exact hrefl.trans (iInf₂_le a.val ⟨b, by simp, rfl⟩)
    have hΘa : (1 : Order.TNormQuantale T.toTNorm) ≤ Θ a.val := by
      rw [directedSetDWeight_apply]
      exact ha_le.trans (le_iSup₂_of_le (supFin {b}) ⟨{b}, rfl⟩ le_rfl)
    rw [dWeightOrder_apply, weightOrder_apply] at hΘ
    have hΨa := hΘ.trans (iInf_le _ a.val)
    exact (mul_le_iff_le_rightMulResiduation.mpr hΨa).trans'
      ((mul_one _).symm.trans_le (mul_le_mul' hΘa le_rfl))
  · have hB_mem : ∀ b : B, (⟨b.1⟩ : UnderlyingOrder αW) ∈ idealOfForwardCauchy αW hW Ψ := by
      intro b
      rcases b with ⟨a, hmem⟩
      rcases hmem with ⟨Φ, hΦS, ha1⟩
      have hΦΨ := hS_le Φ hΦS
      rw [dWeightOrder_eq_biInf_idealOfForwardCauchy hW Φ Ψ] at hΦΨ
      have hΨa : (1 : Order.TNormQuantale T.toTNorm) ≤ Ψ a :=
        hΦΨ.trans (iInf₂_le (⟨a⟩ : UnderlyingOrder αW)
          ((mem_idealOfForwardCauchy_iff αW hW Φ ⟨a⟩).mpr ha1))
      exact (mem_idealOfForwardCauchy_iff αW hW Ψ ⟨a⟩).mpr
        (le_antisymm (le_top.trans_eq tnormQuantale_one_eq_top.symm) hΨa)
    have hfin_mem : ∀ F : Finset B, supFin F ∈ idealOfForwardCauchy αW hW Ψ := by
      intro F
      induction F using Finset.induction with
      | empty =>
        change (⟨qSetSup αW hW _⟩ : UnderlyingOrder αW) ∈ idealOfForwardCauchy αW hW Ψ
        rw [Finset.coe_empty, Set.image_empty, mem_idealOfForwardCauchy_iff]
        exact forwardCauchyWeight_qSetSup_empty_eq_one hW Ψ
      | insert x G hxG ih =>
        obtain ⟨v, hv_mem, hxv, hGv⟩ :=
          (idealOfForwardCauchy αW hW Ψ).directed ⟨x.1⟩ (hB_mem x) (supFin G) ih
        have hle_v : supFin (insert x G) ≤ v := by
          rw [UnderlyingOrder.le_iff, hom_qSetSup]
          refine le_iInf₂ fun s hs ↦ ?_
          rcases hs with ⟨y, hy, rfl⟩
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hyG
          · exact UnderlyingOrder.le_iff.mp hxv
          · have hrefl := αW.refl_ge_one (supFin G).val
            rw [hom_qSetSup] at hrefl
            have hsG : (1 : Order.TNormQuantale T.toTNorm) ≤ αW y.1 (supFin G).val :=
              hrefl.trans (iInf₂_le y.1 ⟨y, Finset.mem_coe.mpr hyG, rfl⟩)
            exact (one_mul (1 : Order.TNormQuantale T.toTNorm)).symm.trans_le
              ((mul_le_mul' (UnderlyingOrder.le_iff.mp hGv) hsG).trans
                (αW.trans_mul_le y.1 (supFin G).val v.val))
        exact (idealOfForwardCauchy αW hW Ψ).lower hle_v hv_mem
    rw [dWeightOrder_apply, weightOrder_apply]
    refine le_iInf fun z ↦ one_le_rightMulResiduation_iff.mpr ?_
    change Θ z ≤ Ψ z
    rw [directedSetDWeight_apply]
    refine iSup₂_le fun d ⟨F, hd⟩ ↦ ?_
    subst hd
    have hΨd : Ψ (supFin F).val = 1 :=
      (mem_idealOfForwardCauchy_iff αW hW Ψ (supFin F)).mp (hfin_mem F)
    calc αW z (supFin F).val
        = 1 * αW z (supFin F).val := (one_mul _).symm
      _ = Ψ (supFin F).val * αW z (supFin F).val := by rw [hΨd]
      _ ≤ Ψ z := isWeight_iff.mp Ψ.toWeight.isWeight z (supFin F).val

private theorem exists_glb_dWeightOrder
    {αW : QOrder (Order.TNormQuantale T.toTNorm) W} (hW : IsCompleteQLattice αW)
    (S : Set (ForwardCauchyWeight αW)) :
    ∃ Γ : ForwardCauchyWeight αW, ∀ Φ : ForwardCauchyWeight αW,
      (1 : Order.TNormQuantale T.toTNorm) ≤ dWeightOrder αW Φ Γ ↔
        ∀ Ψ ∈ S, (1 : Order.TNormQuantale T.toTNorm) ≤ dWeightOrder αW Φ Ψ := by
  let L : Set (ForwardCauchyWeight αW) :=
    {Θ : ForwardCauchyWeight αW | ∀ Ψ ∈ S,
      (1 : Order.TNormQuantale T.toTNorm) ≤ dWeightOrder αW Θ Ψ}
  obtain ⟨Γ, hΓ⟩ := exists_lub_dWeightOrder hW L
  refine ⟨Γ, fun Φ ↦ ⟨fun hΦΓ Ψ hΨS ↦ ?_, fun hΦL ↦ ?_⟩⟩
  · have hΓΨ : (1 : Order.TNormQuantale T.toTNorm) ≤ dWeightOrder αW Γ Ψ :=
      (hΓ Ψ).mpr fun Θ hΘL ↦ hΘL Ψ hΨS
    exact (one_mul (1 : Order.TNormQuantale T.toTNorm)).symm.trans_le
      ((mul_le_mul' hΓΨ hΦΓ).trans ((dWeightOrder αW).trans_mul_le Φ Γ Ψ))
  · have hrefl : (1 : Order.TNormQuantale T.toTNorm) ≤ dWeightOrder αW Γ Γ :=
      (dWeightOrder αW).refl_ge_one Γ
    exact (hΓ Γ).mp hrefl Φ hΦL

/-- For every complete `[0,1]`-lattice `(W, αW)` over any continuous t-norm `T`, the underlying
poset `UnderlyingOrder (dWeightOrder αW)` of forward Cauchy weights is a complete lattice. -/
@[instance_reducible]
noncomputable def completeLatticeUnderlyingOrderDWeight
    {αW : QOrder (Order.TNormQuantale T.toTNorm) W} (hW : IsCompleteQLattice αW) :
    CompleteLattice (UnderlyingOrder (dWeightOrder αW)) :=
  let instPO : PartialOrder (UnderlyingOrder (dWeightOrder αW)) :=
    { instPreorderUnderlyingOrder (dWeightOrder αW) with
      le_antisymm := (QOrder.isSeparated_iff_antisymm (dWeightOrder αW)).mp
        (dWeightOrder_isSeparated αW) }
  let _ : PartialOrder (UnderlyingOrder (dWeightOrder αW)) := instPO
  let supOp : SupSet (UnderlyingOrder (dWeightOrder αW)) :=
    ⟨fun S ↦ ⟨Classical.choose (exists_lub_dWeightOrder hW (UnderlyingOrder.val '' S))⟩⟩
  let _ : SupSet (UnderlyingOrder (dWeightOrder αW)) := supOp
  completeLatticeOfSup (UnderlyingOrder (dWeightOrder αW)) fun S ↦ by
    have hspec := Classical.choose_spec (exists_lub_dWeightOrder hW (UnderlyingOrder.val '' S))
    refine ⟨fun u hu ↦ UnderlyingOrder.le_iff.mpr ?_, fun z hz ↦ UnderlyingOrder.le_iff.mpr ?_⟩
    · exact (hspec _).mp ((dWeightOrder αW).refl_ge_one _) u.val
        (Set.mem_image_of_mem UnderlyingOrder.val hu)
    · exact (hspec z.val).mpr fun _ ⟨u, hu, heq⟩ ↦ heq ▸ UnderlyingOrder.le_iff.mp (hz hu)

private theorem quantale_resid_iSup_eq_biInf_iSup (hS : SatisfiesConditionS T)
    (p : Order.TNormQuantale T.toTNorm)
    {ι : Type*} [Nonempty ι] (f : ι → Order.TNormQuantale T.toTNorm) :
    p ⇨ᵣ (⨆ i : ι, f i) = ⨅ q ∈ Set.Iio p, ⨆ i : ι, q ⇨ᵣ f i := by
  apply Order.TNormQuantale.ext
  have hA : (Set.range fun i : ι ↦ (f i).val).Nonempty := Set.range_nonempty _
  have hsSup : (⨆ i : ι, (f i).val) = sSup (Set.range fun i : ι ↦ (f i).val) :=
    sSup_range.symm
  rw [Order.TNormQuantale.val_rightMulResiduation T.toResiduatedTNorm,
    Order.TNormQuantale.val_iSup, hsSup, ResiduatedTNorm.resid_apply,
    ← Order.ContinuousTNorm.resid_apply,
    T.resid_sSup_eq_biInf_biSup
      (Order.ContinuousTNorm.hasOffDiagContinuousResid_iff.mpr (satisfiesConditionS_iff.mp hS))
      p.val hA]
  simp only [Order.TNormQuantale.val_iInf, Order.TNormQuantale.val_iSup,
    Order.TNormQuantale.val_rightMulResiduation T.toResiduatedTNorm, ResiduatedTNorm.resid_apply,
    Order.ContinuousTNorm.resid_apply]
  apply le_antisymm
  · refine le_iInf₂ fun (q : Order.TNormQuantale T.toTNorm) hq ↦ ?_
    have hq_val : q.val ∈ Set.Iio p.val :=
      Order.TNormQuantale.val_lt_val_iff.mpr (Set.mem_Iio.mp hq)
    refine (iInf₂_le q.val hq_val).trans ?_
    exact iSup₂_le fun _ ⟨i, hi⟩ ↦ hi ▸ le_iSup (fun j ↦ T.toTNorm.resid q.val (f j).val) i
  · refine le_iInf₂ fun (q : unitInterval) hq ↦ ?_
    have hq_lt : (⟨q⟩ : Order.TNormQuantale T.toTNorm) ∈ Set.Iio p :=
      Order.TNormQuantale.val_lt_val_iff.mp (Set.mem_Iio.mp hq)
    refine (iInf₂_le (⟨q⟩ : Order.TNormQuantale T.toTNorm) hq_lt).trans ?_
    exact iSup_le fun i ↦ le_iSup₂_of_le (f i).val (Set.mem_range_self i) le_rfl

/-- Under Condition `(S)`, `dWeightOrder αW` admits all tensors `p ⊗ Φ` whenever `(W, αW)` is a
complete `[0,1]`-lattice. -/
theorem exists_isTensor_dWeightOrder (hS : SatisfiesConditionS T)
    {αW : QOrder (Order.TNormQuantale T.toTNorm) W} (hW : IsCompleteQLattice αW)
    (p : Order.TNormQuantale T.toTNorm) (Φ : ForwardCauchyWeight αW) :
    ∃ Θ : ForwardCauchyWeight αW, IsTensor (dWeightOrder αW) p Φ Θ := by
  rcases eq_bot_or_bot_lt p with rfl | hp
  · refine ⟨yonedaDWeight αW (qSetSup αW hW ∅), isTensor_iff.mpr fun Ψ ↦ ?_⟩
    rw [dWeightOrder_apply, yonedaDWeight_toWeight, weightOrder_yonedaWeight]
    have h1 : Ψ (qSetSup αW hW ∅) = 1 := forwardCauchyWeight_qSetSup_empty_eq_one hW Ψ
    have htop : (⊥ : Order.TNormQuantale T.toTNorm) ⇨ᵣ dWeightOrder αW Φ Ψ = 1 := by
      refine le_antisymm (le_top.trans_eq tnormQuantale_one_eq_top.symm) ?_
      exact mul_le_iff_le_rightMulResiduation.mp (by rw [quantale_bot_mul]; exact bot_le)
    exact h1.trans htop.symm
  · let IΦ := idealOfForwardCauchy αW hW Φ
    let D : Set (UnderlyingOrder αW) :=
      {u : UnderlyingOrder αW | ∃ q < p, ∃ a ∈ IΦ, u = ⟨qTensor αW hW q a.val⟩}
    obtain ⟨a₀, ha₀⟩ := IΦ.nonempty
    have hne : D.Nonempty := ⟨⟨qTensor αW hW ⊥ a₀.val⟩, ⊥, hp, a₀, ha₀, rfl⟩
    have hdir : DirectedOn (· ≤ ·) D := by
      rintro _ ⟨q₁, hq₁, a₁, ha₁, rfl⟩ _ ⟨q₂, hq₂, a₂, ha₂, rfl⟩
      obtain ⟨a, ha, h₁a, h₂a⟩ := IΦ.directed a₁ ha₁ a₂ ha₂
      have hq_lt : q₁ ⊔ q₂ < p := sup_lt_iff.mpr ⟨hq₁, hq₂⟩
      have hstep : ∀ {r : Order.TNormQuantale T.toTNorm} {b : UnderlyingOrder αW},
          r ≤ q₁ ⊔ q₂ → b ≤ a →
          (⟨qTensor αW hW r b.val⟩ : UnderlyingOrder αW) ≤ ⟨qTensor αW hW (q₁ ⊔ q₂) a.val⟩ := by
        intro r b hr hba
        rw [UnderlyingOrder.le_iff, qTensor_spec, one_le_rightMulResiduation_iff]
        have hq_le : q₁ ⊔ q₂ ≤ αW a.val (qTensor αW hW (q₁ ⊔ q₂) a.val) := by
          have hrefl := αW.refl_ge_one (qTensor αW hW (q₁ ⊔ q₂) a.val)
          rwa [qTensor_spec, one_le_rightMulResiduation_iff] at hrefl
        calc r = r * 1 := (mul_one r).symm
          _ ≤ (q₁ ⊔ q₂) * αW b.val a.val := mul_le_mul' hr (UnderlyingOrder.le_iff.mp hba)
          _ ≤ αW a.val (qTensor αW hW (q₁ ⊔ q₂) a.val) * αW b.val a.val :=
            mul_le_mul' hq_le le_rfl
          _ ≤ αW b.val (qTensor αW hW (q₁ ⊔ q₂) a.val) := αW.trans_mul_le _ _ _
      exact ⟨⟨qTensor αW hW (q₁ ⊔ q₂) a.val⟩, ⟨q₁ ⊔ q₂, hq_lt, a, ha, rfl⟩,
        hstep le_sup_left h₁a, hstep le_sup_right h₂a⟩
    let Θ := directedSetDWeight αW D hne hdir
    refine ⟨Θ, isTensor_iff.mpr fun Ψ ↦ ?_⟩
    let IΨ := idealOfForwardCauchy αW hW Ψ
    have _ : Nonempty (IΨ : Set (UnderlyingOrder αW)) := IΨ.nonempty.to_subtype
    have hΘΨ : dWeightOrder αW Θ Ψ =
        ⨅ a ∈ IΦ, ⨅ q ∈ Set.Iio p, Ψ (qTensor αW hW q a.val) := by
      rw [dWeightOrder_apply, weightOrder_apply]
      have hz : ∀ z : W,
          (Θ.toWeight z ⇨ᵣ Ψ.toWeight z) =
            ⨅ d ∈ D, yonedaWeight αW d.val z ⇨ᵣ Ψ.toWeight z := fun z ↦ by
        rw [directedSetDWeight_apply, iSup_rightMulResiduation]
        exact iInf_congr fun d ↦ by rw [iSup_rightMulResiduation, yonedaWeight_apply]
      simp_rw [hz]
      rw [iInf_biInf_comm]
      have hd_yon : ∀ d : UnderlyingOrder αW,
          (⨅ z : W, yonedaWeight αW d.val z ⇨ᵣ Ψ.toWeight z) = Ψ d.val := fun d ↦ by
        rw [← weightOrder_apply, weightOrder_yonedaWeight]
      refine le_antisymm
        (le_iInf₂ fun a ha ↦ le_iInf₂ fun q hq ↦
          (iInf₂_le ⟨qTensor αW hW q a.val⟩ ⟨q, hq, a, ha, rfl⟩).trans_eq (hd_yon _))
        (le_iInf₂ fun d hd ↦ ?_)
      rcases hd with ⟨q, hq, a, ha, rfl⟩
      rw [hd_yon]
      exact (iInf₂_le a ha).trans (iInf₂_le q hq)
    rw [hΘΨ, dWeightOrder_eq_biInf_idealOfForwardCauchy hW Φ Ψ]
    have hΨ_tens : ∀ (a : UnderlyingOrder αW) (q : Order.TNormQuantale T.toTNorm),
        Ψ (qTensor αW hW q a.val) =
          ⨆ b : (IΨ : Set (UnderlyingOrder αW)), q ⇨ᵣ αW a.val b.1.val := fun a q ↦ by
      rw [forwardCauchyWeight_eq_iSup_idealOfForwardCauchy αW hW Ψ, iSup_subtype']
      exact iSup_congr fun b ↦ qTensor_spec αW hW q a.val b.1.val
    have ha_eq : ∀ a : UnderlyingOrder αW,
        (⨅ q ∈ Set.Iio p, Ψ (qTensor αW hW q a.val)) = p ⇨ᵣ Ψ a.val := fun a ↦ by
      simp_rw [hΨ_tens a]
      rw [← quantale_resid_iSup_eq_biInf_iSup hS p]
      exact congrArg (p ⇨ᵣ ·)
        (by rw [forwardCauchyWeight_eq_iSup_idealOfForwardCauchy αW hW Ψ, iSup_subtype']; rfl)
    simp_rw [ha_eq]
    apply le_antisymm
    · refine mul_le_iff_le_rightMulResiduation.mp ?_
      refine le_iInf₂ fun a ha ↦ ?_
      calc p * (⨅ b ∈ IΦ, p ⇨ᵣ Ψ b.val)
          ≤ p * (p ⇨ᵣ Ψ a.val) := mul_le_mul' le_rfl (iInf₂_le a ha)
        _ ≤ Ψ a.val := mul_le_iff_le_rightMulResiduation.mpr le_rfl
    · refine le_iInf₂ fun a ha ↦ mul_le_iff_le_rightMulResiduation.mp ?_
      calc p * (p ⇨ᵣ ⨅ b ∈ IΦ, Ψ b.val)
          ≤ ⨅ b ∈ IΦ, Ψ b.val := mul_le_iff_le_rightMulResiduation.mpr le_rfl
        _ ≤ Ψ a.val := iInf₂_le a ha

/-- Under Condition `(S)`, `dWeightOrder αW` admits all cotensors `p ↣ Ψ` whenever `(W, αW)` is a
complete `[0,1]`-lattice. -/
theorem exists_isCotensor_dWeightOrder (hS : SatisfiesConditionS T)
    {αW : QOrder (Order.TNormQuantale T.toTNorm) W} (hW : IsCompleteQLattice αW)
    (p : Order.TNormQuantale T.toTNorm) (Ψ : ForwardCauchyWeight αW) :
    ∃ Γ : ForwardCauchyWeight αW, IsCotensor (dWeightOrder αW) p Ψ Γ := by
  rcases eq_bot_or_bot_lt p with rfl | hp
  · refine ⟨yonedaDWeight αW (qSetInf αW hW ∅), isCotensor_iff.mpr fun Φ ↦ ?_⟩
    rw [dWeightOrder_apply, weightOrder_apply]
    have htop1 : ∀ z : W, yonedaDWeight αW (qSetInf αW hW ∅) z = ⊤ := fun z ↦ by
      rw [yonedaDWeight_apply, hom_qSetInf]; simp
    refine le_antisymm ?_ ?_
    · exact mul_le_iff_le_rightMulResiduation.mp (by rw [quantale_bot_mul]; exact bot_le)
    · refine le_iInf fun z ↦ mul_le_iff_le_rightMulResiduation.mp ?_
      change _ ≤ yonedaDWeight αW (qSetInf αW hW ∅) z
      rw [htop1 z]; exact le_top
  · let IΨ := idealOfForwardCauchy αW hW Ψ
    have _ : Nonempty (IΨ : Set (UnderlyingOrder αW)) := IΨ.nonempty.to_subtype
    let Dq : Order.TNormQuantale T.toTNorm → Set (UnderlyingOrder αW) :=
      fun q ↦ {u : UnderlyingOrder αW | ∃ b ∈ IΨ, u = ⟨qCotensor αW hW q b.val⟩}
    obtain ⟨b₀, hb₀⟩ := IΨ.nonempty
    have hne_q : ∀ q, (Dq q).Nonempty := fun q ↦ ⟨⟨qCotensor αW hW q b₀.val⟩, b₀, hb₀, rfl⟩
    have hdir_q : ∀ q, DirectedOn (· ≤ ·) (Dq q) := fun q ↦ by
      rintro _ ⟨b₁, hb₁, rfl⟩ _ ⟨b₂, hb₂, rfl⟩
      obtain ⟨b, hb, h₁b, h₂b⟩ := IΨ.directed b₁ hb₁ b₂ hb₂
      have hstep : ∀ {c : UnderlyingOrder αW}, c ≤ b →
          (⟨qCotensor αW hW q c.val⟩ : UnderlyingOrder αW) ≤ ⟨qCotensor αW hW q b.val⟩ := by
        intro c hcb
        rw [UnderlyingOrder.le_iff, qCotensor_spec, one_le_rightMulResiduation_iff]
        have hq_le : q ≤ αW (qCotensor αW hW q c.val) c.val := by
          have hrefl := αW.refl_ge_one (qCotensor αW hW q c.val)
          rwa [qCotensor_spec, one_le_rightMulResiduation_iff] at hrefl
        calc q = 1 * q := (one_mul q).symm
          _ ≤ αW c.val b.val * αW (qCotensor αW hW q c.val) c.val :=
            mul_le_mul' (UnderlyingOrder.le_iff.mp hcb) hq_le
          _ ≤ αW (qCotensor αW hW q c.val) b.val := αW.trans_mul_le _ _ _
      exact ⟨⟨qCotensor αW hW q b.val⟩, ⟨b, hb, rfl⟩, hstep h₁b, hstep h₂b⟩
    let Γq : Order.TNormQuantale T.toTNorm → ForwardCauchyWeight αW :=
      fun q ↦ directedSetDWeight αW (Dq q) (hne_q q) (hdir_q q)
    obtain ⟨Γ, hΓ⟩ := exists_glb_dWeightOrder hW (Γq '' Set.Iio p)
    have hone_iff : ∀ Φ : ForwardCauchyWeight αW,
        (1 : Order.TNormQuantale T.toTNorm) ≤ dWeightOrder αW Φ Γ ↔
          (1 : Order.TNormQuantale T.toTNorm) ≤ p ⇨ᵣ dWeightOrder αW Φ Ψ := by
      intro Φ
      let IΦ := idealOfForwardCauchy αW hW Φ
      have hbiInf_eq :
          (⨅ q ∈ Set.Iio p, dWeightOrder αW Φ (Γq q)) = p ⇨ᵣ dWeightOrder αW Φ Ψ := by
        have hΓq_apply : ∀ (q : Order.TNormQuantale T.toTNorm) (z : W),
            Γq q z = ⨆ b : (IΨ : Set (UnderlyingOrder αW)), q ⇨ᵣ αW z b.1.val := fun q z ↦ by
          rw [directedSetDWeight_apply]
          refine le_antisymm
            (iSup₂_le fun u ⟨b, hb, hu⟩ ↦ by
              subst hu
              exact le_iSup_of_le ⟨b, hb⟩ (qCotensor_spec αW hW q z b.val).le)
            (iSup_le fun b ↦ le_iSup₂_of_le ⟨qCotensor αW hW q b.1.val⟩ ⟨b.1, b.2, rfl⟩
              (qCotensor_spec αW hW q z b.1.val).ge)
        simp_rw [dWeightOrder_eq_biInf_idealOfForwardCauchy hW Φ]
        have hswap :
            (⨅ q ∈ Set.Iio p, ⨅ a ∈ IΦ, Γq q a.val) =
              ⨅ a ∈ IΦ, ⨅ q ∈ Set.Iio p, Γq q a.val :=
          le_antisymm
            (le_iInf₂ fun a ha ↦ le_iInf₂ fun q hq ↦ iInf₂_le_of_le q hq (iInf₂_le a ha))
            (le_iInf₂ fun q hq ↦ le_iInf₂ fun a ha ↦ iInf₂_le_of_le a ha (iInf₂_le q hq))
        rw [hswap]
        have ha_eq : ∀ a : UnderlyingOrder αW,
            (⨅ q ∈ Set.Iio p, Γq q a.val) = p ⇨ᵣ Ψ a.val := fun a ↦ by
          simp_rw [hΓq_apply _ a.val]
          rw [← quantale_resid_iSup_eq_biInf_iSup hS p]
          exact congrArg (p ⇨ᵣ ·)
            (by rw [forwardCauchyWeight_eq_iSup_idealOfForwardCauchy αW hW Ψ, iSup_subtype']; rfl)
        simp_rw [ha_eq]
        apply le_antisymm
        · refine mul_le_iff_le_rightMulResiduation.mp ?_
          refine le_iInf₂ fun a ha ↦ ?_
          calc p * (⨅ b ∈ IΦ, p ⇨ᵣ Ψ b.val)
              ≤ p * (p ⇨ᵣ Ψ a.val) := mul_le_mul' le_rfl (iInf₂_le a ha)
            _ ≤ Ψ a.val := mul_le_iff_le_rightMulResiduation.mpr le_rfl
        · refine le_iInf₂ fun a ha ↦ mul_le_iff_le_rightMulResiduation.mp ?_
          calc p * (p ⇨ᵣ ⨅ b ∈ IΦ, Ψ b.val)
              ≤ ⨅ b ∈ IΦ, Ψ b.val := mul_le_iff_le_rightMulResiduation.mpr le_rfl
            _ ≤ Ψ a.val := iInf₂_le a ha
      rw [hΓ Φ, ← hbiInf_eq, le_iInf_iff]
      exact ⟨fun h q ↦ le_iInf fun hq ↦ h (Γq q) ⟨q, hq, rfl⟩,
        fun h _ ⟨q, hq, heq⟩ ↦ heq ▸ (h q).trans (iInf_le _ hq)⟩
    refine ⟨Γ, isCotensor_iff.mpr fun Φ ↦ ?_⟩
    have hr_iff : ∀ r : Order.TNormQuantale T.toTNorm,
        r ≤ dWeightOrder αW Φ Γ ↔ r ≤ p ⇨ᵣ dWeightOrder αW Φ Ψ := fun r ↦ by
      obtain ⟨Θ, hΘ⟩ := exists_isTensor_dWeightOrder hS hW r Φ
      rw [← one_le_rightMulResiduation_iff, ← isTensor_iff.mp hΘ Γ, hone_iff Θ,
        isTensor_iff.mp hΘ Ψ, one_le_rightMulResiduation_iff,
        ← mul_le_iff_le_rightMulResiduation, ← mul_le_iff_le_rightMulResiduation, mul_comm]
    exact le_antisymm ((hr_iff _).mp le_rfl) ((hr_iff _).mpr le_rfl)

/-- When `T` satisfies Condition `(S)`, for every complete `[0,1]`-lattice `(W, αW)` the space
`(ForwardCauchyWeight αW, dWeightOrder αW)` of forward Cauchy weights is a complete
`[0,1]`-lattice. -/
theorem dWeightOrder_isCompleteQLattice (hS : SatisfiesConditionS T)
    {αW : QOrder (Order.TNormQuantale T.toTNorm) W} (hW : IsCompleteQLattice αW) :
    IsCompleteQLattice (dWeightOrder αW) :=
  isCompleteQLattice_of_sSup_and_tensors_cotensors
    (dWeightOrder_isSeparated αW)
    (exists_lub_dWeightOrder hW)
    (exists_isTensor_dWeightOrder hS hW)
    (exists_isCotensor_dWeightOrder hS hW)

/-- When `T` satisfies Condition `(S)`, for every complete `[0,1]`-lattice `(W, αW)` the space
`(ForwardCauchyWeight αW, dWeightOrder αW)` is a continuous `[0,1]`-lattice. -/
theorem dWeightOrder_isContinuousUnitLattice (hS : SatisfiesConditionS T)
    {αW : QOrder (Order.TNormQuantale T.toTNorm) W} (hW : IsCompleteQLattice αW) :
    IsContinuousUnitLattice (dWeightOrder αW) :=
  isContinuousUnitLattice_iff.mpr
    ⟨dWeightOrder_isCompleteQLattice hS hW, dWeightOrder_isUnitDomain αW⟩

/-- `dWeightOrder (alphaL Q)` is a complete `[0,1]`-lattice if and only if `T` satisfies Condition
`(S)`. -/
theorem isCompleteQLattice_dWeightOrder_alphaL_iff (T : Order.ContinuousTNorm) :
    IsCompleteQLattice (dWeightOrder (alphaL (Order.TNormQuantale T.toTNorm))) ↔
      SatisfiesConditionS T := by
  let Q := Order.TNormQuantale T.toTNorm
  refine ⟨fun hD ↦ ?_,
    fun hS ↦ dWeightOrder_isCompleteQLattice hS (alphaL_isCompleteQLattice Q)⟩
  rw [satisfiesConditionS_iff_componentIso_product]
  intro a ha ha0
  rcases T.mostert_shields ha with hluk | hprod
  · exfalso
    set p := T.toTNorm.lowerIdempotent a
    set q := T.toTNorm.upperIdempotent a
    obtain ⟨hab, hp_id, hq_id, φ, hφ⟩ := TNorm.isComponentIso_iff.mp hluk
    have hφ0 : φ 0 = ⟨p, Set.left_mem_Icc.mpr hab.le⟩ := TNorm.componentOrderIso_zero hab.le φ
    have hφ1 : φ 1 = ⟨q, Set.right_mem_Icc.mpr hab.le⟩ := TNorm.componentOrderIso_one hab.le φ
    set t := (φ halfUnitInterval).1
    have hhalf0 : (0 : unitInterval) < halfUnitInterval := by
      rw [← unitInterval.coe_pos, coe_halfUnitInterval]; norm_num
    have hhalf1 : halfUnitInterval < (1 : unitInterval) := by
      rw [← unitInterval.coe_lt_one, coe_halfUnitInterval]; norm_num
    have hpt : p < t := by
      have h := φ.lt_iff_lt.mpr hhalf0
      rwa [hφ0, ← Subtype.coe_lt_coe] at h
    have htq : t < q := by
      have h := φ.lt_iff_lt.mpr hhalf1
      rwa [hφ1, ← Subtype.coe_lt_coe] at h
    let pQ : Q := ⟨p⟩
    let qQ : Q := ⟨q⟩
    let tQ : Q := ⟨t⟩
    have hpQ_pos : (⊥ : Q) < pQ := by
      rw [← Order.TNormQuantale.val_lt_val_iff, Order.TNormQuantale.val_bot]
      exact ha0
    have hpQ_lt_tQ : pQ < tQ := Order.TNormQuantale.val_lt_val_iff.mp hpt
    have htQ_lt_qQ : tQ < qQ := Order.TNormQuantale.val_lt_val_iff.mp htq
    have hpQ_id : pQ * pQ = pQ := (quantale_mul_self_eq_iff pQ).mpr hp_id
    have htQ_sq : tQ * tQ = pQ := by
      apply Order.TNormQuantale.ext
      rw [Order.TNormQuantale.val_mul]
      have hluk_half : TNorm.lukasiewicz halfUnitInterval halfUnitInterval = 0 := by
        ext; rw [TNorm.coe_lukasiewicz, coe_halfUnitInterval]; norm_num
      have h := hφ halfUnitInterval halfUnitInterval
      rw [hluk_half, hφ0] at h
      exact h.symm
    have htQ_resid_pQ : tQ ⇨ᵣ pQ = tQ := by
      apply Order.TNormQuantale.ext
      rw [Order.TNormQuantale.val_rightMulResiduation T.toResiduatedTNorm,
        ResiduatedTNorm.resid_apply]
      have hluk_res : TNorm.lukasiewicz.resid halfUnitInterval 0 = halfUnitInterval := by
        apply le_antisymm
        · by_contra! hgt
          have hmul : (0 : ℝ) < (TNorm.lukasiewicz (TNorm.lukasiewicz.resid halfUnitInterval 0)
              halfUnitInterval : ℝ) := by
            rw [TNorm.coe_lukasiewicz, coe_halfUnitInterval]
            have hgt' : (1 / 2 : ℝ) < (TNorm.lukasiewicz.resid halfUnitInterval 0 : ℝ) := by
              rwa [← coe_halfUnitInterval, Subtype.coe_lt_coe]
            exact lt_max_of_lt_right (by linarith)
          have hle0 : (TNorm.lukasiewicz (TNorm.lukasiewicz.resid halfUnitInterval 0)
              halfUnitInterval : ℝ) ≤ ((0 : unitInterval) : ℝ) :=
            Subtype.coe_le_coe.mpr
              (TNorm.isResiduated_lukasiewicz.resid_mul_le halfUnitInterval 0)
          exact hmul.not_ge hle0
        · refine TNorm.lukasiewicz.le_resid_of_mul_le ?_
          rw [← Subtype.coe_le_coe, TNorm.coe_lukasiewicz, coe_halfUnitInterval]
          change max (0 : ℝ) (1 / 2 + 1 / 2 - 1) ≤ 0
          norm_num
      have h := T.resid_componentOrderIso_of_lt
        TNorm.isResiduated_lukasiewicz hq_id φ hφ hhalf0
      rwa [T.resid_apply, hφ0, hluk_res] at h
    have hL_comp : IsCompleteQLattice (alphaL Q) := alphaL_isCompleteQLattice Q
    let Θ := qTensor (dWeightOrder (alphaL Q)) hD tQ (yonedaDWeight (alphaL Q) tQ)
    have hΘ_le_pQ : ∀ u ∈ idealOfForwardCauchy (alphaL Q) hL_comp Θ, u.val ≤ pQ := by
      intro u hu
      have h1 : (1 : Q) ≤ dWeightOrder (alphaL Q) Θ (yonedaDWeight (alphaL Q) pQ) := by
        rw [qTensor_spec, dWeightOrder_apply, yonedaDWeight_toWeight, yonedaDWeight_toWeight,
          weightOrder_yonedaWeight_yonedaWeight, alphaL_apply, one_le_rightMulResiduation_iff]
        exact mul_le_iff_le_rightMulResiduation.mp htQ_sq.le
      rw [dWeightOrder_eq_biInf_idealOfForwardCauchy hL_comp] at h1
      have hup := h1.trans (iInf₂_le u hu)
      rwa [yonedaDWeight_apply, alphaL_apply, one_le_rightMulResiduation_iff] at hup
    let Dp : Set (UnderlyingOrder (alphaL Q)) := {b : UnderlyingOrder (alphaL Q) | b.val < pQ}
    have hDp_ne : Dp.Nonempty := ⟨⟨⊥⟩, hpQ_pos⟩
    have hDp_dir : DirectedOn (· ≤ ·) Dp := fun b₁ hb₁ b₂ hb₂ ↦
      ⟨⟨b₁.val ⊔ b₂.val⟩, show b₁.val ⊔ b₂.val < pQ from sup_lt_iff.mpr ⟨hb₁, hb₂⟩,
        UnderlyingOrder.le_iff.mpr
          (by rw [alphaL_apply, one_le_rightMulResiduation_iff]; exact le_sup_left),
        UnderlyingOrder.le_iff.mpr
          (by rw [alphaL_apply, one_le_rightMulResiduation_iff]; exact le_sup_right)⟩
    let Ψ₂ := directedSetDWeight (alphaL Q) Dp hDp_ne hDp_dir
    have hΨ₂_ge : ∀ z : Q, pQ ≤ z → Ψ₂ z = pQ := fun z hpz ↦ by
      rw [directedSetDWeight_apply]
      have hterm : ∀ b ∈ Dp, alphaL Q z b.val = b.val := fun b hb ↦ by
        rw [alphaL_apply]
        exact resid_eq_of_lt_idempotent_le hpQ_id hb hpz
      apply le_antisymm
      · exact iSup₂_le fun b hb ↦ (hterm b hb).le.trans hb.le
      · by_contra! hlt
        obtain ⟨m, hsm, hmp⟩ := exists_between (Order.TNormQuantale.val_lt_val_iff.mpr hlt)
        have hm_lt : (⟨m⟩ : Q) < pQ := Order.TNormQuantale.val_lt_val_iff.mp hmp
        have hm_le : (⟨m⟩ : Q) ≤ ⨆ b ∈ Dp, alphaL Q z b.val :=
          le_iSup₂_of_le ⟨⟨m⟩⟩ hm_lt (hterm ⟨⟨m⟩⟩ hm_lt).ge
        exact not_lt_of_ge (Order.TNormQuantale.val_le_val_iff.mpr hm_le) hsm
    have hΘΨ₂ : dWeightOrder (alphaL Q) Θ Ψ₂ = tQ := by
      rw [qTensor_spec, dWeightOrder_apply, yonedaDWeight_toWeight, weightOrder_yonedaWeight]
      change tQ ⇨ᵣ Ψ₂ tQ = tQ
      rw [hΨ₂_ge tQ hpQ_lt_tQ.le, htQ_resid_pQ]
    by_cases hp_mem : (⟨pQ⟩ : UnderlyingOrder (alphaL Q)) ∈
        idealOfForwardCauchy (alphaL Q) hL_comp Θ
    · have hle : dWeightOrder (alphaL Q) Θ Ψ₂ ≤ pQ := by
        rw [dWeightOrder_eq_biInf_idealOfForwardCauchy hL_comp]
        exact (iInf₂_le ⟨pQ⟩ hp_mem).trans_eq (hΨ₂_ge pQ le_rfl)
      exact not_lt_of_ge (hΘΨ₂ ▸ hle) hpQ_lt_tQ
    · have h1_le : (1 : Q) ≤ dWeightOrder (alphaL Q) Θ Ψ₂ := by
        rw [dWeightOrder_eq_biInf_idealOfForwardCauchy hL_comp]
        refine le_iInf₂ fun u hu ↦ ?_
        have hu_lt : u.val < pQ := lt_of_le_of_ne (hΘ_le_pQ u hu) fun heq ↦
          hp_mem ((UnderlyingOrder.ext heq : u = ⟨pQ⟩) ▸ hu)
        rw [directedSetDWeight_apply]
        exact (alphaL Q).refl_ge_one u.val |>.trans (le_iSup₂_of_le u hu_lt le_rfl)
      rw [hΘΨ₂] at h1_le
      have htQ_lt_one : tQ < 1 := htQ_lt_qQ.trans_le (le_top.trans_eq tnormQuantale_one_eq_top.symm)
      exact not_lt_of_ge h1_le htQ_lt_one
  · exact hprod

/-- Necessary and sufficient condition for `D W` to be a complete `[0,1]`-lattice for every
complete `[0,1]`-lattice `W` in `Type u`: `T` satisfies Condition `(S)`. -/
theorem isCompleteQLattice_dWeightOrder_forall_iff (T : Order.ContinuousTNorm) :
    (∀ (W : Type u) (αW : QOrder (Order.TNormQuantale T.toTNorm) W),
      IsCompleteQLattice αW → IsCompleteQLattice (dWeightOrder αW)) ↔
      SatisfiesConditionS T := by
  refine ⟨fun hall ↦ ?_, fun hS _ _ hW ↦ dWeightOrder_isCompleteQLattice hS hW⟩
  let Q := Order.TNormQuantale T.toTNorm
  let αU := uliftQOrder.{u} (alphaL Q)
  have hup := (uliftQOrder_up_down_isQAdjunction.{u} (alphaL Q)).left_isQOrderPreserving
  have hdown := (uliftQOrder_down_up_isQAdjunction.{u} (alphaL Q)).left_isQOrderPreserving
  have hU_comp : IsCompleteQLattice αU :=
    retract_isCompleteQLattice (alphaL_isCompleteQLattice Q) hdown hup fun _ ↦ rfl
  have hD_retract : IsCompleteQLattice (dWeightOrder (alphaL Q)) :=
    retract_isCompleteQLattice (hall (ULift.{u} Q) αU hU_comp)
      (dWeightMap_isQOrderPreserving ULift.up hup)
      (dWeightMap_isQOrderPreserving ULift.down hdown)
      (fun Φ ↦ by
        rw [← dWeightMap_comp hup hdown Φ]
        exact dWeightMap_id Φ)
  exact (isCompleteQLattice_dWeightOrder_alphaL_iff T).mp hD_retract

end CompletenessOfDWeightOrder

/-! ### Free continuous `[0,1]`-lattices and Beck monadicity of `[0,1]-ConLat` -/

section MonadicityOverSet

variable {T : Order.ContinuousTNorm}

/-- Pushforward `dWeightMap f hf` of forward Cauchy weights along any `[0,1]`-order-preserving map
is `[0,1]`-Scott continuous. -/
theorem dWeightMap_isQScottContinuous {X : Type u} {Y : Type v}
    {αX : QOrder (Order.TNormQuantale T.toTNorm) X}
    {αY : QOrder (Order.TNormQuantale T.toTNorm) Y}
    (f : X → Y) (hf : IsQOrderPreserving αX αY f) :
    IsQScottContinuous (dWeightOrder αX) (dWeightOrder αY) (dWeightMap f hf) := by
  rw [isQScottContinuous_def]
  refine ⟨dWeightMap_isQOrderPreserving f hf, fun Φ ψ hψ ↦ ?_⟩
  have hψ_eq : ψ = dWeightJoin αX Φ :=
    hψ.unique (dWeightOrder_isSeparated αX) (isWeightedSup_dWeightOrder_dWeightJoin αX Φ)
  subst hψ_eq
  have hnat :
      dWeightMap f hf (dWeightJoin αX Φ) =
        dWeightJoin αY (dWeightMap (dWeightMap f hf) (dWeightMap_isQOrderPreserving f hf) Φ) := by
    apply ForwardCauchyWeight.ext; apply Weight.ext; funext y
    rw [dWeightMap_apply, dWeightJoin_apply, dWeightMap_apply]
    simp_rw [dWeightJoin_apply_eq_iSup αX Φ, iSup_mul_distrib_sort, dWeightOrder_apply,
      yonedaDWeight_toWeight, weightOrder_yonedaWeight]
    rw [iSup_comm]
    refine iSup_congr fun θ ↦ ?_
    change (⨆ x : X, (Φ θ * θ x) * αY y (f x)) = Φ θ * dWeightMap f hf θ y
    rw [dWeightMap_apply, mul_iSup_distrib_sort]
    exact iSup_congr fun x ↦ mul_assoc (Φ θ) (θ x) (αY y (f x))
  rw [hnat]
  exact isWeightedSup_dWeightOrder_dWeightJoin αY _

/-- Right unit law `m_X ∘ D(y_X) = id_{D X}` of the forward Cauchy weight monad `(D, m, y)`. -/
@[simp]
theorem dWeightJoin_dWeightMap_yonedaDWeight {X : Type u}
    (α : QOrder (Order.TNormQuantale T.toTNorm) X) (Φ : ForwardCauchyWeight α) :
    dWeightJoin α (dWeightMap (yonedaDWeight α) (yonedaDWeight_isQOrderPreserving α) Φ) = Φ := by
  apply ForwardCauchyWeight.ext; apply Weight.ext; funext x
  rw [dWeightJoin_apply, dWeightMap_apply]
  refine le_antisymm (iSup_le fun u ↦ ?_) ?_
  · rw [dWeightOrder_apply, yonedaDWeight_toWeight, yonedaDWeight_toWeight,
      weightOrder_yonedaWeight_yonedaWeight]
    exact isWeight_iff.mp Φ.toWeight.isWeight x u
  · refine le_iSup_of_le x ?_
    rw [dWeightOrder_apply, yonedaDWeight_toWeight, weightOrder_yonedaWeight_yonedaWeight]
    exact (mul_one (Φ.toWeight x)).symm.trans_le (mul_le_mul' le_rfl (α.refl_ge_one x))

/-- An enriched adjunction `l ⊣ r` lifts via `dWeightMap` to an enriched adjunction
`dWeightMap l ⊣ dWeightMap r` on spaces of forward Cauchy weights. -/
theorem IsQAdjunction.dWeightMap {X : Type u} {Y : Type v}
    {αX : QOrder (Order.TNormQuantale T.toTNorm) X}
    {αY : QOrder (Order.TNormQuantale T.toTNorm) Y}
    {l : X → Y} {r : Y → X} (hlr : IsQAdjunction αX αY l r) :
    IsQAdjunction (dWeightOrder αX) (dWeightOrder αY)
      (dWeightMap l hlr.left_isQOrderPreserving)
      (dWeightMap r hlr.right_isQOrderPreserving) := by
  refine isQAdjunction_iff_eq.mpr fun Θ Φ ↦ ?_
  have hpull :
      weightMap r hlr.right_isQOrderPreserving Φ.toWeight =
        weightPullback l hlr.left_isQOrderPreserving Φ.toWeight := by
    apply Weight.ext; funext x
    rw [weightMap_apply, weightPullback_apply]
    refine le_antisymm (iSup_le fun y ↦ ?_) ?_
    · rw [← isQAdjunction_iff_eq.mp hlr x y]
      exact isWeight_iff.mp Φ.toWeight.isWeight (l x) y
    · refine le_iSup_of_le (l x) ?_
      rw [← isQAdjunction_iff_eq.mp hlr x (l x)]
      exact (mul_one (Φ.toWeight (l x))).symm.trans_le
        (mul_le_mul' le_rfl (αY.refl_ge_one (l x)))
  rw [dWeightOrder_apply, dWeightMap_toWeight,
    isQAdjunction_iff_eq.mp (weightMap_weightPullback_isQAdjunction l hlr.left_isQOrderPreserving),
    ← hpull, ← dWeightMap_toWeight, ← dWeightOrder_apply]

/-- Power `([0,1], α_R)^S` serving as the free complete `[0,1]`-lattice on a set `S`. -/
noncomputable def freePowerAlphaR (T : Order.ContinuousTNorm) (S : Type u) :
    QOrder (Order.TNormQuantale T.toTNorm) (S → Order.TNormQuantale T.toTNorm) :=
  piQOrder fun _ : S ↦ alphaR (Order.TNormQuantale T.toTNorm)

theorem freePowerAlphaR_def (T : Order.ContinuousTNorm) (S : Type u) :
    freePowerAlphaR T S = piQOrder fun _ : S ↦ alphaR (Order.TNormQuantale T.toTNorm) := by
  rfl

@[simp, grind =]
theorem freePowerAlphaR_apply (T : Order.ContinuousTNorm) (S : Type u)
    (φ ψ : S → Order.TNormQuantale T.toTNorm) :
    freePowerAlphaR T S φ ψ = ⨅ s : S, ψ s ⇨ᵣ φ s := by
  rw [freePowerAlphaR_def, piQOrder_apply]
  exact iInf_congr fun s ↦ alphaR_apply (Order.TNormQuantale T.toTNorm) (φ s) (ψ s)

/-- For every set `S`, `([0,1], α_R)^S` is a complete `[0,1]`-lattice. -/
theorem freePowerAlphaR_isCompleteQLattice (T : Order.ContinuousTNorm) (S : Type u) :
    IsCompleteQLattice (freePowerAlphaR T S) :=
  piQOrder_isCompleteQLattice fun _ : S ↦
    alphaR_isCompleteQLattice (Order.TNormQuantale T.toTNorm)

/-- Characteristic basis vector `δ_s : S → [0,1]` taking `1` at `s` and `⊥` elsewhere. -/
noncomputable def freeBasisVec (T : Order.ContinuousTNorm) (S : Type u) (s : S) :
    S → Order.TNormQuantale T.toTNorm := by
  classical
  exact fun t ↦ if t = s then 1 else ⊥

theorem freeBasisVec_def (T : Order.ContinuousTNorm) (S : Type u) (s t : S) :
    freeBasisVec T S s t =
      (let _ := Classical.propDecidable (t = s); if t = s then 1 else ⊥) := by
  rfl

@[simp]
theorem freeBasisVec_self (T : Order.ContinuousTNorm) (S : Type u) (s : S) :
    freeBasisVec T S s s = 1 := by
  classical
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

@[simp]
theorem freeBasisVec_of_ne (T : Order.ContinuousTNorm) (S : Type u) {s t : S} (h : t ≠ s) :
    freeBasisVec T S s t = ⊥ := by
  classical
  exact ite_eq_right_iff.mpr fun hts ↦ absurd hts h

/-- Representability identity in `([0,1], α_R)^S`: `⨅ t, δ_s t ⇨ᵣ φ t = φ s`. -/
@[simp]
theorem iInf_freeBasisVec_rightMulResiduation (T : Order.ContinuousTNorm) (S : Type u)
    (φ : S → Order.TNormQuantale T.toTNorm) (s : S) :
    (⨅ t : S, freeBasisVec T S s t ⇨ᵣ φ t) = φ s := by
  apply le_antisymm
  · exact (iInf_le (fun t : S ↦ freeBasisVec T S s t ⇨ᵣ φ t) s).trans_eq
      (by rw [freeBasisVec_self, one_rightMulResiduation])
  · refine le_iInf fun t ↦ ?_
    by_cases hts : t = s
    · subst hts; rw [freeBasisVec_self, one_rightMulResiduation]
    · rw [freeBasisVec_of_ne T S hts]
      exact mul_le_iff_le_rightMulResiduation.mp (by rw [quantale_bot_mul]; exact bot_le)

/-- Representability identity in `([0,1], α_R)^S`: `freePowerAlphaR T S φ (δ_s) = φ s`. -/
theorem freePowerAlphaR_freeBasisVec (T : Order.ContinuousTNorm) (S : Type u)
    (φ : S → Order.TNormQuantale T.toTNorm) (s : S) :
    freePowerAlphaR T S φ (freeBasisVec T S s) = φ s := by
  rw [freePowerAlphaR_apply]
  exact iInf_freeBasisVec_rightMulResiduation T S φ s

/-- Explicit free continuous `[0,1]`-lattice `D(([0,1], α_R)^S)` on a set `S : Type u` when `T`
satisfies Condition `(S)`. -/
@[expose] noncomputable def freeConLatObj (T : Order.ContinuousTNorm) (hS : SatisfiesConditionS T)
    (S : Type u) : ConLatCat.{u} T :=
  ⟨ForwardCauchyWeight (freePowerAlphaR T S),
    dWeightOrder (freePowerAlphaR T S),
    dWeightOrder_isContinuousUnitLattice hS (freePowerAlphaR_isCompleteQLattice T S)⟩

/-- Universal unit map `η_S : S → freeConLatObj T hS S` sending `s` to `yonedaDWeight (δ_s)`. -/
noncomputable def freeConLatUnit (T : Order.ContinuousTNorm) (hS : SatisfiesConditionS T)
    (S : Type u) (s : S) : freeConLatObj T hS S :=
  yonedaDWeight (freePowerAlphaR T S) (freeBasisVec T S s)

theorem freeConLatUnit_def (T : Order.ContinuousTNorm) (hS : SatisfiesConditionS T)
    (S : Type u) (s : S) :
    (freeConLatUnit T hS S s : ForwardCauchyWeight (freePowerAlphaR T S)) =
      yonedaDWeight (freePowerAlphaR T S) (freeBasisVec T S s) := by
  rfl

/-- Universal extension `D(([0,1], α_R)^S) ⟶ Y` in `[0,1]-ConLat` of a set map `f : S → Y`. -/
@[expose] noncomputable def freeConLatDesc (T : Order.ContinuousTNorm) (hS : SatisfiesConditionS T)
    {S : Type u} {Y : ConLatCat.{u} T} (f : S → Y) : freeConLatObj T hS S ⟶ Y :=
  let Lf : Y → (S → Order.TNormQuantale T.toTNorm) := fun y s ↦ Y.str y (f s)
  let hf : (S → Order.TNormQuantale T.toTNorm) → Y := fun w ↦
    qSetInf Y.str Y.isCompleteQLattice
      (Set.range fun s : S ↦ qCotensor Y.str Y.isCompleteQLattice (w s) (f s))
  have hLh : IsQAdjunction Y.str (freePowerAlphaR T S) Lf hf :=
    isQAdjunction_iff_eq.mpr fun y w ↦ by
      rw [freePowerAlphaR_apply, hom_qSetInf]
      refine le_antisymm ?_ ?_
      · refine le_iInf₂ fun z ⟨s, hs⟩ ↦ ?_
        subst hs
        exact (iInf_le (fun t : S ↦ w t ⇨ᵣ Y.str y (f t)) s).trans_eq
          (qCotensor_spec _ _ _ _ _).symm
      · refine le_iInf fun s ↦ ?_
        exact (iInf₂_le (qCotensor Y.str Y.isCompleteQLattice (w s) (f s))
          (Set.mem_range_self s)).trans_eq (qCotensor_spec _ _ _ _ _)
  { toFun := fun Φ ↦
      dSup Y.str Y.isUnitDomain.isDCocomplete (dWeightMap hf hLh.right_isQOrderPreserving Φ)
    scottContinuous' := (dSup_isQScottContinuous Y.isUnitDomain.isDCocomplete).comp
      (dWeightMap_isQScottContinuous hf hLh.right_isQOrderPreserving)
    hasLeftAdjoint' :=
      ⟨dWeightMap Lf hLh.left_isQOrderPreserving ∘ unitDomainDWeight Y.isUnitDomain,
        (unitDomainDWeight_isQAdjunction Y.isUnitDomain).comp hLh.dWeightMap⟩ }

/-- Evaluating `freeConLatDesc T hS f` along `freeConLatUnit T hS S` recovers `f`. -/
@[simp]
theorem freeConLatDesc_unit (T : Order.ContinuousTNorm) (hS : SatisfiesConditionS T)
    {S : Type u} {Y : ConLatCat.{u} T} (f : S → Y) (s : S) :
    (freeConLatDesc T hS f).toFun (freeConLatUnit T hS S s) = f s := by
  let Lf : Y → (S → Order.TNormQuantale T.toTNorm) := fun y t ↦ Y.str y (f t)
  let hf : (S → Order.TNormQuantale T.toTNorm) → Y := fun w ↦
    qSetInf Y.str Y.isCompleteQLattice
      (Set.range fun t : S ↦ qCotensor Y.str Y.isCompleteQLattice (w t) (f t))
  have hLh : IsQAdjunction Y.str (freePowerAlphaR T S) Lf hf :=
    isQAdjunction_iff_eq.mpr fun y w ↦ by
      rw [freePowerAlphaR_apply, hom_qSetInf]
      refine le_antisymm ?_ ?_
      · refine le_iInf₂ fun z ⟨t, ht⟩ ↦ ?_
        subst ht
        exact (iInf_le (fun r : S ↦ w r ⇨ᵣ Y.str y (f r)) t).trans_eq
          (qCotensor_spec _ _ _ _ _).symm
      · refine le_iInf fun t ↦ ?_
        exact (iInf₂_le (qCotensor Y.str Y.isCompleteQLattice (w t) (f t))
          (Set.mem_range_self t)).trans_eq (qCotensor_spec _ _ _ _ _)
  change dSup Y.str Y.isUnitDomain.isDCocomplete
    (dWeightMap hf hLh.right_isQOrderPreserving
      (yonedaDWeight (freePowerAlphaR T S) (freeBasisVec T S s))) = f s
  rw [dWeightMap_yonedaDWeight, dSup_yonedaDWeight Y.isSeparated Y.isUnitDomain.isDCocomplete]
  have hhom : ∀ y : Y, Y.str y (hf (freeBasisVec T S s)) = Y.str y (f s) := fun y ↦ by
    rw [← isQAdjunction_iff_eq.mp hLh y (freeBasisVec T S s)]
    exact freePowerAlphaR_freeBasisVec T S (Lf y) s
  exact QOrder.isSeparated_iff.mp Y.isSeparated
    (hhom _ ▸ Y.str.refl_ge_one _) ((hhom _).symm ▸ Y.str.refl_ge_one _)

/-- Uniqueness of the extension `freeConLatDesc T hS f` in `[0,1]-ConLat`. -/
theorem freeConLatDesc_unique (T : Order.ContinuousTNorm) (hS : SatisfiesConditionS T)
    {S : Type u} {Y : ConLatCat.{u} T} {f : S → Y} (k : freeConLatObj T hS S ⟶ Y)
    (hk : ∀ s : S, k.toFun (freeConLatUnit T hS S s) = f s) :
    k = freeConLatDesc T hS f := by
  let W := freePowerAlphaR T S
  have hW : IsCompleteQLattice W := freePowerAlphaR_isCompleteQLattice T S
  obtain ⟨kL, hkL⟩ := k.hasLeftAdjoint
  have hky_adj : IsQAdjunction Y.str W
      (dSup W hW.isQCocomplete.isDCocomplete ∘ kL) (k.toFun ∘ yonedaDWeight W) :=
    hkL.comp (dSup_isQAdjunction W hW.isQCocomplete.isDCocomplete)
  have hw_rep : ∀ w : S → Order.TNormQuantale T.toTNorm,
      w = qSetInf W hW
        (Set.range fun s : S ↦ qCotensor W hW (w s) (freeBasisVec T S s)) := fun w ↦ by
    have hhom : ∀ φ : S → Order.TNormQuantale T.toTNorm,
        W φ w = W φ (qSetInf W hW
          (Set.range fun s : S ↦ qCotensor W hW (w s) (freeBasisVec T S s))) := fun φ ↦ by
      rw [hom_qSetInf, freePowerAlphaR_apply]
      refine le_antisymm
        (le_iInf₂ fun u ⟨s, hs⟩ ↦ by
          subst hs
          exact (iInf_le (fun t : S ↦ w t ⇨ᵣ φ t) s).trans_eq
            (by rw [qCotensor_spec, freePowerAlphaR_freeBasisVec]))
        (le_iInf fun s ↦
          (iInf₂_le (qCotensor W hW (w s) (freeBasisVec T S s)) (Set.mem_range_self s)).trans_eq
            (by rw [qCotensor_spec, freePowerAlphaR_freeBasisVec]))
    exact QOrder.isSeparated_iff.mp hW.isSeparated
      (hhom w ▸ W.refl_ge_one w) ((hhom _).symm ▸ W.refl_ge_one _)
  let hf : (S → Order.TNormQuantale T.toTNorm) → Y := fun w ↦
    qSetInf Y.str Y.isCompleteQLattice
      (Set.range fun s : S ↦ qCotensor Y.str Y.isCompleteQLattice (w s) (f s))
  have hky_eq : ∀ w : S → Order.TNormQuantale T.toTNorm,
      k.toFun (yonedaDWeight W w) = hf w := fun w ↦ by
    have lhs : k.toFun (yonedaDWeight W w) =
        (k.toFun ∘ yonedaDWeight W)
          (qSetInf W hW (Set.range fun s : S ↦ qCotensor W hW (w s) (freeBasisVec T S s))) :=
      congrArg (k.toFun ∘ yonedaDWeight W) (hw_rep w)
    rw [rightAdjoint_map_qSetInf hW Y.isCompleteQLattice hky_adj] at lhs
    have himg : (k.toFun ∘ yonedaDWeight W) ''
        (Set.range fun s : S ↦ qCotensor W hW (w s) (freeBasisVec T S s)) =
        Set.range fun s : S ↦ qCotensor Y.str Y.isCompleteQLattice (w s) (f s) := by
      ext z; simp only [Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
        refine ⟨s, ?_⟩
        have hmap := hky_adj.map_qCotensor Y.isCompleteQLattice hW (w s) (freeBasisVec T S s)
        exact (hmap.trans (congrArg (qCotensor Y.str Y.isCompleteQLattice (w s)) (hk s))).symm
      · rintro ⟨s, rfl⟩
        refine ⟨qCotensor W hW (w s) (freeBasisVec T S s), ⟨s, rfl⟩, ?_⟩
        have hmap := hky_adj.map_qCotensor Y.isCompleteQLattice hW (w s) (freeBasisVec T S s)
        exact hmap.trans (congrArg (qCotensor Y.str Y.isCompleteQLattice (w s)) (hk s))
    rwa [himg] at lhs
  refine ConLatCat.hom_ext fun (Φ : ForwardCauchyWeight W) ↦ ?_
  have hΦ_sup : IsWeightedSup (dWeightOrder W)
      (dWeightMap (yonedaDWeight W) (yonedaDWeight_isQOrderPreserving W) Φ).toWeight Φ := by
    have h := isWeightedSup_dWeightOrder_dWeightJoin W
      (dWeightMap (yonedaDWeight W) (yonedaDWeight_isQOrderPreserving W) Φ)
    rwa [dWeightJoin_dWeightMap_yonedaDWeight W Φ] at h
  have hk_sc : IsQScottContinuous (dWeightOrder W) Y.str k.toFun := k.scottContinuous
  have hk_sc2 := (isQScottContinuous_def (dWeightOrder W) Y.str k.toFun ▸ hk_sc).2
  have hkΦ := (hk_sc2 _ Φ hΦ_sup).eq_dSup Y.isSeparated Y.isUnitDomain.isDCocomplete
  have hk_pres : IsQOrderPreserving (dWeightOrder W) Y.str k.toFun := k.isQOrderPreserving
  rw [← dWeightMap_comp (yonedaDWeight_isQOrderPreserving W) hk_pres Φ] at hkΦ
  refine hkΦ.trans ?_
  dsimp [freeConLatDesc]
  congr 1
  apply ForwardCauchyWeight.ext; apply Weight.ext; funext y
  rw [dWeightMap_toWeight, dWeightMap_toWeight, weightMap_apply, weightMap_apply]
  exact iSup_congr fun w ↦ congrArg (Φ.toWeight w * Y.str y ·) (hky_eq w)

/-- Free continuous `[0,1]`-lattice functor `Type u ⥤ ConLatCat.{u} T` under Condition `(S)`. -/
@[expose] noncomputable def freeConLat (T : Order.ContinuousTNorm) (hS : SatisfiesConditionS T) :
    Type u ⥤ ConLatCat.{u} T where
  obj S := freeConLatObj T hS S
  map {S S'} u := freeConLatDesc T hS (fun s ↦ freeConLatUnit T hS S' (u s))
  map_id S := (freeConLatDesc_unique T hS (𝟙 (freeConLatObj T hS S)) fun _ ↦ rfl).symm
  map_comp {S S' S''} u v := (freeConLatDesc_unique T hS _ fun s ↦ by
    rw [ConLatCat.comp_toFun, freeConLatDesc_unit, freeConLatDesc_unit]; rfl).symm

@[simp]
theorem freeConLat_obj (T : Order.ContinuousTNorm) (hS : SatisfiesConditionS T) (S : Type u) :
    (freeConLat.{u} T hS).obj S = freeConLatObj T hS S := by
  rfl

theorem freeConLat_map (T : Order.ContinuousTNorm) (hS : SatisfiesConditionS T)
    {S S' : Type u} (u : S ⟶ S') :
    (freeConLat.{u} T hS).map u = freeConLatDesc T hS (fun s ↦ freeConLatUnit T hS S' (u s)) := by
  rfl

/-- Free–forgetful adjunction `freeConLat T hS ⊣ forgetConLat T` between `Type u` and
`ConLatCat.{u} T` under Condition `(S)`. -/
noncomputable def freeConLatAdjunction (T : Order.ContinuousTNorm) (hS : SatisfiesConditionS T) :
    freeConLat.{u} T hS ⊣ forgetConLat.{u} T :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun S Y ↦
        { toFun := fun k ↦ TypeCat.ofHom (fun s ↦ k.toFun (freeConLatUnit T hS S s))
          invFun := fun f ↦ freeConLatDesc T hS (fun s ↦ f s)
          left_inv := fun k ↦ (freeConLatDesc_unique T hS k fun _ ↦ rfl).symm
          right_inv := fun f ↦ by ext s; exact freeConLatDesc_unit T hS (fun t ↦ f t) s }
      homEquiv_naturality_left_symm := fun {S' S Y} u g ↦
        (freeConLatDesc_unique T hS
          ((freeConLat.{u} T hS).map u ≫ freeConLatDesc T hS (Y := Y) (fun t ↦ g t))
          fun s ↦
            ((ConLatCat.comp_toFun ((freeConLat.{u} T hS).map u)
                (freeConLatDesc T hS (Y := Y) (fun t ↦ g t)) (freeConLatUnit T hS S' s)).trans
              ((congrArg (freeConLatDesc T hS (Y := Y) (fun t ↦ g t)).toFun
                (freeConLatDesc_unit T hS (fun r ↦ freeConLatUnit T hS S (u r)) s)).trans
                (freeConLatDesc_unit T hS (Y := Y) (fun t ↦ g t) (u s))))).symm
      homEquiv_naturality_right := fun _ _ ↦ by ext s; rfl }

/-- Under Condition `(S)`, `forgetConLat T : ConLatCat.{u} T ⥤ Type u` is a right adjoint. -/
theorem isRightAdjoint_forgetConLat (T : Order.ContinuousTNorm) (hS : SatisfiesConditionS T) :
    (forgetConLat.{u} T).IsRightAdjoint :=
  (freeConLatAdjunction.{u} T hS).isRightAdjoint

/-- If the continuous t-norm `T` satisfies Condition `(S)`, then the category `[0,1]-ConLat` of
continuous `[0,1]`-lattices and `[0,1]`-Scott continuous right adjoints is monadic over `Type u`. -/
@[instance_reducible]
noncomputable def monadicRightAdjoint_forgetConLat (T : Order.ContinuousTNorm)
    (hS : SatisfiesConditionS T) :
    CategoryTheory.MonadicRightAdjoint (forgetConLat.{u} T) :=
  CategoryTheory.Monad.monadicOfCreatesGSplitCoequalizers (freeConLatAdjunction.{u} T hS)

end MonadicityOverSet

end Papers.arxiv_2102_02939
