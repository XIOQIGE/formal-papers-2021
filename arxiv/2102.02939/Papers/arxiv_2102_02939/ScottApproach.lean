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

public import Papers.arxiv_2102_02939.Cotopology
public import Papers.arxiv_2102_02939.UnitDomain
import Mathlib.Topology.Order.Monotone

/-!
# Scott `[0,1]`-Approach Structures, Sobriety of `[0,1]`-Domains, and Subbases

This module formalizes Scott closed weights on `[0,1]`-ordered sets over a continuous t-norm,
their characterization via suprema of forward Cauchy weights, the strong Scott `[0,1]`-cotopology
`σ(α)` and Scott `[0,1]`-approach structure `Σ X = ζ(σ(α))`, Scott closure of singleton crisp
indicators via Yoneda weights, `[0,1]`-Scott continuity of residuation maps `x ↦ x ⇨ᵣ p`, the full
and faithful Scott approach functor `Σ : [0,1]-Ord^↑ ⥤ [0,1]-App` with `Ω(Σ X) = X`, the
identification `Σ([0,1], α_R) = K`, irreducible closed fuzzy sets and sober `[0,1]`-cotopological
and `[0,1]`-approach spaces (together with `D`-cocompleteness of their specialization orders), the
way-below formula for Scott closure on `[0,1]`-domains, sobriety of `Σ X` for every `[0,1]`-domain
`X`, `[0,1]`-Scott continuity of `w(x, -)`, and the way-below residuation subbasis for the closed
fuzzy sets of `Σ X`. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_02939

open CategoryTheory
open scoped Quantale Topology

universe u v

/-! ### Quantitative helpers over continuous t-norms -/

section Helpers

variable {T : Order.ContinuousTNorm}

private theorem mul_le_left_tnorm (a b : Order.TNormQuantale T.toTNorm) : a * b ≤ a :=
  (mul_le_mul' le_rfl (le_top.trans_eq tnormQuantale_one_eq_top.symm)).trans_eq (mul_one a)

private theorem rightMulResiduation_mono_right_q {Q : Type*} [CommMonoid Q] [CompleteLattice Q]
    [IsQuantale Q] {p r₁ r₂ : Q} (h : r₁ ≤ r₂) : p ⇨ᵣ r₁ ≤ p ⇨ᵣ r₂ :=
  mul_le_iff_le_rightMulResiduation.mp
    (((mul_le_iff_le_rightMulResiduation (p := p) (q := p ⇨ᵣ r₁) (r := r₁)).mpr le_rfl).trans h)

private theorem rightMulResiduation_anti_left_q {Q : Type*} [CommMonoid Q] [CompleteLattice Q]
    [IsQuantale Q] {p₁ p₂ r : Q} (h : p₁ ≤ p₂) : p₂ ⇨ᵣ r ≤ p₁ ⇨ᵣ r :=
  mul_le_iff_le_rightMulResiduation.mp
    ((mul_le_mul' h le_rfl).trans
      ((mul_le_iff_le_rightMulResiduation (p := p₂) (q := p₂ ⇨ᵣ r) (r := r)).mpr le_rfl))

private theorem rightMulResiduation_swap_q {Q : Type*} [CommMonoid Q] [CompleteLattice Q]
    [IsQuantale Q] (p q r : Q) : p ⇨ᵣ (q ⇨ᵣ r) = q ⇨ᵣ (p ⇨ᵣ r) := by
  rw [← mul_rightMulResiduation, mul_comm, mul_rightMulResiduation]

private theorem subOrder_one_le_iff_le {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    {X : Type*} {φ ψ : X → Q} :
    (1 : Q) ≤ subOrder Q X φ ψ ↔ φ ≤ ψ := by
  rw [subOrder_apply, le_iInf_iff]
  exact forall_congr' fun _ ↦ one_le_rightMulResiduation_iff

private theorem mul_sInf_tnorm {S : Set (Order.TNormQuantale T.toTNorm)}
    (p : Order.TNormQuantale T.toTNorm) (hS : S.Nonempty) :
    p * sInf S = sInf ((fun q ↦ p * q) '' S) := by
  apply Order.TNormQuantale.ext
  rw [Order.TNormQuantale.val_mul, Order.TNormQuantale.val_sInf, Order.TNormQuantale.val_sInf]
  change T.toTNorm p.val (⨅ a ∈ S, a.val) = ⨅ b ∈ (fun q ↦ p * q) '' S, b.val
  have him : (⨅ a ∈ S, a.val) = sInf (Order.TNormQuantale.val '' S) := sInf_image.symm
  rw [him, T.coe_toTNorm, T.mul_sInf p.val (hS.image Order.TNormQuantale.val)]
  exact le_antisymm
    (le_iInf₂ fun _ ⟨q, hq, hqb⟩ ↦ hqb ▸ iInf₂_le q.val (Set.mem_image_of_mem _ hq))
    (le_iInf₂ fun _ ⟨q, hq, hqa⟩ ↦ hqa ▸ iInf₂_le (p * q) (Set.mem_image_of_mem _ hq))

private theorem mul_biInf_ge {I : Type*} [Preorder I] (p : Order.TNormQuantale T.toTNorm) (i : I)
    (g : I → Order.TNormQuantale T.toTNorm) :
    p * (⨅ (j : I) (_ : i ≤ j), g j) = ⨅ (j : I) (_ : i ≤ j), p * g j := by
  let S : Set (Order.TNormQuantale T.toTNorm) := g '' Set.Ici i
  have hS : S.Nonempty := ⟨g i, i, Set.mem_Ici.mpr le_rfl, rfl⟩
  have h1 : (⨅ (j : I) (_ : i ≤ j), g j) = sInf S := by
    rw [sInf_image]; rfl
  have h2 : (⨅ (j : I) (_ : i ≤ j), p * g j) = sInf ((fun q ↦ p * q) '' S) := by
    rw [Set.image_image, sInf_image]; rfl
  rw [h1, h2, mul_sInf_tnorm p hS]

private theorem isQAdjunction_preserves_isWeightedSup {Q : Type*} [CommMonoid Q]
    [CompleteLattice Q] [IsQuantale Q] {X : Type*} {Y : Type*} {αX : QOrder Q X}
    {αY : QOrder Q Y} {f : X → Y} {g : Y → X} (hfg : IsQAdjunction αX αY f g) {φ : Weight αX}
    {a : X} (ha : IsWeightedSup αX φ a) :
    IsWeightedSup αY (weightMap f hfg.left_isQOrderPreserving φ) (f a) := by
  rw [isWeightedSup_iff]
  intro b
  have hyon : yonedaWeight αX (g b) =
      weightPullback f hfg.left_isQOrderPreserving (yonedaWeight αY b) := by
    apply Weight.ext; funext z
    rw [yonedaWeight_apply, weightPullback_apply, yonedaWeight_apply,
      isQAdjunction_iff_eq.mp hfg z b]
  rw [isQAdjunction_iff_eq.mp hfg a b, isWeightedSup_iff.mp ha (g b), hyon,
    ← isQAdjunction_iff_eq.mp
      (weightMap_weightPullback_isQAdjunction f hfg.left_isQOrderPreserving)]

end Helpers

/-! ### Scott closed weights and the Scott `[0,1]`-approach structure -/

section ScottApproachStructure

variable {T : Order.ContinuousTNorm} {X : Type u} {Y : Type v}

/-- A weight `φ` of a `[0,1]`-ordered set `(X, α)` is Scott closed if `φ : X → ([0,1], α_R)` is
`[0,1]`-Scott continuous. -/
def IsScottClosedWeight (α : QOrder (Order.TNormQuantale T.toTNorm) X) (φ : Weight α) : Prop :=
  IsQScottContinuous α (alphaR (Order.TNormQuantale T.toTNorm)) φ

theorem isScottClosedWeight_def (α : QOrder (Order.TNormQuantale T.toTNorm) X) (φ : Weight α) :
    IsScottClosedWeight α φ = IsQScottContinuous α (alphaR (Order.TNormQuantale T.toTNorm)) φ := by
  rfl

/-- Characterization of Scott closed weights via suprema of forward Cauchy weights: `φ` is Scott
closed if and only if `sub_X(λ, φ) = φ a` whenever `a` is a weighted supremum of a forward Cauchy
weight `λ`. -/
@[simp, grind =] theorem isScottClosedWeight_iff (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (φ : Weight α) :
    IsScottClosedWeight α φ ↔
      ∀ (μ : ForwardCauchyWeight α) (a : X),
        IsWeightedSup α μ.toWeight a →
          subOrder (Order.TNormQuantale T.toTNorm) X μ.toWeight φ = φ a := by
  let Q := Order.TNormQuantale T.toTNorm
  rw [isScottClosedWeight_def, isQScottContinuous_def]
  constructor
  · rintro ⟨hf, hsc⟩ μ a ha
    have h1 : IsWeightedSup (alphaR Q) (dWeightMap φ hf μ).toWeight (φ a) := hsc μ a ha
    have h2 :
        IsWeightedSup (alphaR Q) (dWeightMap φ hf μ).toWeight (subOrder Q X μ.toWeight φ) := by
      rw [dWeightMap_toWeight]
      exact isWeightedSup_alphaR_weightMap φ μ.toWeight
    exact h2.unique (alphaR_isSeparated Q) h1
  · intro h
    refine ⟨φ.isQOrderPreserving_alphaR, fun μ a ha ↦ ?_⟩
    rw [dWeightMap_toWeight, ← h μ a ha]
    exact isWeightedSup_alphaR_weightMap φ μ.toWeight

/-- On a separated `D`-cocomplete `[0,1]`-ordered set, a weight `φ` is Scott closed if and only if
`sub_X(λ, φ) = φ (dSup α hdc λ)` for every forward Cauchy weight `λ`. -/
theorem isScottClosedWeight_iff_dSup {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (hsep : α.IsSeparated) (hdc : IsDCocomplete α) (φ : Weight α) :
    IsScottClosedWeight α φ ↔
      ∀ μ : ForwardCauchyWeight α,
        subOrder (Order.TNormQuantale T.toTNorm) X μ.toWeight φ = φ (dSup α hdc μ) := by
  rw [isScottClosedWeight_iff]
  refine ⟨fun h μ ↦ h μ (dSup α hdc μ) (dSup_isWeightedSup α hdc μ), fun h μ a ha ↦ ?_⟩
  rw [ha.eq_dSup hsep hdc, h μ]

private theorem isScottClosedWeight_subOrder_le (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (φ μ : Weight α) {a : X} (ha : IsWeightedSup α μ a) :
    φ a ≤ subOrder (Order.TNormQuantale T.toTNorm) X μ φ := by
  rw [subOrder_apply]
  refine le_iInf fun z ↦ ?_
  have hz : μ z ≤ α z a := ha.le_hom z
  exact mul_le_iff_le_rightMulResiduation.mp <|
    (mul_comm (μ z) (φ a)).trans_le
      ((mul_le_mul' le_rfl hz).trans (isWeight_iff.mp φ.isWeight z a))

private theorem isScottClosedWeight_of_le (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (φ : Weight α)
    (hle : ∀ (μ : ForwardCauchyWeight α) (a : X),
      IsWeightedSup α μ.toWeight a →
        subOrder (Order.TNormQuantale T.toTNorm) X μ.toWeight φ ≤ φ a) :
    IsScottClosedWeight α φ :=
  (isScottClosedWeight_iff α φ).mpr fun μ a ha ↦
    le_antisymm (hle μ a ha) (isScottClosedWeight_subOrder_le α φ μ.toWeight ha)

private theorem scottClosed_bot (α : QOrder (Order.TNormQuantale T.toTNorm) X) :
    ∃ h : IsWeight α (crispIndicator (Order.TNormQuantale T.toTNorm) ⊥ Set.univ),
      IsScottClosedWeight α ⟨_, h⟩ := by
  let Q := Order.TNormQuantale T.toTNorm
  have hw : IsWeight α (crispIndicator Q ⊥ Set.univ) :=
    isWeight_iff.mpr fun _ _ ↦ by simp
  refine ⟨hw, isScottClosedWeight_of_le α ⟨_, hw⟩ fun μ a _ ↦ ?_⟩
  have h1 : (⨆ x : X, μ x) = (1 : Q) := isInhabitedWeight_iff.mp μ.isInhabited
  have hsub : subOrder Q X μ.toWeight (crispIndicator Q ⊥ Set.univ) = ⊥ := by
    rw [subOrder_apply]
    calc (⨅ x : X, μ.toWeight x ⇨ᵣ crispIndicator Q ⊥ Set.univ x)
        = ⨅ x : X, μ x ⇨ᵣ (⊥ : Q) := by simp
      _ = (⨆ x : X, μ x) ⇨ᵣ (⊥ : Q) := (iSup_rightMulResiduation (fun x : X ↦ μ x) ⊥).symm
      _ = (1 : Q) ⇨ᵣ ⊥ := by rw [h1]
      _ = ⊥ := one_rightMulResiduation ⊥
  change subOrder Q X μ.toWeight (crispIndicator Q ⊥ Set.univ) ≤ _
  rw [hsub]
  exact bot_le

private theorem scottClosed_sup (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    {φ ψ : X → Order.TNormQuantale T.toTNorm}
    (hφ : ∃ h : IsWeight α φ, IsScottClosedWeight α ⟨φ, h⟩)
    (hψ : ∃ h : IsWeight α ψ, IsScottClosedWeight α ⟨ψ, h⟩) :
    ∃ h : IsWeight α (φ ⊔ ψ), IsScottClosedWeight α ⟨φ ⊔ ψ, h⟩ := by
  rcases hφ with ⟨hwφ, hscφ⟩
  rcases hψ with ⟨hwψ, hscψ⟩
  let wφ : Weight α := ⟨φ, hwφ⟩
  let wψ : Weight α := ⟨ψ, hwψ⟩
  refine ⟨(wφ ⊔ wψ).isWeight, isScottClosedWeight_of_le α (wφ ⊔ wψ) fun μ a ha ↦ ?_⟩
  have hirr := isIrreducibleWeight_def α μ.toWeight ▸ μ.isIrreducible
  have hsup_eq : subOrder (Order.TNormQuantale T.toTNorm) X μ.toWeight (wφ ⊔ wψ : Weight α) =
      subOrder (Order.TNormQuantale T.toTNorm) X μ.toWeight wφ ⊔
        subOrder (Order.TNormQuantale T.toTNorm) X μ.toWeight wψ := by
    have h := hirr wφ wψ
    rw [weightOrder_eq_subOrder, weightOrder_eq_subOrder, weightOrder_eq_subOrder] at h
    exact h
  change subOrder (Order.TNormQuantale T.toTNorm) X μ.toWeight (wφ ⊔ wψ : Weight α) ≤ wφ a ⊔ wψ a
  rw [hsup_eq, (isScottClosedWeight_iff α wφ).mp hscφ μ a ha,
    (isScottClosedWeight_iff α wψ).mp hscψ μ a ha]

private theorem scottClosed_sInf (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    {S : Set (X → Order.TNormQuantale T.toTNorm)}
    (hS : ∀ φ ∈ S, ∃ h : IsWeight α φ, IsScottClosedWeight α ⟨φ, h⟩) :
    ∃ h : IsWeight α (sInf S), IsScottClosedWeight α ⟨sInf S, h⟩ := by
  have hw : IsWeight α (sInf S) := isWeight_iff.mpr fun x y ↦ by
    rw [sInf_apply, sInf_apply]
    exact le_iInf fun ⟨φ, hφS⟩ ↦
      (mul_le_mul' (iInf_le (fun f : S ↦ f.1 y) ⟨φ, hφS⟩) le_rfl).trans
        (isWeight_iff.mp (hS φ hφS).choose x y)
  refine ⟨hw, isScottClosedWeight_of_le α ⟨sInf S, hw⟩ fun μ a ha ↦ ?_⟩
  change subOrder (Order.TNormQuantale T.toTNorm) X μ.toWeight (sInf S) ≤ sInf S a
  rw [sInf_apply]
  refine le_iInf fun ⟨φ, hφS⟩ ↦ ?_
  rcases hS φ hφS with ⟨hwφ, hscφ⟩
  have hle : subOrder (Order.TNormQuantale T.toTNorm) X μ.toWeight (sInf S) ≤
      subOrder (Order.TNormQuantale T.toTNorm) X μ.toWeight φ := by
    rw [subOrder_apply, subOrder_apply]
    exact le_iInf fun z ↦ (iInf_le _ z).trans
      (rightMulResiduation_mono_right_q (sInf_le hφS z))
  exact hle.trans_eq ((isScottClosedWeight_iff α ⟨φ, hwφ⟩).mp hscφ μ a ha)

private theorem scottClosed_imp (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (p : Order.TNormQuantale T.toTNorm) {φ : X → Order.TNormQuantale T.toTNorm}
    (hφ : ∃ h : IsWeight α φ, IsScottClosedWeight α ⟨φ, h⟩) :
    ∃ h : IsWeight α (fun x ↦ p ⇨ᵣ φ x), IsScottClosedWeight α ⟨fun x ↦ p ⇨ᵣ φ x, h⟩ := by
  let Q := Order.TNormQuantale T.toTNorm
  rcases hφ with ⟨hwφ, hscφ⟩
  let wφ : Weight α := ⟨φ, hwφ⟩
  have hw : IsWeight α (fun x ↦ p ⇨ᵣ φ x) := isWeight_iff.mpr fun x y ↦
    mul_le_iff_le_rightMulResiduation.mp <| by
      calc p * ((p ⇨ᵣ φ y) * α x y)
          = (p * (p ⇨ᵣ φ y)) * α x y := (mul_assoc p (p ⇨ᵣ φ y) (α x y)).symm
        _ ≤ φ y * α x y := mul_le_mul' (mul_le_iff_le_rightMulResiduation.mpr le_rfl) le_rfl
        _ ≤ φ x := isWeight_iff.mp hwφ x y
  refine ⟨hw, isScottClosedWeight_of_le α ⟨fun x ↦ p ⇨ᵣ φ x, hw⟩ fun μ a ha ↦ ?_⟩
  have hswap : subOrder Q X μ.toWeight (fun x ↦ p ⇨ᵣ φ x) =
      p ⇨ᵣ subOrder Q X μ.toWeight wφ := by
    rw [subOrder_apply, subOrder_apply, rightMulResiduation_iInf]
    exact iInf_congr fun z ↦ rightMulResiduation_swap_q (μ.toWeight z) p (φ z)
  change subOrder Q X μ.toWeight (fun x ↦ p ⇨ᵣ φ x) ≤ p ⇨ᵣ φ a
  rw [hswap, (isScottClosedWeight_iff α wφ).mp hscφ μ a ha]

private theorem scottClosed_smul (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (p : Order.TNormQuantale T.toTNorm) {φ : X → Order.TNormQuantale T.toTNorm}
    (hφ : ∃ h : IsWeight α φ, IsScottClosedWeight α ⟨φ, h⟩) :
    ∃ h : IsWeight α (fun x ↦ p * φ x), IsScottClosedWeight α ⟨fun x ↦ p * φ x, h⟩ := by
  let Q := Order.TNormQuantale T.toTNorm
  rcases hφ with ⟨hwφ, hscφ⟩
  let wφ : Weight α := ⟨φ, hwφ⟩
  have hwp : IsWeight α (fun x ↦ p * φ x) := isWeight_iff.mpr fun x y ↦ by
    calc (p * φ y) * α x y = p * (φ y * α x y) := mul_assoc p (φ y) (α x y)
      _ ≤ p * φ x := mul_le_mul' le_rfl (isWeight_iff.mp hwφ x y)
  refine ⟨hwp, isScottClosedWeight_of_le α ⟨fun x ↦ p * φ x, hwp⟩ fun μ a ha ↦ ?_⟩
  obtain ⟨I, hPre, hNe, hDir, x, hx, hμ_eq⟩ := isForwardCauchyWeight_def α μ.toWeight ▸
    μ.isForwardCauchy
  let _ := hPre; let _ := hNe; let _ := hDir
  let c : I → Q := fun i₀ ↦ ⨅ (j : I) (_ : i₀ ≤ j) (l : I) (_ : j ≤ l), α (x j) (x l)
  have hc_sup : (⨆ i₀ : I, c i₀) = 1 := by
    rw [tnormQuantale_one_eq_top]
    exact isForwardCauchyNet_def α x ▸ hx
  set S := subOrder Q X μ.toWeight (fun z ↦ p * φ z) with hS_def
  have hφa : subOrder Q X μ.toWeight wφ = φ a := (isScottClosedWeight_iff α wφ).mp hscφ μ a ha
  have hci_le : ∀ i₀ : I, c i₀ * S ≤ p * φ a := fun i₀ ↦ by
    have hci_xj : ∀ j : I, i₀ ≤ j → c i₀ ≤ μ (x j) := fun j hij ↦ by
      have hval : μ (x j) = forwardCauchyWeightOfNet α x (x j) :=
        congrArg (fun w : Weight α ↦ w (x j)) hμ_eq
      rw [hval, forwardCauchyWeightOfNet_apply]
      exact (iInf₂_le j hij).trans (le_iSup (fun m : I ↦ ⨅ (l : I) (_ : m ≤ l), α (x j) (x l)) j)
    have hciS_xj : ∀ j : I, i₀ ≤ j → c i₀ * S ≤ p * φ (x j) := fun j hij ↦ by
      have hS_le : S ≤ μ.toWeight (x j) ⇨ᵣ (p * φ (x j)) := by
        rw [hS_def, subOrder_apply]
        exact iInf_le _ (x j)
      exact (mul_le_mul' (hci_xj j hij) hS_le).trans (mul_le_iff_le_rightMulResiduation.mpr le_rfl)
    have hinf_bound : (⨅ (j : I) (_ : i₀ ≤ j), φ (x j)) ≤ subOrder Q X μ.toWeight wφ := by
      rw [subOrder_apply]
      refine le_iInf fun z ↦ mul_le_iff_le_rightMulResiduation.mp ?_
      have hμz : μ.toWeight z = forwardCauchyWeightOfNet α x z :=
        congrArg (fun w : Weight α ↦ w z) hμ_eq
      change μ.toWeight z * (⨅ (j : I) (_ : i₀ ≤ j), φ (x j)) ≤ φ z
      rw [hμz, forwardCauchyWeightOfNet_apply, Quantale.iSup_mul_distrib]
      refine iSup_le fun i₁ ↦ ?_
      obtain ⟨k, hi₀k, hi₁k⟩ := directed_of (· ≤ ·) i₀ i₁
      calc (⨅ (j : I) (_ : i₁ ≤ j), α z (x j)) * (⨅ (j : I) (_ : i₀ ≤ j), φ (x j))
          ≤ α z (x k) * φ (x k) := mul_le_mul' (iInf₂_le k hi₁k) (iInf₂_le k hi₀k)
        _ = φ (x k) * α z (x k) := mul_comm _ _
        _ ≤ φ z := isWeight_iff.mp hwφ z (x k)
    calc c i₀ * S
        ≤ ⨅ (j : I) (_ : i₀ ≤ j), p * φ (x j) := le_iInf₂ hciS_xj
      _ = p * (⨅ (j : I) (_ : i₀ ≤ j), φ (x j)) := (mul_biInf_ge p i₀ (fun j ↦ φ (x j))).symm
      _ ≤ p * subOrder Q X μ.toWeight wφ := mul_le_mul' le_rfl hinf_bound
      _ = p * φ a := by rw [hφa]
  calc S = 1 * S := (one_mul S).symm
    _ = (⨆ i₀ : I, c i₀) * S := by rw [hc_sup]
    _ = ⨆ i₀ : I, c i₀ * S := Quantale.iSup_mul_distrib
    _ ≤ p * φ a := iSup_le hci_le

/-- The Scott `[0,1]`-cotopology `σ(α)` on a `[0,1]`-ordered set `(X, α)`, whose closed fuzzy sets
are the underlying functions of Scott closed weights of `α`. -/
def scottCotopology (α : QOrder (Order.TNormQuantale T.toTNorm) X) :
    QCotopology (Order.TNormQuantale T.toTNorm) X where
  isClosed := {φ : X → Order.TNormQuantale T.toTNorm |
    ∃ h : IsWeight α φ, IsScottClosedWeight α ⟨φ, h⟩}
  bot_mem := scottClosed_bot α
  sup_mem hφ hψ := scottClosed_sup α hφ hψ
  sInf_mem hS := scottClosed_sInf α hS
  imp_mem p _ hφ := scottClosed_imp α p hφ

theorem scottCotopology_isClosed (α : QOrder (Order.TNormQuantale T.toTNorm) X) :
    (scottCotopology α).isClosed =
      {φ : X → Order.TNormQuantale T.toTNorm |
        ∃ h : IsWeight α φ, IsScottClosedWeight α ⟨φ, h⟩} := by
  rfl

@[simp, grind =] theorem mem_scottCotopology_iff {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    {φ : X → Order.TNormQuantale T.toTNorm} :
    φ ∈ (scottCotopology α).isClosed ↔ ∃ h : IsWeight α φ, IsScottClosedWeight α ⟨φ, h⟩ := by
  rfl

/-- For every `[0,1]`-ordered set `(X, α)` over a continuous t-norm, the Scott `[0,1]`-cotopology
`σ(α)` is strong. -/
theorem scottCotopology_isStrong (α : QOrder (Order.TNormQuantale T.toTNorm) X) :
    (scottCotopology α).IsStrong :=
  QCotopology.isStrong_iff.mpr fun p _ hφ ↦ scottClosed_smul α p hφ

/-- The Scott `[0,1]`-approach structure `Σ X = ζ(σ(α))` of a `[0,1]`-ordered set `(X, α)`. -/
noncomputable def scottApproach (α : QOrder (Order.TNormQuantale T.toTNorm) X) :
    QApproachSpace (Order.TNormQuantale T.toTNorm) X :=
  cotopToApproach (scottCotopology α)

theorem scottApproach_def (α : QOrder (Order.TNormQuantale T.toTNorm) X) :
    scottApproach α = cotopToApproach (scottCotopology α) := by rfl

@[simp, grind =] theorem scottApproach_apply (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (x : X) (A : Set X) :
    scottApproach α x A =
      cotopClosure (scottCotopology α)
        (crispIndicator (Order.TNormQuantale T.toTNorm) 1 A) x := by
  rw [scottApproach_def, cotopToApproach_apply]

/-- Because `σ(α)` is strong, its associated cotopology `κ(Σ X)` coincides with `σ(α)`. -/
@[simp] theorem approachToCotop_scottApproach (α : QOrder (Order.TNormQuantale T.toTNorm) X) :
    approachToCotop (scottApproach α) = scottCotopology α :=
  approachToCotop_cotopToApproach_of_isStrong T (scottCotopology_isStrong α)

/-- Every Yoneda weight `X(-, a)` is Scott closed. -/
theorem yonedaWeight_isScottClosedWeight (α : QOrder (Order.TNormQuantale T.toTNorm) X) (a : X) :
    IsScottClosedWeight α (yonedaWeight α a) := by
  rw [isScottClosedWeight_iff]
  intro μ x hx
  rw [← weightOrder_eq_subOrder, ← isWeightedSup_iff.mp hx a, yonedaWeight_apply]

theorem yonedaWeight_mem_scottCotopology (α : QOrder (Order.TNormQuantale T.toTNorm) X) (a : X) :
    (yonedaWeight α a : X → Order.TNormQuantale T.toTNorm) ∈ (scottCotopology α).isClosed :=
  ⟨(yonedaWeight α a).isWeight, yonedaWeight_isScottClosedWeight α a⟩

/-- In the Scott `[0,1]`-cotopology `σ(α)`, the closure of the singleton crisp indicator `1_{a}` is
the Yoneda weight `X(-, a)`. -/
@[simp] theorem cotopClosure_scottCotopology_singleton
    (α : QOrder (Order.TNormQuantale T.toTNorm) X) (a : X) :
    cotopClosure (scottCotopology α) (crispIndicator (Order.TNormQuantale T.toTNorm) 1 {a}) =
      yonedaWeight α a := by
  let Q := Order.TNormQuantale T.toTNorm
  apply le_antisymm
  · refine cotopClosure_le_of_mem (yonedaWeight_mem_scottCotopology α a) fun x ↦ ?_
    by_cases hxa : x ∈ ({a} : Set X)
    · rw [crispIndicator_apply_of_mem Q hxa, Set.mem_singleton_iff.mp hxa, yonedaWeight_apply]
      exact α.refl_ge_one a
    · rw [crispIndicator_apply_of_notMem Q hxa]
      exact bot_le
  · rw [cotopClosure_def]
    refine le_sInf fun ψ hψ ↦ ?_
    rcases hψ with ⟨⟨hwψ, _⟩, h1ψ⟩
    have ha : (1 : Q) ≤ ψ a := by
      have h := h1ψ a
      rwa [crispIndicator_apply_of_mem Q (Set.mem_singleton a)] at h
    intro x
    rw [yonedaWeight_apply]
    calc α x a = 1 * α x a := (one_mul _).symm
      _ ≤ ψ a * α x a := mul_le_mul' ha le_rfl
      _ ≤ ψ x := isWeight_iff.mp hwψ x a

/-- For every `p : [0,1]`, the residuation map `x ↦ x ⇨ᵣ p` is a Scott closed weight of
`([0,1], α_L)`, i.e., `[0,1]`-Scott continuous from `([0,1], α_L)` to `([0,1], α_R)`. -/
theorem rightMulResiduation_isQScottContinuous_alphaL_alphaR
    (p : Order.TNormQuantale T.toTNorm) :
    IsQScottContinuous (alphaL (Order.TNormQuantale T.toTNorm))
      (alphaR (Order.TNormQuantale T.toTNorm)) (fun x ↦ x ⇨ᵣ p) := by
  let Q := Order.TNormQuantale T.toTNorm
  have h := yonedaWeight_isScottClosedWeight (alphaL Q) p
  rw [isScottClosedWeight_def] at h
  have hfun : (yonedaWeight (alphaL Q) p : Q → Q) = fun x ↦ x ⇨ᵣ p := by
    funext x
    rw [yonedaWeight_apply, alphaL_apply]
  rwa [hfun] at h

/-- A `[0,1]`-Scott continuous map induces a continuous map between Scott `[0,1]`-cotopologies. -/
theorem IsQScottContinuous.isCotopContinuous_scottCotopology
    {αX : QOrder (Order.TNormQuantale T.toTNorm) X}
    {αY : QOrder (Order.TNormQuantale T.toTNorm) Y} {f : X → Y}
    (hf : IsQScottContinuous αX αY f) :
    IsCotopContinuous (scottCotopology αX) (scottCotopology αY) f := by
  rw [isCotopContinuous_iff]
  rintro φ ⟨hwφ, hscφ⟩
  have hcomp : IsQScottContinuous αX (alphaR (Order.TNormQuantale T.toTNorm)) (φ ∘ f) :=
    hscφ.comp hf
  exact ⟨isWeight_iff_isQOrderPreserving_alphaR.mpr hcomp.isQOrderPreserving, hcomp⟩

/-- A `[0,1]`-Scott continuous map induces an approach-continuous map between Scott
`[0,1]`-approach spaces. -/
theorem IsQScottContinuous.isApproachContinuous_scottApproach
    {αX : QOrder (Order.TNormQuantale T.toTNorm) X}
    {αY : QOrder (Order.TNormQuantale T.toTNorm) Y} {f : X → Y}
    (hf : IsQScottContinuous αX αY f) :
    IsApproachContinuous (scottApproach αX) (scottApproach αY) f :=
  hf.isCotopContinuous_scottCotopology.isApproachContinuous

/-- The Scott `[0,1]`-approach functor `Σ : [0,1]-Ord^↑ ⥤ [0,1]-App`. -/
@[expose] noncomputable def sigmaFunctor (T : Order.ContinuousTNorm) :
    OrdUpCat.{u} T ⥤ QAppCat.{0, u} (Order.TNormQuantale T.toTNorm) where
  obj X := QAppCat.of (scottApproach X.str)
  map f := ⟨f.toFun, f.scottContinuous'.isApproachContinuous_scottApproach⟩
  map_id X := QAppCat.hom_ext fun x ↦ by
    rw [QAppCat.id_toFun]
    rfl
  map_comp f g := QAppCat.hom_ext fun x ↦ by
    rw [QAppCat.comp_toFun]
    rfl

@[simp] theorem sigmaFunctor_obj (T : Order.ContinuousTNorm) (X : OrdUpCat.{u} T) :
    (sigmaFunctor T).obj X = QAppCat.of (scottApproach X.str) := by
  rfl

/-- The specialization `[0,1]`-order of `Σ X` coincides with `X` (`Ω(Σ X) = X`). -/
@[simp] theorem specQOrder_scottApproach (α : QOrder (Order.TNormQuantale T.toTNorm) X) :
    specQOrder (scottApproach α) = α := by
  ext x y
  rw [specQOrder_apply, scottApproach_apply, cotopClosure_scottCotopology_singleton,
    yonedaWeight_apply]

/-- The Scott `[0,1]`-cotopology specialization order of `σ(α)` coincides with `α`. -/
@[simp] theorem cotopSpecQOrder_scottCotopology (α : QOrder (Order.TNormQuantale T.toTNorm) X) :
    cotopSpecQOrder (scottCotopology α) = α := by
  rw [cotopSpecQOrder_def, ← scottApproach_def, specQOrder_scottApproach]

/-- `Σ X` is separated if and only if the `[0,1]`-order `α` is separated. -/
theorem scottApproach_isSeparated_iff (α : QOrder (Order.TNormQuantale T.toTNorm) X) :
    (scottApproach α).IsSeparated ↔ α.IsSeparated := by
  rw [QApproachSpace.isSeparated_def, specQOrder_scottApproach]

/-- A map `f : X → Y` between `[0,1]`-ordered sets is `[0,1]`-Scott continuous if and only if it is
approach-continuous from `Σ X` to `Σ Y`. -/
theorem isQScottContinuous_iff_isApproachContinuous_scottApproach
    {αX : QOrder (Order.TNormQuantale T.toTNorm) X}
    {αY : QOrder (Order.TNormQuantale T.toTNorm) Y} {f : X → Y} :
    IsQScottContinuous αX αY f ↔ IsApproachContinuous (scottApproach αX) (scottApproach αY) f := by
  refine ⟨fun hf ↦ hf.isApproachContinuous_scottApproach, fun hf ↦ ?_⟩
  have hcot : IsCotopContinuous (scottCotopology αX) (scottCotopology αY) f := by
    rw [← approachToCotop_scottApproach αX, ← approachToCotop_scottApproach αY]
    exact hf.isCotopContinuous_approachToCotop
  have hpres : IsQOrderPreserving αX αY f := by
    rw [← specQOrder_scottApproach αX, ← specQOrder_scottApproach αY]
    exact hf.isQOrderPreserving
  rw [isQScottContinuous_def]
  refine ⟨hpres, fun μ a ha ↦ isWeightedSup_iff.mpr fun y ↦ ?_⟩
  have hy_closed : (yonedaWeight αY y : Y → Order.TNormQuantale T.toTNorm) ∈
      (scottCotopology αY).isClosed := yonedaWeight_mem_scottCotopology αY y
  obtain ⟨hw_pull, hsc_pull⟩ := isCotopContinuous_iff.mp hcot _ hy_closed
  have hpull_eq : (⟨yonedaWeight αY y ∘ f, hw_pull⟩ : Weight αX) =
      weightPullback f hpres (yonedaWeight αY y) := by
    apply Weight.ext; funext x
    exact (weightPullback_apply f hpres (yonedaWeight αY y) x).symm
  have hsc_wp : IsScottClosedWeight αX (weightPullback f hpres (yonedaWeight αY y)) :=
    hpull_eq ▸ hsc_pull
  have heval := (isScottClosedWeight_iff αX _).mp hsc_wp μ a ha
  rw [dWeightMap_toWeight,
    isQAdjunction_iff_eq.mp (weightMap_weightPullback_isQAdjunction f hpres),
    weightOrder_eq_subOrder, heval, weightPullback_apply, yonedaWeight_apply]

/-- A map `f : X → Y` between `[0,1]`-ordered sets is `[0,1]`-Scott continuous if and only if it is
cotopologically continuous from `σ(αX)` to `σ(αY)`. -/
theorem isQScottContinuous_iff_isCotopContinuous_scottCotopology
    {αX : QOrder (Order.TNormQuantale T.toTNorm) X}
    {αY : QOrder (Order.TNormQuantale T.toTNorm) Y} {f : X → Y} :
    IsQScottContinuous αX αY f ↔
      IsCotopContinuous (scottCotopology αX) (scottCotopology αY) f := by
  rw [isQScottContinuous_iff_isApproachContinuous_scottApproach]
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.isApproachContinuous⟩
  rw [← approachToCotop_scottApproach αX, ← approachToCotop_scottApproach αY]
  exact hf.isCotopContinuous_approachToCotop

/-- The Scott `[0,1]`-approach functor `Σ : [0,1]-Ord^↑ ⥤ [0,1]-App` is full and faithful. -/
noncomputable def sigmaFunctor_fullyFaithful (T : Order.ContinuousTNorm) :
    (sigmaFunctor.{u} T).FullyFaithful where
  preimage {_ _} g :=
    ⟨g.toFun, isQScottContinuous_iff_isApproachContinuous_scottApproach.mpr g.continuous_toFun⟩
  map_preimage {_ _} _ := QAppCat.hom_ext fun _ ↦ rfl
  preimage_map {_ _} _ := QScottHom.ext (funext fun _ ↦ rfl)

instance instFullSigmaFunctor (T : Order.ContinuousTNorm) : (sigmaFunctor.{u} T).Full :=
  (sigmaFunctor_fullyFaithful T).full

instance instFaithfulSigmaFunctor (T : Order.ContinuousTNorm) : (sigmaFunctor.{u} T).Faithful :=
  (sigmaFunctor_fullyFaithful T).faithful

/-- A map `φ : ([0,1], α_R) → ([0,1], α_R)` is `[0,1]`-Scott continuous if and only if it preserves
`α_R` and is right-continuous at every point of `[0,1]`. -/
theorem isQScottContinuous_alphaR_iff (T : Order.ContinuousTNorm)
    (φ : Order.TNormQuantale T.toTNorm → Order.TNormQuantale T.toTNorm) :
    IsQScottContinuous (alphaR (Order.TNormQuantale T.toTNorm))
        (alphaR (Order.TNormQuantale T.toTNorm)) φ ↔
      IsQOrderPreserving (alphaR (Order.TNormQuantale T.toTNorm))
          (alphaR (Order.TNormQuantale T.toTNorm)) φ ∧
        ∀ x : Order.TNormQuantale T.toTNorm, ContinuousWithinAt φ (Set.Ici x) x := by
  let Q := Order.TNormQuantale T.toTNorm
  let hCR : IsCompleteQLattice (alphaR Q) := alphaR_isCompleteQLattice Q
  let _instCL : CompleteLattice (UnderlyingOrder (alphaR Q)) :=
    UnderlyingOrder.completeLatticeOfIsCompleteQLattice hCR
  constructor
  · intro hsc
    have hf := hsc.isQOrderPreserving
    have hmono : Monotone φ := fun x y hxy ↦ by
      rw [← one_le_rightMulResiduation_iff] at hxy ⊢
      have hrel := isQOrderPreserving_iff.mp hf y x
      rw [alphaR_apply, alphaR_apply] at hrel
      exact hxy.trans hrel
    have hscott : ScottContinuous (UnderlyingOrder.mapOrderHom φ hf) :=
      (isQScottContinuous_iff_scottContinuous hCR hCR hf).mp hsc
    have hpres_Ioi : ∀ x : Q, (Set.Ioi x).Nonempty → φ (sInf (Set.Ioi x)) = sInf (φ '' Set.Ioi x) :=
      fun x hne ↦ by
        let D : Set (UnderlyingOrder (alphaR Q)) := {u | x < u.val}
        have hDne : D.Nonempty := by rcases hne with ⟨y, hy⟩; exact ⟨⟨y⟩, hy⟩
        have hDdir : DirectedOn (· ≤ ·) D := fun u₁ hu₁ u₂ hu₂ ↦ by
          have hlt : x < u₁.val ⊓ u₂.val := lt_inf_iff.mpr ⟨hu₁, hu₂⟩
          refine ⟨⟨u₁.val ⊓ u₂.val⟩, hlt, ?_, ?_⟩
          · change u₁ ≤ ⟨u₁.val ⊓ u₂.val⟩
            rw [UnderlyingOrder.le_iff, alphaR_apply, one_le_rightMulResiduation_iff]
            exact inf_le_left
          · change u₂ ≤ ⟨u₁.val ⊓ u₂.val⟩
            rw [UnderlyingOrder.le_iff, alphaR_apply, one_le_rightMulResiduation_iff]
            exact inf_le_right
        have hlub : IsLUB D ⟨sInf (Set.Ioi x)⟩ := by
          constructor
          · intro d hd
            rw [UnderlyingOrder.le_iff, alphaR_apply, one_le_rightMulResiduation_iff]
            exact sInf_le hd
          · intro b hb
            rw [UnderlyingOrder.le_iff, alphaR_apply, one_le_rightMulResiduation_iff]
            exact le_sInf fun y hy ↦
              one_le_rightMulResiduation_iff.mp
                (by simpa only [UnderlyingOrder.le_iff, alphaR_apply] using hb (a := ⟨y⟩) hy)
        have hflub := hscott hDne hDdir hlub
        refine le_antisymm ?_ ?_
        · refine le_sInf ?_
          rintro _ ⟨y, hy, rfl⟩
          exact hmono (sInf_le hy)
        · have hglb_le : (⟨sInf (φ '' Set.Ioi x)⟩ : UnderlyingOrder (alphaR Q)) ∈
              upperBounds (UnderlyingOrder.mapOrderHom φ hf '' D) := by
            rintro _ ⟨d, hd, rfl⟩
            rw [UnderlyingOrder.le_iff, UnderlyingOrder.mapOrderHom_apply_val, alphaR_apply,
              one_le_rightMulResiduation_iff]
            exact sInf_le ⟨d.val, hd, rfl⟩
          have hle := hflub.2 hglb_le
          rw [UnderlyingOrder.le_iff, UnderlyingOrder.mapOrderHom_apply_val, alphaR_apply,
            one_le_rightMulResiduation_iff] at hle
          exact hle
    refine ⟨hf, fun x ↦ ?_⟩
    rw [ContinuousWithinAt, tendsto_order]
    refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact hb.trans_le (hmono hy)
    · by_cases hIoi : (Set.Ioi x).Nonempty
      · have hle : x ≤ sInf (Set.Ioi x) := le_sInf fun y hy ↦ le_of_lt hy
        rcases eq_or_lt_of_le hle with heq | hlt
        · have hinf_lt : sInf (φ '' Set.Ioi x) < b := by rw [← hpres_Ioi x hIoi, ← heq]; exact hb
          rw [sInf_image, iInf_lt_iff] at hinf_lt
          rcases hinf_lt with ⟨a, ha⟩; rw [iInf_lt_iff] at ha; rcases ha with ⟨hxa, hφa⟩
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hxa)] with y hy
          exact (hmono (le_of_lt hy)).trans_lt hφa
        · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with
            y hy₁ hy₂
          have hyx : y = x := le_antisymm
            (not_lt.mp fun hxy : x < y ↦
              not_le_of_gt hy₂ (sInf_le (show y ∈ Set.Ioi x from hxy))) hy₁
          simpa [hyx] using hb
      · filter_upwards [self_mem_nhdsWithin] with y hy
        have hyx : y = x := le_antisymm (not_lt.mp fun hxy ↦ hIoi ⟨y, hxy⟩) hy
        simpa [hyx] using hb
  · rintro ⟨hf, hcont⟩
    have hmono : Monotone φ := fun x y hxy ↦ by
      rw [← one_le_rightMulResiduation_iff] at hxy ⊢
      have hrel := isQOrderPreserving_iff.mp hf y x
      rw [alphaR_apply, alphaR_apply] at hrel
      exact hxy.trans hrel
    rw [isQScottContinuous_iff_scottContinuous hCR hCR hf]
    intro D hDne _ u hu
    let A : Set Q := UnderlyingOrder.val '' D
    have hAne : A.Nonempty := hDne.image _
    have hu_eq : u.val = sInf A := by
      apply le_antisymm
      · refine le_sInf ?_
        rintro _ ⟨d, hd, rfl⟩
        have hdu := hu.1 hd
        rwa [UnderlyingOrder.le_iff, alphaR_apply, one_le_rightMulResiduation_iff] at hdu
      · have hlb : (⟨sInf A⟩ : UnderlyingOrder (alphaR Q)) ∈ upperBounds D := fun d hd ↦ by
          rw [UnderlyingOrder.le_iff, alphaR_apply, one_le_rightMulResiduation_iff]
          exact sInf_le ⟨d, hd, rfl⟩
        have hle := hu.2 hlb
        rwa [UnderlyingOrder.le_iff, alphaR_apply, one_le_rightMulResiduation_iff] at hle
    have hpres : φ (sInf A) = sInf (φ '' A) := by
      refine le_antisymm (le_sInf fun _ ⟨a, ha, hb⟩ ↦ hb ▸ hmono (sInf_le ha)) ?_
      have hne_nhds : Filter.NeBot (𝓝[A] (sInf A)) :=
        mem_closure_iff_nhdsWithin_neBot.mp (csInf_mem_closure hAne (OrderBot.bddBelow A))
      have htend : Filter.Tendsto φ (𝓝[A] (sInf A)) (𝓝 (φ (sInf A))) :=
        (hcont (sInf A)).mono fun a ha ↦ sInf_le ha
      exact (isClosed_Ici (a := sInf (φ '' A))).mem_of_tendsto htend
        (Filter.eventually_inf_principal.mpr <|
          Filter.Eventually.of_forall fun a ha ↦ sInf_le (Set.mem_image_of_mem φ ha))
    constructor
    · rintro _ ⟨d, hd, rfl⟩
      rw [UnderlyingOrder.le_iff, UnderlyingOrder.mapOrderHom_apply_val,
        UnderlyingOrder.mapOrderHom_apply_val, alphaR_apply, one_le_rightMulResiduation_iff, hu_eq]
      exact hmono (sInf_le ⟨d, hd, rfl⟩)
    · intro b hb
      rw [UnderlyingOrder.le_iff, UnderlyingOrder.mapOrderHom_apply_val, alphaR_apply,
        one_le_rightMulResiduation_iff, hu_eq, hpres]
      refine le_sInf ?_
      rintro _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩
      have hdb := hb ⟨d, hd, rfl⟩
      rwa [UnderlyingOrder.le_iff, UnderlyingOrder.mapOrderHom_apply_val, alphaR_apply,
        one_le_rightMulResiduation_iff] at hdb

/-- The Scott `[0,1]`-cotopology of `([0,1], α_R)` coincides with the cotopology of `K`. -/
theorem scottCotopology_alphaR_eq_approachToCotop_spaceK (T : Order.ContinuousTNorm) :
    scottCotopology (alphaR (Order.TNormQuantale T.toTNorm)) =
      approachToCotop (spaceK (Order.TNormQuantale T.toTNorm)) := by
  ext φ
  rw [mem_scottCotopology_iff, mem_approachToCotop_spaceK_iff T.toResiduatedTNorm φ]
  constructor
  · rintro ⟨_, hsc⟩
    rw [isScottClosedWeight_def, isQScottContinuous_alphaR_iff T] at hsc
    refine ⟨fun x y ↦ ?_, hsc.2⟩
    simpa only [alphaR_apply] using isQOrderPreserving_iff.mp hsc.1 x y
  · rintro ⟨hrel, hcont⟩
    have hf : IsQOrderPreserving (alphaR (Order.TNormQuantale T.toTNorm))
        (alphaR (Order.TNormQuantale T.toTNorm)) φ :=
      isQOrderPreserving_iff.mpr fun x y ↦ by simpa only [alphaR_apply] using hrel x y
    exact ⟨isWeight_iff_isQOrderPreserving_alphaR.mpr hf,
      (isQScottContinuous_alphaR_iff T φ).mpr ⟨hf, hcont⟩⟩

/-- The Scott `[0,1]`-approach structure on `([0,1], α_R)` coincides with `K` (`Σ([0,1], α_R) = K`).
-/
@[simp] theorem scottApproach_alphaR_eq_spaceK (T : Order.ContinuousTNorm) :
    scottApproach (alphaR (Order.TNormQuantale T.toTNorm)) =
      spaceK (Order.TNormQuantale T.toTNorm) := by
  rw [scottApproach_def, scottCotopology_alphaR_eq_approachToCotop_spaceK T,
    cotopToApproach_approachToCotop]

end ScottApproachStructure

/-! ### Sobriety of `[0,1]`-cotopological spaces, `[0,1]`-approach spaces, and `[0,1]`-domains -/

section Sobriety

variable {T : Order.ContinuousTNorm} {X : Type u}

/-- A closed fuzzy set `φ` of a `[0,1]`-cotopology `τ` is irreducible if `φ ∈ τ.isClosed` and
`sub_X(φ, ψ₁ ⊔ ψ₂) = sub_X(φ, ψ₁) ⊔ sub_X(φ, ψ₂)` for all closed fuzzy sets `ψ₁, ψ₂` of `τ`. -/
def IsIrreducibleCotopClosed (τ : QCotopology (Order.TNormQuantale T.toTNorm) X)
    (φ : X → Order.TNormQuantale T.toTNorm) : Prop :=
  φ ∈ τ.isClosed ∧
    ∀ ψ₁ ∈ τ.isClosed, ∀ ψ₂ ∈ τ.isClosed,
      subOrder (Order.TNormQuantale T.toTNorm) X φ (ψ₁ ⊔ ψ₂) =
        subOrder (Order.TNormQuantale T.toTNorm) X φ ψ₁ ⊔
          subOrder (Order.TNormQuantale T.toTNorm) X φ ψ₂

theorem isIrreducibleCotopClosed_def (τ : QCotopology (Order.TNormQuantale T.toTNorm) X)
    (φ : X → Order.TNormQuantale T.toTNorm) :
    IsIrreducibleCotopClosed τ φ =
      (φ ∈ τ.isClosed ∧
        ∀ ψ₁ ∈ τ.isClosed, ∀ ψ₂ ∈ τ.isClosed,
          subOrder (Order.TNormQuantale T.toTNorm) X φ (ψ₁ ⊔ ψ₂) =
            subOrder (Order.TNormQuantale T.toTNorm) X φ ψ₁ ⊔
              subOrder (Order.TNormQuantale T.toTNorm) X φ ψ₂) := by
  rfl

@[simp, grind =] theorem isIrreducibleCotopClosed_iff
    {τ : QCotopology (Order.TNormQuantale T.toTNorm) X}
    {φ : X → Order.TNormQuantale T.toTNorm} :
    IsIrreducibleCotopClosed τ φ ↔
      φ ∈ τ.isClosed ∧
        ∀ ψ₁ ∈ τ.isClosed, ∀ ψ₂ ∈ τ.isClosed,
          subOrder (Order.TNormQuantale T.toTNorm) X φ (ψ₁ ⊔ ψ₂) =
            subOrder (Order.TNormQuantale T.toTNorm) X φ ψ₁ ⊔
              subOrder (Order.TNormQuantale T.toTNorm) X φ ψ₂ := by
  rfl

/-- A `[0,1]`-cotopology `τ` on `X` is sober if every inhabited (`⨆ x, φ x = 1`) irreducible closed
fuzzy set `φ` is the closure of `1_{x}` for a unique `x : X`. -/
def IsSoberCotopology (τ : QCotopology (Order.TNormQuantale T.toTNorm) X) : Prop :=
  ∀ φ : X → Order.TNormQuantale T.toTNorm,
    IsIrreducibleCotopClosed τ φ →
      (⨆ x : X, φ x) = 1 →
        ∃! x : X, φ = cotopClosure τ (crispIndicator (Order.TNormQuantale T.toTNorm) 1 {x})

theorem isSoberCotopology_def (τ : QCotopology (Order.TNormQuantale T.toTNorm) X) :
    IsSoberCotopology τ =
      ∀ φ : X → Order.TNormQuantale T.toTNorm,
        IsIrreducibleCotopClosed τ φ →
          (⨆ x : X, φ x) = 1 →
            ∃! x : X,
              φ = cotopClosure τ (crispIndicator (Order.TNormQuantale T.toTNorm) 1 {x}) := by
  rfl

@[simp, grind =] theorem isSoberCotopology_iff
    {τ : QCotopology (Order.TNormQuantale T.toTNorm) X} :
    IsSoberCotopology τ ↔
      ∀ φ : X → Order.TNormQuantale T.toTNorm,
        IsIrreducibleCotopClosed τ φ →
          (⨆ x : X, φ x) = 1 →
            ∃! x : X,
              φ = cotopClosure τ (crispIndicator (Order.TNormQuantale T.toTNorm) 1 {x}) := by
  rfl

/-- A `[0,1]`-approach space `(X, δ)` is sober if its associated cotopology `κ(δ)` is sober. -/
def IsSoberApproach (δ : QApproachSpace (Order.TNormQuantale T.toTNorm) X) : Prop :=
  IsSoberCotopology (approachToCotop δ)

theorem isSoberApproach_def (δ : QApproachSpace (Order.TNormQuantale T.toTNorm) X) :
    IsSoberApproach δ = IsSoberCotopology (approachToCotop δ) := by rfl

@[simp, grind =] theorem isSoberApproach_iff
    {δ : QApproachSpace (Order.TNormQuantale T.toTNorm) X} :
    IsSoberApproach δ ↔ IsSoberCotopology (approachToCotop δ) := by rfl

private theorem subOrder_cotopClosure_left_eq {τ : QCotopology (Order.TNormQuantale T.toTNorm) X}
    (μ : X → Order.TNormQuantale T.toTNorm) {ψ : X → Order.TNormQuantale T.toTNorm}
    (hψ : ψ ∈ τ.isClosed) :
    subOrder (Order.TNormQuantale T.toTNorm) X (cotopClosure τ μ) ψ =
      subOrder (Order.TNormQuantale T.toTNorm) X μ ψ := by
  apply le_antisymm
  · rw [subOrder_apply, subOrder_apply]
    exact le_iInf fun z ↦ (iInf_le _ z).trans
      (rightMulResiduation_anti_left_q (le_cotopClosure τ μ z))
  · exact (subOrder_le_subOrder_cotopClosure τ μ ψ).trans_eq
      (by rw [mem_isClosed_iff_cotopClosure_eq.mp hψ])

private theorem subOrder_cotopClosure_singleton {τ : QCotopology (Order.TNormQuantale T.toTNorm) X}
    (a : X) {ψ : X → Order.TNormQuantale T.toTNorm} (hψ : ψ ∈ τ.isClosed) :
    subOrder (Order.TNormQuantale T.toTNorm) X
      (cotopClosure τ (crispIndicator (Order.TNormQuantale T.toTNorm) 1 {a})) ψ = ψ a := by
  rw [subOrder_cotopClosure_left_eq _ hψ, subOrder_crispIndicator_one, iInf_singleton]

/-- Every sober `[0,1]`-cotopological space is `T₀` (its specialization `[0,1]`-order is
separated). -/
theorem IsSoberCotopology.isT0Cotopology {τ : QCotopology (Order.TNormQuantale T.toTNorm) X}
    (hsob : IsSoberCotopology τ) : IsT0Cotopology τ := by
  let Q := Order.TNormQuantale T.toTNorm
  rw [isT0Cotopology_def, QOrder.isSeparated_iff]
  intro x y hxy hyx
  set clx := cotopClosure τ (crispIndicator Q 1 {x})
  set cly := cotopClosure τ (crispIndicator Q 1 {y})
  have hirr_x : IsIrreducibleCotopClosed τ clx :=
    ⟨cotopClosure_mem τ _, fun ψ₁ hψ₁ ψ₂ hψ₂ ↦ by
      rw [subOrder_cotopClosure_singleton x (τ.sup_mem hψ₁ hψ₂),
        subOrder_cotopClosure_singleton x hψ₁,
        subOrder_cotopClosure_singleton x hψ₂, Pi.sup_apply]⟩
  have hinh_x : (⨆ z : X, clx z) = 1 := by
    refine le_antisymm (le_top.trans_eq tnormQuantale_one_eq_top.symm) ?_
    calc (1 : Q) = crispIndicator Q 1 {x} x :=
          (crispIndicator_apply_of_mem Q (Set.mem_singleton x)).symm
      _ ≤ clx x := le_cotopClosure τ (crispIndicator Q 1 {x}) x
      _ ≤ ⨆ z : X, clx z := le_iSup clx x
  have hxy' : cly ≤ clx := by
    have hx_le : crispIndicator Q 1 {y} ≤ clx := fun z ↦ by
      by_cases hz : z ∈ ({y} : Set X)
      · rw [crispIndicator_apply_of_mem Q hz, Set.mem_singleton_iff.mp hz]
        rwa [cotopSpecQOrder_apply] at hyx
      · rw [crispIndicator_apply_of_notMem Q hz]; exact bot_le
    exact cotopClosure_le_of_mem (cotopClosure_mem τ _) hx_le
  have hyx' : clx ≤ cly := by
    have hy_le : crispIndicator Q 1 {x} ≤ cly := fun z ↦ by
      by_cases hz : z ∈ ({x} : Set X)
      · rw [crispIndicator_apply_of_mem Q hz, Set.mem_singleton_iff.mp hz]
        rwa [cotopSpecQOrder_apply] at hxy
      · rw [crispIndicator_apply_of_notMem Q hz]; exact bot_le
    exact cotopClosure_le_of_mem (cotopClosure_mem τ _) hy_le
  have huniq := hsob clx hirr_x hinh_x
  exact huniq.unique rfl (le_antisymm hyx' hxy')

/-- The specialization `[0,1]`-order of any sober `[0,1]`-cotopological space is `D`-cocomplete. -/
theorem IsSoberCotopology.isDCocomplete_cotopSpecQOrder
    {τ : QCotopology (Order.TNormQuantale T.toTNorm) X} (hsob : IsSoberCotopology τ) :
    IsDCocomplete (cotopSpecQOrder τ) := by
  let Q := Order.TNormQuantale T.toTNorm
  let α := cotopSpecQOrder τ
  rw [isDCocomplete_def]
  intro μ
  set φ := cotopClosure τ μ.toWeight
  have hcl_closed : ∀ ψ ∈ τ.isClosed, IsWeight α ψ := fun ψ hψ ↦
    isWeight_iff.mpr fun x y ↦ by
      have hle : crispIndicator Q 1 {y} ≤ fun z ↦ ψ y ⇨ᵣ ψ z := fun z ↦ by
        by_cases hz : z ∈ ({y} : Set X)
        · rw [crispIndicator_apply_of_mem Q hz, Set.mem_singleton_iff.mp hz]
          exact rightMulResiduation_self_ge_one (ψ y)
        · rw [crispIndicator_apply_of_notMem Q hz]; exact bot_le
      have hcl : α x y ≤ ψ y ⇨ᵣ ψ x := by
        rw [cotopSpecQOrder_apply]
        exact cotopClosure_le_of_mem (τ.imp_mem (ψ y) hψ) hle x
      exact mul_le_iff_le_rightMulResiduation.mpr hcl
  have hirr : IsIrreducibleCotopClosed τ φ := by
    refine ⟨cotopClosure_mem τ μ.toWeight, fun ψ₁ hψ₁ ψ₂ hψ₂ ↦ ?_⟩
    let w₁ : Weight α := ⟨ψ₁, hcl_closed ψ₁ hψ₁⟩
    let w₂ : Weight α := ⟨ψ₂, hcl_closed ψ₂ hψ₂⟩
    rw [subOrder_cotopClosure_left_eq μ.toWeight (τ.sup_mem hψ₁ hψ₂),
      subOrder_cotopClosure_left_eq μ.toWeight hψ₁,
      subOrder_cotopClosure_left_eq μ.toWeight hψ₂]
    have hirr_μ := isIrreducibleWeight_def α μ.toWeight ▸ μ.isIrreducible
    have h := hirr_μ w₁ w₂
    rw [weightOrder_eq_subOrder, weightOrder_eq_subOrder, weightOrder_eq_subOrder] at h
    exact h
  have hinh : (⨆ x : X, φ x) = 1 := by
    refine le_antisymm (le_top.trans_eq tnormQuantale_one_eq_top.symm) ?_
    rw [← isInhabitedWeight_iff.mp μ.isInhabited]
    exact iSup_mono fun x ↦ le_cotopClosure τ μ.toWeight x
  obtain ⟨a, ha_eq, _⟩ := hsob φ hirr hinh
  refine ⟨a, isWeightedSup_iff.mpr fun y ↦ ?_⟩
  let cl_y := cotopClosure τ (crispIndicator Q 1 {y})
  have hcl_y_mem : cl_y ∈ τ.isClosed := cotopClosure_mem τ _
  have hyon : (yonedaWeight α y : X → Q) = cl_y := by
    funext z; rw [yonedaWeight_apply, cotopSpecQOrder_apply]
  calc α a y = cl_y a := by rw [cotopSpecQOrder_apply]
    _ = subOrder Q X φ cl_y := by rw [ha_eq, subOrder_cotopClosure_singleton a hcl_y_mem]
    _ = subOrder Q X μ.toWeight cl_y := subOrder_cotopClosure_left_eq μ.toWeight hcl_y_mem
    _ = weightOrder α μ.toWeight (yonedaWeight α y) := by rw [weightOrder_eq_subOrder, hyon]

/-- The specialization `[0,1]`-order of any sober `[0,1]`-approach space is separated and
`D`-cocomplete. -/
theorem IsSoberApproach.isSeparated_and_isDCocomplete
    {δ : QApproachSpace (Order.TNormQuantale T.toTNorm) X} (hsob : IsSoberApproach δ) :
    δ.IsSeparated ∧ IsDCocomplete (specQOrder δ) := by
  have hT0 := hsob.isT0Cotopology
  have hdc := hsob.isDCocomplete_cotopSpecQOrder
  rw [isT0Cotopology_iff_isSeparated_cotopToApproach, cotopToApproach_approachToCotop] at hT0
  rw [cotopSpecQOrder_def, cotopToApproach_approachToCotop] at hdc
  exact ⟨hT0, hdc⟩

/-- In a `[0,1]`-domain `(X, α)`, a weight `φ` is Scott closed if and only if
`φ a = sub_X(w(-, a), φ)` for all `a : X`. -/
theorem isScottClosedWeight_iff_wayBelow {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (hdom : IsUnitDomain α) (φ : Weight α) :
    IsScottClosedWeight α φ ↔
      ∀ a : X, φ a =
        subOrder (Order.TNormQuantale T.toTNorm) X (wayBelowWeight α hdom.isDCocomplete a) φ := by
  constructor
  · intro hsc a
    have h := (isScottClosedWeight_iff α φ).mp hsc (unitDomainDWeight hdom a) a
      (isWeightedSup_unitDomainDWeight hdom a)
    rw [unitDomainDWeight_toWeight] at h
    exact h.symm
  · intro h
    refine isScottClosedWeight_of_le α φ fun μ a ha ↦ ?_
    have ha_eq : a = dSup α hdom.isDCocomplete μ := ha.eq_dSup hdom.isSeparated hdom.isDCocomplete
    have hw_le : ∀ z : X, wayBelowWeight α hdom.isDCocomplete a z ≤ μ.toWeight z := fun z ↦ by
      rw [wayBelowWeight_apply, wayBelowRel_def]
      refine (iInf_le _ μ).trans ?_
      rw [← ha_eq]
      exact (rightMulResiduation_anti_left_q (α.refl_ge_one a)).trans_eq
        (one_rightMulResiduation (μ z))
    have hsub_le : subOrder (Order.TNormQuantale T.toTNorm) X μ.toWeight φ ≤
        subOrder (Order.TNormQuantale T.toTNorm) X (wayBelowWeight α hdom.isDCocomplete a) φ := by
      rw [subOrder_apply, subOrder_apply]
      exact le_iInf fun z ↦ (iInf_le _ z).trans (rightMulResiduation_anti_left_q (hw_le z))
    exact hsub_le.trans_eq (h a).symm

/-- For any `[0,1]`-domain `(X, α)` and weight `φ` of `X`, the closure of `φ` in `Σ X` satisfies
`cotopClosure (scottCotopology α) φ a = sub_X(w(-, a), φ)` for all `a : X`. -/
theorem cotopClosure_scottCotopology_weight {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (hdom : IsUnitDomain α) (φ : Weight α) (a : X) :
    cotopClosure (scottCotopology α) φ a =
      subOrder (Order.TNormQuantale T.toTNorm) X (wayBelowWeight α hdom.isDCocomplete a) φ := by
  let Q := Order.TNormQuantale T.toTNorm
  let ψ_fun : X → Q := fun b ↦ subOrder Q X (wayBelowWeight α hdom.isDCocomplete b) φ
  have hψ_wt : IsWeight α ψ_fun := isWeight_iff.mpr fun x y ↦ by
    change subOrder Q X (wayBelowWeight α hdom.isDCocomplete y) φ * α x y ≤
      subOrder Q X (wayBelowWeight α hdom.isDCocomplete x) φ
    rw [subOrder_apply, subOrder_apply]
    refine le_iInf fun z ↦ mul_le_iff_le_rightMulResiduation.mp ?_
    have hw : wayBelowRel α hdom.isDCocomplete z x * α x y ≤
        wayBelowRel α hdom.isDCocomplete z y := by
      rw [mul_comm]
      exact hom_mul_wayBelowRel_le α hdom.isDCocomplete z x y
    calc wayBelowWeight α hdom.isDCocomplete x z *
          ((⨅ u : X, wayBelowWeight α hdom.isDCocomplete y u ⇨ᵣ φ u) * α x y)
        = (wayBelowRel α hdom.isDCocomplete z x * α x y) *
            (⨅ u : X, wayBelowWeight α hdom.isDCocomplete y u ⇨ᵣ φ u) := by
          rw [wayBelowWeight_apply]; ac_rfl
      _ ≤ wayBelowWeight α hdom.isDCocomplete y z *
            (wayBelowWeight α hdom.isDCocomplete y z ⇨ᵣ φ z) :=
          mul_le_mul' (by rwa [wayBelowWeight_apply]) (iInf_le _ z)
      _ ≤ φ z := mul_le_iff_le_rightMulResiduation.mpr le_rfl
  let ψ : Weight α := ⟨ψ_fun, hψ_wt⟩
  have hφ_le_ψ : (φ : X → Q) ≤ ψ := fun b ↦
    isScottClosedWeight_subOrder_le α φ (wayBelowWeight α hdom.isDCocomplete b)
      (unitDomainDWeight_toWeight hdom b ▸ isWeightedSup_unitDomainDWeight hdom b)
  have hψ_sc : IsScottClosedWeight α ψ := by
    rw [isScottClosedWeight_iff_wayBelow hdom ψ]
    intro b
    refine le_antisymm
      (isScottClosedWeight_subOrder_le α ψ (wayBelowWeight α hdom.isDCocomplete b)
        (unitDomainDWeight_toWeight hdom b ▸ isWeightedSup_unitDomainDWeight hdom b)) ?_
    change subOrder Q X (wayBelowWeight α hdom.isDCocomplete b) ψ ≤
      subOrder Q X (wayBelowWeight α hdom.isDCocomplete b) φ
    rw [subOrder_apply, subOrder_apply]
    refine le_iInf fun u ↦ mul_le_iff_le_rightMulResiduation.mp ?_
    rw [wayBelowWeight_apply, wayBelowRel_interpolation hdom u b, Quantale.iSup_mul_distrib]
    refine iSup_le fun z ↦ ?_
    have h1 : wayBelowRel α hdom.isDCocomplete z b *
        (⨅ x : X, wayBelowWeight α hdom.isDCocomplete b x ⇨ᵣ ψ x) ≤ ψ z := by
      refine (mul_le_mul' le_rfl (iInf_le _ z)).trans ?_
      rw [wayBelowWeight_apply]
      exact mul_le_iff_le_rightMulResiduation.mpr le_rfl
    have h2 : wayBelowRel α hdom.isDCocomplete u z * ψ z ≤ φ u := by
      change wayBelowRel α hdom.isDCocomplete u z *
        subOrder Q X (wayBelowWeight α hdom.isDCocomplete z) φ ≤ φ u
      rw [subOrder_apply]
      refine (mul_le_mul' le_rfl (iInf_le _ u)).trans ?_
      rw [wayBelowWeight_apply]
      exact mul_le_iff_le_rightMulResiduation.mpr le_rfl
    calc (wayBelowRel α hdom.isDCocomplete z b * wayBelowRel α hdom.isDCocomplete u z) *
          (⨅ x : X, wayBelowWeight α hdom.isDCocomplete b x ⇨ᵣ ψ x)
        = wayBelowRel α hdom.isDCocomplete u z *
            (wayBelowRel α hdom.isDCocomplete z b *
              (⨅ x : X, wayBelowWeight α hdom.isDCocomplete b x ⇨ᵣ ψ x)) := by ac_rfl
      _ ≤ wayBelowRel α hdom.isDCocomplete u z * ψ z := mul_le_mul' le_rfl h1
      _ ≤ φ u := h2
  have hψ_le_closed : ∀ χ : X → Q, χ ∈ (scottCotopology α).isClosed → (φ : X → Q) ≤ χ →
      (ψ : X → Q) ≤ χ := fun χ ⟨hwχ, hscχ⟩ hφχ b ↦ by
    let wχ : Weight α := ⟨χ, hwχ⟩
    have hχb := (isScottClosedWeight_iff_wayBelow hdom wχ).mp hscχ b
    change subOrder Q X (wayBelowWeight α hdom.isDCocomplete b) φ ≤ χ b
    rw [show χ b = wχ b from rfl, hχb, subOrder_apply, subOrder_apply]
    exact le_iInf fun z ↦ (iInf_le _ z).trans (rightMulResiduation_mono_right_q (hφχ z))
  have hcl_eq : cotopClosure (scottCotopology α) φ = ψ := by
    refine le_antisymm (cotopClosure_le_of_mem ⟨ψ.isWeight, hψ_sc⟩ hφ_le_ψ) ?_
    rw [cotopClosure_def]
    exact le_sInf fun χ hχ ↦ hψ_le_closed χ hχ.1 hχ.2
  exact congrFun hcl_eq a

/-- Auxiliary way-below lower approximation `⇓λ(x) = ⨆ a, λ(a) * w(x, a)` of a fuzzy set `λ` on a
`[0,1]`-domain. -/
noncomputable def wayBelowDown {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (hdom : IsUnitDomain α) (μ : X → Order.TNormQuantale T.toTNorm) : Weight α where
  toFun x := ⨆ a : X, μ a * wayBelowRel α hdom.isDCocomplete x a
  isWeight' := isWeight_iff.mpr fun x y ↦ by
    rw [Quantale.iSup_mul_distrib]
    refine iSup_le fun a ↦ ?_
    calc (μ a * wayBelowRel α hdom.isDCocomplete y a) * α x y
        = μ a * (wayBelowRel α hdom.isDCocomplete y a * α x y) := mul_assoc _ _ _
      _ ≤ μ a * wayBelowRel α hdom.isDCocomplete x a :=
          mul_le_mul' le_rfl (wayBelowRel_mul_hom_le α hdom.isDCocomplete x y a)
      _ ≤ ⨆ b : X, μ b * wayBelowRel α hdom.isDCocomplete x b :=
          le_iSup (fun b : X ↦ μ b * wayBelowRel α hdom.isDCocomplete x b) a

theorem wayBelowDown_def {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (hdom : IsUnitDomain α) (μ : X → Order.TNormQuantale T.toTNorm) (x : X) :
    wayBelowDown hdom μ x = ⨆ a : X, μ a * wayBelowRel α hdom.isDCocomplete x a := by rfl

@[simp, grind =] theorem wayBelowDown_apply {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (hdom : IsUnitDomain α) (μ : X → Order.TNormQuantale T.toTNorm) (x : X) :
    wayBelowDown hdom μ x = ⨆ a : X, μ a * wayBelowRel α hdom.isDCocomplete x a := by rfl

/-- For every `[0,1]`-domain `(X, α)`, the Scott `[0,1]`-cotopology `σ(α)` is sober. -/
theorem scottCotopology_isSober_of_isUnitDomain {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (hdom : IsUnitDomain α) : IsSoberCotopology (scottCotopology α) := by
  let Q := Order.TNormQuantale T.toTNorm
  rw [isSoberCotopology_iff]
  intro μ ⟨⟨hwμ, hscμ⟩, hirr_μ⟩ hinh_μ
  let wμ : Weight α := ⟨μ, hwμ⟩
  let dμ : Weight α := wayBelowDown hdom μ
  -- Step 1: `dμ` is a forward Cauchy weight (inhabited and irreducible).
  have hdμ_inh : IsInhabitedWeight α dμ := by
    rw [isInhabitedWeight_iff]
    calc (⨆ x : X, dμ x)
        = ⨆ x : X, ⨆ a : X, μ a * wayBelowRel α hdom.isDCocomplete x a := by rfl
      _ = ⨆ a : X, ⨆ x : X, μ a * wayBelowRel α hdom.isDCocomplete x a := iSup_comm
      _ = ⨆ a : X, μ a * (⨆ x : X, wayBelowRel α hdom.isDCocomplete x a) :=
          iSup_congr fun a ↦
            (Quantale.mul_iSup_distrib (x := μ a)
              (f := fun x : X ↦ wayBelowRel α hdom.isDCocomplete x a)).symm
      _ = ⨆ a : X, μ a * 1 := by
          refine iSup_congr fun a ↦ ?_
          have hw_inh : (⨆ x : X, unitDomainDWeight hdom a x) = 1 :=
            isInhabitedWeight_iff.mp (unitDomainDWeight hdom a).isInhabited
          simpa only [unitDomainDWeight_apply] using congrArg (fun r ↦ μ a * r) hw_inh
      _ = ⨆ a : X, μ a := by simp only [mul_one]
      _ = 1 := hinh_μ
  have hsub_adj : ∀ φ : Weight α,
      subOrder Q X dμ φ = subOrder Q X μ (cotopClosure (scottCotopology α) φ) := fun φ ↦ by
    calc subOrder Q X dμ φ
        = ⨅ x : X, (⨆ a : X, μ a * wayBelowRel α hdom.isDCocomplete x a) ⇨ᵣ φ x := by
          rw [subOrder_apply]; rfl
      _ = ⨅ x : X, ⨅ a : X, (μ a * wayBelowRel α hdom.isDCocomplete x a) ⇨ᵣ φ x := by
          simp_rw [iSup_rightMulResiduation]
      _ = ⨅ a : X, ⨅ x : X, μ a ⇨ᵣ (wayBelowRel α hdom.isDCocomplete x a ⇨ᵣ φ x) := by
          rw [iInf_comm]
          exact iInf_congr fun a ↦ iInf_congr fun x ↦ mul_rightMulResiduation _ _ _
      _ = ⨅ a : X, μ a ⇨ᵣ (⨅ x : X, wayBelowWeight α hdom.isDCocomplete a x ⇨ᵣ φ x) :=
          iInf_congr fun a ↦ by
            simp_rw [wayBelowWeight_apply]
            exact (rightMulResiduation_iInf (μ a) _).symm
      _ = ⨅ a : X, μ a ⇨ᵣ cotopClosure (scottCotopology α) φ a :=
          iInf_congr fun a ↦ by rw [cotopClosure_scottCotopology_weight hdom φ a, subOrder_apply]
      _ = subOrder Q X μ (cotopClosure (scottCotopology α) φ) :=
          (subOrder_apply Q X μ (cotopClosure (scottCotopology α) φ)).symm
  have hdμ_irr : IsIrreducibleWeight α dμ := by
    rw [isIrreducibleWeight_def]
    intro φ₁ φ₂
    rw [weightOrder_eq_subOrder, weightOrder_eq_subOrder, weightOrder_eq_subOrder,
      hsub_adj (φ₁ ⊔ φ₂), hsub_adj φ₁, hsub_adj φ₂]
    have hsup_eq : ((φ₁ ⊔ φ₂ : Weight α) : X → Q) = (φ₁ : X → Q) ⊔ (φ₂ : X → Q) := rfl
    rw [hsup_eq, cotopClosure_sup (scottCotopology α) φ₁ φ₂]
    exact hirr_μ _ (cotopClosure_mem (scottCotopology α) φ₁)
      _ (cotopClosure_mem (scottCotopology α) φ₂)
  let fcμ : ForwardCauchyWeight α := ⟨dμ, (isForwardCauchyWeight_iff α dμ).mpr ⟨hdμ_inh, hdμ_irr⟩⟩
  -- Step 2: `b = dSup α hdom.isDCocomplete fcμ` satisfies `μ = X(-, b)` uniquely.
  let b : X := dSup α hdom.isDCocomplete fcμ
  have hb_sup : IsWeightedSup α dμ b := dSup_isWeightedSup α hdom.isDCocomplete fcμ
  have hdμ_le_μ : (dμ : X → Q) ≤ μ := fun x ↦
    iSup_le fun a ↦
      (mul_le_mul' le_rfl (wayBelowRel_le_hom α hdom.isDCocomplete x a)).trans
        (isWeight_iff.mp hwμ x a)
  have h1_le_μb : (1 : Q) ≤ μ b := by
    have h1_sub : (1 : Q) ≤ subOrder Q X fcμ.toWeight wμ :=
      subOrder_one_le_iff_le.mpr hdμ_le_μ
    rwa [(isScottClosedWeight_iff α wμ).mp hscμ fcμ b hb_sup] at h1_sub
  have hyon_le_μ : (yonedaWeight α b : X → Q) ≤ μ := fun x ↦ by
    rw [yonedaWeight_apply]
    calc α x b = 1 * α x b := (one_mul _).symm
      _ ≤ μ b * α x b := mul_le_mul' h1_le_μb le_rfl
      _ ≤ μ x := isWeight_iff.mp hwμ x b
  have hμ_le_cl : μ ≤ cotopClosure (scottCotopology α) dμ := fun a ↦ by
    rw [cotopClosure_scottCotopology_weight hdom dμ a, subOrder_apply]
    refine le_iInf fun x ↦ mul_le_iff_le_rightMulResiduation.mp ?_
    rw [wayBelowWeight_apply, mul_comm]
    exact le_iSup (fun c : X ↦ μ c * wayBelowRel α hdom.isDCocomplete x c) a
  have hdμ_le_yon : (dμ : X → Q) ≤ yonedaWeight α b := fun x ↦ by
    rw [yonedaWeight_apply]
    exact hb_sup.le_hom x
  have hμ_le_yon : μ ≤ yonedaWeight α b :=
    hμ_le_cl.trans
      (cotopClosure_le_of_mem (yonedaWeight_mem_scottCotopology α b) hdμ_le_yon)
  have hb_eq : μ = cotopClosure (scottCotopology α) (crispIndicator Q 1 {b}) := by
    rw [cotopClosure_scottCotopology_singleton]
    exact le_antisymm hμ_le_yon hyon_le_μ
  refine ⟨b, hb_eq, fun c (hc : μ = cotopClosure (scottCotopology α) (crispIndicator Q 1 {c})) ↦ ?_⟩
  have hcb : yonedaWeight α c = yonedaWeight α b := by
    apply Weight.ext
    calc (yonedaWeight α c : X → Q)
        = cotopClosure (scottCotopology α) (crispIndicator Q 1 {c}) :=
          (cotopClosure_scottCotopology_singleton α c).symm
      _ = μ := hc.symm
      _ = cotopClosure (scottCotopology α) (crispIndicator Q 1 {b}) := hb_eq
      _ = yonedaWeight α b := cotopClosure_scottCotopology_singleton α b
  exact yonedaWeight_injective_of_isSeparated hdom.isSeparated hcb

/-- For every `[0,1]`-domain `(X, α)`, the Scott `[0,1]`-approach space `Σ X` is sober. -/
theorem scottApproach_isSober_of_isUnitDomain {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (hdom : IsUnitDomain α) : IsSoberApproach (scottApproach α) := by
  rw [isSoberApproach_def, approachToCotop_scottApproach]
  exact scottCotopology_isSober_of_isUnitDomain hdom

end Sobriety

/-! ### `[0,1]`-Scott continuity of `w(x, -)` and subbasis of `Σ X` -/

section Subbasis

variable {T : Order.ContinuousTNorm} {X : Type u}

/-- Evaluation `φ ↦ φ x` from `D X` to `([0,1], α_L)` is `[0,1]`-Scott continuous. -/
theorem evalDWeight_isQScottContinuous (α : QOrder (Order.TNormQuantale T.toTNorm) X) (x : X) :
    IsQScottContinuous (dWeightOrder α) (alphaL (Order.TNormQuantale T.toTNorm))
      (fun φ : ForwardCauchyWeight α ↦ φ x) := by
  let Q := Order.TNormQuantale T.toTNorm
  have hpres : IsQOrderPreserving (dWeightOrder α) (alphaL Q) (fun φ ↦ φ x) :=
    isQOrderPreserving_iff.mpr fun φ ψ ↦ by
      rw [dWeightOrder_apply, weightOrder_apply, alphaL_apply]
      exact iInf_le _ x
  rw [isQScottContinuous_def]
  refine ⟨hpres, fun Φ ψ hψ ↦ ?_⟩
  have hψ_eq : ψ = dWeightJoin α Φ :=
    hψ.unique (dWeightOrder_isSeparated α) (isWeightedSup_dWeightOrder_dWeightJoin α Φ)
  have hsup_L := isWeightedSup_alphaL_weightMap hpres Φ.toWeight
  rw [← dWeightMap_toWeight, ← dWeightJoin_apply_eq_iSup α Φ x, ← hψ_eq] at hsup_L
  exact hsup_L

private theorem left_isQScottContinuous_aux {Y : Type v}
    {αX : QOrder (Order.TNormQuantale T.toTNorm) X}
    {αY : QOrder (Order.TNormQuantale T.toTNorm) Y} {f : X → Y} {g : Y → X}
    (hfg : IsQAdjunction αX αY f g) : IsQScottContinuous αX αY f := by
  rw [isQScottContinuous_def]
  exact ⟨hfg.left_isQOrderPreserving, fun φ a ha ↦ by
    rw [dWeightMap_toWeight]
    exact isQAdjunction_preserves_isWeightedSup hfg ha⟩

/-- In any `[0,1]`-domain `(X, α)`, for every `x : X`, the map `y ↦ w(x, y)` is `[0,1]`-Scott
continuous from `(X, α)` to `([0,1], α_L)`. -/
theorem wayBelowRel_right_isQScottContinuous {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (hdom : IsUnitDomain α) (x : X) :
    IsQScottContinuous α (alphaL (Order.TNormQuantale T.toTNorm))
      (fun y ↦ wayBelowRel α hdom.isDCocomplete x y) := by
  have hd_sc : IsQScottContinuous α (dWeightOrder α) (unitDomainDWeight hdom) :=
    left_isQScottContinuous_aux (unitDomainDWeight_isQAdjunction hdom)
  have hev_sc := evalDWeight_isQScottContinuous α x
  have hcomp := hev_sc.comp hd_sc
  have hfun : ((fun φ : ForwardCauchyWeight α ↦ φ x) ∘ unitDomainDWeight hdom) =
      fun y ↦ wayBelowRel α hdom.isDCocomplete x y := by
    funext y
    exact unitDomainDWeight_apply hdom y x
  rwa [hfun] at hcomp

/-- Subbasis functions `y ↦ w(x, y) ⇨ᵣ p` on a `[0,1]`-domain `(X, α)`. -/
def scottSubbasisSet {α : QOrder (Order.TNormQuantale T.toTNorm) X} (hdom : IsUnitDomain α) :
    Set (X → Order.TNormQuantale T.toTNorm) :=
  {ψ | ∃ (x : X) (p : Order.TNormQuantale T.toTNorm),
    ψ = fun y ↦ wayBelowRel α hdom.isDCocomplete x y ⇨ᵣ p}

theorem scottSubbasisSet_def {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (hdom : IsUnitDomain α) :
    scottSubbasisSet hdom =
      {ψ | ∃ (x : X) (p : Order.TNormQuantale T.toTNorm),
        ψ = fun y ↦ wayBelowRel α hdom.isDCocomplete x y ⇨ᵣ p} := by
  rfl

@[simp, grind =] theorem mem_scottSubbasisSet_iff {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    {hdom : IsUnitDomain α} {ψ : X → Order.TNormQuantale T.toTNorm} :
    ψ ∈ scottSubbasisSet hdom ↔
      ∃ (x : X) (p : Order.TNormQuantale T.toTNorm),
        ψ = fun y ↦ wayBelowRel α hdom.isDCocomplete x y ⇨ᵣ p := by
  rfl

/-- For any `[0,1]`-domain `(X, α)`, every `y ↦ w(x, y) ⇨ᵣ p` is Scott closed in `Σ X`. -/
theorem wayBelowRel_resid_mem_scottCotopology {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (hdom : IsUnitDomain α) (x : X) (p : Order.TNormQuantale T.toTNorm) :
    (fun y ↦ wayBelowRel α hdom.isDCocomplete x y ⇨ᵣ p) ∈ (scottCotopology α).isClosed := by
  have hsc : IsQScottContinuous α (alphaR (Order.TNormQuantale T.toTNorm))
      (fun y ↦ wayBelowRel α hdom.isDCocomplete x y ⇨ᵣ p) :=
    (rightMulResiduation_isQScottContinuous_alphaL_alphaR p).comp
      (wayBelowRel_right_isQScottContinuous hdom x)
  exact ⟨isWeight_iff_isQOrderPreserving_alphaR.mpr hsc.isQOrderPreserving, hsc⟩

theorem scottSubbasisSet_subset_scottCotopology {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (hdom : IsUnitDomain α) :
    scottSubbasisSet hdom ⊆ (scottCotopology α).isClosed := by
  rintro _ ⟨x, p, rfl⟩
  exact wayBelowRel_resid_mem_scottCotopology hdom x p

/-- Every Scott closed weight `φ` of a `[0,1]`-domain `(X, α)` is a meet of subbasis elements:
`φ y = ⨅ x : X, w(x, y) ⇨ᵣ φ x` for all `y : X`. -/
theorem scottClosed_eq_iInf_wayBelowRel_resid {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (hdom : IsUnitDomain α) {φ : X → Order.TNormQuantale T.toTNorm}
    (hφ : φ ∈ (scottCotopology α).isClosed) (y : X) :
    φ y = ⨅ x : X, wayBelowRel α hdom.isDCocomplete x y ⇨ᵣ φ x := by
  rcases hφ with ⟨hwφ, hscφ⟩
  have h := (isScottClosedWeight_iff_wayBelow hdom ⟨φ, hwφ⟩).mp hscφ y
  simpa only [subOrder_apply, wayBelowWeight_apply] using h

/-- `{w(x, -) ⇨ᵣ p | x ∈ X, p ∈ [0,1]}` is a meet-basis (and hence a subbasis) for the closed fuzzy
sets of `Σ X`: `scottCotopology α` is the coarsest `[0,1]`-cotopology on `X` containing
`scottSubbasisSet hdom`. -/
theorem scottCotopology_isClosed_subset_of_subbasis {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (hdom : IsUnitDomain α) {τ : QCotopology (Order.TNormQuantale T.toTNorm) X}
    (hsub : scottSubbasisSet hdom ⊆ τ.isClosed) :
    (scottCotopology α).isClosed ⊆ τ.isClosed := by
  intro φ hφ
  let S : Set (X → Order.TNormQuantale T.toTNorm) :=
    Set.range fun x : X ↦ fun y : X ↦ wayBelowRel α hdom.isDCocomplete x y ⇨ᵣ φ x
  have hS_sub : S ⊆ τ.isClosed := by
    rintro _ ⟨x, rfl⟩
    exact hsub ⟨x, φ x, rfl⟩
  have hφ_eq : φ = sInf S := by
    funext y
    rw [scottClosed_eq_iInf_wayBelowRel_resid hdom hφ y, sInf_range, iInf_apply]
  rw [hφ_eq]
  exact τ.sInf_mem hS_sub

/-- A fuzzy set `φ` on a `[0,1]`-domain `(X, α)` is closed in `Σ X` if and only if it is an
infimum of a subfamily of `scottSubbasisSet hdom`. -/
theorem mem_scottCotopology_iff_exists_sInf_subbasis {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (hdom : IsUnitDomain α) (φ : X → Order.TNormQuantale T.toTNorm) :
    φ ∈ (scottCotopology α).isClosed ↔
      ∃ S ⊆ scottSubbasisSet hdom, φ = sInf S := by
  constructor
  · intro hφ
    refine ⟨Set.range fun x : X ↦ fun y : X ↦ wayBelowRel α hdom.isDCocomplete x y ⇨ᵣ φ x,
      ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨x, φ x, rfl⟩
    · funext y
      rw [scottClosed_eq_iInf_wayBelowRel_resid hdom hφ y, sInf_range, iInf_apply]
  · rintro ⟨S, hS, rfl⟩
    exact (scottCotopology α).sInf_mem (hS.trans (scottSubbasisSet_subset_scottCotopology hdom))

end Subbasis

end Papers.arxiv_2102_02939
