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

public import PaperLib.Order.Domain.Algebraic
public import PaperLib.Order.Frame.Regular
public import PaperLib.Order.Lattice.ContinuousTNorm
public import Mathlib.Order.Ideal
public import Mathlib.Order.ScottContinuity
public import Papers.arxiv_2102_02939.QuantaleOrder
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Forward Cauchy Nets, Forward Cauchy Weights, and `[0,1]`-Scott Continuity

This module formalizes classical domain-theoretic adjunction characterizations of directed
complete partial orders and continuous domains, forward Cauchy nets and forward Cauchy weights
over a continuous t-norm quantale `Order.TNormQuantale T.toTNorm`, the characterization of
forward Cauchy weights as inhabited irreducible weights, the submonad `D` on `[0,1]`-ordered
sets, `D`-cocompleteness, `[0,1]`-Scott continuity and Yoneda limits, directed completeness of
the underlying preorder, the ideal representation of forward Cauchy weights on complete
`[0,1]`-lattices, and equivalence of `[0,1]`-Scott continuity with classical Scott continuity.
All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_02939

open CategoryTheory
open scoped Quantale

universe u v

/-! ### Classical domain preliminaries -/

section ClassicalDomainPrelims

/-- Chosen join of an order ideal in a directed complete preorder. -/
noncomputable def idealSup {P : Type u} [Preorder P] [Order.IsDirectedComplete P]
    (I : Order.Ideal P) : P :=
  Order.directedSup (I : Set P) I.nonempty I.directed

theorem isLUB_idealSup {P : Type u} [Preorder P] [Order.IsDirectedComplete P]
    (I : Order.Ideal P) : IsLUB (I : Set P) (idealSup I) :=
  Order.isLUB_directedSup I.nonempty I.directed

theorem galoisConnection_idealSup_principal {P : Type u} [Preorder P]
    [Order.IsDirectedComplete P] :
    GaloisConnection (idealSup (P := P)) Order.Ideal.principal := fun I x ↦ by
  rw [isLUB_le_iff (isLUB_idealSup I), ← Order.Ideal.coe_subset_coe]
  exact ⟨fun h y hy ↦ Order.Ideal.mem_principal.mpr (h hy),
    fun h y hy ↦ Order.Ideal.mem_principal.mp (h hy)⟩

/-- A partial order is directed complete if and only if `Order.Ideal.principal` has a left
adjoint. -/
theorem isDirectedComplete_iff_exists_galoisConnection_principal (P : Type u) [PartialOrder P] :
    Order.IsDirectedComplete P ↔
      ∃ supI : Order.Ideal P → P, GaloisConnection supI Order.Ideal.principal := by
  refine ⟨fun _ ↦ ⟨idealSup, galoisConnection_idealSup_principal⟩, fun ⟨supI, hgc⟩ ↦ ?_⟩
  rw [Order.isDirectedComplete_iff]
  intro D hne hdir
  have hId : Order.IsIdeal {x : P | ∃ d ∈ D, x ≤ d} :=
    { IsLowerSet := fun a b hab ⟨d, hd, hbd⟩ ↦ ⟨d, hd, hab.trans hbd⟩
      Nonempty := let ⟨d, hd⟩ := hne; ⟨d, d, hd, le_rfl⟩
      Directed := fun x ⟨d₁, hd₁, hx₁⟩ y ⟨d₂, hd₂, hy₂⟩ ↦
        let ⟨d, hd, h₁, h₂⟩ := hdir d₁ hd₁ d₂ hd₂
        ⟨d, ⟨d, hd, le_rfl⟩, hx₁.trans h₁, hy₂.trans h₂⟩ }
  refine ⟨supI hId.toIdeal, ⟨fun d hd ↦ ?_, fun z hz ↦ ?_⟩⟩
  · have hsub : hId.toIdeal ≤ Order.Ideal.principal (supI hId.toIdeal) :=
      (hgc hId.toIdeal _).mp le_rfl
    exact Order.Ideal.mem_principal.mp (hsub (Order.Ideal.mem_toIdeal hId |>.mpr ⟨d, hd, le_rfl⟩))
  · refine (hgc hId.toIdeal z).mpr (Order.Ideal.toIdeal_le hId |>.mpr ?_)
    rintro x ⟨d, hd, hxd⟩
    exact hxd.trans (hz hd)

private theorem isIdeal_wayBelow {P : Type u} [Preorder P] [Order.IsContinuousPreorder P]
    (a : P) : Order.IsIdeal {x : P | Order.WayBelow x a} :=
  { IsLowerSet := fun _ _ hxy hxa ↦ Order.WayBelow.mono hxy hxa le_rfl
    Nonempty := Order.IsContinuousPreorder.nonempty_wayBelow a
    Directed := Order.IsContinuousPreorder.directedOn_wayBelow a }

/-- The way-below ideal `{x | WayBelow x a}` of an element in a continuous preorder. -/
def wayBelowIdeal {P : Type u} [Preorder P] [Order.IsContinuousPreorder P] (a : P) :
    Order.Ideal P :=
  (isIdeal_wayBelow a).toIdeal

@[simp] theorem mem_wayBelowIdeal_iff {P : Type u} [Preorder P] [Order.IsContinuousPreorder P]
    {a x : P} : x ∈ wayBelowIdeal a ↔ Order.WayBelow x a :=
  Order.Ideal.mem_toIdeal (isIdeal_wayBelow a)

theorem galoisConnection_wayBelowIdeal_idealSup {P : Type u} [PartialOrder P]
    [Order.IsDirectedComplete P] [Order.IsContinuousPreorder P] :
    GaloisConnection (wayBelowIdeal (P := P)) idealSup := fun a I ↦ by
  constructor
  · intro h
    refine (Order.IsContinuousPreorder.isLUB_wayBelow a).2 fun x hx ↦ ?_
    exact (isLUB_idealSup I).1 (h (mem_wayBelowIdeal_iff.mpr hx))
  · intro ha x hx
    have hwb : Order.WayBelow x a := mem_wayBelowIdeal_iff.mp hx
    obtain ⟨d, hd, hxd⟩ := hwb (idealSup I) I.nonempty I.directed (isLUB_idealSup I) ha
    exact I.lower hxd hd

/-- A dcpo is a continuous domain (`Order.IsContinuousPreorder`) if and only if `idealSup` admits
a left adjoint. -/
theorem isContinuousPreorder_iff_exists_galoisConnection_idealSup (P : Type u) [PartialOrder P]
    [Order.IsDirectedComplete P] :
    Order.IsContinuousPreorder P ↔
      ∃ thda : P → Order.Ideal P, GaloisConnection thda idealSup := by
  refine ⟨fun _ ↦ ⟨wayBelowIdeal, galoisConnection_wayBelowIdeal_idealSup⟩, fun ⟨thda, hgc⟩ ↦ ?_⟩
  have hle : ∀ (a : P) (x : P), x ∈ thda a → x ≤ a := fun a x hx ↦ by
    have hpa : a ≤ idealSup (Order.Ideal.principal a) :=
      (isLUB_idealSup (Order.Ideal.principal a)).1 (Order.Ideal.mem_principal.mpr le_rfl)
    exact Order.Ideal.mem_principal.mp (((hgc a (Order.Ideal.principal a)).mpr hpa) hx)
  have hlub : ∀ a : P, IsLUB (thda a : Set P) a := fun a ↦
    ⟨fun x hx ↦ hle a x hx, fun z hz ↦ by
      have hsub : thda a ≤ Order.Ideal.principal z :=
        Order.Ideal.coe_subset_coe.mp fun x hx ↦ Order.Ideal.mem_principal.mpr (hz hx)
      exact ((hgc a _).mp le_rfl).trans ((galoisConnection_idealSup_principal _ z).mpr hsub)⟩
  have hwb : ∀ (a x : P), x ∈ thda a ↔ Order.WayBelow x a := fun a x ↦ by
    refine ⟨fun hx D u hne hdir hub hau ↦ ?_, fun hx ↦ ?_⟩
    · have hId : Order.IsIdeal {z : P | ∃ d ∈ D, z ≤ d} :=
        { IsLowerSet := fun b c hbc ⟨d, hd, hcd⟩ ↦ ⟨d, hd, hbc.trans hcd⟩
          Nonempty := let ⟨d, hd⟩ := hne; ⟨d, d, hd, le_rfl⟩
          Directed := fun b ⟨d₁, hd₁, hb₁⟩ c ⟨d₂, hd₂, hc₂⟩ ↦
            let ⟨d, hd, h₁, h₂⟩ := hdir d₁ hd₁ d₂ hd₂
            ⟨d, ⟨d, hd, le_rfl⟩, hb₁.trans h₁, hc₂.trans h₂⟩ }
      have hu : u ≤ idealSup hId.toIdeal :=
        hub.2 fun d hd ↦ (isLUB_idealSup hId.toIdeal).1
          (Order.Ideal.mem_toIdeal hId |>.mpr ⟨d, hd, le_rfl⟩)
      have hmem := ((hgc a hId.toIdeal).mpr (hau.trans hu)) hx
      exact (Order.Ideal.mem_toIdeal hId).mp hmem
    · obtain ⟨d, hd, hxd⟩ := hx a (thda a).nonempty (thda a).directed (hlub a) le_rfl
      exact (thda a).lower hxd hd
  have heq : ∀ a : P, {x : P | Order.WayBelow x a} = (thda a : Set P) :=
    fun a ↦ Set.ext fun x ↦ (hwb a x).symm
  rw [Order.isContinuousPreorder_iff]
  exact ⟨fun a ↦ (heq a).symm ▸ (thda a).nonempty,
    fun a ↦ (heq a).symm ▸ (thda a).directed,
    fun a ↦ (heq a).symm ▸ hlub a⟩

end ClassicalDomainPrelims

/-! ### Quantitative helpers on `Order.TNormQuantale T.toTNorm` and weights -/

section TNormQuantaleHelpers

variable {T : Order.ContinuousTNorm}

theorem tnormQuantale_one_eq_top : (1 : Order.TNormQuantale T.toTNorm) = ⊤ := by
  ext; rw [Order.TNormQuantale.val_one, Order.TNormQuantale.val_top]

private theorem tnormQuantale_mul_le_left (a b : Order.TNormQuantale T.toTNorm) : a * b ≤ a :=
  (mul_le_mul' le_rfl (le_top.trans_eq tnormQuantale_one_eq_top.symm)).trans_eq (mul_one a)

private theorem tnormQuantale_mul_le_right (a b : Order.TNormQuantale T.toTNorm) : a * b ≤ b :=
  (mul_le_mul' (le_top.trans_eq tnormQuantale_one_eq_top.symm) le_rfl).trans_eq (one_mul b)

private theorem tnormQuantale_biSup_Iio_eq (a : Order.TNormQuantale T.toTNorm) :
    (⨆ r ∈ Set.Iio a, r) = a := by
  refine le_antisymm (iSup₂_le fun r hr ↦ le_of_lt hr) ?_
  by_contra! hlt
  set b := ⨆ r ∈ Set.Iio a, r
  have hval : b.val < a.val := Order.TNormQuantale.val_lt_val_iff.mpr hlt
  obtain ⟨c, hbc, hca⟩ := exists_between hval
  have hc_lt : (⟨c⟩ : Order.TNormQuantale T.toTNorm) < a :=
    Order.TNormQuantale.val_lt_val_iff.mp hca
  have hc_le : (⟨c⟩ : Order.TNormQuantale T.toTNorm) ≤ b := le_biSup id hc_lt
  exact not_lt_of_ge (Order.TNormQuantale.val_le_val_iff.mpr hc_le) hbc

private theorem tnormQuantale_inf_resid (a b p : Order.TNormQuantale T.toTNorm) :
    (a ⊓ b) ⇨ᵣ p = (a ⇨ᵣ p) ⊔ (b ⇨ᵣ p) := by
  rcases le_total a b with hab | hba
  · have hge : b ⇨ᵣ p ≤ a ⇨ᵣ p :=
      mul_le_iff_le_rightMulResiduation.mp
        ((mul_le_mul' hab le_rfl).trans (mul_le_iff_le_rightMulResiduation.mpr le_rfl))
    rw [inf_of_le_left hab, sup_of_le_left hge]
  · have hge : a ⇨ᵣ p ≤ b ⇨ᵣ p :=
      mul_le_iff_le_rightMulResiduation.mp
        ((mul_le_mul' hba le_rfl).trans (mul_le_iff_le_rightMulResiduation.mpr le_rfl))
    rw [inf_of_le_right hba, sup_of_le_right hge]

private theorem iInf_hom_resid_hom {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    {Z : Type*} (α : QOrder Q Z) (a b : Z) :
    (⨅ z : Z, α z a ⇨ᵣ α z b) = α a b := by
  have hy := weightOrder_yonedaWeight_yonedaWeight α a b
  rw [weightOrder_apply] at hy
  simpa only [yonedaWeight_apply] using hy

private theorem iSup_mul_distrib_sort {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    {ι : Sort*} (f : ι → Q) (x : Q) :
    (⨆ i, f i) * x = ⨆ i, f i * x := by
  apply le_antisymm
  · rw [iSup, IsQuantale.sSup_mul_distrib]
    exact iSup₂_le fun y hy ↦ by rcases hy with ⟨i, rfl⟩; exact le_iSup (fun j ↦ f j * x) i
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

/-- Pointwise join `φ₁ ⊔ φ₂` of weights on any `Q`-order. -/
instance instMaxWeight {Q : Type u} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    {X : Type v} {α : QOrder Q X} : Max (Weight α) where
  max φ₁ φ₂ :=
    { toFun := fun x ↦ φ₁ x ⊔ φ₂ x
      isWeight' := isWeight_iff.mpr fun x y ↦ by
        rw [Quantale.sup_mul_distrib]
        exact sup_le ((isWeight_iff.mp φ₁.isWeight x y).trans le_sup_left)
          ((isWeight_iff.mp φ₂.isWeight x y).trans le_sup_right) }

@[simp, grind =] theorem Weight.sup_apply {Q : Type u} [CommMonoid Q] [CompleteLattice Q]
    [IsQuantale Q] {X : Type v} {α : QOrder Q X} (φ₁ φ₂ : Weight α) (x : X) :
    (φ₁ ⊔ φ₂) x = φ₁ x ⊔ φ₂ x := by rfl

/-- Constant weight `x ↦ r` on an integral `[0,1]`-order. -/
def constWeight {X : Type u} (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (r : Order.TNormQuantale T.toTNorm) : Weight α :=
  ⟨fun _ ↦ r, isWeight_iff.mpr fun _ _ ↦ tnormQuantale_mul_le_left r _⟩

@[simp, grind =] theorem constWeight_apply {X : Type u}
    (α : QOrder (Order.TNormQuantale T.toTNorm) X) (r : Order.TNormQuantale T.toTNorm) (x : X) :
    constWeight α r x = r := by rfl

/-- Co-Yoneda weight `z ↦ α a z ⇨ᵣ q` on a `Q`-order. -/
def coyonedaWeight {Q : Type u} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q] {X : Type v}
    (α : QOrder Q X) (a : X) (q : Q) : Weight α where
  toFun z := α a z ⇨ᵣ q
  isWeight' := isWeight_iff.mpr fun z₁ z₂ ↦ mul_le_iff_le_rightMulResiduation.mp <| by
    calc α a z₁ * ((α a z₂ ⇨ᵣ q) * α z₁ z₂)
        = (α z₁ z₂ * α a z₁) * (α a z₂ ⇨ᵣ q) := by ac_rfl
      _ ≤ α a z₂ * (α a z₂ ⇨ᵣ q) := mul_le_mul' (α.trans_mul_le a z₁ z₂) le_rfl
      _ ≤ q := mul_le_iff_le_rightMulResiduation.mpr le_rfl

@[simp, grind =] theorem coyonedaWeight_apply {Q : Type u} [CommMonoid Q] [CompleteLattice Q]
    [IsQuantale Q] {X : Type v} (α : QOrder Q X) (a : X) (q : Q) (z : X) :
    coyonedaWeight α a q z = α a z ⇨ᵣ q := by rfl

theorem weightOrder_coyonedaWeight {X : Type u}
    (α : QOrder (Order.TNormQuantale T.toTNorm) X) (φ : Weight α) (a : X)
    (q : Order.TNormQuantale T.toTNorm) :
    weightOrder α φ (coyonedaWeight α a q) = φ a ⇨ᵣ q := by
  rw [weightOrder_apply]
  have hsup : (⨆ z : X, φ z * α a z) = φ a := by
    refine le_antisymm (iSup_le fun z ↦ isWeight_iff.mp φ.isWeight a z) ?_
    calc φ a = φ a * 1 := (mul_one _).symm
      _ ≤ φ a * α a a := mul_le_mul' le_rfl (α.refl_ge_one a)
      _ ≤ ⨆ z : X, φ z * α a z := le_iSup (fun z : X ↦ φ z * α a z) a
  calc (⨅ z : X, φ z ⇨ᵣ (α a z ⇨ᵣ q))
      = ⨅ z : X, (φ z * α a z) ⇨ᵣ q := iInf_congr fun z ↦ (mul_rightMulResiduation _ _ _).symm
    _ = (⨆ z : X, φ z * α a z) ⇨ᵣ q := (iSup_rightMulResiduation _ q).symm
    _ = φ a ⇨ᵣ q := by rw [hsup]

end TNormQuantaleHelpers

/-! ### Forward Cauchy nets, forward Cauchy weights, and Proposition 5.1 -/

section ForwardCauchyCharacterization

variable {T : Order.ContinuousTNorm} {X : Type u}

/-- A net `x : I → X` is forward Cauchy if `⨆ i, ⨅ j ≥ i, ⨅ l ≥ j, α (x j) (x l) = ⊤`. -/
def IsForwardCauchyNet (α : QOrder (Order.TNormQuantale T.toTNorm) X) {I : Type u}
    [Preorder I] (x : I → X) : Prop :=
  (⨆ i : I, ⨅ (j : I) (_ : i ≤ j) (l : I) (_ : j ≤ l), α (x j) (x l)) = ⊤

theorem isForwardCauchyNet_def (α : QOrder (Order.TNormQuantale T.toTNorm) X) {I : Type u}
    [Preorder I] (x : I → X) :
    IsForwardCauchyNet α x =
      ((⨆ i : I, ⨅ (j : I) (_ : i ≤ j) (l : I) (_ : j ≤ l), α (x j) (x l)) = ⊤) := by rfl

/-- The eventual lower-set weight `z ↦ ⨆ i, ⨅ j ≥ i, α z (x j)` generated by a net `x : I → X`. -/
noncomputable def forwardCauchyWeightOfNet (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    {I : Type u} [Preorder I] (x : I → X) : Weight α where
  toFun z := ⨆ i : I, ⨅ (j : I) (_ : i ≤ j), α z (x j)
  isWeight' := isWeight_iff.mpr fun z₁ z₂ ↦ by
    rw [Quantale.iSup_mul_distrib]
    refine iSup_le fun i ↦ (le_iInf₂ fun j hij ↦ ?_).trans
      (le_iSup (fun i' : I ↦ ⨅ (j' : I) (_ : i' ≤ j'), α z₁ (x j')) i)
    exact (mul_le_mul' (iInf₂_le j hij) le_rfl).trans (α.trans_mul_le z₁ z₂ (x j))

theorem forwardCauchyWeightOfNet_def (α : QOrder (Order.TNormQuantale T.toTNorm) X) {I : Type u}
    [Preorder I] (x : I → X) (z : X) :
    forwardCauchyWeightOfNet α x z = ⨆ i : I, ⨅ (j : I) (_ : i ≤ j), α z (x j) := by rfl

@[simp, grind =] theorem forwardCauchyWeightOfNet_apply
    (α : QOrder (Order.TNormQuantale T.toTNorm) X) {I : Type u} [Preorder I] (x : I → X) (z : X) :
    forwardCauchyWeightOfNet α x z = ⨆ i : I, ⨅ (j : I) (_ : i ≤ j), α z (x j) := by rfl

/-- A weight `φ : Weight α` is forward Cauchy if it is generated by some forward Cauchy net. -/
def IsForwardCauchyWeight (α : QOrder (Order.TNormQuantale T.toTNorm) X) (φ : Weight α) : Prop :=
  ∃ (I : Type u) (_ : Preorder I) (_ : Nonempty I) (_ : IsDirected I (· ≤ ·)) (x : I → X),
    IsForwardCauchyNet α x ∧ φ = forwardCauchyWeightOfNet α x

theorem isForwardCauchyWeight_def (α : QOrder (Order.TNormQuantale T.toTNorm) X) (φ : Weight α) :
    IsForwardCauchyWeight α φ =
      ∃ (I : Type u) (_ : Preorder I) (_ : Nonempty I) (_ : IsDirected I (· ≤ ·)) (x : I → X),
        IsForwardCauchyNet α x ∧ φ = forwardCauchyWeightOfNet α x := by rfl

/-- A weight `φ` is inhabited if `⨆ x, φ x = 1`. -/
def IsInhabitedWeight (α : QOrder (Order.TNormQuantale T.toTNorm) X) (φ : Weight α) : Prop :=
  (⨆ x : X, φ x) = 1

theorem isInhabitedWeight_def (α : QOrder (Order.TNormQuantale T.toTNorm) X) (φ : Weight α) :
    IsInhabitedWeight α φ = ((⨆ x : X, φ x) = 1) := by rfl

@[grind =] theorem isInhabitedWeight_iff {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    {φ : Weight α} : IsInhabitedWeight α φ ↔ (⨆ x : X, φ x) = 1 := by rfl

/-- A weight `φ` is irreducible if `weightOrder α φ` preserves binary joins of weights. -/
def IsIrreducibleWeight (α : QOrder (Order.TNormQuantale T.toTNorm) X) (φ : Weight α) : Prop :=
  ∀ φ₁ φ₂ : Weight α,
    weightOrder α φ (φ₁ ⊔ φ₂) = weightOrder α φ φ₁ ⊔ weightOrder α φ φ₂

theorem isIrreducibleWeight_def (α : QOrder (Order.TNormQuantale T.toTNorm) X) (φ : Weight α) :
    IsIrreducibleWeight α φ = ∀ φ₁ φ₂ : Weight α,
      weightOrder α φ (φ₁ ⊔ φ₂) = weightOrder α φ φ₁ ⊔ weightOrder α φ φ₂ := by rfl

private theorem weightOrder_constWeight_of_isInhabited
    {α : QOrder (Order.TNormQuantale T.toTNorm) X} {φ : Weight α} (hinh : IsInhabitedWeight α φ)
    (r : Order.TNormQuantale T.toTNorm) :
    weightOrder α φ (constWeight α r) = r := by
  rw [weightOrder_apply]
  simp only [constWeight_apply, ← iSup_rightMulResiduation, isInhabitedWeight_iff.mp hinh,
    one_rightMulResiduation]

private theorem exists_gt_of_finset_lt {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    {φ : Weight α} (hinh : IsInhabitedWeight α φ) (hirr : IsIrreducibleWeight α φ)
    {v : Order.TNormQuantale T.toTNorm} (hv : v < 1) {κ : Type*} (s : Finset κ) (a : κ → X)
    (q : κ → Order.TNormQuantale T.toTNorm) (hq : ∀ k ∈ s, q k < φ (a k)) :
    ∃ y : X, v < φ y ∧ ∀ k ∈ s, q k < α (a k) y := by
  classical
  have hexF : ∃ F : Weight α, weightOrder α φ F < 1 ∧
      ∀ y : X, (φ y ≤ v ∨ ∃ k ∈ s, α (a k) y ≤ q k) → φ y ≤ F y := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨constWeight α v, ?_, fun y hy ↦ ?_⟩
      · rwa [weightOrder_constWeight_of_isInhabited hinh v]
      · rcases hy with hyv | ⟨_, hk, _⟩
        · exact hyv
        · exact False.elim (Finset.notMem_empty _ hk)
    | @insert k t hkt ih =>
      obtain ⟨Ft, hFt_lt, hFt_le⟩ :=
        ih (fun j hj ↦ hq j (Finset.mem_insert_of_mem hj))
      refine ⟨coyonedaWeight α (a k) (q k) ⊔ Ft, ?_, fun y hy ↦ ?_⟩
      · rw [hirr, weightOrder_coyonedaWeight, sup_lt_iff]
        refine ⟨?_, hFt_lt⟩
        by_contra hge
        exact not_le_of_gt (hq k (Finset.mem_insert_self k t))
          (one_le_rightMulResiduation_iff.mp (le_of_not_gt hge))
      · rw [Weight.sup_apply, coyonedaWeight_apply]
        rcases hy with hyv | ⟨j, hj, hjy⟩
        · exact (hFt_le y (Or.inl hyv)).trans le_sup_right
        · rcases Finset.mem_insert.mp hj with hjk | hjt
          · subst hjk
            have htop : α (a j) y ⇨ᵣ q j = ⊤ :=
              top_unique ((one_le_rightMulResiduation_iff.mpr hjy).trans_eq'
                tnormQuantale_one_eq_top.symm)
            rw [htop, top_sup_eq]
            exact le_top
          · exact (hFt_le y (Or.inr ⟨j, hjt, hjy⟩)).trans le_sup_right
  by_contra! hno
  obtain ⟨F, hF_lt, hF_le⟩ := hexF
  have hall : ∀ y : X, φ y ≤ F y := fun y ↦
    hF_le y (by
      by_cases hyv : v < φ y
      · exact Or.inr (hno y hyv)
      · exact Or.inl (le_of_not_gt hyv))
  have hge1 : (1 : Order.TNormQuantale T.toTNorm) ≤ weightOrder α φ F := by
    rw [weightOrder_apply]
    exact le_iInf fun y ↦ one_le_rightMulResiduation_iff.mpr (hall y)
  exact not_le_of_gt hF_lt hge1

private noncomputable def tnormThresholdSeq (T : Order.ContinuousTNorm) (n : ℕ) :
    Order.TNormQuantale T.toTNorm :=
  ⟨⟨1 - 1 / ((n : ℝ) + 2), by
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hge1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨sub_nonneg.mpr (div_le_one_of_le₀ hge1 hpos.le),
      sub_le_self 1 (one_div_pos.mpr hpos).le⟩⟩⟩

private theorem tnormThresholdSeq_lt_one (T : Order.ContinuousTNorm) (n : ℕ) :
    tnormThresholdSeq T n < 1 := by
  rw [← Order.TNormQuantale.val_lt_val_iff, Order.TNormQuantale.val_one]
  change (1 - 1 / ((n : ℝ) + 2) : ℝ) < 1
  have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  exact sub_lt_self 1 (one_div_pos.mpr hpos)

private theorem iSup_tnormThresholdSeq (T : Order.ContinuousTNorm) :
    (⨆ n : ℕ, tnormThresholdSeq T n) = ⊤ := by
  refine top_unique <| (tnormQuantale_biSup_Iio_eq (T := T) ⊤).symm.trans_le <|
    iSup₂_le fun r hr ↦ ?_
  have hr1 : (r.val : ℝ) < 1 := Order.TNormQuantale.val_lt_val_iff.mpr hr
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hr1)
  refine le_iSup_of_le n (Order.TNormQuantale.val_le_val_iff.mp ?_)
  change (r.val : ℝ) ≤ 1 - 1 / ((n : ℝ) + 2)
  have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

private theorem exists_factor_lt_one {T : Order.ContinuousTNorm}
    {a b : Order.TNormQuantale T.toTNorm} (h : b < a) :
    ∃ w : Order.TNormQuantale T.toTNorm, w < 1 ∧ b < a * w := by
  have hsup : a = ⨆ w : {w : Order.TNormQuantale T.toTNorm // w < 1}, a * w.1 := by
    calc a = a * ⊤ := by rw [← tnormQuantale_one_eq_top, mul_one]
      _ = a * (⨆ w ∈ Set.Iio (⊤ : Order.TNormQuantale T.toTNorm), w) := by
          rw [tnormQuantale_biSup_Iio_eq]
      _ = a * (⨆ w : {w : Order.TNormQuantale T.toTNorm // w < 1}, w.1) := by
          congr 1
          apply le_antisymm
          · refine iSup₂_le fun w hw ↦ ?_
            have hw' : w < 1 := tnormQuantale_one_eq_top.symm ▸ Set.mem_Iio.mp hw
            exact le_iSup (fun u : {u : Order.TNormQuantale T.toTNorm // u < 1} ↦ u.1) ⟨w, hw'⟩
          · exact iSup_le fun u ↦ le_biSup id (tnormQuantale_one_eq_top ▸ u.2)
      _ = ⨆ w : {w : Order.TNormQuantale T.toTNorm // w < 1}, a * w.1 :=
          Quantale.mul_iSup_distrib
  have hlt : b < ⨆ w : {w : Order.TNormQuantale T.toTNorm // w < 1}, a * w.1 := hsup ▸ h
  obtain ⟨⟨w, hw⟩, hbw⟩ := lt_iSup_iff.mp hlt
  exact ⟨w, hw, hbw⟩

private noncomputable def chooseFactorLtOne {T : Order.ContinuousTNorm}
    (a b : Order.TNormQuantale T.toTNorm) : Order.TNormQuantale T.toTNorm := by
  classical
  exact if h : b < a then Classical.choose (exists_factor_lt_one h) else ⊥

private theorem chooseFactorLtOne_lt_one {T : Order.ContinuousTNorm}
    (a b : Order.TNormQuantale T.toTNorm) : chooseFactorLtOne a b < 1 := by
  classical
  unfold chooseFactorLtOne
  split_ifs with h
  · exact (Classical.choose_spec (exists_factor_lt_one h)).1
  · rw [← Order.TNormQuantale.val_lt_val_iff, Order.TNormQuantale.val_bot,
      Order.TNormQuantale.val_one]
    exact zero_lt_one

private theorem lt_mul_chooseFactorLtOne {T : Order.ContinuousTNorm}
    {a b : Order.TNormQuantale T.toTNorm} (h : b < a) : b < a * chooseFactorLtOne a b := by
  classical
  unfold chooseFactorLtOne
  split_ifs
  exact (Classical.choose_spec (exists_factor_lt_one h)).2

private noncomputable def cauchyFactorSeq (T : Order.ContinuousTNorm) :
    ℕ → Order.TNormQuantale T.toTNorm
  | k =>
      let prev : ℕ → Order.TNormQuantale T.toTNorm := fun i ↦
        if _ : i < k then cauchyFactorSeq T i else 1
      (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one fun n ↦
        chooseFactorLtOne ((Finset.Ico n k).prod prev) (tnormThresholdSeq T n)
termination_by k => k

private theorem cauchyFactorSeq_lt_one (T : Order.ContinuousTNorm) (k : ℕ) :
    cauchyFactorSeq T k < 1 := by
  rw [cauchyFactorSeq]
  exact (Finset.sup'_lt_iff Finset.nonempty_range_add_one).mpr fun n _ ↦
    chooseFactorLtOne_lt_one _ _

private theorem tnormThresholdSeq_lt_prod_cauchyFactorSeq (T : Order.ContinuousTNorm) :
    ∀ (m n : ℕ), n ≤ m → tnormThresholdSeq T n < (Finset.Ico n m).prod (cauchyFactorSeq T)
  | 0, n, hn => by
      obtain rfl := Nat.eq_zero_of_le_zero hn
      simpa using tnormThresholdSeq_lt_one T 0
  | m + 1, n, hn => by
      rcases eq_or_lt_of_le hn with rfl | hlt
      · simpa using tnormThresholdSeq_lt_one T (m + 1)
      · have hnm : n ≤ m := Nat.lt_succ_iff.mp hlt
        have ih := tnormThresholdSeq_lt_prod_cauchyFactorSeq T m n hnm
        rw [Finset.prod_Ico_succ_top hnm]
        have hstep : chooseFactorLtOne ((Finset.Ico n m).prod (cauchyFactorSeq T))
            (tnormThresholdSeq T n) ≤ cauchyFactorSeq T m := by
          have heq : (Finset.Ico n m).prod (fun i ↦
              if _ : i < m then cauchyFactorSeq T i else 1) =
              (Finset.Ico n m).prod (cauchyFactorSeq T) :=
            Finset.prod_congr rfl fun i hi ↦ by
              have hlt' : i < m := (Finset.mem_Ico.mp hi).2
              split_ifs
              rfl
          rw [cauchyFactorSeq]
          simpa only [heq] using Finset.le_sup'
            (f := fun r ↦ chooseFactorLtOne ((Finset.Ico r m).prod
              (fun i ↦ if _ : i < m then cauchyFactorSeq T i else 1)) (tnormThresholdSeq T r))
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hnm))
        exact (lt_mul_chooseFactorLtOne ih).trans_le (mul_le_mul' le_rfl hstep)

/-- A weight on a `[0,1]`-ordered set is forward Cauchy if and only if it is inhabited and
irreducible. -/
theorem isForwardCauchyWeight_iff (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (φ : Weight α) :
    IsForwardCauchyWeight α φ ↔ IsInhabitedWeight α φ ∧ IsIrreducibleWeight α φ := by
  constructor
  · rintro ⟨I, hPre, hNe, hDir, x, hC, rfl⟩
    let _ := hPre; let _ := hNe; let _ := hDir
    let c : I → Order.TNormQuantale T.toTNorm :=
      fun i ↦ ⨅ (j : I) (_ : i ≤ j) (l : I) (_ : j ≤ l), α (x j) (x l)
    have hc_sup : (⨆ i : I, c i) = ⊤ := hC
    have hc_le_φ : ∀ (i j : I), i ≤ j → c i ≤ forwardCauchyWeightOfNet α x (x j) := fun i j hij ↦
      (iInf₂_le j hij).trans (le_iSup (fun k : I ↦ ⨅ (l : I) (_ : k ≤ l), α (x j) (x l)) j)
    refine ⟨?_, fun φ₁ φ₂ ↦ le_antisymm ?_ ?_⟩
    · rw [isInhabitedWeight_iff, tnormQuantale_one_eq_top]
      refine top_unique (hc_sup ▸ iSup_le fun i ↦ ?_)
      exact (hc_le_φ i i le_rfl).trans (le_iSup (fun z : X ↦ forwardCauchyWeightOfNet α x z) (x i))
    · set p := weightOrder α (forwardCauchyWeightOfNet α x) (φ₁ ⊔ φ₂)
      have hp_step : ∀ r < (⊤ : Order.TNormQuantale T.toTNorm),
          r * p ≤ weightOrder α (forwardCauchyWeightOfNet α x) φ₁ ⊔
            weightOrder α (forwardCauchyWeightOfNet α x) φ₂ := by
        intro r hr
        obtain ⟨i₀, hi₀⟩ := lt_iSup_iff.mp (hr.trans_eq hc_sup.symm)
        have hr_φ : ∀ j : I, i₀ ≤ j → r * p ≤ φ₁ (x j) ⊔ φ₂ (x j) := fun j hij ↦ by
          have hj : r ≤ forwardCauchyWeightOfNet α x (x j) := hi₀.le.trans (hc_le_φ i₀ j hij)
          have hpj : p ≤ forwardCauchyWeightOfNet α x (x j) ⇨ᵣ (φ₁ (x j) ⊔ φ₂ (x j)) := by
            change weightOrder α (forwardCauchyWeightOfNet α x) (φ₁ ⊔ φ₂) ≤ _
            rw [weightOrder_apply]
            exact iInf_le _ (x j)
          exact (mul_le_mul' hj hpj).trans (mul_le_iff_le_rightMulResiduation.mpr le_rfl)
        have hcof : (∀ k : I, ∃ j : I, k ≤ j ∧ r * p ≤ φ₁ (x j)) ∨
            (∀ k : I, ∃ j : I, k ≤ j ∧ r * p ≤ φ₂ (x j)) := by
          by_contra! hnot
          obtain ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ := hnot
          obtain ⟨u, hi₀u, hk₁u⟩ := directed_of (· ≤ ·) i₀ k₁
          obtain ⟨j, huj, hk₂j⟩ := directed_of (· ≤ ·) u k₂
          rcases le_sup_iff.mp (hr_φ j (hi₀u.trans huj)) with h₁ | h₂
          · exact not_lt_of_ge h₁ (hk₁ j (hk₁u.trans huj))
          · exact not_lt_of_ge h₂ (hk₂ j hk₂j)
        have hcof_le : ∀ ψ : Weight α, (∀ k : I, ∃ j : I, k ≤ j ∧ r * p ≤ ψ (x j)) →
            r * p ≤ weightOrder α (forwardCauchyWeightOfNet α x) ψ := fun ψ hψ ↦ by
          rw [weightOrder_apply]
          refine le_iInf fun z ↦ mul_le_iff_le_rightMulResiduation.mp ?_
          rw [forwardCauchyWeightOfNet_apply, mul_comm, Quantale.mul_iSup_distrib]
          refine iSup_le fun k ↦ ?_
          obtain ⟨j, hkj, hjψ⟩ := hψ k
          exact (mul_le_mul' hjψ (iInf₂_le j hkj)).trans (isWeight_iff.mp ψ.isWeight z (x j))
        rcases hcof with h₁ | h₂
        · exact (hcof_le φ₁ h₁).trans le_sup_left
        · exact (hcof_le φ₂ h₂).trans le_sup_right
      calc p = 1 * p := (one_mul p).symm
        _ = (⨆ r ∈ Set.Iio (⊤ : Order.TNormQuantale T.toTNorm), r) * p := by
            rw [tnormQuantale_one_eq_top, tnormQuantale_biSup_Iio_eq]
        _ = ⨆ r ∈ Set.Iio (⊤ : Order.TNormQuantale T.toTNorm), r * p := by
            simp_rw [iSup_mul_distrib_sort]
        _ ≤ weightOrder α (forwardCauchyWeightOfNet α x) φ₁ ⊔
              weightOrder α (forwardCauchyWeightOfNet α x) φ₂ :=
            iSup₂_le fun r hr ↦ hp_step r hr
    · rw [sup_le_iff]
      constructor <;>
      · rw [weightOrder_apply, weightOrder_apply]
        refine le_iInf fun z ↦ (iInf_le _ z).trans (mul_le_iff_le_rightMulResiduation.mp ?_)
        first
        | exact (mul_le_iff_le_rightMulResiduation.mpr le_rfl).trans le_sup_left
        | exact (mul_le_iff_le_rightMulResiduation.mpr le_rfl).trans le_sup_right
  · rintro ⟨hinh, hirr⟩
    let u := cauchyFactorSeq T
    let P : ULift.{u} ℕ × X → Prop := fun p ↦ u p.1.down < φ p.2
    let I : Type u := Subtype P
    let rel : I → I → Prop := fun p₁ p₂ ↦
      p₁ = p₂ ∨ (p₁.1.1.down < p₂.1.1.down ∧
        (Finset.Ico p₁.1.1.down p₂.1.1.down).prod u ≤ α p₁.1.2 p₂.1.2)
    let instPre : Preorder I :=
      { le := rel
        le_refl := fun p ↦ Or.inl rfl
        le_trans := fun p₁ p₂ p₃ h₁₂ h₂₃ ↦ by
          rcases h₁₂ with rfl | ⟨hlt₁, hpr₁⟩
          · exact h₂₃
          · rcases h₂₃ with rfl | ⟨hlt₂, hpr₂⟩
            · exact Or.inr ⟨hlt₁, hpr₁⟩
            · refine Or.inr ⟨hlt₁.trans hlt₂, ?_⟩
              rw [← Finset.prod_Ico_consecutive u hlt₁.le hlt₂.le, mul_comm]
              exact (mul_le_mul' hpr₂ hpr₁).trans (α.trans_mul_le p₁.1.2 p₂.1.2 p₃.1.2) }
    have hNe : Nonempty I := by
      have h0 : u 0 < ⨆ z : X, φ z :=
        (cauchyFactorSeq_lt_one T 0).trans_eq (isInhabitedWeight_iff.mp hinh).symm
      obtain ⟨z₀, hz₀⟩ := lt_iSup_iff.mp h0
      exact ⟨⟨(ULift.up 0, z₀), hz₀⟩⟩
    have hprod_le_first : ∀ {n m : ℕ}, n < m → (Finset.Ico n m).prod u ≤ u n := by
      intro n m hnm
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hnm
      have hsub : n + 1 ≤ n + d + 1 := Nat.succ_le_succ (Nat.le_add_right n d)
      rw [← Finset.prod_Ico_consecutive u (Nat.le_succ n) hsub, Nat.Ico_succ_singleton,
        Finset.prod_singleton]
      exact tnormQuantale_mul_le_left (u n) _
    have hDir : @IsDirected I instPre.le :=
      { directed := fun p₁ p₂ ↦ by
          let m := max p₁.1.1.down p₂.1.1.down + 1
          have hm₁ : p₁.1.1.down < m := Nat.lt_succ_of_le (le_max_left _ _)
          have hm₂ : p₂.1.1.down < m := Nat.lt_succ_of_le (le_max_right _ _)
          let a : Fin 2 → X := ![p₁.1.2, p₂.1.2]
          let q : Fin 2 → Order.TNormQuantale T.toTNorm :=
            ![(Finset.Ico p₁.1.1.down m).prod u, (Finset.Ico p₂.1.1.down m).prod u]
          have hq : ∀ k ∈ (Finset.univ : Finset (Fin 2)), q k < φ (a k) := by
            intro k _
            fin_cases k
            · exact (hprod_le_first hm₁).trans_lt p₁.2
            · exact (hprod_le_first hm₂).trans_lt p₂.2
          obtain ⟨w, hw, hqw⟩ := exists_gt_of_finset_lt hinh hirr (cauchyFactorSeq_lt_one T m)
            Finset.univ a q hq
          exact ⟨⟨(ULift.up m, w), hw⟩,
            Or.inr ⟨hm₁, (hqw 0 (Finset.mem_univ 0)).le⟩,
            Or.inr ⟨hm₂, (hqw 1 (Finset.mem_univ 1)).le⟩⟩ }
    refine ⟨I, instPre, hNe, hDir, fun p ↦ p.1.2, ?_, ?_⟩
    · refine top_unique ((iSup_tnormThresholdSeq T).symm.trans_le (iSup_le fun n ↦ ?_))
      obtain ⟨y₀, hy₀, _⟩ := exists_gt_of_finset_lt hinh hirr (cauchyFactorSeq_lt_one T n)
        (∅ : Finset Unit) (fun _ ↦ Classical.choice ⟨(Classical.choice hNe).1.2⟩) (fun _ ↦ ⊥)
        (by simp)
      let p₀ : I := ⟨(ULift.up n, y₀), hy₀⟩
      refine le_iSup_of_le p₀ (le_iInf₂ fun p₁ hp₁ ↦ le_iInf₂ fun p₂ hp₂ ↦ ?_)
      have hn₁ : n ≤ p₁.1.1.down := by
        rcases hp₁ with rfl | ⟨hlt, _⟩
        · exact le_rfl
        · exact hlt.le
      rcases hp₂ with rfl | ⟨hlt₂, hpr₂⟩
      · exact le_top.trans (tnormQuantale_one_eq_top.symm.trans_le (α.refl_ge_one p₁.1.2))
      · have hle_prod : (Finset.Ico n p₂.1.1.down).prod u ≤
            (Finset.Ico p₁.1.1.down p₂.1.1.down).prod u := by
          rw [← Finset.prod_Ico_consecutive u hn₁ hlt₂.le]
          exact tnormQuantale_mul_le_right _ _
        exact ((tnormThresholdSeq_lt_prod_cauchyFactorSeq T p₂.1.1.down n
          (hn₁.trans hlt₂.le)).le.trans hle_prod).trans hpr₂
    · apply Weight.ext; funext z
      rw [forwardCauchyWeightOfNet_apply]
      apply le_antisymm
      · refine (tnormQuantale_biSup_Iio_eq (φ z)).symm.trans_le (iSup₂_le fun r hr ↦ ?_)
        have hsup_mul : φ z = ⨆ n : ℕ, tnormThresholdSeq T n * φ z := by
          calc φ z = ⊤ * φ z := by rw [← tnormQuantale_one_eq_top, one_mul]
            _ = (⨆ n : ℕ, tnormThresholdSeq T n) * φ z := by rw [iSup_tnormThresholdSeq]
            _ = ⨆ n : ℕ, tnormThresholdSeq T n * φ z := Quantale.iSup_mul_distrib
        obtain ⟨n, hn⟩ := lt_iSup_iff.mp ((show r < φ z from hr).trans_eq hsup_mul)
        have hsup_q : tnormThresholdSeq T n * φ z =
            ⨆ q ∈ Set.Iio (φ z), tnormThresholdSeq T n * q := by
          calc tnormThresholdSeq T n * φ z
              = tnormThresholdSeq T n * (⨆ q ∈ Set.Iio (φ z), q) := by
                  rw [tnormQuantale_biSup_Iio_eq]
            _ = ⨆ q ∈ Set.Iio (φ z), tnormThresholdSeq T n * q := by
                  simp_rw [mul_iSup_distrib_sort]
        obtain ⟨q, hq_lt, hq⟩ := lt_biSup_iff.mp (hn.trans_eq hsup_q)
        obtain ⟨y, hy, hqy⟩ := exists_gt_of_finset_lt hinh hirr (cauchyFactorSeq_lt_one T n)
          ({()} : Finset Unit) (fun _ ↦ z) (fun _ ↦ q) (by simpa using hq_lt)
        let p : I := ⟨(ULift.up n, y), hy⟩
        refine le_iSup_of_le p (le_iInf₂ fun p' hp' ↦ hq.le.trans ?_)
        have hqz : q ≤ α z y := (hqy () (Finset.mem_singleton_self ())).le
        rcases hp' with rfl | ⟨hlt, hpr⟩
        · exact (mul_le_mul' (le_top.trans_eq tnormQuantale_one_eq_top.symm) hqz).trans_eq
            (one_mul _)
        · exact (mul_le_mul'
            ((tnormThresholdSeq_lt_prod_cauchyFactorSeq T p'.1.1.down n hlt.le).le.trans hpr)
            hqz).trans (α.trans_mul_le z y p'.1.2)
      · refine iSup_le fun p ↦ ?_
        set b := ⨅ (p' : I) (_ : instPre.le p p'), α z p'.1.2
        have hstep : ∀ k : ℕ, tnormThresholdSeq T (p.1.1.down + k + 1) * b ≤ φ z := fun k ↦ by
          let m := p.1.1.down + k + 1
          have hm : p.1.1.down < m := by omega
          obtain ⟨w, hw, hqw⟩ := exists_gt_of_finset_lt hinh hirr (cauchyFactorSeq_lt_one T m)
            ({()} : Finset Unit) (fun _ ↦ p.1.2) (fun _ ↦ (Finset.Ico p.1.1.down m).prod u)
            (fun _ _ ↦ (hprod_le_first hm).trans_lt p.2)
          let p' : I := ⟨(ULift.up m, w), hw⟩
          have hp' : instPre.le p p' :=
            Or.inr ⟨hm, (hqw () (Finset.mem_singleton_self ())).le⟩
          have hum : tnormThresholdSeq T m ≤ u m := by
            simpa using (tnormThresholdSeq_lt_prod_cauchyFactorSeq T (m + 1) m
              (Nat.le_succ m)).le
          exact (mul_le_mul' (hum.trans hw.le) (iInf₂_le p' hp')).trans
            (isWeight_iff.mp φ.isWeight z w)
        have hsup_shift : (⨆ k : ℕ, tnormThresholdSeq T (p.1.1.down + k + 1)) = ⊤ := by
          refine top_unique ((iSup_tnormThresholdSeq T).symm.trans_le (iSup_le fun n ↦ ?_))
          refine le_iSup_of_le n (Order.TNormQuantale.val_le_val_iff.mp ?_)
          change (1 - 1 / ((n : ℝ) + 2) : ℝ) ≤ 1 - 1 / (((p.1.1.down + n + 1 : ℕ) : ℝ) + 2)
          have h1 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have h2 : (n : ℝ) + 2 ≤ ((p.1.1.down + n + 1 : ℕ) : ℝ) + 2 := by push_cast; linarith
          linarith [one_div_le_one_div_of_le h1 h2]
        calc b = ⊤ * b := by rw [← tnormQuantale_one_eq_top, one_mul]
          _ = (⨆ k : ℕ, tnormThresholdSeq T (p.1.1.down + k + 1)) * b := by rw [hsup_shift]
          _ = ⨆ k : ℕ, tnormThresholdSeq T (p.1.1.down + k + 1) * b := Quantale.iSup_mul_distrib
          _ ≤ φ z := iSup_le hstep

end ForwardCauchyCharacterization

/-! ### Submonad `D`, `D`-cocompleteness, `[0,1]`-Scott continuity, and Yoneda limits -/

/-- Bundled forward Cauchy weight on a `[0,1]`-ordered set `X`, forming the object `D X`. -/
@[ext]
structure ForwardCauchyWeight {T : Order.ContinuousTNorm} {X : Type u}
    (α : QOrder (Order.TNormQuantale T.toTNorm) X) : Type u where
  /-- Underlying weight `X → [0,1]`. -/
  toWeight : Weight α
  /-- Proof that `toWeight` is forward Cauchy. -/
  isForwardCauchy' : IsForwardCauchyWeight α toWeight

section SubmonadAndScott

variable {T : Order.ContinuousTNorm} {X : Type u} {Y : Type v}

instance instCoeFunForwardCauchyWeight (α : QOrder (Order.TNormQuantale T.toTNorm) X) :
    CoeFun (ForwardCauchyWeight α) (fun _ ↦ X → Order.TNormQuantale T.toTNorm) :=
  ⟨fun φ ↦ φ.toWeight⟩

@[simp] theorem ForwardCauchyWeight.mk_apply {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (φ : Weight α) (hφ : IsForwardCauchyWeight α φ) (x : X) :
    (ForwardCauchyWeight.mk φ hφ : ForwardCauchyWeight α) x = φ x := by rfl

theorem ForwardCauchyWeight.isForwardCauchy {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (φ : ForwardCauchyWeight α) : IsForwardCauchyWeight α φ.toWeight := φ.isForwardCauchy'

theorem ForwardCauchyWeight.isInhabited {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (φ : ForwardCauchyWeight α) : IsInhabitedWeight α φ.toWeight :=
  ((isForwardCauchyWeight_iff α φ.toWeight).mp φ.isForwardCauchy).1

theorem ForwardCauchyWeight.isIrreducible {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (φ : ForwardCauchyWeight α) : IsIrreducibleWeight α φ.toWeight :=
  ((isForwardCauchyWeight_iff α φ.toWeight).mp φ.isForwardCauchy).2

/-- Inherited `[0,1]`-order on `D X = ForwardCauchyWeight α`. -/
noncomputable def dWeightOrder (α : QOrder (Order.TNormQuantale T.toTNorm) X) :
    QOrder (Order.TNormQuantale T.toTNorm) (ForwardCauchyWeight α) where
  hom φ ψ := weightOrder α φ.toWeight ψ.toWeight
  refl_ge_one' φ := (weightOrder α).refl_ge_one φ.toWeight
  trans_mul_le' φ ψ χ := (weightOrder α).trans_mul_le φ.toWeight ψ.toWeight χ.toWeight

theorem dWeightOrder_def (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (φ ψ : ForwardCauchyWeight α) :
    dWeightOrder α φ ψ = weightOrder α φ.toWeight ψ.toWeight := by rfl

@[simp, grind =] theorem dWeightOrder_apply (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (φ ψ : ForwardCauchyWeight α) :
    dWeightOrder α φ ψ = weightOrder α φ.toWeight ψ.toWeight := by rfl

theorem dWeightOrder_isSeparated (α : QOrder (Order.TNormQuantale T.toTNorm) X) :
    (dWeightOrder α).IsSeparated := by
  rw [QOrder.isSeparated_iff]
  intro φ ψ h₁ h₂
  exact ForwardCauchyWeight.ext ((QOrder.isSeparated_iff.mp (weightOrder_isSeparated α)) h₁ h₂)

/-- Representable forward Cauchy weight `y_X(x) ∈ D X`. -/
noncomputable def yonedaDWeight (α : QOrder (Order.TNormQuantale T.toTNorm) X) (x : X) :
    ForwardCauchyWeight α where
  toWeight := yonedaWeight α x
  isForwardCauchy' := (isForwardCauchyWeight_iff α (yonedaWeight α x)).mpr
    ⟨isInhabitedWeight_iff.mpr <| le_antisymm
        (le_top.trans_eq tnormQuantale_one_eq_top.symm)
        (((α.refl_ge_one x).trans_eq (yonedaWeight_apply α x x).symm).trans
          (le_iSup (fun z : X ↦ yonedaWeight α x z) x)),
      fun φ₁ φ₂ ↦ by simp [weightOrder_yonedaWeight]⟩

@[simp, grind =] theorem yonedaDWeight_toWeight (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (x : X) : (yonedaDWeight α x).toWeight = yonedaWeight α x := by rfl

@[grind =] theorem yonedaDWeight_apply (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (x z : X) : yonedaDWeight α x z = α z x :=
  yonedaWeight_apply α x z

theorem yonedaDWeight_isQOrderPreserving (α : QOrder (Order.TNormQuantale T.toTNorm) X) :
    IsQOrderPreserving α (dWeightOrder α) (yonedaDWeight α) :=
  isQOrderPreserving_iff.mpr fun x y ↦
    isQOrderPreserving_iff.mp (yonedaWeight_isQOrderPreserving α) x y

/-- Action `f^→ : D X → D Y` of the subfunctor `D` on `[0,1]`-order-preserving maps. -/
noncomputable def dWeightMap {αX : QOrder (Order.TNormQuantale T.toTNorm) X}
    {αY : QOrder (Order.TNormQuantale T.toTNorm) Y} (f : X → Y)
    (hf : IsQOrderPreserving αX αY f) (φ : ForwardCauchyWeight αX) :
    ForwardCauchyWeight αY where
  toWeight := weightMap f hf φ.toWeight
  isForwardCauchy' := (isForwardCauchyWeight_iff αY _).mpr
    ⟨isInhabitedWeight_iff.mpr <| le_antisymm
        (le_top.trans_eq tnormQuantale_one_eq_top.symm) <| by
        rw [← isInhabitedWeight_iff.mp φ.isInhabited]
        refine iSup_le fun x ↦ ?_
        calc φ x = φ x * 1 := (mul_one _).symm
          _ ≤ φ x * αY (f x) (f x) := mul_le_mul' le_rfl (αY.refl_ge_one (f x))
          _ ≤ weightMap f hf φ.toWeight (f x) := by
              rw [weightMap_apply]
              exact le_iSup (fun x' : X ↦ φ x' * αY (f x) (f x')) x
          _ ≤ ⨆ y : Y, weightMap f hf φ.toWeight y :=
              le_iSup (fun y : Y ↦ weightMap f hf φ.toWeight y) (f x),
      fun ψ₁ ψ₂ ↦ by
        have hpull : weightPullback f hf (ψ₁ ⊔ ψ₂) =
            weightPullback f hf ψ₁ ⊔ weightPullback f hf ψ₂ := by
          apply Weight.ext; funext x; simp [weightPullback_apply]
        have hadj := isQAdjunction_iff_eq.mp (weightMap_weightPullback_isQAdjunction f hf)
        rw [hadj, hpull, φ.isIrreducible, ← hadj, ← hadj]⟩

@[simp, grind =] theorem dWeightMap_toWeight {αX : QOrder (Order.TNormQuantale T.toTNorm) X}
    {αY : QOrder (Order.TNormQuantale T.toTNorm) Y} (f : X → Y)
    (hf : IsQOrderPreserving αX αY f) (φ : ForwardCauchyWeight αX) :
    (dWeightMap f hf φ).toWeight = weightMap f hf φ.toWeight := by rfl

@[grind =] theorem dWeightMap_apply {αX : QOrder (Order.TNormQuantale T.toTNorm) X}
    {αY : QOrder (Order.TNormQuantale T.toTNorm) Y} (f : X → Y)
    (hf : IsQOrderPreserving αX αY f) (φ : ForwardCauchyWeight αX) (y : Y) :
    dWeightMap f hf φ y = ⨆ x : X, φ x * αY y (f x) :=
  weightMap_apply f hf φ.toWeight y

@[simp] theorem dWeightMap_id {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (φ : ForwardCauchyWeight α) :
    dWeightMap _root_.id (IsQOrderPreserving.id α) φ = φ :=
  ForwardCauchyWeight.ext (weightMap_id φ.toWeight)

theorem dWeightMap_comp {Z : Type*} {αX : QOrder (Order.TNormQuantale T.toTNorm) X}
    {αY : QOrder (Order.TNormQuantale T.toTNorm) Y}
    {αZ : QOrder (Order.TNormQuantale T.toTNorm) Z} {f : X → Y} {g : Y → Z}
    (hf : IsQOrderPreserving αX αY f) (hg : IsQOrderPreserving αY αZ g)
    (φ : ForwardCauchyWeight αX) :
    dWeightMap (g ∘ f) (hg.comp hf) φ = dWeightMap g hg (dWeightMap f hf φ) :=
  ForwardCauchyWeight.ext (weightMap_comp hf hg φ.toWeight)

@[simp] theorem dWeightMap_yonedaDWeight {αX : QOrder (Order.TNormQuantale T.toTNorm) X}
    {αY : QOrder (Order.TNormQuantale T.toTNorm) Y} (f : X → Y)
    (hf : IsQOrderPreserving αX αY f) (x : X) :
    dWeightMap f hf (yonedaDWeight αX x) = yonedaDWeight αY (f x) :=
  ForwardCauchyWeight.ext (weightMap_yonedaWeight f hf x)

theorem dWeightMap_isQOrderPreserving {αX : QOrder (Order.TNormQuantale T.toTNorm) X}
    {αY : QOrder (Order.TNormQuantale T.toTNorm) Y} (f : X → Y)
    (hf : IsQOrderPreserving αX αY f) :
    IsQOrderPreserving (dWeightOrder αX) (dWeightOrder αY) (dWeightMap f hf) :=
  isQOrderPreserving_iff.mpr fun φ₁ φ₂ ↦
    isQOrderPreserving_iff.mp (weightMap_isQOrderPreserving f hf) φ₁.toWeight φ₂.toWeight

private theorem eval_yonedaDWeight_eq_iSup (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (Φ : ForwardCauchyWeight (dWeightOrder α)) (x : X) :
    Φ (yonedaDWeight α x) = ⨆ ψ : ForwardCauchyWeight α, Φ ψ * ψ x := by
  refine le_antisymm ?_ (iSup_le fun ψ ↦ ?_)
  · calc Φ (yonedaDWeight α x) = Φ (yonedaDWeight α x) * 1 := (mul_one _).symm
      _ ≤ Φ (yonedaDWeight α x) * yonedaDWeight α x x :=
          mul_le_mul' le_rfl ((α.refl_ge_one x).trans_eq (yonedaDWeight_apply α x x).symm)
      _ ≤ ⨆ ψ : ForwardCauchyWeight α, Φ ψ * ψ x :=
          le_iSup (fun ψ : ForwardCauchyWeight α ↦ Φ ψ * ψ x) (yonedaDWeight α x)
  · simpa [dWeightOrder_apply, weightOrder_yonedaWeight] using
      isWeight_iff.mp Φ.toWeight.isWeight (yonedaDWeight α x) ψ

/-- Multiplication `m_X : D (D X) → D X` of the submonad `(D, m, y)`. -/
noncomputable def dWeightJoin (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (Φ : ForwardCauchyWeight (dWeightOrder α)) : ForwardCauchyWeight α where
  toWeight := weightPullback (yonedaDWeight α) (yonedaDWeight_isQOrderPreserving α) Φ.toWeight
  isForwardCauchy' := by
    let liftW : Weight α → Weight (dWeightOrder α) := fun χ ↦
      ⟨fun ψ ↦ weightOrder α ψ.toWeight χ, isWeight_iff.mpr fun ψ₁ ψ₂ ↦ by
        rw [dWeightOrder_apply]
        exact (weightOrder α).trans_mul_le ψ₁.toWeight ψ₂.toWeight χ⟩
    have hord : ∀ χ : Weight α,
        weightOrder α (weightPullback (yonedaDWeight α) (yonedaDWeight_isQOrderPreserving α)
          Φ.toWeight) χ = weightOrder (dWeightOrder α) Φ.toWeight (liftW χ) := fun χ ↦ by
      rw [weightOrder_apply, weightOrder_apply]
      have hpull : ∀ x : X,
          weightPullback (yonedaDWeight α) (yonedaDWeight_isQOrderPreserving α) Φ.toWeight x ⇨ᵣ
            χ x = ⨅ ψ : ForwardCauchyWeight α, Φ ψ ⇨ᵣ (ψ x ⇨ᵣ χ x) := fun x ↦ by
        rw [weightPullback_apply, eval_yonedaDWeight_eq_iSup α Φ x, iSup_rightMulResiduation]
        exact iInf_congr fun ψ ↦ mul_rightMulResiduation (Φ ψ) (ψ x) (χ x)
      simp_rw [hpull]
      rw [iInf_comm]
      refine iInf_congr fun ψ ↦ ?_
      change (⨅ x : X, Φ ψ ⇨ᵣ (ψ x ⇨ᵣ χ x)) = Φ ψ ⇨ᵣ weightOrder α ψ.toWeight χ
      rw [← rightMulResiduation_iInf, ← weightOrder_apply]
    refine (isForwardCauchyWeight_iff α _).mpr ⟨?_, fun φ₁ φ₂ ↦ ?_⟩
    · rw [isInhabitedWeight_iff]
      refine le_antisymm (le_top.trans_eq tnormQuantale_one_eq_top.symm) ?_
      rw [← isInhabitedWeight_iff.mp Φ.isInhabited]
      refine iSup_le fun ψ ↦ ?_
      calc Φ ψ = Φ ψ * 1 := (mul_one _).symm
        _ = Φ ψ * (⨆ x : X, ψ x) := by rw [isInhabitedWeight_iff.mp ψ.isInhabited]
        _ = ⨆ x : X, Φ ψ * ψ x := Quantale.mul_iSup_distrib
        _ ≤ ⨆ x : X, weightPullback (yonedaDWeight α) (yonedaDWeight_isQOrderPreserving α)
              Φ.toWeight x :=
            iSup_mono fun x ↦
              ((le_iSup (fun ψ' : ForwardCauchyWeight α ↦ Φ ψ' * ψ' x) ψ).trans_eq
                (eval_yonedaDWeight_eq_iSup α Φ x).symm).trans_eq
                  (weightPullback_apply _ _ _ x).symm
    · have hlift_sup : liftW (φ₁ ⊔ φ₂) = liftW φ₁ ⊔ liftW φ₂ := by
        apply Weight.ext; funext ψ; exact ψ.isIrreducible φ₁ φ₂
      rw [hord (φ₁ ⊔ φ₂), hlift_sup, Φ.isIrreducible, ← hord φ₁, ← hord φ₂]

@[simp, grind =] theorem dWeightJoin_toWeight (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (Φ : ForwardCauchyWeight (dWeightOrder α)) :
    (dWeightJoin α Φ).toWeight =
      weightPullback (yonedaDWeight α) (yonedaDWeight_isQOrderPreserving α) Φ.toWeight := by rfl

@[grind =] theorem dWeightJoin_apply (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (Φ : ForwardCauchyWeight (dWeightOrder α)) (x : X) :
    dWeightJoin α Φ x = Φ (yonedaDWeight α x) :=
  weightPullback_apply (yonedaDWeight α) (yonedaDWeight_isQOrderPreserving α) Φ.toWeight x

theorem dWeightJoin_apply_eq_iSup (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (Φ : ForwardCauchyWeight (dWeightOrder α)) (x : X) :
    dWeightJoin α Φ x = ⨆ ψ : ForwardCauchyWeight α, Φ ψ * ψ x :=
  (dWeightJoin_apply α Φ x).trans (eval_yonedaDWeight_eq_iSup α Φ x)

theorem isWeightedSup_dWeightOrder_dWeightJoin (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (Φ : ForwardCauchyWeight (dWeightOrder α)) :
    IsWeightedSup (dWeightOrder α) Φ.toWeight (dWeightJoin α Φ) := by
  rw [isWeightedSup_iff]
  intro ψ
  rw [dWeightOrder_apply, weightOrder_apply, weightOrder_apply]
  have hstep : ∀ χ : ForwardCauchyWeight α,
      Φ.toWeight χ ⇨ᵣ yonedaWeight (dWeightOrder α) ψ χ =
        ⨅ x : X, Φ χ ⇨ᵣ (χ x ⇨ᵣ ψ x) := fun χ ↦ by
    rw [yonedaWeight_apply, dWeightOrder_apply, weightOrder_apply, rightMulResiduation_iInf]
  simp_rw [hstep]
  rw [iInf_comm]
  refine iInf_congr fun x ↦ ?_
  rw [dWeightJoin_apply_eq_iSup, iSup_rightMulResiduation]
  exact iInf_congr fun χ ↦ mul_rightMulResiduation (Φ χ) (χ x) (ψ x)

/-- A `[0,1]`-ordered set is `D`-cocomplete if every forward Cauchy weight admits a supremum. -/
def IsDCocomplete (α : QOrder (Order.TNormQuantale T.toTNorm) X) : Prop :=
  ∀ φ : ForwardCauchyWeight α, ∃ a : X, IsWeightedSup α φ.toWeight a

theorem isDCocomplete_def (α : QOrder (Order.TNormQuantale T.toTNorm) X) :
    IsDCocomplete α = ∀ φ : ForwardCauchyWeight α, ∃ a : X, IsWeightedSup α φ.toWeight a := by rfl

theorem IsQCocomplete.isDCocomplete {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (h : IsQCocomplete α) : IsDCocomplete α :=
  fun φ ↦ (isQCocomplete_def α ▸ h) φ.toWeight

theorem isDCocomplete_iff_exists_leftAdjoint_yonedaDWeight
    (α : QOrder (Order.TNormQuantale T.toTNorm) X) :
    IsDCocomplete α ↔
      ∃ s : ForwardCauchyWeight α → X, IsQAdjunction (dWeightOrder α) α s (yonedaDWeight α) :=
  ⟨fun h ↦ ⟨fun φ ↦ Classical.choose (h φ),
      isQAdjunction_iff_eq.mpr fun φ y ↦ isWeightedSup_iff.mp (Classical.choose_spec (h φ)) y⟩,
    fun ⟨s, hs⟩ φ ↦ ⟨s φ, isWeightedSup_iff.mpr fun y ↦ isQAdjunction_iff_eq.mp hs φ y⟩⟩

/-- Chosen supremum `sup φ` of a forward Cauchy weight in a `D`-cocomplete `[0,1]`-order. -/
noncomputable def dSup (α : QOrder (Order.TNormQuantale T.toTNorm) X) (h : IsDCocomplete α)
    (φ : ForwardCauchyWeight α) : X :=
  Classical.choose (h φ)

theorem dSup_isWeightedSup (α : QOrder (Order.TNormQuantale T.toTNorm) X) (h : IsDCocomplete α)
    (φ : ForwardCauchyWeight α) : IsWeightedSup α φ.toWeight (dSup α h φ) :=
  Classical.choose_spec (h φ)

@[simp, grind =] theorem dSup_hom (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (h : IsDCocomplete α) (φ : ForwardCauchyWeight α) (y : X) :
    α (dSup α h φ) y = weightOrder α φ.toWeight (yonedaWeight α y) :=
  isWeightedSup_iff.mp (dSup_isWeightedSup α h φ) y

theorem dSup_isQAdjunction (α : QOrder (Order.TNormQuantale T.toTNorm) X) (h : IsDCocomplete α) :
    IsQAdjunction (dWeightOrder α) α (dSup α h) (yonedaDWeight α) :=
  isQAdjunction_iff_eq.mpr fun φ y ↦ dSup_hom α h φ y

theorem IsWeightedSup.eq_dSup {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (hsep : α.IsSeparated) (h : IsDCocomplete α) {φ : ForwardCauchyWeight α} {a : X}
    (ha : IsWeightedSup α φ.toWeight a) : a = dSup α h φ :=
  ha.unique hsep (dSup_isWeightedSup α h φ)

@[simp] theorem dSup_yonedaDWeight {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (hsep : α.IsSeparated) (h : IsDCocomplete α) (x : X) :
    dSup α h (yonedaDWeight α x) = x :=
  ((isWeightedSup_yonedaWeight α x).eq_dSup hsep h).symm

theorem dSup_eq_weightedSup {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (h : IsCompleteQLattice α) (φ : ForwardCauchyWeight α) :
    dSup α h.isQCocomplete.isDCocomplete φ = weightedSup α h.isQCocomplete φ.toWeight :=
  (dSup_isWeightedSup α h.isQCocomplete.isDCocomplete φ).eq_weightedSup
    h.isSeparated h.isQCocomplete

/-- A map `f : X → Y` is `[0,1]`-Scott continuous if it preserves `[0,1]`-order and preserves
existing suprema of forward Cauchy weights. -/
def IsQScottContinuous (αX : QOrder (Order.TNormQuantale T.toTNorm) X)
    (αY : QOrder (Order.TNormQuantale T.toTNorm) Y) (f : X → Y) : Prop :=
  ∃ hf : IsQOrderPreserving αX αY f,
    ∀ (φ : ForwardCauchyWeight αX) (a : X),
      IsWeightedSup αX φ.toWeight a → IsWeightedSup αY (dWeightMap f hf φ).toWeight (f a)

theorem isQScottContinuous_def (αX : QOrder (Order.TNormQuantale T.toTNorm) X)
    (αY : QOrder (Order.TNormQuantale T.toTNorm) Y) (f : X → Y) :
    IsQScottContinuous αX αY f = ∃ hf : IsQOrderPreserving αX αY f,
      ∀ (φ : ForwardCauchyWeight αX) (a : X),
        IsWeightedSup αX φ.toWeight a → IsWeightedSup αY (dWeightMap f hf φ).toWeight (f a) := by
  rfl

theorem IsQScottContinuous.isQOrderPreserving {αX : QOrder (Order.TNormQuantale T.toTNorm) X}
    {αY : QOrder (Order.TNormQuantale T.toTNorm) Y} {f : X → Y}
    (hf : IsQScottContinuous αX αY f) : IsQOrderPreserving αX αY f := hf.1

theorem IsQScottContinuous.id (α : QOrder (Order.TNormQuantale T.toTNorm) X) :
    IsQScottContinuous α α _root_.id :=
  ⟨IsQOrderPreserving.id α, fun φ a ha ↦ by rwa [dWeightMap_id]⟩

theorem IsQScottContinuous.comp {Z : Type*} {αX : QOrder (Order.TNormQuantale T.toTNorm) X}
    {αY : QOrder (Order.TNormQuantale T.toTNorm) Y}
    {αZ : QOrder (Order.TNormQuantale T.toTNorm) Z} {g : Y → Z} {f : X → Y}
    (hg : IsQScottContinuous αY αZ g) (hf : IsQScottContinuous αX αY f) :
    IsQScottContinuous αX αZ (g ∘ f) :=
  ⟨hg.1.comp hf.1, fun φ a ha ↦ by
    have h := hg.2 (dWeightMap f hf.1 φ) (f a) (hf.2 φ a ha)
    rwa [← dWeightMap_comp hf.1 hg.1 φ] at h⟩

/-- An element `a : X` is a Yoneda limit of a net `x : I → X` if
`α a y = ⨆ i, ⨅ j ≥ i, α (x j) y` for all `y : X`. -/
def IsYonedaLimit (α : QOrder (Order.TNormQuantale T.toTNorm) X) {I : Type u} [Preorder I]
    (x : I → X) (a : X) : Prop :=
  ∀ y : X, α a y = ⨆ i : I, ⨅ (j : I) (_ : i ≤ j), α (x j) y

theorem isYonedaLimit_def (α : QOrder (Order.TNormQuantale T.toTNorm) X) {I : Type u}
    [Preorder I] (x : I → X) (a : X) :
    IsYonedaLimit α x a = ∀ y : X, α a y = ⨆ i : I, ⨅ (j : I) (_ : i ≤ j), α (x j) y := by rfl

/-- An element is a Yoneda limit of a forward Cauchy net if and only if it is a supremum of the
associated forward Cauchy weight. -/
theorem isYonedaLimit_iff_isWeightedSup {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)] {x : I → X}
    (hx : IsForwardCauchyNet α x) (a : X) :
    IsYonedaLimit α x a ↔ IsWeightedSup α (forwardCauchyWeightOfNet α x) a := by
  suffices ∀ y : X, weightOrder α (forwardCauchyWeightOfNet α x) (yonedaWeight α y) =
      ⨆ i : I, ⨅ (j : I) (_ : i ≤ j), α (x j) y by
    simp only [isYonedaLimit_def, isWeightedSup_iff, this]
  intro y
  apply le_antisymm
  · let c : I → Order.TNormQuantale T.toTNorm :=
      fun i₀ ↦ ⨅ (k : I) (_ : i₀ ≤ k) (j : I) (_ : k ≤ j), α (x k) (x j)
    set A := weightOrder α (forwardCauchyWeightOfNet α x) (yonedaWeight α y)
    have hstep : ∀ i₀ : I, c i₀ * A ≤ ⨆ i : I, ⨅ (k : I) (_ : i ≤ k), α (x k) y := fun i₀ ↦ by
      refine (le_iInf₂ fun k hik ↦ ?_).trans
        (le_iSup (fun i : I ↦ ⨅ (k' : I) (_ : i ≤ k'), α (x k') y) i₀)
      have hck : c i₀ ≤ forwardCauchyWeightOfNet α x (x k) :=
        (iInf₂_le k hik).trans
          (le_iSup (fun m : I ↦ ⨅ (j : I) (_ : m ≤ j), α (x k) (x j)) k)
      have hAk : A ≤ forwardCauchyWeightOfNet α x (x k) ⇨ᵣ α (x k) y := by
        change weightOrder α (forwardCauchyWeightOfNet α x) (yonedaWeight α y) ≤ _
        rw [weightOrder_apply, ← yonedaWeight_apply α y (x k)]
        exact iInf_le _ (x k)
      exact (mul_le_mul' hck hAk).trans (mul_le_iff_le_rightMulResiduation.mpr le_rfl)
    calc A = ⊤ * A := by rw [← tnormQuantale_one_eq_top, one_mul]
      _ = (⨆ i₀ : I, c i₀) * A := by rw [hx]
      _ = ⨆ i₀ : I, c i₀ * A := Quantale.iSup_mul_distrib
      _ ≤ ⨆ i : I, ⨅ (k : I) (_ : i ≤ k), α (x k) y := iSup_le hstep
  · rw [weightOrder_apply]
    refine iSup_le fun i ↦ le_iInf fun z ↦ mul_le_iff_le_rightMulResiduation.mp ?_
    rw [forwardCauchyWeightOfNet_apply, Quantale.iSup_mul_distrib]
    refine iSup_le fun k ↦ ?_
    obtain ⟨m, him, hkm⟩ := directed_of (· ≤ ·) i k
    rw [yonedaWeight_apply, mul_comm]
    exact (mul_le_mul' (iInf₂_le m him) (iInf₂_le m hkm)).trans (α.trans_mul_le z (x m) y)

/-- `[0,1]`-Scott continuity coincides with preservation of Yoneda limits of forward Cauchy nets
when `X` and `Y` lie in the same universe. -/
theorem isQScottContinuous_iff_preservesYonedaLimits {Y' : Type u}
    {αX : QOrder (Order.TNormQuantale T.toTNorm) X}
    {αY : QOrder (Order.TNormQuantale T.toTNorm) Y'} {f : X → Y'} :
    IsQScottContinuous αX αY f ↔
      IsQOrderPreserving αX αY f ∧
        ∀ {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)] (x : I → X) (a : X),
          IsForwardCauchyNet αX x → IsYonedaLimit αX x a → IsYonedaLimit αY (f ∘ x) (f a) := by
  have hnet_map : ∀ (hf : IsQOrderPreserving αX αY f) {I : Type u} [Preorder I]
      [IsDirected I (· ≤ ·)] {x : I → X} (hx : IsForwardCauchyNet αX x),
      IsForwardCauchyNet αY (f ∘ x) ∧
        weightMap f hf (forwardCauchyWeightOfNet αX x) = forwardCauchyWeightOfNet αY (f ∘ x) := by
    intro hf I _ _ x hx
    have hfx : IsForwardCauchyNet αY (f ∘ x) := by
      rw [isForwardCauchyNet_def] at hx ⊢
      refine top_unique (hx.symm.trans_le ?_)
      exact iSup_mono fun i ↦ iInf₂_mono fun j _ ↦ iInf₂_mono fun l _ ↦
        isQOrderPreserving_iff.mp hf (x j) (x l)
    refine ⟨hfx, ?_⟩
    apply Weight.ext; funext w
    rw [weightMap_apply, forwardCauchyWeightOfNet_apply]
    apply le_antisymm
    · refine iSup_le fun z ↦ ?_
      rw [forwardCauchyWeightOfNet_apply, Quantale.iSup_mul_distrib]
      refine iSup_le fun i ↦ (le_iInf₂ fun j hij ↦ ?_).trans
        (le_iSup (fun i' : I ↦ ⨅ (j' : I) (_ : i' ≤ j'), αY w (f (x j'))) i)
      exact (mul_le_mul' ((iInf₂_le j hij).trans (isQOrderPreserving_iff.mp hf z (x j)))
        le_rfl).trans (αY.trans_mul_le w (f z) (f (x j)))
    · let c : I → Order.TNormQuantale T.toTNorm :=
        fun i₀ ↦ ⨅ (k : I) (_ : i₀ ≤ k) (j : I) (_ : k ≤ j), αX (x k) (x j)
      have hstep : ∀ i₀ : I,
          c i₀ * (⨆ i : I, ⨅ (j : I) (_ : i ≤ j), αY w (f (x j))) ≤
            ⨆ z : X, forwardCauchyWeightOfNet αX x z * αY w (f z) := fun i₀ ↦ by
        rw [Quantale.mul_iSup_distrib]
        refine iSup_le fun i ↦ ?_
        obtain ⟨k, hik, hi₀k⟩ := directed_of (· ≤ ·) i i₀
        refine (mul_le_mul' ((iInf₂_le k hi₀k).trans
          (le_iSup (fun m : I ↦ ⨅ (j : I) (_ : m ≤ j), αX (x k) (x j)) k))
          (iInf₂_le k hik)).trans
          (le_iSup (fun z : X ↦ forwardCauchyWeightOfNet αX x z * αY w (f z)) (x k))
      calc (⨆ i : I, ⨅ (j : I) (_ : i ≤ j), αY w (f (x j)))
          = ⊤ * (⨆ i : I, ⨅ (j : I) (_ : i ≤ j), αY w (f (x j))) := by
              rw [← tnormQuantale_one_eq_top, one_mul]
        _ = (⨆ i₀ : I, c i₀) * (⨆ i : I, ⨅ (j : I) (_ : i ≤ j), αY w (f (x j))) := by rw [hx]
        _ = ⨆ i₀ : I, c i₀ * (⨆ i : I, ⨅ (j : I) (_ : i ≤ j), αY w (f (x j))) :=
              Quantale.iSup_mul_distrib
        _ ≤ ⨆ z : X, forwardCauchyWeightOfNet αX x z * αY w (f z) := iSup_le hstep
  constructor
  · rintro ⟨hf, hsc⟩
    refine ⟨hf, fun {I} hPre hNe hDir x a hx ha ↦ ?_⟩
    obtain ⟨hfx, hmap⟩ := hnet_map hf hx
    rw [isYonedaLimit_iff_isWeightedSup hfx]
    let φ : ForwardCauchyWeight αX :=
      ⟨forwardCauchyWeightOfNet αX x, ⟨I, hPre, hNe, hDir, x, hx, rfl⟩⟩
    have hsup := hsc φ a ((isYonedaLimit_iff_isWeightedSup hx a).mp ha)
    simpa [φ, dWeightMap_toWeight, hmap] using hsup
  · rintro ⟨hf, hlim⟩
    refine ⟨hf, fun φ a ha ↦ ?_⟩
    obtain ⟨I, hPre, hNe, hDir, x, hx, hφx⟩ := φ.isForwardCauchy
    let _ := hPre; let _ := hNe; let _ := hDir
    obtain ⟨hfx, hmap⟩ := hnet_map hf hx
    have ha_lim : IsYonedaLimit αX x a :=
      (isYonedaLimit_iff_isWeightedSup hx a).mpr (hφx ▸ ha)
    have hfa := (isYonedaLimit_iff_isWeightedSup hfx (f a)).mp (hlim x a hx ha_lim)
    simpa [dWeightMap_toWeight, hφx, hmap] using hfa

end SubmonadAndScott

/-! ### Categories `[0,1]-Ord^↑` and `[0,1]-DCPO` -/

/-- Bundled `[0,1]`-Scott continuous morphism. -/
@[ext]
structure QScottHom {T : Order.ContinuousTNorm} {X : Type u} {Y : Type v}
    (αX : QOrder (Order.TNormQuantale T.toTNorm) X)
    (αY : QOrder (Order.TNormQuantale T.toTNorm) Y) where
  /-- Underlying map `X → Y`. -/
  toFun : X → Y
  /-- `[0,1]`-Scott continuity property. -/
  scottContinuous' : IsQScottContinuous αX αY toFun

/-- The category `[0,1]-Ord^↑` of `[0,1]`-ordered sets and `[0,1]`-Scott continuous maps. -/
structure OrdUpCat (T : Order.ContinuousTNorm) : Type (u + 1) where
  /-- Carrier type. -/
  carrier : Type u
  /-- The `[0,1]`-order structure. -/
  str : QOrder (Order.TNormQuantale T.toTNorm) carrier

/-- The category `[0,1]-DCPO` of separated `D`-cocomplete `[0,1]`-ordered sets and `[0,1]`-Scott
continuous maps. -/
structure DCPOCat (T : Order.ContinuousTNorm) : Type (u + 1) where
  /-- Carrier type. -/
  carrier : Type u
  /-- The `[0,1]`-order structure. -/
  str : QOrder (Order.TNormQuantale T.toTNorm) carrier
  /-- Separation property. -/
  isSeparated' : str.IsSeparated
  /-- `D`-cocompleteness property. -/
  isDCocomplete' : IsDCocomplete str

section ScottCategories

variable {T : Order.ContinuousTNorm}

instance instCoeSortOrdUpCat : CoeSort (OrdUpCat.{u} T) (Type u) := ⟨OrdUpCat.carrier⟩

instance instCategoryOrdUpCat : Category.{u} (OrdUpCat.{u} T) where
  Hom X Y := QScottHom X.str Y.str
  id X := ⟨_root_.id, IsQScottContinuous.id X.str⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.scottContinuous'.comp f.scottContinuous'⟩

instance instCoeSortDCPOCat : CoeSort (DCPOCat.{u} T) (Type u) := ⟨DCPOCat.carrier⟩

instance instCategoryDCPOCat : Category.{u} (DCPOCat.{u} T) where
  Hom X Y := QScottHom X.str Y.str
  id X := ⟨_root_.id, IsQScottContinuous.id X.str⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.scottContinuous'.comp f.scottContinuous'⟩

end ScottCategories

/-! ### Underlying dcpo, ideal representation, and Scott continuity equivalence -/

section UnderlyingDCPOAndIdeals

variable {T : Order.ContinuousTNorm} {X : Type u} {Y : Type v}

/-- Forward Cauchy weight `z ↦ ⨆ d ∈ D, α z d.val` associated with a nonempty directed subset of
`UnderlyingOrder α`. -/
noncomputable def directedSetDWeight (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (D : Set (UnderlyingOrder α)) (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) :
    ForwardCauchyWeight α where
  toWeight :=
    { toFun := fun z ↦ ⨆ d ∈ D, α z d.val
      isWeight' := isWeight_iff.mpr fun z₁ z₂ ↦ by
        simp_rw [iSup_mul_distrib_sort]
        exact iSup₂_le fun d hd ↦
          (α.trans_mul_le z₁ z₂ d.val).trans (le_iSup₂_of_le d hd le_rfl) }
  isForwardCauchy' := by
    let I : Type u := { d : UnderlyingOrder α // d ∈ D }
    let instNe : Nonempty I := hne.to_subtype
    let instDir : IsDirected I (· ≤ ·) :=
      ⟨fun a b ↦ let ⟨c, hc, ha, hb⟩ := hdir a.1 a.2 b.1 b.2; ⟨⟨c, hc⟩, ha, hb⟩⟩
    refine ⟨I, inferInstance, instNe, instDir, fun d ↦ d.1.val, ?_, ?_⟩
    · refine top_unique (le_iSup_of_le (Classical.choice instNe)
        (le_iInf₂ fun j _ ↦ le_iInf₂ fun l hjl ↦ ?_))
      exact tnormQuantale_one_eq_top ▸ UnderlyingOrder.le_iff.mp hjl
    · apply Weight.ext; funext z
      change (⨆ d ∈ D, α z d.val) = forwardCauchyWeightOfNet α (fun d : I ↦ d.1.val) z
      rw [forwardCauchyWeightOfNet_apply]
      have htail : ∀ d : I, (⨅ (j : I) (_ : d ≤ j), α z j.1.val) = α z d.1.val := fun d ↦
        le_antisymm (iInf₂_le d le_rfl) (le_iInf₂ fun j hdj ↦
          (one_mul (α z d.1.val)).symm.trans_le
            ((mul_le_mul' (UnderlyingOrder.le_iff.mp hdj) le_rfl).trans
              (α.trans_mul_le z d.1.val j.1.val)))
      simp_rw [htail]
      exact le_antisymm (iSup₂_le fun d hd ↦ le_iSup (fun i : I ↦ α z i.1.val) ⟨d, hd⟩)
        (iSup_le fun i ↦ le_iSup₂_of_le i.1 i.2 le_rfl)

@[simp, grind =] theorem directedSetDWeight_apply
    (α : QOrder (Order.TNormQuantale T.toTNorm) X) (D : Set (UnderlyingOrder α))
    (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) (z : X) :
    directedSetDWeight α D hne hdir z = ⨆ d ∈ D, α z d.val := by rfl

/-- The underlying preorder of every `D`-cocomplete `[0,1]`-ordered set is directed complete. -/
theorem isDirectedComplete_underlyingOrder {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (h : IsDCocomplete α) : Order.IsDirectedComplete (UnderlyingOrder α) := by
  rw [Order.isDirectedComplete_iff]
  intro D hne hdir
  let φ := directedSetDWeight α D hne hdir
  refine ⟨⟨dSup α h φ⟩, ?_⟩
  have hhom : ∀ y : X, α (dSup α h φ) y = ⨅ d ∈ D, α d.val y := fun y ↦ by
    rw [dSup_hom, weightOrder_apply]
    have hswap : ∀ z : X, (φ.toWeight z ⇨ᵣ yonedaWeight α y z) =
        ⨅ d ∈ D, α z d.val ⇨ᵣ α z y := fun z ↦ by
      rw [yonedaWeight_apply, directedSetDWeight_apply]
      simp only [iSup_rightMulResiduation]
    simp_rw [hswap]
    rw [iInf_biInf_comm]
    exact iInf_congr fun d ↦ iInf_congr fun _ ↦ iInf_hom_resid_hom α d.val y
  have hiff : ∀ y : UnderlyingOrder α, (⟨dSup α h φ⟩ : UnderlyingOrder α) ≤ y ↔ ∀ d ∈ D, d ≤ y :=
    fun y ↦ by simp [UnderlyingOrder.le_iff, hhom, le_iInf_iff]
  exact ⟨fun d hd ↦ (hiff _).mp le_rfl d hd, fun y hy ↦ (hiff y).mpr hy⟩

private theorem tail_qSetInf_eq_one (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (h : IsCompleteQLattice α) {I : Type u} [Preorder I] (x : I → X) (i : I) :
    forwardCauchyWeightOfNet α x (qSetInf α h (x '' Set.Ici i)) = 1 := by
  refine le_antisymm (le_top.trans_eq tnormQuantale_one_eq_top.symm) ?_
  have hself : (1 : Order.TNormQuantale T.toTNorm) ≤
      α (qSetInf α h (x '' Set.Ici i)) (qSetInf α h (x '' Set.Ici i)) := α.refl_ge_one _
  rw [hom_qSetInf] at hself
  have h1 : (1 : Order.TNormQuantale T.toTNorm) ≤
      ⨅ (j : I) (_ : i ≤ j), α (qSetInf α h (x '' Set.Ici i)) (x j) :=
    le_iInf₂ fun j hij ↦ (le_iInf₂_iff.mp hself) (x j) ⟨j, hij, rfl⟩
  rw [forwardCauchyWeightOfNet_apply]
  exact h1.trans (le_iSup (fun k : I ↦ ⨅ (j : I) (_ : k ≤ j), α _ (x j)) i)

private theorem isIdeal_setOf_eq_one (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (h : IsCompleteQLattice α) (φ : ForwardCauchyWeight α) :
    Order.IsIdeal {x : UnderlyingOrder α | φ x.val = 1} := by
  obtain ⟨I, hPre, hNe, hDir, x, _, hφx⟩ := φ.isForwardCauchy
  let _ := hPre; let _ := hNe; let _ := hDir
  let i₀ := Classical.choice hNe
  have ha_mem : φ (qSetInf α h (x '' Set.Ici i₀)) = 1 :=
    (congrArg (fun W : Weight α ↦ W _) hφx).trans (tail_qSetInf_eq_one α h x i₀)
  exact
    { IsLowerSet := fun u v huv hu ↦ le_antisymm (le_top.trans_eq tnormQuantale_one_eq_top.symm) <|
        by
          have hu1 : φ u.val = 1 := hu
          have h1 : (1 : Order.TNormQuantale T.toTNorm) ≤ φ u.val * α v.val u.val := by
            rw [hu1, one_mul]; exact UnderlyingOrder.le_iff.mp huv
          exact h1.trans (isWeight_iff.mp φ.toWeight.isWeight v.val u.val)
      Nonempty := ⟨⟨qSetInf α h (x '' Set.Ici i₀)⟩, ha_mem⟩
      Directed := fun u hu v hv ↦ by
        let w : UnderlyingOrder α := ⟨qSetSup α h {u.val, v.val}⟩
        have hw_self : (1 : Order.TNormQuantale T.toTNorm) ≤ α w.val w.val := α.refl_ge_one w.val
        rw [hom_qSetSup] at hw_self
        have huw : u ≤ w :=
          UnderlyingOrder.le_iff.mpr ((le_iInf₂_iff.mp hw_self) u.val (Set.mem_insert _ _))
        have hvw : v ≤ w :=
          UnderlyingOrder.le_iff.mpr ((le_iInf₂_iff.mp hw_self) v.val
            (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        refine ⟨w, ?_, huw, hvw⟩
        change φ w.val = 1
        have hhom_sup : ∀ z : X, α w.val z = α u.val z ⊓ α v.val z := fun z ↦ by
          rw [hom_qSetSup]
          exact le_antisymm
            (le_inf (iInf₂_le u.val (Set.mem_insert _ _))
              (iInf₂_le v.val (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
            (le_iInf₂ fun s hs ↦ by
              rcases hs with rfl | hsv
              · exact inf_le_left
              · rw [Set.mem_singleton_iff.mp hsv]; exact inf_le_right)
        let p := φ w.val
        have hcoy : coyonedaWeight α w.val p =
            coyonedaWeight α u.val p ⊔ coyonedaWeight α v.val p := by
          apply Weight.ext; funext z
          simp only [coyonedaWeight_apply, Weight.sup_apply, hhom_sup z, tnormQuantale_inf_resid]
        have hirr_eq : φ w.val ⇨ᵣ p = (φ u.val ⇨ᵣ p) ⊔ (φ v.val ⇨ᵣ p) := by
          rw [← weightOrder_coyonedaWeight α φ.toWeight, hcoy, φ.isIrreducible,
            weightOrder_coyonedaWeight, weightOrder_coyonedaWeight]
        have hu1 : φ u.val = 1 := hu
        have hv1 : φ v.val = 1 := hv
        have hp1 : (1 : Order.TNormQuantale T.toTNorm) ≤ p := by
          have hself : (1 : Order.TNormQuantale T.toTNorm) ≤ φ w.val ⇨ᵣ p :=
            rightMulResiduation_self_ge_one p
          rwa [hirr_eq, hu1, hv1, one_rightMulResiduation, sup_idem] at hself
        exact le_antisymm (le_top.trans_eq tnormQuantale_one_eq_top.symm) hp1 }

/-- The order ideal `Λ(φ) = {x ∈ X₀ | φ x = 1}` associated with a forward Cauchy weight on a
complete `[0,1]`-lattice. -/
noncomputable def idealOfForwardCauchy (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (h : IsCompleteQLattice α) (φ : ForwardCauchyWeight α) : Order.Ideal (UnderlyingOrder α) :=
  (isIdeal_setOf_eq_one α h φ).toIdeal

@[simp] theorem mem_idealOfForwardCauchy_iff (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (h : IsCompleteQLattice α) (φ : ForwardCauchyWeight α) (x : UnderlyingOrder α) :
    x ∈ idealOfForwardCauchy α h φ ↔ φ x.val = 1 :=
  Order.Ideal.mem_toIdeal (isIdeal_setOf_eq_one α h φ)

/-- Every forward Cauchy weight on a complete `[0,1]`-lattice equals `⨆ x ∈ Λ(φ), α(-, x)`. -/
theorem forwardCauchyWeight_eq_iSup_idealOfForwardCauchy
    (α : QOrder (Order.TNormQuantale T.toTNorm) X) (h : IsCompleteQLattice α)
    (φ : ForwardCauchyWeight α) (z : X) :
    φ z = ⨆ x ∈ idealOfForwardCauchy α h φ, α z x.val := by
  apply le_antisymm
  · obtain ⟨I, hPre, hNe, hDir, x, _, hφx⟩ := φ.isForwardCauchy
    let _ := hPre; let _ := hNe; let _ := hDir
    let a : I → X := fun i ↦ qSetInf α h (x '' Set.Ici i)
    have ha_hom : ∀ i : I, α z (a i) = ⨅ (j : I) (_ : i ≤ j), α z (x j) := fun i ↦ by
      rw [hom_qSetInf]
      refine le_antisymm
        (le_iInf₂ fun j hij ↦ iInf₂_le (x j) ⟨j, hij, rfl⟩)
        (le_iInf₂ fun w hw ↦ by rcases hw with ⟨j, hij, rfl⟩; exact iInf₂_le j hij)
    have ha_mem : ∀ i : I, (⟨a i⟩ : UnderlyingOrder α) ∈ idealOfForwardCauchy α h φ := fun i ↦
      (mem_idealOfForwardCauchy_iff α h φ ⟨a i⟩).mpr
        ((congrArg (fun W : Weight α ↦ W _) hφx).trans (tail_qSetInf_eq_one α h x i))
    have hφz : φ z = forwardCauchyWeightOfNet α x z := congrArg (fun W : Weight α ↦ W z) hφx
    rw [hφz, forwardCauchyWeightOfNet_apply]
    exact iSup_le fun i ↦ (ha_hom i).symm.trans_le
      (le_iSup₂_of_le (⟨a i⟩ : UnderlyingOrder α) (ha_mem i) le_rfl)
  · refine iSup₂_le fun u hu ↦ ?_
    have hu1 : φ u.val = 1 := (mem_idealOfForwardCauchy_iff α h φ u).mp hu
    calc α z u.val = 1 * α z u.val := (one_mul _).symm
      _ = φ u.val * α z u.val := by rw [hu1]
      _ ≤ φ z := isWeight_iff.mp φ.toWeight.isWeight z u.val

/-- The supremum `dSup α _ φ` of a forward Cauchy weight on a complete `[0,1]`-lattice satisfies
`α (dSup φ) y = ⨅ u ∈ Λ(φ), α u y` and is the least upper bound of `Λ(φ)` in `UnderlyingOrder α`. -/
theorem dSup_hom_eq_biInf_idealOfForwardCauchy (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (h : IsCompleteQLattice α) (φ : ForwardCauchyWeight α) (y : X) :
    α (dSup α h.isQCocomplete.isDCocomplete φ) y =
      ⨅ u ∈ idealOfForwardCauchy α h φ, α u.val y := by
  rw [dSup_hom, weightOrder_apply]
  have hswap : ∀ z : X,
      (φ.toWeight z ⇨ᵣ yonedaWeight α y z) =
        ⨅ u ∈ (idealOfForwardCauchy α h φ : Set (UnderlyingOrder α)), α z u.val ⇨ᵣ α z y :=
    fun z ↦ by
      rw [yonedaWeight_apply, forwardCauchyWeight_eq_iSup_idealOfForwardCauchy α h φ z]
      simp only [SetLike.mem_coe, iSup_rightMulResiduation]
  simp_rw [hswap]
  rw [iInf_biInf_comm]
  simpa only [SetLike.mem_coe] using
    (iInf_congr fun u ↦
      iInf_congr fun (_ : u ∈ (idealOfForwardCauchy α h φ : Set (UnderlyingOrder α))) ↦
        iInf_hom_resid_hom α u.val y)

theorem isLUB_idealOfForwardCauchy_dSup (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (h : IsCompleteQLattice α) (φ : ForwardCauchyWeight α) :
    IsLUB (idealOfForwardCauchy α h φ : Set (UnderlyingOrder α))
      ⟨dSup α h.isQCocomplete.isDCocomplete φ⟩ := by
  have hiff : ∀ y : UnderlyingOrder α,
      (⟨dSup α h.isQCocomplete.isDCocomplete φ⟩ : UnderlyingOrder α) ≤ y ↔
        ∀ u ∈ idealOfForwardCauchy α h φ, u ≤ y := fun y ↦ by
    simp [UnderlyingOrder.le_iff, dSup_hom_eq_biInf_idealOfForwardCauchy α h φ y.val, le_iInf_iff]
  exact ⟨fun u hu ↦ (hiff _).mp le_rfl u hu, fun y hy ↦ (hiff y).mpr hy⟩

theorem dSup_eq_qSetSup_idealOfForwardCauchy (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (h : IsCompleteQLattice α) (φ : ForwardCauchyWeight α) :
    dSup α h.isQCocomplete.isDCocomplete φ =
      qSetSup α h (UnderlyingOrder.val '' (idealOfForwardCauchy α h φ : Set (UnderlyingOrder α))) :=
  by
    have heq : ∀ y : X,
        α (dSup α h.isQCocomplete.isDCocomplete φ) y =
          α (qSetSup α h
            (UnderlyingOrder.val '' (idealOfForwardCauchy α h φ : Set (UnderlyingOrder α)))) y :=
      fun y ↦ by
        rw [dSup_hom_eq_biInf_idealOfForwardCauchy α h φ y, hom_qSetSup]
        exact le_antisymm
          (le_iInf₂ fun w hw ↦ by rcases hw with ⟨u, hu, rfl⟩; exact iInf₂_le u hu)
          (le_iInf₂ fun u hu ↦ iInf₂_le u.val ⟨u, hu, rfl⟩)
    exact QOrder.isSeparated_iff.mp h.isSeparated
      (heq _ ▸ α.refl_ge_one _) ((heq _).symm ▸ α.refl_ge_one _)

/-- A `[0,1]`-order-preserving map between complete `[0,1]`-lattices is `[0,1]`-Scott continuous
if and only if the induced map on underlying complete lattices is Scott continuous. -/
theorem isQScottContinuous_iff_scottContinuous {αX : QOrder (Order.TNormQuantale T.toTNorm) X}
    {αY : QOrder (Order.TNormQuantale T.toTNorm) Y} (hX : IsCompleteQLattice αX)
    (hY : IsCompleteQLattice αY) {f : X → Y} (hf : IsQOrderPreserving αX αY f) :
    IsQScottContinuous αX αY f ↔ ScottContinuous (UnderlyingOrder.mapOrderHom f hf) := by
  have hyon_pull : ∀ (D : Set (UnderlyingOrder αX)) (y : Y),
      (⨅ z : X, (⨆ d ∈ D, αX z d.val) ⇨ᵣ αY (f z) y) = ⨅ d ∈ D, αY (f d.val) y := fun D y ↦ by
    simp only [iSup_rightMulResiduation]
    rw [iInf_biInf_comm]
    refine iInf_congr fun d ↦ iInf_congr fun _ ↦ ?_
    have hy := weightOrder_yonedaWeight αX d.val
      (weightPullback f hf (yonedaWeight αY y))
    rw [weightOrder_apply] at hy
    simpa only [yonedaWeight_apply, weightPullback_apply] using hy
  constructor
  · rintro ⟨_, hsc⟩ D hne hdir u hu
    let ψ := directedSetDWeight αX D hne hdir
    have hu_sup : IsWeightedSup αX ψ.toWeight u.val := by
      rw [isWeightedSup_iff]
      intro x
      rw [weightOrder_apply]
      have hswap : ∀ z : X, (ψ.toWeight z ⇨ᵣ yonedaWeight αX x z) =
          ⨅ d ∈ D, αX z d.val ⇨ᵣ αX z x := fun z ↦ by
        rw [yonedaWeight_apply, directedSetDWeight_apply]
        simp only [iSup_rightMulResiduation]
      simp_rw [hswap]
      rw [iInf_biInf_comm]
      have hrhs : (⨅ d ∈ D, ⨅ z : X, αX z d.val ⇨ᵣ αX z x) = ⨅ d ∈ D, αX d.val x :=
        iInf_congr fun d ↦ iInf_congr fun _ ↦ iInf_hom_resid_hom αX d.val x
      rw [hrhs]
      refine (hom_eq_biInf_of_isLUB_of_cotensors (exists_isCotensor_of_isQComplete hX.isQComplete)
        (S := UnderlyingOrder.val '' D) (fun z ↦ ?_) x).trans ?_
      · rw [← UnderlyingOrder.le_iff (x := u) (y := ⟨z⟩), isLUB_le_iff hu]
        exact ⟨fun hz w hw ↦ by rcases hw with ⟨d, hd, rfl⟩; exact hz hd,
          fun hz d hd ↦ hz d.val ⟨d, hd, rfl⟩⟩
      · exact le_antisymm
          (le_iInf₂ fun d hd ↦ iInf₂_le d.val ⟨d, hd, rfl⟩)
          (le_iInf₂ fun w hw ↦ by rcases hw with ⟨d, hd, rfl⟩; exact iInf₂_le d hd)
    have hfu := hsc ψ u.val hu_sup
    have hfu_eq : ∀ y : Y, αY (f u.val) y = ⨅ d ∈ D, αY (f d.val) y := fun y ↦ by
      rw [isWeightedSup_iff.mp hfu y, dWeightMap_toWeight,
        isQAdjunction_iff_eq.mp (weightMap_weightPullback_isQAdjunction f hf), weightOrder_apply]
      have hcongr : ∀ z : X,
          ψ.toWeight z ⇨ᵣ weightPullback f hf (yonedaWeight αY y) z =
            (⨆ d ∈ D, αX z d.val) ⇨ᵣ αY (f z) y := fun z ↦ by
        rw [directedSetDWeight_apply, weightPullback_apply, yonedaWeight_apply]
      simp_rw [hcongr]
      exact hyon_pull D y
    have hiff : ∀ y : UnderlyingOrder αY,
        UnderlyingOrder.mapOrderHom f hf u ≤ y ↔
          ∀ b ∈ UnderlyingOrder.mapOrderHom f hf '' D, b ≤ y := fun y ↦ by
      simp only [UnderlyingOrder.le_iff, UnderlyingOrder.mapOrderHom_apply_val,
        hfu_eq y.val, le_iInf_iff, Set.mem_image, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
    exact ⟨fun b hb ↦ (hiff _).mp le_rfl b hb, fun y hy ↦ (hiff y).mpr hy⟩
  · intro hsc
    refine ⟨hf, fun φ a ha ↦ isWeightedSup_iff.mpr fun y ↦ ?_⟩
    let I := idealOfForwardCauchy αX hX φ
    have hlub_I : IsLUB (I : Set (UnderlyingOrder αX)) ⟨a⟩ := by
      rw [ha.eq_dSup hX.isSeparated hX.isQCocomplete.isDCocomplete]
      exact isLUB_idealOfForwardCauchy_dSup αX hX φ
    have hlub_fI : IsLUB (UnderlyingOrder.mapOrderHom f hf '' (I : Set (UnderlyingOrder αX)))
        (UnderlyingOrder.mapOrderHom f hf ⟨a⟩) :=
      hsc I.nonempty I.directed hlub_I
    have hfa_hom : αY (f a) y = ⨅ d ∈ (I : Set (UnderlyingOrder αX)), αY (f d.val) y := by
      have h1 := hom_eq_biInf_of_isLUB_of_cotensors
        (exists_isCotensor_of_isQComplete hY.isQComplete)
        (S := (fun d : UnderlyingOrder αX ↦ f d.val) '' (I : Set (UnderlyingOrder αX)))
        (a := f a) (fun z ↦ ?_) y
      · refine h1.trans (le_antisymm
          (le_iInf₂ fun d hd ↦ iInf₂_le (f d.val) ⟨d, hd, rfl⟩)
          (le_iInf₂ fun w hw ↦ by rcases hw with ⟨d, hd, rfl⟩; exact iInf₂_le d hd))
      · have hval : (UnderlyingOrder.mapOrderHom f hf ⟨a⟩).val = f a :=
          UnderlyingOrder.mapOrderHom_apply_val f hf ⟨a⟩
        rw [← hval, ← UnderlyingOrder.le_iff (x := UnderlyingOrder.mapOrderHom f hf ⟨a⟩) (y := ⟨z⟩),
          isLUB_le_iff hlub_fI]
        constructor
        · intro hz w hw
          rcases hw with ⟨d, hd, rfl⟩
          have hmem : UnderlyingOrder.mapOrderHom f hf d ∈
              UnderlyingOrder.mapOrderHom f hf '' (I : Set (UnderlyingOrder αX)) := ⟨d, hd, rfl⟩
          simpa only [UnderlyingOrder.le_iff, UnderlyingOrder.mapOrderHom_apply_val] using hz hmem
        · intro hz b hb
          rcases hb with ⟨d, hd, rfl⟩
          simpa only [UnderlyingOrder.le_iff, UnderlyingOrder.mapOrderHom_apply_val] using
            hz (f d.val) ⟨d, hd, rfl⟩
    rw [hfa_hom, dWeightMap_toWeight,
      isQAdjunction_iff_eq.mp (weightMap_weightPullback_isQAdjunction f hf), weightOrder_apply]
    have hφ_eq : ∀ z : X,
        φ.toWeight z ⇨ᵣ weightPullback f hf (yonedaWeight αY y) z =
          (⨆ d ∈ (I : Set (UnderlyingOrder αX)), αX z d.val) ⇨ᵣ αY (f z) y := fun z ↦ by
      rw [forwardCauchyWeight_eq_iSup_idealOfForwardCauchy αX hX φ z,
        weightPullback_apply, yonedaWeight_apply]
      simp only [SetLike.mem_coe]
      rfl
    simp_rw [hφ_eq]
    exact (hyon_pull (I : Set (UnderlyingOrder αX)) y).symm

end UnderlyingDCPOAndIdeals

end Papers.arxiv_2102_02939
