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

public import PaperLib.Order.Frame.Regular
public import PaperLib.Order.Lattice.ContinuousTNorm
public import Papers.arxiv_2102_02939.ForwardCauchy
public import Papers.arxiv_2102_02939.QuantaleOrder

/-!
# `[0,1]`-Domains, Continuous `[0,1]`-Lattices, Way-Below Relations, and Algebraicity

This module formalizes `[0,1]`-domains and continuous `[0,1]`-lattices over a continuous t-norm
quantale `Order.TNormQuantale T.toTNorm`, continuity of the underlying lattice of a continuous
`[0,1]`-lattice, the three-way characterization of continuous `[0,1]`-lattices whose underlying
lattice is continuous, continuity of `([0,1], α_R)` for every continuous t-norm, the `[0,1]`-domain
structure on forward Cauchy weights `D X`, the way-below `[0,1]`-relation together with its
left-adjoint characterization, underlying way-below formulas, and interpolation property, compact
elements in `[0,1]`-ordered sets, algebraic `[0,1]`-ordered sets, and the `[0,1]`-domain theorem
for separated algebraic `[0,1]`-ordered sets. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_02939

open scoped Quantale

universe u v

/-! ### Auxiliary order and continuous t-norm quantale lemmas -/

section Helpers

variable {T : Order.ContinuousTNorm}

private theorem directedOn_singleton_le {P : Type*} [Preorder P] (a : P) :
    DirectedOn (· ≤ ·) ({a} : Set P) :=
  fun x hx y hy ↦ ⟨a, Set.mem_singleton a,
    by rw [Set.mem_singleton_iff.mp hx], by rw [Set.mem_singleton_iff.mp hy]⟩

private theorem rightMulResiduation_mono_right {Q : Type*} [CommMonoid Q] [CompleteLattice Q]
    [IsQuantale Q] {p r₁ r₂ : Q} (h : r₁ ≤ r₂) : p ⇨ᵣ r₁ ≤ p ⇨ᵣ r₂ :=
  mul_le_iff_le_rightMulResiduation.mp
    (((mul_le_iff_le_rightMulResiduation (p := p) (q := p ⇨ᵣ r₁) (r := r₁)).mpr le_rfl).trans h)

private theorem rightMulResiduation_anti_left {Q : Type*} [CommMonoid Q] [CompleteLattice Q]
    [IsQuantale Q] {p₁ p₂ r : Q} (h : p₁ ≤ p₂) : p₂ ⇨ᵣ r ≤ p₁ ⇨ᵣ r :=
  mul_le_iff_le_rightMulResiduation.mp
    ((mul_le_mul' h le_rfl).trans
      ((mul_le_iff_le_rightMulResiduation (p := p₂) (q := p₂ ⇨ᵣ r) (r := r)).mpr le_rfl))

private theorem iInf_biInf_comm {Q : Type*} [CompleteLattice Q] {ι α : Type*} {s : Set α}
    (f : ι → α → Q) :
    (⨅ i : ι, ⨅ a ∈ s, f i a) = ⨅ a ∈ s, ⨅ i : ι, f i a :=
  le_antisymm
    (le_iInf₂ fun a ha ↦ le_iInf fun i ↦ iInf_le_of_le i (iInf₂_le a ha))
    (le_iInf fun i ↦ le_iInf₂ fun a ha ↦ iInf₂_le_of_le a ha (iInf_le _ i))

private theorem iInf_hom_resid_hom {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    {Z : Type*} (α : QOrder Q Z) (a b : Z) :
    (⨅ z : Z, α z a ⇨ᵣ α z b) = α a b := by
  have hy := weightOrder_yonedaWeight_yonedaWeight α a b
  rw [weightOrder_apply] at hy
  simpa only [yonedaWeight_apply] using hy

private theorem tnormQuantale_biSup_Iio_eq (p : Order.TNormQuantale T.toTNorm) :
    (⨆ q ∈ Set.Iio p, q) = p := by
  refine le_antisymm (iSup₂_le fun _ hq ↦ hq.le) ?_
  by_contra! hlt
  obtain ⟨m, hsm, hmp⟩ := exists_between (Order.TNormQuantale.val_lt_val_iff.mpr hlt)
  have hm_lt : (⟨m⟩ : Order.TNormQuantale T.toTNorm) < p :=
    Order.TNormQuantale.val_lt_val_iff.mp hmp
  have hm_le : (⟨m⟩ : Order.TNormQuantale T.toTNorm) ≤ ⨆ q ∈ Set.Iio p, q :=
    le_iSup₂ (f := fun (q : Order.TNormQuantale T.toTNorm) (_ : q ∈ Set.Iio p) ↦ q) ⟨m⟩ hm_lt
  exact not_lt_of_ge (Order.TNormQuantale.val_le_val_iff.mpr hm_le) hsm

private theorem tnormQuantale_biInf_Ioi_eq (p : Order.TNormQuantale T.toTNorm) :
    (⨅ q ∈ Set.Ioi p, q) = p := by
  refine le_antisymm ?_ (le_iInf₂ fun _ hq ↦ hq.le)
  by_contra! hlt
  obtain ⟨m, hpm, hms⟩ := exists_between (Order.TNormQuantale.val_lt_val_iff.mpr hlt)
  have hm_gt : p < (⟨m⟩ : Order.TNormQuantale T.toTNorm) :=
    Order.TNormQuantale.val_lt_val_iff.mp hpm
  have hm_ge : (⨅ q ∈ Set.Ioi p, q) ≤ (⟨m⟩ : Order.TNormQuantale T.toTNorm) :=
    iInf₂_le (f := fun (q : Order.TNormQuantale T.toTNorm) (_ : q ∈ Set.Ioi p) ↦ q) ⟨m⟩ hm_gt
  exact not_lt_of_ge (Order.TNormQuantale.val_le_val_iff.mpr hm_ge) hms

private theorem tnormQuantale_inf_eq_mul_resid (x y : Order.TNormQuantale T.toTNorm) :
    x ⊓ y = x * (x ⇨ᵣ y) := by
  apply le_antisymm
  · let q : Order.TNormQuantale T.toTNorm := ⟨T.resid x.val y.val⟩
    have hxq_val : (x ⊓ y).val = (x * q).val := by
      rw [Order.TNormQuantale.val_inf, Order.TNormQuantale.val_mul,
        Order.ContinuousTNorm.coe_toTNorm]
      exact T.min_eq_mul_resid x.val y.val
    have hxq_eq : x ⊓ y = x * q :=
      le_antisymm (Order.TNormQuantale.val_le_val_iff.mp hxq_val.le)
        (Order.TNormQuantale.val_le_val_iff.mp hxq_val.ge)
    have hq_le : q ≤ x ⇨ᵣ y :=
      mul_le_iff_le_rightMulResiduation.mp (hxq_eq ▸ inf_le_right)
    exact hxq_eq.trans_le (mul_le_mul' le_rfl hq_le)
  · refine le_inf ?_
      ((mul_le_iff_le_rightMulResiduation (p := x) (q := x ⇨ᵣ y) (r := y)).mpr le_rfl)
    calc x * (x ⇨ᵣ y) ≤ x * 1 :=
          mul_le_mul' le_rfl (le_top.trans_eq tnormQuantale_one_eq_top.symm)
      _ = x := mul_one x

private theorem exists_wayBelow_between {P : Type*} [Preorder P] [Order.IsDirectedComplete P]
    [Order.IsContinuousPreorder P] {a y : P} (hay : Order.WayBelow a y) :
    ∃ c : P, Order.WayBelow a c ∧ Order.WayBelow c y := by
  let S : Set P := {z : P | ∃ c : P, Order.WayBelow z c ∧ Order.WayBelow c y}
  have hne : S.Nonempty := by
    obtain ⟨c, hcy⟩ := Order.IsContinuousPreorder.nonempty_wayBelow y
    obtain ⟨z, hzc⟩ := Order.IsContinuousPreorder.nonempty_wayBelow c
    exact ⟨z, c, hzc, hcy⟩
  have hdir : DirectedOn (· ≤ ·) S := fun z₁ ⟨c₁, hzc₁, hc₁y⟩ z₂ ⟨c₂, hzc₂, hc₂y⟩ ↦ by
    obtain ⟨c, hcy, hc₁c, hc₂c⟩ :=
      Order.IsContinuousPreorder.directedOn_wayBelow y c₁ hc₁y c₂ hc₂y
    obtain ⟨z, hzc, hz₁z, hz₂z⟩ :=
      Order.IsContinuousPreorder.directedOn_wayBelow c z₁ (hzc₁.mono le_rfl hc₁c)
        z₂ (hzc₂.mono le_rfl hc₂c)
    exact ⟨z, ⟨c, hzc, hcy⟩, hz₁z, hz₂z⟩
  let u := Order.directedSup S hne hdir
  have hu : IsLUB S u := Order.isLUB_directedSup hne hdir
  have hyu : y ≤ u :=
    (Order.IsContinuousPreorder.isLUB_wayBelow y).2 fun c hcy ↦
      (Order.IsContinuousPreorder.isLUB_wayBelow c).2 fun z hzc ↦ hu.1 ⟨c, hzc, hcy⟩
  obtain ⟨z, ⟨c, hzc, hcy⟩, haz⟩ := Order.wayBelow_iff.mp hay u hne hdir hu hyu
  exact ⟨c, hzc.mono haz le_rfl, hcy⟩

private theorem IsQAdjunction.preserves_isWeightedSup {Q : Type*} [CommMonoid Q]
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

/-! ### `[0,1]`-domains and continuous `[0,1]`-lattices -/

section UnitDomains

variable {T : Order.ContinuousTNorm} {X : Type u}

/-- A separated `[0,1]`-ordered set `X` is a `[0,1]`-domain if `X` is `D`-cocomplete and `dSup`
admits a left adjoint `d : X → D X`, forming an adjunction chain `d ⊣ sup ⊣ y`. -/
def IsUnitDomain (α : QOrder (Order.TNormQuantale T.toTNorm) X) : Prop :=
  α.IsSeparated ∧ ∃ hdc : IsDCocomplete α,
    ∃ d : X → ForwardCauchyWeight α, IsQAdjunction α (dWeightOrder α) d (dSup α hdc)

theorem isUnitDomain_def (α : QOrder (Order.TNormQuantale T.toTNorm) X) :
    IsUnitDomain α = (α.IsSeparated ∧ ∃ hdc : IsDCocomplete α,
      ∃ d : X → ForwardCauchyWeight α, IsQAdjunction α (dWeightOrder α) d (dSup α hdc)) := by
  rfl

theorem IsUnitDomain.isSeparated {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (h : IsUnitDomain α) : α.IsSeparated := h.1

theorem IsUnitDomain.isDCocomplete {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (h : IsUnitDomain α) : IsDCocomplete α := h.2.1

theorem IsUnitDomain.exists_leftAdjoint_dSup {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (h : IsUnitDomain α) :
    ∃ d : X → ForwardCauchyWeight α,
      IsQAdjunction α (dWeightOrder α) d (dSup α h.isDCocomplete) :=
  h.2.2

/-- Characterization of `[0,1]`-domains via an enriched adjunction string `d ⊣ s ⊣ y_X`. -/
theorem isUnitDomain_iff_exists_adjunction_chain
    (α : QOrder (Order.TNormQuantale T.toTNorm) X) :
    IsUnitDomain α ↔ α.IsSeparated ∧
      ∃ (d : X → ForwardCauchyWeight α) (s : ForwardCauchyWeight α → X),
        IsQAdjunction α (dWeightOrder α) d s ∧
          IsQAdjunction (dWeightOrder α) α s (yonedaDWeight α) := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := h.exists_leftAdjoint_dSup
    exact ⟨h.isSeparated, d, dSup α h.isDCocomplete, hd, dSup_isQAdjunction α h.isDCocomplete⟩
  · rintro ⟨hsep, d, s, hds, hsy⟩
    have hdc : IsDCocomplete α :=
      (isDCocomplete_iff_exists_leftAdjoint_yonedaDWeight α).mpr ⟨s, hsy⟩
    have hs_eq : s = dSup α hdc := funext fun φ ↦
      (isWeightedSup_iff.mpr fun y ↦
        (isQAdjunction_iff_eq.mp hsy φ y).trans
          (by rw [dWeightOrder_apply, yonedaDWeight_toWeight])).eq_dSup hsep hdc
    exact ⟨hsep, hdc, d, hs_eq ▸ hds⟩

/-- A `[0,1]`-ordered set is a continuous `[0,1]`-lattice if it is both a complete `[0,1]`-lattice
and a `[0,1]`-domain. -/
def IsContinuousUnitLattice (α : QOrder (Order.TNormQuantale T.toTNorm) X) : Prop :=
  IsCompleteQLattice α ∧ IsUnitDomain α

theorem isContinuousUnitLattice_def (α : QOrder (Order.TNormQuantale T.toTNorm) X) :
    IsContinuousUnitLattice α = (IsCompleteQLattice α ∧ IsUnitDomain α) := by rfl

@[simp, grind =] theorem isContinuousUnitLattice_iff
    {α : QOrder (Order.TNormQuantale T.toTNorm) X} :
    IsContinuousUnitLattice α ↔ IsCompleteQLattice α ∧ IsUnitDomain α := Iff.rfl

theorem IsContinuousUnitLattice.isCompleteQLattice
    {α : QOrder (Order.TNormQuantale T.toTNorm) X} (h : IsContinuousUnitLattice α) :
    IsCompleteQLattice α := h.1

theorem IsContinuousUnitLattice.isUnitDomain
    {α : QOrder (Order.TNormQuantale T.toTNorm) X} (h : IsContinuousUnitLattice α) :
    IsUnitDomain α := h.2

/-! ### Underlying lattice continuity and characterization of continuous `[0,1]`-lattices -/

private theorem isWeightedSup_of_leftAdjoint_dSup {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (hsep : α.IsSeparated) (hdc : IsDCocomplete α) {d : X → ForwardCauchyWeight α}
    (hd : IsQAdjunction α (dWeightOrder α) d (dSup α hdc)) (x : X) :
    IsWeightedSup α (d x).toWeight x := by
  rw [isWeightedSup_iff]
  intro z
  calc α x z = α x (dSup α hdc (yonedaDWeight α z)) := by rw [dSup_yonedaDWeight hsep hdc z]
    _ = dWeightOrder α (d x) (yonedaDWeight α z) :=
        (isQAdjunction_iff_eq.mp hd x (yonedaDWeight α z)).symm
    _ = weightOrder α (d x).toWeight (yonedaWeight α z) := by
        rw [dWeightOrder_apply, yonedaDWeight_toWeight]

private theorem isLUB_directedSetDWeight_dSup {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (hdc : IsDCocomplete α) (D : Set (UnderlyingOrder α)) (hne : D.Nonempty)
    (hdir : DirectedOn (· ≤ ·) D) :
    IsLUB D ⟨dSup α hdc (directedSetDWeight α D hne hdir)⟩ := by
  let ψ := directedSetDWeight α D hne hdir
  have hhom : ∀ y : X, α (dSup α hdc ψ) y = ⨅ b ∈ D, α b.val y := fun y ↦ by
    rw [dSup_hom, weightOrder_apply]
    have hswap : ∀ z : X, (ψ.toWeight z ⇨ᵣ yonedaWeight α y z) =
        ⨅ b ∈ D, α z b.val ⇨ᵣ α z y := fun z ↦ by
      rw [yonedaWeight_apply, directedSetDWeight_apply]
      simp only [iSup_rightMulResiduation]
    simp_rw [hswap]
    rw [iInf_biInf_comm]
    exact iInf_congr fun b ↦ iInf_congr fun _ ↦ iInf_hom_resid_hom α b.val y
  have hiff : ∀ y : UnderlyingOrder α,
      (⟨dSup α hdc ψ⟩ : UnderlyingOrder α) ≤ y ↔ ∀ b ∈ D, b ≤ y := fun y ↦ by
    simp [UnderlyingOrder.le_iff, hhom, le_iInf_iff]
  exact ⟨fun b hb ↦ (hiff _).mp le_rfl b hb, fun y hy ↦ (hiff y).mpr hy⟩

/-- The underlying order of every continuous `[0,1]`-lattice is a continuous lattice. -/
theorem isContinuousPreorder_underlyingOrder_of_isContinuousUnitLattice
    {α : QOrder (Order.TNormQuantale T.toTNorm) X} (h : IsContinuousUnitLattice α) :
    Order.IsContinuousPreorder (UnderlyingOrder α) := by
  let hcl := h.isCompleteQLattice
  let hdom := h.isUnitDomain
  let hsep := hdom.isSeparated
  let hdc := hdom.isDCocomplete
  obtain ⟨d, hd⟩ := hdom.exists_leftAdjoint_dSup
  have hd_sup : ∀ x : X, IsWeightedSup α (d x).toWeight x :=
    isWeightedSup_of_leftAdjoint_dSup hsep hdc hd
  have htensor_wb : ∀ (x y : X) (p : Order.TNormQuantale T.toTNorm),
      p < d x y → Order.WayBelow (⟨qTensor α hcl p y⟩ : UnderlyingOrder α) ⟨x⟩ := by
    intro x y p hp
    rw [Order.wayBelow_iff]
    intro D u hne hdir hu hxu
    let ψ := directedSetDWeight α D hne hdir
    have hψ_lub : IsLUB D ⟨dSup α hdc ψ⟩ := isLUB_directedSetDWeight_dSup hdc D hne hdir
    have hψ_eq : dSup α hdc ψ = u.val :=
      QOrder.isSeparated_iff.mp hsep
        (UnderlyingOrder.le_iff.mp ((isLUB_le_iff hψ_lub).mpr hu.1))
        (UnderlyingOrder.le_iff.mp ((isLUB_le_iff hu).mpr hψ_lub.1))
    have h1 : (1 : Order.TNormQuantale T.toTNorm) ≤ dWeightOrder α (d x) ψ := by
      rw [isQAdjunction_iff_eq.mp hd x ψ, hψ_eq]
      exact UnderlyingOrder.le_iff.mp hxu
    have hdle : d x y ≤ ψ y := by
      rw [dWeightOrder_apply, weightOrder_apply] at h1
      exact one_le_rightMulResiduation_iff.mp (h1.trans (iInf_le _ y))
    have hlt_sup : p < ⨆ b ∈ D, α y b.val :=
      (hp.trans_le hdle).trans_eq (directedSetDWeight_apply α D hne hdir y)
    obtain ⟨b, hb, hpb⟩ := lt_biSup_iff.mp hlt_sup
    refine ⟨b, hb, UnderlyingOrder.le_iff.mpr ?_⟩
    rw [qTensor_spec, one_le_rightMulResiduation_iff]
    exact hpb.le
  refine Order.isContinuousPreorder_iff.mpr ⟨?_, ?_, ?_⟩
  · intro a
    let botElem : UnderlyingOrder α := ⟨qSetSup α hcl ∅⟩
    have hbot : ∀ w : UnderlyingOrder α, botElem ≤ w := fun w ↦ by
      rw [UnderlyingOrder.le_iff, hom_qSetSup]
      simp [tnormQuantale_one_eq_top]
    exact ⟨botElem, Order.wayBelow_iff.mpr fun D _ ⟨b, hb⟩ _ _ _ ↦ ⟨b, hb, hbot b⟩⟩
  · intro a u₁ hu₁ u₂ hu₂
    let w : UnderlyingOrder α := ⟨qSetSup α hcl {u₁.val, u₂.val}⟩
    have hw_iff : ∀ z : UnderlyingOrder α, w ≤ z ↔ u₁ ≤ z ∧ u₂ ≤ z := fun z ↦ by
      rw [UnderlyingOrder.le_iff, hom_qSetSup]
      constructor
      · intro hz
        exact ⟨UnderlyingOrder.le_iff.mpr ((le_iInf₂_iff.mp hz) u₁.val (Set.mem_insert _ _)),
          UnderlyingOrder.le_iff.mpr ((le_iInf₂_iff.mp hz) u₂.val
            (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩
      · rintro ⟨hz₁, hz₂⟩
        refine le_iInf₂ fun s hs ↦ ?_
        rcases hs with rfl | hsu₂
        · exact UnderlyingOrder.le_iff.mp hz₁
        · rw [Set.mem_singleton_iff.mp hsu₂]; exact UnderlyingOrder.le_iff.mp hz₂
    have hw_self := (hw_iff w).mp le_rfl
    refine ⟨w, Order.wayBelow_iff.mpr fun D u hne hdir hu hau ↦ ?_, hw_self.1, hw_self.2⟩
    obtain ⟨b₁, hb₁, hu₁b₁⟩ := Order.wayBelow_iff.mp hu₁ u hne hdir hu hau
    obtain ⟨b₂, hb₂, hu₂b₂⟩ := Order.wayBelow_iff.mp hu₂ u hne hdir hu hau
    obtain ⟨b, hb, hb₁b, hb₂b⟩ := hdir b₁ hb₁ b₂ hb₂
    exact ⟨b, hb, (hw_iff b).mpr ⟨hu₁b₁.trans hb₁b, hu₂b₂.trans hb₂b⟩⟩
  · intro a
    refine ⟨fun u hu ↦ ?_, fun z hz ↦ ?_⟩
    · obtain ⟨b, hb, hub⟩ := Order.wayBelow_iff.mp hu a (Set.singleton_nonempty a)
        (directedOn_singleton_le a) isLUB_singleton le_rfl
      rwa [Set.mem_singleton_iff.mp hb] at hub
    · rw [UnderlyingOrder.le_iff, isWeightedSup_iff.mp (hd_sup a.val) z.val, weightOrder_apply]
      refine le_iInf fun y ↦ ?_
      rw [yonedaWeight_apply, one_le_rightMulResiduation_iff]
      refine (tnormQuantale_biSup_Iio_eq (d a.val y)).symm.trans_le (iSup₂_le fun p hp ↦ ?_)
      have hwb := htensor_wb a.val y p hp
      have hle := UnderlyingOrder.le_iff.mp (hz hwb)
      rwa [qTensor_spec, one_le_rightMulResiduation_iff] at hle

/-- The forward Cauchy weight `z ↦ ⨆_{y ≪ x} α z y` induced by the classical way-below relation in
`UnderlyingOrder α` when `UnderlyingOrder α` is a continuous preorder. -/
noncomputable def wayBelowUnderlyingDWeight (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    [Order.IsContinuousPreorder (UnderlyingOrder α)] (x : X) : ForwardCauchyWeight α :=
  directedSetDWeight α {y : UnderlyingOrder α | Order.WayBelow y ⟨x⟩}
    (Order.IsContinuousPreorder.nonempty_wayBelow (⟨x⟩ : UnderlyingOrder α))
    (Order.IsContinuousPreorder.directedOn_wayBelow (⟨x⟩ : UnderlyingOrder α))

@[simp, grind =] theorem wayBelowUnderlyingDWeight_apply
    (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    [Order.IsContinuousPreorder (UnderlyingOrder α)] (x z : X) :
    wayBelowUnderlyingDWeight α x z =
      ⨆ y ∈ {y : UnderlyingOrder α | Order.WayBelow y ⟨x⟩}, α z y.val := by
  rw [wayBelowUnderlyingDWeight, directedSetDWeight_apply]

theorem dWeightOrder_wayBelowUnderlyingDWeight_eq
    (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    [Order.IsContinuousPreorder (UnderlyingOrder α)] (x : X) (φ : ForwardCauchyWeight α) :
    dWeightOrder α (wayBelowUnderlyingDWeight α x) φ =
      ⨅ y ∈ {y : UnderlyingOrder α | Order.WayBelow y ⟨x⟩}, φ y.val := by
  rw [dWeightOrder_apply, weightOrder_apply]
  have hswap : ∀ z : X,
      (wayBelowUnderlyingDWeight α x).toWeight z ⇨ᵣ φ.toWeight z =
        ⨅ y ∈ {y : UnderlyingOrder α | Order.WayBelow y ⟨x⟩}, α z y.val ⇨ᵣ φ z := fun z ↦ by
    rw [wayBelowUnderlyingDWeight_apply]
    simp only [iSup_rightMulResiduation]
  simp_rw [hswap]
  rw [iInf_biInf_comm]
  refine iInf_congr fun y ↦ iInf_congr fun _ ↦ ?_
  have hy := weightOrder_yonedaWeight α y.val φ.toWeight
  rw [weightOrder_apply] at hy
  simpa only [yonedaWeight_apply] using hy

private theorem wayBelowUnderlyingDWeight_gc_iff
    {α : QOrder (Order.TNormQuantale T.toTNorm) X} (h : IsCompleteQLattice α)
    [Order.IsContinuousPreorder (UnderlyingOrder α)] (x : X) (φ : ForwardCauchyWeight α) :
    (1 : Order.TNormQuantale T.toTNorm) ≤ dWeightOrder α (wayBelowUnderlyingDWeight α x) φ ↔
      (1 : Order.TNormQuantale T.toTNorm) ≤ α x (dSup α h.isQCocomplete.isDCocomplete φ) := by
  let I := idealOfForwardCauchy α h φ
  have hlub : IsLUB (I : Set (UnderlyingOrder α)) ⟨dSup α h.isQCocomplete.isDCocomplete φ⟩ :=
    isLUB_idealOfForwardCauchy_dSup α h φ
  rw [dWeightOrder_wayBelowUnderlyingDWeight_eq]
  have hmem_iff : (1 : Order.TNormQuantale T.toTNorm) ≤
      (⨅ y ∈ {y : UnderlyingOrder α | Order.WayBelow y ⟨x⟩}, φ y.val) ↔
        ∀ y : UnderlyingOrder α, Order.WayBelow y ⟨x⟩ → y ∈ I := by
    rw [le_iInf₂_iff]
    refine forall₂_congr fun y _ ↦ ?_
    rw [mem_idealOfForwardCauchy_iff]
    exact ⟨fun hy ↦ le_antisymm (le_top.trans_eq tnormQuantale_one_eq_top.symm) hy,
      fun hy ↦ hy.symm.le⟩
  rw [hmem_iff, ← UnderlyingOrder.le_iff (x := ⟨x⟩) (y := ⟨dSup α h.isQCocomplete.isDCocomplete φ⟩)]
  constructor
  · intro hmem
    exact (Order.IsContinuousPreorder.isLUB_wayBelow ⟨x⟩).2 fun y hy ↦ hlub.1 (hmem y hy)
  · intro hle y hy
    obtain ⟨u, hu, hyu⟩ := Order.wayBelow_iff.mp hy _ I.nonempty I.directed hlub hle
    exact I.lower hyu hu

/-- Characterization of continuous `[0,1]`-lattices via `α x (dSup φ) = ⨅_{y ≪ x} φ y` when
`UnderlyingOrder α` is continuous. -/
theorem isContinuousUnitLattice_iff_hom_dSup
    {α : QOrder (Order.TNormQuantale T.toTNorm) X} (h : IsCompleteQLattice α)
    [Order.IsContinuousPreorder (UnderlyingOrder α)] :
    IsContinuousUnitLattice α ↔
      ∀ (x : X) (φ : ForwardCauchyWeight α),
        α x (dSup α h.isQCocomplete.isDCocomplete φ) =
          ⨅ y ∈ {y : UnderlyingOrder α | Order.WayBelow y ⟨x⟩}, φ y.val := by
  let hdc := h.isQCocomplete.isDCocomplete
  constructor
  · intro hcl x φ
    obtain ⟨d, hd⟩ := hcl.isUnitDomain.exists_leftAdjoint_dSup
    have hdc_eq : hcl.isUnitDomain.isDCocomplete = hdc := Subsingleton.elim _ _
    have hd' : IsQAdjunction α (dWeightOrder α) d (dSup α hdc) := hdc_eq ▸ hd
    have h1 : (1 : Order.TNormQuantale T.toTNorm) ≤
        dWeightOrder α (d x) (wayBelowUnderlyingDWeight α x) := by
      rw [isQAdjunction_iff_eq.mp hd', ← wayBelowUnderlyingDWeight_gc_iff h]
      exact (dWeightOrder α).refl_ge_one _
    have h2 : (1 : Order.TNormQuantale T.toTNorm) ≤
        dWeightOrder α (wayBelowUnderlyingDWeight α x) (d x) := by
      rw [wayBelowUnderlyingDWeight_gc_iff h, ← isQAdjunction_iff_eq.mp hd']
      exact (dWeightOrder α).refl_ge_one _
    have hd_eq : d x = wayBelowUnderlyingDWeight α x :=
      QOrder.isSeparated_iff.mp (dWeightOrder_isSeparated α) h1 h2
    rw [← isQAdjunction_iff_eq.mp hd' x φ, hd_eq, dWeightOrder_wayBelowUnderlyingDWeight_eq]
  · intro hhom
    refine ⟨h, h.isSeparated, hdc, wayBelowUnderlyingDWeight α, isQAdjunction_iff_eq.mpr ?_⟩
    intro x φ
    rw [dWeightOrder_wayBelowUnderlyingDWeight_eq, hhom x φ]

/-- Characterization of continuous `[0,1]`-lattices via `[0,1]`-order preservation of
`x ↦ ⨆_{y ≪ x} α(-, y)` when `UnderlyingOrder α` is continuous. -/
theorem isContinuousUnitLattice_iff_isQOrderPreserving_wayBelowUnderlyingDWeight
    {α : QOrder (Order.TNormQuantale T.toTNorm) X} (h : IsCompleteQLattice α)
    [Order.IsContinuousPreorder (UnderlyingOrder α)] :
    IsContinuousUnitLattice α ↔
      IsQOrderPreserving α (dWeightOrder α) (wayBelowUnderlyingDWeight α) := by
  let hdc := h.isQCocomplete.isDCocomplete
  constructor
  · intro hcl
    have hadj : IsQAdjunction α (dWeightOrder α) (wayBelowUnderlyingDWeight α) (dSup α hdc) :=
      isQAdjunction_iff_eq.mpr fun x φ ↦
        (dWeightOrder_wayBelowUnderlyingDWeight_eq α x φ).trans
          ((isContinuousUnitLattice_iff_hom_dSup h).mp hcl x φ).symm
    exact hadj.left_isQOrderPreserving
  · intro hpres
    have hadj : IsQAdjunction α (dWeightOrder α) (wayBelowUnderlyingDWeight α) (dSup α hdc) :=
      isQAdjunction_iff.mpr
        ⟨hpres, (dSup_isQAdjunction α hdc).left_isQOrderPreserving,
          wayBelowUnderlyingDWeight_gc_iff h⟩
    exact ⟨h, h.isSeparated, hdc, wayBelowUnderlyingDWeight α, hadj⟩

/-- Equivalence of conditions `(2)` and `(3)` in the characterization of continuous
`[0,1]`-lattices with continuous underlying lattice. -/
theorem hom_dSup_eq_biInf_iff_isQOrderPreserving_wayBelowUnderlyingDWeight
    {α : QOrder (Order.TNormQuantale T.toTNorm) X} (h : IsCompleteQLattice α)
    [Order.IsContinuousPreorder (UnderlyingOrder α)] :
    (∀ (x : X) (φ : ForwardCauchyWeight α),
      α x (dSup α h.isQCocomplete.isDCocomplete φ) =
        ⨅ y ∈ {y : UnderlyingOrder α | Order.WayBelow y ⟨x⟩}, φ y.val) ↔
      IsQOrderPreserving α (dWeightOrder α) (wayBelowUnderlyingDWeight α) :=
  (isContinuousUnitLattice_iff_hom_dSup h).symm.trans
    (isContinuousUnitLattice_iff_isQOrderPreserving_wayBelowUnderlyingDWeight h)

/-! ### Continuity of `([0,1], α_R)` and `[0,1]`-domain structure on `D X` -/

private theorem wayBelow_underlyingAlphaR_iff (T : Order.ContinuousTNorm)
    (y : UnderlyingOrder (alphaR (Order.TNormQuantale T.toTNorm)))
    (t : Order.TNormQuantale T.toTNorm) :
    Order.WayBelow y ⟨t⟩ ↔ y.val = 1 ∨ t < y.val := by
  let Q := Order.TNormQuantale T.toTNorm
  have hle_iff : ∀ a b : UnderlyingOrder (alphaR Q), a ≤ b ↔ b.val ≤ a.val := fun a b ↦ by
    rw [UnderlyingOrder.le_iff, alphaR_apply, one_le_rightMulResiduation_iff]
  constructor
  · intro hy
    by_cases ht1 : t = 1
    · subst ht1
      have h1 : y ≤ (⟨1⟩ : UnderlyingOrder (alphaR Q)) := by
        obtain ⟨b, hb, hyb⟩ := Order.wayBelow_iff.mp hy ⟨1⟩ (Set.singleton_nonempty _)
          (directedOn_singleton_le _) isLUB_singleton le_rfl
        rwa [Set.mem_singleton_iff.mp hb] at hyb
      exact Or.inl (le_antisymm (le_top.trans_eq tnormQuantale_one_eq_top.symm)
        ((hle_iff y ⟨1⟩).mp h1))
    · have ht_lt : t < 1 := lt_of_le_of_ne (le_top.trans_eq tnormQuantale_one_eq_top.symm) ht1
      let D : Set (UnderlyingOrder (alphaR Q)) := {d | t < d.val}
      have hne : D.Nonempty := ⟨⟨1⟩, ht_lt⟩
      have hdir : DirectedOn (· ≤ ·) D := fun d₁ hd₁ d₂ hd₂ ↦
        ⟨⟨d₁.val ⊓ d₂.val⟩, (lt_inf_iff (a := t) (b := d₁.val) (c := d₂.val)).mpr ⟨hd₁, hd₂⟩,
          (hle_iff d₁ _).mpr inf_le_left, (hle_iff d₂ _).mpr inf_le_right⟩
      have hlub : IsLUB D ⟨t⟩ := by
        refine ⟨fun d hd ↦ (hle_iff d ⟨t⟩).mpr hd.le, fun z hz ↦ (hle_iff ⟨t⟩ z).mpr ?_⟩
        rw [← tnormQuantale_biInf_Ioi_eq t]
        exact le_iInf₂ fun q hq ↦ (hle_iff ⟨q⟩ z).mp (hz hq)
      obtain ⟨d, hd, hyd⟩ := Order.wayBelow_iff.mp hy ⟨t⟩ hne hdir hlub le_rfl
      exact Or.inr (lt_of_lt_of_le hd ((hle_iff y d).mp hyd))
  · rintro (hy1 | hty)
    · refine Order.wayBelow_iff.mpr fun D _ ⟨d, hd⟩ _ _ _ ↦ ⟨d, hd, (hle_iff y d).mpr ?_⟩
      rw [hy1, tnormQuantale_one_eq_top]
      exact le_top
    · refine Order.wayBelow_iff.mpr fun D u _ _ hu htu ↦ ?_
      have hinf_lt : (⨅ d ∈ D, d.val) < y.val := by
        have hinf_le_u : (⨅ d ∈ D, d.val) ≤ u.val :=
          (hle_iff u ⟨⨅ d ∈ D, d.val⟩).mp
            (hu.2 fun d hd ↦ (hle_iff d ⟨⨅ d' ∈ D, d'.val⟩).mpr (iInf₂_le d hd))
        exact (hinf_le_u.trans ((hle_iff ⟨t⟩ u).mp htu)).trans_lt hty
      by_contra! hnone
      have hub : y.val ≤ ⨅ d ∈ D, d.val :=
        le_iInf₂ fun d hd ↦ le_of_not_gt fun hlt ↦ hnone d hd ((hle_iff y d).mpr hlt.le)
      exact not_lt_of_ge hub hinf_lt

instance instIsContinuousPreorderUnderlyingAlphaR (T : Order.ContinuousTNorm) :
    Order.IsContinuousPreorder (UnderlyingOrder (alphaR (Order.TNormQuantale T.toTNorm))) := by
  let Q := Order.TNormQuantale T.toTNorm
  have hle_iff : ∀ a b : UnderlyingOrder (alphaR Q), a ≤ b ↔ b.val ≤ a.val := fun a b ↦ by
    rw [UnderlyingOrder.le_iff, alphaR_apply, one_le_rightMulResiduation_iff]
  refine Order.isContinuousPreorder_iff.mpr ⟨?_, ?_, ?_⟩
  · intro a
    exact ⟨⟨1⟩, (wayBelow_underlyingAlphaR_iff T ⟨1⟩ a.val).mpr (Or.inl rfl)⟩
  · intro a y₁ hy₁ y₂ hy₂
    rcases (wayBelow_underlyingAlphaR_iff T y₁ a.val).mp hy₁ with h1 | hlt₁
    · refine ⟨y₂, hy₂, (hle_iff y₁ y₂).mpr ?_, le_rfl⟩
      rw [h1, tnormQuantale_one_eq_top]; exact le_top
    · rcases (wayBelow_underlyingAlphaR_iff T y₂ a.val).mp hy₂ with h2 | hlt₂
      · refine ⟨y₁, hy₁, le_rfl, (hle_iff y₂ y₁).mpr ?_⟩
        rw [h2, tnormQuantale_one_eq_top]; exact le_top
      · exact ⟨⟨y₁.val ⊓ y₂.val⟩,
          (wayBelow_underlyingAlphaR_iff T _ a.val).mpr (Or.inr (lt_inf_iff.mpr ⟨hlt₁, hlt₂⟩)),
          (hle_iff y₁ _).mpr inf_le_left, (hle_iff y₂ _).mpr inf_le_right⟩
  · intro a
    refine ⟨fun y hy ↦ (hle_iff y a).mpr ?_, fun z hz ↦ (hle_iff a z).mpr ?_⟩
    · rcases (wayBelow_underlyingAlphaR_iff T y a.val).mp hy with h1 | hlt
      · rw [h1, tnormQuantale_one_eq_top]; exact le_top
      · exact hlt.le
    · by_cases ha1 : a.val = 1
      · have h1 := (hle_iff ⟨1⟩ z).mp
          (hz ((wayBelow_underlyingAlphaR_iff T ⟨1⟩ a.val).mpr (Or.inl rfl)))
        rwa [← ha1] at h1
      · rw [← tnormQuantale_biInf_Ioi_eq a.val]
        exact le_iInf₂ fun q hq ↦
          (hle_iff ⟨q⟩ z).mp (hz ((wayBelow_underlyingAlphaR_iff T ⟨q⟩ a.val).mpr (Or.inr hq)))

/-- For every continuous t-norm `T`, `([0,1], α_R)` is a continuous `[0,1]`-lattice. -/
theorem alphaR_isContinuousUnitLattice (T : Order.ContinuousTNorm) :
    IsContinuousUnitLattice (alphaR (Order.TNormQuantale T.toTNorm)) := by
  let Q := Order.TNormQuantale T.toTNorm
  rw [isContinuousUnitLattice_iff_isQOrderPreserving_wayBelowUnderlyingDWeight
    (alphaR_isCompleteQLattice Q)]
  rw [isQOrderPreserving_iff]
  intro t s
  rw [alphaR_apply, dWeightOrder_apply, weightOrder_apply]
  refine le_iInf fun x ↦ ?_
  rcases le_or_gt s t with hst | hts
  · have hmono : wayBelowUnderlyingDWeight (alphaR Q) t x ≤
        wayBelowUnderlyingDWeight (alphaR Q) s x := by
      rw [wayBelowUnderlyingDWeight_apply, wayBelowUnderlyingDWeight_apply]
      have hts_u : (⟨t⟩ : UnderlyingOrder (alphaR Q)) ≤ ⟨s⟩ := by
        rw [UnderlyingOrder.le_iff, alphaR_apply, one_le_rightMulResiduation_iff]; exact hst
      exact iSup₂_le fun y hy ↦ le_iSup₂_of_le y (hy.mono le_rfl hts_u) le_rfl
    exact (le_top.trans_eq tnormQuantale_one_eq_top.symm).trans
      (one_le_rightMulResiduation_iff.mpr hmono)
  · by_cases hs1 : s = 1
    · subst hs1
      rw [one_rightMulResiduation, wayBelowUnderlyingDWeight_apply]
      have hx_le : x ≤ wayBelowUnderlyingDWeight (alphaR Q) 1 x := by
        rw [wayBelowUnderlyingDWeight_apply]
        have h1_wb : Order.WayBelow (⟨1⟩ : UnderlyingOrder (alphaR Q)) ⟨1⟩ :=
          (wayBelow_underlyingAlphaR_iff T ⟨1⟩ 1).mpr (Or.inl rfl)
        exact (one_rightMulResiduation x).symm.trans_le
          (le_iSup₂_of_le ⟨1⟩ h1_wb (by rw [alphaR_apply]))
      refine (rightMulResiduation_mono_right hx_le).trans' ?_
      rw [iSup_rightMulResiduation]
      refine le_iInf fun y ↦ ?_
      rw [iSup_rightMulResiduation]
      refine le_iInf fun hy ↦ ?_
      have hty : t ≤ y.val := by
        rcases (wayBelow_underlyingAlphaR_iff T y t).mp hy with h1 | hlt
        · rw [h1, tnormQuantale_one_eq_top]; exact le_top
        · exact hlt.le
      rw [alphaR_apply]
      refine mul_le_iff_le_rightMulResiduation.mp ?_
      calc (y.val ⇨ᵣ x) * t ≤ (y.val ⇨ᵣ x) * y.val := mul_le_mul' le_rfl hty
        _ = y.val * (y.val ⇨ᵣ x) := mul_comm _ _
        _ ≤ x := mul_le_iff_le_rightMulResiduation.mpr le_rfl
    · have hs_lt : s < 1 := lt_of_le_of_ne (le_top.trans_eq tnormQuantale_one_eq_top.symm) hs1
      rw [wayBelowUnderlyingDWeight_apply, iSup_rightMulResiduation]
      refine le_iInf fun a ↦ ?_
      rw [iSup_rightMulResiduation]
      refine le_iInf fun ha ↦ ?_
      have hta : t < a.val := by
        rcases (wayBelow_underlyingAlphaR_iff T a t).mp ha with ha1 | hlt
        · exact (hts.trans hs_lt).trans_eq ha1.symm
        · exact hlt
      let b : Q := (s ⇨ᵣ t) ⇨ᵣ a.val
      have hsb : s < b := by
        by_contra! hbs
        by_cases hle : s ⇨ᵣ t ≤ a.val
        · have hb1 : (1 : Q) ≤ b := one_le_rightMulResiduation_iff.mpr hle
          exact not_lt_of_ge (hb1.trans hbs) hs_lt
        · have hlt_st : a.val < s ⇨ᵣ t := lt_of_not_ge hle
          have ha_eq : a.val = (s ⇨ᵣ t) * b := by
            calc a.val = (s ⇨ᵣ t) ⊓ a.val := (inf_of_le_right hlt_st.le).symm
              _ = (s ⇨ᵣ t) * b := tnormQuantale_inf_eq_mul_resid (s ⇨ᵣ t) a.val
          have ha_le_t : a.val ≤ t := by
            calc a.val = (s ⇨ᵣ t) * b := ha_eq
              _ ≤ (s ⇨ᵣ t) * s := mul_le_mul' le_rfl hbs
              _ = s * (s ⇨ᵣ t) := mul_comm _ _
              _ ≤ t := mul_le_iff_le_rightMulResiduation.mpr le_rfl
          exact not_lt_of_ge ha_le_t hta
      have hb_wb : Order.WayBelow (⟨b⟩ : UnderlyingOrder (alphaR Q)) ⟨s⟩ :=
        (wayBelow_underlyingAlphaR_iff T ⟨b⟩ s).mpr (Or.inr hsb)
      have hb_le : b ⇨ᵣ x ≤ wayBelowUnderlyingDWeight (alphaR Q) s x := by
        rw [wayBelowUnderlyingDWeight_apply]
        exact le_iSup₂_of_le ⟨b⟩ hb_wb (by rw [alphaR_apply])
      refine (rightMulResiduation_mono_right hb_le).trans' ?_
      rw [alphaR_apply]
      refine mul_le_iff_le_rightMulResiduation.mp ?_
      refine mul_le_iff_le_rightMulResiduation.mp ?_
      calc b * ((a.val ⇨ᵣ x) * (s ⇨ᵣ t))
          = ((s ⇨ᵣ t) * b) * (a.val ⇨ᵣ x) := by ac_rfl
        _ ≤ a.val * (a.val ⇨ᵣ x) :=
            mul_le_mul' (mul_le_iff_le_rightMulResiduation.mpr le_rfl) le_rfl
        _ ≤ x := mul_le_iff_le_rightMulResiduation.mpr le_rfl

/-- For every `[0,1]`-ordered set `X`, `D X = ForwardCauchyWeight α` is `D`-cocomplete. -/
theorem dWeightOrder_isDCocomplete (α : QOrder (Order.TNormQuantale T.toTNorm) X) :
    IsDCocomplete (dWeightOrder α) := by
  rw [isDCocomplete_def]
  exact fun Φ ↦ ⟨dWeightJoin α Φ, isWeightedSup_dWeightOrder_dWeightJoin α Φ⟩

@[simp] theorem dSup_dWeightOrder_eq_dWeightJoin (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (Φ : ForwardCauchyWeight (dWeightOrder α)) :
    dSup (dWeightOrder α) (dWeightOrder_isDCocomplete α) Φ = dWeightJoin α Φ :=
  ((isWeightedSup_dWeightOrder_dWeightJoin α Φ).eq_dSup
    (dWeightOrder_isSeparated α) (dWeightOrder_isDCocomplete α)).symm

theorem dWeightMap_yonedaDWeight_dWeightJoin_isQAdjunction
    (α : QOrder (Order.TNormQuantale T.toTNorm) X) :
    IsQAdjunction (dWeightOrder α) (dWeightOrder (dWeightOrder α))
      (dWeightMap (yonedaDWeight α) (yonedaDWeight_isQOrderPreserving α))
      (dWeightJoin α) :=
  isQAdjunction_iff_eq.mpr fun φ Φ ↦ by
    rw [dWeightOrder_apply, dWeightMap_toWeight,
      isQAdjunction_iff_eq.mp
        (weightMap_weightPullback_isQAdjunction (yonedaDWeight α)
          (yonedaDWeight_isQOrderPreserving α)),
      ← dWeightJoin_toWeight, ← dWeightOrder_apply]

/-- For every `[0,1]`-ordered set `X`, the `[0,1]`-ordered set `D X` of forward Cauchy weights is a
`[0,1]`-domain. -/
theorem dWeightOrder_isUnitDomain (α : QOrder (Order.TNormQuantale T.toTNorm) X) :
    IsUnitDomain (dWeightOrder α) := by
  refine ⟨dWeightOrder_isSeparated α, dWeightOrder_isDCocomplete α,
    dWeightMap (yonedaDWeight α) (yonedaDWeight_isQOrderPreserving α), ?_⟩
  have hfun : dSup (dWeightOrder α) (dWeightOrder_isDCocomplete α) = dWeightJoin α :=
    funext (dSup_dWeightOrder_eq_dWeightJoin α)
  rw [hfun]
  exact dWeightMap_yonedaDWeight_dWeightJoin_isQAdjunction α

/-! ### The way-below `[0,1]`-relation, adjoint characterization, and interpolation -/

/-- The way-below `[0,1]`-relation `w(x, y) = ⨅ φ : D X, α y (dSup φ) ⇨ᵣ φ x` on a `D`-cocomplete
`[0,1]`-ordered set. -/
noncomputable def wayBelowRel (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (hdc : IsDCocomplete α) (x y : X) : Order.TNormQuantale T.toTNorm :=
  ⨅ φ : ForwardCauchyWeight α, α y (dSup α hdc φ) ⇨ᵣ φ x

theorem wayBelowRel_def (α : QOrder (Order.TNormQuantale T.toTNorm) X) (hdc : IsDCocomplete α)
    (x y : X) :
    wayBelowRel α hdc x y = ⨅ φ : ForwardCauchyWeight α, α y (dSup α hdc φ) ⇨ᵣ φ x := by rfl

theorem wayBelowRel_le_hom (α : QOrder (Order.TNormQuantale T.toTNorm) X) (hdc : IsDCocomplete α)
    (x y : X) : wayBelowRel α hdc x y ≤ α x y := by
  rw [wayBelowRel_def]
  have hy1 : (1 : Order.TNormQuantale T.toTNorm) ≤ α y (dSup α hdc (yonedaDWeight α y)) :=
    ((α.refl_ge_one y).trans_eq (yonedaDWeight_apply α y y).symm).trans
      ((dSup_isWeightedSup α hdc (yonedaDWeight α y)).le_hom y)
  refine (iInf_le _ (yonedaDWeight α y)).trans ?_
  exact (rightMulResiduation_anti_left hy1).trans_eq
    ((one_rightMulResiduation _).trans (yonedaDWeight_apply α y x))

theorem wayBelowRel_mul_hom_le (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (hdc : IsDCocomplete α) (x y z : X) :
    wayBelowRel α hdc y z * α x y ≤ wayBelowRel α hdc x z := by
  rw [wayBelowRel_def]
  refine le_iInf fun φ ↦ mul_le_iff_le_rightMulResiduation.mp ?_
  have h1 : α z (dSup α hdc φ) * wayBelowRel α hdc y z ≤ φ y := by
    rw [wayBelowRel_def]
    exact (mul_le_mul' le_rfl (iInf_le _ φ)).trans
      (mul_le_iff_le_rightMulResiduation.mpr le_rfl)
  calc α z (dSup α hdc φ) * (wayBelowRel α hdc y z * α x y)
      = (α z (dSup α hdc φ) * wayBelowRel α hdc y z) * α x y := (mul_assoc _ _ _).symm
    _ ≤ φ y * α x y := mul_le_mul' h1 le_rfl
    _ ≤ φ x := isWeight_iff.mp φ.toWeight.isWeight x y

/-- The weight `w(-, z)` induced by the way-below `[0,1]`-relation in its first argument. -/
noncomputable def wayBelowWeight (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (hdc : IsDCocomplete α) (z : X) : Weight α where
  toFun x := wayBelowRel α hdc x z
  isWeight' := isWeight_iff.mpr fun x y ↦ wayBelowRel_mul_hom_le α hdc x y z

theorem wayBelowWeight_def (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (hdc : IsDCocomplete α) (z x : X) :
    wayBelowWeight α hdc z x = wayBelowRel α hdc x z := by rfl

@[simp, grind =] theorem wayBelowWeight_apply (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (hdc : IsDCocomplete α) (z x : X) :
    wayBelowWeight α hdc z x = wayBelowRel α hdc x z := by rfl

theorem wayBelowRel_left_isQOrderPreserving (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (hdc : IsDCocomplete α) (z : X) :
    IsQOrderPreserving α (alphaR (Order.TNormQuantale T.toTNorm))
      (fun x ↦ wayBelowRel α hdc x z) :=
  (wayBelowWeight α hdc z).isQOrderPreserving_alphaR

theorem hom_mul_wayBelowRel_le (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (hdc : IsDCocomplete α) (y z u : X) :
    α z u * wayBelowRel α hdc y z ≤ wayBelowRel α hdc y u := by
  rw [wayBelowRel_def]
  refine le_iInf fun φ ↦ mul_le_iff_le_rightMulResiduation.mp ?_
  calc α u (dSup α hdc φ) * (α z u * wayBelowRel α hdc y z)
      = (α u (dSup α hdc φ) * α z u) * wayBelowRel α hdc y z := (mul_assoc _ _ _).symm
    _ ≤ α z (dSup α hdc φ) * wayBelowRel α hdc y z :=
        mul_le_mul' (α.trans_mul_le z u (dSup α hdc φ)) le_rfl
    _ ≤ α z (dSup α hdc φ) * (α z (dSup α hdc φ) ⇨ᵣ φ y) := by
        rw [wayBelowRel_def]
        exact mul_le_mul' le_rfl (iInf_le _ φ)
    _ ≤ φ y := mul_le_iff_le_rightMulResiduation.mpr le_rfl

theorem wayBelowRel_right_isQOrderPreserving (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (hdc : IsDCocomplete α) (y : X) :
    IsQOrderPreserving α (alphaL (Order.TNormQuantale T.toTNorm))
      (fun z ↦ wayBelowRel α hdc y z) :=
  isQOrderPreserving_iff.mpr fun z u ↦ by
    rw [alphaL_apply]
    refine mul_le_iff_le_rightMulResiduation.mp ?_
    rw [mul_comm]
    exact hom_mul_wayBelowRel_le α hdc y z u

/-- In any `[0,1]`-domain, the left adjoint `d : X → D X` of `dSup` satisfies
`(d x).toWeight = w(-, x)`. -/
theorem leftAdjoint_dSup_toWeight_eq_wayBelowWeight
    {α : QOrder (Order.TNormQuantale T.toTNorm) X} (hsep : α.IsSeparated)
    (hdc : IsDCocomplete α) {d : X → ForwardCauchyWeight α}
    (hd : IsQAdjunction α (dWeightOrder α) d (dSup α hdc)) (x : X) :
    (d x).toWeight = wayBelowWeight α hdc x := by
  have hd_sup : IsWeightedSup α (d x).toWeight x :=
    isWeightedSup_of_leftAdjoint_dSup hsep hdc hd x
  have hd_eq : dSup α hdc (d x) = x := (hd_sup.eq_dSup hsep hdc).symm
  apply Weight.ext; funext u
  rw [wayBelowWeight_apply, wayBelowRel_def]
  apply le_antisymm
  · refine le_iInf fun φ ↦ ?_
    have hle : α x (dSup α hdc φ) ≤ d x u ⇨ᵣ φ u := by
      rw [← isQAdjunction_iff_eq.mp hd x φ, dWeightOrder_apply, weightOrder_apply]
      exact iInf_le _ u
    exact mul_le_iff_le_rightMulResiduation.mp
      ((mul_comm (α x (dSup α hdc φ)) (d x u)).trans_le
        (mul_le_iff_le_rightMulResiduation.mpr hle))
  · refine (iInf_le _ (d x)).trans ?_
    rw [hd_eq]
    exact (rightMulResiduation_anti_left (α.refl_ge_one x)).trans_eq (one_rightMulResiduation _)

/-- A separated `D`-cocomplete `[0,1]`-ordered set `X` is a `[0,1]`-domain if and only if for every
`x : X`, `w(-, x)` is forward Cauchy with `x` as a supremum. -/
theorem isUnitDomain_iff_wayBelowWeight {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (hsep : α.IsSeparated) (hdc : IsDCocomplete α) :
    IsUnitDomain α ↔
      ∀ x : X, IsForwardCauchyWeight α (wayBelowWeight α hdc x) ∧
        IsWeightedSup α (wayBelowWeight α hdc x) x := by
  constructor
  · intro hdom x
    obtain ⟨d, hd⟩ := hdom.exists_leftAdjoint_dSup
    have hdc_eq : hdom.isDCocomplete = hdc := Subsingleton.elim _ _
    have hd' : IsQAdjunction α (dWeightOrder α) d (dSup α hdc) := hdc_eq ▸ hd
    have hw_eq := leftAdjoint_dSup_toWeight_eq_wayBelowWeight hsep hdc hd' x
    exact ⟨hw_eq ▸ (d x).isForwardCauchy,
      hw_eq ▸ isWeightedSup_of_leftAdjoint_dSup hsep hdc hd' x⟩
  · intro hw
    let d : X → ForwardCauchyWeight α := fun x ↦ ⟨wayBelowWeight α hdc x, (hw x).1⟩
    refine ⟨hsep, hdc, d, isQAdjunction_iff_eq.mpr fun x φ ↦ ?_⟩
    apply le_antisymm
    · rw [isWeightedSup_iff.mp (hw x).2 (dSup α hdc φ), dWeightOrder_apply, weightOrder_apply,
        weightOrder_apply]
      refine le_iInf fun u ↦ (iInf_le _ u).trans (rightMulResiduation_mono_right ?_)
      rw [yonedaWeight_apply]
      exact (dSup_isWeightedSup α hdc φ).le_hom u
    · rw [dWeightOrder_apply, weightOrder_apply]
      refine le_iInf fun u ↦ ?_
      have hle : wayBelowRel α hdc u x ≤ α x (dSup α hdc φ) ⇨ᵣ φ u := by
        rw [wayBelowRel_def]; exact iInf_le _ φ
      exact mul_le_iff_le_rightMulResiduation.mp
        ((mul_comm (wayBelowRel α hdc u x) (α x (dSup α hdc φ))).trans_le
          (mul_le_iff_le_rightMulResiduation.mpr hle))

/-- Canonical left adjoint `d : X → D X` (`x ↦ w(-, x)`) of `dSup` on a `[0,1]`-domain. -/
noncomputable def unitDomainDWeight {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (h : IsUnitDomain α) (x : X) : ForwardCauchyWeight α :=
  ⟨wayBelowWeight α h.isDCocomplete x,
    ((isUnitDomain_iff_wayBelowWeight h.isSeparated h.isDCocomplete).mp h x).1⟩

@[simp, grind =] theorem unitDomainDWeight_toWeight {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (h : IsUnitDomain α) (x : X) :
    (unitDomainDWeight h x).toWeight = wayBelowWeight α h.isDCocomplete x := by rfl

@[grind =] theorem unitDomainDWeight_apply {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (h : IsUnitDomain α) (x u : X) :
    unitDomainDWeight h x u = wayBelowRel α h.isDCocomplete u x := by rfl

theorem isWeightedSup_unitDomainDWeight {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (h : IsUnitDomain α) (x : X) :
    IsWeightedSup α (unitDomainDWeight h x).toWeight x :=
  ((isUnitDomain_iff_wayBelowWeight h.isSeparated h.isDCocomplete).mp h x).2

theorem unitDomainDWeight_isQAdjunction {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (h : IsUnitDomain α) :
    IsQAdjunction α (dWeightOrder α) (unitDomainDWeight h) (dSup α h.isDCocomplete) := by
  obtain ⟨d, hd⟩ := h.exists_leftAdjoint_dSup
  have hd_eq : d = unitDomainDWeight h := funext fun x ↦
    ForwardCauchyWeight.ext
      (leftAdjoint_dSup_toWeight_eq_wayBelowWeight h.isSeparated h.isDCocomplete hd x)
  rwa [← hd_eq]

/-- In a continuous `[0,1]`-lattice, `w(x, y) = ⨆_{a ≪ y} α x a`. -/
theorem wayBelowRel_eq_biSup_hom {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (h : IsContinuousUnitLattice α) (x y : X) :
    wayBelowRel α h.isUnitDomain.isDCocomplete x y =
      ⨆ a ∈ {a : UnderlyingOrder α | Order.WayBelow a ⟨y⟩}, α x a.val := by
  let _inst : Order.IsContinuousPreorder (UnderlyingOrder α) :=
    isContinuousPreorder_underlyingOrder_of_isContinuousUnitLattice h
  have hdc_eq : h.isUnitDomain.isDCocomplete = h.isCompleteQLattice.isQCocomplete.isDCocomplete :=
    Subsingleton.elim _ _
  have hadj : IsQAdjunction α (dWeightOrder α) (wayBelowUnderlyingDWeight α)
      (dSup α h.isUnitDomain.isDCocomplete) := by
    rw [hdc_eq]
    exact isQAdjunction_iff_eq.mpr fun z φ ↦
      (dWeightOrder_wayBelowUnderlyingDWeight_eq α z φ).trans
        ((isContinuousUnitLattice_iff_hom_dSup h.isCompleteQLattice).mp h z φ).symm
  have hw := leftAdjoint_dSup_toWeight_eq_wayBelowWeight h.isUnitDomain.isSeparated
    h.isUnitDomain.isDCocomplete hadj y
  have hval := congrArg (fun W : Weight α ↦ W x) hw
  simpa only [wayBelowUnderlyingDWeight_apply, wayBelowWeight_apply] using hval.symm

/-- In a continuous `[0,1]`-lattice, `w(x, y) = ⨆_{a ≪ y} w(x, a)`. -/
theorem wayBelowRel_eq_biSup_wayBelowRel {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (h : IsContinuousUnitLattice α) (x y : X) :
    wayBelowRel α h.isUnitDomain.isDCocomplete x y =
      ⨆ a ∈ {a : UnderlyingOrder α | Order.WayBelow a ⟨y⟩},
        wayBelowRel α h.isUnitDomain.isDCocomplete x a.val := by
  let _instCP : Order.IsContinuousPreorder (UnderlyingOrder α) :=
    isContinuousPreorder_underlyingOrder_of_isContinuousUnitLattice h
  let _instDC : Order.IsDirectedComplete (UnderlyingOrder α) :=
    isDirectedComplete_underlyingOrder h.isUnitDomain.isDCocomplete
  rw [wayBelowRel_eq_biSup_hom h x y]
  apply le_antisymm
  · refine iSup₂_le fun a hay ↦ ?_
    obtain ⟨c, hac, hcy⟩ := exists_wayBelow_between hay
    have hle : α x a.val ≤ wayBelowRel α h.isUnitDomain.isDCocomplete x c.val := by
      rw [wayBelowRel_eq_biSup_hom h x c.val]
      exact le_iSup₂_of_le a hac le_rfl
    exact hle.trans (le_iSup₂_of_le c hcy le_rfl)
  · exact iSup₂_le fun a hay ↦
      (wayBelowRel_le_hom α h.isUnitDomain.isDCocomplete x a.val).trans
        (le_iSup₂_of_le a hay le_rfl)

/-- Interpolation property `w(x, y) = ⨆ z, w(z, y) * w(x, z)` in any `[0,1]`-domain. -/
theorem wayBelowRel_interpolation {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (h : IsUnitDomain α) (x y : X) :
    wayBelowRel α h.isDCocomplete x y =
      ⨆ z : X, wayBelowRel α h.isDCocomplete z y * wayBelowRel α h.isDCocomplete x z := by
  apply le_antisymm
  · let d := unitDomainDWeight h
    have hd := unitDomainDWeight_isQAdjunction h
    have hpres_sup : IsWeightedSup (dWeightOrder α)
        (dWeightMap d hd.left_isQOrderPreserving (d y)).toWeight (d y) := by
      rw [dWeightMap_toWeight]
      exact hd.preserves_isWeightedSup (isWeightedSup_unitDomainDWeight h y)
    have hjoin_eq : d y = dWeightJoin α (dWeightMap d hd.left_isQOrderPreserving (d y)) :=
      hpres_sup.unique (dWeightOrder_isSeparated α)
        (isWeightedSup_dWeightOrder_dWeightJoin α _)
    have heval : wayBelowRel α h.isDCocomplete x y =
        ⨆ φ : ForwardCauchyWeight α,
          dWeightMap d hd.left_isQOrderPreserving (d y) φ * φ x := by
      calc wayBelowRel α h.isDCocomplete x y = d y x := (unitDomainDWeight_apply h y x).symm
        _ = dWeightJoin α (dWeightMap d hd.left_isQOrderPreserving (d y)) x :=
            congrArg (fun W : ForwardCauchyWeight α ↦ W x) hjoin_eq
        _ = ⨆ φ : ForwardCauchyWeight α,
              dWeightMap d hd.left_isQOrderPreserving (d y) φ * φ x :=
            dWeightJoin_apply_eq_iSup α _ x
    rw [heval]
    refine iSup_le fun φ ↦ ?_
    rw [dWeightMap_apply, Quantale.iSup_mul_distrib]
    refine iSup_le fun z ↦ ?_
    have hφ_le : dWeightOrder α φ (d z) * φ x ≤ wayBelowRel α h.isDCocomplete x z := by
      rw [dWeightOrder_apply, weightOrder_apply, mul_comm]
      exact (mul_le_mul' le_rfl (iInf_le _ x)).trans
        ((mul_le_iff_le_rightMulResiduation.mpr le_rfl).trans_eq
          (wayBelowWeight_apply α h.isDCocomplete z x))
    calc (d y z * dWeightOrder α φ (d z)) * φ x
        = wayBelowRel α h.isDCocomplete z y * (dWeightOrder α φ (d z) * φ x) := by
            rw [mul_assoc, unitDomainDWeight_apply]
      _ ≤ wayBelowRel α h.isDCocomplete z y * wayBelowRel α h.isDCocomplete x z :=
          mul_le_mul' le_rfl hφ_le
      _ ≤ ⨆ z' : X, wayBelowRel α h.isDCocomplete z' y * wayBelowRel α h.isDCocomplete x z' :=
          le_iSup (fun z' : X ↦
            wayBelowRel α h.isDCocomplete z' y * wayBelowRel α h.isDCocomplete x z') z
  · exact iSup_le fun z ↦
      (mul_le_mul' le_rfl (wayBelowRel_le_hom α h.isDCocomplete x z)).trans
        (wayBelowRel_mul_hom_le α h.isDCocomplete x z y)

/-! ### Compact elements, algebraic `[0,1]`-ordered sets, and algebraic `[0,1]`-domains -/

/-- For every `a : X`, the representable hom-map `x ↦ α a x` preserves `[0,1]`-order into
`([0,1], α_L)`. -/
theorem hom_right_isQOrderPreserving (α : QOrder (Order.TNormQuantale T.toTNorm) X) (a : X) :
    IsQOrderPreserving α (alphaL (Order.TNormQuantale T.toTNorm)) (fun x ↦ α a x) :=
  isQOrderPreserving_iff.mpr fun x y ↦ by
    rw [alphaL_apply]
    refine mul_le_iff_le_rightMulResiduation.mp ?_
    rw [mul_comm]
    exact α.trans_mul_le a x y

/-- An element `a : X` of a `[0,1]`-ordered set is compact if `x ↦ α a x` is `[0,1]`-Scott
continuous into `([0,1], α_L)`. -/
def IsCompactUnitElem (α : QOrder (Order.TNormQuantale T.toTNorm) X) (a : X) : Prop :=
  IsQScottContinuous α (alphaL (Order.TNormQuantale T.toTNorm)) (fun x ↦ α a x)

theorem isCompactUnitElem_def (α : QOrder (Order.TNormQuantale T.toTNorm) X) (a : X) :
    IsCompactUnitElem α a =
      IsQScottContinuous α (alphaL (Order.TNormQuantale T.toTNorm)) (fun x ↦ α a x) := by rfl

private theorem weight_iSup_mul_hom_eq (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (φ : Weight α) (a : X) :
    (⨆ x : X, φ x * α a x) = φ a := by
  refine le_antisymm (iSup_le fun x ↦ isWeight_iff.mp φ.isWeight a x) ?_
  calc φ a = φ a * 1 := (mul_one _).symm
    _ ≤ φ a * α a a := mul_le_mul' le_rfl (α.refl_ge_one a)
    _ ≤ ⨆ x : X, φ x * α a x := le_iSup (fun x : X ↦ φ x * α a x) a

/-- Characterization of compact elements via `α a (dSup φ) = φ a` for all forward Cauchy weights. -/
theorem isCompactUnitElem_iff_hom_dSup {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (hdc : IsDCocomplete α) (a : X) :
    IsCompactUnitElem α a ↔ ∀ φ : ForwardCauchyWeight α, α a (dSup α hdc φ) = φ a := by
  let Q := Order.TNormQuantale T.toTNorm
  have hpres := hom_right_isQOrderPreserving α a
  rw [isCompactUnitElem_def, isQScottContinuous_def]
  constructor
  · rintro ⟨hf, hsc⟩ φ
    have hsup₁ : IsWeightedSup (alphaL Q)
        (dWeightMap (fun x ↦ α a x) hf φ).toWeight (α a (dSup α hdc φ)) :=
      hsc φ (dSup α hdc φ) (dSup_isWeightedSup α hdc φ)
    have hsup₂ : IsWeightedSup (alphaL Q)
        (dWeightMap (fun x ↦ α a x) hf φ).toWeight (φ a) := by
      rw [dWeightMap_toWeight, ← weight_iSup_mul_hom_eq α φ.toWeight a]
      exact isWeightedSup_alphaL_weightMap hf φ.toWeight
    exact hsup₁.unique (alphaL_isSeparated Q) hsup₂
  · intro hhom
    refine ⟨hpres, fun φ s hs ↦ ?_⟩
    have hiso := hs.isIsomorphic (dSup_isWeightedSup α hdc φ)
    obtain ⟨hs_le, hle_s⟩ := QOrder.isIsomorphic_iff.mp hiso
    have has_eq : α a s = φ a := by
      rw [← hhom φ]
      refine le_antisymm ?_ ?_
      · calc α a s = 1 * α a s := (one_mul _).symm
          _ ≤ α s (dSup α hdc φ) * α a s := mul_le_mul' hs_le le_rfl
          _ ≤ α a (dSup α hdc φ) := α.trans_mul_le a s (dSup α hdc φ)
      · calc α a (dSup α hdc φ) = 1 * α a (dSup α hdc φ) := (one_mul _).symm
          _ ≤ α (dSup α hdc φ) s * α a (dSup α hdc φ) := mul_le_mul' hle_s le_rfl
          _ ≤ α a s := α.trans_mul_le a (dSup α hdc φ) s
    rw [has_eq, dWeightMap_toWeight, ← weight_iSup_mul_hom_eq α φ.toWeight a]
    exact isWeightedSup_alphaL_weightMap hpres φ.toWeight

/-- Characterization of compact elements via `w(-, a) = α(-, a)` on `D`-cocomplete `[0,1]`-ordered
sets. -/
theorem isCompactUnitElem_iff_wayBelowRel {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (hdc : IsDCocomplete α) (a : X) :
    IsCompactUnitElem α a ↔ ∀ x : X, wayBelowRel α hdc x a = α x a := by
  rw [isCompactUnitElem_iff_hom_dSup hdc a]
  constructor
  · intro hhom x
    refine le_antisymm (wayBelowRel_le_hom α hdc x a) ?_
    rw [wayBelowRel_def]
    refine le_iInf fun φ ↦ mul_le_iff_le_rightMulResiduation.mp ?_
    rw [hhom φ]
    exact isWeight_iff.mp φ.toWeight.isWeight x a
  · intro hwb φ
    refine le_antisymm ?_ ((dSup_isWeightedSup α hdc φ).le_hom a)
    have h1 : (1 : Order.TNormQuantale T.toTNorm) ≤ α a (dSup α hdc φ) ⇨ᵣ φ a := by
      have ha : (1 : Order.TNormQuantale T.toTNorm) ≤ wayBelowRel α hdc a a :=
        (α.refl_ge_one a).trans_eq (hwb a).symm
      rw [wayBelowRel_def] at ha
      exact ha.trans (iInf_le _ φ)
    exact one_le_rightMulResiduation_iff.mp h1

/-- Equivalence of conditions `(2)` and `(3)` characterizing compact elements. -/
theorem hom_dSup_eq_iff_wayBelowRel_eq_hom {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (hdc : IsDCocomplete α) (a : X) :
    (∀ φ : ForwardCauchyWeight α, α a (dSup α hdc φ) = φ a) ↔
      (∀ x : X, wayBelowRel α hdc x a = α x a) :=
  (isCompactUnitElem_iff_hom_dSup hdc a).symm.trans (isCompactUnitElem_iff_wayBelowRel hdc a)

/-- Subtype `K(X)` of compact elements of a `[0,1]`-ordered set `X`. -/
abbrev CompactUnitElem {T : Order.ContinuousTNorm} {X : Type u}
    (α : QOrder (Order.TNormQuantale T.toTNorm) X) : Type u :=
  { a : X // IsCompactUnitElem α a }

/-- Induced `[0,1]`-order on the subtype `K(X)` of compact elements. -/
def compactSubQOrder (α : QOrder (Order.TNormQuantale T.toTNorm) X) :
    QOrder (Order.TNormQuantale T.toTNorm) (CompactUnitElem α) where
  hom a b := α a.1 b.1
  refl_ge_one' a := α.refl_ge_one a.1
  trans_mul_le' a b c := α.trans_mul_le a.1 b.1 c.1

theorem compactSubQOrder_def (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (a b : CompactUnitElem α) :
    compactSubQOrder α a b = α a.1 b.1 := by rfl

@[simp, grind =] theorem compactSubQOrder_apply (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (a b : CompactUnitElem α) :
    compactSubQOrder α a b = α a.1 b.1 := by rfl

theorem compactInclusion_isQOrderPreserving (α : QOrder (Order.TNormQuantale T.toTNorm) X) :
    IsQOrderPreserving (compactSubQOrder α) α Subtype.val :=
  isQOrderPreserving_iff.mpr fun _ _ ↦ le_rfl

/-- A `D`-cocomplete `[0,1]`-ordered set `X` is algebraic if `K(X)` is `D`-codense in `X`: every
element `x : X` is a supremum of `i^→(φ)` for some forward Cauchy weight `φ` of `K(X)`. -/
def IsAlgebraicUnitOrder (α : QOrder (Order.TNormQuantale T.toTNorm) X) : Prop :=
  IsDCocomplete α ∧ ∀ x : X, ∃ φ : ForwardCauchyWeight (compactSubQOrder α),
    IsWeightedSup α
      (dWeightMap Subtype.val (compactInclusion_isQOrderPreserving α) φ).toWeight x

theorem isAlgebraicUnitOrder_def (α : QOrder (Order.TNormQuantale T.toTNorm) X) :
    IsAlgebraicUnitOrder α =
      (IsDCocomplete α ∧ ∀ x : X, ∃ φ : ForwardCauchyWeight (compactSubQOrder α),
        IsWeightedSup α
          (dWeightMap Subtype.val (compactInclusion_isQOrderPreserving α) φ).toWeight x) := by
  rfl

theorem IsAlgebraicUnitOrder.isDCocomplete {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (h : IsAlgebraicUnitOrder α) : IsDCocomplete α := h.1

private theorem weightMap_compactInclusion_forwardCauchyWeightOfNet
    (α : QOrder (Order.TNormQuantale T.toTNorm) X) {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
    {k : I → CompactUnitElem α} (hk : IsForwardCauchyNet (compactSubQOrder α) k) :
    weightMap Subtype.val (compactInclusion_isQOrderPreserving α)
      (forwardCauchyWeightOfNet (compactSubQOrder α) k) =
        forwardCauchyWeightOfNet α (fun i ↦ (k i).1) := by
  apply Weight.ext; funext w
  rw [weightMap_apply, forwardCauchyWeightOfNet_apply]
  apply le_antisymm
  · refine iSup_le fun a ↦ ?_
    rw [forwardCauchyWeightOfNet_apply, Quantale.iSup_mul_distrib]
    refine iSup_le fun i ↦ (le_iInf₂ fun j hij ↦ ?_).trans
      (le_iSup (fun i' : I ↦ ⨅ (j' : I) (_ : i' ≤ j'), α w (k j').1) i)
    exact (mul_le_mul' (iInf₂_le j hij) le_rfl).trans (α.trans_mul_le w a.1 (k j).1)
  · let c : I → Order.TNormQuantale T.toTNorm :=
      fun i₀ ↦ ⨅ (m : I) (_ : i₀ ≤ m) (j : I) (_ : m ≤ j), compactSubQOrder α (k m) (k j)
    have hstep : ∀ i₀ : I,
        c i₀ * (⨆ i : I, ⨅ (j : I) (_ : i ≤ j), α w (k j).1) ≤
          ⨆ a : CompactUnitElem α,
            forwardCauchyWeightOfNet (compactSubQOrder α) k a * α w a.1 := fun i₀ ↦ by
      rw [Quantale.mul_iSup_distrib]
      refine iSup_le fun i ↦ ?_
      obtain ⟨m, him, hi₀m⟩ := directed_of (· ≤ ·) i i₀
      have hkm : c i₀ ≤ forwardCauchyWeightOfNet (compactSubQOrder α) k (k m) := by
        rw [forwardCauchyWeightOfNet_apply]
        exact (iInf₂_le m hi₀m).trans
          (le_iSup (fun n : I ↦ ⨅ (j : I) (_ : n ≤ j), compactSubQOrder α (k m) (k j)) m)
      exact (mul_le_mul' hkm (iInf₂_le m him)).trans
        (le_iSup (fun a : CompactUnitElem α ↦
          forwardCauchyWeightOfNet (compactSubQOrder α) k a * α w a.1) (k m))
    have hc_eq : (⨆ i₀ : I, c i₀) = ⊤ := (isForwardCauchyNet_def (compactSubQOrder α) k) ▸ hk
    calc (⨆ i : I, ⨅ (j : I) (_ : i ≤ j), α w (k j).1)
        = ⊤ * (⨆ i : I, ⨅ (j : I) (_ : i ≤ j), α w (k j).1) := by
            rw [← tnormQuantale_one_eq_top, one_mul]
      _ = (⨆ i₀ : I, c i₀) * (⨆ i : I, ⨅ (j : I) (_ : i ≤ j), α w (k j).1) := by
            rw [hc_eq]
      _ = ⨆ i₀ : I, c i₀ * (⨆ i : I, ⨅ (j : I) (_ : i ≤ j), α w (k j).1) :=
          Quantale.iSup_mul_distrib
      _ ≤ ⨆ a : CompactUnitElem α,
            forwardCauchyWeightOfNet (compactSubQOrder α) k a * α w a.1 := iSup_le hstep

/-- A `[0,1]`-ordered set is algebraic if and only if it is `D`-cocomplete and each element is a
Yoneda limit of a forward Cauchy net of compact elements. -/
theorem isAlgebraicUnitOrder_iff_yonedaLimit
    (α : QOrder (Order.TNormQuantale T.toTNorm) X) :
    IsAlgebraicUnitOrder α ↔ IsDCocomplete α ∧
      ∀ x : X, ∃ (I : Type u) (_ : Preorder I) (_ : Nonempty I) (_ : IsDirected I (· ≤ ·))
        (k : I → X), (∀ i : I, IsCompactUnitElem α (k i)) ∧
          IsForwardCauchyNet α k ∧ IsYonedaLimit α k x := by
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  constructor
  · rintro ⟨φ, hφ_sup⟩
    obtain ⟨I, hPre, hNe, hDir, k₀, hk₀_fc, hφ_eq⟩ :=
      (isForwardCauchyWeight_def (compactSubQOrder α) φ.toWeight) ▸ φ.isForwardCauchy
    let _ := hPre; let _ := hNe; let _ := hDir
    let k : I → X := fun i ↦ (k₀ i).1
    have hk_fc : IsForwardCauchyNet α k := by
      simpa only [isForwardCauchyNet_def, compactSubQOrder_apply] using hk₀_fc
    refine ⟨I, hPre, hNe, hDir, k, fun i ↦ (k₀ i).2, hk_fc, ?_⟩
    rw [isYonedaLimit_iff_isWeightedSup hk_fc x]
    have hmap := weightMap_compactInclusion_forwardCauchyWeightOfNet α hk₀_fc
    simpa [dWeightMap_toWeight, hφ_eq, hmap] using hφ_sup
  · rintro ⟨I, hPre, hNe, hDir, k, hk_comp, hk_fc, hk_lim⟩
    let _ := hPre; let _ := hNe; let _ := hDir
    let k₀ : I → CompactUnitElem α := fun i ↦ ⟨k i, hk_comp i⟩
    have hk₀_fc : IsForwardCauchyNet (compactSubQOrder α) k₀ := by
      simpa only [isForwardCauchyNet_def, compactSubQOrder_apply] using hk_fc
    have hfc_w : IsForwardCauchyWeight (compactSubQOrder α)
        (forwardCauchyWeightOfNet (compactSubQOrder α) k₀) := by
      rw [isForwardCauchyWeight_def]
      exact ⟨I, hPre, hNe, hDir, k₀, hk₀_fc, rfl⟩
    let φ : ForwardCauchyWeight (compactSubQOrder α) :=
      ⟨forwardCauchyWeightOfNet (compactSubQOrder α) k₀, hfc_w⟩
    refine ⟨φ, ?_⟩
    have hmap := weightMap_compactInclusion_forwardCauchyWeightOfNet α hk₀_fc
    have hsup := (isYonedaLimit_iff_isWeightedSup hk_fc x).mp hk_lim
    simpa [φ, dWeightMap_toWeight, hmap] using hsup

/-- Every separated algebraic `[0,1]`-ordered set is a `[0,1]`-domain. -/
theorem isUnitDomain_of_isAlgebraicUnitOrder {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (hsep : α.IsSeparated) (halg : IsAlgebraicUnitOrder α) :
    IsUnitDomain α := by
  let hdc := halg.isDCocomplete
  rw [isUnitDomain_iff_wayBelowWeight hsep hdc]
  intro x
  obtain ⟨φ, hx⟩ := halg.2 x
  let ψ := dWeightMap Subtype.val (compactInclusion_isQOrderPreserving α) φ
  have hψ_eq : ψ.toWeight = wayBelowWeight α hdc x := by
    apply Weight.ext; funext u
    rw [wayBelowWeight_apply]
    apply le_antisymm
    · change dWeightMap Subtype.val (compactInclusion_isQOrderPreserving α) φ u ≤ _
      rw [dWeightMap_apply]
      refine iSup_le fun k ↦ ?_
      have hφk_le : φ k ≤ α k.1 x := by
        refine (hx.le_hom k.1).trans' ?_
        rw [dWeightMap_apply]
        calc φ k = φ k * 1 := (mul_one _).symm
          _ ≤ φ k * α k.1 k.1 := mul_le_mul' le_rfl (α.refl_ge_one k.1)
          _ ≤ ⨆ k' : CompactUnitElem α, φ k' * α k.1 k'.1 :=
              le_iSup (fun k' : CompactUnitElem α ↦ φ k' * α k.1 k'.1) k
      have hcomp_eq : α u k.1 = wayBelowRel α hdc u k.1 :=
        ((isCompactUnitElem_iff_wayBelowRel hdc k.1).mp k.2 u).symm
      rw [hcomp_eq]
      exact (mul_le_mul' hφk_le le_rfl).trans (hom_mul_wayBelowRel_le α hdc u k.1 x)
    · rw [wayBelowRel_def]
      refine (iInf_le _ ψ).trans ?_
      rw [(hx.eq_dSup hsep hdc).symm]
      exact (rightMulResiduation_anti_left (α.refl_ge_one x)).trans_eq (one_rightMulResiduation _)
  exact ⟨hψ_eq ▸ ψ.isForwardCauchy, hψ_eq ▸ hx⟩

/-- An algebraic `[0,1]`-domain is a separated algebraic `[0,1]`-ordered set. -/
def IsAlgebraicUnitDomain (α : QOrder (Order.TNormQuantale T.toTNorm) X) : Prop :=
  α.IsSeparated ∧ IsAlgebraicUnitOrder α

theorem isAlgebraicUnitDomain_def (α : QOrder (Order.TNormQuantale T.toTNorm) X) :
    IsAlgebraicUnitDomain α = (α.IsSeparated ∧ IsAlgebraicUnitOrder α) := by rfl

@[simp, grind =] theorem isAlgebraicUnitDomain_iff
    {α : QOrder (Order.TNormQuantale T.toTNorm) X} :
    IsAlgebraicUnitDomain α ↔ α.IsSeparated ∧ IsAlgebraicUnitOrder α := Iff.rfl

theorem IsAlgebraicUnitDomain.isUnitDomain {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (h : IsAlgebraicUnitDomain α) : IsUnitDomain α :=
  isUnitDomain_of_isAlgebraicUnitOrder h.1 h.2

end UnitDomains

end Papers.arxiv_2102_02939
