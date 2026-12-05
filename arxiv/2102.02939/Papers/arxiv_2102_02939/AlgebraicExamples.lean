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

public import PaperLib.Order.Lattice.MostertShields
public import Papers.arxiv_2102_02939.UnitDomain
import Mathlib.Topology.Order.IsLUB

/-!
# Continuous T-Norm Preliminaries, Domain Counterexample, and Algebraicity

This module formalizes the continuous triangular norm structure results, `[0,1]`-order examples,
and algebraicity characterizations of `arXiv:2102.02939`:

1. **Continuous t-norm preliminaries**: idempotents (`idempotent_mul_eq_min`,
   `resid_eq_of_lt_idempotent_le`, `SubintervalQuantale`), Mostert–Shields ordinal sum
   decomposition (`ordinal_sum_decomposition`, `exists_ordinal_sum_decomposition`), and Condition
   `(S)` (`SatisfiesConditionS`, `satisfiesConditionS_iff_componentIso_product`).
2. **Continuity of `([0,1], α_L)`**: `isContinuousUnitLattice_alphaL_iff`.
3. **Underlying order of a `[0,1]`-domain**: `qDomainCounterexampleOrder` on `WithInfinityUnit T`,
   proving `qDomainCounterexampleOrder_isUnitDomain` under Condition `(S)` and
   `not_isContinuousPreorder_underlyingOrder_qDomainCounterexampleOrder`.
4. **Algebraicity of `([0,1], α_L)` and `([0,1], α_R)`**: equivalence with `T.toTNorm.IsArchimedean`
   (`isAlgebraicUnitOrder_alphaL_iff`, `isAlgebraicUnitOrder_alphaR_iff`,
   `isArchimedean_iff_algebraic_alphaL_and_alphaR`) and non-algebraicity of binary ordinal gluings.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_02939

open scoped Quantale

/-! ### Internal order and quantale helpers -/

section InternalHelpers

private theorem quantale_one_not_le_bot (T : Order.ContinuousTNorm) :
    ¬ (1 : Order.TNormQuantale T.toTNorm) ≤ ⊥ := fun h ↦ by
  have hval := Order.TNormQuantale.val_le_val_iff.mpr h
  rw [Order.TNormQuantale.val_one, Order.TNormQuantale.val_bot] at hval
  exact zero_lt_one.not_ge hval

private theorem quantale_bot_lt_one (T : Order.ContinuousTNorm) :
    (⊥ : Order.TNormQuantale T.toTNorm) < 1 := by
  rw [← Order.TNormQuantale.val_lt_val_iff, Order.TNormQuantale.val_bot,
    Order.TNormQuantale.val_one]
  exact zero_lt_one

private theorem quantale_sSup_Iio_eq {T : Order.ContinuousTNorm}
    (a : Order.TNormQuantale T.toTNorm) : sSup (Set.Iio a) = a := by
  refine le_antisymm (sSup_le fun _ hq ↦ hq.le) ?_
  by_contra! hlt
  obtain ⟨m, hsm, hma⟩ := exists_between (Order.TNormQuantale.val_lt_val_iff.mpr hlt)
  exact not_lt_of_ge (Order.TNormQuantale.val_le_val_iff.mpr
    (le_sSup (Order.TNormQuantale.val_lt_val_iff.mp hma))) hsm

private theorem quantale_biSup_Iio_eq {T : Order.ContinuousTNorm}
    (a : Order.TNormQuantale T.toTNorm) : (⨆ q ∈ Set.Iio a, q) = a := by
  rw [← sSup_eq_iSup, quantale_sSup_Iio_eq]

private theorem quantale_sInf_Ioi_eq {T : Order.ContinuousTNorm}
    (a : Order.TNormQuantale T.toTNorm) : sInf (Set.Ioi a) = a := by
  refine le_antisymm ?_ (le_sInf fun _ hq ↦ hq.le)
  by_contra! hlt
  obtain ⟨m, ham, hms⟩ := exists_between (Order.TNormQuantale.val_lt_val_iff.mpr hlt)
  exact not_lt_of_ge (Order.TNormQuantale.val_le_val_iff.mpr
    (sInf_le (Order.TNormQuantale.val_lt_val_iff.mp ham))) hms

private theorem quantale_biInf_Ioi_eq {T : Order.ContinuousTNorm}
    (a : Order.TNormQuantale T.toTNorm) : (⨅ q ∈ Set.Ioi a, q) = a := by
  rw [← sInf_eq_iInf, quantale_sInf_Ioi_eq]

private theorem mul_resid_le {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    (a b : Q) : a * (a ⇨ᵣ b) ≤ b :=
  (mul_le_iff_le_rightMulResiduation (p := a) (q := a ⇨ᵣ b) (r := b)).mpr le_rfl

private theorem resid_mul_le {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    (a b : Q) : (a ⇨ᵣ b) * a ≤ b := by rw [mul_comm]; exact mul_resid_le a b

private theorem resid_self_eq_one {T : Order.ContinuousTNorm}
    (x : Order.TNormQuantale T.toTNorm) : x ⇨ᵣ x = 1 :=
  le_antisymm (le_top.trans_eq tnormQuantale_one_eq_top.symm) (rightMulResiduation_self_ge_one x)

private theorem wayBelow_map_of_orderIso {P R : Type*} [Preorder P] [Preorder R]
    (e : P ≃o R) {x y : P} (h : Order.WayBelow x y) : Order.WayBelow (e x) (e y) := by
  refine Order.wayBelow_iff.mpr fun D u ⟨r₀, hr₀⟩ hdir hlub hyu ↦ ?_
  have hdir' : DirectedOn (· ≤ ·) (e.symm '' D) := by
    rintro _ ⟨r₁, hr₁, rfl⟩ _ ⟨r₂, hr₂, rfl⟩
    obtain ⟨r₃, hr₃, h₁₃, h₂₃⟩ := hdir r₁ hr₁ r₂ hr₂
    exact ⟨e.symm r₃, ⟨r₃, hr₃, rfl⟩, e.symm.monotone h₁₃, e.symm.monotone h₂₃⟩
  have hlub' : IsLUB (e.symm '' D) (e.symm u) :=
    ⟨by rintro _ ⟨r, hr, rfl⟩; exact e.symm.monotone (hlub.1 hr),
     fun z hz ↦ e.symm_apply_le.mpr (hlub.2 fun r hr ↦ e.symm_apply_le.mp (hz ⟨r, hr, rfl⟩))⟩
  have hne' : (e.symm '' D).Nonempty := ⟨e.symm r₀, r₀, hr₀, rfl⟩
  obtain ⟨_, ⟨r, hr, rfl⟩, hxr⟩ :=
    Order.wayBelow_iff.mp h (e.symm u) hne' hdir' hlub' (e.le_symm_apply.mpr hyu)
  exact ⟨r, hr, e.le_symm_apply.mp hxr⟩

private theorem wayBelow_iff_of_orderIso {P R : Type*} [Preorder P] [Preorder R]
    (e : P ≃o R) (x y : P) : Order.WayBelow x y ↔ Order.WayBelow (e x) (e y) :=
  ⟨wayBelow_map_of_orderIso e, fun h ↦ by simpa using wayBelow_map_of_orderIso e.symm h⟩

private theorem isArchimedean_of_no_interior_idempotent {T : TNorm}
    (h : ∀ p : unitInterval, 0 < p → p < 1 → T p p ≠ p) : T.IsArchimedean := by
  rw [TNorm.isArchimedean_iff]
  refine fun p ↦ ⟨fun hp_id ↦ ?_, ?_⟩
  · by_contra hne
    push Not at hne
    exact h p (lt_of_le_of_ne unitInterval.nonneg' hne.1.symm)
      (lt_of_le_of_ne unitInterval.le_one' hne.2) hp_id
  · rintro (rfl | rfl)
    · exact T.zero_left 0
    · exact T.one_left 1

private theorem mul_lt_right_of_isArchimedean {T : Order.ContinuousTNorm}
    (hA : T.toTNorm.IsArchimedean) {r x : Order.TNormQuantale T.toTNorm}
    (hr1 : r.val < 1) (hx_pos : ⊥ < x) : r * x < x := by
  have hx_val_pos : 0 < T 1 x.val := by
    change 0 < T.toTNorm 1 x.val
    rw [T.toTNorm.one_left, ← Order.TNormQuantale.val_bot (T := T.toTNorm)]
    exact Order.TNormQuantale.val_lt_val_iff.mpr hx_pos
  rw [← Order.TNormQuantale.val_lt_val_iff, Order.TNormQuantale.val_mul, T.coe_toTNorm]
  exact (T.lt_mul_of_lt_of_pos hA hr1 hx_val_pos).trans_eq (T.toTNorm.one_left x.val)

end InternalHelpers

/-! ### Idempotent elements, ordinal sum decomposition, and Condition (S) -/

section Section2Preliminaries

variable {T : Order.ContinuousTNorm}

/-- Characterization of idempotent elements in `Order.TNormQuantale T.toTNorm`. -/
@[simp]
theorem quantale_mul_self_eq_iff (p : Order.TNormQuantale T.toTNorm) :
    p * p = p ↔ T.toTNorm p.val p.val = p.val :=
  ⟨fun h ↦ by
      simpa only [Order.TNormQuantale.val_mul] using congrArg Order.TNormQuantale.val h,
    fun h ↦ Order.TNormQuantale.ext (by rw [Order.TNormQuantale.val_mul, h])⟩

/-- If `p` is idempotent for `T` and `x ≤ p ≤ y` in `Order.TNormQuantale T.toTNorm`, then
`x * y = x ⊓ y`. -/
theorem idempotent_mul_eq_min {p x y : Order.TNormQuantale T.toTNorm}
    (hp : p * p = p) (hxp : x ≤ p) (hpy : p ≤ y) : x * y = x ⊓ y := by
  apply Order.TNormQuantale.ext
  rw [Order.TNormQuantale.val_mul, Order.TNormQuantale.val_inf, T.coe_toTNorm]
  exact T.apply_eq_min_of_idempotent_between
    ((quantale_mul_self_eq_iff p).mp hp)
    (Order.TNormQuantale.val_le_val_iff.mpr hxp)
    (Order.TNormQuantale.val_le_val_iff.mpr hpy)

/-- If `p` is idempotent for `T` and `x < p ≤ y` in `Order.TNormQuantale T.toTNorm`, then
`y ⇨ᵣ x = x`. -/
theorem resid_eq_of_lt_idempotent_le {p x y : Order.TNormQuantale T.toTNorm}
    (hp : p * p = p) (hxp : x < p) (hpy : p ≤ y) : y ⇨ᵣ x = x := by
  apply Order.TNormQuantale.ext
  rw [Order.TNormQuantale.val_rightMulResiduation T.toResiduatedTNorm, ResiduatedTNorm.resid_apply,
    ← Order.ContinuousTNorm.resid_apply]
  exact T.resid_eq_of_lt_idempotent_le
    ((quantale_mul_self_eq_iff p).mp hp)
    (Order.TNormQuantale.val_lt_val_iff.mpr hxp)
    (Order.TNormQuantale.val_le_val_iff.mpr hpy)

/-- Carrier of the closed subinterval `[p, q]` inside `Order.TNormQuantale T.toTNorm` bounded by
idempotents `p ≤ q`, carrying a commutative unital quantale structure with unit `q`. -/
@[ext]
structure SubintervalQuantale (T : Order.ContinuousTNorm)
    (p q : Order.TNormQuantale T.toTNorm) where
  /-- Underlying quantale element in `[0, 1]`. -/
  val : Order.TNormQuantale T.toTNorm
  /-- Lower bound `p ≤ val`. -/
  le_val : p ≤ val
  /-- Upper bound `val ≤ q`. -/
  val_le : val ≤ q

noncomputable instance instPartialOrderSubintervalQuantale (T : Order.ContinuousTNorm)
    (p q : Order.TNormQuantale T.toTNorm) :
    PartialOrder (SubintervalQuantale T p q) :=
  PartialOrder.lift SubintervalQuantale.val fun _ _ ↦ SubintervalQuantale.ext

@[simp, grind =]
theorem SubintervalQuantale.le_iff {p q : Order.TNormQuantale T.toTNorm}
    {a b : SubintervalQuantale T p q} : a ≤ b ↔ a.val ≤ b.val := Iff.rfl

/-- Commutative monoid structure on `[p, q]` for idempotents `p ≤ q`, with unit `q`. -/
@[instance_reducible]
def SubintervalQuantale.commMonoid (T : Order.ContinuousTNorm)
    {p q : Order.TNormQuantale T.toTNorm} (hp : p * p = p) (hq : q * q = q) (hpq : p ≤ q) :
    CommMonoid (SubintervalQuantale T p q) where
  mul a b :=
    { val := a.val * b.val
      le_val := hp.symm.trans_le (mul_le_mul' a.le_val b.le_val)
      val_le := (mul_le_mul' a.val_le b.val_le).trans_eq hq }
  one := ⟨q, hpq, le_rfl⟩
  mul_assoc a b c := SubintervalQuantale.ext (mul_assoc a.val b.val c.val)
  mul_comm a b := SubintervalQuantale.ext (mul_comm a.val b.val)
  one_mul a := SubintervalQuantale.ext <| Order.TNormQuantale.ext <| by
    change (q * a.val).val = a.val.val
    rw [Order.TNormQuantale.val_mul, T.coe_toTNorm]
    exact T.mul_eq_right_of_le_idempotent
      ((quantale_mul_self_eq_iff q).mp hq) (Order.TNormQuantale.val_le_val_iff.mpr a.val_le)
  mul_one a := SubintervalQuantale.ext <| Order.TNormQuantale.ext <| by
    change (a.val * q).val = a.val.val
    rw [Order.TNormQuantale.val_mul, T.coe_toTNorm]
    exact T.mul_eq_left_of_le_idempotent
      ((quantale_mul_self_eq_iff q).mp hq) (Order.TNormQuantale.val_le_val_iff.mpr a.val_le)

/-- Complete lattice structure on `[p, q]` for `p ≤ q`. -/
@[instance_reducible]
noncomputable def SubintervalQuantale.completeLattice (T : Order.ContinuousTNorm)
    {p q : Order.TNormQuantale T.toTNorm} (hpq : p ≤ q) :
    CompleteLattice (SubintervalQuantale T p q) where
  sup a b := ⟨a.val ⊔ b.val, a.le_val.trans le_sup_left, sup_le a.val_le b.val_le⟩
  le_sup_left a b := show a.val ≤ a.val ⊔ b.val from le_sup_left
  le_sup_right a b := show b.val ≤ a.val ⊔ b.val from le_sup_right
  sup_le a b c h₁ h₂ := show a.val ⊔ b.val ≤ c.val from sup_le h₁ h₂
  inf a b := ⟨a.val ⊓ b.val, le_inf a.le_val b.le_val, inf_le_left.trans a.val_le⟩
  inf_le_left a b := show a.val ⊓ b.val ≤ a.val from inf_le_left
  inf_le_right a b := show a.val ⊓ b.val ≤ b.val from inf_le_right
  le_inf a b c h₁ h₂ := show a.val ≤ b.val ⊓ c.val from le_inf h₁ h₂
  sSup S := ⟨(⨆ s ∈ S, s.val) ⊔ p, le_sup_right, sup_le (iSup₂_le fun s _ ↦ s.val_le) hpq⟩
  isLUB_sSup S :=
    ⟨fun a ha ↦ show a.val ≤ (⨆ s ∈ S, s.val) ⊔ p from
      (le_iSup₂ (f := fun (x : SubintervalQuantale T p q) (_ : x ∈ S) ↦ x.val) a ha).trans
        le_sup_left,
     fun a ha ↦ show (⨆ s ∈ S, s.val) ⊔ p ≤ a.val from
      sup_le (iSup₂_le fun _ hs ↦ ha hs) a.le_val⟩
  sInf S := ⟨(⨅ s ∈ S, s.val) ⊓ q, le_inf (le_iInf₂ fun s _ ↦ s.le_val) hpq, inf_le_right⟩
  isGLB_sInf S :=
    ⟨fun a ha ↦ show (⨅ s ∈ S, s.val) ⊓ q ≤ a.val from
      inf_le_left.trans
        (iInf₂_le (f := fun (x : SubintervalQuantale T p q) (_ : x ∈ S) ↦ x.val) a ha),
     fun a ha ↦ show a.val ≤ (⨅ s ∈ S, s.val) ⊓ q from
      le_inf (le_iInf₂ fun _ hs ↦ ha hs) a.val_le⟩
  top := ⟨q, hpq, le_rfl⟩
  le_top a := a.val_le
  bot := ⟨p, le_rfl, hpq⟩
  bot_le a := a.le_val

/-- For idempotent elements `p < q` (or `p ≤ q`), the restriction of `T` makes `[p, q]` into a
commutative unital quantale with unit `q`. -/
theorem SubintervalQuantale.isQuantale (T : Order.ContinuousTNorm)
    {p q : Order.TNormQuantale T.toTNorm} (hp : p * p = p) (hq : q * q = q) (hpq : p ≤ q) :
    let _ : CommMonoid (SubintervalQuantale T p q) := SubintervalQuantale.commMonoid T hp hq hpq
    let _ : CompleteLattice (SubintervalQuantale T p q) := SubintervalQuantale.completeLattice T hpq
    IsQuantale (SubintervalQuantale T p q) := by
  let _ : CommMonoid (SubintervalQuantale T p q) := SubintervalQuantale.commMonoid T hp hq hpq
  let _ : CompleteLattice (SubintervalQuantale T p q) := SubintervalQuantale.completeLattice T hpq
  have hmul_sSup : ∀ (x : SubintervalQuantale T p q) (S : Set (SubintervalQuantale T p q)),
      x * sSup S = ⨆ y ∈ S, x * y := by
    intro x S
    set u : SubintervalQuantale T p q := ⨆ y ∈ S, x * y
    apply le_antisymm
    · change x.val * ((⨆ s ∈ S, s.val) ⊔ p) ≤ u.val
      have hxp : x.val * p = p := by
        rw [mul_comm, idempotent_mul_eq_min hp le_rfl x.le_val, inf_eq_left.mpr x.le_val]
      rw [Quantale.mul_sup_distrib, hxp]
      refine sup_le ?_ u.le_val
      rw [Quantale.mul_iSup_distrib]
      refine iSup_le fun s ↦ ?_
      by_cases hs : s ∈ S
      · simp only [hs, iSup_pos]
        exact SubintervalQuantale.le_iff.mp
          (le_iSup₂ (f := fun (y : SubintervalQuantale T p q) (_ : y ∈ S) ↦ x * y) s hs)
      · simp [hs]
    · refine iSup₂_le fun y hy ↦ SubintervalQuantale.le_iff.mpr ?_
      change x.val * y.val ≤ x.val * (sSup S).val
      exact mul_le_mul' le_rfl (SubintervalQuantale.le_iff.mp (le_sSup hy))
  exact
    { mul_sSup_distrib := hmul_sSup
      sSup_mul_distrib := fun S y ↦ by
        rw [mul_comm, hmul_sSup]
        exact iSup_congr fun x ↦ iSup_congr fun _ ↦ mul_comm y x }

/-- Ordinal sum decomposition theorem for a bundled `Order.ContinuousTNorm` around any
non-idempotent `a ∈ [0, 1]` using the canonical bounding idempotents `a⁻` and `a⁺`. -/
theorem ordinal_sum_decomposition (T : Order.ContinuousTNorm) {a : unitInterval}
    (ha : T.toTNorm a a ≠ a) :
    T.toTNorm (T.toTNorm.lowerIdempotent a) (T.toTNorm.lowerIdempotent a) =
        T.toTNorm.lowerIdempotent a ∧
      T.toTNorm (T.toTNorm.upperIdempotent a) (T.toTNorm.upperIdempotent a) =
        T.toTNorm.upperIdempotent a ∧
      T.toTNorm.lowerIdempotent a < a ∧
      a < T.toTNorm.upperIdempotent a ∧
      (T.toTNorm.IsComponentIso (T.toTNorm.lowerIdempotent a) (T.toTNorm.upperIdempotent a)
          TNorm.lukasiewicz ∨
        T.toTNorm.IsComponentIso (T.toTNorm.lowerIdempotent a) (T.toTNorm.upperIdempotent a)
          TNorm.product) :=
  ⟨T.idempotent_lowerIdempotent a,
    T.idempotent_upperIdempotent a,
    T.lowerIdempotent_lt_self ha,
    T.self_lt_upperIdempotent ha,
    T.mostert_shields ha⟩

/-- Existential formulation of the ordinal sum decomposition theorem: every non-idempotent element
`a ∈ [0, 1]` lies strictly between two idempotents `a⁻ < a < a⁺` on which `T` is isomorphic to the
Łukasiewicz or product t-norm. -/
theorem exists_ordinal_sum_decomposition (T : Order.ContinuousTNorm) {a : unitInterval}
    (ha : T.toTNorm a a ≠ a) :
    ∃ aMinus aPlus : unitInterval,
      T.toTNorm aMinus aMinus = aMinus ∧ T.toTNorm aPlus aPlus = aPlus ∧
        aMinus < a ∧ a < aPlus ∧
        (T.toTNorm.IsComponentIso aMinus aPlus TNorm.lukasiewicz ∨
          T.toTNorm.IsComponentIso aMinus aPlus TNorm.product) :=
  ⟨T.toTNorm.lowerIdempotent a, T.toTNorm.upperIdempotent a, ordinal_sum_decomposition T ha⟩

/-- A continuous t-norm `T` satisfies Condition `(S)` if its residuation `(x, y) ↦ R_T(x, y)` is
continuous at every off-diagonal point `(x, y)` with `x ≠ y`. -/
def SatisfiesConditionS (T : Order.ContinuousTNorm) : Prop := T.toTNorm.HasOffDiagContinuousResid

theorem satisfiesConditionS_def (T : Order.ContinuousTNorm) :
    SatisfiesConditionS T = T.toTNorm.HasOffDiagContinuousResid := by rfl

@[simp, grind =] theorem satisfiesConditionS_iff {T : Order.ContinuousTNorm} :
    SatisfiesConditionS T ↔ T.toTNorm.HasOffDiagContinuousResid := by rfl

/-- Characterization of Condition `(S)` via ordinal sum components: `T` satisfies Condition `(S)`
if and only if every irreducible component `[a⁻, a⁺]` strictly above `0` (`a⁻ > 0`) is isomorphic
to the product t-norm. -/
theorem satisfiesConditionS_iff_componentIso_product (T : Order.ContinuousTNorm) :
    SatisfiesConditionS T ↔
      ∀ a : unitInterval, T.toTNorm a a ≠ a → 0 < T.toTNorm.lowerIdempotent a →
        T.toTNorm.IsComponentIso (T.toTNorm.lowerIdempotent a) (T.toTNorm.upperIdempotent a)
          TNorm.product :=
  (Order.ContinuousTNorm.hasOffDiagContinuousResid_iff.symm).trans
    T.hasOffDiagContinuousResid_iff_isComponentIso_product

/-- Every Archimedean continuous t-norm satisfies Condition `(S)`. -/
theorem satisfiesConditionS_of_isArchimedean {T : Order.ContinuousTNorm}
    (hA : T.toTNorm.IsArchimedean) : SatisfiesConditionS T := by
  rw [satisfiesConditionS_iff_componentIso_product]; intro a ha ha0
  have ha1 : a < 1 := lt_of_le_of_ne unitInterval.le_one' fun h1 ↦
    ha (h1 ▸ T.toTNorm.one_left 1)
  have hlow0 : T.toTNorm.lowerIdempotent a = 0 := by
    rw [TNorm.lowerIdempotent_def]
    refine le_antisymm (sSup_le fun p hp ↦ ?_) unitInterval.nonneg'
    rcases (TNorm.isArchimedean_iff.mp hA p).mp hp.1 with rfl | rfl
    · exact le_rfl
    · exact absurd (hp.2.trans_lt ha1) (lt_irrefl 1)
  exact absurd (hlow0 ▸ ha0) (lt_irrefl 0)

/-- The Gödel continuous t-norm satisfies Condition `(S)`. -/
theorem satisfiesConditionS_godel : SatisfiesConditionS Order.ContinuousTNorm.godel := by
  rw [satisfiesConditionS_iff, Order.ContinuousTNorm.godel_toTNorm]
  exact TNorm.hasOffDiagContinuousResid_godel

/-- The product continuous t-norm satisfies Condition `(S)`. -/
theorem satisfiesConditionS_product : SatisfiesConditionS Order.ContinuousTNorm.product := by
  rw [satisfiesConditionS_iff, Order.ContinuousTNorm.product_toTNorm]
  exact TNorm.hasOffDiagContinuousResid_product

/-- The Łukasiewicz continuous t-norm satisfies Condition `(S)`. -/
theorem satisfiesConditionS_lukasiewicz :
    SatisfiesConditionS Order.ContinuousTNorm.lukasiewicz := by
  rw [satisfiesConditionS_iff, Order.ContinuousTNorm.lukasiewicz_toTNorm]
  exact TNorm.hasOffDiagContinuousResid_lukasiewicz

/-- Binary ordinal gluing with a Łukasiewicz upper component fails Condition `(S)`. -/
theorem not_satisfiesConditionS_ordinalGlue_lukasiewicz_right (T₁ : Order.ContinuousTNorm)
    (p : unitInterval) (hp0 : 0 < p) (hp1 : p < 1) :
    ¬ SatisfiesConditionS
      (Order.ContinuousTNorm.ordinalGlue T₁ Order.ContinuousTNorm.lukasiewicz p hp0 hp1) := by
  rw [satisfiesConditionS_iff, Order.ContinuousTNorm.ordinalGlue_toTNorm,
    Order.ContinuousTNorm.lukasiewicz_toTNorm]
  exact TNorm.not_hasOffDiagContinuousResid_ordinalGlue_lukasiewicz_right T₁.toTNorm p hp0 hp1

end Section2Preliminaries

/-! ### Continuity of `([0,1], α_L)` and Condition (S) -/

section ContinuityOfAlphaL

private noncomputable def underlyingAlphaLToUnitInterval (T : Order.ContinuousTNorm) :
    UnderlyingOrder (alphaL (Order.TNormQuantale T.toTNorm)) ≃o unitInterval :=
  (underlyingAlphaLIso (Order.TNormQuantale T.toTNorm)).trans
    (Order.TNormQuantale.equivUnitInterval T.toTNorm)

private noncomputable def underlyingAlphaRToUnitInterval (T : Order.ContinuousTNorm) :
    UnderlyingOrder (alphaR (Order.TNormQuantale T.toTNorm)) ≃o unitInterval where
  toFun x := unitInterval.symm x.val.val
  invFun y := ⟨⟨unitInterval.symm y⟩⟩
  left_inv x := congrArg UnderlyingOrder.ofVal
    (Order.TNormQuantale.ext (unitInterval.symm_symm _))
  right_inv y := unitInterval.symm_symm y
  map_rel_iff' {a b} := by
    change unitInterval.symm a.val.val ≤ unitInterval.symm b.val.val ↔ a ≤ b
    rw [← Subtype.coe_le_coe, unitInterval.coe_symm_eq, unitInterval.coe_symm_eq,
      UnderlyingOrder.le_iff, alphaR_apply, one_le_rightMulResiduation_iff,
      ← Order.TNormQuantale.val_le_val_iff, ← Subtype.coe_le_coe]
    constructor <;> intro h <;> linarith

private theorem wayBelow_underlyingAlphaL_iff (T : Order.ContinuousTNorm)
    (y : UnderlyingOrder (alphaL (Order.TNormQuantale T.toTNorm)))
    (t : Order.TNormQuantale T.toTNorm) :
    Order.WayBelow y ⟨t⟩ ↔ y.val = ⊥ ∨ y.val < t := by
  rw [wayBelow_iff_of_orderIso (underlyingAlphaLToUnitInterval T), unitInterval.wayBelow_iff]
  simp only [underlyingAlphaLToUnitInterval, OrderIso.trans_apply, underlyingAlphaLIso_apply,
    Order.TNormQuantale.equivUnitInterval_apply]
  rw [or_comm, Order.TNormQuantale.val_lt_val_iff, ← Order.TNormQuantale.val_bot (T := T.toTNorm)]
  exact or_congr ⟨Order.TNormQuantale.ext, congrArg Order.TNormQuantale.val⟩ Iff.rfl

private theorem wayBelow_underlyingAlphaR_iff' (T : Order.ContinuousTNorm)
    (y : UnderlyingOrder (alphaR (Order.TNormQuantale T.toTNorm)))
    (t : Order.TNormQuantale T.toTNorm) :
    Order.WayBelow y ⟨t⟩ ↔ y.val = 1 ∨ t < y.val := by
  rw [wayBelow_iff_of_orderIso (underlyingAlphaRToUnitInterval T), unitInterval.wayBelow_iff]
  change unitInterval.symm y.val.val < unitInterval.symm t.val ∨
    unitInterval.symm y.val.val = 0 ↔ y.val = 1 ∨ t < y.val
  rw [unitInterval.symm_eq_zero, or_comm, ← Order.TNormQuantale.val_one (T := T.toTNorm)]
  refine or_congr ⟨Order.TNormQuantale.ext, congrArg Order.TNormQuantale.val⟩ ?_
  rw [← Order.TNormQuantale.val_lt_val_iff (a := t) (b := y.val), ← Subtype.coe_lt_coe,
    ← Subtype.coe_lt_coe, unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]
  constructor <;> intro h <;> linarith

/-- For every continuous t-norm `T`, the underlying poset of `([0,1], α_L)` (isomorphic to
`[0, 1]`) is a continuous lattice. -/
theorem isContinuousPreorder_underlyingAlphaL (T : Order.ContinuousTNorm) :
    Order.IsContinuousPreorder (UnderlyingOrder (alphaL (Order.TNormQuantale T.toTNorm))) := by
  let e := underlyingAlphaLToUnitInterval T
  obtain ⟨hne, hdir, hlub⟩ := Order.isContinuousPreorder_iff.mp
    (inferInstance : Order.IsContinuousPreorder unitInterval)
  refine Order.isContinuousPreorder_iff.mpr ⟨fun a ↦ ?_, fun a x₁ hx₁ x₂ hx₂ ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨u, hu⟩ := hne (e a)
    exact ⟨e.symm u, (wayBelow_iff_of_orderIso e _ _).mpr (by simpa using hu)⟩
  · obtain ⟨u, hu, h₁, h₂⟩ := hdir (e a) (e x₁) ((wayBelow_iff_of_orderIso e _ _).mp hx₁)
      (e x₂) ((wayBelow_iff_of_orderIso e _ _).mp hx₂)
    exact ⟨e.symm u, (wayBelow_iff_of_orderIso e _ _).mpr (by simpa using hu),
      e.le_symm_apply.mpr h₁, e.le_symm_apply.mpr h₂⟩
  · exact ⟨fun x hx ↦ e.map_rel_iff.mp ((hlub (e a)).1 ((wayBelow_iff_of_orderIso e _ _).mp hx)),
      fun z hz ↦ e.map_rel_iff.mp ((hlub (e a)).2 fun u hu ↦ e.symm_apply_le.mp
        (hz ((wayBelow_iff_of_orderIso e _ _).mpr (by simpa using hu))))⟩

private local instance instIsContinuousPreorderUnderlyingAlphaL (T : Order.ContinuousTNorm) :
    Order.IsContinuousPreorder (UnderlyingOrder (alphaL (Order.TNormQuantale T.toTNorm))) :=
  isContinuousPreorder_underlyingAlphaL T

private theorem mul_lt_of_lt_resid_of_satisfiesConditionS {T : Order.ContinuousTNorm}
    (hS : SatisfiesConditionS T) {r s t : Order.TNormQuantale T.toTNorm}
    (ht0 : ⊥ < t) (hts : t < s) (hr : r < s ⇨ᵣ t) :
    r * s < t := by
  have ht_pos : 0 < t.val := by
    rw [← Order.TNormQuantale.val_bot (T := T.toTNorm)]
    exact Order.TNormQuantale.val_lt_val_iff.mpr ht0
  have hts_val : t.val < s.val := Order.TNormQuantale.val_lt_val_iff.mpr hts
  have hr_val : r.val < T.toTNorm.resid s.val t.val := by
    have h := Order.TNormQuantale.val_lt_val_iff.mpr hr
    rwa [Order.TNormQuantale.val_rightMulResiduation T.toResiduatedTNorm,
      ResiduatedTNorm.resid_apply] at h
  rw [← Order.TNormQuantale.val_lt_val_iff, Order.TNormQuantale.val_mul]
  by_cases hex_id : ∃ p : unitInterval, T.toTNorm p p = p ∧ t.val < p ∧ p ≤ s.val
  · obtain ⟨p, hp, htp, hps⟩ := hex_id
    rw [← Order.ContinuousTNorm.resid_apply, T.resid_eq_of_lt_idempotent_le hp htp hps] at hr_val
    exact (T.toTNorm.le_left r.val s.val).trans_lt hr_val
  · push Not at hex_id
    by_cases ht_id : T.toTNorm t.val t.val = t.val
    · have hs_not_id : T.toTNorm s.val s.val ≠ s.val := fun hs_id ↦
        (hex_id s.val hs_id hts_val).false
      have hlow_eq : T.toTNorm.lowerIdempotent s.val = t.val := by
        apply le_antisymm
        · rw [TNorm.lowerIdempotent_def]
          refine sSup_le fun p hp ↦ ?_
          by_contra! htp
          exact (hex_id p hp.1 htp).not_ge hp.2
        · exact TNorm.le_lowerIdempotent_of_idempotent ht_id hts_val.le
      have hcomp := (satisfiesConditionS_iff_componentIso_product T).mp hS s.val hs_not_id
        (hlow_eq.symm ▸ ht_pos)
      rw [hlow_eq] at hcomp
      obtain ⟨hab, _, haP, φ, hφ⟩ := TNorm.isComponentIso_iff.mp hcomp
      have hφ0 : φ 0 = ⟨t.val, Set.left_mem_Icc.mpr hab.le⟩ :=
        TNorm.componentOrderIso_zero hab.le φ
      have hs_mem : s.val ∈ Set.Icc t.val (T.toTNorm.upperIdempotent s.val) :=
        ⟨hts_val.le, T.toTNorm.self_le_upperIdempotent s.val⟩
      set u := φ.symm ⟨s.val, hs_mem⟩
      have hφu : (φ u).1 = s.val := congrArg Subtype.val (φ.apply_symm_apply ⟨s.val, hs_mem⟩)
      have hu_pos : 0 < u := by
        have h0 : φ.symm ⟨t.val, Set.left_mem_Icc.mpr hab.le⟩ = 0 :=
          φ.symm_apply_eq.mpr hφ0.symm
        rw [← h0]
        exact φ.symm.lt_iff_lt.mpr (Subtype.coe_lt_coe.mp hts_val)
      have hprod0 : TNorm.product.resid u 0 = 0 := by
        refine le_antisymm ?_ unitInterval.nonneg'
        by_contra! hpos
        have hmul_pos : 0 < TNorm.product (TNorm.product.resid u 0) u := by
          rw [← unitInterval.coe_pos, TNorm.coe_product]
          exact mul_pos (unitInterval.coe_pos.mpr hpos) (unitInterval.coe_pos.mpr hu_pos)
        exact hmul_pos.not_ge (TNorm.isResiduated_product.resid_mul_le u 0)
      have hres_eq : T.toTNorm.resid s.val t.val = t.val := by
        have h := T.resid_componentOrderIso_of_lt
          TNorm.isResiduated_product haP φ hφ hu_pos
        rwa [T.resid_apply, hφu, hφ0, hprod0, hφ0] at h
      rw [hres_eq] at hr_val
      exact (T.toTNorm.le_left r.val s.val).trans_lt hr_val
    · set aM := T.toTNorm.lowerIdempotent t.val
      set aP := T.toTNorm.upperIdempotent t.val
      have haM_lt_t : aM < t.val := T.lowerIdempotent_lt_self ht_id
      have ht_lt_aP : t.val < aP := T.self_lt_upperIdempotent ht_id
      have haP_id : T.toTNorm aP aP = aP := T.idempotent_upperIdempotent t.val
      have hs_le_aP : s.val ≤ aP := by
        by_contra! haPs
        exact (hex_id aP haP_id ht_lt_aP).not_ge haPs.le
      rcases le_or_gt r.val aM with hraM | haMr
      · exact (T.toTNorm.le_left r.val s.val).trans_lt (hraM.trans_lt haM_lt_t)
      · have h_arch_case : ∀ {S : Order.ContinuousTNorm}, S.toTNorm.IsArchimedean →
            T.toTNorm.IsComponentIso aM aP S.toTNorm → T.toTNorm r.val s.val < t.val := by
          intro S hS_arch hcomp
          obtain ⟨hab, _, _, φ, hφ⟩ := TNorm.isComponentIso_iff.mp hcomp
          have ht_mem : t.val ∈ Set.Icc aM aP := ⟨haM_lt_t.le, ht_lt_aP.le⟩
          have hs_mem : s.val ∈ Set.Icc aM aP := ⟨haM_lt_t.le.trans hts_val.le, hs_le_aP⟩
          set v := φ.symm ⟨t.val, ht_mem⟩
          set u := φ.symm ⟨s.val, hs_mem⟩
          have hφv : (φ v).1 = t.val := congrArg Subtype.val (φ.apply_symm_apply ⟨t.val, ht_mem⟩)
          have hφu : (φ u).1 = s.val := congrArg Subtype.val (φ.apply_symm_apply ⟨s.val, hs_mem⟩)
          have hvu : v < u := φ.symm.lt_iff_lt.mpr (Subtype.coe_lt_coe.mp hts_val)
          have hv_pos : 0 < v := by
            have h0 : φ.symm ⟨aM, Set.left_mem_Icc.mpr hab.le⟩ = 0 :=
              φ.symm_apply_eq.mpr (TNorm.componentOrderIso_zero hab.le φ).symm
            rw [← h0]
            exact φ.symm.lt_iff_lt.mpr (Subtype.coe_lt_coe.mp haM_lt_t)
          have hres_φ : T.toTNorm.resid s.val t.val = (φ (S.toTNorm.resid u v)).1 := by
            have h := T.resid_componentOrderIso_of_lt S.isResiduated haP_id φ hφ hvu
            rwa [T.resid_apply, hφu, hφv] at h
          have hr_lt_aP : r.val < aP := hr_val.trans_le (hres_φ ▸ (φ (S.toTNorm.resid u v)).2.2)
          have hr_mem : r.val ∈ Set.Icc aM aP := ⟨haMr.le, hr_lt_aP.le⟩
          set r' := φ.symm ⟨r.val, hr_mem⟩
          have hφr : (φ r').1 = r.val := congrArg Subtype.val (φ.apply_symm_apply ⟨r.val, hr_mem⟩)
          have hr'_lt : r' < S.toTNorm.resid u v := by
            rw [← φ.lt_iff_lt, ← Subtype.coe_lt_coe, hφr, ← hres_φ]
            exact hr_val
          have hSuv : S (S.toTNorm.resid u v) u = v := by
            change S.toTNorm (S.toTNorm.resid u v) u = v
            rw [S.toTNorm.comm, ← S.toTNorm.min_eq_mul_resid S.continuous, min_eq_right hvu.le]
          have hSr'_lt : S r' u < v :=
            (S.lt_mul_of_lt_of_pos hS_arch hr'_lt (hSuv.symm ▸ hv_pos)).trans_eq hSuv
          rw [← hφr, ← hφu, ← hφ, ← hφv]
          exact Subtype.coe_lt_coe.mpr (φ.lt_iff_lt.mpr hSr'_lt)
        rcases T.mostert_shields ht_id with hluk | hprod
        · exact h_arch_case (S := Order.ContinuousTNorm.lukasiewicz)
            TNorm.isArchimedean_lukasiewicz hluk
        · exact h_arch_case (S := Order.ContinuousTNorm.product)
            TNorm.isArchimedean_product hprod

/-- `([0,1], α_L)` is a continuous `[0,1]`-lattice if and only if `T` satisfies Condition `(S)`. -/
theorem isContinuousUnitLattice_alphaL_iff (T : Order.ContinuousTNorm) :
    IsContinuousUnitLattice (alphaL (Order.TNormQuantale T.toTNorm)) ↔ SatisfiesConditionS T := by
  let Q := Order.TNormQuantale T.toTNorm
  rw [isContinuousUnitLattice_iff_isQOrderPreserving_wayBelowUnderlyingDWeight
      (alphaL_isCompleteQLattice (Q := Q)),
    isQOrderPreserving_iff]
  constructor
  · intro hd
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
      have hhalf0 : 0 < halfUnitInterval := by
        rw [← unitInterval.coe_pos, coe_halfUnitInterval]; norm_num
      have hhalf1 : halfUnitInterval < 1 := by
        rw [← unitInterval.coe_lt_one, coe_halfUnitInterval]; norm_num
      have hpt : p < t := by
        have h := φ.lt_iff_lt.mpr hhalf0
        rwa [hφ0, ← Subtype.coe_lt_coe] at h
      let pQ : Q := ⟨p⟩
      let qQ : Q := ⟨q⟩
      let tQ : Q := ⟨t⟩
      have hd_tp := hd tQ pQ
      rw [alphaL_apply, dWeightOrder_apply, weightOrder_apply] at hd_tp
      have hd_at_t : tQ ⇨ᵣ pQ ≤
          wayBelowUnderlyingDWeight (alphaL Q) tQ tQ ⇨ᵣ
            wayBelowUnderlyingDWeight (alphaL Q) pQ tQ :=
        hd_tp.trans (iInf_le _ tQ)
      have hd_tt_ge_q : qQ ≤ wayBelowUnderlyingDWeight (alphaL Q) tQ tQ := by
        by_contra! hlt_q
        have hdt_val_lt : (wayBelowUnderlyingDWeight (alphaL Q) tQ tQ).val < q :=
          Order.TNormQuantale.val_lt_val_iff.mpr hlt_q
        set z_clamped : Set.Icc p q :=
          ⟨max p (wayBelowUnderlyingDWeight (alphaL Q) tQ tQ).val,
            le_max_left _ _, max_le hab.le hdt_val_lt.le⟩
        have hz_lt_q : z_clamped.1 < q := max_lt hab hdt_val_lt
        have hsymm_lt_1 : φ.symm z_clamped < 1 := by
          have h1 : φ.symm ⟨q, Set.right_mem_Icc.mpr hab.le⟩ = 1 :=
            φ.symm_apply_eq.mpr hφ1.symm
          rw [← h1]
          exact φ.symm.lt_iff_lt.mpr (Subtype.coe_lt_coe.mp hz_lt_q)
        obtain ⟨u, hu_low, hu1⟩ := exists_between (max_lt hhalf1 hsymm_lt_1)
        have hhalf_lt_u : halfUnitInterval < u := (le_max_left _ _).trans_lt hu_low
        have hsymm_lt_u : φ.symm z_clamped < u := (le_max_right _ _).trans_lt hu_low
        set v : unitInterval :=
          ⟨(u : ℝ) - 1 / 2,
            by linarith [Subtype.coe_lt_coe.mpr hhalf_lt_u, coe_halfUnitInterval],
            by linarith [u.2.2]⟩
        have hv_lt_half : v < halfUnitInterval := by
          rw [← Subtype.coe_lt_coe, coe_halfUnitInterval]
          dsimp only [v]
          linarith [unitInterval.coe_lt_one.mpr hu1]
        set b : Q := ⟨(φ v).1⟩
        have hb_lt_t : b < tQ := Order.TNormQuantale.val_lt_val_iff.mp
          (Subtype.coe_lt_coe.mpr (φ.lt_iff_lt.mpr hv_lt_half))
        have hwb_b : Order.WayBelow (⟨b⟩ : UnderlyingOrder (alphaL Q)) ⟨tQ⟩ :=
          (wayBelow_underlyingAlphaL_iff T ⟨b⟩ tQ).mpr (Or.inr hb_lt_t)
        have hluk_uv : TNorm.lukasiewicz u halfUnitInterval = v := by
          apply Subtype.ext
          rw [TNorm.coe_lukasiewicz, coe_halfUnitInterval]; dsimp only [v]
          have hu_gt : (1 : ℝ) / 2 < u := by
            have h := Subtype.coe_lt_coe.mpr hhalf_lt_u; rwa [coe_halfUnitInterval] at h
          exact (max_eq_right (by linarith)).trans (by ring)
        have hmul_ub : (⟨(φ u).1⟩ : Q) * tQ ≤ b := by
          apply Order.TNormQuantale.val_le_val_iff.mp
          change T.toTNorm (φ u).1 (φ halfUnitInterval).1 ≤ (φ v).1; rw [← hφ, hluk_uv]
        have hu_le_res : (⟨(φ u).1⟩ : Q) ≤ alphaL Q tQ b := by
          rw [alphaL_apply]; exact mul_le_iff_le_rightMulResiduation.mp (by rwa [mul_comm])
        have hu_le_d : (⟨(φ u).1⟩ : Q) ≤ wayBelowUnderlyingDWeight (alphaL Q) tQ tQ := by
          rw [wayBelowUnderlyingDWeight_apply]
          exact hu_le_res.trans (le_iSup₂ (f := fun (y : UnderlyingOrder (alphaL Q))
            (_ : Order.WayBelow y ⟨tQ⟩) ↦ alphaL Q tQ y.val) ⟨b⟩ hwb_b)
        have hlt_φu : z_clamped.1 < (φ u).1 := by
          have h := Subtype.coe_lt_coe.mpr (φ.lt_iff_lt.mpr hsymm_lt_u)
          rwa [φ.apply_symm_apply] at h
        exact ((le_max_right p _).trans_lt hlt_φu).not_ge
          (Order.TNormQuantale.val_le_val_iff.mpr hu_le_d)
      have hd_pt_le_p : wayBelowUnderlyingDWeight (alphaL Q) pQ tQ ≤ pQ := by
        rw [wayBelowUnderlyingDWeight_apply]
        refine iSup₂_le fun y hy ↦ ?_
        have hyp : y.val < pQ := by
          rcases (wayBelow_underlyingAlphaL_iff T y pQ).mp hy with hy0 | hlt
          · rw [hy0]
            exact Order.TNormQuantale.val_lt_val_iff.mp (by rwa [Order.TNormQuantale.val_bot])
          · exact hlt
        rw [alphaL_apply, resid_eq_of_lt_idempotent_le ((quantale_mul_self_eq_iff pQ).mpr hp_id)
          hyp (Order.TNormQuantale.val_le_val_iff.mp hpt.le)]
        exact hyp.le
      have hrhs_le_p :
          wayBelowUnderlyingDWeight (alphaL Q) tQ tQ ⇨ᵣ
            wayBelowUnderlyingDWeight (alphaL Q) pQ tQ ≤ pQ := by
        have hmono :
            wayBelowUnderlyingDWeight (alphaL Q) tQ tQ ⇨ᵣ
              wayBelowUnderlyingDWeight (alphaL Q) pQ tQ ≤ qQ ⇨ᵣ pQ :=
          mul_le_iff_le_rightMulResiduation.mp <|
            ((mul_le_mul' hd_tt_ge_q le_rfl).trans (mul_resid_le _ _)).trans hd_pt_le_p
        exact hmono.trans_eq (resid_eq_of_lt_idempotent_le
          ((quantale_mul_self_eq_iff qQ).mpr hq_id)
          (Order.TNormQuantale.val_lt_val_iff.mp hab) le_rfl)
      have hluk_half : TNorm.lukasiewicz halfUnitInterval halfUnitInterval = 0 := by
        apply Subtype.ext; rw [TNorm.coe_lukasiewicz, coe_halfUnitInterval, Set.Icc.coe_zero]
        norm_num
      have ht_le_res : tQ ≤ tQ ⇨ᵣ pQ := by
        refine mul_le_iff_le_rightMulResiduation.mp (Order.TNormQuantale.val_le_val_iff.mp ?_)
        have h := hφ halfUnitInterval halfUnitInterval; rw [hluk_half, hφ0] at h
        exact h.symm.le
      exact hpt.not_ge
        (Order.TNormQuantale.val_le_val_iff.mpr ((ht_le_res.trans hd_at_t).trans hrhs_le_p))
    · exact hprod
  · intro hS s t
    rw [alphaL_apply, dWeightOrder_apply, weightOrder_apply]
    refine le_iInf fun x ↦ ?_
    have hwb_le {y : UnderlyingOrder (alphaL Q)} (hy : Order.WayBelow y ⟨s⟩) : y.val ≤ s :=
      ((wayBelow_underlyingAlphaL_iff T y s).mp hy).elim (fun h0 ↦ h0 ▸ bot_le) le_of_lt
    rcases le_or_gt s t with hst | hts
    · have hst_u : (⟨s⟩ : UnderlyingOrder (alphaL Q)) ≤ ⟨t⟩ := by
        rw [UnderlyingOrder.le_iff, alphaL_apply, one_le_rightMulResiduation_iff]; exact hst
      have hmono : wayBelowUnderlyingDWeight (alphaL Q) s x ≤
          wayBelowUnderlyingDWeight (alphaL Q) t x := by
        rw [wayBelowUnderlyingDWeight_apply, wayBelowUnderlyingDWeight_apply]
        exact iSup₂_le fun y hy ↦ le_iSup₂_of_le y (hy.mono le_rfl hst_u) le_rfl
      exact (le_top.trans_eq tnormQuantale_one_eq_top.symm).trans
        (one_le_rightMulResiduation_iff.mpr hmono)
    · by_cases ht0 : t = ⊥
      · subst ht0
        have hd_bot : x ⇨ᵣ ⊥ ≤ wayBelowUnderlyingDWeight (alphaL Q) ⊥ x := by
          rw [wayBelowUnderlyingDWeight_apply]
          exact le_iSup₂_of_le ⟨⊥⟩ ((wayBelow_underlyingAlphaL_iff T ⟨⊥⟩ ⊥).mpr (Or.inl rfl))
            (by simp [alphaL_apply])
        rw [wayBelowUnderlyingDWeight_apply, iSup_rightMulResiduation]
        refine le_iInf fun y ↦ ?_; rw [iSup_rightMulResiduation]
        refine le_iInf fun hy ↦ mul_le_iff_le_rightMulResiduation.mp ?_
        have hxys : x ⇨ᵣ y.val ≤ x ⇨ᵣ s :=
          mul_le_iff_le_rightMulResiduation.mp ((mul_resid_le x y.val).trans (hwb_le hy))
        rw [alphaL_apply, mul_comm]
        exact ((mul_le_mul' le_rfl hxys).trans (rightMulResiduation_trans x s ⊥)).trans hd_bot
      · rw [← quantale_biSup_Iio_eq (s ⇨ᵣ t)]
        refine iSup₂_le fun r (hr : r < s ⇨ᵣ t) ↦ ?_
        set b := r * s
        have hb_lt_t : b < t :=
          mul_lt_of_lt_resid_of_satisfiesConditionS hS (bot_lt_iff_ne_bot.mpr ht0) hts hr
        have hxb_le : x ⇨ᵣ b ≤ wayBelowUnderlyingDWeight (alphaL Q) t x := by
          rw [wayBelowUnderlyingDWeight_apply]
          exact le_iSup₂_of_le ⟨b⟩ ((wayBelow_underlyingAlphaL_iff T ⟨b⟩ t).mpr (Or.inr hb_lt_t))
            (by simp [alphaL_apply])
        rw [wayBelowUnderlyingDWeight_apply, iSup_rightMulResiduation]
        refine le_iInf fun y ↦ ?_; rw [iSup_rightMulResiduation]
        refine le_iInf fun hy ↦ mul_le_iff_le_rightMulResiduation.mp ?_
        rw [alphaL_apply]
        refine (mul_le_iff_le_rightMulResiduation.mp ?_).trans hxb_le
        calc x * ((x ⇨ᵣ y.val) * r) = (x * (x ⇨ᵣ y.val)) * r := (mul_assoc _ _ _).symm
          _ ≤ s * r := mul_le_mul' ((mul_resid_le x y.val).trans (hwb_le hy)) le_rfl
          _ = b := mul_comm s r

end ContinuityOfAlphaL

/-! ### A `[0,1]`-domain whose underlying order is not a domain -/

section DomainCounterexample

/-- Carrier `[0, 1] ∪ {∞}` of the `[0, 1]`-domain counterexample, represented as
`Option (Order.TNormQuantale T.toTNorm)` (`none` = `∞`, `some x` = `x ∈ [0, 1]`). -/
abbrev WithInfinityUnit (T : Order.ContinuousTNorm) : Type :=
  Option (Order.TNormQuantale T.toTNorm)

/-- The `[0, 1]`-order on `WithInfinityUnit T` with `(some x, some y) ↦ x ⇨ᵣ y`,
`(none, none) ↦ 1`, `(some _, none) ↦ ⊥`, and `(none, some y) ↦ y`. -/
noncomputable def qDomainCounterexampleOrder (T : Order.ContinuousTNorm) :
    QOrder (Order.TNormQuantale T.toTNorm) (WithInfinityUnit T) where
  hom
    | some x, some y => x ⇨ᵣ y
    | none, none => 1
    | some _, none => ⊥
    | none, some y => y
  refl_ge_one'
    | some x => rightMulResiduation_self_ge_one x
    | none => le_rfl
  trans_mul_le'
    | some x, some y, some z => rightMulResiduation_trans x y z
    | some _, some _, none => by simp
    | some _, none, some _ => by simp
    | some _, none, none => by simp
    | none, some y, some z => (mul_comm _ _).trans_le (mul_resid_le y z)
    | none, some _, none => by simp
    | none, none, some z => by rw [mul_one]
    | none, none, none => by rw [mul_one]

theorem qDomainCounterexampleOrder_def (T : Order.ContinuousTNorm)
    (a b : WithInfinityUnit T) :
    qDomainCounterexampleOrder T a b =
      match a, b with
      | some x, some y => x ⇨ᵣ y
      | none, none => 1
      | some _, none => ⊥
      | none, some y => y := by rfl

@[simp, grind =] theorem qDomainCounterexampleOrder_apply_some_some (T : Order.ContinuousTNorm)
    (x y : Order.TNormQuantale T.toTNorm) :
    qDomainCounterexampleOrder T (some x) (some y) = x ⇨ᵣ y := by rfl

@[simp, grind =] theorem qDomainCounterexampleOrder_apply_none_none (T : Order.ContinuousTNorm) :
    qDomainCounterexampleOrder T none none = 1 := by rfl

@[simp, grind =] theorem qDomainCounterexampleOrder_apply_some_none (T : Order.ContinuousTNorm)
    (x : Order.TNormQuantale T.toTNorm) :
    qDomainCounterexampleOrder T (some x) none = ⊥ := by rfl

@[simp, grind =] theorem qDomainCounterexampleOrder_apply_none_some (T : Order.ContinuousTNorm)
    (y : Order.TNormQuantale T.toTNorm) :
    qDomainCounterexampleOrder T none (some y) = y := by rfl

/-- `qDomainCounterexampleOrder T` is separated for every continuous t-norm `T`. -/
theorem qDomainCounterexampleOrder_isSeparated (T : Order.ContinuousTNorm) :
    (qDomainCounterexampleOrder T).IsSeparated := by
  rw [QOrder.isSeparated_iff]
  rintro (_ | x) (_ | y) h₁ h₂
  · rfl
  · rw [qDomainCounterexampleOrder_apply_some_none] at h₂
    exact absurd h₂ (quantale_one_not_le_bot T)
  · rw [qDomainCounterexampleOrder_apply_some_none] at h₁
    exact absurd h₁ (quantale_one_not_le_bot T)
  · rw [qDomainCounterexampleOrder_apply_some_some] at h₁ h₂
    exact congrArg Option.some
      (le_antisymm (one_le_rightMulResiduation_iff.mp h₁) (one_le_rightMulResiduation_iff.mp h₂))

private theorem qDomainCounterexample_some_isQOrderPreserving (T : Order.ContinuousTNorm) :
    IsQOrderPreserving (alphaL (Order.TNormQuantale T.toTNorm))
      (qDomainCounterexampleOrder T) Option.some :=
  isQOrderPreserving_iff.mpr fun _ _ ↦ by simp [alphaL_apply]

private theorem alphaL_weight_mul_sup_eq_apply_one {T : Order.ContinuousTNorm}
    (ψ : Weight (alphaL (Order.TNormQuantale T.toTNorm))) :
    (⨆ w : Order.TNormQuantale T.toTNorm, ψ w * w) = ψ 1 := by
  refine le_antisymm (iSup_le fun w ↦ ?_)
    ((mul_one (ψ 1)).symm.trans_le (le_iSup (fun w ↦ ψ w * w) 1))
  calc ψ w * w = ψ w * (1 ⇨ᵣ w) := by rw [one_rightMulResiduation]
    _ = ψ w * alphaL (Order.TNormQuantale T.toTNorm) 1 w := by rw [alphaL_apply]
    _ ≤ ψ 1 := isWeight_iff.mp ψ.isWeight 1 w

private theorem alphaL_weight_mul_hom_sup_eq {T : Order.ContinuousTNorm}
    (ψ : Weight (alphaL (Order.TNormQuantale T.toTNorm))) (u : Order.TNormQuantale T.toTNorm) :
    (⨆ v : Order.TNormQuantale T.toTNorm,
      ψ v * qDomainCounterexampleOrder T (some u) (some v)) = ψ u := by
  refine le_antisymm (iSup_le fun v ↦ ?_) ?_
  · rw [qDomainCounterexampleOrder_apply_some_some, ← alphaL_apply]
    exact isWeight_iff.mp ψ.isWeight u v
  · calc ψ u = ψ u * 1 := (mul_one _).symm
      _ ≤ ψ u * (u ⇨ᵣ u) := mul_le_mul' le_rfl (rightMulResiduation_self_ge_one u)
      _ ≤ ⨆ v, ψ v * qDomainCounterexampleOrder T (some u) (some v) :=
          le_iSup (fun v ↦ ψ v * qDomainCounterexampleOrder T (some u) (some v)) u

private theorem qDomainCounterexample_forwardCauchy_dichotomy (T : Order.ContinuousTNorm)
    (φ : ForwardCauchyWeight (qDomainCounterexampleOrder T)) :
    φ = yonedaDWeight (qDomainCounterexampleOrder T) none ∨
      ∃ ψ : ForwardCauchyWeight (alphaL (Order.TNormQuantale T.toTNorm)),
        φ = dWeightMap Option.some (qDomainCounterexample_some_isQOrderPreserving T) ψ := by
  let Q := Order.TNormQuantale T.toTNorm
  let α := qDomainCounterexampleOrder T
  obtain ⟨Idx, hPre, hNe, hDir, k, hk_fc, hφ_eq⟩ :=
    (isForwardCauchyWeight_def α φ.toWeight) ▸ φ.isForwardCauchy
  let _ := hPre; let _ := hNe; let _ := hDir
  have hsup_top :
      (⨆ i : Idx, ⨅ (j : Idx) (_ : i ≤ j) (l : Idx) (_ : j ≤ l), α (k j) (k l)) = ⊤ :=
    (isForwardCauchyNet_def α k) ▸ hk_fc
  by_cases hall_none : ∀ i : Idx, ∃ l : Idx, i ≤ l ∧ k l = none
  · left
    have hbot_lt_top : (⊥ : Q) < ⊤ := tnormQuantale_one_eq_top ▸ quantale_bot_lt_one T
    have hex_gt_bot :
        ∃ i₁ : Idx, (⊥ : Q) < ⨅ (j : Idx) (_ : i₁ ≤ j) (l : Idx) (_ : j ≤ l), α (k j) (k l) := by
      by_contra! hle
      exact hbot_lt_top.not_ge (hsup_top ▸ iSup_le fun i ↦ hle i)
    obtain ⟨i₁, hi₁⟩ := hex_gt_bot
    have hk_tail_none : ∀ j : Idx, i₁ ≤ j → k j = none := fun j hij ↦ by
      cases hkj : k j with
      | none => rfl
      | some _ =>
        obtain ⟨l, hjl, hkl⟩ := hall_none j
        have hterm := (iInf₂_le (f := fun (j' : Idx) (_ : i₁ ≤ j') ↦
          ⨅ (l' : Idx) (_ : j' ≤ l'), α (k j') (k l')) j hij).trans (iInf₂_le l hjl)
        rw [hkj, hkl, qDomainCounterexampleOrder_apply_some_none] at hterm
        exact absurd hterm hi₁.not_ge
    apply ForwardCauchyWeight.ext; apply Weight.ext; funext z
    rw [yonedaDWeight_toWeight, hφ_eq, forwardCauchyWeightOfNet_apply, yonedaWeight_apply]
    cases z with
    | none =>
      rw [qDomainCounterexampleOrder_apply_none_none]
      refine le_antisymm (le_top.trans_eq tnormQuantale_one_eq_top.symm) ?_
      refine (le_iSup (fun i : Idx ↦ ⨅ (j : Idx) (_ : i ≤ j), α none (k j)) i₁).trans'
        (le_iInf₂ fun j hij ↦ ?_)
      rw [hk_tail_none j hij, qDomainCounterexampleOrder_apply_none_none]
    | some _ =>
      rw [qDomainCounterexampleOrder_apply_some_none]
      refine le_antisymm (iSup_le fun i ↦ ?_) bot_le
      obtain ⟨m, him, hi₁m⟩ := directed_of (· ≤ ·) i i₁
      refine (iInf₂_le m him).trans ?_
      rw [hk_tail_none m hi₁m, qDomainCounterexampleOrder_apply_some_none]
  · right
    push Not at hall_none
    obtain ⟨i₀, hi₀⟩ := hall_none
    let J := {j : Idx // i₀ ≤ j}
    have hJ_dir : IsDirected J (· ≤ ·) := ⟨fun a b ↦ by
      obtain ⟨m, ham, hbm⟩ := directed_of (· ≤ ·) a.1 b.1
      exact ⟨⟨m, a.2.trans ham⟩, ham, hbm⟩⟩
    let u : J → Q := fun j ↦ (k j.1).get (Option.isSome_iff_ne_none.mpr (hi₀ j.1 j.2))
    have hku : ∀ j : J, k j.1 = some (u j) := fun j ↦ (Option.some_get _).symm
    have hu_fc : IsForwardCauchyNet (alphaL Q) u := by
      rw [isForwardCauchyNet_def]
      refine le_antisymm le_top (hsup_top.symm.trans_le (iSup_le fun i ↦ ?_))
      obtain ⟨m, him, hi₀m⟩ := directed_of (· ≤ ·) i i₀
      refine (le_iSup (fun j₀ : J ↦
        ⨅ (j : J) (_ : j₀ ≤ j) (l : J) (_ : j ≤ l), alphaL Q (u j) (u l)) ⟨m, hi₀m⟩).trans'
        (le_iInf₂ fun j hmj ↦ le_iInf₂ fun l hjl ↦ ?_)
      have h_le :
          (⨅ (j' : Idx) (_ : i ≤ j') (l' : Idx) (_ : j' ≤ l'), α (k j') (k l')) ≤
            α (k j.1) (k l.1) :=
        (iInf₂_le j.1 (him.trans hmj)).trans (iInf₂_le l.1 hjl)
      rwa [hku j, hku l, qDomainCounterexampleOrder_apply_some_some, ← alphaL_apply] at h_le
    have hψ_fc : IsForwardCauchyWeight (alphaL Q) (forwardCauchyWeightOfNet (alphaL Q) u) := by
      rw [isForwardCauchyWeight_def]
      exact ⟨J, inferInstance, ⟨⟨i₀, le_rfl⟩⟩, hJ_dir, u, hu_fc, rfl⟩
    let ψ : ForwardCauchyWeight (alphaL Q) := ⟨forwardCauchyWeightOfNet (alphaL Q) u, hψ_fc⟩
    refine ⟨ψ, ?_⟩
    have hφ_some_eq : ∀ x : Q, φ (some x) = ψ x := fun x ↦ by
      change φ.toWeight (some x) = forwardCauchyWeightOfNet (alphaL Q) u x
      rw [hφ_eq, forwardCauchyWeightOfNet_apply, forwardCauchyWeightOfNet_apply]
      apply le_antisymm
      · refine iSup_le fun i ↦ ?_
        obtain ⟨m, him, hi₀m⟩ := directed_of (· ≤ ·) i i₀
        refine (le_iSup (fun j₀ : J ↦ ⨅ (j : J) (_ : j₀ ≤ j), alphaL Q x (u j))
          ⟨m, hi₀m⟩).trans' (le_iInf₂ fun j hmj ↦ ?_)
        have h_le : (⨅ (j' : Idx) (_ : i ≤ j'), α (some x) (k j')) ≤ α (some x) (k j.1) :=
          iInf₂_le j.1 (him.trans hmj)
        rwa [hku j, qDomainCounterexampleOrder_apply_some_some, ← alphaL_apply] at h_le
      · refine iSup_le fun j₀ ↦ (le_iSup (fun i : Idx ↦ ⨅ (j : Idx) (_ : i ≤ j),
          α (some x) (k j)) j₀.1).trans' (le_iInf₂ fun j hj ↦ ?_)
        let j' : J := ⟨j, j₀.2.trans hj⟩
        have h_le : (⨅ (l : J) (_ : j₀ ≤ l), alphaL Q x (u l)) ≤ alphaL Q x (u j') :=
          iInf₂_le j' hj
        rwa [alphaL_apply, ← qDomainCounterexampleOrder_apply_some_some, ← hku j'] at h_le
    have hφ_none_eq : φ none = φ (some 1) := by
      rw [show φ none = φ.toWeight none from rfl, show φ (some 1) = φ.toWeight (some 1) from rfl,
        hφ_eq, forwardCauchyWeightOfNet_apply, forwardCauchyWeightOfNet_apply]
      have h_eq_tail : ∀ j : Idx, i₀ ≤ j → α none (k j) = α (some 1) (k j) := fun j hj ↦ by
        let j' : J := ⟨j, hj⟩
        change α none (k j'.1) = α (some 1) (k j'.1)
        rw [hku j', qDomainCounterexampleOrder_apply_none_some,
          qDomainCounterexampleOrder_apply_some_some, one_rightMulResiduation]
      apply le_antisymm <;> refine iSup_le fun i ↦ ?_
      · obtain ⟨m, him, hi₀m⟩ := directed_of (· ≤ ·) i i₀
        refine (le_iSup (fun i' : Idx ↦ ⨅ (j : Idx) (_ : i' ≤ j), α (some 1) (k j)) m).trans'
          (le_iInf₂ fun j hmj ↦ ?_)
        rw [← h_eq_tail j (hi₀m.trans hmj)]; exact iInf₂_le j (him.trans hmj)
      · obtain ⟨m, him, hi₀m⟩ := directed_of (· ≤ ·) i i₀
        refine (le_iSup (fun i' : Idx ↦ ⨅ (j : Idx) (_ : i' ≤ j), α none (k j)) m).trans'
          (le_iInf₂ fun j hmj ↦ ?_)
        rw [h_eq_tail j (hi₀m.trans hmj)]; exact iInf₂_le j (him.trans hmj)
    apply ForwardCauchyWeight.ext; apply Weight.ext; funext z
    change φ z = dWeightMap Option.some (qDomainCounterexample_some_isQOrderPreserving T) ψ z
    cases z with
    | some x => rw [hφ_some_eq x, dWeightMap_apply, alphaL_weight_mul_hom_sup_eq ψ.toWeight x]
    | none =>
      rw [hφ_none_eq, hφ_some_eq 1, dWeightMap_apply]
      simpa only [α, qDomainCounterexampleOrder_apply_none_some] using
        (alphaL_weight_mul_sup_eq_apply_one ψ.toWeight).symm

private theorem weightOrder_pullback_yoneda_none {T : Order.ContinuousTNorm}
    (μ : ForwardCauchyWeight (alphaL (Order.TNormQuantale T.toTNorm))) :
    weightOrder (alphaL (Order.TNormQuantale T.toTNorm)) μ.toWeight
      (weightPullback Option.some (qDomainCounterexample_some_isQOrderPreserving T)
        (yonedaWeight (qDomainCounterexampleOrder T) none)) = ⊥ := by
  rw [weightOrder_apply]
  have hcongr :
      (⨅ w, μ.toWeight.toFun w ⇨ᵣ (weightPullback Option.some
        (qDomainCounterexample_some_isQOrderPreserving T)
        (yonedaWeight (qDomainCounterexampleOrder T) none)).toFun w) =
      ⨅ w, μ.toWeight.toFun w ⇨ᵣ ⊥ := iInf_congr fun w ↦ by
    rw [weightPullback_apply, yonedaWeight_apply, qDomainCounterexampleOrder_apply_some_none]
  rw [hcongr, ← iSup_rightMulResiduation, isInhabitedWeight_iff.mp μ.isInhabited,
    one_rightMulResiduation]

private theorem isWeightedSup_qDomainCounterexample_dWeightMap_some (T : Order.ContinuousTNorm)
    (ψ : ForwardCauchyWeight (alphaL (Order.TNormQuantale T.toTNorm))) :
    IsWeightedSup (qDomainCounterexampleOrder T)
      (dWeightMap Option.some (qDomainCounterexample_some_isQOrderPreserving T) ψ).toWeight
      (some (ψ 1)) := by
  let Q := Order.TNormQuantale T.toTNorm
  let hsome := qDomainCounterexample_some_isQOrderPreserving T
  rw [isWeightedSup_iff]; intro z
  rw [dWeightMap_toWeight, isQAdjunction_iff_eq.mp (weightMap_weightPullback_isQAdjunction _ hsome)]
  cases z with
  | none =>
    rw [qDomainCounterexampleOrder_apply_some_none]
    exact (weightOrder_pullback_yoneda_none ψ).symm
  | some y =>
    rw [qDomainCounterexampleOrder_apply_some_some, weightOrder_apply]
    have hcongr :
        (⨅ w : Q, ψ.toWeight.toFun w ⇨ᵣ (weightPullback Option.some hsome
          (yonedaWeight (qDomainCounterexampleOrder T) (some y))).toFun w) =
        ⨅ w : Q, (ψ w * w) ⇨ᵣ y := iInf_congr fun w ↦ by
      rw [weightPullback_apply, yonedaWeight_apply, qDomainCounterexampleOrder_apply_some_some,
        mul_rightMulResiduation]
    rw [hcongr, ← iSup_rightMulResiduation, alphaL_weight_mul_sup_eq_apply_one ψ.toWeight]

/-- `qDomainCounterexampleOrder T` is `D`-cocomplete for every continuous t-norm `T`. -/
theorem qDomainCounterexampleOrder_isDCocomplete (T : Order.ContinuousTNorm) :
    IsDCocomplete (qDomainCounterexampleOrder T) := by
  rw [isDCocomplete_def]; intro φ
  rcases qDomainCounterexample_forwardCauchy_dichotomy T φ with rfl | ⟨ψ, rfl⟩
  · exact ⟨none, by rw [yonedaDWeight_toWeight]; exact isWeightedSup_yonedaWeight _ none⟩
  · exact ⟨some (ψ 1), isWeightedSup_qDomainCounterexample_dWeightMap_some T ψ⟩

/-- When `T` satisfies Condition `(S)`, `qDomainCounterexampleOrder T` on `[0, 1] ∪ {∞}` is a
`[0, 1]`-domain. -/
theorem qDomainCounterexampleOrder_isUnitDomain {T : Order.ContinuousTNorm}
    (hS : SatisfiesConditionS T) : IsUnitDomain (qDomainCounterexampleOrder T) := by
  let Q := Order.TNormQuantale T.toTNorm
  let α := qDomainCounterexampleOrder T
  have hsep := qDomainCounterexampleOrder_isSeparated T
  have hdc := qDomainCounterexampleOrder_isDCocomplete T
  have hdom_L : IsUnitDomain (alphaL Q) :=
    ((isContinuousUnitLattice_alphaL_iff T).mpr hS).isUnitDomain
  let hsome := qDomainCounterexample_some_isQOrderPreserving T
  let d : WithInfinityUnit T → ForwardCauchyWeight α
    | none => yonedaDWeight α none
    | some x => dWeightMap Option.some hsome (unitDomainDWeight hdom_L x)
  rw [isUnitDomain_def]
  refine ⟨hsep, hdc, d, isQAdjunction_iff_eq.mpr fun w φ ↦ ?_⟩
  rcases qDomainCounterexample_forwardCauchy_dichotomy T φ with rfl | ⟨ψ, rfl⟩
  · rw [dSup_yonedaDWeight hsep hdc none]
    cases w with
    | none =>
      simp only [d, dWeightOrder_apply, yonedaDWeight_toWeight]
      exact weightOrder_yonedaWeight_yonedaWeight α none none
    | some x =>
      simp only [d, dWeightOrder_apply, dWeightMap_toWeight, yonedaDWeight_toWeight,
        qDomainCounterexampleOrder_apply_some_none]
      rw [isQAdjunction_iff_eq.mp (weightMap_weightPullback_isQAdjunction _ hsome)]
      exact weightOrder_pullback_yoneda_none (unitDomainDWeight hdom_L x)
  · have hdSup_φ : dSup α hdc (dWeightMap Option.some hsome ψ) = some (ψ 1) :=
      ((isWeightedSup_qDomainCounterexample_dWeightMap_some T ψ).eq_dSup hsep hdc).symm
    have hdSup_ψ : dSup (alphaL Q) hdom_L.isDCocomplete ψ = ψ 1 := by
      have hsup_ψ : IsWeightedSup (alphaL Q) ψ.toWeight (ψ 1) := by
        rw [← alphaL_weight_mul_sup_eq_apply_one ψ.toWeight]
        simpa only [weightMap_id, id_eq] using
          isWeightedSup_alphaL_weightMap (IsQOrderPreserving.id (alphaL Q)) ψ.toWeight
      exact (hsup_ψ.eq_dSup (alphaL_isSeparated Q) hdom_L.isDCocomplete).symm
    rw [hdSup_φ]
    cases w with
    | none =>
      simp only [d, dWeightOrder_apply, yonedaDWeight_toWeight, dWeightMap_toWeight,
        qDomainCounterexampleOrder_apply_none_some]
      rw [weightOrder_yonedaWeight α none, weightMap_apply]
      simpa only [α, qDomainCounterexampleOrder_apply_none_some] using
        alphaL_weight_mul_sup_eq_apply_one ψ.toWeight
    | some x =>
      have hpull_eq :
          weightPullback Option.some hsome (dWeightMap Option.some hsome ψ).toWeight =
            ψ.toWeight := by
        apply Weight.ext; funext u
        rw [weightPullback_apply, dWeightMap_toWeight, weightMap_apply,
          alphaL_weight_mul_hom_sup_eq ψ.toWeight u]
      have hadj_L := isQAdjunction_iff_eq.mp (unitDomainDWeight_isQAdjunction hdom_L) x ψ
      rw [hdSup_ψ, alphaL_apply] at hadj_L
      simp only [d, dWeightOrder_apply, dWeightMap_toWeight,
        qDomainCounterexampleOrder_apply_some_some]
      rw [isQAdjunction_iff_eq.mp (weightMap_weightPullback_isQAdjunction _ hsome),
        ← dWeightMap_toWeight, hpull_eq, ← dWeightOrder_apply, hadj_L]

/-- For every continuous t-norm `T`, the underlying poset of `qDomainCounterexampleOrder T` is not
a continuous preorder (domain): `∞` (`none`) admits no way-below element. -/
theorem not_isContinuousPreorder_underlyingOrder_qDomainCounterexampleOrder
    (T : Order.ContinuousTNorm) :
    ¬ Order.IsContinuousPreorder (UnderlyingOrder (qDomainCounterexampleOrder T)) := by
  let Q := Order.TNormQuantale T.toTNorm
  let α := qDomainCounterexampleOrder T
  intro hcont
  obtain ⟨hne_wb, -, -⟩ := Order.isContinuousPreorder_iff.mp hcont
  obtain ⟨w₀, hw₀⟩ := hne_wb ⟨none⟩
  have hw₀_le_none : w₀ ≤ ⟨none⟩ := by
    obtain ⟨b, hb, hwb⟩ := Order.wayBelow_iff.mp hw₀ ⟨none⟩ (Set.singleton_nonempty _)
      (fun u hu v hv ↦ ⟨⟨none⟩, Set.mem_singleton _,
        by rw [Set.mem_singleton_iff.mp hu], by rw [Set.mem_singleton_iff.mp hv]⟩)
      isLUB_singleton le_rfl
    rwa [Set.mem_singleton_iff.mp hb] at hwb
  have hw₀_eq : w₀ = ⟨none⟩ := by
    rcases w₀ with ⟨_ | x⟩
    · rfl
    · rw [UnderlyingOrder.le_iff, qDomainCounterexampleOrder_apply_some_none] at hw₀_le_none
      exact absurd hw₀_le_none (quantale_one_not_le_bot T)
  rw [hw₀_eq] at hw₀
  let D : Set (UnderlyingOrder α) := {u | ∃ d : Q, d < 1 ∧ u = ⟨some d⟩}
  have hne : D.Nonempty := ⟨⟨some ⊥⟩, ⊥, quantale_bot_lt_one T, rfl⟩
  have hdir : DirectedOn (· ≤ ·) D := by
    rintro _ ⟨d₁, hd₁, rfl⟩ _ ⟨d₂, hd₂, rfl⟩
    refine ⟨⟨some (d₁ ⊔ d₂)⟩, ⟨d₁ ⊔ d₂, sup_lt_iff.mpr ⟨hd₁, hd₂⟩, rfl⟩, ?_, ?_⟩
    · dsimp only
      rw [UnderlyingOrder.le_iff, qDomainCounterexampleOrder_apply_some_some,
        one_le_rightMulResiduation_iff]
      exact le_sup_left
    · dsimp only
      rw [UnderlyingOrder.le_iff, qDomainCounterexampleOrder_apply_some_some,
        one_le_rightMulResiduation_iff]
      exact le_sup_right
  have hlub : IsLUB D ⟨some 1⟩ := by
    refine ⟨?_, fun z hz ↦ ?_⟩
    · rintro _ ⟨d, hd, rfl⟩
      rw [UnderlyingOrder.le_iff, qDomainCounterexampleOrder_apply_some_some,
        one_le_rightMulResiduation_iff]
      exact hd.le
    · rcases z with ⟨_ | y⟩
      · have h := hz ⟨⊥, quantale_bot_lt_one T, rfl⟩
        rw [UnderlyingOrder.le_iff, qDomainCounterexampleOrder_apply_some_none] at h
        exact absurd h (quantale_one_not_le_bot T)
      · rw [UnderlyingOrder.le_iff, qDomainCounterexampleOrder_apply_some_some,
          one_le_rightMulResiduation_iff, ← quantale_biSup_Iio_eq 1]
        refine iSup₂_le fun q hq ↦ ?_
        have h := hz ⟨q, hq, rfl⟩
        rwa [UnderlyingOrder.le_iff, qDomainCounterexampleOrder_apply_some_some,
          one_le_rightMulResiduation_iff] at h
  have hnone_le_1 : (⟨none⟩ : UnderlyingOrder α) ≤ ⟨some 1⟩ := by
    rw [UnderlyingOrder.le_iff, qDomainCounterexampleOrder_apply_none_some]
  obtain ⟨_, ⟨d, hd_lt, rfl⟩, hle_d⟩ := Order.wayBelow_iff.mp hw₀ ⟨some 1⟩ hne hdir hlub hnone_le_1
  rw [UnderlyingOrder.le_iff, qDomainCounterexampleOrder_apply_none_some] at hle_d
  exact hd_lt.not_ge hle_d

end DomainCounterexample

/-! ### Algebraicity of `([0,1], α_L)` and `([0,1], α_R)` -/

section AlgebraicityCharacterization

private theorem continuousAt_quantale_resid_of_satisfiesConditionS {T : Order.ContinuousTNorm}
    (hS : SatisfiesConditionS T) {x y : Order.TNormQuantale T.toTNorm} (hne : x ≠ y) :
    ContinuousAt
      (fun q : Order.TNormQuantale T.toTNorm × Order.TNormQuantale T.toTNorm ↦ q.1 ⇨ᵣ q.2)
      (x, y) := by
  let Q := Order.TNormQuantale T.toTNorm
  have hval_ne : x.val ≠ y.val := fun h ↦ hne (Order.TNormQuantale.ext h)
  let e := Order.TNormQuantale.homeomorphUnitInterval T.toTNorm
  have hcont_I : ContinuousAt (fun p : unitInterval × unitInterval ↦ T.toTNorm.resid p.1 p.2)
      (e x, e y) := by
    rw [Order.TNormQuantale.homeomorphUnitInterval_apply,
      Order.TNormQuantale.homeomorphUnitInterval_apply]
    exact TNorm.hasOffDiagContinuousResid_iff.mp (satisfiesConditionS_iff.mp hS) x.val y.val hval_ne
  have hmap : (fun q : Q × Q ↦ q.1 ⇨ᵣ q.2) =
      (e.symm ∘ (fun p : unitInterval × unitInterval ↦ T.toTNorm.resid p.1 p.2) ∘
        fun q : Q × Q ↦ (e q.1, e q.2)) := by
    ext ⟨u, v⟩; dsimp only [Function.comp_apply]
    rw [Order.TNormQuantale.homeomorphUnitInterval_symm_apply,
      Order.TNormQuantale.homeomorphUnitInterval_apply,
      Order.TNormQuantale.homeomorphUnitInterval_apply,
      Order.TNormQuantale.val_rightMulResiduation T.toResiduatedTNorm,
      ResiduatedTNorm.resid_apply]
  rw [hmap, ContinuousAt]
  have hpair : ContinuousAt (fun q : Q × Q ↦ (e q.1, e q.2)) (x, y) :=
    (e.continuous.continuousAt.comp continuousAt_fst).prodMk
      (e.continuous.continuousAt.comp continuousAt_snd)
  exact e.symm.continuous.continuousAt.tendsto.comp (hcont_I.tendsto.comp hpair.tendsto)

private theorem exists_compact_yonedaLimit_of_isCompactUnitElem {T : Order.ContinuousTNorm}
    {X : Type} (α : QOrder (Order.TNormQuantale T.toTNorm) X) {x : X}
    (hx : IsCompactUnitElem α x) :
    ∃ (Idx : Type) (_ : Preorder Idx) (_ : Nonempty Idx) (_ : IsDirected Idx (· ≤ ·))
      (k : Idx → X), (∀ i : Idx, IsCompactUnitElem α (k i)) ∧
        IsForwardCauchyNet α k ∧ IsYonedaLimit α k x := by
  refine ⟨PUnit, inferInstance, ⟨PUnit.unit⟩, ⟨fun _ _ ↦ ⟨PUnit.unit, le_rfl, le_rfl⟩⟩,
    fun _ ↦ x, fun _ ↦ hx, ?_, ?_⟩
  · rw [isForwardCauchyNet_def, ciSup_unique]
    exact le_antisymm le_top <| le_iInf₂ fun _ _ ↦ le_iInf₂ fun _ _ ↦
      tnormQuantale_one_eq_top ▸ α.refl_ge_one x
  · rw [isYonedaLimit_def]; intro _; rw [ciSup_unique]
    exact le_antisymm (le_iInf₂ fun _ _ ↦ le_rfl) (iInf₂_le PUnit.unit le_rfl)

private theorem isCompactUnitElem_alphaL_of_isArchimedean {T : Order.ContinuousTNorm}
    (hA : T.toTNorm.IsArchimedean) (a : Order.TNormQuantale T.toTNorm) :
    IsCompactUnitElem (alphaL (Order.TNormQuantale T.toTNorm)) a := by
  let Q := Order.TNormQuantale T.toTNorm
  have hS : SatisfiesConditionS T := satisfiesConditionS_of_isArchimedean hA
  have hcl : IsContinuousUnitLattice (alphaL Q) := (isContinuousUnitLattice_alphaL_iff T).mpr hS
  rw [isCompactUnitElem_iff_wayBelowRel hcl.isUnitDomain.isDCocomplete a]
  intro x
  rw [wayBelowRel_eq_biSup_hom hcl x a]
  by_cases ha0 : a = ⊥
  · subst ha0
    refine le_antisymm (iSup₂_le fun b hb ↦ ?_)
      (le_iSup₂_of_le ⟨⊥⟩ ((wayBelow_underlyingAlphaL_iff T ⟨⊥⟩ ⊥).mpr (Or.inl rfl)) le_rfl)
    rcases (wayBelow_underlyingAlphaL_iff T b ⊥).mp hb with hb0 | hlt
    · rw [hb0]
    · exact absurd hlt not_lt_bot
  · have ha_pos : ⊥ < a := bot_lt_iff_ne_bot.mpr ha0
    apply le_antisymm
    · refine iSup₂_le fun b hb ↦ ?_
      have hba : b.val ≤ a := by
        rcases (wayBelow_underlyingAlphaL_iff T b a).mp hb with hb0 | hlt
        · rw [hb0]; exact bot_le
        · exact hlt.le
      rw [alphaL_apply, alphaL_apply]
      exact mul_le_iff_le_rightMulResiduation.mp ((mul_resid_le x b.val).trans hba)
    · rcases lt_trichotomy x a with hxa | h_eq | hax
      · refine (le_iSup₂ (f := fun (b : UnderlyingOrder (alphaL Q))
          (_ : Order.WayBelow b ⟨a⟩) ↦ alphaL Q x b.val) ⟨x⟩
          ((wayBelow_underlyingAlphaL_iff T ⟨x⟩ a).mpr (Or.inr hxa))).trans' ?_
        rw [alphaL_apply, alphaL_apply, resid_self_eq_one]
        exact le_top.trans_eq tnormQuantale_one_eq_top.symm
      · subst h_eq
        rw [alphaL_apply, resid_self_eq_one]
        by_contra! hlt_1
        obtain ⟨r_val, hsup_lt_r, hr_lt_1⟩ :=
          exists_between (Order.TNormQuantale.val_lt_val_iff.mpr hlt_1)
        let r : Q := ⟨r_val⟩
        have hr1 : r.val < 1 := by rwa [← Order.TNormQuantale.val_one (T := T.toTNorm)]
        have hwb_rx : Order.WayBelow (⟨r * x⟩ : UnderlyingOrder (alphaL Q)) ⟨x⟩ :=
          (wayBelow_underlyingAlphaL_iff T ⟨r * x⟩ x).mpr
            (Or.inr (mul_lt_right_of_isArchimedean hA hr1 ha_pos))
        have hr_le_res : r ≤ alphaL Q x (r * x) := by
          rw [alphaL_apply]; exact mul_le_iff_le_rightMulResiduation.mp (by rw [mul_comm])
        have hr_le_sup := hr_le_res.trans (le_iSup₂ (f := fun (b : UnderlyingOrder (alphaL Q))
          (_ : Order.WayBelow b ⟨x⟩) ↦ alphaL Q x b.val) ⟨r * x⟩ hwb_rx)
        exact not_lt_of_ge (Order.TNormQuantale.val_le_val_iff.mpr hr_le_sup) hsup_lt_r
      · have hcont_x : ContinuousAt (fun v : Q ↦ x ⇨ᵣ v) a :=
          ContinuousAt.comp (f := fun v : Q ↦ (x, v)) (g := fun q : Q × Q ↦ q.1 ⇨ᵣ q.2)
            (continuousAt_quantale_resid_of_satisfiesConditionS hS hax.ne')
            (continuousAt_const.prodMk continuousAt_id)
        set M := ⨆ b ∈ {b : UnderlyingOrder (alphaL Q) | Order.WayBelow b ⟨a⟩}, alphaL Q x b.val
        rw [alphaL_apply]
        by_contra! hM_lt
        have hcl_a : a ∈ closure (Set.Iio a) :=
          (quantale_sSup_Iio_eq a ▸ isLUB_sSup (Set.Iio a)).mem_closure ⟨⊥, ha_pos⟩
        obtain ⟨b, hb_gt : M < x ⇨ᵣ b, hba : b < a⟩ := mem_closure_iff_nhds.mp hcl_a _
          (hcont_x.preimage_mem_nhds (isOpen_Ioi.mem_nhds hM_lt))
        have hb_le : alphaL Q x b ≤ M := le_iSup₂ (f := fun (y : UnderlyingOrder (alphaL Q))
          (_ : Order.WayBelow y ⟨a⟩) ↦ alphaL Q x y.val) ⟨b⟩
          ((wayBelow_underlyingAlphaL_iff T ⟨b⟩ a).mpr (Or.inr hba))
        rw [alphaL_apply] at hb_le
        exact hb_le.not_gt hb_gt

private theorem isCompactUnitElem_alphaR_of_isArchimedean_of_pos {T : Order.ContinuousTNorm}
    (hA : T.toTNorm.IsArchimedean) {a : Order.TNormQuantale T.toTNorm} (ha_pos : ⊥ < a) :
    IsCompactUnitElem (alphaR (Order.TNormQuantale T.toTNorm)) a := by
  let Q := Order.TNormQuantale T.toTNorm
  have hS : SatisfiesConditionS T := satisfiesConditionS_of_isArchimedean hA
  have hcl : IsContinuousUnitLattice (alphaR Q) := alphaR_isContinuousUnitLattice T
  rw [isCompactUnitElem_iff_wayBelowRel hcl.isUnitDomain.isDCocomplete a]
  intro x
  rw [wayBelowRel_eq_biSup_hom hcl x a]
  apply le_antisymm
  · refine iSup₂_le fun b hb ↦ ?_
    have hab : a ≤ b.val := by
      rcases (wayBelow_underlyingAlphaR_iff' T b a).mp hb with hb1 | hlt
      · rw [hb1, tnormQuantale_one_eq_top]; exact le_top
      · exact hlt.le
    rw [alphaR_apply, alphaR_apply]
    exact mul_le_iff_le_rightMulResiduation.mp
      ((mul_le_mul' hab le_rfl).trans (mul_resid_le b.val x))
  · by_cases ha1 : a = 1
    · subst ha1
      exact le_iSup₂_of_le ⟨1⟩ ((wayBelow_underlyingAlphaR_iff' T ⟨1⟩ 1).mpr (Or.inl rfl)) le_rfl
    · have ha_lt_1 : a < 1 := lt_of_le_of_ne (le_top.trans_eq tnormQuantale_one_eq_top.symm) ha1
      have hcl_a : a ∈ closure (Set.Ioi a) :=
        (quantale_sInf_Ioi_eq a ▸ isGLB_sInf (Set.Ioi a)).mem_closure ⟨1, ha_lt_1⟩
      rcases lt_trichotomy x a with hxa | h_eq | hax
      · have hcont_x : ContinuousAt (fun b : Q ↦ b ⇨ᵣ x) a :=
          ContinuousAt.comp (f := fun b : Q ↦ (b, x)) (g := fun q : Q × Q ↦ q.1 ⇨ᵣ q.2)
            (continuousAt_quantale_resid_of_satisfiesConditionS hS hxa.ne')
            (continuousAt_id.prodMk continuousAt_const)
        set M := ⨆ b ∈ {b : UnderlyingOrder (alphaR Q) | Order.WayBelow b ⟨a⟩}, alphaR Q x b.val
        rw [alphaR_apply]
        by_contra! hM_lt
        obtain ⟨b, hb_gt : M < b ⇨ᵣ x, hab : a < b⟩ := mem_closure_iff_nhds.mp hcl_a _
          (hcont_x.preimage_mem_nhds (isOpen_Ioi.mem_nhds hM_lt))
        have hb_le : alphaR Q x b ≤ M := le_iSup₂ (f := fun (y : UnderlyingOrder (alphaR Q))
          (_ : Order.WayBelow y ⟨a⟩) ↦ alphaR Q x y.val) ⟨b⟩
          ((wayBelow_underlyingAlphaR_iff' T ⟨b⟩ a).mpr (Or.inr hab))
        rw [alphaR_apply] at hb_le
        exact hb_le.not_gt hb_gt
      · subst h_eq
        rw [alphaR_apply, resid_self_eq_one]
        by_contra! hlt_1
        obtain ⟨r_val, hsup_lt_r, hr_lt_1⟩ :=
          exists_between (Order.TNormQuantale.val_lt_val_iff.mpr hlt_1)
        let r : Q := ⟨r_val⟩
        have hr1 : r.val < 1 := by rwa [← Order.TNormQuantale.val_one (T := T.toTNorm)]
        have hcont_mul : Continuous (fun b : Q ↦ r * b) := continuous_const.mul continuous_id
        obtain ⟨b, hrb_lt : r * b < x, hxb : x < b⟩ := mem_closure_iff_nhds.mp hcl_a _
          (hcont_mul.continuousAt.preimage_mem_nhds
            (isOpen_Iio.mem_nhds (mul_lt_right_of_isArchimedean hA hr1 ha_pos)))
        have hr_le_res : r ≤ alphaR Q x b := by
          rw [alphaR_apply]
          exact mul_le_iff_le_rightMulResiduation.mp (by rw [mul_comm]; exact hrb_lt.le)
        have hr_le_sup := hr_le_res.trans (le_iSup₂ (f := fun (y : UnderlyingOrder (alphaR Q))
          (_ : Order.WayBelow y ⟨x⟩) ↦ alphaR Q x y.val) ⟨b⟩
          ((wayBelow_underlyingAlphaR_iff' T ⟨b⟩ x).mpr (Or.inr hxb)))
        exact not_lt_of_ge (Order.TNormQuantale.val_le_val_iff.mpr hr_le_sup) hsup_lt_r
      · refine (le_iSup₂ (f := fun (y : UnderlyingOrder (alphaR Q))
          (_ : Order.WayBelow y ⟨a⟩) ↦ alphaR Q x y.val) ⟨x⟩
          ((wayBelow_underlyingAlphaR_iff' T ⟨x⟩ a).mpr (Or.inr hax))).trans' ?_
        rw [alphaR_apply, alphaR_apply, resid_self_eq_one]
        exact le_top.trans_eq tnormQuantale_one_eq_top.symm

/-- If `T` is Archimedean, then `([0, 1], α_L)` is algebraic. -/
theorem isAlgebraicUnitOrder_alphaL_of_isArchimedean {T : Order.ContinuousTNorm}
    (hA : T.toTNorm.IsArchimedean) :
    IsAlgebraicUnitOrder (alphaL (Order.TNormQuantale T.toTNorm)) := by
  let Q := Order.TNormQuantale T.toTNorm
  rw [isAlgebraicUnitOrder_iff_yonedaLimit]
  exact ⟨(alphaL_isQCocomplete (Q := Q)).isDCocomplete, fun x ↦
    exists_compact_yonedaLimit_of_isCompactUnitElem (alphaL Q)
      (isCompactUnitElem_alphaL_of_isArchimedean hA x)⟩

private structure PosDual (T : Order.ContinuousTNorm) where
  val : Order.TNormQuantale T.toTNorm
  pos : ⊥ < val

private noncomputable instance instPreorderPosDual (T : Order.ContinuousTNorm) :
    Preorder (PosDual T) where
  le a b := b.val ≤ a.val
  le_refl _ := le_rfl
  le_trans _ _ _ h₁ h₂ := h₂.trans h₁

/-- If `T` is Archimedean, then `([0, 1], α_R)` is algebraic. -/
theorem isAlgebraicUnitOrder_alphaR_of_isArchimedean {T : Order.ContinuousTNorm}
    (hA : T.toTNorm.IsArchimedean) :
    IsAlgebraicUnitOrder (alphaR (Order.TNormQuantale T.toTNorm)) := by
  let Q := Order.TNormQuantale T.toTNorm
  have hS : SatisfiesConditionS T := satisfiesConditionS_of_isArchimedean hA
  have hdc : IsDCocomplete (alphaR Q) :=
    (alphaR_isContinuousUnitLattice T).isUnitDomain.isDCocomplete
  rw [isAlgebraicUnitOrder_iff_yonedaLimit]
  refine ⟨hdc, fun x ↦ ?_⟩
  by_cases hx0 : x = ⊥
  · subst hx0
    let i₁ : PosDual T := ⟨1, quantale_bot_lt_one T⟩
    have hI_dir : IsDirected (PosDual T) (· ≤ ·) := ⟨fun a b ↦
      ⟨⟨a.val ⊓ b.val, show (⊥ : Q) < a.val ⊓ b.val from lt_inf_iff.mpr ⟨a.pos, b.pos⟩⟩,
        show a.val ⊓ b.val ≤ a.val from inf_le_left,
        show a.val ⊓ b.val ≤ b.val from inf_le_right⟩⟩
    refine ⟨PosDual T, inferInstance, ⟨i₁⟩, hI_dir, PosDual.val,
      fun i ↦ isCompactUnitElem_alphaR_of_isArchimedean_of_pos hA i.pos, ?_, ?_⟩
    · rw [isForwardCauchyNet_def]
      refine le_antisymm le_top <| (le_iSup (fun i : PosDual T ↦
        ⨅ (j : PosDual T) (_ : i ≤ j) (l : PosDual T) (_ : j ≤ l), alphaR Q j.val l.val) i₁).trans'
        (le_iInf₂ fun j _ ↦ le_iInf₂ fun l hjl ↦ ?_)
      rwa [alphaR_apply, ← tnormQuantale_one_eq_top, one_le_rightMulResiduation_iff]
    · rw [isYonedaLimit_def]; intro y; rw [alphaR_apply]
      apply le_antisymm
      · refine (le_iSup (fun i : PosDual T ↦ ⨅ (j : PosDual T) (_ : i ≤ j),
          alphaR Q j.val y) i₁).trans' (le_iInf₂ fun j _ ↦ ?_)
        rw [alphaR_apply]
        exact mul_le_iff_le_rightMulResiduation.mp ((mul_resid_le y ⊥).trans bot_le)
      · refine iSup_le fun i ↦ ?_
        by_cases hy0 : y = ⊥
        · subst hy0; rw [resid_self_eq_one]; exact le_top.trans_eq tnormQuantale_one_eq_top.symm
        · have hy_pos : ⊥ < y := bot_lt_iff_ne_bot.mpr hy0
          have hcont_y : ContinuousAt (fun v : Q ↦ y ⇨ᵣ v) ⊥ :=
            ContinuousAt.comp (f := fun v : Q ↦ (y, v)) (g := fun q : Q × Q ↦ q.1 ⇨ᵣ q.2)
              (continuousAt_quantale_resid_of_satisfiesConditionS hS hy_pos.ne')
              (continuousAt_const.prodMk continuousAt_id)
          set M := ⨅ (j : PosDual T) (_ : i ≤ j), alphaR Q j.val y
          by_contra! hlt_M
          have hcl_bot : (⊥ : Q) ∈ closure (Set.Ioi (⊥ : Q)) :=
            (quantale_sInf_Ioi_eq (⊥ : Q) ▸ isGLB_sInf (Set.Ioi (⊥ : Q))).mem_closure
              ⟨1, quantale_bot_lt_one T⟩
          obtain ⟨v, hv_lt : y ⇨ᵣ v < M, hv_pos : ⊥ < v⟩ := mem_closure_iff_nhds.mp hcl_bot _
            (hcont_y.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt_M))
          let j : PosDual T := ⟨i.val ⊓ v,
            show (⊥ : Q) < i.val ⊓ v from lt_inf_iff.mpr ⟨i.pos, hv_pos⟩⟩
          have hM_le : M ≤ y ⇨ᵣ v :=
            (iInf₂_le j (show i.val ⊓ v ≤ i.val from inf_le_left)).trans <| by
              rw [alphaR_apply]
              exact mul_le_iff_le_rightMulResiduation.mp
                ((mul_resid_le y j.val).trans (show i.val ⊓ v ≤ v from inf_le_right))
          exact hM_le.not_gt hv_lt
  · exact exists_compact_yonedaLimit_of_isCompactUnitElem (alphaR Q)
      (isCompactUnitElem_alphaR_of_isArchimedean_of_pos hA (bot_lt_iff_ne_bot.mpr hx0))

/-- `([0, 1], α_R)` is algebraic if and only if `T` is Archimedean. -/
theorem isAlgebraicUnitOrder_alphaR_iff (T : Order.ContinuousTNorm) :
    IsAlgebraicUnitOrder (alphaR (Order.TNormQuantale T.toTNorm)) ↔ T.toTNorm.IsArchimedean := by
  let Q := Order.TNormQuantale T.toTNorm
  refine ⟨fun halg ↦ isArchimedean_of_no_interior_idempotent fun p hp0 hp1 hp_id ↦ ?_,
    isAlgebraicUnitOrder_alphaR_of_isArchimedean⟩
  let pQ : Q := ⟨p⟩
  have hpQ_id : pQ * pQ = pQ := (quantale_mul_self_eq_iff pQ).mpr hp_id
  have hpQ_lt_1 : pQ < 1 := Order.TNormQuantale.val_lt_val_iff.mp hp1
  have hbot_lt_pQ : ⊥ < pQ :=
    Order.TNormQuantale.val_lt_val_iff.mp (by rwa [Order.TNormQuantale.val_bot])
  have hcl : IsContinuousUnitLattice (alphaR Q) := alphaR_isContinuousUnitLattice T
  have hcomp_ge_p : ∀ a : Q, IsCompactUnitElem (alphaR Q) a → pQ ≤ a := fun a ha_comp ↦ by
    by_contra! ha_lt_p
    have hwb_eq :=
      (isCompactUnitElem_iff_wayBelowRel hcl.isUnitDomain.isDCocomplete a).mp ha_comp a
    rw [wayBelowRel_eq_biSup_hom hcl a a, alphaR_apply] at hwb_eq
    have h1_le_sup : (1 : Q) ≤
        ⨆ b ∈ {b : UnderlyingOrder (alphaR Q) | Order.WayBelow b ⟨a⟩}, alphaR Q a b.val :=
      (rightMulResiduation_self_ge_one a).trans_eq hwb_eq.symm
    have hsup_le_pQ :
        (⨆ b ∈ {b : UnderlyingOrder (alphaR Q) | Order.WayBelow b ⟨a⟩}, alphaR Q a b.val) ≤ pQ := by
      refine iSup₂_le fun b hb ↦ ?_
      have hab : a < b.val := by
        rcases (wayBelow_underlyingAlphaR_iff' T b a).mp hb with hb1 | hlt
        · rw [hb1]; exact ha_lt_p.trans hpQ_lt_1
        · exact hlt
      rw [alphaR_apply]
      rcases le_or_gt b.val pQ with hbp | hpb
      · by_contra! hp_lt_res
        have hpb_eq : pQ * b.val = b.val := by
          rw [mul_comm, idempotent_mul_eq_min hpQ_id hbp le_rfl, inf_eq_left.mpr hbp]
        exact hab.not_ge ((hpb_eq.symm.trans_le (mul_le_mul' hp_lt_res.le le_rfl)).trans
          (resid_mul_le b.val a))
      · rw [resid_eq_of_lt_idempotent_le hpQ_id ha_lt_p hpb.le]; exact ha_lt_p.le
    exact hpQ_lt_1.not_ge (h1_le_sup.trans hsup_le_pQ)
  obtain ⟨Idx, hPre, ⟨i₀⟩, _, k, hk_comp, _, hk_lim⟩ :=
    ((isAlgebraicUnitOrder_iff_yonedaLimit (alphaR Q)).mp halg).2 ⊥
  let _ := hPre
  have hlim_p := (isYonedaLimit_def (alphaR Q) k ⊥ ▸ hk_lim) pQ
  rw [alphaR_apply, resid_eq_of_lt_idempotent_le hpQ_id hbot_lt_pQ le_rfl] at hlim_p
  have h1_le_rhs : (1 : Q) ≤ ⨆ i : Idx, ⨅ (j : Idx) (_ : i ≤ j), alphaR Q (k j) pQ :=
    (le_iSup (fun i : Idx ↦ ⨅ (j : Idx) (_ : i ≤ j), alphaR Q (k j) pQ) i₀).trans'
      (le_iInf₂ fun j _ ↦ by
        rw [alphaR_apply, one_le_rightMulResiduation_iff]; exact hcomp_ge_p (k j) (hk_comp j))
  rw [← hlim_p] at h1_le_rhs
  exact (hbot_lt_pQ.trans hpQ_lt_1).not_ge h1_le_rhs

/-- `([0, 1], α_L)` is algebraic if and only if `T` is Archimedean. -/
theorem isAlgebraicUnitOrder_alphaL_iff (T : Order.ContinuousTNorm) :
    IsAlgebraicUnitOrder (alphaL (Order.TNormQuantale T.toTNorm)) ↔ T.toTNorm.IsArchimedean := by
  let Q := Order.TNormQuantale T.toTNorm
  refine ⟨fun halg ↦ ?_, isAlgebraicUnitOrder_alphaL_of_isArchimedean⟩
  have hcl : IsContinuousUnitLattice (alphaL Q) := isContinuousUnitLattice_iff.mpr
    ⟨alphaL_isCompleteQLattice (Q := Q),
      isUnitDomain_of_isAlgebraicUnitOrder (alphaL_isSeparated Q) halg⟩
  refine isArchimedean_of_no_interior_idempotent fun p hp0 hp1 hp_id ↦ ?_
  let pQ : Q := ⟨p⟩
  have hpQ_id : pQ * pQ = pQ := (quantale_mul_self_eq_iff pQ).mpr hp_id
  have hpQ_lt_1 : pQ < 1 := Order.TNormQuantale.val_lt_val_iff.mp hp1
  have hcomp_out : ∀ a : Q, IsCompactUnitElem (alphaL Q) a → a = ⊥ ∨ pQ < a := fun a ha_comp ↦ by
    by_cases ha0 : a = ⊥
    · exact Or.inl ha0
    · right
      have ha_pos : ⊥ < a := bot_lt_iff_ne_bot.mpr ha0
      by_contra! hap
      have hwb_eq :=
        (isCompactUnitElem_iff_wayBelowRel hcl.isUnitDomain.isDCocomplete a).mp ha_comp a
      rw [wayBelowRel_eq_biSup_hom hcl a a, alphaL_apply] at hwb_eq
      have h1_le_sup : (1 : Q) ≤
          ⨆ b ∈ {b : UnderlyingOrder (alphaL Q) | Order.WayBelow b ⟨a⟩}, alphaL Q a b.val :=
        (rightMulResiduation_self_ge_one a).trans_eq hwb_eq.symm
      have hsup_le_pQ :
          (⨆ b ∈ {b : UnderlyingOrder (alphaL Q) | Order.WayBelow b ⟨a⟩},
            alphaL Q a b.val) ≤ pQ := by
        refine iSup₂_le fun b hb ↦ ?_
        have hba : b.val < a := by
          rcases (wayBelow_underlyingAlphaL_iff T b a).mp hb with hb0 | hlt
          · rw [hb0]; exact ha_pos
          · exact hlt
        rw [alphaL_apply]
        by_contra! hp_lt_res
        have hpa_eq : pQ * a = a := by
          rw [mul_comm, idempotent_mul_eq_min hpQ_id hap le_rfl, inf_eq_left.mpr hap]
        exact hba.not_ge ((hpa_eq.symm.trans_le (mul_le_mul' hp_lt_res.le le_rfl)).trans
          (resid_mul_le a b.val))
      exact hpQ_lt_1.not_ge (h1_le_sup.trans hsup_le_pQ)
  obtain ⟨m_val, hbm, hmp⟩ := exists_between hp0
  let x : Q := ⟨m_val⟩
  have hbot_lt_x : ⊥ < x :=
    Order.TNormQuantale.val_lt_val_iff.mp (by rwa [Order.TNormQuantale.val_bot])
  have hx_lt_pQ : x < pQ := Order.TNormQuantale.val_lt_val_iff.mp hmp
  obtain ⟨Idx, hPre, _, _, k, hk_comp, _, hk_lim⟩ :=
    ((isAlgebraicUnitOrder_iff_yonedaLimit (alphaL Q)).mp halg).2 x
  let _ := hPre
  have hnot_all_gt : ¬ ∀ i : Idx, ∃ j : Idx, i ≤ j ∧ pQ < k j := fun hall ↦ by
    have hlim_x := (isYonedaLimit_def (alphaL Q) k x ▸ hk_lim) x
    have h1_le : (1 : Q) ≤ ⨆ i : Idx, ⨅ (j : Idx) (_ : i ≤ j), alphaL Q (k j) x :=
      ((alphaL Q).refl_ge_one x).trans_eq hlim_x
    have hsup_le_x : (⨆ i : Idx, ⨅ (j : Idx) (_ : i ≤ j), alphaL Q (k j) x) ≤ x :=
      iSup_le fun i ↦ by
        obtain ⟨j, hij, hkj⟩ := hall i
        exact (iInf₂_le j hij).trans
          (by rw [alphaL_apply, resid_eq_of_lt_idempotent_le hpQ_id hx_lt_pQ hkj.le])
    exact (hx_lt_pQ.trans hpQ_lt_1).not_ge (h1_le.trans hsup_le_x)
  push Not at hnot_all_gt
  obtain ⟨i₀, hi₀⟩ := hnot_all_gt
  have hk_bot : ∀ j : Idx, i₀ ≤ j → k j = ⊥ := fun j hij ↦
    (hcomp_out (k j) (hk_comp j)).resolve_right (hi₀ j hij).not_gt
  have hlim_bot := (isYonedaLimit_def (alphaL Q) k x ▸ hk_lim) ⊥
  have h1_le_x_bot : (1 : Q) ≤ alphaL Q x ⊥ := by
    rw [hlim_bot]
    exact (le_iSup (fun i : Idx ↦ ⨅ (j : Idx) (_ : i ≤ j), alphaL Q (k j) ⊥) i₀).trans'
      (le_iInf₂ fun j hij ↦ by rw [hk_bot j hij]; exact (alphaL Q).refl_ge_one ⊥)
  rw [alphaL_apply, one_le_rightMulResiduation_iff] at h1_le_x_bot
  exact hbot_lt_x.not_ge h1_le_x_bot

/-- Equivalence of algebraicity of `([0, 1], α_L)` and algebraicity of `([0, 1], α_R)`. -/
theorem isAlgebraicUnitOrder_alphaL_iff_alphaR (T : Order.ContinuousTNorm) :
    IsAlgebraicUnitOrder (alphaL (Order.TNormQuantale T.toTNorm)) ↔
      IsAlgebraicUnitOrder (alphaR (Order.TNormQuantale T.toTNorm)) :=
  (isAlgebraicUnitOrder_alphaL_iff T).trans (isAlgebraicUnitOrder_alphaR_iff T).symm

/-- Combined equivalence of Archimedean property and algebraicity of both `([0, 1], α_L)` and
`([0, 1], α_R)`. -/
theorem isArchimedean_iff_algebraic_alphaL_and_alphaR (T : Order.ContinuousTNorm) :
    T.toTNorm.IsArchimedean ↔
      IsAlgebraicUnitOrder (alphaL (Order.TNormQuantale T.toTNorm)) ∧
        IsAlgebraicUnitOrder (alphaR (Order.TNormQuantale T.toTNorm)) :=
  ⟨fun hA ↦ ⟨isAlgebraicUnitOrder_alphaL_of_isArchimedean hA,
    isAlgebraicUnitOrder_alphaR_of_isArchimedean hA⟩,
    fun h ↦ (isAlgebraicUnitOrder_alphaL_iff T).mp h.1⟩

/-- No binary ordinal gluing across an interior idempotent `0 < p < 1` has an algebraic
`([0, 1], α_L)`. -/
theorem not_isAlgebraicUnitOrder_alphaL_ordinalGlue (T₁ T₂ : Order.ContinuousTNorm)
    (p : unitInterval) (hp0 : 0 < p) (hp1 : p < 1) :
    ¬ IsAlgebraicUnitOrder
      (alphaL (Order.TNormQuantale
        (Order.ContinuousTNorm.ordinalGlue T₁ T₂ p hp0 hp1).toTNorm)) := by
  rw [isAlgebraicUnitOrder_alphaL_iff, Order.ContinuousTNorm.ordinalGlue_toTNorm]
  exact TNorm.not_isArchimedean_ordinalGlue T₁.toTNorm T₂.toTNorm p hp0 hp1

/-- No binary ordinal gluing across an interior idempotent `0 < p < 1` has an algebraic
`([0, 1], α_R)`. -/
theorem not_isAlgebraicUnitOrder_alphaR_ordinalGlue (T₁ T₂ : Order.ContinuousTNorm)
    (p : unitInterval) (hp0 : 0 < p) (hp1 : p < 1) :
    ¬ IsAlgebraicUnitOrder
      (alphaR (Order.TNormQuantale
        (Order.ContinuousTNorm.ordinalGlue T₁ T₂ p hp0 hp1).toTNorm)) := by
  rw [isAlgebraicUnitOrder_alphaR_iff, Order.ContinuousTNorm.ordinalGlue_toTNorm]
  exact TNorm.not_isArchimedean_ordinalGlue T₁.toTNorm T₂.toTNorm p hp0 hp1

end AlgebraicityCharacterization

end Papers.arxiv_2102_02939
