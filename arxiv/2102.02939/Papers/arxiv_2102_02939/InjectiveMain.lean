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

public import Papers.arxiv_2102_02939.AlgebraicExamples
public import Papers.arxiv_2102_02939.ContinuousLatticeCat
public import Papers.arxiv_2102_02939.ScottApproach

/-!
# Injective `[0,1]`-Approach Spaces and Characterization of the Łukasiewicz T-Norm

This module formalizes the main structure theorems for separated injective `[0,1]`-approach spaces
over continuous t-norms:
- the way-below `[0,1]`-relation on arbitrary powers `X^I` of a continuous `[0,1]`-lattice `X`,
  including equality for finitely supported tuples;
- preservation of arbitrary powers of continuous `[0,1]`-lattices by the Scott `[0,1]`-cotopology
  and Scott `[0,1]`-approach functors (`Σ(X^I) = (Σ X)^I`, and in particular
  `Σ(([0,1], α_R)^I) = K^I`);
- the main structure theorem: for every separated injective `[0,1]`-approach space `X`, its
  specialization `[0,1]`-order `Ω(X)` is a continuous `[0,1]`-lattice and `X = Σ(Ω(X))`;
- the retract characterization of separated injective `[0,1]`-approach spaces via powers of
  `([0,1], α_R)` in `[0,1]-Ord^↑`;
- characterization of injectivity of `Σ([0,1], α_L)` via isomorphism of `T` to the Łukasiewicz
  t-norm, and equivalence under Condition `(S)` between `T` being isomorphic to the Łukasiewicz
  t-norm and every continuous `[0,1]`-lattice being injective in its Scott `[0,1]`-approach
  structure;
- concrete intended-domain witnesses and refutations on the Łukasiewicz, product, and Gödel
  continuous t-norms.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_02939

open CategoryTheory
open scoped Quantale

universe u v

/-! ### Quantitative, order-theoretic, and universe-lifting helpers -/

section Helpers

variable {T : Order.ContinuousTNorm}

private theorem biSup_Iio_eq_self_main (a : Order.TNormQuantale T.toTNorm) :
    (⨆ r ∈ Set.Iio a, r) = a := by
  refine le_antisymm (iSup₂_le fun _ hr ↦ hr.le) ?_
  by_contra! hlt
  set b := ⨆ r ∈ Set.Iio a, r
  obtain ⟨m, hbm, hma⟩ := exists_between (Order.TNormQuantale.val_lt_val_iff.mpr hlt)
  have hm_lt : (⟨m⟩ : Order.TNormQuantale T.toTNorm) < a :=
    Order.TNormQuantale.val_lt_val_iff.mp hma
  have hm_le : (⟨m⟩ : Order.TNormQuantale T.toTNorm) ≤ b := le_biSup id hm_lt
  exact not_lt_of_ge (Order.TNormQuantale.val_le_val_iff.mpr hm_le) hbm

private theorem inf_resid_eq_sup_resid (a b p : Order.TNormQuantale T.toTNorm) :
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

private theorem inf_biSup_eq_linear {α : Type*} (s : Set α) (r : Order.TNormQuantale T.toTNorm)
    (f : α → Order.TNormQuantale T.toTNorm) :
    r ⊓ (⨆ a ∈ s, f a) = ⨆ a ∈ s, (r ⊓ f a) := by
  refine le_antisymm ?_
    (iSup₂_le fun a ha ↦ le_inf inf_le_left (inf_le_right.trans (le_biSup f ha)))
  rw [← biSup_Iio_eq_self_main (r ⊓ ⨆ a ∈ s, f a)]
  refine iSup₂_le fun c hc ↦ ?_
  have hcr : c < r := lt_of_lt_of_le hc inf_le_left
  have hcs : c < ⨆ a ∈ s, f a := lt_of_lt_of_le hc inf_le_right
  obtain ⟨a, ha, hca⟩ := lt_biSup_iff.mp hcs
  exact (le_inf hcr.le hca.le).trans (le_iSup₂ (f := fun b (_ : b ∈ s) ↦ r ⊓ f b) a ha)

private theorem rightMulResiduation_swap_main {Q : Type*} [CommMonoid Q] [CompleteLattice Q]
    [IsQuantale Q] (p q r : Q) : p ⇨ᵣ (q ⇨ᵣ r) = q ⇨ᵣ (p ⇨ᵣ r) := by
  rw [← mul_rightMulResiduation, mul_comm, mul_rightMulResiduation]

private theorem hom_qSetSup_empty_eq_top {X : Type*}
    (α : QOrder (Order.TNormQuantale T.toTNorm) X) (hcl : IsCompleteQLattice α) (z : X) :
    α (qSetSup α hcl ∅) z = ⊤ := by
  rw [hom_qSetSup]; simp

private theorem hom_qSetInf_empty_eq_top {X : Type*}
    (α : QOrder (Order.TNormQuantale T.toTNorm) X) (hcl : IsCompleteQLattice α) (z : X) :
    α z (qSetInf α hcl ∅) = ⊤ := by
  rw [hom_qSetInf]; simp

private theorem bot_le_underlying {X : Type*}
    (α : QOrder (Order.TNormQuantale T.toTNorm) X) (hcl : IsCompleteQLattice α) (z : X) :
    (⟨qSetSup α hcl ∅⟩ : UnderlyingOrder α) ≤ ⟨z⟩ := by
  rw [UnderlyingOrder.le_iff, hom_qSetSup_empty_eq_top α hcl z, tnormQuantale_one_eq_top]

private theorem bot_wayBelow_underlying {X : Type*}
    (α : QOrder (Order.TNormQuantale T.toTNorm) X) (hcl : IsCompleteQLattice α) (z : X) :
    Order.WayBelow (⟨qSetSup α hcl ∅⟩ : UnderlyingOrder α) ⟨z⟩ :=
  Order.wayBelow_iff.mpr fun _ _ ⟨d, hd⟩ _ _ _ ↦ ⟨d, hd, bot_le_underlying α hcl d.val⟩

private def uliftQOrder {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    {X : Type u} (α : QOrder Q X) : QOrder Q (ULift.{v} X) where
  hom a b := α a.down b.down
  refl_ge_one' a := α.refl_ge_one a.down
  trans_mul_le' a b c := α.trans_mul_le a.down b.down c.down

private theorem uliftQOrder_up_down_isQAdjunction {Q : Type*} [CommMonoid Q] [CompleteLattice Q]
    [IsQuantale Q] {X : Type u} (α : QOrder Q X) :
    IsQAdjunction α (uliftQOrder.{u, v} α) ULift.up ULift.down :=
  isQAdjunction_iff_eq.mpr fun _ _ ↦ rfl

private theorem uliftQOrder_down_up_isQAdjunction {Q : Type*} [CommMonoid Q] [CompleteLattice Q]
    [IsQuantale Q] {X : Type u} (α : QOrder Q X) :
    IsQAdjunction (uliftQOrder.{u, v} α) α ULift.down ULift.up :=
  isQAdjunction_iff_eq.mpr fun _ _ ↦ rfl

private theorem eq_of_id_isApproachContinuous {Q : Type*} [CommMonoid Q] [CompleteLattice Q]
    [IsQuantale Q] {X : Type*} {δ₁ δ₂ : QApproachSpace Q X}
    (h₁₂ : IsApproachContinuous δ₁ δ₂ _root_.id)
    (h₂₁ : IsApproachContinuous δ₂ δ₁ _root_.id) : δ₁ = δ₂ := by
  ext x A
  have h1 := isApproachContinuous_iff.mp h₁₂ x A
  have h2 := isApproachContinuous_iff.mp h₂₁ x A
  rw [Set.image_id] at h1 h2
  exact le_antisymm h1 h2

private theorem const_mem_of_isStrong {X : Type*}
    {τ : QCotopology (Order.TNormQuantale T.toTNorm) X} (hτ : τ.IsStrong)
    (c : Order.TNormQuantale T.toTNorm) :
    (fun _ : X ↦ c) ∈ τ.isClosed := by
  let Q := Order.TNormQuantale T.toTNorm
  have hbot_imp : (⊥ : Q) ⇨ᵣ (⊥ : Q) = 1 := by
    rw [tnormQuantale_one_eq_top, eq_top_iff]
    exact mul_le_iff_le_rightMulResiduation.mp (by simp)
  have h1_mem : (fun _ : X ↦ (1 : Q)) ∈ τ.isClosed := by
    have h := τ.imp_mem (⊥ : Q) τ.const_bot_mem
    simpa only [hbot_imp] using h
  have hc_mem := QCotopology.isStrong_iff.mp hτ c h1_mem
  simpa only [mul_one] using hc_mem

end Helpers

/-! ### Way-below `[0,1]`-relation and Scott structures on arbitrary powers -/

section ProductWayBelowAndScott

variable {T : Order.ContinuousTNorm} {X : Type u}

/-- Every power `X^I` (`X : Type u`, `I : Type v`) of a continuous `[0,1]`-lattice is a continuous
`[0,1]`-lattice. -/
theorem piQOrder_const_isContinuousUnitLattice (I : Type v)
    {α : QOrder (Order.TNormQuantale T.toTNorm) X} (hα : IsContinuousUnitLattice α) :
    IsContinuousUnitLattice (piQOrder fun _ : I ↦ α) := by
  let α' : QOrder (Order.TNormQuantale T.toTNorm) (ULift.{v} X) := uliftQOrder.{u, v} α
  have hα' : IsContinuousUnitLattice α' :=
    retract_isContinuousUnitLattice hα
      (uliftQOrder_down_up_isQAdjunction.{u, v} α).left_isQScottContinuous
      (uliftQOrder_up_down_isQAdjunction.{u, v} α).left_isQScottContinuous
      (fun _ ↦ rfl)
  let J : Type (max u v) := ULift.{u} I
  have hpi' : IsContinuousUnitLattice (piQOrder fun _ : J ↦ α') :=
    piQOrder_isContinuousUnitLattice (fun _ : J ↦ hα')
  let toLift : (I → X) → (J → ULift.{v} X) := fun f j ↦ ULift.up (f j.down)
  let fromLift : (J → ULift.{v} X) → (I → X) := fun g i ↦ (g (ULift.up i)).down
  have hadj₁ : IsQAdjunction (piQOrder fun _ : I ↦ α) (piQOrder fun _ : J ↦ α') toLift fromLift :=
    isQAdjunction_iff_eq.mpr fun f g ↦ by
      rw [piQOrder_apply, piQOrder_apply]
      exact le_antisymm (le_iInf fun i ↦ iInf_le _ (ULift.up i))
        (le_iInf fun j ↦ iInf_le _ j.down)
  have hadj₂ : IsQAdjunction (piQOrder fun _ : J ↦ α') (piQOrder fun _ : I ↦ α) fromLift toLift :=
    isQAdjunction_iff_eq.mpr fun g f ↦ by
      rw [piQOrder_apply, piQOrder_apply]
      exact le_antisymm (le_iInf fun j ↦ iInf_le _ j.down)
        (le_iInf fun i ↦ iInf_le _ (ULift.up i))
  exact retract_isContinuousUnitLattice hpi' hadj₁.left_isQScottContinuous
    hadj₂.left_isQScottContinuous (fun _ ↦ rfl)

private theorem underlying_pi_const_le_iff {I : Type v}
    {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (a b : UnderlyingOrder (piQOrder fun _ : I ↦ α)) :
    a ≤ b ↔ ∀ i : I, (⟨a.val i⟩ : UnderlyingOrder α) ≤ ⟨b.val i⟩ := by
  simp [UnderlyingOrder.le_iff, piQOrder_apply, le_iInf_iff]

private theorem isLUB_underlying_pi_const_iff {I : Type v}
    {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (D : Set (UnderlyingOrder (piQOrder fun _ : I ↦ α)))
    (u : UnderlyingOrder (piQOrder fun _ : I ↦ α)) :
    IsLUB D u ↔ ∀ i : I,
      IsLUB ((fun d : UnderlyingOrder (piQOrder fun _ : I ↦ α) ↦
        (⟨d.val i⟩ : UnderlyingOrder α)) '' D) ⟨u.val i⟩ := by
  classical
  refine ⟨fun hu i ↦ ⟨?_, fun zᵢ hzᵢ ↦ ?_⟩, fun hi ↦ ?_⟩
  · rintro _ ⟨d, hd, rfl⟩
    exact (underlying_pi_const_le_iff d u).mp (hu.1 hd) i
  · let z : UnderlyingOrder (piQOrder fun _ : I ↦ α) := ⟨Function.update u.val i zᵢ.val⟩
    have huz : u ≤ z := hu.2 fun d hd ↦ (underlying_pi_const_le_iff d z).mpr fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa [z] using hzᵢ (Set.mem_image_of_mem _ hd)
      · simpa [z, Function.update_of_ne hji] using (underlying_pi_const_le_iff d u).mp (hu.1 hd) j
    simpa [z] using (underlying_pi_const_le_iff u z).mp huz i
  · refine ⟨fun d hd ↦ (underlying_pi_const_le_iff d u).mpr fun i ↦
      (hi i).1 (Set.mem_image_of_mem _ hd),
      fun z hz ↦ (underlying_pi_const_le_iff u z).mpr fun i ↦ (hi i).2 ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    exact (underlying_pi_const_le_iff d z).mp (hz hd) i

private theorem finset_directed_ub {P : Type*} [Preorder P] {D : Set P}
    (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) {ι : Type*} (F : Finset ι) (f : ι → P)
    (hf : ∀ i ∈ F, f i ∈ D) : ∃ d ∈ D, ∀ i ∈ F, f i ≤ d := by
  classical
  induction F using Finset.induction_on with
  | empty => obtain ⟨d₀, hd₀⟩ := hne; exact ⟨d₀, hd₀, by simp⟩
  | @insert a s _ ih =>
      obtain ⟨d₁, hd₁, hs₁⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      obtain ⟨d, hd, hd₁d, hfad⟩ := hdir d₁ hd₁ (f a) (hf a (Finset.mem_insert_self a s))
      refine ⟨d, hd, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hfad
      · exact (hs₁ i his).trans hd₁d

private theorem wayBelow_underlying_pi_const_iff {I : Type v}
    {α : QOrder (Order.TNormQuantale T.toTNorm) X} (hcl : IsCompleteQLattice α)
    (a y : UnderlyingOrder (piQOrder fun _ : I ↦ α)) :
    Order.WayBelow a y ↔
      (∀ i : I, Order.WayBelow (⟨a.val i⟩ : UnderlyingOrder α) ⟨y.val i⟩) ∧
        {i : I | a.val i ≠ qSetSup α hcl ∅}.Finite := by
  classical
  let botX : X := qSetSup α hcl ∅
  refine ⟨fun hay ↦ ⟨fun i ↦ Order.wayBelow_iff.mpr fun Dᵢ uᵢ hneᵢ hdirᵢ huᵢ hyuᵢ ↦ ?_, ?_⟩,
    fun ⟨ha_wb, hfin⟩ ↦ Order.wayBelow_iff.mpr fun D u hne hdir hu hyu ↦ ?_⟩
  · let liftPt : UnderlyingOrder α → UnderlyingOrder (piQOrder fun _ : I ↦ α) :=
      fun b ↦ ⟨Function.update y.val i b.val⟩
    let D : Set (UnderlyingOrder (piQOrder fun _ : I ↦ α)) := liftPt '' Dᵢ
    have hdir : DirectedOn (· ≤ ·) D := by
      rintro _ ⟨b₁, hb₁, rfl⟩ _ ⟨b₂, hb₂, rfl⟩
      obtain ⟨b, hb, hb₁b, hb₂b⟩ := hdirᵢ b₁ hb₁ b₂ hb₂
      refine ⟨liftPt b, ⟨b, hb, rfl⟩, (underlying_pi_const_le_iff _ _).mpr fun j ↦ ?_,
        (underlying_pi_const_le_iff _ _).mpr fun j ↦ ?_⟩
      · by_cases hji : j = i
        · subst hji; simpa [liftPt] using hb₁b
        · simp [liftPt, Function.update_of_ne hji]
      · by_cases hji : j = i
        · subst hji; simpa [liftPt] using hb₂b
        · simp [liftPt, Function.update_of_ne hji]
    have hu : IsLUB D (liftPt uᵢ) := (isLUB_underlying_pi_const_iff D _).mpr fun j ↦ by
      by_cases hji : j = i
      · subst hji
        have himg : ((fun d : UnderlyingOrder (piQOrder fun _ : I ↦ α) ↦
            (⟨d.val j⟩ : UnderlyingOrder α)) '' D) = Dᵢ := by ext w; simp [D, liftPt]
        simpa [liftPt, himg] using huᵢ
      · refine ⟨by rintro _ ⟨_, ⟨_, _, rfl⟩, rfl⟩; simp [liftPt, Function.update_of_ne hji],
          fun z hz ↦ ?_⟩
        obtain ⟨b₀, hb₀⟩ := hneᵢ
        simpa [liftPt, Function.update_of_ne hji] using hz ⟨liftPt b₀, ⟨b₀, hb₀, rfl⟩, rfl⟩
    have hyu : y ≤ liftPt uᵢ := (underlying_pi_const_le_iff _ _).mpr fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa [liftPt] using hyuᵢ
      · simp [liftPt, Function.update_of_ne hji]
    obtain ⟨_, ⟨b, hb, rfl⟩, hab⟩ := Order.wayBelow_iff.mp hay _ (hneᵢ.image liftPt) hdir hu hyu
    exact ⟨b, hb, by simpa [liftPt] using (underlying_pi_const_le_iff _ _).mp hab i⟩
  · let trunc : Finset I → UnderlyingOrder (piQOrder fun _ : I ↦ α) :=
      fun F ↦ ⟨fun j ↦ if j ∈ F then y.val j else botX⟩
    have hdir : DirectedOn (· ≤ ·) (Set.range trunc) := by
      rintro _ ⟨F₁, rfl⟩ _ ⟨F₂, rfl⟩
      refine ⟨trunc (F₁ ∪ F₂), ⟨F₁ ∪ F₂, rfl⟩,
        (underlying_pi_const_le_iff _ _).mpr fun j ↦ ?_,
        (underlying_pi_const_le_iff _ _).mpr fun j ↦ ?_⟩
      · by_cases hj₁ : j ∈ F₁
        · simp [trunc, hj₁]
        · simp only [trunc, hj₁, ↓reduceIte]
          split_ifs
          · exact bot_le_underlying α hcl _
          · exact le_rfl
      · by_cases hj₂ : j ∈ F₂
        · simp [trunc, hj₂]
        · simp only [trunc, hj₂, ↓reduceIte]
          split_ifs
          · exact bot_le_underlying α hcl _
          · exact le_rfl
    have hlub : IsLUB (Set.range trunc) y := ⟨by
      rintro _ ⟨F, rfl⟩; refine (underlying_pi_const_le_iff _ _).mpr fun j ↦ ?_
      simp only [trunc]; split_ifs
      · exact le_rfl
      · exact bot_le_underlying α hcl _,
      fun z hz ↦ (underlying_pi_const_le_iff y z).mpr fun j ↦ by
        simpa [trunc] using (underlying_pi_const_le_iff _ z).mp (hz ⟨{j}, rfl⟩) j⟩
    obtain ⟨_, ⟨F, rfl⟩, haF⟩ :=
      Order.wayBelow_iff.mp hay y (Set.range_nonempty trunc) hdir hlub le_rfl
    refine F.finite_toSet.subset fun j hj ↦ ?_
    by_contra hjF
    have h1 := (underlying_pi_const_le_iff a (trunc F)).mp haF j
    change (⟨a.val j⟩ : UnderlyingOrder α) ≤ ⟨if j ∈ F then y.val j else botX⟩ at h1
    rw [ite_eq_right_iff.mpr fun hmem ↦ (hjF (Finset.mem_coe.mpr hmem)).elim] at h1
    exact hj (QOrder.isSeparated_iff.mp hcl.isSeparated
      (UnderlyingOrder.le_iff.mp h1)
      (UnderlyingOrder.le_iff.mp (bot_le_underlying α hcl (a.val j))))
  · have hu_coord := (isLUB_underlying_pi_const_iff D u).mp hu
    let F := hfin.toFinset
    have hex : ∀ i : I, ∃ d ∈ D, (⟨a.val i⟩ : UnderlyingOrder α) ≤ ⟨d.val i⟩ := fun i ↦ by
      by_cases hi : i ∈ F
      · let projᵢ : UnderlyingOrder (piQOrder fun _ : I ↦ α) → UnderlyingOrder α :=
          fun d ↦ ⟨d.val i⟩
        have hdirᵢ : DirectedOn (· ≤ ·) (projᵢ '' D) := by
          rintro _ ⟨d₁, hd₁, rfl⟩ _ ⟨d₂, hd₂, rfl⟩
          obtain ⟨d, hd, h₁, h₂⟩ := hdir d₁ hd₁ d₂ hd₂
          exact ⟨projᵢ d, ⟨d, hd, rfl⟩, (underlying_pi_const_le_iff d₁ d).mp h₁ i,
            (underlying_pi_const_le_iff d₂ d).mp h₂ i⟩
        obtain ⟨_, ⟨d, hd, rfl⟩, had⟩ := Order.wayBelow_iff.mp (ha_wb i) ⟨u.val i⟩
          (hne.image projᵢ) hdirᵢ (hu_coord i) ((underlying_pi_const_le_iff y u).mp hyu i)
        exact ⟨d, hd, had⟩
      · obtain ⟨d₀, hd₀⟩ := hne
        have ha_bot : a.val i = botX := by
          by_contra hne_bot; exact hi (hfin.mem_toFinset.mpr hne_bot)
        exact ⟨d₀, hd₀, ha_bot ▸ bot_le_underlying α hcl (d₀.val i)⟩
    choose dSel hdSel_mem hdSel_le using hex
    obtain ⟨d, hd_mem, hd_ge⟩ := finset_directed_ub hne hdir F dSel (fun i _ ↦ hdSel_mem i)
    refine ⟨d, hd_mem, (underlying_pi_const_le_iff a d).mpr fun i ↦ ?_⟩
    by_cases hi : i ∈ F
    · exact (hdSel_le i).trans ((underlying_pi_const_le_iff (dSel i) d).mp (hd_ge i hi) i)
    · have ha_bot : a.val i = botX := by
        by_contra hne_bot; exact hi (hfin.mem_toFinset.mpr hne_bot)
      exact ha_bot ▸ bot_le_underlying α hcl (d.val i)

/-- For any continuous `[0,1]`-lattice `(X, α)` and index type `I`, the product way-below
`[0,1]`-relation satisfies `w(x, y) ≤ ⨅ i : I, w(x i, y i)`. -/
theorem wayBelowRel_piQOrder_le {I : Type v}
    {α : QOrder (Order.TNormQuantale T.toTNorm) X} (hα : IsContinuousUnitLattice α)
    (x y : I → X) :
    wayBelowRel (piQOrder fun _ : I ↦ α)
        (piQOrder_const_isContinuousUnitLattice I hα).isUnitDomain.isDCocomplete x y ≤
      ⨅ i : I, wayBelowRel α hα.isUnitDomain.isDCocomplete (x i) (y i) := by
  let hpi := piQOrder_const_isContinuousUnitLattice I hα
  rw [wayBelowRel_eq_biSup_hom hpi x y]
  refine iSup₂_le fun a hay ↦ le_iInf fun j ↦ ?_
  have haj : Order.WayBelow (⟨a.val j⟩ : UnderlyingOrder α) ⟨y j⟩ :=
    ((wayBelow_underlying_pi_const_iff hα.isCompleteQLattice a ⟨y⟩).mp hay).1 j
  rw [wayBelowRel_eq_biSup_hom hα (x j) (y j), piQOrder_apply]
  exact (iInf_le (fun i : I ↦ α (x i) (a.val i)) j).trans
    (le_iSup₂ (f := fun (b : UnderlyingOrder α) (_ : Order.WayBelow b ⟨y j⟩) ↦ α (x j) b.val)
      ⟨a.val j⟩ haj)

/-- If `x : I → X` equals the bottom element of `X_0` at all but finitely many coordinates, then
`w(x, y) = ⨅ i : I, w(x i, y i)` in `X^I`. -/
theorem wayBelowRel_piQOrder_eq_of_finite_support {I : Type v}
    {α : QOrder (Order.TNormQuantale T.toTNorm) X} (hα : IsContinuousUnitLattice α)
    {x : I → X} (y : I → X)
    (hfin : {i : I | x i ≠ qSetSup α hα.isCompleteQLattice ∅}.Finite) :
    wayBelowRel (piQOrder fun _ : I ↦ α)
        (piQOrder_const_isContinuousUnitLattice I hα).isUnitDomain.isDCocomplete x y =
      ⨅ i : I, wayBelowRel α hα.isUnitDomain.isDCocomplete (x i) (y i) := by
  classical
  let hcl := hα.isCompleteQLattice
  let hpi := piQOrder_const_isContinuousUnitLattice I hα
  let botX : X := qSetSup α hcl ∅
  refine le_antisymm (wayBelowRel_piQOrder_le hα x y) ?_
  rw [← biSup_Iio_eq_self_main (⨅ i : I, wayBelowRel α hα.isUnitDomain.isDCocomplete (x i) (y i)),
    wayBelowRel_eq_biSup_hom hpi x y]
  refine iSup₂_le fun r hr ↦ ?_
  let J : Finset I := hfin.toFinset
  have hx_bot : ∀ {i : I}, i ∉ J → x i = botX := fun {i} hi ↦ by
    by_contra hne; exact hi (hfin.mem_toFinset.mpr hne)
  have hex_b : ∀ i : I, ∃ b : UnderlyingOrder α,
      Order.WayBelow b ⟨y i⟩ ∧ r ≤ α (x i) b.val := fun i ↦ by
    by_cases hi : i ∈ J
    · have hri : r < wayBelowRel α hα.isUnitDomain.isDCocomplete (x i) (y i) :=
        lt_of_lt_of_le hr (iInf_le _ i)
      rw [wayBelowRel_eq_biSup_hom hα (x i) (y i)] at hri
      obtain ⟨b, hby, hrb⟩ := lt_biSup_iff.mp hri
      exact ⟨b, hby, hrb.le⟩
    · refine ⟨⟨botX⟩, bot_wayBelow_underlying α hcl (y i), ?_⟩
      rw [hx_bot hi, hom_qSetSup_empty_eq_top α hcl botX]
      exact le_top
  choose bSel hb_wb hrb using hex_b
  let c : UnderlyingOrder (piQOrder fun _ : I ↦ α) :=
    ⟨fun i ↦ if i ∈ J then (bSel i).val else botX⟩
  have hc_wb : Order.WayBelow c ⟨y⟩ := by
    refine (wayBelow_underlying_pi_const_iff hcl c ⟨y⟩).mpr ⟨fun i ↦ ?_,
      J.finite_toSet.subset fun i hi ↦ ?_⟩
    · simp only [c]
      split_ifs
      · exact hb_wb i
      · exact bot_wayBelow_underlying α hcl (y i)
    · by_contra hiJ
      exact hi (ite_eq_right_iff.mpr fun hmem ↦ (hiJ hmem).elim)
  have hrc : r ≤ piQOrder (fun _ : I ↦ α) x c.val := by
    rw [piQOrder_apply]
    refine le_iInf fun i ↦ ?_
    by_cases hi : i ∈ J
    · simpa [c, hi] using hrb i
    · rw [hx_bot hi, hom_qSetSup_empty_eq_top α hcl _]
      exact le_top
  exact hrc.trans
    (le_iSup₂ (f := fun (b : UnderlyingOrder (piQOrder fun _ : I ↦ α))
      (_ : Order.WayBelow b ⟨y⟩) ↦ piQOrder (fun _ : I ↦ α) x b.val) c hc_wb)

private theorem piQOrder_proj_isQScottContinuous {I : Type v}
    {α : QOrder (Order.TNormQuantale T.toTNorm) X} (hcl : IsCompleteQLattice α) (i : I) :
    IsQScottContinuous (piQOrder fun _ : I ↦ α) α (fun p : I → X ↦ p i) := by
  classical
  let topX : X := qSetInf α hcl ∅
  let g : X → I → X := fun y j ↦ if j = i then y else topX
  have hadj : IsQAdjunction (piQOrder fun _ : I ↦ α) α (fun p : I → X ↦ p i) g :=
    isQAdjunction_iff_eq.mpr fun p y ↦ by
      rw [piQOrder_apply]
      refine le_antisymm (le_iInf fun j ↦ ?_)
        ((iInf_le (fun j : I ↦ α (p j) (g y j)) i).trans_eq (by simp [g]))
      by_cases hji : j = i
      · subst hji; simp [g]
      · simp only [g, topX, hji, ↓reduceIte, hom_qSetInf_empty_eq_top α hcl (p j)]
        exact le_top
  exact hadj.left_isQScottContinuous

private theorem finset_inf_wayBelow_resid_mem_piStrong {I : Type v}
    {α : QOrder (Order.TNormQuantale T.toTNorm) X} (hdom : IsUnitDomain α)
    (x : I → X) (r p : Order.TNormQuantale T.toTNorm) (J : Finset I) :
    (fun z : I → X ↦
      (r ⊓ ⨅ i ∈ J, wayBelowRel α hdom.isDCocomplete (x i) (z i)) ⇨ᵣ p) ∈
      (piStrongCotopology fun _ : I ↦ scottCotopology α).isClosed := by
  classical
  let Q := Order.TNormQuantale T.toTNorm
  let τP := piStrongCotopology (fun _ : I ↦ scottCotopology α)
  have hstrong : τP.IsStrong := piStrongCotopology_isStrong (fun _ : I ↦ scottCotopology α)
  induction J using Finset.induction_on with
  | empty =>
      have heq : (fun z : I → X ↦
          (r ⊓ ⨅ i ∈ (∅ : Finset I), wayBelowRel α hdom.isDCocomplete (x i) (z i)) ⇨ᵣ p) =
          fun _ : I → X ↦ r ⇨ᵣ p := by
        funext z; simp
      rw [heq]
      exact const_mem_of_isStrong hstrong (r ⇨ᵣ p)
  | @insert j s hj ih =>
      have hcoord : (fun z : I → X ↦ wayBelowRel α hdom.isDCocomplete (x j) (z j) ⇨ᵣ p) ∈
          τP.isClosed := by
        have hmem := wayBelowRel_resid_mem_scottCotopology hdom (x j) p
        exact isCotopContinuous_iff.mp
          (piStrongCotopology_proj_continuous (fun _ : I ↦ scottCotopology α) j) _ hmem
      have hfun_eq : (fun z : I → X ↦
          (r ⊓ ⨅ i ∈ insert j s, wayBelowRel α hdom.isDCocomplete (x i) (z i)) ⇨ᵣ p) =
          (fun z : I → X ↦ wayBelowRel α hdom.isDCocomplete (x j) (z j) ⇨ᵣ p) ⊔
            (fun z : I → X ↦
              (r ⊓ ⨅ i ∈ s, wayBelowRel α hdom.isDCocomplete (x i) (z i)) ⇨ᵣ p) := by
        funext z
        rw [Finset.iInf_insert, ← inf_assoc, inf_comm r, inf_assoc, inf_resid_eq_sup_resid,
          Pi.sup_apply]
      rw [hfun_eq]
      exact τP.sup_mem hcoord ih

/-- For every continuous `[0,1]`-lattice `(X, α)` and index type `I`, the Scott `[0,1]`-cotopology
of `X^I` coincides with the strong product cotopology of `(X, σ(α))`. -/
theorem scottCotopology_piQOrder (I : Type v)
    {α : QOrder (Order.TNormQuantale T.toTNorm) X} (hα : IsContinuousUnitLattice α) :
    scottCotopology (piQOrder fun _ : I ↦ α) =
      piStrongCotopology (fun _ : I ↦ scottCotopology α) := by
  classical
  let Q := Order.TNormQuantale T.toTNorm
  let αI := piQOrder (fun _ : I ↦ α)
  let hpi := piQOrder_const_isContinuousUnitLattice I hα
  let hcl := hα.isCompleteQLattice
  let hdom := hα.isUnitDomain
  let botX : X := qSetSup α hcl ∅
  let τP := piStrongCotopology (fun _ : I ↦ scottCotopology α)
  apply QCotopology.ext
  apply Set.Subset.antisymm
  · refine scottCotopology_isClosed_subset_of_subbasis hpi.isUnitDomain fun ψ hψ ↦ ?_
    obtain ⟨x, p, rfl⟩ := mem_scottSubbasisSet_iff.mp hψ
    let Idx := Σ y : I → X, {r : Q // r < wayBelowRel αI hpi.isUnitDomain.isDCocomplete x y}
    have hex_J : ∀ k : Idx, ∃ J : Finset I,
        (∀ i ∈ J, k.2.1 ≤ wayBelowRel α hdom.isDCocomplete (x i) (k.1 i)) ∧
          ∀ (i : I), i ∉ J → ∀ b : X, k.2.1 ≤ α (x i) b := fun ⟨y, r, hry⟩ ↦ by
      rw [wayBelowRel_eq_biSup_wayBelowRel hpi x y] at hry
      obtain ⟨a, hay, hra⟩ := lt_biSup_iff.mp hry
      obtain ⟨ha_wb, hfin_a⟩ := (wayBelow_underlying_pi_const_iff hcl a ⟨y⟩).mp hay
      let J := hfin_a.toFinset
      refine ⟨J, fun i _ ↦ ?_, fun i hiJ b ↦ ?_⟩
      · have hra_i : r ≤ wayBelowRel α hdom.isDCocomplete (x i) (a.val i) :=
          hra.le.trans ((wayBelowRel_piQOrder_le hα x a.val).trans (iInf_le _ i))
        have hay_le : (1 : Q) ≤ α (a.val i) (y i) := by
          let yi : UnderlyingOrder α := ⟨y i⟩
          have h := Order.wayBelow_iff.mp (ha_wb i) (D := ({yi} : Set (UnderlyingOrder α)))
            (u := yi) ⟨yi, rfl⟩
            (by rintro _ rfl _ rfl; exact ⟨yi, rfl, le_rfl, le_rfl⟩)
            isLUB_singleton le_rfl
          rcases h with ⟨d, hd, had⟩
          rw [Set.mem_singleton_iff.mp hd] at had
          exact UnderlyingOrder.le_iff.mp had
        calc r ≤ 1 * wayBelowRel α hdom.isDCocomplete (x i) (a.val i) :=
              hra_i.trans_eq (one_mul _).symm
          _ ≤ α (a.val i) (y i) * wayBelowRel α hdom.isDCocomplete (x i) (a.val i) :=
              mul_le_mul' hay_le le_rfl
          _ ≤ wayBelowRel α hdom.isDCocomplete (x i) (y i) :=
              hom_mul_wayBelowRel_le α hdom.isDCocomplete (x i) (a.val i) (y i)
      · have ha_bot : a.val i = botX := by
          by_contra hne; exact hiJ (hfin_a.mem_toFinset.mpr hne)
        have hra_i : r ≤ α (x i) botX := by
          calc r ≤ wayBelowRel α hdom.isDCocomplete (x i) (a.val i) :=
                hra.le.trans ((wayBelowRel_piQOrder_le hα x a.val).trans (iInf_le _ i))
            _ = wayBelowRel α hdom.isDCocomplete (x i) botX := by rw [ha_bot]
            _ ≤ α (x i) botX := wayBelowRel_le_hom α hdom.isDCocomplete (x i) botX
        have hbot_b : (1 : Q) ≤ α botX b :=
          (hom_qSetSup_empty_eq_top α hcl b).symm ▸ tnormQuantale_one_eq_top.le
        calc r ≤ 1 * α (x i) botX := hra_i.trans_eq (one_mul _).symm
          _ ≤ α botX b * α (x i) botX := mul_le_mul' hbot_b le_rfl
          _ ≤ α (x i) b := α.trans_mul_le (x i) botX b
    choose JSel hJ_eval hJ_out using hex_J
    let lam : Idx → (I → X) → Q := fun k z ↦
      k.2.1 ⊓ ⨅ i ∈ JSel k, wayBelowRel α hdom.isDCocomplete (x i) (z i)
    have hlam_eval : ∀ k : Idx, lam k k.1 = k.2.1 := fun k ↦
      inf_eq_left.mpr (le_iInf₂ fun i hi ↦ hJ_eval k i hi)
    have hlam_le : ∀ (k : Idx) (z : I → X),
        lam k z ≤ wayBelowRel αI hpi.isUnitDomain.isDCocomplete x z := fun k z ↦ by
      let J := JSel k
      let x' : I → X := fun i ↦ if i ∈ J then x i else botX
      have hfin_x' : {i : I | x' i ≠ botX}.Finite :=
        J.finite_toSet.subset fun i hi ↦ by
          by_contra hiJ
          exact hi (ite_eq_right_iff.mpr fun hmem ↦ (hiJ hmem).elim)
      have hlam_x' : lam k z = k.2.1 ⊓ wayBelowRel αI hpi.isUnitDomain.isDCocomplete x' z := by
        rw [wayBelowRel_piQOrder_eq_of_finite_support hα z hfin_x']
        have hinf_eq : (⨅ i : I, wayBelowRel α hdom.isDCocomplete (x' i) (z i)) =
            ⨅ i ∈ J, wayBelowRel α hdom.isDCocomplete (x i) (z i) := by
          refine le_antisymm
            (le_iInf₂ fun i hi ↦ (iInf_le _ i).trans_eq (by simp [x', hi]))
            (le_iInf fun i ↦ ?_)
          by_cases hi : i ∈ J
          · simpa [x', hi] using iInf₂_le (f := fun j (_ : j ∈ J) ↦
              wayBelowRel α hdom.isDCocomplete (x j) (z j)) i hi
          · have htop : wayBelowRel α hdom.isDCocomplete botX (z i) = ⊤ := by
              rw [wayBelowRel_eq_biSup_hom hα botX (z i), eq_top_iff]
              exact (hom_qSetSup_empty_eq_top α hcl botX).symm.trans_le
                (le_iSup₂ (f := fun (b : UnderlyingOrder α) (_ : Order.WayBelow b ⟨z i⟩) ↦
                  α botX b.val) ⟨botX⟩ (bot_wayBelow_underlying α hcl (z i)))
            simp only [x', hi, ↓reduceIte, htop]
            exact le_top
        rw [hinf_eq]
      rw [hlam_x', wayBelowRel_eq_biSup_hom hpi x' z,
        inf_biSup_eq_linear {b : UnderlyingOrder αI | Order.WayBelow b ⟨z⟩} k.2.1,
        wayBelowRel_eq_biSup_hom hpi x z]
      refine iSup₂_mono fun b _ ↦ ?_
      rw [piQOrder_apply, piQOrder_apply]
      refine le_iInf fun i ↦ ?_
      by_cases hi : i ∈ J
      · refine inf_le_right.trans ((iInf_le (fun j : I ↦ α (x' j) (b.val j)) i).trans_eq ?_)
        simp [x', hi]
      · exact inf_le_left.trans (hJ_out k i hi (b.val i))
    have hw_eq : ∀ z : I → X,
        wayBelowRel αI hpi.isUnitDomain.isDCocomplete x z = ⨆ k : Idx, lam k z := fun z ↦ by
      refine le_antisymm ?_ (iSup_le fun k ↦ hlam_le k z)
      rw [← biSup_Iio_eq_self_main (wayBelowRel αI hpi.isUnitDomain.isDCocomplete x z)]
      refine iSup₂_le fun r hrz ↦ ?_
      let k : Idx := ⟨z, ⟨r, hrz⟩⟩
      exact (hlam_eval k).symm.trans_le (le_iSup (fun m : Idx ↦ lam m z) k)
    have hfun_eq : (fun z : I → X ↦ wayBelowRel αI hpi.isUnitDomain.isDCocomplete x z ⇨ᵣ p) =
        ⨅ k : Idx, fun z : I → X ↦ lam k z ⇨ᵣ p := by
      funext z
      rw [hw_eq z, iSup_rightMulResiduation, iInf_apply]
    rw [hfun_eq]
    exact τP.iInf_mem fun k ↦
      finset_inf_wayBelow_resid_mem_piStrong hdom x k.2.1 p (JSel k)
  · have hid_cont : IsCotopContinuous (scottCotopology αI) τP _root_.id :=
      (isCotopContinuous_piStrongCotopology_iff (scottCotopology_isStrong αI)
        (fun _ : I ↦ scottCotopology α)).mpr fun i ↦
        (piQOrder_proj_isQScottContinuous hcl i).isCotopContinuous_scottCotopology
    intro φ hφ
    exact isCotopContinuous_iff.mp hid_cont φ hφ

/-- For every continuous `[0,1]`-lattice `(X, α)` and index type `I`, the Scott `[0,1]`-approach
functor preserves the power `X^I` (`Σ(X^I) = (Σ X)^I`). -/
theorem scottApproach_piQOrder (I : Type v)
    {α : QOrder (Order.TNormQuantale T.toTNorm) X} (hα : IsContinuousUnitLattice α) :
    scottApproach (piQOrder fun _ : I ↦ α) =
      piApproachSpace (fun _ : I ↦ scottApproach α) := by
  rw [scottApproach_def, scottCotopology_piQOrder I hα, piApproachSpace_def]
  simp only [approachToCotop_scottApproach]

/-- The Scott `[0,1]`-cotopology on `([0,1], α_R)^I` coincides with the cotopology of `K^I`. -/
theorem scottCotopology_piQOrder_alphaR (T : Order.ContinuousTNorm) (I : Type u) :
    scottCotopology (piQOrder fun _ : I ↦ alphaR (Order.TNormQuantale T.toTNorm)) =
      approachToCotop (powerSpaceK T I) := by
  rw [scottCotopology_piQOrder I (alphaR_isContinuousUnitLattice T), powerSpaceK_def,
    approachToCotop_piApproachSpace]
  simp only [scottCotopology_alphaR_eq_approachToCotop_spaceK T]

/-- For every index type `I`, `Σ(([0,1], α_R)^I) = K^I`. -/
@[simp] theorem scottApproach_piQOrder_alphaR (T : Order.ContinuousTNorm) (I : Type u) :
    scottApproach (piQOrder fun _ : I ↦ alphaR (Order.TNormQuantale T.toTNorm)) =
      powerSpaceK T I := by
  rw [scottApproach_piQOrder I (alphaR_isContinuousUnitLattice T), powerSpaceK_def]
  simp only [scottApproach_alphaR_eq_spaceK T]

end ProductWayBelowAndScott

/-! ### Main Theorem 1: Structure of separated injective `[0,1]`-approach spaces -/

section MainTheoremOne

variable {T : Order.ContinuousTNorm} {X : Type u}

private theorem scottContinuous_of_retract_endomorphism {P Q' : Type*}
    [Preorder P] [Preorder Q'] (hsepP : ∀ ⦃a b : P⦄, a ≤ b → b ≤ a → a = b)
    (s₀ : P →o Q') (r₀ : Q' →o P)
    (hrs : ∀ x : P, r₀ (s₀ x) = x) (hsr_sc : ScottContinuous (s₀.comp r₀))
    (hsupp : ∀ D : Set P, D.Nonempty → DirectedOn (· ≤ ·) D →
      ∃ v : Q', IsLUB (s₀ '' D) v) :
    ScottContinuous s₀ ∧ ScottContinuous r₀ := by
  have hr_sc : ScottContinuous r₀ := by
    intro D hDne hDdir u hu
    refine ⟨?_, fun y hy ↦ ?_⟩
    · rintro _ ⟨d, hd, rfl⟩
      exact r₀.monotone (hu.1 hd)
    · have hsr_ub : s₀ y ∈ upperBounds ((s₀.comp r₀) '' D) := by
        rintro _ ⟨d, hd, rfl⟩
        exact s₀.monotone (hy ⟨d, hd, rfl⟩)
      have hsr_le : s₀ (r₀ u) ≤ s₀ y := (hsr_sc hDne hDdir hu).2 hsr_ub
      calc r₀ u = r₀ (s₀ (r₀ u)) := (hrs (r₀ u)).symm
        _ ≤ r₀ (s₀ y) := r₀.monotone hsr_le
        _ = y := hrs y
  refine ⟨?_, hr_sc⟩
  intro D hDne hDdir x hx
  obtain ⟨v, hv_lub⟩ := hsupp D hDne hDdir
  have hsD_ne : (s₀ '' D).Nonempty := hDne.image s₀
  have hsD_dir : DirectedOn (· ≤ ·) (s₀ '' D) := hDdir.mono_comp s₀.monotone
  have hrv_lub : IsLUB (r₀ '' (s₀ '' D)) (r₀ v) := hr_sc hsD_ne hsD_dir hv_lub
  have himg_D : r₀ '' (s₀ '' D) = D := by
    rw [Set.image_image]
    ext d
    simp only [Set.mem_image, hrs]
    exact ⟨fun ⟨d', hd', h⟩ ↦ h ▸ hd', fun hd ↦ ⟨d, hd, rfl⟩⟩
  rw [himg_D] at hrv_lub
  have hrv_eq : r₀ v = x := hsepP (hrv_lub.2 hx.1) (hx.2 hrv_lub.1)
  have hsrv_lub : IsLUB ((s₀.comp r₀) '' (s₀ '' D)) (s₀ (r₀ v)) :=
    hsr_sc hsD_ne hsD_dir hv_lub
  have himg_sD : (s₀.comp r₀) '' (s₀ '' D) = s₀ '' D := by
    rw [Set.image_image]
    ext w
    simp only [Set.mem_image, OrderHom.comp_coe, Function.comp_apply, hrs]
  rw [himg_sD, hrv_eq] at hsrv_lub
  exact hsrv_lub

private theorem exists_scottRetract_and_eq_of_isInjective
    {δ : QApproachSpace (Order.TNormQuantale T.toTNorm) X}
    (hsep : δ.IsSeparated) (hinj : δ.IsInjective) :
    (∃ (I : Type u) (s : X → I → Order.TNormQuantale T.toTNorm)
        (r : (I → Order.TNormQuantale T.toTNorm) → X),
        IsQScottContinuous (specQOrder δ)
          (piQOrder fun _ : I ↦ alphaR (Order.TNormQuantale T.toTNorm)) s ∧
        IsQScottContinuous
          (piQOrder fun _ : I ↦ alphaR (Order.TNormQuantale T.toTNorm)) (specQOrder δ) r ∧
        ∀ x : X, r (s x) = x) ∧
      IsContinuousUnitLattice (specQOrder δ) ∧
      δ = scottApproach (specQOrder δ) := by
  let Q := Order.TNormQuantale T.toTNorm
  obtain ⟨I, s, r, hs_app, hr_app, hrs⟩ := (isInjective_iff_retract_powerSpaceK T hsep).mp hinj
  let αX := specQOrder δ
  let αI := piQOrder (fun _ : I ↦ alphaR Q)
  have hαI : IsContinuousUnitLattice αI :=
    piQOrder_const_isContinuousUnitLattice I (alphaR_isContinuousUnitLattice T)
  have hs_ord : IsQOrderPreserving αX αI s := by
    have h := hs_app.isQOrderPreserving
    rwa [specQOrder_powerSpaceK T I] at h
  have hr_ord : IsQOrderPreserving αI αX r := by
    have h := hr_app.isQOrderPreserving
    rwa [specQOrder_powerSpaceK T I] at h
  have hCL_X : IsCompleteQLattice αX :=
    retract_isCompleteQLattice hαI.isCompleteQLattice hs_ord hr_ord hrs
  have hsr_app : IsApproachContinuous (scottApproach αI) (scottApproach αI) (s ∘ r) := by
    rw [scottApproach_piQOrder_alphaR T I]
    exact hs_app.comp hr_app
  have hsr_qsc : IsQScottContinuous αI αI (s ∘ r) :=
    isQScottContinuous_iff_isApproachContinuous_scottApproach.mpr hsr_app
  have hsr_sc0 : ScottContinuous (UnderlyingOrder.mapOrderHom (s ∘ r) (hs_ord.comp hr_ord)) :=
    (isQScottContinuous_iff_scottContinuous hαI.isCompleteQLattice hαI.isCompleteQLattice
      (hs_ord.comp hr_ord)).mp hsr_qsc
  let s₀ := UnderlyingOrder.mapOrderHom s hs_ord
  let r₀ := UnderlyingOrder.mapOrderHom r hr_ord
  have hcomp_eq : s₀.comp r₀ = UnderlyingOrder.mapOrderHom (s ∘ r) (hs_ord.comp hr_ord) := by
    ext p; simp [s₀, r₀]
  have hsupp : ∀ D : Set (UnderlyingOrder αX), D.Nonempty → DirectedOn (· ≤ ·) D →
      ∃ v : UnderlyingOrder αI, IsLUB (s₀ '' D) v := fun D _ _ ↦ by
    let vX := qSetSup αI hαI.isCompleteQLattice (UnderlyingOrder.val '' (s₀ '' D))
    refine ⟨⟨vX⟩, ⟨?_, ?_⟩⟩
    · rintro _ ⟨d, hd, rfl⟩
      exact UnderlyingOrder.le_iff.mpr <| by
        have hself := αI.refl_ge_one vX
        rw [hom_qSetSup] at hself
        exact hself.trans (iInf_le_of_le (s₀ d).val <| iInf_le _ ⟨s₀ d, ⟨d, hd, rfl⟩, rfl⟩)
    · intro z hz
      rw [UnderlyingOrder.le_iff, hom_qSetSup]
      refine le_iInf₂ fun y hy ↦ ?_
      rcases hy with ⟨_, ⟨d, hd, rfl⟩, rfl⟩
      exact UnderlyingOrder.le_iff.mp (hz (Set.mem_image_of_mem s₀ hd))
  have hsepP : ∀ ⦃a b : UnderlyingOrder αX⦄, a ≤ b → b ≤ a → a = b := fun a b hab hba ↦
    UnderlyingOrder.ext (QOrder.isSeparated_iff.mp hCL_X.isSeparated
      (UnderlyingOrder.le_iff.mp hab) (UnderlyingOrder.le_iff.mp hba))
  have hsc_pair := scottContinuous_of_retract_endomorphism hsepP s₀ r₀
    (fun x ↦ UnderlyingOrder.ext (by simp [s₀, r₀, hrs x.val]))
    (hcomp_eq.symm ▸ hsr_sc0) hsupp
  have hs_qsc : IsQScottContinuous αX αI s :=
    (isQScottContinuous_iff_scottContinuous hCL_X hαI.isCompleteQLattice hs_ord).mpr hsc_pair.1
  have hr_qsc : IsQScottContinuous αI αX r :=
    (isQScottContinuous_iff_scottContinuous hαI.isCompleteQLattice hCL_X hr_ord).mpr hsc_pair.2
  have hConLat_X : IsContinuousUnitLattice αX :=
    retract_isContinuousUnitLattice hαI hs_qsc hr_qsc hrs
  have hs_sig : IsApproachContinuous (scottApproach αX) (powerSpaceK T I) s := by
    rw [← scottApproach_piQOrder_alphaR T I]
    exact hs_qsc.isApproachContinuous_scottApproach
  have hr_sig : IsApproachContinuous (powerSpaceK T I) (scottApproach αX) r := by
    rw [← scottApproach_piQOrder_alphaR T I]
    exact hr_qsc.isApproachContinuous_scottApproach
  have hid_eq : r ∘ s = _root_.id := funext hrs
  have hid₁ : IsApproachContinuous δ (scottApproach αX) _root_.id :=
    hid_eq ▸ (hr_sig.comp hs_app)
  have hid₂ : IsApproachContinuous (scottApproach αX) δ _root_.id :=
    hid_eq ▸ (hr_app.comp hs_sig)
  exact ⟨⟨I, s, r, hs_qsc, hr_qsc, hrs⟩, hConLat_X, eq_of_id_isApproachContinuous hid₁ hid₂⟩

/-- **Main Structure Theorem**: If `(X, δ)` is a separated injective `[0,1]`-approach space over a
continuous t-norm `T`, then its specialization `[0,1]`-order `Ω(δ)` is a continuous `[0,1]`-lattice
and `δ = Σ(Ω(δ))`. -/
theorem isContinuousUnitLattice_and_eq_scottApproach_of_isInjective
    {δ : QApproachSpace (Order.TNormQuantale T.toTNorm) X}
    (hsep : δ.IsSeparated) (hinj : δ.IsInjective) :
    IsContinuousUnitLattice (specQOrder δ) ∧ δ = scottApproach (specQOrder δ) :=
  (exists_scottRetract_and_eq_of_isInjective hsep hinj).2

theorem isContinuousUnitLattice_specQOrder_of_isInjective
    {δ : QApproachSpace (Order.TNormQuantale T.toTNorm) X}
    (hsep : δ.IsSeparated) (hinj : δ.IsInjective) :
    IsContinuousUnitLattice (specQOrder δ) :=
  (isContinuousUnitLattice_and_eq_scottApproach_of_isInjective hsep hinj).1

theorem eq_scottApproach_specQOrder_of_isInjective
    {δ : QApproachSpace (Order.TNormQuantale T.toTNorm) X}
    (hsep : δ.IsSeparated) (hinj : δ.IsInjective) :
    δ = scottApproach (specQOrder δ) :=
  (isContinuousUnitLattice_and_eq_scottApproach_of_isInjective hsep hinj).2

/-- A separated `[0,1]`-approach space `(X, δ)` is injective if and only if `Ω(δ)` is a retract of
some power `([0,1], α_R)^I` in `[0,1]-Ord^↑` and `δ = Σ(Ω(δ))`. -/
theorem isInjective_iff_retract_piQOrder_alphaR_and_eq_scottApproach
    {δ : QApproachSpace (Order.TNormQuantale T.toTNorm) X} (hsep : δ.IsSeparated) :
    δ.IsInjective ↔
      (∃ (I : Type u) (s : X → I → Order.TNormQuantale T.toTNorm)
          (r : (I → Order.TNormQuantale T.toTNorm) → X),
          IsQScottContinuous (specQOrder δ)
            (piQOrder fun _ : I ↦ alphaR (Order.TNormQuantale T.toTNorm)) s ∧
          IsQScottContinuous
            (piQOrder fun _ : I ↦ alphaR (Order.TNormQuantale T.toTNorm)) (specQOrder δ) r ∧
          ∀ x : X, r (s x) = x) ∧
        δ = scottApproach (specQOrder δ) := by
  constructor
  · intro hinj
    obtain ⟨hret, _, heq⟩ := exists_scottRetract_and_eq_of_isInjective hsep hinj
    exact ⟨hret, heq⟩
  · rintro ⟨⟨I, s, r, hs_qsc, hr_qsc, hrs⟩, hδ_eq⟩
    have hs_app : IsApproachContinuous (scottApproach (specQOrder δ)) (powerSpaceK T I) s := by
      rw [← scottApproach_piQOrder_alphaR T I]
      exact hs_qsc.isApproachContinuous_scottApproach
    have hr_app : IsApproachContinuous (powerSpaceK T I) (scottApproach (specQOrder δ)) r := by
      rw [← scottApproach_piQOrder_alphaR T I]
      exact hr_qsc.isApproachContinuous_scottApproach
    rw [hδ_eq]
    exact QApproachSpace.IsInjective.of_retract (powerSpaceK_isInjective T I) hs_app hr_app hrs

end MainTheoremOne

/-! ### Main Theorem 2: Injectivity of `Σ([0,1], α_L)` and characterization of Łukasiewicz -/

section MainTheoremTwo

private theorem lukasiewicz_resid_zero (u : unitInterval) :
    TNorm.lukasiewicz.resid u 0 = unitInterval.symm u := by
  apply le_antisymm
  · have hmul : TNorm.lukasiewicz (TNorm.lukasiewicz.resid u 0) u ≤ 0 :=
      TNorm.isResiduated_lukasiewicz.resid_mul_le u 0
    have hcoe : (TNorm.lukasiewicz (TNorm.lukasiewicz.resid u 0) u : ℝ) ≤ 0 :=
      Subtype.coe_le_coe.mpr hmul
    rw [← ResiduatedTNorm.lukasiewicz_toTNorm, ResiduatedTNorm.coe_toTNorm,
      ResiduatedTNorm.coe_lukasiewicz] at hcoe
    have hsum : ((TNorm.lukasiewicz.resid u 0 : unitInterval) : ℝ) + (u : ℝ) - 1 ≤ 0 :=
      (le_max_right 0 _).trans hcoe
    exact Subtype.coe_le_coe.mp (by change _ ≤ 1 - (u : ℝ); linarith)
  · apply TNorm.lukasiewicz.le_resid_of_mul_le
    refine Subtype.coe_le_coe.mp ?_
    rw [← ResiduatedTNorm.lukasiewicz_toTNorm, ResiduatedTNorm.coe_toTNorm,
      ResiduatedTNorm.coe_lukasiewicz]
    change max 0 ((1 - (u : ℝ)) + (u : ℝ) - 1) ≤ (0 : ℝ)
    simp

private theorem double_neg_of_isIso_lukasiewicz {T : Order.ContinuousTNorm}
    (hIso : TNorm.lukasiewicz.IsIso T.toTNorm)
    (x : Order.TNormQuantale T.toTNorm) :
    (x ⇨ᵣ (⊥ : Order.TNormQuantale T.toTNorm)) ⇨ᵣ (⊥ : Order.TNormQuantale T.toTNorm) = x := by
  obtain ⟨φ, hφ⟩ := TNorm.isIso_iff.mp hIso
  have hφ0 : φ 0 = 0 := le_antisymm (φ.le_symm_apply.mp unitInterval.nonneg') unitInterval.nonneg'
  let u : unitInterval := φ.symm x.val
  have hxu : φ u = x.val := φ.apply_symm_apply x.val
  have h1 : (x ⇨ᵣ (⊥ : Order.TNormQuantale T.toTNorm)).val = φ (unitInterval.symm u) := by
    rw [Order.TNormQuantale.val_rightMulResiduation T.toResiduatedTNorm,
      ResiduatedTNorm.resid_apply, Order.TNormQuantale.val_bot, ← hxu, ← hφ0,
      ← TNorm.map_resid_of_intertwine φ hφ u 0, lukasiewicz_resid_zero]
  apply Order.TNormQuantale.ext
  rw [Order.TNormQuantale.val_rightMulResiduation T.toResiduatedTNorm,
    ResiduatedTNorm.resid_apply, Order.TNormQuantale.val_bot, h1, ← hφ0,
    ← TNorm.map_resid_of_intertwine φ hφ (unitInterval.symm u) 0, lukasiewicz_resid_zero,
    unitInterval.symm_symm, hxu]

private theorem neg_isQAdjunction_of_isIso_lukasiewicz {T : Order.ContinuousTNorm}
    (hIso : TNorm.lukasiewicz.IsIso T.toTNorm) :
    IsQAdjunction (alphaL (Order.TNormQuantale T.toTNorm))
      (alphaR (Order.TNormQuantale T.toTNorm))
      (fun x ↦ x ⇨ᵣ ⊥) (fun y ↦ y ⇨ᵣ ⊥) ∧
    IsQAdjunction (alphaR (Order.TNormQuantale T.toTNorm))
      (alphaL (Order.TNormQuantale T.toTNorm))
      (fun y ↦ y ⇨ᵣ ⊥) (fun x ↦ x ⇨ᵣ ⊥) := by
  have hdn := double_neg_of_isIso_lukasiewicz hIso
  refine ⟨isQAdjunction_iff_eq.mpr fun x y ↦ ?_, isQAdjunction_iff_eq.mpr fun y x ↦ ?_⟩
  · rw [alphaR_apply, alphaL_apply]
    exact rightMulResiduation_swap_main y x ⊥
  · rw [alphaL_apply, alphaR_apply]
    calc (y ⇨ᵣ ⊥) ⇨ᵣ x
        = (y ⇨ᵣ ⊥) ⇨ᵣ ((x ⇨ᵣ ⊥) ⇨ᵣ ⊥) := by rw [hdn x]
      _ = (x ⇨ᵣ ⊥) ⇨ᵣ ((y ⇨ᵣ ⊥) ⇨ᵣ ⊥) := rightMulResiduation_swap_main (y ⇨ᵣ ⊥) (x ⇨ᵣ ⊥) ⊥
      _ = (x ⇨ᵣ ⊥) ⇨ᵣ y := by rw [hdn y]

private theorem product_resid_zero_of_pos {u : unitInterval} (hu : 0 < u) :
    TNorm.product.resid u 0 = 0 := by
  refine le_antisymm ?_ unitInterval.nonneg'
  have hmul : TNorm.product (TNorm.product.resid u 0) u ≤ 0 :=
    TNorm.isResiduated_product.resid_mul_le u 0
  have hcoe : ((TNorm.product.resid u 0 : unitInterval) : ℝ) * (u : ℝ) ≤ 0 := by
    simpa only [← ResiduatedTNorm.product_toTNorm, ResiduatedTNorm.coe_toTNorm,
      ResiduatedTNorm.coe_product, Set.Icc.coe_zero] using Subtype.coe_le_coe.mpr hmul
  have hu_pos : (0 : ℝ) < (u : ℝ) := Subtype.coe_lt_coe.mpr hu
  have hle0 : ((TNorm.product.resid u 0 : unitInterval) : ℝ) ≤ 0 :=
    nonpos_of_mul_nonpos_left hcoe hu_pos
  exact Subtype.coe_le_coe.mp hle0

private theorem exists_idempotent_interval_of_conditionS_not_lukasiewicz
    {T : Order.ContinuousTNorm} (hS : SatisfiesConditionS T)
    (hNotLuk : ¬ TNorm.lukasiewicz.IsIso T.toTNorm) :
    ∃ p q : Order.TNormQuantale T.toTNorm,
      p < q ∧ p * p = p ∧ q * q = q ∧ ∀ x ∈ Set.Ioo p q, x ⇨ᵣ p = p := by
  let Q := Order.TNormQuantale T.toTNorm
  have hprod_case : ∀ {aMinus aPlus : unitInterval},
      T.toTNorm.IsComponentIso aMinus aPlus TNorm.product →
      ∃ p q : Q, p < q ∧ p * p = p ∧ q * q = q ∧ ∀ x ∈ Set.Ioo p q, x ⇨ᵣ p = p := by
    intro aMinus aPlus hcomp
    obtain ⟨hab, haM, haP, φ, hφ⟩ := TNorm.isComponentIso_iff.mp hcomp
    let p : Q := ⟨aMinus⟩
    let q : Q := ⟨aPlus⟩
    have hpq : p < q := Order.TNormQuantale.val_lt_val_iff.mp hab
    refine ⟨p, q, hpq, (quantale_mul_self_eq_iff p).mpr haM,
      (quantale_mul_self_eq_iff q).mpr haP, fun x ⟨hpx, hxq⟩ ↦ ?_⟩
    have hx_mem : x.val ∈ Set.Icc aMinus aPlus :=
      ⟨(Order.TNormQuantale.val_lt_val_iff.mpr hpx).le,
        (Order.TNormQuantale.val_lt_val_iff.mpr hxq).le⟩
    let u : unitInterval := φ.symm ⟨x.val, hx_mem⟩
    have hφu : (φ u).1 = x.val := congrArg Subtype.val (φ.apply_symm_apply ⟨x.val, hx_mem⟩)
    have hφ0 : (φ 0).1 = aMinus :=
      congrArg Subtype.val (TNorm.componentOrderIso_zero hab.le φ)
    have hu_pos : 0 < u := by
      rw [← φ.lt_iff_lt, ← Subtype.coe_lt_coe, hφ0, hφu]
      exact Order.TNormQuantale.val_lt_val_iff.mpr hpx
    apply Order.TNormQuantale.ext
    rw [Order.TNormQuantale.val_rightMulResiduation T.toResiduatedTNorm,
      ResiduatedTNorm.resid_apply]
    change T.toTNorm.resid x.val aMinus = aMinus
    calc T.toTNorm.resid x.val aMinus
        = T.resid (φ u).1 (φ 0).1 := by rw [T.resid_apply, hφu, hφ0]
      _ = (φ (TNorm.product.resid u 0)).1 :=
          T.resid_componentOrderIso_of_lt TNorm.isResiduated_product haP φ hφ hu_pos
      _ = (φ 0).1 := by rw [product_resid_zero_of_pos hu_pos]
      _ = aMinus := hφ0
  by_cases hall_idemp : ∀ a : unitInterval, T.toTNorm a a = a
  · refine ⟨⊥, ⊤, bot_lt_top,
      (quantale_mul_self_eq_iff ⊥).mpr (hall_idemp _),
      (quantale_mul_self_eq_iff ⊤).mpr (hall_idemp _), fun x ⟨hpx, _⟩ ↦ ?_⟩
    exact resid_eq_of_lt_idempotent_le ((quantale_mul_self_eq_iff x).mpr (hall_idemp x.val))
      hpx le_rfl
  · push Not at hall_idemp
    obtain ⟨a, ha⟩ := hall_idemp
    by_cases hex_pos : ∃ b : unitInterval,
        T.toTNorm b b ≠ b ∧ 0 < T.toTNorm.lowerIdempotent b
    · obtain ⟨b, hb, hb0⟩ := hex_pos
      exact hprod_case ((satisfiesConditionS_iff_componentIso_product T).mp hS b hb hb0)
    · push Not at hex_pos
      have ha_low0 : T.toTNorm.lowerIdempotent a = 0 :=
        le_antisymm (hex_pos a ha) unitInterval.nonneg'
      let e : unitInterval := T.toTNorm.upperIdempotent a
      have he_idemp : T.toTNorm e e = e := T.idempotent_upperIdempotent a
      have ha_lt_e : a < e := T.self_lt_upperIdempotent ha
      have h0_lt_e : 0 < e := lt_of_le_of_lt unitInterval.nonneg' ha_lt_e
      rcases lt_or_eq_of_le (show e ≤ (1 : unitInterval) from e.2.2) with he_lt1 | he_eq1
      · let p : Q := ⟨e⟩
        have hp_lt_top : p < (⊤ : Q) := by
          rw [← Order.TNormQuantale.val_lt_val_iff, Order.TNormQuantale.val_top]
          exact he_lt1
        refine ⟨p, ⊤, hp_lt_top, (quantale_mul_self_eq_iff p).mpr he_idemp,
          (quantale_mul_self_eq_iff ⊤).mpr (T.toTNorm.one_left 1),
          fun x ⟨hpx, _⟩ ↦ ?_⟩
        have hx_idemp : T.toTNorm x.val x.val = x.val := by
          by_contra hx_not
          have he_le_low : e ≤ T.toTNorm.lowerIdempotent x.val :=
            TNorm.le_lowerIdempotent_of_idempotent he_idemp
              (Order.TNormQuantale.val_lt_val_iff.mpr hpx).le
          exact not_lt_of_ge (hex_pos x.val hx_not) (h0_lt_e.trans_le he_le_low)
        exact resid_eq_of_lt_idempotent_le ((quantale_mul_self_eq_iff x).mpr hx_idemp)
          hpx le_rfl
      · have hms := T.mostert_shields ha
        rw [ha_low0, show T.toTNorm.upperIdempotent a = 1 from he_eq1] at hms
        rcases hms with hluk | hprod
        · exact absurd (TNorm.isComponentIso_zero_one_iff_isIso.mp hluk) hNotLuk
        · exact hprod_case hprod

/-- The Scott `[0,1]`-approach space `Σ([0,1], α_L)` is injective if and only if the continuous
t-norm `T` is isomorphic to the Łukasiewicz t-norm. -/
theorem isInjective_scottApproach_alphaL_iff (T : Order.ContinuousTNorm) :
    (scottApproach (alphaL (Order.TNormQuantale T.toTNorm))).IsInjective ↔
      TNorm.lukasiewicz.IsIso T.toTNorm := by
  classical
  let Q := Order.TNormQuantale T.toTNorm
  have hself : ∀ a : Q, a ⇨ᵣ a = 1 := fun a ↦
    le_antisymm (le_top.trans_eq tnormQuantale_one_eq_top.symm)
      (rightMulResiduation_self_ge_one a)
  constructor
  · intro hinj
    by_contra hNotLuk
    have hsepL : (scottApproach (alphaL Q)).IsSeparated :=
      (scottApproach_isSeparated_iff (alphaL Q)).mpr (alphaL_isSeparated Q)
    have hCL_L : IsContinuousUnitLattice (alphaL Q) := by
      have h := isContinuousUnitLattice_specQOrder_of_isInjective hsepL hinj
      rwa [specQOrder_scottApproach] at h
    have hS : SatisfiesConditionS T := (isContinuousUnitLattice_alphaL_iff T).mp hCL_L
    obtain ⟨p, q, hpq, _, hq_id, hIoo_resid⟩ :=
      exists_idempotent_interval_of_conditionS_not_lukasiewicz hS hNotLuk
    let S : Set Q := {p, q}
    let f : S → Q := fun z ↦ if z.1 = p then q else p
    have hmemS : ∀ z : S, z.1 = p ∨ z.1 = q := fun z ↦ by
      rcases Set.mem_insert_iff.mp z.2 with h | h
      · exact Or.inl h
      · exact Or.inr (Set.mem_singleton_iff.mp h)
    have hcard : ∀ x y z : S, x = y ∨ x = z ∨ y = z := fun x y z ↦ by
      rcases hmemS x with hx | hx <;> rcases hmemS y with hy | hy <;>
          rcases hmemS z with hz | hz
      · exact Or.inl (Subtype.ext (hx.trans hy.symm))
      · exact Or.inl (Subtype.ext (hx.trans hy.symm))
      · exact Or.inr (Or.inl (Subtype.ext (hx.trans hz.symm)))
      · exact Or.inr (Or.inr (Subtype.ext (hy.trans hz.symm)))
      · exact Or.inr (Or.inr (Subtype.ext (hy.trans hz.symm)))
      · exact Or.inr (Or.inl (Subtype.ext (hx.trans hz.symm)))
      · exact Or.inl (Subtype.ext (hx.trans hy.symm))
      · exact Or.inl (Subtype.ext (hx.trans hy.symm))
    have hf_ord : IsQOrderPreserving (specQOrder (subspaceApproach (spaceK Q) S))
        (specQOrder (scottApproach (alphaL Q))) f := by
      rw [specQOrder_scottApproach]
      refine isQOrderPreserving_iff.mpr fun u v ↦ ?_
      rw [specQOrder_subspaceApproach_apply, specQOrder_spaceK, alphaR_apply, alphaL_apply]
      have hp_ne_q : p ≠ q := hpq.ne
      rcases hmemS u with hu | hu <;> rcases hmemS v with hv | hv
      · simp [f, hu, hv, hself]
      · simp [f, hu, hv, hp_ne_q.symm]
      · simp [f, hu, hv, hp_ne_q.symm]
      · simp [f, hu, hv, hp_ne_q.symm, hself]
    have hf_cont : IsApproachContinuous (subspaceApproach (spaceK Q) S)
        (scottApproach (alphaL Q)) f := by
      rw [eq_alexandroffApproach_specQOrder_of_card_le_two (subspaceApproach (spaceK Q) S) hcard]
      exact isApproachContinuous_alexandroffApproach_iff.mpr hf_ord
    rw [QApproachSpace.isInjective_def] at hinj
    obtain ⟨fBar, hfBar_app, hfBar_ext⟩ := hinj (spaceK Q) S f hf_cont
    have hfBar_p : fBar p = q := by
      have h := hfBar_ext ⟨p, Set.mem_insert p {q}⟩
      simpa [f] using h
    have hfBar_q : fBar q = p := by
      have h := hfBar_ext ⟨q, Set.mem_insert_of_mem p (Set.mem_singleton q)⟩
      simpa [f, hpq.ne.symm] using h
    have hfBar_qsc : IsQScottContinuous (alphaR Q) (alphaL Q) fBar := by
      rw [isQScottContinuous_iff_isApproachContinuous_scottApproach,
        scottApproach_alphaR_eq_spaceK T]
      exact hfBar_app
    have hfBar_bound : ∀ x ∈ Set.Ioo p q, fBar x ≤ p := fun x ⟨hpx, hxq⟩ ↦ by
      have hrel := isQOrderPreserving_iff.mp hfBar_qsc.isQOrderPreserving x q
      rw [alphaR_apply, alphaL_apply, hfBar_q,
        resid_eq_of_lt_idempotent_le hq_id hxq le_rfl] at hrel
      have hmul : x * fBar x ≤ p := by
        rw [mul_comm]
        exact mul_le_iff_le_rightMulResiduation.mpr hrel
      exact (mul_le_iff_le_rightMulResiduation.mp hmul).trans_eq
        (hIoo_resid x ⟨hpx, hxq⟩)
    let _instR : CompleteLattice (UnderlyingOrder (alphaR Q)) :=
      UnderlyingOrder.completeLatticeOfIsCompleteQLattice (alphaR_isCompleteQLattice Q)
    let _instL : CompleteLattice (UnderlyingOrder (alphaL Q)) :=
      UnderlyingOrder.completeLatticeOfIsCompleteQLattice (alphaL_isCompleteQLattice Q)
    have hscott : ScottContinuous
        (UnderlyingOrder.mapOrderHom fBar hfBar_qsc.isQOrderPreserving) :=
      (isQScottContinuous_iff_scottContinuous (alphaR_isCompleteQLattice Q)
        (alphaL_isCompleteQLattice Q) hfBar_qsc.isQOrderPreserving).mp hfBar_qsc
    let D : Set (UnderlyingOrder (alphaR Q)) := {u | u.val ∈ Set.Ioo p q}
    have hD_ne : D.Nonempty := by
      obtain ⟨m, hpm, hmq⟩ := exists_between (Order.TNormQuantale.val_lt_val_iff.mpr hpq)
      exact ⟨⟨⟨m⟩⟩, Order.TNormQuantale.val_lt_val_iff.mp hpm,
        Order.TNormQuantale.val_lt_val_iff.mp hmq⟩
    have hD_dir : DirectedOn (· ≤ ·) D := fun u₁ ⟨hpu₁, hu₁q⟩ u₂ ⟨hpu₂, hu₂q⟩ ↦ by
      refine ⟨⟨u₁.val ⊓ u₂.val⟩, ⟨lt_inf_iff.mpr ⟨hpu₁, hpu₂⟩, inf_le_left.trans_lt hu₁q⟩,
        ?_, ?_⟩
      · change u₁ ≤ ⟨u₁.val ⊓ u₂.val⟩
        rw [UnderlyingOrder.le_iff, alphaR_apply, one_le_rightMulResiduation_iff]
        exact inf_le_left
      · change u₂ ≤ ⟨u₁.val ⊓ u₂.val⟩
        rw [UnderlyingOrder.le_iff, alphaR_apply, one_le_rightMulResiduation_iff]
        exact inf_le_right
    have hD_lub : IsLUB D ⟨p⟩ := by
      constructor
      · intro u ⟨hpu, _⟩
        rw [UnderlyingOrder.le_iff, alphaR_apply, one_le_rightMulResiduation_iff]
        exact hpu.le
      · intro b hb
        rw [UnderlyingOrder.le_iff, alphaR_apply, one_le_rightMulResiduation_iff]
        by_contra! hpb
        let r := b.val ⊓ q
        have hpr : p < r := lt_inf_iff.mpr ⟨hpb, hpq⟩
        obtain ⟨m, hpm, hmr⟩ := exists_between (Order.TNormQuantale.val_lt_val_iff.mpr hpr)
        let mq : Q := ⟨m⟩
        have hmq_in : (⟨mq⟩ : UnderlyingOrder (alphaR Q)) ∈ D :=
          ⟨Order.TNormQuantale.val_lt_val_iff.mp hpm,
            (Order.TNormQuantale.val_lt_val_iff.mp hmr).trans_le inf_le_right⟩
        have hbm := hb hmq_in
        rw [UnderlyingOrder.le_iff, alphaR_apply, one_le_rightMulResiduation_iff] at hbm
        exact not_lt_of_ge hbm ((Order.TNormQuantale.val_lt_val_iff.mp hmr).trans_le inf_le_left)
    have hfD_lub := hscott hD_ne hD_dir hD_lub
    have hp_ub : (⟨p⟩ : UnderlyingOrder (alphaL Q)) ∈
        upperBounds (UnderlyingOrder.mapOrderHom fBar hfBar_qsc.isQOrderPreserving '' D) := by
      rintro _ ⟨u, hu, rfl⟩
      rw [UnderlyingOrder.le_iff, UnderlyingOrder.mapOrderHom_apply_val, alphaL_apply,
        one_le_rightMulResiduation_iff]
      exact hfBar_bound u.val hu
    have hfBar_p_le : fBar p ≤ p := by
      have hle := hfD_lub.2 hp_ub
      rwa [UnderlyingOrder.le_iff, UnderlyingOrder.mapOrderHom_apply_val, alphaL_apply,
        one_le_rightMulResiduation_iff] at hle
    exact not_lt_of_ge (hfBar_p ▸ hfBar_p_le) hpq
  · intro hIso
    obtain ⟨hadj_LR, hadj_RL⟩ := neg_isQAdjunction_of_isIso_lukasiewicz hIso
    have hneg_LR : IsApproachContinuous (scottApproach (alphaL Q)) (spaceK Q)
        (fun x ↦ x ⇨ᵣ ⊥) := by
      rw [← scottApproach_alphaR_eq_spaceK T]
      exact hadj_LR.left_isQScottContinuous.isApproachContinuous_scottApproach
    have hneg_RL : IsApproachContinuous (spaceK Q) (scottApproach (alphaL Q))
        (fun y ↦ y ⇨ᵣ ⊥) := by
      rw [← scottApproach_alphaR_eq_spaceK T]
      exact hadj_RL.left_isQScottContinuous.isApproachContinuous_scottApproach
    exact QApproachSpace.IsInjective.of_retract (spaceK_isInjective T) hneg_LR hneg_RL
      (double_neg_of_isIso_lukasiewicz hIso)

private noncomputable def freeWeightOfFun {T : Order.ContinuousTNorm} {X : Type u}
    (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (μ : X → Order.TNormQuantale T.toTNorm) : Weight α where
  toFun z := ⨆ u : X, μ u * α z u
  isWeight' := isWeight_iff.mpr fun z₁ z₂ ↦ by
    rw [Quantale.iSup_mul_distrib]
    exact iSup_le fun u ↦
      ((mul_assoc (μ u) (α z₂ u) (α z₁ z₂)).trans_le
        (mul_le_mul' le_rfl (α.trans_mul_le z₁ z₂ u))).trans
        (le_iSup (fun v : X ↦ μ v * α z₁ v) u)

private theorem scottApproach_retract_power_alphaL {T : Order.ContinuousTNorm}
    (hS : SatisfiesConditionS T) {X : Type u}
    {α : QOrder (Order.TNormQuantale T.toTNorm) X} (hα : IsContinuousUnitLattice α) :
    ∃ (s : X → X → Order.TNormQuantale T.toTNorm)
      (r : (X → Order.TNormQuantale T.toTNorm) → X),
      IsApproachContinuous (scottApproach α)
        (piApproachSpace fun _ : X ↦ scottApproach (alphaL (Order.TNormQuantale T.toTNorm))) s ∧
      IsApproachContinuous
        (piApproachSpace fun _ : X ↦ scottApproach (alphaL (Order.TNormQuantale T.toTNorm)))
        (scottApproach α) r ∧
      ∀ x : X, r (s x) = x := by
  let Q := Order.TNormQuantale T.toTNorm
  let hCL := hα.isCompleteQLattice
  let hdom := hα.isUnitDomain
  have hαL : IsContinuousUnitLattice (alphaL Q) := (isContinuousUnitLattice_alphaL_iff T).mpr hS
  let s : X → X → Q := fun x u ↦ wayBelowRel α hdom.isDCocomplete u x
  let r : (X → Q) → X := fun μ ↦ weightedSup α hCL.isQCocomplete (freeWeightOfFun α μ)
  have hs_app : IsApproachContinuous (scottApproach α)
      (piApproachSpace fun _ : X ↦ scottApproach (alphaL Q)) s :=
    (isApproachContinuous_piApproachSpace_iff _).mpr fun u ↦
      (wayBelowRel_right_isQScottContinuous hdom u).isApproachContinuous_scottApproach
  have hr_adj : IsQAdjunction (piQOrder fun _ : X ↦ alphaL Q) α r (fun y u ↦ α u y) :=
    isQAdjunction_iff_eq.mpr fun μ y ↦ by
      rw [weightedSup_hom α hCL.isQCocomplete (freeWeightOfFun α μ) y, weightOrder_apply,
        piQOrder_apply]
      calc (⨅ z : X, (⨆ u : X, μ u * α z u) ⇨ᵣ yonedaWeight α y z)
          = ⨅ z : X, ⨅ u : X, (μ u * α z u) ⇨ᵣ α z y := by
            refine iInf_congr fun z ↦ ?_
            rw [yonedaWeight_apply, iSup_rightMulResiduation]
        _ = ⨅ u : X, ⨅ z : X, μ u ⇨ᵣ (α z u ⇨ᵣ α z y) := by
            rw [iInf_comm]
            exact iInf_congr fun u ↦ iInf_congr fun z ↦ mul_rightMulResiduation _ _ _
        _ = ⨅ u : X, μ u ⇨ᵣ (⨅ z : X, α z u ⇨ᵣ α z y) :=
            iInf_congr fun u ↦ (rightMulResiduation_iInf (μ u) _).symm
        _ = ⨅ u : X, alphaL Q (μ u) (α u y) := by
            refine iInf_congr fun u ↦ ?_
            have hy := weightOrder_yonedaWeight_yonedaWeight α u y
            rw [weightOrder_apply] at hy
            have hy' : (⨅ z : X, α z u ⇨ᵣ α z y) = α u y := by
              simpa only [yonedaWeight_apply] using hy
            rw [hy', alphaL_apply]
  have hr_app : IsApproachContinuous
      (piApproachSpace fun _ : X ↦ scottApproach (alphaL Q)) (scottApproach α) r := by
    rw [← scottApproach_piQOrder X hαL]
    exact hr_adj.left_isQScottContinuous.isApproachContinuous_scottApproach
  have hrs : ∀ x : X, r (s x) = x := fun x ↦ by
    have hfw_eq : freeWeightOfFun α (s x) = (unitDomainDWeight hdom x).toWeight := by
      apply Weight.ext; funext z
      rw [unitDomainDWeight_toWeight, wayBelowWeight_apply]
      refine le_antisymm ?_ ?_
      · refine iSup_le fun u ↦ ?_
        have hw := isWeight_iff.mp (wayBelowWeight α hdom.isDCocomplete x).isWeight z u
        rwa [wayBelowWeight_apply, wayBelowWeight_apply] at hw
      · calc wayBelowRel α hdom.isDCocomplete z x
            = wayBelowRel α hdom.isDCocomplete z x * 1 := (mul_one _).symm
          _ ≤ wayBelowRel α hdom.isDCocomplete z x * α z z :=
              mul_le_mul' le_rfl (α.refl_ge_one z)
          _ ≤ ⨆ u : X, s x u * α z u := le_iSup (fun u : X ↦ s x u * α z u) z
    change weightedSup α hCL.isQCocomplete (freeWeightOfFun α (s x)) = x
    rw [hfw_eq]
    exact ((isWeightedSup_unitDomainDWeight hdom x).eq_weightedSup
      hCL.isSeparated hCL.isQCocomplete).symm
  exact ⟨s, r, hs_app, hr_app, hrs⟩

private def uliftApproach {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    {Z : Type} (δ : QApproachSpace Q Z) : QApproachSpace Q (ULift.{u} Z) where
  dist x A := δ x.down (ULift.down '' A)
  singleton_ge_one' x := by simpa using δ.singleton_ge_one x.down
  empty_eq_bot' x := by simp
  union_eq_sup' x A B := by rw [Set.image_union, δ.union_eq_sup]
  le_inf_mul' x A B := by
    have hinf : (⨅ b ∈ B, δ b.down (ULift.down '' A)) ≤
        ⨅ z ∈ ULift.down '' B, δ z (ULift.down '' A) := by
      refine le_iInf₂ ?_
      rintro _ ⟨b, hb, rfl⟩
      exact iInf₂_le b hb
    exact (mul_le_mul' hinf le_rfl).trans (δ.le_inf_mul x.down (ULift.down '' A) (ULift.down '' B))

private theorem isInjective_down_of_ulift {T : Order.ContinuousTNorm}
    {α : QOrder (Order.TNormQuantale T.toTNorm) (Order.TNormQuantale T.toTNorm)}
    (hinj_u : (scottApproach (uliftQOrder.{0, u} α)).IsInjective) :
    (scottApproach α).IsInjective := by
  let Q := Order.TNormQuantale T.toTNorm
  let α_u := uliftQOrder.{0, u} α
  have hup_app : IsApproachContinuous (scottApproach α) (scottApproach α_u) ULift.up :=
    (uliftQOrder_up_down_isQAdjunction.{0, u}
      α).left_isQScottContinuous.isApproachContinuous_scottApproach
  have hdown_app : IsApproachContinuous (scottApproach α_u) (scottApproach α) ULift.down :=
    (uliftQOrder_down_up_isQAdjunction.{0, u}
      α).left_isQScottContinuous.isApproachContinuous_scottApproach
  rw [QApproachSpace.isInjective_def] at hinj_u ⊢
  intro X δX S f hf
  let δX' : QApproachSpace Q (ULift.{u} X) := uliftApproach.{u} δX
  let S' : Set (ULift.{u} X) := ULift.down ⁻¹' S
  let eS : S' → S := fun y ↦ ⟨y.1.down, y.2⟩
  have heS_cont : IsApproachContinuous (subspaceApproach δX' S') (subspaceApproach δX S) eS := by
    rw [isApproachContinuous_iff]
    intro y B'
    rw [subspaceApproach_apply, subspaceApproach_apply]
    change δX y.1.down (ULift.down '' (Subtype.val '' B')) ≤
      δX y.1.down (Subtype.val '' (eS '' B'))
    have himg : ULift.down '' (Subtype.val '' B') = Subtype.val '' (eS '' B') := by
      ext x
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨eS b, ⟨b, hb, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨b.1, ⟨b, hb, rfl⟩, rfl⟩
    rw [himg]
  have hf'_cont : IsApproachContinuous (subspaceApproach δX' S') (scottApproach α_u)
      (ULift.up ∘ f ∘ eS) :=
    hup_app.comp (hf.comp heS_cont)
  obtain ⟨fBar', hfBar'_cont, hfBar'_ext⟩ := hinj_u δX' S' (ULift.up ∘ f ∘ eS) hf'_cont
  have hupX_cont : IsApproachContinuous δX δX' ULift.up := by
    rw [isApproachContinuous_iff]
    intro x A
    change δX x A ≤ δX x (ULift.down '' (ULift.up '' A))
    have himg : ULift.down '' (ULift.up '' A) = A := by ext z; simp
    rw [himg]
  refine ⟨ULift.down ∘ fBar' ∘ ULift.up, hdown_app.comp (hfBar'_cont.comp hupX_cont), fun y ↦ ?_⟩
  have h := congrArg ULift.down (hfBar'_ext ⟨ULift.up y.1, y.2⟩)
  exact h

/-- **Main Characterization Theorem**: Let `T` be a continuous t-norm satisfying Condition `(S)`.
Then `T` is isomorphic to the Łukasiewicz t-norm if and only if every continuous `[0,1]`-lattice
`(X, α)` (in universe `u`) is injective in `[0,1]-App` when equipped with its Scott
`[0,1]`-approach structure `Σ(X, α)`. -/
theorem isIso_lukasiewicz_iff_forall_scottApproach_isInjective {T : Order.ContinuousTNorm}
    (hS : SatisfiesConditionS T) :
    TNorm.lukasiewicz.IsIso T.toTNorm ↔
      ∀ ⦃X : Type u⦄ (α : QOrder (Order.TNormQuantale T.toTNorm) X),
        IsContinuousUnitLattice α → (scottApproach α).IsInjective := by
  let Q := Order.TNormQuantale T.toTNorm
  constructor
  · intro hIso X α hα
    obtain ⟨s, r, hs_app, hr_app, hrs⟩ := scottApproach_retract_power_alphaL hS hα
    obtain ⟨hadj_LR, hadj_RL⟩ := neg_isQAdjunction_of_isIso_lukasiewicz hIso
    have hdn := double_neg_of_isIso_lukasiewicz hIso
    have hneg_LR : IsApproachContinuous (scottApproach (alphaL Q)) (spaceK Q)
        (fun z ↦ z ⇨ᵣ ⊥) := by
      rw [← scottApproach_alphaR_eq_spaceK T]
      exact hadj_LR.left_isQScottContinuous.isApproachContinuous_scottApproach
    have hneg_RL : IsApproachContinuous (spaceK Q) (scottApproach (alphaL Q))
        (fun z ↦ z ⇨ᵣ ⊥) := by
      rw [← scottApproach_alphaR_eq_spaceK T]
      exact hadj_RL.left_isQScottContinuous.isApproachContinuous_scottApproach
    let mapLR : (X → Q) → (X → Q) := fun f x ↦ f x ⇨ᵣ ⊥
    have hmapLR : IsApproachContinuous
        (piApproachSpace fun _ : X ↦ scottApproach (alphaL Q)) (powerSpaceK T X) mapLR := by
      rw [isApproachContinuous_powerSpaceK_iff T X]
      intro x
      exact hneg_LR.comp (piApproachSpace_proj_continuous _ x)
    have hmapRL : IsApproachContinuous (powerSpaceK T X)
        (piApproachSpace fun _ : X ↦ scottApproach (alphaL Q)) mapLR := by
      rw [isApproachContinuous_piApproachSpace_iff]
      intro x
      rw [powerSpaceK_def]
      exact hneg_RL.comp (piApproachSpace_proj_continuous _ x)
    have hpow_inj : (piApproachSpace fun _ : X ↦ scottApproach (alphaL Q)).IsInjective :=
      QApproachSpace.IsInjective.of_retract (powerSpaceK_isInjective T X) hmapLR hmapRL
        (fun f ↦ funext fun x ↦ hdn (f x))
    exact QApproachSpace.IsInjective.of_retract hpow_inj hs_app hr_app hrs
  · intro hAll
    let αL_u : QOrder Q (ULift.{u} Q) := uliftQOrder.{0, u} (alphaL Q)
    have hαL : IsContinuousUnitLattice (alphaL Q) := (isContinuousUnitLattice_alphaL_iff T).mpr hS
    have hαL_u : IsContinuousUnitLattice αL_u :=
      retract_isContinuousUnitLattice hαL
        (uliftQOrder_down_up_isQAdjunction.{0, u} (alphaL Q)).left_isQScottContinuous
        (uliftQOrder_up_down_isQAdjunction.{0, u} (alphaL Q)).left_isQScottContinuous
        (fun _ ↦ rfl)
    have hinj_u : (scottApproach αL_u).IsInjective := hAll αL_u hαL_u
    exact (isInjective_scottApproach_alphaL_iff T).mp (isInjective_down_of_ulift.{u} hinj_u)

end MainTheoremTwo

/-! ### Concrete intended-domain non-vacuity and benchmark witnesses -/

section Benchmarks

/-- Concrete non-singleton infinite-dimensional witness for the main structure theorem: the
countable power `K^ℕ` over the product continuous t-norm is nontrivial, separated, and injective,
its specialization `[0,1]`-order is a continuous `[0,1]`-lattice, and it coincides with the Scott
`[0,1]`-approach structure of its specialization `[0,1]`-order. -/
theorem powerSpaceK_product_nat_benchmark :
    let δ := powerSpaceK Order.ContinuousTNorm.product ℕ
    Nontrivial (ℕ → Order.TNormQuantale Order.ContinuousTNorm.product.toTNorm) ∧
      δ.IsSeparated ∧
      δ.IsInjective ∧
      IsContinuousUnitLattice (specQOrder δ) ∧
      δ = scottApproach (specQOrder δ) := by
  intro δ
  have hsep : δ.IsSeparated := powerSpaceK_isSeparated Order.ContinuousTNorm.product ℕ
  have hinj : δ.IsInjective := powerSpaceK_isInjective Order.ContinuousTNorm.product ℕ
  exact ⟨inferInstance, hsep, hinj,
    isContinuousUnitLattice_and_eq_scottApproach_of_isInjective hsep hinj⟩

/-- Concrete positive witness for the Łukasiewicz continuous t-norm: `T_Ł` satisfies Condition
`(S)` and every continuous `[0,1]`-lattice over `T_Ł` is injective in its Scott `[0,1]`-approach
structure (in particular `Σ([0,1], α_L)` is injective). -/
theorem scottApproach_lukasiewicz_benchmark :
    SatisfiesConditionS Order.ContinuousTNorm.lukasiewicz ∧
      (scottApproach
        (alphaL (Order.TNormQuantale Order.ContinuousTNorm.lukasiewicz.toTNorm))).IsInjective ∧
      ∀ ⦃X : Type u⦄
        (α : QOrder (Order.TNormQuantale Order.ContinuousTNorm.lukasiewicz.toTNorm) X),
        IsContinuousUnitLattice α → (scottApproach α).IsInjective := by
  have hIso : TNorm.lukasiewicz.IsIso Order.ContinuousTNorm.lukasiewicz.toTNorm :=
    Order.ContinuousTNorm.lukasiewicz_toTNorm.symm ▸ TNorm.IsIso.refl TNorm.lukasiewicz
  exact ⟨satisfiesConditionS_lukasiewicz,
    (isInjective_scottApproach_alphaL_iff Order.ContinuousTNorm.lukasiewicz).mpr hIso,
    (isIso_lukasiewicz_iff_forall_scottApproach_isInjective.{u}
      satisfiesConditionS_lukasiewicz).mp hIso⟩

/-- Over the product continuous t-norm, `([0,1], α_L)` is a separated continuous `[0,1]`-lattice,
yet its Scott `[0,1]`-approach space `Σ([0,1], α_L)` is **not** injective. -/
theorem not_isInjective_scottApproach_alphaL_product :
    let α := alphaL (Order.TNormQuantale Order.ContinuousTNorm.product.toTNorm)
    IsContinuousUnitLattice α ∧
      (scottApproach α).IsSeparated ∧
      ¬ (scottApproach α).IsInjective := by
  intro α
  refine ⟨(isContinuousUnitLattice_alphaL_iff Order.ContinuousTNorm.product).mpr
      satisfiesConditionS_product,
    (scottApproach_isSeparated_iff α).mpr (alphaL_isSeparated _), ?_⟩
  rw [isInjective_scottApproach_alphaL_iff Order.ContinuousTNorm.product,
    Order.ContinuousTNorm.product_toTNorm]
  intro hIso
  exact TNorm.not_isIso_product_lukasiewicz hIso.symm

/-- Over the Gödel continuous t-norm, `([0,1], α_L)` is a separated continuous `[0,1]`-lattice,
yet its Scott `[0,1]`-approach space `Σ([0,1], α_L)` is **not** injective. -/
theorem not_isInjective_scottApproach_alphaL_godel :
    let α := alphaL (Order.TNormQuantale Order.ContinuousTNorm.godel.toTNorm)
    IsContinuousUnitLattice α ∧
      (scottApproach α).IsSeparated ∧
      ¬ (scottApproach α).IsInjective := by
  intro α
  refine ⟨(isContinuousUnitLattice_alphaL_iff Order.ContinuousTNorm.godel).mpr
      satisfiesConditionS_godel,
    (scottApproach_isSeparated_iff α).mpr (alphaL_isSeparated _), ?_⟩
  rw [isInjective_scottApproach_alphaL_iff Order.ContinuousTNorm.godel,
    Order.ContinuousTNorm.godel_toTNorm]
  intro hIso
  exact TNorm.not_isArchimedean_godel
    (hIso.isArchimedean_iff.mp TNorm.isArchimedean_lukasiewicz)

end Benchmarks

end Papers.arxiv_2102_02939
