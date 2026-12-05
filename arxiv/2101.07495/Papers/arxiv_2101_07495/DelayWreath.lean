module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Grosshans, Pierre Mckenzie, Luc
   Segoufin, "Tameness and the power of programs over monoids in DA", arXiv:2101.07495,
   https://arxiv.org/abs/2101.07495, DOI: https://doi.org/10.46298/lmcs-18(3:14)2022. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07495.SpVarieties

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Delay Wreath Languages `L(V * D)` and `V * D` (`arXiv:2101.07495`, Sections 2–3.1)

Under standard Lean axioms, this module formalizes the closure and Eilenberg characterization of
delay wreath languages `DelayWreathLang` (`L(V * D)`):

* Closure of `DelayWreathLang` (`L(V * D)`) under Boolean operations, regularity, two-sided
  quotients, and preimages of non-empty semigroup morphisms (along with list/supremum helpers
  `drop_add_eq` and `mem_iSup_lang`).
* Eilenberg characterization of `delaySemigroupVariety V` (`V * D`): a regular language over a
  finite non-empty alphabet belongs to `L(V * D)` if and only if its syntactic semigroup belongs to
  `delaySemigroupVariety V` (up to modification at `[]`).
-/

public section

namespace Papers.arxiv_2101_07495

open PaperLib Cslib Cslib.BranchingPrograms

/-! ### 1. Closure and Regularity of `DelayWreathLang` (`L(V * D)`) -/

/-- Dropping `a + b` elements from a list equals dropping `a` elements then `b` elements. -/
theorem drop_add_eq {α : Type*} (a b : ℕ) (l : List α) :
    l.drop (a + b) = (l.drop a).drop b :=
  List.drop_drop.symm

/-- Membership in a `Language` supremum `⨆ i, f i`. -/
theorem mem_iSup_lang {γ : Type} {ι : Type*} (f : ι → _root_.Language γ) (w : List γ) :
    w ∈ (⨆ i, f i : _root_.Language γ) ↔ ∃ i, w ∈ f i :=
  Set.mem_iUnion

/-- Every variety of finite semigroups contains every non-empty subsingleton semigroup. -/
theorem semigroupVariety_contains_of_subsingleton (W : SemigroupVariety) (S : Type*)
    [Semigroup S] [Nonempty S] [Subsingleton S] : W.Contains S := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  let inst1 : Semigroup (FinCarrier 1) := { mul := fun _ _ ↦ ⟨0⟩, mul_assoc := fun _ _ _ ↦ rfl }
  let _ : Semigroup (FinCarrier 1) := inst1
  exact ⟨0, inst1, W.unit_mem inst1,
    ⟨⊤, { toFun := fun _ ↦ s₀, map_mul' := fun _ _ ↦ Subsingleton.elim _ _ },
      fun _ ↦ ⟨⟨⟨0⟩, trivial⟩, Subsingleton.elim _ _⟩⟩⟩

/-- Every variety of finite semigroups is closed under finite indexed products. -/
theorem semigroupVariety_contains_pi (W : SemigroupVariety) {ι : Type*} [Finite ι]
    {S : ι → Type*} [∀ i, Semigroup (S i)] (h : ∀ i, W.Contains (S i)) :
    W.Contains (∀ i, S i) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, W.Contains (∀ i : ↥s, S i.1) by
    have huniv := this Finset.univ
    let e : (∀ i : ↥(Finset.univ : Finset ι), S i.1) ≃* ∀ i : ι, S i :=
      { toFun := fun f i ↦ f ⟨i, Finset.mem_univ i⟩
        invFun := fun f i ↦ f i.1
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    exact W.contains_of_divides huniv (SemigroupDivides.of_mulEquiv e.symm)
  intro s
  induction s using Finset.induction_on with
  | empty => exact semigroupVariety_contains_of_subsingleton W _
  | @insert a s ha ih =>
    have hprod : W.Contains (S a × ∀ i : ↥s, S i.1) := W.contains_prod (h a) ih
    let e : (∀ i : ↥(insert a s), S i.1) ≃* S a × ∀ i : ↥s, S i.1 :=
      { toFun := fun f ↦ (f ⟨a, Finset.mem_insert_self a s⟩,
          fun i ↦ f ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        invFun := fun p i ↦
          if hia : i.1 = a then cast (congrArg S hia.symm) p.1
          else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hia⟩
        left_inv := fun f ↦ funext fun ⟨val, hmem⟩ ↦ by
          dsimp only
          split_ifs with hia
          · subst hia; rfl
          · rfl
        right_inv := fun ⟨x, g⟩ ↦ Prod.ext
          (by simp)
          (funext fun i ↦ by
            have hne : i.1 ≠ a := fun hEq ↦ ha (hEq ▸ i.2)
            simp [hne])
        map_mul' := fun _ _ ↦ rfl }
    exact W.contains_of_divides hprod (SemigroupDivides.of_mulEquiv e)

/-- Evaluating a non-empty list of semigroup elements in `S¹` lies in the image of `coeHom S`. -/
theorem SemigroupWithOne.evalMorph_ne_nil {S : Type*} [Semigroup S] {z : List S} (hz : z ≠ []) :
    ∃ s : S, SemigroupWithOne.evalMorph S (FreeMonoid.ofList z) = SemigroupWithOne.coeHom S s := by
  obtain ⟨s, hs⟩ := SemigroupWithOne.evalMorph_ofList_mem_range_of_ne_nil hz
  exact ⟨s, hs.symm⟩

theorem delayWreathLang_zero (β : Type) (V : MonoidVariety) :
    DelayWreathLang β V (0 : _root_.Language β) := by
  have hEq : (0 : _root_.Language β) = {w | lastLetters 0 w ∈ (∅ : Set (BoundedWord β 0))} := rfl
  rw [hEq]
  exact .of_last_letters 0 ∅

theorem delayWreathLang_top (β : Type) (V : MonoidVariety) :
    DelayWreathLang β V (⊤ : _root_.Language β) := by
  have hEq : (⊤ : _root_.Language β) =
      {w | lastLetters 0 w ∈ (Set.univ : Set (BoundedWord β 0))} := rfl
  rw [hEq]
  exact .of_last_letters 0 Set.univ

theorem syntacticMonoid_compl_mulEquiv {γ : Type} (L : _root_.Language γ) :
    Nonempty (Lᶜ.SyntacticMonoid ≃* L.SyntacticMonoid) := by
  have hiff : ∀ x y : FreeMonoid γ,
      Lᶜ.homSyntacticMonoid x = Lᶜ.homSyntacticMonoid y ↔
        L.homSyntacticMonoid x = L.homSyntacticMonoid y := fun x y ↦ by
    obtain ⟨wx, rfl⟩ : ∃ w, FreeMonoid.ofList w = x := ⟨x.toList, FreeMonoid.ofList_toList x⟩
    obtain ⟨wy, rfl⟩ : ∃ w, FreeMonoid.ofList w = y := ⟨y.toList, FreeMonoid.ofList_toList y⟩
    simp only [_root_.Language.homSyntacticMonoid_iff_myhillCongruence]
    exact forall₂_congr fun _ _ ↦ not_iff_not
  classical
  have hsurjC : Function.Surjective Lᶜ.homSyntacticMonoid := Con.mk'_surjective
  let toF : Lᶜ.SyntacticMonoid → L.SyntacticMonoid :=
    fun q ↦ L.homSyntacticMonoid (Classical.choose (hsurjC q))
  have htoF_mk : ∀ x : FreeMonoid γ, toF (Lᶜ.homSyntacticMonoid x) = L.homSyntacticMonoid x :=
    fun x ↦ (hiff _ x).mp (Classical.choose_spec (hsurjC (Lᶜ.homSyntacticMonoid x)))
  have hsurjL : Function.Surjective L.homSyntacticMonoid := Con.mk'_surjective
  let invF : L.SyntacticMonoid → Lᶜ.SyntacticMonoid :=
    fun q ↦ Lᶜ.homSyntacticMonoid (Classical.choose (hsurjL q))
  have hinvF_mk : ∀ x : FreeMonoid γ, invF (L.homSyntacticMonoid x) = Lᶜ.homSyntacticMonoid x :=
    fun x ↦ (hiff _ x).mpr (Classical.choose_spec (hsurjL (L.homSyntacticMonoid x)))
  refine ⟨{
    toFun := toF
    invFun := invF
    left_inv := fun q ↦ by
      obtain ⟨x, rfl⟩ := hsurjC q
      rw [htoF_mk, hinvF_mk]
    right_inv := fun q ↦ by
      obtain ⟨x, rfl⟩ := hsurjL q
      rw [hinvF_mk, htoF_mk]
    map_mul' := fun q₁ q₂ ↦ by
      obtain ⟨x₁, rfl⟩ := hsurjC q₁
      obtain ⟨x₂, rfl⟩ := hsurjC q₂
      rw [← map_mul, htoF_mk, htoF_mk, htoF_mk, map_mul] }⟩

theorem delayWreathLang_compl {β : Type} {V : MonoidVariety} {K : _root_.Language β}
    (hK : DelayWreathLang β V K) : DelayWreathLang β V Kᶜ := by
  induction hK with
  | of_last_letters k S =>
    let L₁ : _root_.Language β := {w | lastLetters k w ∈ S}
    let L₂ : _root_.Language β := {w | lastLetters k w ∈ Sᶜ}
    have hEq : L₁ᶜ = L₂ := rfl
    change DelayWreathLang β V L₁ᶜ
    rw [hEq]
    exact .of_last_letters k Sᶜ
  | @of_tagged k L' hreg hV =>
    obtain ⟨e⟩ := syntacticMonoid_compl_mulEquiv L'
    let L₁ : _root_.Language β := {w | tagPrev k w ∈ L'}
    let L₂ : _root_.Language β := {w | tagPrev k w ∈ L'ᶜ}
    have hEq : L₁ᶜ = L₂ := rfl
    change DelayWreathLang β V L₁ᶜ
    rw [hEq]
    exact .of_tagged k (Cslib.Language.IsRegular.compl hreg)
      (V.contains_of_divides hV (MonoidDivides.of_mulEquiv e))
  | @union K₁ K₂ _ _ ih₁ ih₂ =>
    have hEq : (K₁ + K₂)ᶜ = K₁ᶜ ⊓ K₂ᶜ :=
      Set.ext fun w ↦ by
        change ¬(w ∈ K₁ + K₂) ↔ w ∉ K₁ ∧ w ∉ K₂
        rw [_root_.Language.mem_add, not_or]
    rw [hEq]
    exact .inter ih₁ ih₂
  | @inter K₁ K₂ _ _ ih₁ ih₂ =>
    have hEq : (K₁ ⊓ K₂)ᶜ = K₁ᶜ + K₂ᶜ :=
      Set.ext fun w ↦ by
        classical
        change ¬(w ∈ K₁ ∧ w ∈ K₂) ↔ w ∈ K₁ᶜ + K₂ᶜ
        rw [_root_.Language.mem_add, not_and_or]
        rfl
    rw [hEq]
    exact .union ih₁ ih₂

theorem delayWreathLang_iSup {β ι : Type} [Finite ι] {V : MonoidVariety}
    {K : ι → _root_.Language β} (hK : ∀ i, DelayWreathLang β V (K i)) :
    DelayWreathLang β V (⨆ i, K i) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [← Finset.sup_univ_eq_iSup]
  refine Finset.univ.induction_on (delayWreathLang_zero β V) fun i _ _ ih ↦ ?_
  rw [Finset.sup_insert]
  exact .union (hK i) ih

theorem delayWreathLang_iInf {β ι : Type} [Finite ι] {V : MonoidVariety}
    {K : ι → _root_.Language β} (hK : ∀ i, DelayWreathLang β V (K i)) :
    DelayWreathLang β V (⨅ i, K i) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [← Finset.inf_univ_eq_iInf]
  refine Finset.univ.induction_on (delayWreathLang_top β V) fun i _ _ ih ↦ ?_
  rw [Finset.inf_insert]
  exact .inter (hK i) ih

theorem delayWreathLang_singleton {β : Type} (V : MonoidVariety) (w₀ : List β) :
    DelayWreathLang β V ({w₀} : _root_.Language β) := by
  let b₀ : BoundedWord β (w₀.length + 1) := ⟨w₀, Nat.le_succ _⟩
  have hEq : ({w₀} : _root_.Language β) =
      ({w | lastLetters (w₀.length + 1) w ∈ ({b₀} : Set _)} : _root_.Language β) := by
    ext w
    change w = w₀ ↔ lastLetters (w₀.length + 1) w = b₀
    constructor
    · intro hw
      subst hw
      apply Subtype.ext
      dsimp [val_lastLetters, b₀]
      rw [show w.length - (w.length + 1) = 0 by omega, List.drop_zero]
    · intro h
      have hval : w.drop (w.length - (w₀.length + 1)) = w₀ := congrArg Subtype.val h
      have hlen := congrArg List.length hval
      rw [List.length_drop] at hlen
      have hsub0 : w.length - (w₀.length + 1) = 0 := by omega
      rwa [hsub0, List.drop_zero] at hval
  rw [hEq]
  exact .of_last_letters (w₀.length + 1) {b₀}

theorem delayWreathLang_length_ge {β : Type} (V : MonoidVariety) (k : ℕ) :
    DelayWreathLang β V {w : List β | k ≤ w.length} := by
  have hEq : ({w : List β | k ≤ w.length} : _root_.Language β) =
      ({w | lastLetters k w ∈ {b : BoundedWord β k | b.1.length = k}} : _root_.Language β) := by
    ext w
    change k ≤ w.length ↔ (w.drop (w.length - k)).length = k
    rw [List.length_drop]
    omega
  rw [hEq]
  exact .of_last_letters k {b | b.1.length = k}

@[ext]
private structure WreathDelayMon (β : Type*) (k : ℕ) (N : Type*) where
  fn : BoundedWord β k → N
  next : BoundedWord β k → BoundedWord β k

private instance instFiniteWreathDelayMon (β : Type*) [Finite β] (k : ℕ) (N : Type*) [Finite N] :
    Finite (WreathDelayMon β k N) :=
  Finite.of_injective (fun x : WreathDelayMon β k N ↦ (x.fn, x.next)) fun _ _ h ↦
    WreathDelayMon.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

@[instance_reducible]
private def wreathDelayMonoid (β : Type*) (k : ℕ) (N : Type*) [Monoid N] :
    Monoid (WreathDelayMon β k N) where
  mul x y := ⟨fun h ↦ x.fn h * y.fn (x.next h), fun h ↦ y.next (x.next h)⟩
  one := ⟨fun _ ↦ 1, id⟩
  mul_assoc a b c := WreathDelayMon.ext
    (funext fun h ↦ mul_assoc (a.fn h) (b.fn (a.next h)) (c.fn (b.next (a.next h)))) rfl
  one_mul a := WreathDelayMon.ext (funext fun h ↦ one_mul (a.fn h)) rfl
  mul_one a := WreathDelayMon.ext (funext fun h ↦ mul_one (a.fn h)) rfl

theorem lastLetters_append_singleton {β : Type*} (k : ℕ) (u : List β) (a : β) :
    lastLetters k ((lastLetters k u).1 ++ [a]) = lastLetters k (u ++ [a]) := by
  apply Subtype.ext
  dsimp only [val_lastLetters]
  rcases le_or_gt u.length k with hle | hgt
  · rw [show u.length - k = 0 by omega, List.drop_zero]
  · have hlen1 : (u.drop (u.length - k) ++ [a]).length - k = 1 := by simp; omega
    have hlen2 : (u ++ [a]).length - k = (u.length - k) + 1 := by simp; omega
    rw [hlen1, hlen2, ← List.drop_append_of_le_length (by omega), ← List.drop_drop]

theorem tagPrev_append_singleton {β : Type*} (k : ℕ) (w : List β) (a : β) :
    tagPrev k (w ++ [a]) = tagPrev k w ++ [(a, lastLetters k w)] := by
  apply List.ext_getElem
  · simp [length_tagPrev]
  · intro i hi₁ hi₂
    by_cases hlt : i < w.length
    · rw [List.getElem_append_left (by rw [length_tagPrev]; exact hlt), getElem_tagPrev,
        getElem_tagPrev]
      refine Prod.ext (List.getElem_append_left hlt) (Subtype.ext ?_)
      dsimp
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
    · have hEq : i = w.length := by
        rw [length_tagPrev, List.length_append] at hi₁; simp at hi₁; omega
      subst hEq
      rw [List.getElem_append_right (by rw [length_tagPrev]), getElem_tagPrev]
      refine Prod.ext (by simp) (Subtype.ext ?_)
      simp [val_lastLetters]

theorem delayWreathLang_isRegular {β : Type} [Finite β] {V : MonoidVariety}
    {K : _root_.Language β} (hK : DelayWreathLang β V K) : K.IsRegular := by
  induction hK with
  | of_last_letters k S =>
    let _ : Monoid (WreathDelayMon β k Unit) := wreathDelayMonoid β k Unit
    let φ : FreeMonoid β →* WreathDelayMon β k Unit :=
      FreeMonoid.lift fun a ↦ ⟨fun _ ↦ (), fun h ↦ lastLetters k (h.1 ++ [a])⟩
    have hφ : ∀ w : List β, (φ (FreeMonoid.ofList w)).next ⟨[], Nat.zero_le k⟩ =
        lastLetters k w := by
      intro w
      induction w using List.reverseRecOn with
      | nil =>
        apply Subtype.ext
        change ([] : List β) = [].drop (0 - k)
        simp
      | append_singleton w a ih =>
        have h1 : FreeMonoid.ofList (w ++ [a]) = FreeMonoid.ofList w * FreeMonoid.of a := by
          rw [FreeMonoid.ofList_append]; rfl
        rw [h1, map_mul, FreeMonoid.lift_eval_of]
        change lastLetters k (((φ (FreeMonoid.ofList w)).next ⟨[], Nat.zero_le k⟩).1 ++ [a]) =
          lastLetters k (w ++ [a])
        rw [ih]
        exact lastLetters_append_singleton k w a
    have hrec : ((φ ∘ FreeMonoid.ofList) ⁻¹' {m | m.next ⟨[], Nat.zero_le k⟩ ∈ S} :
        _root_.Language β) = {w | lastLetters k w ∈ S} := by
      ext w
      change (φ (FreeMonoid.ofList w)).next ⟨[], Nat.zero_le k⟩ ∈ S ↔ lastLetters k w ∈ S
      rw [hφ w]
    rw [← hrec]
    exact _root_.Language.IsRegular.of_finite_monoid φ _
  | @of_tagged k L' hreg _ =>
    let N := L'.SyntacticMonoid
    have _ : Finite N := (_root_.Language.IsRegular.iff_finite_syntacticMonoid L').mp hreg
    let fN := L'.homSyntacticMonoid
    let FN : Set N := (fN ∘ FreeMonoid.ofList) '' L'
    let _ : Monoid (WreathDelayMon β k N) := wreathDelayMonoid β k N
    let φ : FreeMonoid β →* WreathDelayMon β k N :=
      FreeMonoid.lift fun a ↦
        ⟨fun h ↦ fN (FreeMonoid.of (a, h)), fun h ↦ lastLetters k (h.1 ++ [a])⟩
    have hφ : ∀ w : List β,
        (φ (FreeMonoid.ofList w)).next ⟨[], Nat.zero_le k⟩ = lastLetters k w ∧
        (φ (FreeMonoid.ofList w)).fn ⟨[], Nat.zero_le k⟩ =
          fN (FreeMonoid.ofList (tagPrev k w)) := by
      intro w
      induction w using List.reverseRecOn with
      | nil =>
        refine ⟨Subtype.ext (by change ([] : List β) = [].drop (0 - k); simp), ?_⟩
        simp only [FreeMonoid.ofList_nil, map_one, tagPrev_nil]
        rfl
      | append_singleton w a ih =>
        have h1 : FreeMonoid.ofList (w ++ [a]) = FreeMonoid.ofList w * FreeMonoid.of a := by
          rw [FreeMonoid.ofList_append]; rfl
        rw [h1, map_mul, FreeMonoid.lift_eval_of]
        refine ⟨?_, ?_⟩
        · change lastLetters k (((φ (FreeMonoid.ofList w)).next ⟨[], Nat.zero_le k⟩).1 ++ [a]) = _
          rw [ih.1]
          exact lastLetters_append_singleton k w a
        · change (φ (FreeMonoid.ofList w)).fn ⟨[], Nat.zero_le k⟩ *
            fN (FreeMonoid.of (a, (φ (FreeMonoid.ofList w)).next ⟨[], Nat.zero_le k⟩)) = _
          rw [ih.2, ih.1, tagPrev_append_singleton, FreeMonoid.ofList_append, map_mul]
          rfl
    have hrec : ((φ ∘ FreeMonoid.ofList) ⁻¹' {m | m.fn ⟨[], Nat.zero_le k⟩ ∈ FN} :
        _root_.Language β) = {w | tagPrev k w ∈ L'} := by
      ext w
      change (φ (FreeMonoid.ofList w)).fn ⟨[], Nat.zero_le k⟩ ∈ FN ↔ tagPrev k w ∈ L'
      rw [(hφ w).2]
      constructor
      · rintro ⟨y, hy, heq⟩
        have hmy := (_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mp heq) [] []
        simp only [List.nil_append, List.append_nil] at hmy
        exact hmy.mp hy
      · exact fun hw ↦ ⟨tagPrev k w, hw, rfl⟩
    rw [← hrec]
    exact _root_.Language.IsRegular.of_finite_monoid φ _
  | union _ _ ih₁ ih₂ => exact Cslib.Language.IsRegular.add ih₁ ih₂
  | inter _ _ ih₁ ih₂ => exact Cslib.Language.IsRegular.inf ih₁ ih₂

theorem delayWreathLang_twoSidedQuotient {β : Type} [Finite β] {V : MonoidVariety}
    (u v : List β) {K : _root_.Language β} (hK : DelayWreathLang β V K) :
    DelayWreathLang β V (PaperLib.Language.twoSidedQuotient u v K) := by
  have hshort : ∀ (k : ℕ) (L₀ : _root_.Language β),
      DelayWreathLang β V {w : List β | w.length < k ∧ w ∈ L₀} := fun k L₀ ↦ by
    classical
    let ShortT := {b : BoundedWord β k // b.1.length < k ∧ b.1 ∈ L₀}
    have hEq : ({w : List β | w.length < k ∧ w ∈ L₀} : _root_.Language β) =
        ⨆ s : ShortT, ({s.1.1} : _root_.Language β) := by
      refine Set.ext fun w ↦ ?_
      have hi : (w ∈ (⨆ s : ShortT, ({s.1.1} : _root_.Language β))) ↔
          ∃ s : ShortT, w = s.1.1 := Set.mem_iUnion
      refine Iff.trans ?_ hi.symm
      refine ⟨fun ⟨hlt, hw⟩ ↦ ⟨⟨⟨w, Nat.le_of_lt hlt⟩, hlt, hw⟩, rfl⟩, ?_⟩
      rintro ⟨⟨⟨_, _⟩, hlt, hw⟩, rfl⟩
      exact ⟨hlt, hw⟩
    rw [hEq]
    exact delayWreathLang_iSup fun s ↦ delayWreathLang_singleton V s.1.1
  induction hK with
  | of_last_letters k S =>
    let Q : _root_.Language β :=
      PaperLib.Language.twoSidedQuotient u v ({w | lastLetters k w ∈ S} : _root_.Language β)
    let L_short : _root_.Language β := {w : List β | w.length < k ∧ w ∈ Q}
    let L_len : _root_.Language β := {w : List β | k ≤ w.length}
    let L_last : _root_.Language β :=
      {w : List β | lastLetters k w ∈
        {b : BoundedWord β k | b.1.length = k ∧ lastLetters k (b.1 ++ v) ∈ S}}
    have hsplit : Q = L_short + (L_len ⊓ L_last) := by
      ext w
      rw [_root_.Language.mem_add]
      by_cases hlt : w.length < k
      · refine ⟨fun h ↦ Or.inl ⟨hlt, h⟩, ?_⟩
        rintro (⟨_, h⟩ | ⟨hge, _⟩)
        · exact h
        · change k ≤ w.length at hge; omega
      · have hge : k ≤ w.length := Nat.not_lt.mp hlt
        have hlast : lastLetters k (u ++ w ++ v) = lastLetters k ((lastLetters k w).1 ++ v) := by
          apply Subtype.ext
          dsimp only [val_lastLetters]
          have h1 : (u ++ w ++ v).length - k = u.length + ((w.length - k) + v.length) := by
            simp; omega
          have h2 : (w.drop (w.length - k) ++ v).length - k = v.length := by simp; omega
          rw [h1, h2, List.append_assoc u w v, drop_add_eq, List.drop_left,
            drop_add_eq (w.length - k) v.length (w ++ v),
            List.drop_append_of_le_length (by omega)]
        have hblen : (lastLetters k w).1.length = k := by
          rw [val_lastLetters, List.length_drop]; omega
        refine ⟨fun h ↦ Or.inr ⟨hge, hblen, ?_⟩, ?_⟩
        · rw [← hlast]
          exact h
        · rintro (⟨hlt', _⟩ | ⟨_, _, hS⟩)
          · change w.length < k at hlt'; omega
          · change lastLetters k (u ++ w ++ v) ∈ S
            rwa [hlast]
    change DelayWreathLang β V Q
    rw [hsplit]
    exact .union (hshort k Q) (.inter (delayWreathLang_length_ge V k) (.of_last_letters k _))
  | @of_tagged k L' hreg hV =>
    let Q : _root_.Language β :=
      PaperLib.Language.twoSidedQuotient u v ({w | tagPrev k w ∈ L'} : _root_.Language β)
    let N := L'.SyntacticMonoid
    have _ : Finite N := (_root_.Language.IsRegular.iff_finite_syntacticMonoid L').mp hreg
    let fN := L'.homSyntacticMonoid
    let FN : Set N := (fN ∘ FreeMonoid.ofList) '' L'
    have hrecN : ∀ z, z ∈ L' ↔ fN (FreeMonoid.ofList z) ∈ FN := fun z ↦ by
      refine ⟨fun hz ↦ ⟨z, hz, rfl⟩, ?_⟩
      rintro ⟨y, hy, heq⟩
      have hmy := (_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mp heq) [] []
      simp only [List.nil_append, List.append_nil] at hmy
      exact hmy.mp hy
    let FullB := {b : BoundedWord β k // b.1.length = k}
    have htag_split : ∀ (w : List β) (b : FullB),
        k ≤ w.length → lastLetters k w = b.1 →
          tagPrev k (u ++ w ++ v) =
            tagPrev k u ++
              (tagPrev k w).map (fun ap ↦ (ap.1, lastLetters k (u ++ ap.2.1))) ++
              (tagPrev k (b.1.1 ++ v)).drop k := by
      intro w b hge hb
      apply List.ext_getElem
      · simp [length_tagPrev, b.2]
      · intro i hi₁ hi₂
        have hlen_lhs : (tagPrev k u ++
            (tagPrev k w).map (fun ap ↦ (ap.1, lastLetters k (u ++ ap.2.1)))).length =
            u.length + w.length := by simp [length_tagPrev]
        by_cases h1 : i < u.length
        · rw [List.getElem_append_left (by rw [hlen_lhs]; omega),
            List.getElem_append_left (by rw [length_tagPrev]; exact h1), getElem_tagPrev,
            getElem_tagPrev]
          have htake : (u ++ w ++ v).take i = u.take i := by
            rw [List.append_assoc, List.take_append_of_le_length (Nat.le_of_lt h1)]
          exact Prod.ext
            (by
              dsimp
              rw [List.getElem_append_left (by simp; omega), List.getElem_append_left h1])
            (Subtype.ext (by dsimp; rw [htake]))
        · have hge1 : u.length ≤ i := Nat.not_lt.mp h1
          by_cases h2 : i < u.length + w.length
          · let j := i - u.length
            have hj : j < w.length := by omega
            rw [List.getElem_append_left (by rw [hlen_lhs]; exact h2),
              List.getElem_append_right (by rw [length_tagPrev]; exact hge1), List.getElem_map]
            have hj_tag : i - (tagPrev k u).length < (tagPrev k w).length := by
              simp [length_tagPrev]; omega
            rw [getElem_tagPrev k w (i - (tagPrev k u).length) hj_tag, getElem_tagPrev]
            have hidx_j : i - (tagPrev k u).length = j := by rw [length_tagPrev]
            have hfst : (u ++ w ++ v)[i]'(by simpa [length_tagPrev] using hi₁) = w[j]'hj := by
              rw [List.getElem_append_left (by rw [List.length_append]; exact h2),
                List.getElem_append_right hge1]
            refine Prod.ext (by simp only [hidx_j]; exact hfst) (Subtype.ext ?_)
            dsimp only [val_lastLetters]
            simp only [hidx_j]
            have htake_uw : (u ++ w ++ v).take i = u ++ w.take j := by
              rw [List.take_append_of_le_length (by rw [List.length_append]; exact Nat.le_of_lt h2),
                show i = u.length + j by omega, List.take_add, List.take_left, List.drop_left]
            rw [htake_uw]
            by_cases hjk : j < k
            · have hsub0 : j - k = 0 := by omega
              rw [hsub0, List.drop_zero, List.length_append, List.length_take,
                Nat.min_eq_left (Nat.le_of_lt hj), show u.length + j = i by omega]
            · have hge_k : k ≤ j := Nat.not_lt.mp hjk
              have hlen_wj : ((w.take j).drop (j - k)).length = k := by simp; omega
              rw [show (u ++ (w.take j).drop (j - k)).length - k = u.length by
                  rw [List.length_append, hlen_wj]; omega,
                List.drop_left, show i - k = u.length + (j - k) by omega,
                drop_add_eq, List.drop_left]
          · have hge2 : u.length + w.length ≤ i := Nat.not_lt.mp h2
            let j := i - (u.length + w.length)
            have hi_all : i < (u ++ w ++ v).length := by simpa [length_tagPrev] using hi₁
            have hjv : j < v.length := by simp at hi_all; omega
            rw [List.getElem_append_right (by rw [hlen_lhs]; exact hge2), List.getElem_drop]
            have hkj_lt : k + (i - (tagPrev k u ++
                (tagPrev k w).map (fun ap ↦ (ap.1, lastLetters k (u ++ ap.2.1)))).length) <
                (tagPrev k (b.1.1 ++ v)).length := by
              rw [hlen_lhs, length_tagPrev, List.length_append, b.2]; omega
            rw [getElem_tagPrev k (b.1.1 ++ v) _ hkj_lt, getElem_tagPrev]
            have hd_idx : k + (i - (tagPrev k u ++
                (tagPrev k w).map (fun ap ↦ (ap.1, lastLetters k (u ++ ap.2.1)))).length) =
                k + j := by rw [hlen_lhs]
            have hfst : (u ++ w ++ v)[i]'hi_all =
                (b.1.1 ++ v)[k + j]'(by rw [List.length_append, b.2]; omega) := by
              have hge2' : (u ++ w).length ≤ i := by rw [List.length_append]; exact hge2
              have hA : (u ++ w ++ v)[i]'hi_all = v[j]'hjv := by
                rw [List.getElem_append_right hge2']
                congr 1; simp [j]
              have hB : (b.1.1 ++ v)[k + j]'(by rw [List.length_append, b.2]; omega) =
                  v[j]'hjv := by
                rw [List.getElem_append_right (by rw [b.2]; omega)]
                congr 1
                rw [b.2]; omega
              exact hA.trans hB.symm
            have hw_split : w = w.take (w.length - k) ++ b.1.1 := by
              have hb_val : w.drop (w.length - k) = b.1.1 := congrArg Subtype.val hb
              rw [← hb_val, List.take_append_drop]
            have hsnd : ((u ++ w ++ v).take i).drop (i - k) =
                ((b.1.1 ++ v).take (k + j)).drop (k + j - k) := by
              have huw_eq : u ++ w ++ v = (u ++ w.take (w.length - k)) ++ (b.1.1 ++ v) := by
                conv_lhs => rw [hw_split]
                simp [List.append_assoc]
              let P0 := u ++ w.take (w.length - k)
              have hP0_len : P0.length = u.length + w.length - k := by simp [P0]; omega
              have hi_eq : i = P0.length + (k + j) := by omega
              have hik_eq : i - k = P0.length + (k + j - k) := by omega
              rw [huw_eq]
              change ((P0 ++ (b.1.1 ++ v)).take i).drop (i - k) = _
              rw [hik_eq, hi_eq, List.take_add, List.take_left, List.drop_left,
                drop_add_eq, List.drop_left]
            refine Prod.ext ?_ (Subtype.ext ?_)
            · simp only [hd_idx]; exact hfst
            · dsimp; simpa only [hd_idx] using hsnd
    let n_left : N := fN (FreeMonoid.ofList (tagPrev k u))
    let g_mid : FreeMonoid (β × BoundedWord β k) →* N :=
      FreeMonoid.lift fun ap ↦ fN (FreeMonoid.of (ap.1, lastLetters k (u ++ ap.2.1)))
    have hg_mid : ∀ z : List (β × BoundedWord β k),
        g_mid (FreeMonoid.ofList z) =
          fN (FreeMonoid.ofList (z.map fun ap ↦ (ap.1, lastLetters k (u ++ ap.2.1)))) := by
      intro z
      induction z with
      | nil => simp
      | cons x z ih =>
        have h1 : FreeMonoid.ofList (x :: z) = FreeMonoid.of x * FreeMonoid.ofList z := rfl
        rw [h1, map_mul, FreeMonoid.lift_eval_of, ih, List.map_cons, ← List.singleton_append,
          FreeMonoid.ofList_append, map_mul]
        rfl
    let L_long (b : FullB) : _root_.Language β :=
      {w : List β | k ≤ w.length ∧ lastLetters k w = b.1 ∧ w ∈ Q}
    have hlong_b : ∀ b : FullB, DelayWreathLang β V (L_long b) := fun b ↦ by
      let n_right : N := fN (FreeMonoid.ofList ((tagPrev k (b.1.1 ++ v)).drop k))
      let L_b : _root_.Language (β × BoundedWord β k) :=
        (g_mid ∘ FreeMonoid.ofList) ⁻¹' {m : N | n_left * m * n_right ∈ FN}
      have hL_b_reg : L_b.IsRegular := _root_.Language.IsRegular.of_finite_monoid g_mid _
      have hL_b_V : V.Contains L_b.SyntacticMonoid :=
        V.contains_of_divides hV
          (PaperLib.Language.syntacticMonoid_divides_of_recognizes g_mid _ rfl)
      let L₁ : _root_.Language β := {w : List β | k ≤ w.length}
      let L₂ : _root_.Language β := {w : List β | lastLetters k w ∈ ({b.1} : Set _)}
      let L₃ : _root_.Language β := {w : List β | tagPrev k w ∈ L_b}
      have hEq : L_long b = (L₁ ⊓ L₂) ⊓ L₃ := by
        ext w
        change (k ≤ w.length ∧ lastLetters k w = b.1 ∧ tagPrev k (u ++ w ++ v) ∈ L') ↔
          ((k ≤ w.length ∧ lastLetters k w = b.1) ∧
            n_left * g_mid (FreeMonoid.ofList (tagPrev k w)) * n_right ∈ FN)
        refine ⟨fun ⟨hge, hb, hQ⟩ ↦ ⟨⟨hge, hb⟩, ?_⟩, fun ⟨⟨hge, hb⟩, hN⟩ ↦ ⟨hge, hb, ?_⟩⟩
        · rw [hrecN, htag_split w b hge hb, FreeMonoid.ofList_append, FreeMonoid.ofList_append,
            map_mul, map_mul, ← hg_mid] at hQ
          exact hQ
        · rw [hrecN, htag_split w b hge hb, FreeMonoid.ofList_append, FreeMonoid.ofList_append,
            map_mul, map_mul, ← hg_mid]
          exact hN
      rw [hEq]
      exact .inter (.inter (delayWreathLang_length_ge V k) (.of_last_letters k {b.1}))
        (.of_tagged k hL_b_reg hL_b_V)
    let L_shortQ : _root_.Language β := {w : List β | w.length < k ∧ w ∈ Q}
    have hEqQ : Q = L_shortQ + (⨆ b : FullB, L_long b : _root_.Language β) := by
      ext w
      rw [_root_.Language.mem_add, mem_iSup_lang]
      by_cases hlt : w.length < k
      · refine ⟨fun h ↦ Or.inl ⟨hlt, h⟩, ?_⟩
        rintro (⟨_, h⟩ | ⟨_, hge, _, _⟩)
        · exact h
        · omega
      · have hge : k ≤ w.length := Nat.not_lt.mp hlt
        have hblen : (lastLetters k w).1.length = k := by
          rw [val_lastLetters, List.length_drop]; omega
        refine ⟨fun h ↦ Or.inr ⟨⟨lastLetters k w, hblen⟩, hge, rfl, h⟩, ?_⟩
        rintro (⟨hlt', _⟩ | ⟨_, _, _, h⟩)
        · change w.length < k at hlt'; omega
        · exact h
    change DelayWreathLang β V Q
    rw [hEqQ]
    exact .union (hshort k Q) (delayWreathLang_iSup hlong_b)
  | @union K₁ K₂ _ _ ih₁ ih₂ =>
    have hEq : PaperLib.Language.twoSidedQuotient u v (K₁ + K₂) =
        PaperLib.Language.twoSidedQuotient u v K₁ +
          PaperLib.Language.twoSidedQuotient u v K₂ :=
      Set.ext fun w ↦ (_root_.Language.mem_add K₁ K₂ (u ++ w ++ v)).trans
        (_root_.Language.mem_add (PaperLib.Language.twoSidedQuotient u v K₁)
          (PaperLib.Language.twoSidedQuotient u v K₂) w).symm
    rw [hEq]
    exact .union ih₁ ih₂
  | @inter K₁ K₂ _ _ ih₁ ih₂ =>
    have hEq : PaperLib.Language.twoSidedQuotient u v (K₁ ⊓ K₂) =
        PaperLib.Language.twoSidedQuotient u v K₁ ⊓
          PaperLib.Language.twoSidedQuotient u v K₂ := rfl
    rw [hEq]
    exact .inter ih₁ ih₂

private lemma flatMap_length_ge {α β : Type*} {g : α → List β} (hg : ∀ a, g a ≠ []) :
    ∀ u : List α, u.length ≤ (u.flatMap g).length
  | [] => Nat.zero_le 0
  | a :: u => by
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have ha : 1 ≤ (g a).length := List.length_pos_iff.mpr (hg a)
    have hu := flatMap_length_ge hg u
    omega

theorem delayWreathLang_preimage_nonempty_hom {α β : Type}
    {V : MonoidVariety} {g : α → List β} (hg : ∀ a, g a ≠ []) {K : _root_.Language β}
    (hK : DelayWreathLang β V K) :
    DelayWreathLang α V ({w : List α | w.flatMap g ∈ K} : _root_.Language α) := by
  induction hK with
  | of_last_letters k S =>
    have hlast : ∀ w : List α,
        lastLetters k (w.flatMap g) = lastLetters k ((lastLetters k w).1.flatMap g) := fun w ↦ by
      apply Subtype.ext
      dsimp only [val_lastLetters]
      rcases le_or_gt w.length k with hle | hgt
      · rw [show w.length - k = 0 by omega, List.drop_zero]
      · have hw_split : w = w.take (w.length - k) ++ w.drop (w.length - k) :=
          (List.take_append_drop _ _).symm
        let u₂ := w.drop (w.length - k)
        have hu₂_len : u₂.length = k := by dsimp [u₂]; rw [List.length_drop]; omega
        have hfg_ge : k ≤ (u₂.flatMap g).length := hu₂_len ▸ flatMap_length_ge hg u₂
        conv_lhs => rw [hw_split, List.flatMap_append]
        have hsub : ((w.take (w.length - k)).flatMap g ++ u₂.flatMap g).length - k =
            ((w.take (w.length - k)).flatMap g).length + ((u₂.flatMap g).length - k) := by
          rw [List.length_append]; omega
        rw [hsub, drop_add_eq, List.drop_left]
    let L_in : _root_.Language α :=
      {w | w.flatMap g ∈ ({z | lastLetters k z ∈ S} : _root_.Language β)}
    let L_out : _root_.Language α :=
      {w | lastLetters k w ∈ {b : BoundedWord α k | lastLetters k (b.1.flatMap g) ∈ S}}
    have hEq : L_in = L_out := by
      ext w
      change lastLetters k (w.flatMap g) ∈ S ↔ lastLetters k ((lastLetters k w).1.flatMap g) ∈ S
      rw [hlast w]
    change DelayWreathLang α V L_in
    rw [hEq]
    exact .of_last_letters k _
  | @of_tagged k L' hreg hV =>
    let N := L'.SyntacticMonoid
    have _ : Finite N := (_root_.Language.IsRegular.iff_finite_syntacticMonoid L').mp hreg
    let fN := L'.homSyntacticMonoid
    let FN : Set N := (fN ∘ FreeMonoid.ofList) '' L'
    have hrecN : ∀ z, z ∈ L' ↔ fN (FreeMonoid.ofList z) ∈ FN := fun z ↦ by
      refine ⟨fun hz ↦ ⟨z, hz, rfl⟩, ?_⟩
      rintro ⟨y, hy, heq⟩
      have hmy := (_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mp heq) [] []
      simp only [List.nil_append, List.append_nil] at hmy
      exact hmy.mp hy
    let chunk : α × BoundedWord α k → List (β × BoundedWord β k) := fun ap ↦
      let prefβ := (lastLetters k (ap.2.1.flatMap g)).1
      (tagPrev k (prefβ ++ g ap.1)).drop prefβ.length
    have htag_flat : ∀ w : List α,
        tagPrev k (w.flatMap g) = (tagPrev k w).flatMap chunk := by
      intro w
      induction w using List.reverseRecOn with
      | nil => simp
      | append_singleton w a ih =>
        rw [List.flatMap_append, List.flatMap_singleton, tagPrev_append_singleton,
          List.flatMap_append, List.flatMap_singleton, ← ih]
        let A := w.flatMap g
        let B := g a
        let P := (lastLetters k ((lastLetters k w).1.flatMap g)).1
        have hAP : lastLetters k A = ⟨P, (lastLetters k _).2⟩ := by
          apply Subtype.ext
          dsimp [A, P, val_lastLetters]
          rcases le_or_gt w.length k with hle | hgt
          · rw [show w.length - k = 0 by omega, List.drop_zero]
          · have hw_split : w = w.take (w.length - k) ++ w.drop (w.length - k) :=
              (List.take_append_drop _ _).symm
            have hge : k ≤ ((w.drop (w.length - k)).flatMap g).length := by
              have h1 := flatMap_length_ge hg (w.drop (w.length - k))
              rw [List.length_drop] at h1; omega
            conv_lhs => rw [hw_split, List.flatMap_append]
            rw [List.length_append,
              show ((w.take (w.length - k)).flatMap g).length +
                ((w.drop (w.length - k)).flatMap g).length - k =
                ((w.take (w.length - k)).flatMap g).length +
                (((w.drop (w.length - k)).flatMap g).length - k) by omega,
              drop_add_eq, List.drop_left]
        change tagPrev k (A ++ B) = tagPrev k A ++ (tagPrev k (P ++ B)).drop P.length
        apply List.ext_getElem
        · simp [length_tagPrev]
        · intro i hi₁ hi₂
          by_cases hlt : i < A.length
          · rw [List.getElem_append_left (by rw [length_tagPrev]; exact hlt), getElem_tagPrev,
              getElem_tagPrev]
            refine Prod.ext (List.getElem_append_left hlt) (Subtype.ext ?_)
            dsimp
            rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
          · have hge : A.length ≤ i := Nat.not_lt.mp hlt
            let j := i - A.length
            have hiAB : i < (A ++ B).length := by simpa [length_tagPrev] using hi₁
            have hjB : j < B.length := by simp at hiAB; omega
            rw [List.getElem_append_right (by rw [length_tagPrev]; exact hge), List.getElem_drop]
            have hPB : P.length + j < (P ++ B).length := by
              simp only [List.length_append, add_lt_add_iff_left]; exact hjB
            have hPB_tag : P.length + (i - (tagPrev k A).length) <
                (tagPrev k (P ++ B)).length := by
              rw [length_tagPrev, length_tagPrev]; exact hPB
            rw [getElem_tagPrev k (P ++ B) _ hPB_tag, getElem_tagPrev]
            have hd_idx : P.length + (i - (tagPrev k A).length) = P.length + j := by
              rw [length_tagPrev]
            have hfst : (A ++ B)[i]'hiAB = (P ++ B)[P.length + j]'hPB := by
              have h1 : (A ++ B)[i]'hiAB = B[j]'hjB := List.getElem_append_right hge
              have h2 : (P ++ B)[P.length + j]'hPB = B[j]'hjB := by
                rw [List.getElem_append_right (Nat.le_add_right P.length j)]
                congr 1; omega
              exact h1.trans h2.symm
            have hP_eq : A.drop (A.length - k) = P := congrArg Subtype.val hAP
            have hsnd : ((A ++ B).take i).drop (i - k) =
                ((P ++ B).take (P.length + j)).drop (P.length + j - k) := by
              rcases le_or_gt A.length k with hAle | hAgt
              · have hAP_self : A = P := by
                  rw [← hP_eq, show A.length - k = 0 by omega, List.drop_zero]
                have hij : i = P.length + j := by rw [← hAP_self]; omega
                simp [hAP_self, hij]
              · have hP_len : P.length = k := by
                  rw [← hP_eq, List.length_drop]; omega
                have hA_split : A = A.take (A.length - k) ++ P := by
                  rw [← hP_eq, List.take_append_drop]
                let A0 := A.take (A.length - k)
                have hA0_len : A0.length = A.length - k := by
                  rw [List.length_take]; omega
                have hi_eq : i = A0.length + (P.length + j) := by omega
                have hik_eq : i - k = A0.length + (P.length + j - k) := by omega
                have hAB_eq : A ++ B = A0 ++ (P ++ B) := by
                  conv_lhs => rw [hA_split]
                  simp [A0, List.append_assoc]
                rw [hAB_eq, hik_eq, hi_eq, List.take_add, List.take_left, List.drop_left,
                  drop_add_eq, List.drop_left]
            refine Prod.ext ?_ (Subtype.ext ?_)
            · simp only [hd_idx]; exact hfst
            · dsimp; simpa only [hd_idx] using hsnd
    let gN : FreeMonoid (α × BoundedWord α k) →* N :=
      FreeMonoid.lift fun ap ↦ fN (FreeMonoid.ofList (chunk ap))
    have hgN : ∀ z : List (α × BoundedWord α k),
        gN (FreeMonoid.ofList z) = fN (FreeMonoid.ofList (z.flatMap chunk)) := by
      intro z
      induction z with
      | nil => simp
      | cons x z ih =>
        have h1 : FreeMonoid.ofList (x :: z) = FreeMonoid.of x * FreeMonoid.ofList z := rfl
        rw [h1, map_mul, FreeMonoid.lift_eval_of, ih, List.flatMap_cons,
          FreeMonoid.ofList_append, map_mul]
    let L_α : _root_.Language (α × BoundedWord α k) := (gN ∘ FreeMonoid.ofList) ⁻¹' FN
    have hL_α_reg : L_α.IsRegular := _root_.Language.IsRegular.of_finite_monoid gN FN
    have hL_α_V : V.Contains L_α.SyntacticMonoid :=
      V.contains_of_divides hV
        (PaperLib.Language.syntacticMonoid_divides_of_recognizes gN FN rfl)
    let L_in : _root_.Language α :=
      {w | w.flatMap g ∈ ({z | tagPrev k z ∈ L'} : _root_.Language β)}
    let L_out : _root_.Language α := {w | tagPrev k w ∈ L_α}
    have hEq : L_in = L_out := by
      ext w
      change tagPrev k (w.flatMap g) ∈ L' ↔ gN (FreeMonoid.ofList (tagPrev k w)) ∈ FN
      rw [hrecN, htag_flat w, hgN]
    change DelayWreathLang α V L_in
    rw [hEq]
    exact .of_tagged k hL_α_reg hL_α_V
  | @union K₁ K₂ _ _ ih₁ ih₂ =>
    let L₁ : _root_.Language α := {w : List α | w.flatMap g ∈ K₁}
    let L₂ : _root_.Language α := {w : List α | w.flatMap g ∈ K₂}
    have hEq : ({w : List α | w.flatMap g ∈ K₁ + K₂} : _root_.Language α) = L₁ + L₂ :=
      Set.ext fun w ↦ (_root_.Language.mem_add K₁ K₂ (w.flatMap g)).trans
        (_root_.Language.mem_add L₁ L₂ w).symm
    rw [hEq]
    exact .union ih₁ ih₂
  | @inter K₁ K₂ _ _ ih₁ ih₂ =>
    let L₁ : _root_.Language α := {w : List α | w.flatMap g ∈ K₁}
    let L₂ : _root_.Language α := {w : List α | w.flatMap g ∈ K₂}
    have hEq : ({w : List α | w.flatMap g ∈ K₁ ⊓ K₂} : _root_.Language α) = L₁ ⊓ L₂ := rfl
    rw [hEq]
    exact .inter ih₁ ih₂

/-! ### 2. Eilenberg Characterization of `delaySemigroupVariety V` (`V * D`) -/

theorem delaySemigroupVariety_contains_of_delayWreath {V : MonoidVariety} {β : Type}
    [Finite β] [Nonempty β] {K : _root_.Language β} (hK : DelayWreathLang β V K) :
    (delaySemigroupVariety V).Contains (SyntacticSemigroup K) := by
  classical
  let _ : Fintype β := Fintype.ofFinite β
  have hpos : 0 < Fintype.card β := Fintype.card_pos
  let m := Fintype.card β - 1
  have hm : m + 1 = Fintype.card β := Nat.sub_add_cancel hpos
  let e : Fin (m + 1) ≃ β := (finCongr hm).trans (Fintype.equivFin β).symm
  let Km : _root_.Language (Fin (m + 1)) := {w | w.flatMap (fun i ↦ [e i]) ∈ K}
  have hKm : DelayWreathLang (Fin (m + 1)) V Km :=
    delayWreathLang_preimage_nonempty_hom (fun _ ↦ List.cons_ne_nil _ _) hK
  have hflat_eq : ∀ w : List (Fin (m + 1)), w.flatMap (fun i ↦ [e i]) = w.map e := fun w ↦ by
    induction w with
    | nil => rfl
    | cons i w ih => simp [ih]
  have hcongr : ∀ w₁ w₂ : List β,
      Km.homSyntacticMonoid (FreeMonoid.ofList (w₁.map e.symm)) =
        Km.homSyntacticMonoid (FreeMonoid.ofList (w₂.map e.symm)) ↔
      K.homSyntacticMonoid (FreeMonoid.ofList w₁) =
        K.homSyntacticMonoid (FreeMonoid.ofList w₂) := fun w₁ w₂ ↦ by
    simp only [_root_.Language.homSyntacticMonoid_iff_myhillCongruence]
    constructor
    · intro h x y
      have h' := h (x.map e.symm) (y.map e.symm)
      change (x.map e.symm ++ w₁.map e.symm ++ y.map e.symm).flatMap (fun i ↦ [e i]) ∈ K ↔
        (x.map e.symm ++ w₂.map e.symm ++ y.map e.symm).flatMap (fun i ↦ [e i]) ∈ K at h'
      simpa [hflat_eq, List.map_append, List.append_assoc] using h'
    · intro h x y
      change (x ++ w₁.map e.symm ++ y).flatMap (fun i ↦ [e i]) ∈ K ↔
        (x ++ w₂.map e.symm ++ y).flatMap (fun i ↦ [e i]) ∈ K
      simpa [hflat_eq, List.map_append, List.append_assoc] using h (x.map e) (y.map e)
  let g : SyntacticSemigroup K →ₙ* SyntacticSemigroup Km :=
    { toFun := fun s ↦
        ⟨Km.homSyntacticMonoid (FreeMonoid.ofList ((Classical.choose s.2).map e.symm)),
          (Classical.choose s.2).map e.symm,
          fun hnil ↦ (Classical.choose_spec s.2).1 (List.map_eq_nil_iff.mp hnil), rfl⟩
      map_mul' := fun s₁ s₂ ↦ Subtype.ext <| by
        have h₁ := Classical.choose_spec s₁.2
        have h₂ := Classical.choose_spec s₂.2
        have hm12 := Classical.choose_spec ((syntacticSubsemigroup K).mul_mem s₁.2 s₂.2)
        have hEqK : K.homSyntacticMonoid
            (FreeMonoid.ofList (Classical.choose ((syntacticSubsemigroup K).mul_mem s₁.2 s₂.2))) =
            K.homSyntacticMonoid
              (FreeMonoid.ofList (Classical.choose s₁.2 ++ Classical.choose s₂.2)) := by
          rw [hm12.2, FreeMonoid.ofList_append, map_mul, h₁.2, h₂.2]
        change Km.homSyntacticMonoid
            (FreeMonoid.ofList
              ((Classical.choose ((syntacticSubsemigroup K).mul_mem s₁.2 s₂.2)).map e.symm)) =
          Km.homSyntacticMonoid (FreeMonoid.ofList ((Classical.choose s₁.2).map e.symm)) *
            Km.homSyntacticMonoid (FreeMonoid.ofList ((Classical.choose s₂.2).map e.symm))
        rw [(hcongr _ _).mpr hEqK, List.map_append, FreeMonoid.ofList_append, map_mul] }
  have hg_inj : Function.Injective g := fun s₁ s₂ hEq ↦ Subtype.ext <| by
    have h₁ := Classical.choose_spec s₁.2
    have h₂ := Classical.choose_spec s₂.2
    have hKmEq : Km.homSyntacticMonoid (FreeMonoid.ofList ((Classical.choose s₁.2).map e.symm)) =
        Km.homSyntacticMonoid (FreeMonoid.ofList ((Classical.choose s₂.2).map e.symm)) :=
      congrArg Subtype.val hEq
    exact h₁.2.symm.trans (((hcongr _ _).mp hKmEq).trans h₂.2)
  have hdiv : SemigroupDivides (SyntacticSemigroup K) (SyntacticSemigroup Km) := by
    let U : Subsemigroup (SyntacticSemigroup Km) :=
      { carrier := Set.range g
        mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul g a b⟩ }
    let invG : U →ₙ* SyntacticSemigroup K :=
      { toFun := fun u ↦ Classical.choose u.2
        map_mul' := fun u₁ u₂ ↦ hg_inj <| by
          rw [map_mul, Classical.choose_spec u₁.2, Classical.choose_spec u₂.2,
            Classical.choose_spec (U.mul_mem u₁.2 u₂.2)] }
    exact ⟨U, invG, fun s ↦ ⟨⟨g s, s, rfl⟩, hg_inj (Classical.choose_spec (⟨g s, s, rfl⟩ : U).2)⟩⟩
  have hKm_reg : Km.IsRegular := delayWreathLang_isRegular hKm
  have _ : Finite Km.SyntacticMonoid :=
    (_root_.Language.IsRegular.iff_finite_syntacticMonoid Km).mp hKm_reg
  let _ : Fintype (SyntacticSemigroup Km) := Fintype.ofFinite (SyntacticSemigroup Km)
  have hposS : 0 < Fintype.card (SyntacticSemigroup Km) := Fintype.card_pos
  let p := Fintype.card (SyntacticSemigroup Km) - 1
  have hp : p + 1 = Fintype.card (SyntacticSemigroup Km) := Nat.sub_add_cancel hposS
  let eS : FinCarrier (p + 1) ≃ SyntacticSemigroup Km :=
    ((FinCarrier.equivFin (p + 1)).trans (finCongr hp)).trans
      (Fintype.equivFin (SyntacticSemigroup Km)).symm
  let instP : Semigroup (FinCarrier (p + 1)) := eS.semigroup
  let _ : Semigroup (FinCarrier (p + 1)) := instP
  let heqS : FinCarrier (p + 1) ≃* SyntacticSemigroup Km :=
    { eS with map_mul' := fun _ _ ↦ eS.apply_symm_apply _ }
  have hmemP : (delaySemigroupVariety V).memFin p instP := by
    intro W hW
    have hWKm : W.Contains (SyntacticSemigroup Km) := hW m Km hKm
    exact (W.contains_fin_iff p instP).mp
      (W.contains_of_divides hWKm (SemigroupDivides.of_mulEquiv heqS))
  exact (delaySemigroupVariety V).contains_of_divides
    ((delaySemigroupVariety V).contains_of_divides
      ((delaySemigroupVariety V).contains_fin_iff p instP |>.mpr hmemP)
      (SemigroupDivides.of_mulEquiv heqS.symm))
    hdiv

/-- Predicate asserting that every language over any finite alphabet recognized by `S` on non-empty
words belongs to `DelayWreathLang β V`. -/
@[expose]
def RecognizesByDelay (V : MonoidVariety) (S : Type*) [Semigroup S] : Prop :=
  ∀ (β : Type) [Finite β] (φ : β → S) (F : Set S),
    DelayWreathLang β V {w : List β | w ≠ [] ∧
      SemigroupWithOne.evalMorph S (FreeMonoid.ofList (w.map φ)) ∈ SemigroupWithOne.coeHom S '' F}

private lemma recognizesByDelay_of_subsingleton (V : MonoidVariety) (S : Type*) [Semigroup S]
    [Subsingleton S] : RecognizesByDelay V S := by
  intro β _ φ F
  by_cases hneF : F.Nonempty
  · obtain ⟨s₀, hs₀⟩ := hneF
    have hEq : ({w : List β | w ≠ [] ∧ SemigroupWithOne.evalMorph S
        (FreeMonoid.ofList (w.map φ)) ∈ SemigroupWithOne.coeHom S '' F} : _root_.Language β) =
        ({w : List β | 1 ≤ w.length} : _root_.Language β) := by
      ext w
      rcases w with _ | ⟨a, w⟩
      · simp
      · have hne_map : (a :: w).map φ ≠ [] := List.cons_ne_nil _ _
        obtain ⟨t, ht⟩ := SemigroupWithOne.evalMorph_ne_nil hne_map
        refine ⟨fun _ ↦ Nat.succ_le_succ (Nat.zero_le _),
          fun _ ↦ ⟨List.cons_ne_nil _ _, s₀, hs₀, ?_⟩⟩
        rw [ht, Subsingleton.elim s₀ t]
    rw [hEq]
    exact delayWreathLang_length_ge V 1
  · have hF : F = ∅ := Set.not_nonempty_iff_eq_empty.mp hneF
    have hEq : ({w : List β | w ≠ [] ∧ SemigroupWithOne.evalMorph S
        (FreeMonoid.ofList (w.map φ)) ∈ SemigroupWithOne.coeHom S '' F} : _root_.Language β) =
        (0 : _root_.Language β) := by
      ext w
      change (w ≠ [] ∧ SemigroupWithOne.evalMorph S (FreeMonoid.ofList (w.map φ)) ∈
        SemigroupWithOne.coeHom S '' F) ↔ False
      rw [hF]
      simp
    rw [hEq]
    exact delayWreathLang_zero β V

theorem evalMorph_map_hom {S T : Type*} [Semigroup S] [Semigroup T] (f : S →ₙ* T) :
    ∀ {z : List S}, z ≠ [] → ∀ s : S,
      SemigroupWithOne.evalMorph S (FreeMonoid.ofList z) = SemigroupWithOne.coeHom S s →
      SemigroupWithOne.evalMorph T (FreeMonoid.ofList (z.map f)) =
        SemigroupWithOne.coeHom T (f s) := by
  intro z hz
  induction z with
  | nil => exact absurd rfl hz
  | cons a rest ih =>
    intro s hs
    rcases rest with _ | ⟨b, rest'⟩
    · have h1 : SemigroupWithOne.evalMorph S (FreeMonoid.of a) = SemigroupWithOne.coeHom S s := hs
      rw [SemigroupWithOne.evalMorph_of] at h1
      have ha : a = s := SemigroupWithOne.coeHom_injective h1
      subst ha
      exact SemigroupWithOne.evalMorph_of (f a)
    · obtain ⟨s', hs'⟩ := SemigroupWithOne.evalMorph_ne_nil (List.cons_ne_nil b rest')
      have hcons : FreeMonoid.ofList (a :: b :: rest') =
          FreeMonoid.of a * FreeMonoid.ofList (b :: rest') := rfl
      rw [hcons, map_mul, SemigroupWithOne.evalMorph_of, hs', ← map_mul] at hs
      have has' : a * s' = s := SemigroupWithOne.coeHom_injective hs
      subst has'
      have ih' := ih (List.cons_ne_nil b rest') s' hs'
      simp only [List.map_cons] at ih' ⊢
      have hconsT : FreeMonoid.ofList (f a :: f b :: List.map f rest') =
          FreeMonoid.of (f a) * FreeMonoid.ofList (f b :: List.map f rest') := rfl
      rw [hconsT, map_mul, SemigroupWithOne.evalMorph_of, ih', ← map_mul, map_mul f]

private lemma recognizesByDelay_of_divides {V : MonoidVariety} {S T : Type*} [Semigroup S]
    [Semigroup T] (hT : RecognizesByDelay V T) (hdiv : SemigroupDivides S T) :
    RecognizesByDelay V S := by
  classical
  rcases hdiv with ⟨U, g, hg_surj⟩
  intro β _ φ F
  let liftU : β → U := fun b ↦ Classical.choose (hg_surj (φ b))
  have hliftU : ∀ b, g (liftU b) = φ b := fun b ↦ Classical.choose_spec (hg_surj (φ b))
  let inclU : U →ₙ* T := { toFun := Subtype.val, map_mul' := fun _ _ ↦ rfl }
  let φT : β → T := fun b ↦ (liftU b).1
  let FT : Set T := Subtype.val '' (g ⁻¹' F)
  have hEq : ({w : List β | w ≠ [] ∧ SemigroupWithOne.evalMorph S
      (FreeMonoid.ofList (w.map φ)) ∈ SemigroupWithOne.coeHom S '' F} : _root_.Language β) =
      ({w : List β | w ≠ [] ∧ SemigroupWithOne.evalMorph T
        (FreeMonoid.ofList (w.map φT)) ∈ SemigroupWithOne.coeHom T '' FT} : _root_.Language β) := by
    ext w
    refine and_congr_right fun hw ↦ ?_
    have hwU : w.map liftU ≠ [] := fun hnil ↦ hw (List.map_eq_nil_iff.mp hnil)
    obtain ⟨u, hu⟩ := SemigroupWithOne.evalMorph_ne_nil hwU
    have hmapS : w.map φ = (w.map liftU).map g := by
      simp [List.map_map, Function.comp_def, hliftU]
    have hmapT : w.map φT = (w.map liftU).map inclU := by
      simp [φT, inclU, List.map_map, Function.comp_def]
    have hevS : SemigroupWithOne.evalMorph S (FreeMonoid.ofList (w.map φ)) =
        SemigroupWithOne.coeHom S (g u) := by
      rw [hmapS]; exact evalMorph_map_hom g hwU u hu
    have hevT : SemigroupWithOne.evalMorph T (FreeMonoid.ofList (w.map φT)) =
        SemigroupWithOne.coeHom T u.1 := by
      rw [hmapT]; exact evalMorph_map_hom inclU hwU u hu
    rw [hevS, hevT]
    simp only [Set.mem_image, SemigroupWithOne.coeHom_injective.eq_iff, FT, Subtype.coe_inj,
      exists_eq_right, Set.mem_preimage]
  rw [hEq]
  exact hT β φT FT

private lemma recognizesByDelay_prod {V : MonoidVariety} {S T : Type} [Semigroup S] [Finite S]
    [Semigroup T] [Finite T] (hS : RecognizesByDelay V S) (hT : RecognizesByDelay V T) :
    RecognizesByDelay V (S × T) := by
  intro β _ φ F
  let Ftype := {p : S × T // p ∈ F}
  let LS (p : Ftype) : _root_.Language β :=
    {w : List β | w ≠ [] ∧ SemigroupWithOne.evalMorph S
      (FreeMonoid.ofList (w.map (Prod.fst ∘ φ))) ∈ SemigroupWithOne.coeHom S '' {p.1.1}}
  let LT (p : Ftype) : _root_.Language β :=
    {w : List β | w ≠ [] ∧ SemigroupWithOne.evalMorph T
      (FreeMonoid.ofList (w.map (Prod.snd ∘ φ))) ∈ SemigroupWithOne.coeHom T '' {p.1.2}}
  have hEq : ({w : List β | w ≠ [] ∧ SemigroupWithOne.evalMorph (S × T)
      (FreeMonoid.ofList (w.map φ)) ∈ SemigroupWithOne.coeHom (S × T) '' F} : _root_.Language β) =
      ⨆ p : Ftype, (LS p ⊓ LT p) := by
    refine Set.ext fun w ↦ ?_
    have hi : (w ∈ (⨆ p : Ftype, (LS p ⊓ LT p) : _root_.Language β)) ↔
        ∃ p : Ftype, w ∈ LS p ∧ w ∈ LT p := Set.mem_iUnion
    refine Iff.trans ?_ hi.symm
    by_cases hw : w = []
    · subst hw
      exact ⟨fun h ↦ absurd rfl h.1, fun ⟨_, h⟩ ↦ absurd rfl h.1.1⟩
    · have hw_map : w.map φ ≠ [] := fun hnil ↦ hw (List.map_eq_nil_iff.mp hnil)
      obtain ⟨st, hst⟩ := SemigroupWithOne.evalMorph_ne_nil hw_map
      have h1 : SemigroupWithOne.evalMorph S (FreeMonoid.ofList (w.map (Prod.fst ∘ φ))) =
          SemigroupWithOne.coeHom S st.1 := by
        rw [← List.map_map]
        exact evalMorph_map_hom (MulHom.fst S T) hw_map st hst
      have h2 : SemigroupWithOne.evalMorph T (FreeMonoid.ofList (w.map (Prod.snd ∘ φ))) =
          SemigroupWithOne.coeHom T st.2 := by
        rw [← List.map_map]
        exact evalMorph_map_hom (MulHom.snd S T) hw_map st hst
      change (w ≠ [] ∧ SemigroupWithOne.evalMorph (S × T) (FreeMonoid.ofList (w.map φ)) ∈
          SemigroupWithOne.coeHom (S × T) '' F) ↔
        ∃ p : Ftype,
          (w ≠ [] ∧ SemigroupWithOne.evalMorph S (FreeMonoid.ofList (w.map (Prod.fst ∘ φ))) ∈
            SemigroupWithOne.coeHom S '' {p.1.1}) ∧
          (w ≠ [] ∧ SemigroupWithOne.evalMorph T (FreeMonoid.ofList (w.map (Prod.snd ∘ φ))) ∈
            SemigroupWithOne.coeHom T '' {p.1.2})
      rw [hst, h1, h2]
      simp only [Set.mem_image, SemigroupWithOne.coeHom_injective.eq_iff, Set.mem_singleton_iff,
        exists_eq_left, exists_eq_right]
      exact ⟨fun ⟨_, hF⟩ ↦ ⟨⟨st, hF⟩, ⟨hw, rfl⟩, ⟨hw, rfl⟩⟩,
        fun ⟨⟨p, hp⟩, ⟨_, hp1⟩, ⟨_, hp2⟩⟩ ↦
          ⟨hw, Prod.ext (hp1 : p.1 = st.1) (hp2 : p.2 = st.2) ▸ hp⟩⟩
  rw [hEq]
  exact delayWreathLang_iSup fun p ↦ .inter (hS β _ _) (hT β _ _)

private lemma recognizesByDelay_of_syntactic {V : MonoidVariety} {m : ℕ}
    {K : _root_.Language (Fin (m + 1))} (hK : DelayWreathLang (Fin (m + 1)) V K) :
    RecognizesByDelay V (SyntacticSemigroup K) := by
  classical
  have hreg : K.IsRegular := delayWreathLang_isRegular hK
  have _ : Finite K.SyntacticMonoid :=
    (_root_.Language.IsRegular.iff_finite_syntacticMonoid K).mp hreg
  intro β _ φ F
  let rep : β → List (Fin (m + 1)) := fun b ↦ Classical.choose (φ b).2
  have hrep_ne : ∀ b, rep b ≠ [] := fun b ↦ (Classical.choose_spec (φ b).2).1
  have hrep_val : ∀ b, K.homSyntacticMonoid (FreeMonoid.ofList (rep b)) = (φ b).1 :=
    fun b ↦ (Classical.choose_spec (φ b).2).2
  have heval_rep : ∀ {w : List β} (hw : w ≠ []),
      ∃ s : SyntacticSemigroup K,
        SemigroupWithOne.evalMorph (SyntacticSemigroup K) (FreeMonoid.ofList (w.map φ)) =
          SemigroupWithOne.coeHom _ s ∧
        s.1 = K.homSyntacticMonoid (FreeMonoid.ofList (w.flatMap rep)) := by
    intro w
    induction w with
    | nil => intro h; exact absurd rfl h
    | cons a rest ih =>
      intro _
      rcases rest with _ | ⟨b, rest'⟩
      · refine ⟨φ a, SemigroupWithOne.evalMorph_of (φ a), ?_⟩
        simp [hrep_val]
      · obtain ⟨s', hs'1, hs'2⟩ := ih (List.cons_ne_nil b rest')
        refine ⟨φ a * s', ?_, ?_⟩
        · have hcons : FreeMonoid.ofList (φ a :: φ b :: List.map φ rest') =
              FreeMonoid.of (φ a) * FreeMonoid.ofList (φ b :: List.map φ rest') := rfl
          simp only [List.map_cons] at hs'1 ⊢
          rw [hcons, map_mul, SemigroupWithOne.evalMorph_of, hs'1, ← map_mul]
        · change (φ a).1 * s'.1 = _
          rw [List.flatMap_cons, FreeMonoid.ofList_append, map_mul, ← hrep_val a, ← hs'2]
  have hsurjK : Function.Surjective (K.homSyntacticMonoid ∘ FreeMonoid.ofList) := fun q ↦ by
    obtain ⟨x, rfl⟩ := Con.mk'_surjective q
    exact ⟨x.toList, by simp [FreeMonoid.ofList_toList]⟩
  let repK : K.SyntacticMonoid → List (Fin (m + 1)) := fun q ↦ Classical.choose (hsurjK q)
  have hrepK : ∀ q, K.homSyntacticMonoid (FreeMonoid.ofList (repK q)) = q := fun q ↦
    Classical.choose_spec (hsurjK q)
  have hsing : ∀ s : SyntacticSemigroup K,
      DelayWreathLang (Fin (m + 1)) V
        ((K.homSyntacticMonoid ∘ FreeMonoid.ofList) ⁻¹' {s.1} :
          _root_.Language (Fin (m + 1))) := fun s ↦ by
    obtain ⟨w₀, _, hw₀⟩ := s.2
    rw [← hw₀]
    change DelayWreathLang (Fin (m + 1)) V
      ((K.homSyntacticMonoid ∘ FreeMonoid.ofList) ⁻¹'
        {K.homSyntacticMonoid (FreeMonoid.ofList w₀)} : _root_.Language (Fin (m + 1)))
    rw [PaperLib.Language.preimage_homSyntacticMonoid_singleton_eq K w₀ repK hrepK]
    refine delayWreathLang_iInf fun p ↦ ?_
    by_cases hmem : repK p.1 ++ w₀ ++ repK p.2 ∈ K
    · simp only [hmem, ↓reduceIte]
      exact delayWreathLang_twoSidedQuotient _ _ hK
    · simp only [hmem, ↓reduceIte]
      exact delayWreathLang_compl (delayWreathLang_twoSidedQuotient _ _ hK)
  let Ftype := {s : SyntacticSemigroup K // s ∈ F}
  let L_pre (s : Ftype) : _root_.Language β :=
    {w : List β | w.flatMap rep ∈
      ((K.homSyntacticMonoid ∘ FreeMonoid.ofList) ⁻¹' {s.1.1} :
        _root_.Language (Fin (m + 1)))}
  let L_len1 : _root_.Language β := {w : List β | 1 ≤ w.length}
  have hEq : ({w : List β | w ≠ [] ∧ SemigroupWithOne.evalMorph (SyntacticSemigroup K)
      (FreeMonoid.ofList (w.map φ)) ∈ SemigroupWithOne.coeHom _ '' F} : _root_.Language β) =
      L_len1 ⊓ (⨆ s : Ftype, L_pre s : _root_.Language β) := by
    ext w
    change (w ≠ [] ∧ SemigroupWithOne.evalMorph (SyntacticSemigroup K)
        (FreeMonoid.ofList (w.map φ)) ∈ SemigroupWithOne.coeHom _ '' F) ↔
      (1 ≤ w.length ∧ w ∈ (⨆ s : Ftype, L_pre s : _root_.Language β))
    rw [mem_iSup_lang]
    by_cases hw : w = []
    · subst hw
      exact ⟨fun h ↦ absurd rfl h.1, fun h ↦ by simp at h⟩
    · obtain ⟨s_w, hs_w1, hs_w2⟩ := heval_rep hw
      have hlen1 : 1 ≤ w.length := List.length_pos_iff.mpr hw
      rw [hs_w1]
      simp only [Set.mem_image, SemigroupWithOne.coeHom_injective.eq_iff, exists_eq_right]
      constructor
      · rintro ⟨_, hF⟩
        exact ⟨hlen1, ⟨s_w, hF⟩, hs_w2.symm⟩
      · rintro ⟨_, ⟨s, hsF⟩, hEq1⟩
        have hEq1' : K.homSyntacticMonoid (FreeMonoid.ofList (w.flatMap rep)) = s.1 := hEq1
        have hse : s_w = s := Subtype.ext (hs_w2.trans hEq1')
        exact ⟨hw, hse.symm ▸ hsF⟩
  rw [hEq]
  exact .inter (delayWreathLang_length_ge V 1)
    (delayWreathLang_iSup fun s ↦ delayWreathLang_preimage_nonempty_hom hrep_ne (hsing s.1))

theorem recognizesByDelay_of_contains {V : MonoidVariety} {S : Type*} [Semigroup S]
    (hS : (delaySemigroupVariety V).Contains S) : RecognizesByDelay V S := by
  let W_rec : SemigroupVariety :=
    { carrier := {x | @RecognizesByDelay V (FinCarrier (x.1 + 1)) x.2}
      unit_mem := fun inst ↦ @recognizesByDelay_of_subsingleton V (FinCarrier 1) inst inferInstance
      div_closed := fun instM instN hN hdiv ↦
        @recognizesByDelay_of_divides V _ _ instM instN hN hdiv
      prod_closed := fun instM instN instP hM hN hdiv ↦
        @recognizesByDelay_of_divides V _ _ instP (@Prod.instSemigroup _ _ instM instN)
          (@recognizesByDelay_prod V _ _ instM inferInstance instN inferInstance hM hN) hdiv }
  have hle : delaySemigroupVariety V ≤ W_rec := by
    refine sInf_le ?_
    intro m K hK
    have hreg : K.IsRegular := delayWreathLang_isRegular hK
    have _ : Finite K.SyntacticMonoid :=
      (_root_.Language.IsRegular.iff_finite_syntacticMonoid K).mp hreg
    have hrecK := recognizesByDelay_of_syntactic hK
    classical
    let _ : Fintype (SyntacticSemigroup K) := Fintype.ofFinite (SyntacticSemigroup K)
    let p := Fintype.card (SyntacticSemigroup K) - 1
    have hp : p + 1 = Fintype.card (SyntacticSemigroup K) :=
      Nat.sub_add_cancel Fintype.card_pos
    let eS : FinCarrier (p + 1) ≃ SyntacticSemigroup K :=
      ((FinCarrier.equivFin (p + 1)).trans (finCongr hp)).trans
        (Fintype.equivFin (SyntacticSemigroup K)).symm
    let instP : Semigroup (FinCarrier (p + 1)) := eS.semigroup
    let _ : Semigroup (FinCarrier (p + 1)) := instP
    let heqS : FinCarrier (p + 1) ≃* SyntacticSemigroup K :=
      { eS with map_mul' := fun _ _ ↦ eS.apply_symm_apply _ }
    exact ⟨p, instP, recognizesByDelay_of_divides hrecK (SemigroupDivides.of_mulEquiv heqS),
      SemigroupDivides.of_mulEquiv heqS.symm⟩
  rcases hS with ⟨n, inst, hmem, hdiv⟩
  exact @recognizesByDelay_of_divides V S (FinCarrier (n + 1)) _ inst (hle hmem) hdiv

theorem delaySemigroupVariety_contains_of_monoid {V : MonoidVariety} {M : Type}
    [Monoid M] [Finite M] (hM : V.Contains M) : (delaySemigroupVariety V).Contains M := by
  classical
  have _ : Nonempty M := ⟨1⟩
  let Lx : M → _root_.Language M := fun x ↦ {w : List M | w.prod = x}
  have hsingle : ∀ x : M, (delaySemigroupVariety V).Contains (SyntacticSemigroup (Lx x)) :=
    fun x ↦ by
      let g : FreeMonoid (M × BoundedWord M 0) →* M := FreeMonoid.lift Prod.fst
      let L' : _root_.Language (M × BoundedWord M 0) := (g ∘ FreeMonoid.ofList) ⁻¹' {x}
      have hL'_reg : L'.IsRegular := _root_.Language.IsRegular.of_finite_monoid g {x}
      have hL'_V : V.Contains L'.SyntacticMonoid :=
        V.contains_of_divides hM
          (PaperLib.Language.syntacticMonoid_divides_of_recognizes g {x} rfl)
      have hEq : Lx x = ({w | tagPrev 0 w ∈ L'} : _root_.Language M) := by
        ext w
        change w.prod = x ↔ g (FreeMonoid.ofList (tagPrev 0 w)) = x
        have hprod : ∀ u : List M, g (FreeMonoid.ofList (tagPrev 0 u)) = u.prod := fun u ↦ by
          induction u using List.reverseRecOn with
          | nil => simp
          | append_singleton u a ih =>
            rw [tagPrev_append_singleton, FreeMonoid.ofList_append, map_mul, ih,
              List.prod_append, List.prod_singleton]
            rfl
        rw [hprod w]
      rw [hEq]
      exact delaySemigroupVariety_contains_of_delayWreath (.of_tagged 0 hL'_reg hL'_V)
  let BigS := ∀ x : M, SyntacticSemigroup (Lx x)
  have huniv : (delaySemigroupVariety V).Contains BigS :=
    semigroupVariety_contains_pi (delaySemigroupVariety V) hsingle
  let emb : M →ₙ* BigS :=
    { toFun := fun m x ↦
        ⟨(Lx x).homSyntacticMonoid (FreeMonoid.ofList [m]), [m], List.cons_ne_nil _ _, rfl⟩
      map_mul' := fun m₁ m₂ ↦ funext fun x ↦ Subtype.ext <| by
        change _ = (Lx x).homSyntacticMonoid (FreeMonoid.ofList [m₁]) *
          (Lx x).homSyntacticMonoid (FreeMonoid.ofList [m₂])
        rw [← map_mul, ← FreeMonoid.ofList_append]
        apply _root_.Language.homSyntacticMonoid_iff_myhillCongruence.mpr
        intro u v
        change (u ++ [m₁ * m₂] ++ v).prod = x ↔ (u ++ ([m₁] ++ [m₂]) ++ v).prod = x
        simp [List.prod_append, mul_assoc] }
  have hemb_inj : Function.Injective emb := fun m₁ m₂ hEq ↦ by
    have hx := congrArg Subtype.val (congrFun hEq m₁)
    have hmy := (_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mp hx) [] []
    simp only [List.nil_append, List.append_nil] at hmy
    have hm1 : ([m₁] : List M).prod = m₁ := by simp
    have hm2 : ([m₂] : List M).prod = m₁ := hmy.mp hm1
    simp only [List.prod_singleton] at hm2
    exact hm2.symm
  let U : Subsemigroup BigS :=
    { carrier := Set.range emb
      mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul emb a b⟩ }
  let invEmb : U →ₙ* M :=
    { toFun := fun u ↦ Classical.choose u.2
      map_mul' := fun u₁ u₂ ↦ hemb_inj <| by
        rw [map_mul, Classical.choose_spec u₁.2, Classical.choose_spec u₂.2,
          Classical.choose_spec (U.mul_mem u₁.2 u₂.2)] }
  exact (delaySemigroupVariety V).contains_of_divides huniv
    ⟨U, invEmb, fun m ↦
      ⟨⟨emb m, m, rfl⟩, hemb_inj (Classical.choose_spec (⟨emb m, m, rfl⟩ : U).2)⟩⟩

end Papers.arxiv_2101_07495
