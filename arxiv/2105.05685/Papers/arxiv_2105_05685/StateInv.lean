module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Ingels, Romain Azaïs, "Isomorphic
   unordered labeled trees up to substitution ciphering", arXiv:2105.05685 (v1),
   https://arxiv.org/abs/2105.05685, DOI: https://doi.org/10.1007/978-3-030-79987-8_27. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05685.TreeCiphering
public import Papers.arxiv_2105_05685.SearchSpace
import Mathlib.Tactic

/-!
# Algorithm State Invariants, `Finpartition` Bridges, and Execution Soundness

This module formalizes the global structural and consistency invariants (`AlgoStructInv`,
`LabelExtendsBy`, `AlgoConsistent`, `AlgoUniversalConsistent`), the operational parent/label
closure invariant `AlgoExecInv` yielding completion soundness (`article.tex:733, 824`), and
reusable option-combinator and state-replacement lemmas for Sections 3.2–3.4 of Florian Ingels and
Romain Azaïs, *"Isomorphic unordered labeled trees up to substitution ciphering"*
(`arXiv:2105.05685v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_05685.Collection.WellFormed`,
  `Papers.arxiv_2105_05685.AlgoStructInv`,
  `Papers.arxiv_2105_05685.LabelExtendsBy`,
  `Papers.arxiv_2105_05685.AlgoConsistent`,
  `Papers.arxiv_2105_05685.AlgoUniversalConsistent`,
  `Papers.arxiv_2105_05685.AlgoExecInv`,
  `Papers.arxiv_2105_05685.treeCipheringOfCompleteState`,
  `Papers.arxiv_2105_05685.treeCipheringOfCompleteState_apply`,
  `Papers.arxiv_2105_05685.treeCipheringOfCompleteState_extendsBy`,
  `Papers.arxiv_2105_05685.cipherIso_of_algoStructInv_of_execInv_of_dom_eq_univ`

## Source correspondence

Corresponds to `article.tex`:
- Section 3.2 (`ss:bags`, lines 675–703): `Collection.WellFormed`, `AlgoStructInv`,
  `AlgoConsistent`, `AlgoUniversalConsistent`.
- Section 3.3 (`ss:map`, line 733) & Section 4.2 (`ss:exp`, line 824): `AlgoExecInv`,
  `treeCipheringOfCompleteState`, `treeCipheringOfCompleteState_apply`,
  `treeCipheringOfCompleteState_extendsBy`,
  `cipherIso_of_algoStructInv_of_execInv_of_dom_eq_univ`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2105_05685

/-! ### 0. List, Finset, and Option Combinators -/

/-- If a list `l` is pairwise related by a symmetric relation `R`, then any two distinct elements
of `l` are related by `R`. -/
theorem pairwise_rel_of_symm {α : Type*} {R : α → α → Prop} (hR : Std.Symm R) :
    ∀ {l : List α}, l.Pairwise R → ∀ ⦃a b⦄, a ∈ l → b ∈ l → a ≠ b → R a b
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: xs, hl, a, b, ha, hb, hab => by
    rw [List.pairwise_cons] at hl
    rcases List.mem_cons.mp ha with rfl | hax
    · rcases List.mem_cons.mp hb with rfl | hbx
      · exact False.elim (hab rfl)
      · exact hl.1 b hbx
    · rcases List.mem_cons.mp hb with rfl | hbx
      · exact hR.symm b a (hl.1 a hax)
      · exact pairwise_rel_of_symm hR hl.2 hax hbx hab

/-- Any list pairwise related by an irreflexive relation `R` has no duplicates. -/
theorem nodup_of_pairwise_irrefl {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α}, (∀ a ∈ l, ¬R a a) → l.Pairwise R → l.Nodup
  | [], _, _ => List.nodup_nil
  | a :: xs, hirr, hl => by
    rw [List.pairwise_cons] at hl
    exact List.nodup_cons.mpr ⟨fun ha ↦ hirr a List.mem_cons_self (hl.1 a ha),
      nodup_of_pairwise_irrefl (fun x hx ↦ hirr x (List.mem_cons_of_mem a hx)) hl.2⟩

/-- Mapping an `l.Nodup` list by `f` yields an `R`-pairwise list whenever distinct elements map to
`R`-related values. -/
theorem pairwise_map_of_nodup {α β : Type*} (f : α → β) (R : β → β → Prop) :
    ∀ {l : List α}, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, x ≠ y → R (f x) (f y)) →
      (l.map f).Pairwise R
  | [], _, _ => List.Pairwise.nil
  | x :: xs, hnd, hR => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨fun b hb ↦ ?_, pairwise_map_of_nodup f R hnd.2 fun a ha c hc hac ↦
      hR a (List.mem_cons_of_mem x ha) c (List.mem_cons_of_mem x hc) hac⟩
    rcases List.mem_map.mp hb with ⟨y, hy, rfl⟩
    exact hR x List.mem_cons_self y (List.mem_cons_of_mem x hy) (fun hxy ↦ hnd.1 (hxy ▸ hy))

/-- Filtering and mapping an `l.Nodup` list by `f : α → Option β` yields an `R`-pairwise list. -/
theorem pairwise_filterMap_of_nodup {α β : Type*} (f : α → Option β) (R : β → β → Prop) :
    ∀ {l : List α}, l.Nodup →
      (∀ x ∈ l, ∀ y ∈ l, ∀ a b, x ≠ y → f x = some a → f y = some b → R a b) →
      (l.filterMap f).Pairwise R
  | [], _, _ => List.Pairwise.nil
  | x :: xs, hnd, hR => by
    rw [List.nodup_cons] at hnd
    have hxs := pairwise_filterMap_of_nodup f R hnd.2 fun u hu v hv a b huv hau hbv ↦
      hR u (List.mem_cons_of_mem x hu) v (List.mem_cons_of_mem x hv) a b huv hau hbv
    cases hfx : f x with
    | none => simpa [List.filterMap_cons, hfx] using hxs
    | some a =>
      rw [List.filterMap_cons, hfx, List.pairwise_cons]
      refine ⟨fun b hb ↦ ?_, hxs⟩
      rcases List.mem_filterMap.mp hb with ⟨y, hy, hfy⟩
      exact hR x List.mem_cons_self y (List.mem_cons_of_mem x hy) a b
        (fun hxy ↦ hnd.1 (hxy ▸ hy)) hfx hfy

/-- Membership in a right fold union `xs.foldr (fun x acc ↦ f x ∪ acc) ∅`. -/
theorem mem_foldr_union_iff {α β : Type*} [DecidableEq β] (f : α → Finset β) :
    ∀ (xs : List α) (y : β), y ∈ xs.foldr (fun x acc ↦ f x ∪ acc) ∅ ↔ ∃ x ∈ xs, y ∈ f x
  | [], y => by simp
  | x :: xs, y => by simp [mem_foldr_union_iff f xs y]

/-- Short-circuiting `flatMap` over an `Option (List β)`-valued function. -/
def flatMapOption {α β : Type*} (f : α → Option (List β)) :
    List α → Option (List β)
  | [] => some []
  | x :: xs =>
    match f x, flatMapOption f xs with
    | some ys, some zs => some (ys ++ zs)
    | _, _ => none

@[simp]
theorem flatMapOption_nil {α β : Type*} (f : α → Option (List β)) :
    flatMapOption f [] = some [] := by
  rw [flatMapOption]

@[simp]
theorem flatMapOption_cons {α β : Type*} (f : α → Option (List β)) (x : α) (xs : List α) :
    flatMapOption f (x :: xs) =
      match f x, flatMapOption f xs with
      | some ys, some zs => some (ys ++ zs)
      | _, _ => none := by
  rw [flatMapOption]; cases f x <;> cases flatMapOption f xs <;> rfl

theorem flatMapOption_eq_none_iff {α β : Type*} (f : α → Option (List β)) :
    ∀ xs : List α, flatMapOption f xs = none ↔ ∃ x ∈ xs, f x = none
  | [] => by simp
  | x :: xs => by
    rw [flatMapOption_cons]
    cases hfx : f x with
    | none => exact ⟨fun _ ↦ ⟨x, List.mem_cons_self, hfx⟩, fun _ ↦ rfl⟩
    | some ys =>
      cases hxs : flatMapOption f xs with
      | none =>
        simp only [true_iff, List.mem_cons]
        exact let ⟨a, ha, hfa⟩ := (flatMapOption_eq_none_iff f xs).mp hxs; ⟨a, Or.inr ha, hfa⟩
      | some zs =>
        simp only [reduceCtorEq, false_iff, not_exists, not_and, List.mem_cons]
        rintro a (rfl | ha) hfa
        · simp [hfx] at hfa
        · exact absurd ((flatMapOption_eq_none_iff f xs).mpr ⟨a, ha, hfa⟩) (by simp [hxs])

theorem flatMapOption_mem_iff {α β : Type*} (f : α → Option (List β)) :
    ∀ {xs : List α} {out : List β}, flatMapOption f xs = some out →
      (∀ x ∈ xs, ∃ ys, f x = some ys) ∧
        ∀ y, y ∈ out ↔ ∃ x ∈ xs, ∃ ys, f x = some ys ∧ y ∈ ys
  | [], out, h => by
    simp only [flatMapOption_nil, Option.some.injEq] at h
    subst h; simp
  | x :: xs, out, h => by
    simp only [flatMapOption_cons] at h
    cases hfx : f x with
    | none => simp [hfx] at h
    | some ys =>
      cases hxs : flatMapOption f xs with
      | none => simp [hfx, hxs] at h
      | some zs =>
        simp only [hfx, hxs, Option.some.injEq] at h
        subst h
        obtain ⟨hall, hmem⟩ := flatMapOption_mem_iff f hxs
        refine ⟨fun a ha ↦ ?_, fun y ↦ ?_⟩
        · rcases List.mem_cons.mp ha with rfl | hax
          · exact ⟨ys, hfx⟩
          · exact hall a hax
        · simp only [List.mem_append, hmem, List.mem_cons]
          constructor
          · rintro (hy | ⟨a, hax, ys', hfa, hy⟩)
            · exact ⟨x, Or.inl rfl, ys, hfx, hy⟩
            · exact ⟨a, Or.inr hax, ys', hfa, hy⟩
          · rintro ⟨a, rfl | hax, ys', hfa, hy⟩
            · exact Or.inl (Option.some.inj (hfx.symm.trans hfa) ▸ hy)
            · exact Or.inr ⟨a, hax, ys', hfa, hy⟩

theorem flatMapOption_pairwise {α β : Type*} (f : α → Option (List β)) (R : β → β → Prop) :
    ∀ {xs : List α} {out : List β}, flatMapOption f xs = some out →
      (∀ x ∈ xs, ∀ ys, f x = some ys → ys.Pairwise R) →
      (xs.Pairwise fun x₁ x₂ ↦
        ∀ ys₁ ys₂, f x₁ = some ys₁ → f x₂ = some ys₂ → ∀ a ∈ ys₁, ∀ b ∈ ys₂, R a b) →
      out.Pairwise R
  | [], out, h, _, _ => by
    simp only [flatMapOption_nil, Option.some.injEq] at h; subst h; exact List.Pairwise.nil
  | x :: xs, out, h, hinner, houter => by
    simp only [flatMapOption_cons] at h
    cases hfx : f x with
    | none => simp [hfx] at h
    | some ys =>
      cases hxs : flatMapOption f xs with
      | none => simp [hfx, hxs] at h
      | some zs =>
        simp only [hfx, hxs, Option.some.injEq] at h; subst h
        rw [List.pairwise_cons] at houter
        rw [List.pairwise_append]
        refine ⟨hinner x List.mem_cons_self ys hfx,
          flatMapOption_pairwise f R hxs (fun a ha ↦ hinner a (List.mem_cons_of_mem x ha))
            houter.2, fun a ha b hb ↦ ?_⟩
        obtain ⟨_, hmem⟩ := flatMapOption_mem_iff f hxs
        obtain ⟨x₂, hx₂, ys₂, hfx₂, hb₂⟩ := (hmem b).mp hb
        exact houter.1 x₂ hx₂ ys ys₂ hfx hfx₂ a ha b hb₂

theorem flatMapOption_perm {α β : Type*} (f : α → Option (List β)) (g : α → List β) :
    ∀ {xs : List α} {out : List β}, flatMapOption f xs = some out →
      (∀ x ∈ xs, ∀ ys, f x = some ys → ys.Perm (g x)) → out.Perm (xs.flatMap g)
  | [], out, h, _ => by
    simp only [flatMapOption_nil, Option.some.injEq] at h; subst h; simp
  | x :: xs, out, h, hperm => by
    simp only [flatMapOption_cons] at h
    cases hfx : f x with
    | none => simp [hfx] at h
    | some ys =>
      cases hxs : flatMapOption f xs with
      | none => simp [hfx, hxs] at h
      | some zs =>
        simp only [hfx, hxs, Option.some.injEq] at h; subst h
        rw [List.flatMap_cons]
        exact (hperm x List.mem_cons_self ys hfx).append
          (flatMapOption_perm f g hxs fun a ha ↦ hperm a (List.mem_cons_of_mem x ha))

theorem flatMapOption_exists_some_perm {α β : Type*} (f : α → Option (List β)) (g : α → List β) :
    ∀ xs : List α, (∀ x ∈ xs, ∃ ys, f x = some ys ∧ ys.Perm (g x)) →
      ∃ out, flatMapOption f xs = some out ∧ out.Perm (xs.flatMap g)
  | [], _ => ⟨[], rfl, List.Perm.refl []⟩
  | x :: xs, h => by
    obtain ⟨ys, hfy, hy⟩ := h x List.mem_cons_self
    obtain ⟨zs, hfz, hz⟩ := flatMapOption_exists_some_perm f g xs
      fun a ha ↦ h a (List.mem_cons_of_mem x ha)
    exact ⟨ys ++ zs, by simp [hfy, hfz], by rw [List.flatMap_cons]; exact hy.append hz⟩

/-- Short-circuiting combinator splitting each element into bags plus an optional collection. -/
def mapSplitOption {γ V₁ V₂ : Type*}
    (f : γ → Option (List (Bag V₁ V₂) × Option (Collection V₁ V₂))) :
    List γ → Option (List (Bag V₁ V₂) × List (Collection V₁ V₂))
  | [] => some ([], [])
  | x :: xs =>
    match f x, mapSplitOption f xs with
    | some (bs, oc), some (restB, restC) =>
      some (bs ++ restB, match oc with | some C => C :: restC | none => restC)
    | _, _ => none

@[simp]
theorem mapSplitOption_nil {γ V₁ V₂ : Type*}
    (f : γ → Option (List (Bag V₁ V₂) × Option (Collection V₁ V₂))) :
    mapSplitOption f [] = some ([], []) := by
  rw [mapSplitOption]

@[simp]
theorem mapSplitOption_cons {γ V₁ V₂ : Type*}
    (f : γ → Option (List (Bag V₁ V₂) × Option (Collection V₁ V₂))) (x : γ) (xs : List γ) :
    mapSplitOption f (x :: xs) =
      match f x, mapSplitOption f xs with
      | some (bs, oc), some (restB, restC) =>
        some (bs ++ restB, match oc with | some C => C :: restC | none => restC)
      | _, _ => none := by
  rw [mapSplitOption]; cases f x <;> cases mapSplitOption f xs <;> rfl

theorem mapSplitOption_eq_none_iff {γ V₁ V₂ : Type*}
    (f : γ → Option (List (Bag V₁ V₂) × Option (Collection V₁ V₂))) :
    ∀ xs : List γ, mapSplitOption f xs = none ↔ ∃ x ∈ xs, f x = none
  | [] => by simp
  | x :: xs => by
    rw [mapSplitOption_cons]
    cases hfx : f x with
    | none => exact ⟨fun _ ↦ ⟨x, List.mem_cons_self, hfx⟩, fun _ ↦ rfl⟩
    | some p =>
      cases hxs : mapSplitOption f xs with
      | none =>
        simp only [true_iff, List.mem_cons]
        exact let ⟨a, ha, hfa⟩ := (mapSplitOption_eq_none_iff f xs).mp hxs; ⟨a, Or.inr ha, hfa⟩
      | some q =>
        simp only [reduceCtorEq, false_iff, not_exists, not_and, List.mem_cons]
        rintro a (rfl | ha) hfa
        · simp [hfx] at hfa
        · exact absurd ((mapSplitOption_eq_none_iff f xs).mpr ⟨a, ha, hfa⟩) (by simp [hxs])

theorem mapSplitOption_mem_iff {γ V₁ V₂ : Type*}
    (f : γ → Option (List (Bag V₁ V₂) × Option (Collection V₁ V₂))) :
    ∀ {xs : List γ} {outB : List (Bag V₁ V₂)} {outC : List (Collection V₁ V₂)},
      mapSplitOption f xs = some (outB, outC) →
      (∀ x ∈ xs, ∃ p, f x = some p) ∧
        (∀ B, B ∈ outB ↔ ∃ x ∈ xs, ∃ bs oc, f x = some (bs, oc) ∧ B ∈ bs) ∧
        (∀ C, C ∈ outC ↔ ∃ x ∈ xs, ∃ bs, f x = some (bs, some C))
  | [], outB, outC, h => by
    simp only [mapSplitOption_nil, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; simp
  | x :: xs, outB, outC, h => by
    simp only [mapSplitOption_cons] at h
    cases hfx : f x with
    | none => simp [hfx] at h
    | some p =>
      rcases p with ⟨bs, oc⟩
      cases hxs : mapSplitOption f xs with
      | none => simp [hfx, hxs] at h
      | some q =>
        rcases q with ⟨restB, restC⟩
        simp only [hfx, hxs, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨hall, hmemB, hmemC⟩ := mapSplitOption_mem_iff f hxs
        refine ⟨fun a ha ↦ ?_, fun B ↦ ?_, fun C ↦ ?_⟩
        · rcases List.mem_cons.mp ha with rfl | hax
          · exact ⟨(bs, oc), hfx⟩
          · exact hall a hax
        · simp only [List.mem_append, hmemB, List.mem_cons]
          constructor
          · rintro (hB | ⟨a, hax, bs', oc', hfa, hB⟩)
            · exact ⟨x, Or.inl rfl, bs, oc, hfx, hB⟩
            · exact ⟨a, Or.inr hax, bs', oc', hfa, hB⟩
          · rintro ⟨a, rfl | hax, bs', oc', hfa, hB⟩
            · cases Option.some.inj (hfx.symm.trans hfa); exact Or.inl hB
            · exact Or.inr ⟨a, hax, bs', oc', hfa, hB⟩
        · cases oc with
          | none =>
            simp only [hmemC, List.mem_cons]
            exact ⟨fun ⟨a, hax, bs', hfa⟩ ↦ ⟨a, Or.inr hax, bs', hfa⟩,
              fun ⟨a, ha, bs', hfa⟩ ↦ match ha with
                | Or.inl hax => by subst hax; simp [hfx] at hfa
                | Or.inr hax => ⟨a, hax, bs', hfa⟩⟩
          | some C₀ =>
            simp only [List.mem_cons, hmemC]
            constructor
            · rintro (rfl | ⟨a, hax, bs', hfa⟩)
              · exact ⟨x, Or.inl rfl, bs, hfx⟩
              · exact ⟨a, Or.inr hax, bs', hfa⟩
            · rintro ⟨a, rfl | hax, bs', hfa⟩
              · cases Option.some.inj (hfx.symm.trans hfa); exact Or.inl rfl
              · exact Or.inr ⟨a, hax, bs', hfa⟩

theorem mapSplitOption_pairwise_bags {γ V₁ V₂ : Type*}
    (f : γ → Option (List (Bag V₁ V₂) × Option (Collection V₁ V₂)))
    (R : Bag V₁ V₂ → Bag V₁ V₂ → Prop) :
    ∀ {xs : List γ} {outB : List (Bag V₁ V₂)} {outC : List (Collection V₁ V₂)},
      mapSplitOption f xs = some (outB, outC) →
      (∀ x ∈ xs, ∀ bs oc, f x = some (bs, oc) → bs.Pairwise R) →
      (xs.Pairwise fun x₁ x₂ ↦ ∀ bs₁ oc₁ bs₂ oc₂,
        f x₁ = some (bs₁, oc₁) → f x₂ = some (bs₂, oc₂) →
        ∀ B₁ ∈ bs₁, ∀ B₂ ∈ bs₂, R B₁ B₂) →
      outB.Pairwise R
  | [], outB, outC, h, _, _ => by
    simp only [mapSplitOption_nil, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact List.Pairwise.nil
  | x :: xs, outB, outC, h, hinner, houter => by
    simp only [mapSplitOption_cons] at h
    cases hfx : f x with
    | none => simp [hfx] at h
    | some p =>
      rcases p with ⟨bs, oc⟩
      cases hxs : mapSplitOption f xs with
      | none => simp [hfx, hxs] at h
      | some q =>
        rcases q with ⟨restB, restC⟩
        simp only [hfx, hxs, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rw [List.pairwise_cons] at houter
        rw [List.pairwise_append]
        refine ⟨hinner x List.mem_cons_self bs oc hfx,
          mapSplitOption_pairwise_bags f R hxs
            (fun a ha ↦ hinner a (List.mem_cons_of_mem x ha)) houter.2, fun B₁ hB₁ B₂ hB₂ ↦ ?_⟩
        obtain ⟨_, hmemB, _⟩ := mapSplitOption_mem_iff f hxs
        obtain ⟨x₂, hx₂, bs₂, oc₂, hfx₂, hB₂'⟩ := (hmemB B₂).mp hB₂
        exact houter.1 x₂ hx₂ bs oc bs₂ oc₂ hfx hfx₂ B₁ hB₁ B₂ hB₂'

theorem mapSplitOption_pairwise_cols {γ V₁ V₂ : Type*}
    (f : γ → Option (List (Bag V₁ V₂) × Option (Collection V₁ V₂)))
    (R : Collection V₁ V₂ → Collection V₁ V₂ → Prop) :
    ∀ {xs : List γ} {outB : List (Bag V₁ V₂)} {outC : List (Collection V₁ V₂)},
      mapSplitOption f xs = some (outB, outC) →
      (xs.Pairwise fun x₁ x₂ ↦ ∀ bs₁ C₁ bs₂ C₂,
        f x₁ = some (bs₁, some C₁) → f x₂ = some (bs₂, some C₂) → R C₁ C₂) →
      outC.Pairwise R
  | [], outB, outC, h, _ => by
    simp only [mapSplitOption_nil, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact List.Pairwise.nil
  | x :: xs, outB, outC, h, houter => by
    simp only [mapSplitOption_cons] at h
    cases hfx : f x with
    | none => simp [hfx] at h
    | some p =>
      rcases p with ⟨bs, oc⟩
      cases hxs : mapSplitOption f xs with
      | none => simp [hfx, hxs] at h
      | some q =>
        rcases q with ⟨restB, restC⟩
        simp only [hfx, hxs, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rw [List.pairwise_cons] at houter
        have hrest := mapSplitOption_pairwise_cols f R hxs houter.2
        cases oc with
        | none => exact hrest
        | some C₁ =>
          rw [List.pairwise_cons]
          refine ⟨fun C₂ hC₂ ↦ ?_, hrest⟩
          obtain ⟨_, _, hmemC⟩ := mapSplitOption_mem_iff f hxs
          obtain ⟨x₂, hx₂, bs₂, hfx₂⟩ := (hmemC C₂).mp hC₂
          exact houter.1 x₂ hx₂ bs C₁ bs₂ C₂ hfx hfx₂

/-! ### 1. Collection Well-Formedness and `AlgoStructInv` (§3.2) -/

namespace Collection

variable {V₁ V₂ : Type*}

/-- All left candidate node blocks occurring in a collection `C`. -/
def leftBlocks [DecidableEq V₁] (C : Collection V₁ V₂) : Finset (Finset V₁) :=
  C.support.biUnion fun n ↦ (C.level n).left

theorem leftBlocks_def [DecidableEq V₁] (C : Collection V₁ V₂) :
    C.leftBlocks = C.support.biUnion fun n ↦ (C.level n).left := by rw [leftBlocks]

@[simp, grind =]
theorem mem_leftBlocks_iff [DecidableEq V₁] (C : Collection V₁ V₂) {P : Finset V₁} :
    P ∈ C.leftBlocks ↔ ∃ n ∈ C.support, P ∈ (C.level n).left := by
  rw [leftBlocks_def, Finset.mem_biUnion]

/-- All right candidate node blocks occurring in a collection `C`. -/
def rightBlocks [DecidableEq V₂] (C : Collection V₁ V₂) : Finset (Finset V₂) :=
  C.support.biUnion fun n ↦ (C.level n).right

theorem rightBlocks_def [DecidableEq V₂] (C : Collection V₁ V₂) :
    C.rightBlocks = C.support.biUnion fun n ↦ (C.level n).right := by rw [rightBlocks]

@[simp, grind =]
theorem mem_rightBlocks_iff [DecidableEq V₂] (C : Collection V₁ V₂) {Q : Finset V₂} :
    Q ∈ C.rightBlocks ↔ ∃ n ∈ C.support, Q ∈ (C.level n).right := by
  rw [rightBlocks_def, Finset.mem_biUnion]

/-- All left candidate nodes covered by the blocks of a collection `C`. -/
def leftNodes [DecidableEq V₁] (C : Collection V₁ V₂) : Finset V₁ :=
  C.leftBlocks.biUnion id

theorem leftNodes_def [DecidableEq V₁] (C : Collection V₁ V₂) :
    C.leftNodes = C.leftBlocks.biUnion id := by rw [leftNodes]

@[simp, grind =]
theorem mem_leftNodes_iff [DecidableEq V₁] (C : Collection V₁ V₂) {u : V₁} :
    u ∈ C.leftNodes ↔ ∃ P ∈ C.leftBlocks, u ∈ P := by
  rw [leftNodes_def, Finset.mem_biUnion]; rfl

/-- All right candidate nodes covered by the blocks of a collection `C`. -/
def rightNodes [DecidableEq V₂] (C : Collection V₁ V₂) : Finset V₂ :=
  C.rightBlocks.biUnion id

theorem rightNodes_def [DecidableEq V₂] (C : Collection V₁ V₂) :
    C.rightNodes = C.rightBlocks.biUnion id := by rw [rightNodes]

@[simp, grind =]
theorem mem_rightNodes_iff [DecidableEq V₂] (C : Collection V₁ V₂) {v : V₂} :
    v ∈ C.rightNodes ↔ ∃ Q ∈ C.rightBlocks, v ∈ Q := by
  rw [rightNodes_def, Finset.mem_biUnion]; rfl

/-- A collection `C` is well-formed relative to `l₁, l₂` if its support is nonempty, every active
level has positive block size and multiplicity (`0 ∉ C.support`), it is well-labeled, and its
left/right block families are pairwise disjoint. -/
def WellFormed {α₁ α₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (l₁ : V₁ → α₁) (l₂ : V₂ → α₂) (C : Collection V₁ V₂) : Prop :=
  C.support.Nonempty ∧
    (∀ n ∈ C.support, 0 < n ∧ 0 < C.count n) ∧
    C.WellLabeled l₁ l₂ ∧
    (C.leftBlocks : Set (Finset V₁)).Pairwise Disjoint ∧
    (C.rightBlocks : Set (Finset V₂)).Pairwise Disjoint

theorem wellFormed_def {α₁ α₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (l₁ : V₁ → α₁) (l₂ : V₂ → α₂) (C : Collection V₁ V₂) :
    C.WellFormed l₁ l₂ ↔
      C.support.Nonempty ∧
        (∀ n ∈ C.support, 0 < n ∧ 0 < C.count n) ∧
        C.WellLabeled l₁ l₂ ∧
        (C.leftBlocks : Set (Finset V₁)).Pairwise Disjoint ∧
        (C.rightBlocks : Set (Finset V₂)).Pairwise Disjoint := Iff.rfl

namespace WellFormed

variable {α₁ α₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
  {l₁ : V₁ → α₁} {l₂ : V₂ → α₂} {C : Collection V₁ V₂}

theorem support_nonempty (h : C.WellFormed l₁ l₂) : C.support.Nonempty := h.1
theorem pos_of_mem_support (h : C.WellFormed l₁ l₂) {n : ℕ} (hn : n ∈ C.support) : 0 < n :=
  (h.2.1 n hn).1
theorem count_pos_of_mem_support (h : C.WellFormed l₁ l₂) {n : ℕ} (hn : n ∈ C.support) :
    0 < C.count n := (h.2.1 n hn).2
theorem zero_notMem_support (h : C.WellFormed l₁ l₂) : 0 ∉ C.support :=
  fun h0 ↦ (h.pos_of_mem_support h0).ne' rfl
theorem wellLabeled (h : C.WellFormed l₁ l₂) : C.WellLabeled l₁ l₂ := h.2.2.1
theorem pairwise_leftBlocks (h : C.WellFormed l₁ l₂) :
    (C.leftBlocks : Set (Finset V₁)).Pairwise Disjoint := h.2.2.2.1
theorem pairwise_rightBlocks (h : C.WellFormed l₁ l₂) :
    (C.rightBlocks : Set (Finset V₂)).Pairwise Disjoint := h.2.2.2.2

theorem nonempty_of_mem_leftBlocks (h : C.WellFormed l₁ l₂) {P : Finset V₁}
    (hP : P ∈ C.leftBlocks) : P.Nonempty := by
  obtain ⟨n, hn, hPn⟩ := C.mem_leftBlocks_iff.mp hP
  exact Finset.card_pos.mp ((C.level n).card_left_mem P hPn ▸ h.pos_of_mem_support hn)

theorem nonempty_of_mem_rightBlocks (h : C.WellFormed l₁ l₂) {Q : Finset V₂}
    (hQ : Q ∈ C.rightBlocks) : Q.Nonempty := by
  obtain ⟨n, hn, hQn⟩ := C.mem_rightBlocks_iff.mp hQ
  exact Finset.card_pos.mp ((C.level n).card_right_mem Q hQn ▸ h.pos_of_mem_support hn)

theorem leftBlocks_nonempty (h : C.WellFormed l₁ l₂) : C.leftBlocks.Nonempty := by
  obtain ⟨n, hn⟩ := h.support_nonempty
  have hc : 0 < (C.level n).left.card :=
    CollectionLevel.count_def _ ▸ Collection.count_def _ _ ▸ h.count_pos_of_mem_support hn
  obtain ⟨P, hP⟩ := Finset.card_pos.mp hc
  exact ⟨P, C.mem_leftBlocks_iff.mpr ⟨n, hn, hP⟩⟩

theorem rightBlocks_nonempty (h : C.WellFormed l₁ l₂) : C.rightBlocks.Nonempty := by
  obtain ⟨n, hn⟩ := h.support_nonempty
  have hc : 0 < (C.level n).right.card := by
    rw [← (C.level n).count_eq_right, ← Collection.count_def]
    exact h.count_pos_of_mem_support hn
  obtain ⟨Q, hQ⟩ := Finset.card_pos.mp hc
  exact ⟨Q, C.mem_rightBlocks_iff.mpr ⟨n, hn, hQ⟩⟩

theorem leftNodes_nonempty (h : C.WellFormed l₁ l₂) : C.leftNodes.Nonempty := by
  obtain ⟨P, hP⟩ := h.leftBlocks_nonempty
  obtain ⟨u, hu⟩ := h.nonempty_of_mem_leftBlocks hP
  exact ⟨u, C.mem_leftNodes_iff.mpr ⟨P, hP, hu⟩⟩

theorem rightNodes_nonempty (h : C.WellFormed l₁ l₂) : C.rightNodes.Nonempty := by
  obtain ⟨Q, hQ⟩ := h.rightBlocks_nonempty
  obtain ⟨v, hv⟩ := h.nonempty_of_mem_rightBlocks hQ
  exact ⟨v, C.mem_rightNodes_iff.mpr ⟨Q, hQ, hv⟩⟩

theorem totalBlocks_pos (h : C.WellFormed l₁ l₂) : 0 < C.totalBlocks := by
  rw [Collection.totalBlocks_def]
  obtain ⟨n, hn⟩ := h.support_nonempty
  exact Finset.sum_pos' (fun k hk ↦ (h.count_pos_of_mem_support hk).le)
    ⟨n, hn, h.count_pos_of_mem_support hn⟩

end WellFormed

end Collection

namespace AlgoState

variable {V₁ V₂ α₁ α₂ : Type*}

/-- All left candidate node blocks appearing across all active bags and collections of `st`. -/
def leftBlocks [DecidableEq V₁] (st : AlgoState V₁ V₂ α₁ α₂) : Finset (Finset V₁) :=
  (st.bags.map Bag.left).toFinset ∪
    st.collections.foldr (fun C acc ↦ C.leftBlocks ∪ acc) ∅

theorem leftBlocks_def [DecidableEq V₁] (st : AlgoState V₁ V₂ α₁ α₂) :
    st.leftBlocks = (st.bags.map Bag.left).toFinset ∪
      st.collections.foldr (fun C acc ↦ C.leftBlocks ∪ acc) ∅ := by rw [leftBlocks]

@[simp, grind =]
theorem mem_leftBlocks_iff [DecidableEq V₁] (st : AlgoState V₁ V₂ α₁ α₂) {P : Finset V₁} :
    P ∈ st.leftBlocks ↔
      (∃ B ∈ st.bags, B.left = P) ∨ (∃ C ∈ st.collections, P ∈ C.leftBlocks) := by
  rw [leftBlocks_def, Finset.mem_union, List.mem_toFinset, List.mem_map,
    mem_foldr_union_iff Collection.leftBlocks]

theorem leftBlocks_biUnion_eq [DecidableEq V₁] (st : AlgoState V₁ V₂ α₁ α₂) :
    st.leftBlocks.biUnion id =
      (st.bags.map Bag.left).toFinset.biUnion id ∪
        st.collections.foldr (fun C acc ↦ C.leftNodes ∪ acc) ∅ := by
  ext u
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_union, mem_leftBlocks_iff,
    List.mem_toFinset, List.mem_map, mem_foldr_union_iff Collection.leftNodes,
    Collection.mem_leftNodes_iff]
  constructor
  · rintro ⟨P, ⟨B, hB, rfl⟩ | ⟨C, hC, hPC⟩, hu⟩
    · exact Or.inl ⟨B.left, ⟨B, hB, rfl⟩, hu⟩
    · exact Or.inr ⟨C, hC, P, hPC, hu⟩
  · rintro (⟨_, ⟨B, hB, rfl⟩, hu⟩ | ⟨C, hC, P, hPC, hu⟩)
    · exact ⟨B.left, Or.inl ⟨B, hB, rfl⟩, hu⟩
    · exact ⟨P, Or.inr ⟨C, hC, hPC⟩, hu⟩

/-- All right candidate node blocks appearing across all active bags and collections of `st`. -/
def rightBlocks [DecidableEq V₂] (st : AlgoState V₁ V₂ α₁ α₂) : Finset (Finset V₂) :=
  (st.bags.map Bag.right).toFinset ∪
    st.collections.foldr (fun C acc ↦ C.rightBlocks ∪ acc) ∅

theorem rightBlocks_def [DecidableEq V₂] (st : AlgoState V₁ V₂ α₁ α₂) :
    st.rightBlocks = (st.bags.map Bag.right).toFinset ∪
      st.collections.foldr (fun C acc ↦ C.rightBlocks ∪ acc) ∅ := by rw [rightBlocks]

@[simp, grind =]
theorem mem_rightBlocks_iff [DecidableEq V₂] (st : AlgoState V₁ V₂ α₁ α₂) {Q : Finset V₂} :
    Q ∈ st.rightBlocks ↔
      (∃ B ∈ st.bags, B.right = Q) ∨ (∃ C ∈ st.collections, Q ∈ C.rightBlocks) := by
  rw [rightBlocks_def, Finset.mem_union, List.mem_toFinset, List.mem_map,
    mem_foldr_union_iff Collection.rightBlocks]

theorem rightBlocks_biUnion_eq [DecidableEq V₂] (st : AlgoState V₁ V₂ α₁ α₂) :
    st.rightBlocks.biUnion id =
      (st.bags.map Bag.right).toFinset.biUnion id ∪
        st.collections.foldr (fun C acc ↦ C.rightNodes ∪ acc) ∅ := by
  ext v
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_union, mem_rightBlocks_iff,
    List.mem_toFinset, List.mem_map, mem_foldr_union_iff Collection.rightNodes,
    Collection.mem_rightNodes_iff]
  constructor
  · rintro ⟨Q, ⟨B, hB, rfl⟩ | ⟨C, hC, hQC⟩, hv⟩
    · exact Or.inl ⟨B.right, ⟨B, hB, rfl⟩, hv⟩
    · exact Or.inr ⟨C, hC, Q, hQC, hv⟩
  · rintro (⟨_, ⟨B, hB, rfl⟩, hv⟩ | ⟨C, hC, Q, hQC, hv⟩)
    · exact ⟨B.right, Or.inl ⟨B, hB, rfl⟩, hv⟩
    · exact ⟨Q, Or.inr ⟨C, hC, hQC⟩, hv⟩

/-- Total number of blocks across all active collections of `st`. -/
def totalCollectionBlocks (st : AlgoState V₁ V₂ α₁ α₂) : ℕ :=
  (st.collections.map Collection.totalBlocks).sum

theorem totalCollectionBlocks_def (st : AlgoState V₁ V₂ α₁ α₂) :
    st.totalCollectionBlocks = (st.collections.map Collection.totalBlocks).sum := by
  rw [totalCollectionBlocks]

end AlgoState

/-- Global structural invariant on an `AlgoState` relative to labeled trees `T₁` and `T₂`. -/
def AlgoStructInv {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
    (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (st : AlgoState V₁ V₂ α₁ α₂) : Prop :=
  st.labelBij.dom ⊆ T₁.alphabet ∧
    st.labelBij.img ⊆ T₂.alphabet ∧
    st.bags.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.left B₂.left) ∧
    st.bags.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.right B₂.right) ∧
    (∀ C ∈ st.collections, C.WellFormed T₁.label T₂.label) ∧
    st.collections.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.leftNodes C₂.leftNodes) ∧
    st.collections.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.rightNodes C₂.rightNodes) ∧
    (∀ B ∈ st.bags, ∀ C ∈ st.collections,
      Disjoint B.left C.leftNodes ∧ Disjoint B.right C.rightNodes) ∧
    st.leftBlocks.biUnion id = Finset.univ \ st.nodeBij.dom ∧
    st.rightBlocks.biUnion id = Finset.univ \ st.nodeBij.img

theorem algoStructInv_def {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
    (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (st : AlgoState V₁ V₂ α₁ α₂) :
    AlgoStructInv T₁ T₂ st ↔
      st.labelBij.dom ⊆ T₁.alphabet ∧
        st.labelBij.img ⊆ T₂.alphabet ∧
        st.bags.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.left B₂.left) ∧
        st.bags.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.right B₂.right) ∧
        (∀ C ∈ st.collections, C.WellFormed T₁.label T₂.label) ∧
        st.collections.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.leftNodes C₂.leftNodes) ∧
        st.collections.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.rightNodes C₂.rightNodes) ∧
        (∀ B ∈ st.bags, ∀ C ∈ st.collections,
          Disjoint B.left C.leftNodes ∧ Disjoint B.right C.rightNodes) ∧
        st.leftBlocks.biUnion id = Finset.univ \ st.nodeBij.dom ∧
        st.rightBlocks.biUnion id = Finset.univ \ st.nodeBij.img := Iff.rfl

namespace AlgoStructInv

variable {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁]
  [Fintype V₂] [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
  {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {st : AlgoState V₁ V₂ α₁ α₂}

theorem labelBij_dom_subset (h : AlgoStructInv T₁ T₂ st) : st.labelBij.dom ⊆ T₁.alphabet := h.1
theorem labelBij_img_subset (h : AlgoStructInv T₁ T₂ st) : st.labelBij.img ⊆ T₂.alphabet := h.2.1
theorem bags_pairwise_left (h : AlgoStructInv T₁ T₂ st) :
    st.bags.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.left B₂.left) := h.2.2.1
theorem bags_pairwise_right (h : AlgoStructInv T₁ T₂ st) :
    st.bags.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.right B₂.right) := h.2.2.2.1
theorem collections_wellFormed (h : AlgoStructInv T₁ T₂ st) {C : Collection V₁ V₂}
    (hC : C ∈ st.collections) : C.WellFormed T₁.label T₂.label := h.2.2.2.2.1 C hC
theorem collections_pairwise_left (h : AlgoStructInv T₁ T₂ st) :
    st.collections.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.leftNodes C₂.leftNodes) := h.2.2.2.2.2.1
theorem collections_pairwise_right (h : AlgoStructInv T₁ T₂ st) :
    st.collections.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.rightNodes C₂.rightNodes) :=
  h.2.2.2.2.2.2.1
theorem disjoint_bag_collection (h : AlgoStructInv T₁ T₂ st) {B : Bag V₁ V₂}
    (hB : B ∈ st.bags) {C : Collection V₁ V₂} (hC : C ∈ st.collections) :
    Disjoint B.left C.leftNodes ∧ Disjoint B.right C.rightNodes := h.2.2.2.2.2.2.2.1 B hB C hC
theorem leftBlocks_biUnion (h : AlgoStructInv T₁ T₂ st) :
    st.leftBlocks.biUnion id = Finset.univ \ st.nodeBij.dom := h.2.2.2.2.2.2.2.2.1
theorem rightBlocks_biUnion (h : AlgoStructInv T₁ T₂ st) :
    st.rightBlocks.biUnion id = Finset.univ \ st.nodeBij.img := h.2.2.2.2.2.2.2.2.2

theorem bags_nodup (h : AlgoStructInv T₁ T₂ st) : st.bags.Nodup :=
  nodup_of_pairwise_irrefl (fun B _ hd ↦
    let ⟨_, hu⟩ := B.nonempty_left; Finset.disjoint_left.mp hd hu hu) h.bags_pairwise_left

theorem collections_nodup (h : AlgoStructInv T₁ T₂ st) : st.collections.Nodup :=
  nodup_of_pairwise_irrefl (fun _ hC hd ↦
    let ⟨_, hu⟩ := (h.collections_wellFormed hC).leftNodes_nonempty
    Finset.disjoint_left.mp hd hu hu) h.collections_pairwise_left

theorem nonempty_of_mem_leftBlocks (h : AlgoStructInv T₁ T₂ st) {P : Finset V₁}
    (hP : P ∈ st.leftBlocks) : P.Nonempty := by
  rcases st.mem_leftBlocks_iff.mp hP with ⟨B, _, rfl⟩ | ⟨C, hC, hPC⟩
  · exact B.nonempty_left
  · exact (h.collections_wellFormed hC).nonempty_of_mem_leftBlocks hPC

theorem nonempty_of_mem_rightBlocks (h : AlgoStructInv T₁ T₂ st) {Q : Finset V₂}
    (hQ : Q ∈ st.rightBlocks) : Q.Nonempty := by
  rcases st.mem_rightBlocks_iff.mp hQ with ⟨B, _, rfl⟩ | ⟨C, hC, hQC⟩
  · exact B.nonempty_right
  · exact (h.collections_wellFormed hC).nonempty_of_mem_rightBlocks hQC

theorem leftBlocks_pairwiseDisjoint (h : AlgoStructInv T₁ T₂ st) :
    (st.leftBlocks : Set (Finset V₁)).PairwiseDisjoint id := by
  intro P₁ hP₁ P₂ hP₂ hne
  change Disjoint P₁ P₂
  rcases st.mem_leftBlocks_iff.mp hP₁ with ⟨B₁, hB₁, rfl⟩ | ⟨C₁, hC₁, hPC₁⟩
  · rcases st.mem_leftBlocks_iff.mp hP₂ with ⟨B₂, hB₂, rfl⟩ | ⟨C₂, hC₂, hPC₂⟩
    · exact pairwise_rel_of_symm ⟨fun _ _ hd ↦ hd.symm⟩ h.bags_pairwise_left hB₁ hB₂
        (fun heq ↦ hne (congrArg Bag.left heq))
    · exact (h.disjoint_bag_collection hB₁ hC₂).1.mono_right fun _ hu ↦
        C₂.mem_leftNodes_iff.mpr ⟨P₂, hPC₂, hu⟩
  · rcases st.mem_leftBlocks_iff.mp hP₂ with ⟨B₂, hB₂, rfl⟩ | ⟨C₂, hC₂, hPC₂⟩
    · exact (h.disjoint_bag_collection hB₂ hC₁).1.symm.mono_left fun _ hu ↦
        C₁.mem_leftNodes_iff.mpr ⟨P₁, hPC₁, hu⟩
    · by_cases hCeq : C₁ = C₂
      · subst hCeq; exact (h.collections_wellFormed hC₁).pairwise_leftBlocks hPC₁ hPC₂ hne
      · exact (pairwise_rel_of_symm ⟨fun _ _ hd ↦ hd.symm⟩
          h.collections_pairwise_left hC₁ hC₂ hCeq).mono
          (fun _ hu ↦ C₁.mem_leftNodes_iff.mpr ⟨P₁, hPC₁, hu⟩)
          (fun _ hu ↦ C₂.mem_leftNodes_iff.mpr ⟨P₂, hPC₂, hu⟩)

theorem rightBlocks_pairwiseDisjoint (h : AlgoStructInv T₁ T₂ st) :
    (st.rightBlocks : Set (Finset V₂)).PairwiseDisjoint id := by
  intro Q₁ hQ₁ Q₂ hQ₂ hne
  change Disjoint Q₁ Q₂
  rcases st.mem_rightBlocks_iff.mp hQ₁ with ⟨B₁, hB₁, rfl⟩ | ⟨C₁, hC₁, hQC₁⟩
  · rcases st.mem_rightBlocks_iff.mp hQ₂ with ⟨B₂, hB₂, rfl⟩ | ⟨C₂, hC₂, hQC₂⟩
    · exact pairwise_rel_of_symm ⟨fun _ _ hd ↦ hd.symm⟩ h.bags_pairwise_right hB₁ hB₂
        (fun heq ↦ hne (congrArg Bag.right heq))
    · exact (h.disjoint_bag_collection hB₁ hC₂).2.mono_right fun _ hv ↦
        C₂.mem_rightNodes_iff.mpr ⟨Q₂, hQC₂, hv⟩
  · rcases st.mem_rightBlocks_iff.mp hQ₂ with ⟨B₂, hB₂, rfl⟩ | ⟨C₂, hC₂, hQC₂⟩
    · exact (h.disjoint_bag_collection hB₂ hC₁).2.symm.mono_left fun _ hv ↦
        C₁.mem_rightNodes_iff.mpr ⟨Q₁, hQC₁, hv⟩
    · by_cases hCeq : C₁ = C₂
      · subst hCeq; exact (h.collections_wellFormed hC₁).pairwise_rightBlocks hQC₁ hQC₂ hne
      · exact (pairwise_rel_of_symm ⟨fun _ _ hd ↦ hd.symm⟩
          h.collections_pairwise_right hC₁ hC₂ hCeq).mono
          (fun _ hv ↦ C₁.mem_rightNodes_iff.mpr ⟨Q₁, hQC₁, hv⟩)
          (fun _ hv ↦ C₂.mem_rightNodes_iff.mpr ⟨Q₂, hQC₂, hv⟩)

/-- Node-partition witness for `st.leftBlocks` over `Finset.univ \ st.nodeBij.dom`. -/
theorem isNodePartition_left (h : AlgoStructInv T₁ T₂ st) :
    IsNodePartition (Finset.univ \ st.nodeBij.dom) st.leftBlocks :=
  (isNodePartition_def _ _).mpr ⟨fun _ hP ↦ h.nonempty_of_mem_leftBlocks hP,
    h.leftBlocks_pairwiseDisjoint, h.leftBlocks_biUnion⟩

/-- Node-partition witness for `st.rightBlocks` over `Finset.univ \ st.nodeBij.img`. -/
theorem isNodePartition_right (h : AlgoStructInv T₁ T₂ st) :
    IsNodePartition (Finset.univ \ st.nodeBij.img) st.rightBlocks :=
  (isNodePartition_def _ _).mpr ⟨fun _ hQ ↦ h.nonempty_of_mem_rightBlocks hQ,
    h.rightBlocks_pairwiseDisjoint, h.rightBlocks_biUnion⟩

/-- Mathlib `Finpartition` of the unmapped left nodes `Finset.univ \ st.nodeBij.dom`. -/
def leftFinpartition (h : AlgoStructInv T₁ T₂ st) :
    Finpartition (Finset.univ \ st.nodeBij.dom) :=
  h.isNodePartition_left.toFinpartition

@[simp]
theorem leftFinpartition_parts (h : AlgoStructInv T₁ T₂ st) :
    h.leftFinpartition.parts = st.leftBlocks :=
  h.isNodePartition_left.toFinpartition_parts

/-- Mathlib `Finpartition` of the unmapped right nodes `Finset.univ \ st.nodeBij.img`. -/
def rightFinpartition (h : AlgoStructInv T₁ T₂ st) :
    Finpartition (Finset.univ \ st.nodeBij.img) :=
  h.isNodePartition_right.toFinpartition

@[simp]
theorem rightFinpartition_parts (h : AlgoStructInv T₁ T₂ st) :
    h.rightFinpartition.parts = st.rightBlocks :=
  h.isNodePartition_right.toFinpartition_parts

/-- Every unmapped left node `u ∉ st.nodeBij.dom` lies in a unique block of `st.leftBlocks`. -/
theorem existsUnique_mem_left (h : AlgoStructInv T₁ T₂ st) {u : V₁} (hu : u ∉ st.nodeBij.dom) :
    ∃! P : Finset V₁, P ∈ st.leftBlocks ∧ u ∈ P :=
  h.isNodePartition_left.existsUnique_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩)

/-- Every unmapped right node `v ∉ st.nodeBij.img` lies in a unique block of `st.rightBlocks`. -/
theorem existsUnique_mem_right (h : AlgoStructInv T₁ T₂ st) {v : V₂} (hv : v ∉ st.nodeBij.img) :
    ∃! Q : Finset V₂, Q ∈ st.rightBlocks ∧ v ∈ Q :=
  h.isNodePartition_right.existsUnique_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)

/-- Replacing `st.bags` with `bs'` preserving disjointness and covering union preserves
`AlgoStructInv`. -/
theorem of_replace_bags (h : AlgoStructInv T₁ T₂ st) {bs' : List (Bag V₁ V₂)}
    (hbsL : bs'.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.left B₂.left))
    (hbsR : bs'.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.right B₂.right))
    (hunL : (bs'.map Bag.left).toFinset.biUnion id =
      (st.bags.map Bag.left).toFinset.biUnion id)
    (hunR : (bs'.map Bag.right).toFinset.biUnion id =
      (st.bags.map Bag.right).toFinset.biUnion id) :
    AlgoStructInv T₁ T₂ ⟨st.nodeBij, st.labelBij, bs', st.collections⟩ := by
  let st' : AlgoState V₁ V₂ α₁ α₂ := ⟨st.nodeBij, st.labelBij, bs', st.collections⟩
  rw [algoStructInv_def]
  refine ⟨h.labelBij_dom_subset, h.labelBij_img_subset, hbsL, hbsR,
    fun C hC ↦ h.collections_wellFormed hC, h.collections_pairwise_left,
    h.collections_pairwise_right, fun B' hB' C hC ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro u hu huC
    have hu_in : u ∈ (st.bags.map Bag.left).toFinset.biUnion id := by
      rw [← hunL, Finset.mem_biUnion]
      exact ⟨B'.left, List.mem_toFinset.mpr (List.mem_map.mpr ⟨B', hB', rfl⟩), hu⟩
    rcases Finset.mem_biUnion.mp hu_in with ⟨_, hP, huP⟩
    rcases List.mem_map.mp (List.mem_toFinset.mp hP) with ⟨B, hB, rfl⟩
    exact Finset.disjoint_left.mp (h.disjoint_bag_collection hB hC).1 huP huC
  · rw [Finset.disjoint_left]; intro v hv hvC
    have hv_in : v ∈ (st.bags.map Bag.right).toFinset.biUnion id := by
      rw [← hunR, Finset.mem_biUnion]
      exact ⟨B'.right, List.mem_toFinset.mpr (List.mem_map.mpr ⟨B', hB', rfl⟩), hv⟩
    rcases Finset.mem_biUnion.mp hv_in with ⟨_, hQ, hvQ⟩
    rcases List.mem_map.mp (List.mem_toFinset.mp hQ) with ⟨B, hB, rfl⟩
    exact Finset.disjoint_left.mp (h.disjoint_bag_collection hB hC).2 hvQ hvC
  · change st'.leftBlocks.biUnion id = Finset.univ \ st.nodeBij.dom
    rw [st'.leftBlocks_biUnion_eq, hunL, ← st.leftBlocks_biUnion_eq]
    exact h.leftBlocks_biUnion
  · change st'.rightBlocks.biUnion id = Finset.univ \ st.nodeBij.img
    rw [st'.rightBlocks_biUnion_eq, hunR, ← st.rightBlocks_biUnion_eq]
    exact h.rightBlocks_biUnion

/-- If all vertices are mapped under `AlgoStructInv`, then `st.bags = []`, `st.collections = []`,
and `st.nodeBij.img = Finset.univ`. -/
theorem eq_empty_of_dom_eq_univ (h : AlgoStructInv T₁ T₂ st)
    (hdom : st.nodeBij.dom = Finset.univ) :
    st.bags = [] ∧ st.collections = [] ∧ st.nodeBij.img = Finset.univ := by
  have hunL : st.leftBlocks.biUnion id = ∅ := by rw [h.leftBlocks_biUnion, hdom, Finset.sdiff_self]
  have hlb : st.leftBlocks = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro P hP
    obtain ⟨u, hu⟩ := h.nonempty_of_mem_leftBlocks hP
    have hmem : u ∈ st.leftBlocks.biUnion id := Finset.mem_biUnion.mpr ⟨P, hP, hu⟩
    rw [hunL] at hmem; exact Finset.notMem_empty u hmem
  have hbags : st.bags = [] := List.eq_nil_iff_forall_not_mem.mpr fun B hB ↦
    Finset.notMem_empty B.left (hlb ▸ st.mem_leftBlocks_iff.mpr (Or.inl ⟨B, hB, rfl⟩))
  have hcols : st.collections = [] := List.eq_nil_iff_forall_not_mem.mpr fun C hC ↦ by
    obtain ⟨P, hPC⟩ := (h.collections_wellFormed hC).leftBlocks_nonempty
    exact Finset.notMem_empty P (hlb ▸ st.mem_leftBlocks_iff.mpr (Or.inr ⟨C, hC, hPC⟩))
  have hrb : st.rightBlocks = ∅ := by simp [AlgoState.rightBlocks_def, hbags, hcols]
  have himg : st.nodeBij.img = Finset.univ := by
    have hr := h.rightBlocks_biUnion
    rw [hrb, Finset.biUnion_empty] at hr
    exact Finset.univ_subset_iff.mp (Finset.sdiff_eq_empty_iff_subset.mp hr.symm)
  exact ⟨hbags, hcols, himg⟩

end AlgoStructInv

/-! ### 2. Ciphering Consistency (`AlgoConsistent`, `AlgoUniversalConsistent`) -/

namespace TreeCiphering

variable {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  [DecidableEq α₁] [DecidableEq α₂] {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}

/-- Totalized label map `α₁ → α₂` extending `φ.cipher` outside `T₁.alphabet`. -/
noncomputable def labelMap (φ : TreeCiphering T₁ T₂) (a : α₁) : α₂ :=
  if ha : a ∈ T₁.alphabet then (φ.cipher ⟨a, ha⟩).1 else T₂.label T₂.root

theorem labelMap_def (φ : TreeCiphering T₁ T₂) (a : α₁) :
    φ.labelMap a =
      if ha : a ∈ T₁.alphabet then (φ.cipher ⟨a, ha⟩).1 else T₂.label T₂.root := by
  rw [labelMap]

theorem labelMap_of_mem_alphabet (φ : TreeCiphering T₁ T₂) {a : α₁} (ha : a ∈ T₁.alphabet) :
    φ.labelMap a = (φ.cipher ⟨a, ha⟩).1 := by
  rw [labelMap_def]; split_ifs; rfl

@[simp, grind =]
theorem labelMap_label (φ : TreeCiphering T₁ T₂) (u : V₁) :
    φ.labelMap (T₁.label u) = T₂.label (φ u) := by
  rw [φ.labelMap_of_mem_alphabet (T₁.labelMemAlphabet u)]
  have heq : (⟨T₁.label u, T₁.labelMemAlphabet u⟩ : T₁.AlphabetType) = T₁.alphabetLabel u :=
    Subtype.ext (T₁.alphabetLabel_coe u).symm
  rw [heq]; exact φ.cipher_label u

theorem injOn_labelMap_alphabet (φ : TreeCiphering T₁ T₂) :
    Set.InjOn φ.labelMap (T₁.alphabet : Set α₁) := by
  intro a₁ ha₁ a₂ ha₂ heq
  rw [Finset.mem_coe] at ha₁ ha₂
  rw [φ.labelMap_of_mem_alphabet ha₁, φ.labelMap_of_mem_alphabet ha₂] at heq
  exact congrArg Subtype.val (φ.cipher.injective (Subtype.ext heq))

theorem injOn_labelMap_range (φ : TreeCiphering T₁ T₂) :
    Set.InjOn φ.labelMap (Set.range T₁.label) := by
  rintro _ ⟨u₁, rfl⟩ _ ⟨u₂, rfl⟩ heq
  exact φ.injOn_labelMap_alphabet (T₁.labelMemAlphabet u₁) (T₁.labelMemAlphabet u₂) heq

end TreeCiphering

/-- Compatibility of `ψf : PartialBij α₁ α₂` with `φ : TreeCiphering T₁ T₂`. -/
def LabelExtendsBy {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
    (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (φ : TreeCiphering T₁ T₂) (ψf : PartialBij α₁ α₂) : Prop :=
  ∀ u : V₁, ∀ ha : T₁.label u ∈ ψf.dom, ψf.apply (T₁.label u) ha = T₂.label (φ u)

theorem labelExtendsBy_def {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
    (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (φ : TreeCiphering T₁ T₂) (ψf : PartialBij α₁ α₂) :
    LabelExtendsBy T₁ T₂ φ ψf ↔
      ∀ u : V₁, ∀ ha : T₁.label u ∈ ψf.dom, ψf.apply (T₁.label u) ha = T₂.label (φ u) := Iff.rfl

@[simp]
theorem labelExtendsBy_empty {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
    (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂) (φ : TreeCiphering T₁ T₂) :
    LabelExtendsBy T₁ T₂ φ PartialBij.empty :=
  fun _ ha ↦ False.elim (Finset.notMem_empty _ (PartialBij.empty_dom ▸ ha))

section LabelExtendsBy

variable {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁]
  [Fintype V₂] [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
  {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {φ : TreeCiphering T₁ T₂}
  {ψf : PartialBij α₁ α₂}

theorem labelExtendsBy_iff_extendsBy_of_subset (hdom : ψf.dom ⊆ T₁.alphabet)
    {f : α₁ → α₂} (hfl : ∀ u : V₁, f (T₁.label u) = T₂.label (φ u)) :
    LabelExtendsBy T₁ T₂ φ ψf ↔ ψf.ExtendsBy f := by
  rw [labelExtendsBy_def, PartialBij.extendsBy_def]
  refine ⟨fun hL a ha ↦ ?_, fun hext u ha ↦ (hext (T₁.label u) ha).trans (hfl u)⟩
  obtain ⟨u, rfl⟩ := (T₁.mem_alphabet_iff).mp (hdom ha)
  exact (hL u ha).trans (hfl u).symm

theorem labelExtendsBy_iff_extendsBy_labelMap (hdom : ψf.dom ⊆ T₁.alphabet) :
    LabelExtendsBy T₁ T₂ φ ψf ↔ ψf.ExtendsBy φ.labelMap :=
  labelExtendsBy_iff_extendsBy_of_subset hdom φ.labelMap_label

theorem labelExtendsBy_iff_cipher (hdom : ψf.dom ⊆ T₁.alphabet) :
    LabelExtendsBy T₁ T₂ φ ψf ↔
      ∀ (a : α₁) (ha : a ∈ ψf.dom), ψf.apply a ha = (φ.cipher ⟨a, hdom ha⟩).1 := by
  rw [labelExtendsBy_iff_extendsBy_labelMap hdom, PartialBij.extendsBy_def]
  exact forall₂_congr fun a ha ↦ by rw [φ.labelMap_of_mem_alphabet (hdom ha)]

theorem LabelExtendsBy.apply_eq (hL : LabelExtendsBy T₁ T₂ φ ψf) (hdom : ψf.dom ⊆ T₁.alphabet)
    {a : α₁} (ha : a ∈ ψf.dom) : ψf.apply a ha = φ.labelMap a :=
  ((labelExtendsBy_iff_extendsBy_labelMap hdom).mp hL).apply_eq ha

theorem LabelExtendsBy.label_eq_iff (hL : LabelExtendsBy T₁ T₂ φ ψf) (hdom : ψf.dom ⊆ T₁.alphabet)
    {a : α₁} (ha : a ∈ ψf.dom) (u : V₁) :
    T₁.label u = a ↔ T₂.label (φ u) = ψf.apply a ha := by
  rw [hL.apply_eq hdom ha, ← φ.labelMap_label u]
  exact ⟨fun h ↦ h ▸ rfl, fun h ↦
    φ.injOn_labelMap_alphabet (T₁.labelMemAlphabet u) (hdom ha) h⟩

theorem LabelExtendsBy.extBijPred_of_eq (hL : LabelExtendsBy T₁ T₂ φ ψf)
    (hdom : ψf.dom ⊆ T₁.alphabet) {a : α₁} {b : α₂} (ha_alph : a ∈ T₁.alphabet)
    (hab : φ.labelMap a = b) : extBijPred a b ψf :=
  extBijPred_of_injOn_extendsBy φ.injOn_labelMap_alphabet hdom ha_alph
    ((labelExtendsBy_iff_extendsBy_labelMap hdom).mp hL) hab

end LabelExtendsBy

/-- Consistency of an `AlgoState` with a fixed tree ciphering `φ : TreeCiphering T₁ T₂`. -/
def AlgoConsistent {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
    (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (φ : TreeCiphering T₁ T₂) (st : AlgoState V₁ V₂ α₁ α₂) : Prop :=
  st.nodeBij.ExtendsBy φ ∧
    LabelExtendsBy T₁ T₂ φ st.labelBij ∧
    (∀ B ∈ st.bags, B.ConsistentWith φ) ∧
    (∀ C ∈ st.collections, C.ConsistentWith φ)

theorem algoConsistent_def {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
    (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (φ : TreeCiphering T₁ T₂) (st : AlgoState V₁ V₂ α₁ α₂) :
    AlgoConsistent T₁ T₂ φ st ↔
      st.nodeBij.ExtendsBy φ ∧ LabelExtendsBy T₁ T₂ φ st.labelBij ∧
        (∀ B ∈ st.bags, B.ConsistentWith φ) ∧
        (∀ C ∈ st.collections, C.ConsistentWith φ) := Iff.rfl

namespace AlgoConsistent

variable {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁]
  [Fintype V₂] [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
  {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {φ : TreeCiphering T₁ T₂}
  {st : AlgoState V₁ V₂ α₁ α₂}

theorem nodeBij_extendsBy (h : AlgoConsistent T₁ T₂ φ st) : st.nodeBij.ExtendsBy φ := h.1
theorem labelExtendsBy (h : AlgoConsistent T₁ T₂ φ st) : LabelExtendsBy T₁ T₂ φ st.labelBij := h.2.1
theorem bags_consistentWith (h : AlgoConsistent T₁ T₂ φ st) {B : Bag V₁ V₂}
    (hB : B ∈ st.bags) : B.ConsistentWith φ := h.2.2.1 B hB
theorem collections_consistentWith (h : AlgoConsistent T₁ T₂ φ st) {C : Collection V₁ V₂}
    (hC : C ∈ st.collections) : C.ConsistentWith φ := h.2.2.2 C hC

end AlgoConsistent

/-- Universal state invariant combining `AlgoStructInv` and consistency with every tree
ciphering `φ : TreeCiphering T₁ T₂`. -/
def AlgoUniversalConsistent {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
    (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (st : AlgoState V₁ V₂ α₁ α₂) : Prop :=
  AlgoStructInv T₁ T₂ st ∧ ∀ φ : TreeCiphering T₁ T₂, AlgoConsistent T₁ T₂ φ st

theorem algoUniversalConsistent_def {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
    (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (st : AlgoState V₁ V₂ α₁ α₂) :
    AlgoUniversalConsistent T₁ T₂ st ↔
      AlgoStructInv T₁ T₂ st ∧ ∀ φ : TreeCiphering T₁ T₂, AlgoConsistent T₁ T₂ φ st := Iff.rfl

namespace AlgoUniversalConsistent

variable {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁]
  [Fintype V₂] [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
  {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {st : AlgoState V₁ V₂ α₁ α₂}

theorem structInv (h : AlgoUniversalConsistent T₁ T₂ st) : AlgoStructInv T₁ T₂ st := h.1

theorem consistent (h : AlgoUniversalConsistent T₁ T₂ st) (φ : TreeCiphering T₁ T₂) :
    AlgoConsistent T₁ T₂ φ st := h.2 φ

theorem not_cipherIso_of_not_consistent (h : AlgoUniversalConsistent T₁ T₂ st)
    (hno : ∀ φ : TreeCiphering T₁ T₂, ¬AlgoConsistent T₁ T₂ φ st) : ¬CipherIso T₁ T₂ := by
  intro hc; obtain ⟨φ⟩ := (cipherIso_def T₁ T₂).mp hc; exact hno φ (h.consistent φ)

theorem of_replace_bags (h : AlgoUniversalConsistent T₁ T₂ st) {bs' : List (Bag V₁ V₂)}
    (hbsL : bs'.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.left B₂.left))
    (hbsR : bs'.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.right B₂.right))
    (hunL : (bs'.map Bag.left).toFinset.biUnion id =
      (st.bags.map Bag.left).toFinset.biUnion id)
    (hunR : (bs'.map Bag.right).toFinset.biUnion id =
      (st.bags.map Bag.right).toFinset.biUnion id)
    (hcons : ∀ φ : TreeCiphering T₁ T₂, ∀ B' ∈ bs', B'.ConsistentWith φ) :
    AlgoUniversalConsistent T₁ T₂ ⟨st.nodeBij, st.labelBij, bs', st.collections⟩ :=
  ⟨h.structInv.of_replace_bags hbsL hbsR hunL hunR, fun φ ↦
    ⟨(h.consistent φ).nodeBij_extendsBy, (h.consistent φ).labelExtendsBy, hcons φ,
      fun _ hC ↦ (h.consistent φ).collections_consistentWith hC⟩⟩

end AlgoUniversalConsistent

/-! ### 3. Operational Parent/Label Invariant and Completion Soundness (`article.tex:733, 824`) -/

/-- Label- and parent-closure invariant on already-mapped nodes in `st.nodeBij`:
1. Every mapped node `u ∈ st.nodeBij.dom` has its label `T₁.label u` mapped by `st.labelBij`
   to `T₂.label (st.nodeBij u)`.
2. Every mapped node `u ∈ st.nodeBij.dom` has its parent `T₁.parent u` mapped by `st.nodeBij`
   to `T₂.parent (st.nodeBij u)`. -/
def AlgoExecInv {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
    (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (st : AlgoState V₁ V₂ α₁ α₂) : Prop :=
  (∀ (u : V₁) (hu : u ∈ st.nodeBij.dom),
    ∃ hla : T₁.label u ∈ st.labelBij.dom,
      st.labelBij.apply (T₁.label u) hla = T₂.label (st.nodeBij.apply u hu)) ∧
  (∀ (u : V₁) (hu : u ∈ st.nodeBij.dom),
    ∃ hpu : T₁.parent u ∈ st.nodeBij.dom,
      st.nodeBij.apply (T₁.parent u) hpu = T₂.parent (st.nodeBij.apply u hu))

theorem algoExecInv_def {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
    (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (st : AlgoState V₁ V₂ α₁ α₂) :
    AlgoExecInv T₁ T₂ st ↔
      (∀ (u : V₁) (hu : u ∈ st.nodeBij.dom),
        ∃ hla : T₁.label u ∈ st.labelBij.dom,
          st.labelBij.apply (T₁.label u) hla = T₂.label (st.nodeBij.apply u hu)) ∧
      (∀ (u : V₁) (hu : u ∈ st.nodeBij.dom),
        ∃ hpu : T₁.parent u ∈ st.nodeBij.dom,
          st.nodeBij.apply (T₁.parent u) hpu = T₂.parent (st.nodeBij.apply u hu)) := Iff.rfl

theorem algoExecInv_of_nodeBij_labelBij_eq {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (h : AlgoExecInv T₁ T₂ st)
    (hn : st'.nodeBij = st.nodeBij) (hl : st'.labelBij = st.labelBij) :
    AlgoExecInv T₁ T₂ st' := by
  simpa [AlgoExecInv, hn, hl] using h

private theorem parent_eq_self_iff {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) {u : V} : T.parent u = u ↔ u = T.root := by
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ T.parent_root⟩
  have hd := T.nodeDepth_parent_add_one hne
  rw [h] at hd
  omega

/-- Explicit `TreeCiphering` extracted from a complete algorithm state (`article.tex:733, 824`):
whenever `st` satisfies `AlgoStructInv` and `AlgoExecInv` and `st.nodeBij.dom = Finset.univ`,
`st.nodeBij` defines a genuine tree ciphering `T₁ → T₂`. -/
noncomputable def treeCipheringOfCompleteState {V₁ V₂ α₁ α₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {st : AlgoState V₁ V₂ α₁ α₂}
    (hS : AlgoStructInv T₁ T₂ st) (hE : AlgoExecInv T₁ T₂ st)
    (hdom : st.nodeBij.dom = Finset.univ) : TreeCiphering T₁ T₂ :=
  let memD : ∀ u : V₁, u ∈ st.nodeBij.dom := fun u ↦ hdom ▸ Finset.mem_univ u
  let memI : ∀ v : V₂, v ∈ st.nodeBij.img := fun v ↦
    (hS.eq_empty_of_dom_eq_univ hdom).2.2 ▸ Finset.mem_univ v
  let e : V₁ ≃ V₂ :=
    ⟨fun u ↦ st.nodeBij.apply u (memD u), fun v ↦ st.nodeBij.symmApply v (memI v),
      fun u ↦ st.nodeBij.symmApply_apply (memD u),
      fun v ↦ st.nodeBij.apply_symmApply (memI v)⟩
  have hpar : ∀ u : V₁, e (T₁.parent u) = T₂.parent (e u) := fun u ↦ by
    obtain ⟨_, hp⟩ := hE.2 u (memD u)
    exact hp
  have hroot : e T₁.root = T₂.root := by
    rw [← parent_eq_self_iff T₂.toRootedTree, ← hpar T₁.root, T₁.parent_root]
  let φ : TreeIsom T₁.toRootedTree T₂.toRootedTree :=
    { toEquiv := e
      map_child' := fun {u v} huv ↦ by
        obtain ⟨hne, hpu⟩ := (T₁.mem_children_iff_ne_root_and_parent_eq).mp huv
        refine (T₂.mem_children_iff_ne_root_and_parent_eq).mpr ⟨fun h0 ↦ hne ?_, ?_⟩
        · exact e.injective (h0.trans hroot.symm)
        · rw [← hpar u, hpu]
      map_root' := hroot }
  have hciph : IsTreeCiphering T₁ T₂ φ := by
    rw [isTreeCiphering_iff_label_eq_iff]
    intro u v
    obtain ⟨hlu, helu⟩ := hE.1 u (memD u)
    obtain ⟨hlv, helv⟩ := hE.1 v (memD v)
    change st.labelBij.apply (T₁.label u) hlu = T₂.label (e u) at helu
    change st.labelBij.apply (T₁.label v) hlv = T₂.label (e v) at helv
    change T₁.label u = T₁.label v ↔ T₂.label (e u) = T₂.label (e v)
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← helu, ← helv]
      have happ : ∀ {a₁ a₂ : α₁} (ha₁ : a₁ ∈ st.labelBij.dom) (ha₂ : a₂ ∈ st.labelBij.dom),
          a₁ = a₂ → st.labelBij.apply a₁ ha₁ = st.labelBij.apply a₂ ha₂ := by
        rintro _ _ ha₁ ha₂ rfl; rfl
      exact happ hlu hlv h
    · exact st.labelBij.eq_of_apply_eq hlu hlv (helu.trans (h.trans helv.symm))
  ⟨φ, hciph⟩

/-- Pointwise evaluation of `treeCipheringOfCompleteState`: on every vertex `u : V₁`, the
constructed tree ciphering agrees with `st.nodeBij.apply u`. -/
@[simp]
theorem treeCipheringOfCompleteState_apply {V₁ V₂ α₁ α₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {st : AlgoState V₁ V₂ α₁ α₂}
    (hS : AlgoStructInv T₁ T₂ st) (hE : AlgoExecInv T₁ T₂ st)
    (hdom : st.nodeBij.dom = Finset.univ) (u : V₁) :
    treeCipheringOfCompleteState hS hE hdom u = st.nodeBij.apply u (hdom ▸ Finset.mem_univ u) := by
  rw [← TreeCiphering.toTreeIsom_apply, ← TreeIsom.toEquiv_apply]
  rfl

/-- Compatibility of `st.nodeBij` with `treeCipheringOfCompleteState`: the explicit tree ciphering
extends the partial node bijection `st.nodeBij`. -/
theorem treeCipheringOfCompleteState_extendsBy {V₁ V₂ α₁ α₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {st : AlgoState V₁ V₂ α₁ α₂}
    (hS : AlgoStructInv T₁ T₂ st) (hE : AlgoExecInv T₁ T₂ st)
    (hdom : st.nodeBij.dom = Finset.univ) :
    st.nodeBij.ExtendsBy (treeCipheringOfCompleteState hS hE hdom) :=
  (PartialBij.extendsBy_def _ _).mpr fun u _ ↦
    (treeCipheringOfCompleteState_apply hS hE hdom u).symm

/-- Completion soundness (`article.tex:733, 824`): whenever the algorithm reaches a state `st`
satisfying `AlgoStructInv` and `AlgoExecInv` in which every vertex of `T₁` has been mapped
(`st.nodeBij.dom = Finset.univ`), the partial node bijection `st.nodeBij` defines a genuine
`TreeCiphering T₁ T₂` (and hence `CipherIso T₁ T₂`). -/
theorem cipherIso_of_algoStructInv_of_execInv_of_dom_eq_univ {V₁ V₂ α₁ α₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {st : AlgoState V₁ V₂ α₁ α₂}
    (hS : AlgoStructInv T₁ T₂ st) (hE : AlgoExecInv T₁ T₂ st)
    (hdom : st.nodeBij.dom = Finset.univ) : CipherIso T₁ T₂ :=
  (cipherIso_def T₁ T₂).mpr ⟨treeCipheringOfCompleteState hS hE hdom⟩

end Papers.arxiv_2105_05685
