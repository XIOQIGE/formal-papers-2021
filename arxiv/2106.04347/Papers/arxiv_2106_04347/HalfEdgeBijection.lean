module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sherry H. F. Yan, Xue Zhu, "Quasi-Stirling
   Polynomials on Multisets", arXiv:2106.04347, https://arxiv.org/abs/2106.04347, DOI:
   https://doi.org/10.1016/j.aam.2022.102415. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04347.Defs

/-!
# Bijection Between Block Trees and Half-Edge Trees

Formalization of the bijection `ψ : \mathcal{BT}_{\mathcal{M}, m} \to
\mathcal{T}^*_{\mathcal{M}, m}` (Theorem `\ref{thpsi}` and Figure `\ref{psi}`) from
Sherry H. F. Yan and Xue Zhu, "Quasi-Stirling Polynomials on Multisets" (`arXiv:2106.04347`,
Section 2).

All declarations reside in `namespace Papers.arxiv_2106_04347` under standard Lean axioms.

## Main declarations

- `psiTree`, `invPsiTree`, `psiEquiv`: explicit bijection `BlockTree M m ≃ HalfEdgeTree M m`.
- `figurePsiBT`, `figurePsiHET`, `isBlockTree_figurePsiBT`, `isHalfEdgeTree_figurePsiHET`,
  `psiTree_figurePsiBT`: concrete verification of Figure `\ref{psi}` (`M = {1,2,3^2,4,5^3,6,7^2}`).
-/

namespace Papers.arxiv_2106_04347

public section

private lemma list_attach_map_congr {α β : Type*} {l : List α} {f : {a // a ∈ l} → β}
    {g : α → β} (h : ∀ x, f x = g x.1) : l.attach.map f = l.map g := by
  rw [List.map_congr_left fun x _ ↦ h x, List.map_attach_eq_pmap, List.pmap_eq_map]

private lemma coe_filterMap_id_flatten_map {α β : Type*} (f : α → List (Option β)) :
    ∀ xs : List α, (((xs.map f).flatten.filterMap id : List β) : Multiset β) =
      (xs.map fun x ↦ ((f x).filterMap id : Multiset β)).sum
  | [] => by simp
  | _ :: xs => by rw [List.map_cons, List.flatten_cons, List.filterMap_append,
    ← Multiset.coe_add, coe_filterMap_id_flatten_map f xs, List.map_cons, List.sum_cons]

private lemma length_le_sum_count_of_one_le {α : Type*} {xs : List α} {f : α → ℕ}
    (hf : ∀ x ∈ xs, 1 ≤ f x) : xs.length ≤ (xs.map f).sum := by
  induction xs with | nil => simp | cons x _ ih =>
    have := hf x (.head _); have := ih fun d hd ↦ hf d (.tail x hd); simp; omega

private lemma list_sum_map_one_add {α : Type*} (l : List α) (f : α → ℕ) :
    (l.map fun x ↦ 1 + f x).sum = l.length + (l.map f).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]; omega

private lemma count_list_sum_multiset {α : Type*} [DecidableEq α] (a : α) :
    ∀ l : List (Multiset α), l.sum.count a = (l.map fun m ↦ m.count a).sum
  | [] => by simp | m :: ms => by simp [count_list_sum_multiset a ms]

private lemma orderedTree_grandchild_sizeOf_lt {α : Type*} [SizeOf α] {l v : α}
    {cs sub : List (OrderedTree α)} {c e : OrderedTree α}
    (hc : c ∈ cs) (hceq : c = .node v sub) (he : e ∈ sub) :
    sizeOf e < sizeOf (OrderedTree.node l cs) := by
  have h1 := List.sizeOf_lt_of_mem hc; have h2 := List.sizeOf_lt_of_mem he; subst hceq
  simp only [OrderedTree.node.sizeOf_spec] at h1 ⊢; omega

/-! ### 4. Bijection `ψ : BlockTree M m ≃ HalfEdgeTree M m` (`Theorem \ref{thpsi}`) -/

private def optCompartments {α : Type*} : List (Option α) → List (List α)
  | [] => [[]] | none :: xs => [] :: optCompartments xs
  | some a :: xs => match optCompartments xs with | [] => [[a]] | c :: r => (a :: c) :: r

private lemma optCompartments_ne_nil {α : Type*} : ∀ xs : List (Option α), optCompartments xs ≠ []
  | [] => by simp [optCompartments] | none :: xs => by simp [optCompartments]
  | some _ :: xs => by rw [optCompartments]; cases optCompartments xs <;> simp

private lemma optCompartments_append_none_append {α : Type*} (prev ys : List (Option α)) :
    optCompartments (prev ++ none :: ys) = optCompartments prev ++ optCompartments ys := by
  induction prev with | nil => rfl | cons x rest ih => cases x with
  | none => simp [optCompartments, ih] | some _ =>
    rw [List.cons_append, optCompartments, ih, optCompartments]
    cases h : optCompartments rest with
    | nil => exact False.elim (optCompartments_ne_nil rest h) | cons _ _ => simp

private lemma optCompartments_map_some_append {α : Type*} (cs : List α) (ys : List (Option α)) :
    optCompartments (cs.map some ++ ys) = match optCompartments ys with
      | [] => [cs] | c0 :: mid => (cs ++ c0) :: mid := by
  induction cs with
  | nil => simp only [List.map_nil, List.nil_append]; cases h : optCompartments ys with
    | nil => exact False.elim (optCompartments_ne_nil ys h) | cons _ _ => rfl
  | cons _ _ ih => rw [List.map_cons, List.cons_append, optCompartments, ih]
                   cases h : optCompartments ys with
                   | nil => exact False.elim (optCompartments_ne_nil ys h) | cons _ _ => rfl

private lemma optCompartments_map_some {α : Type*} (vals : List α) :
    optCompartments (vals.map some) = [vals] := by
  rw [← List.append_nil (vals.map some), optCompartments_map_some_append]; simp [optCompartments]

private def wrapBlock {α : Type*} : Option (List α) → List (Option α)
  | none => [none] | some cs => cs.map some ++ [none]

private def optToBlock {α : Type*} : List α → Option (List α)
  | [] => none | c :: cs => some (c :: cs)

private def encodeBlocks {α : Type*} (u : ℕ) :
    List (Option (List (ℕ × α))) → List (Option (ℕ × α))
  | [] => []
  | none :: bsRest => none :: (bsRest.map wrapBlock).flatten
  | some cs0 :: bsRest =>
    let (ltPart, gtPart) := cs0.partition (·.1 < u)
    gtPart.map some ++ [none] ++ (bsRest.map wrapBlock).flatten ++ ltPart.map some

private lemma encodeBlocks_none {α : Type*} (u : ℕ) (bs : List (Option (List (ℕ × α)))) :
    encodeBlocks u (none :: bs) = none :: (bs.map wrapBlock).flatten := rfl

private lemma encodeBlocks_some {α : Type*} (u : ℕ) (cs0 : List (ℕ × α))
    (bs : List (Option (List (ℕ × α)))) :
    encodeBlocks u (some cs0 :: bs) = (cs0.partition (·.1 < u)).2.map some ++ [none] ++
      (bs.map wrapBlock).flatten ++ (cs0.partition (·.1 < u)).1.map some := rfl

private def decodeBlocks {α : Type*} : List (Option (ℕ × α)) → List (Option (List (ℕ × α)))
  | [] => []
  | x :: xs =>
    let p := (x :: xs).reverse.span Option.isSome
    (optCompartments (p.1.reverse ++ p.2.reverse)).dropLast.map optToBlock

private lemma decodeBlocks_eq_of_ne_nil {α : Type*} {xs : List (Option (ℕ × α))} (hne : xs ≠ []) :
    decodeBlocks xs = let p := xs.reverse.span Option.isSome
      (optCompartments (p.1.reverse ++ p.2.reverse)).dropLast.map optToBlock := by
  cases xs with | nil => contradiction | cons _ _ => rfl

private lemma span_isSome_append_none {α : Type*} :
    ∀ (l rest : List (Option α)), (∀ x ∈ l, x.isSome = true) →
      (l ++ none :: rest).span Option.isSome = (l, none :: rest)
  | [], _, _ => by simp [List.span_eq_takeWhile_dropWhile]
  | x :: xs, rest, hx => by
    have ih := span_isSome_append_none xs rest fun y hy ↦ hx y (.tail _ hy)
    simp only [List.span_eq_takeWhile_dropWhile, List.cons_append, List.takeWhile_cons,
      List.dropWhile_cons, hx x (.head _), ↓reduceIte, Prod.mk.injEq] at ih ⊢
    exact ⟨congrArg (x :: ·) ih.1, ih.2⟩

private lemma decodeBlocks_append_none_append {α : Type*} (pref trail : List (Option (ℕ × α)))
    (ht : ∀ x ∈ trail, x.isSome = true) :
    decodeBlocks (pref ++ none :: trail) =
      (optCompartments (trail ++ pref ++ [none])).dropLast.map optToBlock := by
  rw [decodeBlocks_eq_of_ne_nil (by simp), List.reverse_append, List.reverse_cons,
    List.append_assoc, List.singleton_append,
    span_isSome_append_none trail.reverse pref.reverse fun y hy ↦ ht y (List.mem_reverse.mp hy)]
  simp only [List.reverse_reverse, List.reverse_cons, List.append_assoc]

private lemma partition_perm {α : Type*} (p : α → Bool) :
    ∀ l : List α, ((l.partition p).1 ++ (l.partition p).2).Perm l
  | [] => .nil
  | x :: xs => by
    have ih := partition_perm p xs
    simp only [List.partition_eq_filter_filter, List.filter_cons, Function.comp_apply] at ih ⊢
    by_cases hx : p x
    · simp only [hx, ↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]
      exact ih.cons x
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact List.perm_middle.trans (ih.cons x)

private lemma partition_lt_append_of_pairwise {α : Type*} (u : ℕ) :
    ∀ {cs : List (ℕ × α)}, (cs.map Prod.fst).Pairwise (· < ·) →
      (cs.partition (·.1 < u)).1 ++ (cs.partition (·.1 < u)).2 = cs
  | [], _ => rfl
  | p :: rest, hpw => by
    rw [List.map_cons, List.pairwise_cons] at hpw
    have ih := partition_lt_append_of_pairwise u hpw.2
    simp only [List.partition_eq_filter_filter] at ih ⊢
    by_cases hp : p.1 < u
    · rw [List.filter_cons_of_pos (by simpa using hp),
        List.filter_cons_of_neg (by simpa using hp), List.cons_append]
      exact congrArg (p :: ·) ih
    · have hgt : ∀ q ∈ rest, ¬ (q.1 < u) := fun q hq ↦ by
        have := hpw.1 q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩); omega
      rw [List.filter_cons_of_neg (by simpa using hp),
        List.filter_cons_of_pos (by simpa using hp),
        List.filter_eq_nil_iff.mpr fun q hq ↦ by simp [hgt q hq], List.nil_append,
        List.filter_eq_self.mpr fun q hq ↦ by simp [hgt q hq]]

private lemma wrapBlock_optToBlock {α : Type*} (m : List α) :
    wrapBlock (optToBlock m) = m.map some ++ [none] := by cases m <;> rfl

private lemma flatten_restOut_optCompartments {α : Type*} (bs : List (Option (List α)))
    (ys : List (Option α)) :
    optCompartments ((bs.map wrapBlock).flatten ++ ys) =
      bs.map (Option.elim · [] id) ++ optCompartments ys := by
  induction bs with | nil => rfl | cons b rest ih => cases b with
  | none => simp [wrapBlock, optCompartments, ih]
  | some cs =>
    simp only [List.map_cons, List.flatten_cons, wrapBlock, List.append_assoc,
      List.singleton_append]
    rw [optCompartments_map_some_append]; simp [optCompartments, ih]

private lemma restOut_eq_nil_or_ends_none {α : Type*} (bs : List (Option (List α))) :
    (bs.map wrapBlock).flatten = [] ∨ ∃ pref, (bs.map wrapBlock).flatten = pref ++ [none] := by
  induction bs using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton r b _ =>
    refine Or.inr ?_
    simp only [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton]
    cases b with
    | none => exact ⟨_, rfl⟩
    | some cs => exact ⟨(r.map wrapBlock).flatten ++ cs.map some, by simp [wrapBlock]⟩

private lemma exists_split_last_none {α : Type*} (l : List (Option α)) (hmem : none ∈ l) :
    ∃ pref trail, (∀ x ∈ trail, x.isSome = true) ∧ l = pref ++ none :: trail := by
  induction l using List.reverseRecOn with | nil => cases hmem | append_singleton xs x ih =>
    cases x with
    | none => exact ⟨xs, [], (fun _ h ↦ False.elim (by cases h)), rfl⟩
    | some a =>
      obtain ⟨pref, trail, ht, hxs⟩ := ih ((List.mem_append.mp hmem).elim id fun h ↦ by simp at h)
      refine ⟨pref, trail ++ [some a], fun y hy ↦ (List.mem_append.mp hy).elim (ht y) fun h ↦ by
        simp_all, by rw [hxs]; simp⟩

private lemma decodeBlocks_encodeBlocks {α : Type*} (u : ℕ) (bs : List (Option (List (ℕ × α))))
    (hbs : ∀ cs, some cs ∈ bs → cs ≠ [] ∧ (cs.map Prod.fst).Pairwise (· < ·)) :
    decodeBlocks (encodeBlocks u bs) = bs := by
  cases bs with | nil => rfl | cons b0 bsRest =>
    have hrest_ne : ∀ cs, some cs ∈ bsRest → cs ≠ [] := fun cs h ↦ (hbs cs (.tail _ h)).1
    let restOut := (bsRest.map wrapBlock).flatten
    have hro : optCompartments restOut = bsRest.map (Option.elim · [] id) ++ [[]] := by
      simpa [restOut, optCompartments] using flatten_restOut_optCompartments bsRest []
    have hmb : (bsRest.map (Option.elim · [] id)).map optToBlock = bsRest := by
      rw [List.map_map]; conv_rhs => rw [← List.map_id bsRest]
      refine List.map_congr_left fun b hb ↦ ?_
      cases b with
      | none => rfl
      | some cs => obtain ⟨_, _, rfl⟩ := List.exists_cons_of_ne_nil (hrest_ne cs hb); rfl
    cases b0 with
    | none =>
      obtain ⟨pref, hp⟩ : ∃ pref, none :: restOut = pref ++ [none] := by
        obtain h | ⟨p, hp⟩ := restOut_eq_nil_or_ends_none bsRest
        · exact ⟨[], by simp [restOut, h]⟩
        · exact ⟨none :: p, by simp [restOut, hp]⟩
      rw [encodeBlocks_none, show none :: restOut = pref ++ none :: [] from hp,
        decodeBlocks_append_none_append pref [] (fun _ h ↦ False.elim (by cases h)),
        List.nil_append, ← hp, optCompartments, hro, ← List.cons_append, List.dropLast_concat,
        List.map_cons]; exact congrArg (none :: ·) hmb
    | some cs0 =>
      let ltP := (cs0.partition (·.1 < u)).1; let gtP := (cs0.partition (·.1 < u)).2
      obtain ⟨pref, hp⟩ : ∃ pref, gtP.map some ++ [none] ++ restOut = pref ++ [none] := by
        obtain h | ⟨p, hp⟩ := restOut_eq_nil_or_ends_none bsRest
        · exact ⟨gtP.map some, by simp [restOut, h]⟩
        · exact ⟨gtP.map some ++ [none] ++ p, by simp [restOut, hp, List.append_assoc]⟩
      rw [encodeBlocks_some, show gtP.map some ++ [none] ++ restOut ++ ltP.map some =
          pref ++ none :: ltP.map some by rw [show gtP.map some ++ [none] ++ restOut =
            pref ++ [none] from hp, List.append_assoc]; rfl,
        decodeBlocks_append_none_append pref (ltP.map some) fun x hx ↦ by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl]
      have hcomb : ltP.map some ++ pref ++ [none] = cs0.map some ++ none :: restOut := by
        rw [List.append_assoc, ← hp, ← List.append_assoc, ← List.append_assoc, ← List.map_append,
          partition_lt_append_of_pairwise u (hbs cs0 (.head _)).2]; simp
      rw [hcomb, optCompartments_map_some_append, optCompartments, hro]
      dsimp only; rw [List.append_nil, ← List.cons_append, List.dropLast_concat, List.map_cons]
      obtain ⟨_, _, rfl⟩ := List.exists_cons_of_ne_nil (hbs cs0 (.head _)).1
      exact congrArg (some _ :: ·) hmb

private lemma prev_eq_optCompartments_flatten {α : Type*} :
    ∀ prev : List (Option α), (match optCompartments prev with
      | [] => False
      | c0 :: mid => prev ++ [none] =
        c0.map some ++ [none] ++ (mid.map fun m ↦ m.map some ++ [none]).flatten)
  | [] => by simp [optCompartments]
  | none :: rest => by
    have ih := prev_eq_optCompartments_flatten rest; rw [optCompartments]
    cases h : optCompartments rest with
    | nil => rw [h] at ih; exact False.elim ih
    | cons _ _ =>
      rw [h] at ih; simp only [List.map_nil, List.nil_append, List.map_cons,
        List.flatten_cons, List.cons_append]; rw [ih]
  | some a :: rest => by
    have ih := prev_eq_optCompartments_flatten rest; rw [optCompartments]
    cases h : optCompartments rest with
    | nil => rw [h] at ih; exact False.elim ih
    | cons _ _ => rw [h] at ih; simpa [optCompartments] using ih

private lemma pairwise_head_le_of_mem {α : Type*} [Preorder α] {a x : α} {xs : List α}
    (hpw : (a :: xs).Pairwise (· < ·)) (hx : x ∈ a :: xs) : a ≤ x :=
  (List.mem_cons.mp hx).elim (· ▸ le_rfl) fun h ↦ le_of_lt ((List.pairwise_cons.mp hpw).1 x h)

private lemma pairwise_mem_le_getLast {α : Type*} [Preorder α] {xs : List α}
    (hxs : xs ≠ []) (hpw : xs.Pairwise (· < ·)) {x : α} (hx : x ∈ xs) : x ≤ xs.getLast hxs := by
  induction xs with | nil => contradiction | cons a rest ih => cases rest with
  | nil => rw [List.getLast_singleton]; exact le_of_eq (List.mem_singleton.mp hx)
  | cons b tail =>
    rw [List.getLast_cons (List.cons_ne_nil b tail)]
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_of_lt ((List.pairwise_cons.mp hpw).1 _ (List.getLast_mem _))
    · exact ih (List.cons_ne_nil b tail) (List.pairwise_cons.mp hpw).2 hx'

private lemma map_some_filterMap_of_not_mem_none {α : Type*} :
    ∀ xs : List (Option α), none ∉ xs → (xs.filterMap id).map some = xs
  | [], _ => rfl | none :: _, h => absurd List.mem_cons_self h
  | some _ :: rest, h => by rw [List.filterMap_cons_some (f := id) rfl, List.map_cons,
    map_some_filterMap_of_not_mem_none rest fun hm ↦ h (.tail _ hm)]

private lemma mem_none_of_valid_opt {α : Type*} (u : ℕ) (xs : List (Option (ℕ × α)))
    (hne : xs ≠ [])
    (hpw : ∀ comp ∈ optCompartments xs, (comp.map Prod.fst).Pairwise (· < ·))
    (hhd : ∀ x ∈ xs.head?, ∀ p, x = some p → u < p.1)
    (hlt : ∀ x ∈ xs.getLast?, ∀ p, x = some p → p.1 < u) : none ∈ xs := by
  by_contra hno; have hxs := map_some_filterMap_of_not_mem_none xs hno
  let vals := xs.filterMap id
  have hv_ne : vals ≠ [] := fun h ↦ hne (by rw [← hxs, List.map_eq_nil_iff.mpr h])
  have hpw_v := hpw vals (hxs ▸ optCompartments_map_some vals ▸ .head _)
  have h1 := pairwise_mem_le_getLast (by simp [hv_ne] : vals.map Prod.fst ≠ []) hpw_v
    (List.head_mem (by simp [hv_ne]))
  rw [List.head_map, List.getLast_map] at h1
  have h2 := hhd _ (by rw [← hxs, List.head?_map, List.head?_eq_some_head hv_ne]; rfl) _ rfl
  have h3 := hlt _ (by rw [← hxs, List.getLast?_map, List.getLast?_eq_some_getLast hv_ne]; rfl)
    _ rfl
  omega

private lemma decodeBlocks_encodeBlocks_valid {α : Type*} (u : ℕ) (xs : List (Option (ℕ × α)))
    (hpw : ∀ comp ∈ optCompartments xs, (comp.map Prod.fst).Pairwise (· < ·))
    (hhd : ∀ x ∈ xs.head?, ∀ p, x = some p → u < p.1)
    (hlt : ∀ x ∈ xs.getLast?, ∀ p, x = some p → p.1 < u) :
    encodeBlocks u (decodeBlocks xs) = xs ∧
      ∀ cs, some cs ∈ decodeBlocks xs → cs ≠ [] ∧ (cs.map Prod.fst).Pairwise (· < ·) := by
  cases xs with
  | nil => exact ⟨rfl, (fun _ h ↦ False.elim (by cases h))⟩
  | cons x0 rest0 =>
    let xs := x0 :: rest0
    obtain ⟨pref, trail, ht_some, hxs⟩ := exists_split_last_none xs
      (mem_none_of_valid_opt u xs (List.cons_ne_nil x0 rest0) hpw hhd hlt)
    let tVals := trail.filterMap id
    have ht_map := map_some_filterMap_of_not_mem_none trail fun h ↦ by
      have := ht_some none h; simp at this
    have hopt_xs : optCompartments xs = optCompartments pref ++ [tVals] := by
      rw [hxs, optCompartments_append_none_append, ← ht_map, optCompartments_map_some]
    cases hpref : optCompartments pref with
    | nil => exact False.elim (optCompartments_ne_nil pref hpref)
    | cons c0 mid =>
      have hc0_pw := hpw c0 (hopt_xs ▸ hpref ▸ List.mem_append_left _ (.head _))
      have hmid_pw : ∀ m ∈ mid, (m.map Prod.fst).Pairwise (· < ·) := fun m hm ↦
        hpw m (hopt_xs ▸ hpref ▸ List.mem_append_left _ (.tail _ hm))
      have htv_pw := hpw tVals (hopt_xs ▸ List.mem_append_right _ (.head _))
      have htv_lt : ∀ q ∈ tVals, q.1 < u := fun q hq ↦ by
        have htn : tVals ≠ [] := List.ne_nil_of_mem hq
        have hgl : xs.getLast? = some (some (tVals.getLast htn)) := by
          rw [hxs, show pref ++ none :: trail = (pref ++ [none]) ++ trail by simp,
            List.getLast?_append_of_ne_nil _ fun h ↦ htn (by simp [tVals, h]),
            ← ht_map, List.getLast?_map, List.getLast?_eq_some_getLast htn]; rfl
        have hle := pairwise_mem_le_getLast (by simp [htn]) htv_pw (List.mem_map.mpr ⟨q, hq, rfl⟩)
        rw [List.getLast_map] at hle; exact lt_of_le_of_lt hle (hlt _ hgl _ rfl)
      have hc0_gt : ∀ q ∈ c0, u < q.1 := fun q hq ↦ by
        obtain ⟨a, _, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hq)
        have hfl := prev_eq_optCompartments_flatten pref; rw [hpref] at hfl
        have hhd_xs : xs.head? = some (some a) := by
          rw [hxs, show pref ++ none :: trail = (pref ++ [none]) ++ trail by simp, hfl]; rfl
        exact lt_of_lt_of_le (hhd _ hhd_xs _ rfl)
          (pairwise_head_le_of_mem (by simpa using hc0_pw) (List.mem_map.mpr ⟨q, hq, rfl⟩))
      have hcomb_opt :
          optCompartments (trail ++ pref ++ [none]) = (tVals ++ c0) :: mid ++ [[]] := by
        rw [List.append_assoc, ← ht_map, optCompartments_map_some_append]
        have h1 : optCompartments (pref ++ [none]) = c0 :: mid ++ [[]] := by
          simpa [hpref, optCompartments] using optCompartments_append_none_append pref []
        rw [h1]; rfl
      have hdec_val : decodeBlocks xs = ((tVals ++ c0) :: mid).map optToBlock := by
        rw [hxs, decodeBlocks_append_none_append pref trail ht_some, hcomb_opt,
          List.dropLast_concat]
      have hcomb_pw : ((tVals ++ c0).map Prod.fst).Pairwise (· < ·) := by
        rw [List.map_append, List.pairwise_append]; refine ⟨htv_pw, hc0_pw, fun a ha b hb ↦ ?_⟩
        obtain ⟨qa, hqa, rfl⟩ := List.mem_map.mp ha
        obtain ⟨qb, hqb, rfl⟩ := List.mem_map.mp hb
        exact lt_trans (htv_lt qa hqa) (hc0_gt qb hqb)
      have hpart : (tVals ++ c0).partition (·.1 < u) = (tVals, c0) := by
        rw [List.partition_eq_filter_filter, List.filter_append, List.filter_append,
          List.filter_eq_self.mpr fun q hq ↦ by simp [htv_lt q hq],
          List.filter_eq_nil_iff.mpr fun q hq ↦ by have := hc0_gt q hq; simp; omega,
          List.filter_eq_nil_iff.mpr fun q hq ↦ by have := htv_lt q hq; simp; omega,
          List.filter_eq_self.mpr fun q hq ↦ by have := hc0_gt q hq; simp; omega,
          List.append_nil, List.nil_append]
      have hfl := prev_eq_optCompartments_flatten pref; rw [hpref] at hfl; dsimp only at hfl
      have hrest : ((mid.map optToBlock).map wrapBlock).flatten =
          (mid.map fun m ↦ m.map some ++ [none]).flatten := by
        rw [List.map_map]; simp only [Function.comp_def, wrapBlock_optToBlock]
      refine ⟨?_, fun cs hcs ↦ ?_⟩
      · rw [hdec_val, List.map_cons]; change encodeBlocks u _ = xs
        cases htc : tVals ++ c0 with
        | nil =>
          rw [optToBlock, encodeBlocks_none, hrest]
          rw [(List.append_eq_nil_iff.mp htc).2, List.map_nil, List.nil_append,
            List.singleton_append] at hfl
          rw [hxs, ← ht_map, show trail.filterMap id = tVals from rfl,
            (List.append_eq_nil_iff.mp htc).1, List.map_nil]; exact hfl.symm
        | cons _ _ =>
          rw [optToBlock, encodeBlocks_some, ← htc, hpart, hrest, hxs, ← ht_map]
          calc c0.map some ++ [none] ++ (mid.map fun m ↦ m.map some ++ [none]).flatten ++
                tVals.map some
              = (c0.map some ++ [none] ++ (mid.map fun m ↦ m.map some ++ [none]).flatten) ++
                  tVals.map some := by simp only [List.append_assoc]
            _ = (pref ++ [none]) ++ tVals.map some := by rw [← hfl]
            _ = pref ++ none :: tVals.map some := by simp [List.append_assoc]
      · rw [hdec_val, List.mem_map] at hcs; obtain ⟨comp, hc, hm⟩ := hcs
        rcases List.mem_cons.mp hc with rfl | hm'
        · cases htc : tVals ++ c0 with
          | nil => rw [htc, optToBlock] at hm; simp at hm
          | cons _ _ =>
            rw [htc, optToBlock] at hm; cases hm
            exact ⟨List.cons_ne_nil _ _, htc ▸ hcomb_pw⟩
        · cases hmq : comp with
          | nil => rw [hmq, optToBlock] at hm; simp at hm
          | cons _ _ =>
            rw [hmq, optToBlock] at hm; cases hm
            exact ⟨List.cons_ne_nil _ _, hmq ▸ hmid_pw comp hm'⟩

private def blkToTree : Option (ℕ × List (OrderedTree (Option ℕ))) → OrderedTree (Option ℕ)
  | none => .node none [] | some q => .node (some q.1) q.2

/-- Forward map `ψ` from even-level block trees to half-edge trees (`Theorem \ref{thpsi}`). -/
def psiTree : EvenBlockTree → OrderedTree (Option ℕ)
  | .node u bs =>
    let bs' : List (Option (List (ℕ × List (OrderedTree (Option ℕ))))) :=
      bs.attach.map fun ⟨b, _⟩ ↦ match b with
        | none => none
        | some cs => some (cs.attach.map fun ⟨p, _⟩ ↦
            (p.1, p.2.attach.map fun ⟨e, _⟩ ↦ psiTree e))
    .node (some u) ((encodeBlocks u bs').map blkToTree)
termination_by t => sizeOf t
decreasing_by
  have h1 := List.sizeOf_lt_of_mem ‹e ∈ p.2›; have h2 := List.sizeOf_lt_of_mem ‹p ∈ cs›
  have h3 := List.sizeOf_lt_of_mem ‹some cs ∈ bs›
  cases p; simp_all [EvenBlockTree.node.sizeOf_spec]; omega

private lemma psiTree_node_encode (u : ℕ) (bs : List (Option (List (ℕ × List EvenBlockTree)))) :
    psiTree (.node u bs) = .node (some u)
      ((encodeBlocks u (bs.map (Option.map fun cs ↦ cs.map fun p ↦ (p.1, p.2.map psiTree)))).map
        blkToTree) := by
  rw [psiTree]; congr 3; refine list_attach_map_congr fun ⟨b, _⟩ ↦ ?_
  cases b with | none => rfl | some cs =>
    simp only [Option.map_some]; congr 1; refine list_attach_map_congr fun ⟨p, _⟩ ↦ ?_
    exact congrArg (p.1, ·) (list_attach_map_congr fun _ ↦ rfl)

@[simp, grind =] theorem psiTree_node (u : ℕ)
    (bs : List (Option (List (ℕ × List EvenBlockTree)))) :
    psiTree (.node u bs) = .node (some u)
      (match bs with
      | [] => []
      | b0 :: bsRest =>
        let conv : Option (List (ℕ × List EvenBlockTree)) → List (OrderedTree (Option ℕ))
          | none => [.node none []]
          | some cs => (cs.map fun p ↦ .node (some p.1) (p.2.map psiTree)) ++ [.node none []]
        match b0 with
        | none => .node none [] :: (bsRest.map conv).flatten
        | some cs0 =>
          let p := cs0.partition (·.1 < u)
          (p.2.map fun q ↦ .node (some q.1) (q.2.map psiTree)) ++ [.node none []] ++
            (bsRest.map conv).flatten ++ (p.1.map fun q ↦ .node (some q.1) (q.2.map psiTree))) := by
  rw [psiTree_node_encode]; cases bs with | nil => rfl | cons b0 bsRest =>
    have hrest : ((bsRest.map (Option.map fun cs ↦ cs.map fun p ↦ (p.1, p.2.map psiTree))).map
        wrapBlock).flatten.map blkToTree =
        (bsRest.map fun b ↦ match b with
          | none => [OrderedTree.node none []]
          | some cs => (cs.map fun p ↦ OrderedTree.node (some p.1) (p.2.map psiTree)) ++
              [OrderedTree.node none []]).flatten := by
      rw [List.map_flatten, List.map_map, List.map_map]; congr 2; funext b
      cases b with
      | none => rfl
      | some cs =>
        simp [wrapBlock, blkToTree, List.map_append, List.map_map, Function.comp_def]
    cases b0 with
    | none =>
      rw [List.map_cons, Option.map_none, encodeBlocks_none, List.map_cons]
      exact congrArg _ (by rw [hrest]; rfl)
    | some cs0 =>
      simp only [encodeBlocks_some, List.map_cons, Option.map_some, List.map_append,
        OrderedTree.node.injEq, true_and]
      have hp1 : ((cs0.map fun p ↦ (p.1, p.2.map psiTree)).partition (·.1 < u)).1 =
          (cs0.partition (·.1 < u)).1.map fun p ↦ (p.1, p.2.map psiTree) := by
        simp [List.partition_eq_filter_filter, List.filter_map]; rfl
      have hp2 : ((cs0.map fun p ↦ (p.1, p.2.map psiTree)).partition (·.1 < u)).2 =
          (cs0.partition (·.1 < u)).2.map fun p ↦ (p.1, p.2.map psiTree) := by
        simp [List.partition_eq_filter_filter, List.filter_map]; rfl
      rw [hp1, hp2, hrest, List.map_map, List.map_map, List.map_map, List.map_map]
      simp [blkToTree, Function.comp_def]

/-- Inverse map `ψ'` from half-edge trees to even-level block trees (`Theorem \ref{thpsi}`). -/
def invPsiTree : OrderedTree (Option ℕ) → EvenBlockTree
  | .node none _ => .node 0 []
  | .node (some u) cs =>
    let xs : List (Option (ℕ × List EvenBlockTree)) :=
      cs.attach.map fun ⟨c, _⟩ ↦ match _hc : c with
        | .node none _ => none
        | .node (some v) sub => some (v, sub.attach.map fun ⟨e, _⟩ ↦ invPsiTree e)
    .node u (decodeBlocks xs)
termination_by t => sizeOf t
decreasing_by exact orderedTree_grandchild_sizeOf_lt ‹c ∈ cs› ‹c = .node (some v) sub› ‹e ∈ sub›

private def heToOpt : OrderedTree (Option ℕ) → Option (ℕ × List EvenBlockTree)
  | .node none _ => none | .node (some v) sub => some (v, sub.map invPsiTree)

private lemma heToOpt_blkToTree (x : Option (ℕ × List (OrderedTree (Option ℕ)))) :
    heToOpt (blkToTree x) = x.map fun q ↦ (q.1, q.2.map invPsiTree) := by cases x <;> rfl

private lemma invPsiTree_node_some_decode (u : ℕ) (cs : List (OrderedTree (Option ℕ))) :
    invPsiTree (.node (some u) cs) = .node u (decodeBlocks (cs.map heToOpt)) := by
  rw [invPsiTree.eq_2]; congr 2; refine list_attach_map_congr fun ⟨c, _⟩ ↦ ?_
  cases c with | node lbl _ => cases lbl with
  | none => rfl | some v => exact congrArg (fun l ↦ some (v, l)) (list_attach_map_congr fun _ ↦ rfl)

@[simp, grind =] theorem invPsiTree_node_none (cs : List (OrderedTree (Option ℕ))) :
    invPsiTree (.node none cs) = .node 0 [] := by rw [invPsiTree.eq_1]

private lemma optCompartments_map_heToOpt :
    ∀ cs : List (OrderedTree (Option ℕ)), (∀ c ∈ cs, c.label = none → c.children = []) →
      optCompartments (cs.map heToOpt) = (halfEdgeCompartments cs).map (List.filterMap heToOpt)
  | [], _ => by simp [optCompartments]
  | .node none sub :: rest, hn => by
    have hsub : sub = [] := hn (.node none sub) (.head _) rfl; subst hsub
    rw [List.map_cons, heToOpt, optCompartments, halfEdgeCompartments_none_leaf_cons,
      List.map_cons, List.filterMap_nil,
      optCompartments_map_heToOpt rest fun d hd ↦ hn d (.tail _ hd)]
  | .node (some v) sub :: rest, hn => by
    rw [List.map_cons, heToOpt, optCompartments, halfEdgeCompartments_some_cons,
      optCompartments_map_heToOpt rest fun d hd ↦ hn d (.tail _ hd)]
    cases h : halfEdgeCompartments rest with
    | nil => exact False.elim (halfEdgeCompartments_ne_nil rest h)
    | cons _ _ =>
      simp only [List.map_cons, List.filterMap_cons_some (rfl : heToOpt (.node (some v) sub) = _)]

private lemma mem_halfEdgeCompartments_isSome :
    ∀ (ys : List (OrderedTree (Option ℕ))), (∀ c ∈ ys, c.label = none → c.children = []) →
      ∀ comp ∈ halfEdgeCompartments ys, ∀ d ∈ comp, d.label.isSome
  | [], _, _, hcomp, _, hd => by
    simp only [halfEdgeCompartments_nil, List.mem_singleton] at hcomp; subst hcomp; cases hd
  | .node none sub :: rest, hn, comp, hcomp, d, hd => by
    have hsub : sub = [] := hn (.node none sub) (.head _) rfl; subst hsub
    rw [halfEdgeCompartments_none_leaf_cons, List.mem_cons] at hcomp
    rcases hcomp with rfl | hrest
    · cases hd
    · exact mem_halfEdgeCompartments_isSome rest (fun e he ↦ hn e (.tail _ he)) comp hrest d hd
  | .node (some v) sub :: rest, hn, comp, hcomp, d, hd => by
    have ih := mem_halfEdgeCompartments_isSome rest fun e he ↦ hn e (.tail _ he)
    rw [halfEdgeCompartments_some_cons] at hcomp
    cases h : halfEdgeCompartments rest with
    | nil => exact False.elim (halfEdgeCompartments_ne_nil rest h)
    | cons c0 _ =>
      rw [h, List.mem_cons] at hcomp; rcases hcomp with rfl | hrest
      · rcases List.mem_cons.mp hd with rfl | hd0
        · rfl
        · exact ih c0 (h ▸ .head _) d hd0
      · exact ih comp (h ▸ .tail _ hrest) d hd

@[simp, grind =] theorem invPsiTree_node_some (u : ℕ) (cs : List (OrderedTree (Option ℕ))) :
    invPsiTree (.node (some u) cs) = .node u (match cs with
      | [] => []
      | _ :: _ =>
        let norm := cs.map fun c ↦ match c with
          | .node none _ => .node none [] | .node (some v) sub => .node (some v) sub
        let p := norm.reverse.span fun c ↦ c.label.isSome
        (halfEdgeCompartments (p.1.reverse ++ p.2.reverse)).dropLast.map fun comp ↦
          match comp with | [] => none | c :: rest => some ((c :: rest).map fun d ↦
            (d.label.getD 0, d.children.map invPsiTree))) := by
  rw [invPsiTree_node_some_decode]; cases cs with | nil => rfl | cons c0 cs0 =>
    let norm : OrderedTree (Option ℕ) → OrderedTree (Option ℕ)
      | .node none _ => .node none [] | .node (some v) sub => .node (some v) sub
    have h_toOpt_norm (l : List (OrderedTree (Option ℕ))) :
        (l.map norm).map heToOpt = l.map heToOpt := by
      rw [List.map_map]; exact List.map_congr_left fun a _ ↦ by rcases a with ⟨_ | v, _⟩ <;> rfl
    have h_pred : Option.isSome ∘ heToOpt = fun c ↦ c.label.isSome :=
      funext fun a ↦ by rcases a with ⟨_ | v, _⟩ <;> rfl
    have hsp (l : List (OrderedTree (Option ℕ))) : (l.map heToOpt).span Option.isSome =
        (((l.map norm).span fun c ↦ c.label.isSome).1.map heToOpt,
         ((l.map norm).span fun c ↦ c.label.isSome).2.map heToOpt) := by
      simp only [List.span_eq_takeWhile_dropWhile]
      rw [← h_toOpt_norm l, List.takeWhile_map, List.dropWhile_map, h_pred]
    have hsp_rev := hsp (c0 :: cs0).reverse; simp only [List.map_reverse] at hsp_rev
    let p := ((c0 :: cs0).map norm).reverse.span fun c ↦ c.label.isSome
    have hcomb : (List.span Option.isSome (List.map heToOpt (c0 :: cs0).reverse)).1.reverse ++
        (List.span Option.isSome (List.map heToOpt (c0 :: cs0).reverse)).2.reverse =
        (p.1.reverse ++ p.2.reverse).map heToOpt := by
      rw [List.map_reverse, hsp_rev]
      change (p.1.map heToOpt).reverse ++ (p.2.map heToOpt).reverse = _
      simp only [← List.map_reverse, List.map_append]
    have hys_none : ∀ d ∈ p.1.reverse ++ p.2.reverse, d.label = none → d.children = [] := by
      intro d hd hdl
      have hp_eq : p.1 ++ p.2 = ((c0 :: cs0).map norm).reverse := by
        simp only [p, List.span_eq_takeWhile_dropWhile, List.takeWhile_append_dropWhile]
      have hd_mem : d ∈ (c0 :: cs0).map norm := by
        rw [← List.mem_reverse, ← hp_eq, List.mem_append]
        simpa [List.mem_reverse] using List.mem_append.mp hd
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hd_mem; rcases c with ⟨_ | v, _⟩ <;> simp_all [norm]
    rw [List.map_cons, decodeBlocks]; dsimp only; change EvenBlockTree.node u _ = _
    rw [← List.map_cons (f := heToOpt), ← List.map_reverse, hcomb,
      optCompartments_map_heToOpt _ hys_none, ← List.map_dropLast, List.map_map]
    congr 1; refine List.map_congr_left fun comp hcomp ↦ ?_
    have hcomp_some :=
      mem_halfEdgeCompartments_isSome _ hys_none comp (List.mem_of_mem_dropLast hcomp)
    have hfm : comp.filterMap heToOpt =
        comp.map fun d ↦ (d.label.getD 0, d.children.map invPsiTree) := by
      clear hcomp; induction comp with | nil => rfl | cons d rest ihc =>
        rcases d with ⟨_ | v, sub⟩
        · have := hcomp_some (.node none sub) (.head _); simp at this
        · rw [List.filterMap_cons_some (rfl : heToOpt (.node (some _) sub) = _), List.map_cons]
          exact congrArg _ (ihc fun x hx ↦ hcomp_some x (.tail _ hx))
    simp only [Function.comp_apply, optToBlock, hfm]; cases comp <;> rfl

private lemma encodeBlocks_perm_flatten_uncond {α : Type*} (u : ℕ)
    (bs : List (Option (List (ℕ × α)))) :
    (encodeBlocks u bs).Perm (bs.map wrapBlock).flatten := by
  cases bs with | nil => rfl | cons b0 bsRest => cases b0 with
  | none => simp [encodeBlocks, wrapBlock]
  | some cs0 =>
    rw [encodeBlocks_some, List.map_cons, List.flatten_cons, wrapBlock]
    have hp := (partition_perm (fun q : ℕ × α ↦ decide (q.1 < u)) cs0).map some
    rw [List.map_append] at hp
    refine List.perm_append_comm.trans ?_; simp only [List.append_assoc]
    rw [← List.append_assoc]; exact hp.append (List.Perm.refl _)

private lemma encodeBlocks_map_snd {α β : Type*} (u : ℕ) (f : α → β) :
    ∀ bs : List (Option (List (ℕ × α))),
      (encodeBlocks u bs).map (Option.map fun q ↦ (q.1, f q.2)) =
        encodeBlocks u (bs.map (Option.map fun cs ↦ cs.map fun q ↦ (q.1, f q.2)))
  | [] => rfl
  | none :: bsRest => by
    rw [encodeBlocks_none, List.map_cons, Option.map_none, List.map_cons, Option.map_none,
      encodeBlocks_none, List.map_flatten, List.map_map, List.map_map]
    congr 2; exact List.map_congr_left fun b _ ↦ by
      cases b with | none => rfl | some _ => simp [wrapBlock, List.map_map]
  | some cs0 :: bsRest => by
    simp only [encodeBlocks_some, List.map_cons, Option.map_some, List.map_append,
      Option.map_none, List.map_flatten, List.map_map, List.partition_eq_filter_filter,
      List.filter_map]
    have hrest : (bsRest.map (List.map (Option.map fun q ↦ (q.1, f q.2)) ∘ wrapBlock)).flatten =
        (bsRest.map (wrapBlock ∘ Option.map fun cs ↦
          cs.map fun q ↦ (q.1, f q.2))).flatten := by
      congr 1; exact List.map_congr_left fun b _ ↦ by
        cases b with | none => rfl | some _ => simp [wrapBlock, List.map_map]
    rw [hrest]; rfl

private lemma sum_blockCount_decode {α : Type*} (f : α → ℕ) :
    ∀ bs : List (Option (List (ℕ × α))),
      bs.length + (bs.map (Option.elim · 0 fun cs ↦ (cs.map (f ∘ Prod.snd)).sum)).sum =
      ((bs.map wrapBlock).flatten.map (Option.elim · 1 (f ∘ Prod.snd))).sum
  | [] => by simp
  | none :: rest => by
    have ih := sum_blockCount_decode f rest
    simp [wrapBlock] at ih ⊢; omega
  | some cs :: rest => by
    have ih := sum_blockCount_decode f rest
    simp [wrapBlock, List.map_map, Function.comp_def] at ih ⊢; omega

private lemma sum_evenLabels_decode {α : Type*} (f : α → Multiset ℕ) :
    ∀ bs : List (Option (List (ℕ × α))),
      (bs.map (Option.elim · (0 : Multiset ℕ) fun cs ↦
        (cs.map fun p ↦ p.1 ::ₘ f p.2).sum)).sum =
      ((bs.map wrapBlock).flatten.map
        (Option.elim · (0 : Multiset ℕ) fun p ↦ p.1 ::ₘ f p.2)).sum
  | [] => by simp
  | none :: rest => by simp [wrapBlock, sum_evenLabels_decode f rest]
  | some cs :: rest => by
    simp [wrapBlock, List.map_map, Function.comp_def, sum_evenLabels_decode f rest]

private lemma psiTree_label (t : EvenBlockTree) : (psiTree t).label = some t.label := by
  cases t; rw [psiTree_node_encode, OrderedTree.label_node, EvenBlockTree.label_node]

private lemma psiTree_evenLabelsMultiset (t : EvenBlockTree) :
    ((psiTree t).preOrderLabels.filterMap id : Multiset ℕ) = t.evenLabelsMultiset := by
  induction t with | node u bs ih =>
    rw [psiTree_node_encode, OrderedTree.preOrderLabels_node,
      List.filterMap_cons_some (f := id) rfl, ← Multiset.cons_coe,
      EvenBlockTree.evenLabelsMultiset_node]; congr 1
    have hperm := encodeBlocks_perm_flatten_uncond u
      (bs.map (Option.map fun cs ↦ cs.map fun p ↦ (p.1, p.2.map psiTree)))
    rw [Multiset.coe_eq_coe.mpr
      ((List.Perm.flatten ((hperm.map blkToTree).map OrderedTree.preOrderLabels)).filterMap id)]
    simp only [List.map_flatten, List.flatten_flatten, List.map_map]
    rw [coe_filterMap_id_flatten_map]; congr 1; refine List.map_congr_left fun b hb ↦ ?_
    cases b with
    | none => simp [wrapBlock, blkToTree]
    | some cs =>
      simp only [Function.comp_def, Option.map_some, wrapBlock, blkToTree, List.map_append,
        List.flatten_append, List.filterMap_append, ← Multiset.coe_add, List.map_singleton,
        List.flatten_singleton, OrderedTree.preOrderLabels_leaf,
        List.filterMap_cons_none (f := id) rfl, List.filterMap_nil, Multiset.coe_nil, add_zero,
        List.map_map, coe_filterMap_id_flatten_map]
      congr 1; refine List.map_congr_left fun p hp ↦ ?_
      simp only [OrderedTree.preOrderLabels_node, List.filterMap_cons_some (f := id) rfl,
        ← Multiset.cons_coe, List.map_map, coe_filterMap_id_flatten_map]
      congr 2; exact List.map_congr_left fun e he ↦ ih cs hb p hp e he

private lemma halfEdgeCount_psiTree (t : EvenBlockTree) :
    halfEdgeCount (psiTree t) = t.blockCount := by
  induction t with | node u bs ih =>
    rw [psiTree_node_encode, halfEdgeCount_node, ite_eq_right_iff.mpr (by simp), zero_add,
      EvenBlockTree.blockCount_node]
    have hperm := encodeBlocks_perm_flatten_uncond u
      (bs.map (Option.map fun cs ↦ cs.map fun p ↦ (p.1, p.2.map psiTree)))
    rw [((hperm.map blkToTree).map halfEdgeCount).sum_eq]
    simp only [List.map_flatten, List.sum_flatten, List.map_map]
    rw [← list_sum_map_one_add bs fun b ↦ Option.elim b 0 fun cs : List (ℕ × List EvenBlockTree) ↦
      (cs.map fun p ↦ (p.2.map EvenBlockTree.blockCount).sum).sum]
    congr 1; refine List.map_congr_left fun b hb ↦ ?_
    cases b with
    | none => simp [wrapBlock, blkToTree]
    | some cs =>
      simp only [Function.comp_def, Option.map_some, wrapBlock, blkToTree, List.map_append,
        List.sum_append, List.map_singleton, List.sum_singleton, halfEdgeCount_none_leaf,
        List.map_map, Nat.add_comm]
      congr 1; congr 1; refine List.map_congr_left fun p hp ↦ ?_
      simp only [halfEdgeCount_node, reduceCtorEq, ↓reduceIte, zero_add, List.map_map]
      congr 1; exact List.map_congr_left fun e he ↦ ih cs hb p hp e he

private def IsValidBlockSubtree (M : Multiset ℕ) : EvenBlockTree → Prop
  | EvenBlockTree.node u bs => HasValidBlockLevels M (.node u bs) ∧
    (((EvenBlockTree.node u bs).evenLabelsMultiset.erase u : Multiset ℕ) ≤ M) ∧
    (∀ cs, some cs ∈ bs → ∀ p ∈ cs, p.1 ≠ u)

private lemma isValidBlockSubtree_of_isBlockTree {M : Multiset ℕ} {m : ℕ} {t : EvenBlockTree}
    (ht : IsBlockTree M m t) : IsValidBlockSubtree M t := by
  obtain ⟨_, hlbl, hev, _, hval⟩ := isBlockTree_iff.mp ht
  cases t with | node u bs =>
    rw [EvenBlockTree.label_node] at hlbl; subst hlbl
    refine ⟨hval, by rw [hev, Multiset.erase_cons_head], fun cs hcs p hp ↦ ?_⟩
    have := ((hasValidBlockLevels_node M 0 bs).mp hval (some cs) hcs cs rfl).2.2 p hp |>.1
    omega

private lemma length_sub_one_add_le_sum {α : Type*} {xs : List α} {f : α → ℕ}
    (hf : ∀ d ∈ xs, 1 ≤ f d) {e : α} (he : e ∈ xs) : xs.length - 1 + f e ≤ (xs.map f).sum := by
  induction xs with
  | nil => cases he
  | cons d ds ih =>
    rcases List.mem_cons.mp he with rfl | he_ds
    · have := length_le_sum_count_of_one_le (xs := ds) (f := f) fun x hx ↦ hf x (.tail _ hx)
      simp; omega
    · have := hf d (.head _); have := ih (fun x hx ↦ hf x (.tail _ hx)) he_ds; simp at *; omega

private lemma isValidBlockSubtree_child {M : Multiset ℕ} {u : ℕ}
    {bs : List (Option (List (ℕ × List EvenBlockTree)))}
    (h : IsValidBlockSubtree M (.node u bs)) {cs : List (ℕ × List EvenBlockTree)}
    (hcs : some cs ∈ bs) {p : ℕ × List EvenBlockTree} (hp : p ∈ cs) {e : EvenBlockTree}
    (he : e ∈ p.2) : IsValidBlockSubtree M e := by
  classical obtain ⟨hval, hsub, _⟩ := h
  have hp_spec := ((hasValidBlockLevels_node M u bs).mp hval (some cs) hcs cs rfl).2.2 p hp
  have he_spec := hp_spec.2.2 e he
  have hp_mult_le : p.1 ::ₘ (p.2.map EvenBlockTree.evenLabelsMultiset).sum ≤ M :=
    ((List.le_sum_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)).trans
      (List.le_sum_of_mem (List.mem_map.mpr ⟨some cs, hcs, rfl⟩))).trans
      (by simpa [EvenBlockTree.evenLabelsMultiset_node] using hsub)
  have he_mult_le : e.evenLabelsMultiset ≤ M := (List.le_sum_of_mem
    (List.mem_map.mpr ⟨e, he, rfl⟩)).trans ((Multiset.le_cons_self _ p.1).trans hp_mult_le)
  cases he_eq : e with | node v bs_e =>
    have hv : v = p.1 := by rw [he_eq, EvenBlockTree.label_node] at he_spec; exact he_spec.1
    dsimp only [IsValidBlockSubtree]; rw [← he_eq]
    refine ⟨he_spec.2, (Multiset.erase_le v _).trans he_mult_le, fun cs' hcs' q hq heq ↦ ?_⟩
    have hcnt_le := Multiset.count_le_of_le p.1 hp_mult_le
    rw [Multiset.count_cons_self, count_list_sum_multiset, List.map_map] at hcnt_le
    have hsum_ge := length_sub_one_add_le_sum (xs := p.2)
      (f := fun d ↦ d.evenLabelsMultiset.count p.1) (fun d hd ↦ by
        have hdl := (hp_spec.2.2 d hd).1; cases d; rw [EvenBlockTree.label_node] at hdl
        subst hdl; rw [EvenBlockTree.evenLabelsMultiset_node, Multiset.count_cons_self]; omega) he
    have he_cnt : e.evenLabelsMultiset.count p.1 = 1 + (e.evenLabelsMultiset.erase p.1).count p.1 :=
      by rw [he_eq, hv, EvenBlockTree.evenLabelsMultiset_node, Multiset.erase_cons_head,
        Multiset.count_cons_self]; omega
    have hp_pos : 1 ≤ M.count p.1 :=
      Multiset.count_pos.mpr (Multiset.mem_of_le hp_mult_le (Multiset.mem_cons_self _ _))
    have h_zero : (e.evenLabelsMultiset.erase p.1).count p.1 = 0 := by
      have hlen := hp_spec.2.1; simp only [Function.comp_def] at hcnt_le; omega
    have hmem_e : q.1 ∈ e.evenLabelsMultiset.erase p.1 := by
      rw [he_eq, hv, EvenBlockTree.evenLabelsMultiset_node, Multiset.erase_cons_head]
      exact Multiset.mem_of_le ((List.le_sum_of_mem (List.mem_map.mpr ⟨q, hq, rfl⟩)).trans
        (List.le_sum_of_mem (List.mem_map.mpr ⟨some cs', hcs', rfl⟩)))
        (Multiset.mem_cons_self _ _)
    have hpos_q := Multiset.count_pos.mpr hmem_e; rw [heq, hv] at hpos_q; omega

private lemma halfEdgeCompartments_map_blkToTree
    (xs : List (Option (ℕ × List (OrderedTree (Option ℕ))))) :
    halfEdgeCompartments (xs.map blkToTree) =
      (optCompartments xs).map (List.map fun q ↦ .node (some q.1) q.2) := by
  induction xs with
  | nil => simp [optCompartments]
  | cons x rest ih => cases x with
    | none => simp [blkToTree, optCompartments, ih]
    | some q =>
      rw [List.map_cons, blkToTree, halfEdgeCompartments_some_cons, ih, optCompartments]
      cases h : optCompartments rest with
      | nil => exact False.elim (optCompartments_ne_nil rest h) | cons _ _ => rfl

private lemma filterMap_label_map_node (comp : List (ℕ × List (OrderedTree (Option ℕ)))) :
    (comp.map fun q ↦ OrderedTree.node (some q.1) q.2).filterMap OrderedTree.label =
      comp.map Prod.fst := by
  induction comp with
  | nil => rfl
  | cons q qs ih =>
    rw [List.map_cons, List.filterMap_cons_some (f := OrderedTree.label) rfl, List.map_cons, ih]

private lemma isValidHalfEdgeChildren_encodeBlocks (u : ℕ)
    (bs : List (Option (List (ℕ × List (OrderedTree (Option ℕ))))))
    (hpw : ∀ cs, some cs ∈ bs → (cs.map Prod.fst).Pairwise (· < ·))
    (hne : ∀ cs, some cs ∈ bs → ∀ q ∈ cs, q.1 ≠ u) :
    IsValidHalfEdgeChildren u ((encodeBlocks u bs).map blkToTree) := by
  rw [isValidHalfEdgeChildren_iff]; refine ⟨fun c hc hcl ↦ ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
    cases x with | none => rfl | some _ => simp [blkToTree] at hcl
  · rw [halfEdgeCompartments_map_blkToTree]
    intro comp hcomp; obtain ⟨comp0, hcomp0, rfl⟩ := List.mem_map.mp hcomp
    rw [filterMap_label_map_node]
    cases bs with
    | nil =>
      simp only [encodeBlocks, optCompartments, List.mem_singleton] at hcomp0; subst hcomp0; simp
    | cons b0 bsRest => cases b0 with
      | none =>
        simp only [encodeBlocks, optCompartments] at hcomp0
        rw [← List.append_nil (bsRest.map _).flatten, flatten_restOut_optCompartments,
          optCompartments] at hcomp0
        rcases List.mem_cons.mp hcomp0 with rfl | hrest
        · simp
        · rcases List.mem_append.mp hrest with hm | hnil
          · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
            cases b with | none => simp | some cs => exact hpw cs (.tail _ hb)
          · rw [List.mem_singleton.mp hnil]; simp
      | some cs0 =>
        simp only [encodeBlocks] at hcomp0; have hpw0 := hpw cs0 (.head _)
        rw [List.append_assoc, List.append_assoc, List.singleton_append,
          optCompartments_map_some_append, optCompartments, flatten_restOut_optCompartments,
          optCompartments_map_some] at hcomp0
        rcases List.mem_cons.mp hcomp0 with rfl | hrest
        · rw [List.append_nil, List.partition_eq_filter_filter]
          exact hpw0.sublist (List.filter_sublist.map _)
        · rcases List.mem_append.mp hrest with hm | hlt
          · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
            cases b with | none => simp | some cs => exact hpw cs (.tail _ hb)
          · rw [List.mem_singleton.mp hlt, List.partition_eq_filter_filter]
            exact hpw0.sublist (List.filter_sublist.map _)
  · intro c hc v hv; cases bs with | nil => simp [encodeBlocks] at hc | cons b0 bsRest =>
    cases b0 with
    | none =>
      simp only [encodeBlocks, List.map_cons, blkToTree, List.head?_cons,
        Option.mem_def, Option.some.injEq] at hc; subst hc; simp at hv
    | some cs0 =>
      simp only [encodeBlocks] at hc; cases hgt : (cs0.partition (·.1 < u)).2 with
      | nil =>
        rw [hgt] at hc; simp only [List.map_nil, List.nil_append, List.map_cons,
          List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq, blkToTree] at hc
        subst hc; simp at hv
      | cons q _ =>
        rw [hgt] at hc; simp only [List.map_append, List.map_cons, List.cons_append,
          List.head?_cons, Option.mem_def, Option.some.injEq] at hc; subst hc
        simp only [blkToTree, OrderedTree.label_node, Option.some.injEq] at hv; subst hv
        have hq : q ∈ (cs0.partition (·.1 < u)).2 := hgt ▸ .head _
        rw [List.partition_eq_filter_filter, List.mem_filter] at hq
        have hq_ne := hne cs0 (.head _) q hq.1
        simp only [Function.comp_apply, Bool.not_eq_true', decide_eq_false_iff_not] at hq; omega
  · intro c hc v hv; cases bs with | nil => simp [encodeBlocks] at hc | cons b0 bsRest =>
    have end_none : ∀ pref, ((pref ++ [none]).map blkToTree).getLast? = some c → False := by
      intro pref hget; rw [List.map_append, List.map_singleton,
        List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton,
        Option.some.injEq] at hget; subst hget; simp [blkToTree] at hv
    cases b0 with
    | none =>
      obtain hnil | ⟨p, hp⟩ := restOut_eq_nil_or_ends_none bsRest
      · simp only [encodeBlocks, hnil, List.map_cons, List.map_nil, List.getLast?_singleton,
          Option.mem_def, Option.some.injEq, blkToTree] at hc; subst hc; simp at hv
      · simp only [encodeBlocks] at hc
        exact False.elim (end_none (none :: p) (by simpa [hp, List.cons_append] using hc))
    | some cs0 =>
      simp only [encodeBlocks] at hc; cases hlt : (cs0.partition (·.1 < u)).1 with
      | nil =>
        rw [hlt, List.map_nil, List.append_nil] at hc
        obtain hnil | ⟨p, hp⟩ := restOut_eq_nil_or_ends_none bsRest
        · simp only [hnil, List.append_nil] at hc
          exact False.elim (end_none ((cs0.partition (·.1 < u)).2.map some) hc)
        · rw [hp, ← List.append_assoc] at hc
          exact False.elim (end_none ((cs0.partition (·.1 < u)).2.map some ++ [none] ++ p) hc)
      | cons q qs =>
        rw [hlt, List.map_append, List.getLast?_append_of_ne_nil _ (by simp), List.map_map,
          List.getLast?_map, List.getLast?_eq_some_getLast (by simp)] at hc
        simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hc; subst hc
        simp only [Function.comp_apply, blkToTree, OrderedTree.label_node,
          Option.some.injEq] at hv; subst hv
        have hm : (q :: qs).getLast (List.cons_ne_nil q qs) ∈ (cs0.partition (·.1 < u)).1 := by
          rw [hlt]; exact List.getLast_mem (List.cons_ne_nil q qs)
        rw [List.partition_eq_filter_filter, List.mem_filter] at hm; simpa using hm.2

private lemma psiTree_aux (M : Multiset ℕ) :
    ∀ t : EvenBlockTree, IsValidBlockSubtree M t →
      HasValidHalfEdgeLevels M false (psiTree t) ∧ invPsiTree (psiTree t) = t := by
  intro t; induction t with | node u bs ih =>
    intro ht; have hval := ht.1
    have ih' : ∀ cs, some cs ∈ bs → ∀ p ∈ cs, ∀ e ∈ p.2,
        HasValidHalfEdgeLevels M false (psiTree e) ∧ invPsiTree (psiTree e) = e :=
      fun cs hcs p hp e he ↦ ih cs hcs p hp e he (isValidBlockSubtree_child ht hcs hp he)
    let bsMapped := bs.map (Option.map fun cs ↦ cs.map fun p ↦ (p.1, p.2.map psiTree))
    let enc := encodeBlocks u bsMapped
    have hpsi := psiTree_node_encode u bs
    have hperm := encodeBlocks_perm_flatten_uncond u bsMapped
    have hvalid_children : ∀ c ∈ enc.map blkToTree, HasValidHalfEdgeLevels M true c := by
      intro c hc; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
      cases x with | none => exact hasValidHalfEdgeLevels_true_none_leaf M | some q =>
        obtain ⟨l_out, hl_out, hq_out⟩ := List.mem_flatten.mp (hperm.mem_iff.mp hx)
        obtain ⟨b, hb_mem, rfl⟩ := List.mem_map.mp hl_out
        cases b with
        | none => simp [wrapBlock] at hq_out
        | some cs_m =>
          simp only [wrapBlock, List.mem_append, List.mem_map, List.mem_singleton,
            Option.some.injEq, reduceCtorEq, or_false] at hq_out
          obtain ⟨q', hq', rfl⟩ := hq_out; obtain ⟨b0, hb0_mem, hb0_eq⟩ := List.mem_map.mp hb_mem
          cases b0 with | none => simp at hb0_eq | some cs0 =>
            simp only [Option.map_some, Option.some.injEq] at hb0_eq; subst hb0_eq
            obtain ⟨p, hp_mem, rfl⟩ := List.mem_map.mp hq'
            have hspec := ((hasValidBlockLevels_node M u bs).mp hval (some cs0)
              hb0_mem cs0 rfl).2.2 p hp_mem
            dsimp only [blkToTree]; rw [hasValidHalfEdgeLevels_true_some]
            refine ⟨hspec.1, by simp [hspec.2.1], fun d hd ↦ ?_⟩
            obtain ⟨e, he_mem, rfl⟩ := List.mem_map.mp hd
            exact ⟨by rw [psiTree_label, (hspec.2.2 e he_mem).1],
              (ih' cs0 hb0_mem p hp_mem e he_mem).1⟩
    have hbsM_mem : ∀ cs, some cs ∈ bsMapped →
        ∃ cs0, some cs0 ∈ bs ∧ cs = cs0.map fun p ↦ (p.1, p.2.map psiTree) := by
      intro cs hcs; obtain ⟨b, hb, hbm⟩ := List.mem_map.mp hcs
      cases b with | none => simp at hbm | some cs0 =>
        simp only [Option.map_some, Option.some.injEq] at hbm; exact ⟨cs0, hb, hbm.symm⟩
    have hvalid_isv := isValidHalfEdgeChildren_encodeBlocks u bsMapped
      (fun cs hcs ↦ let ⟨cs0, hb, hbm⟩ := hbsM_mem cs hcs; by
        rw [hbm, List.map_map]; simpa [Function.comp_def] using
          ((hasValidBlockLevels_node M u bs).mp hval (some cs0) hb cs0 rfl).2.1)
      (fun cs hcs q hq ↦ let ⟨cs0, hb, hbm⟩ := hbsM_mem cs hcs; by
        rw [hbm, List.mem_map] at hq; obtain ⟨p0, hp0, rfl⟩ := hq; exact ht.2.2 cs0 hb p0 hp0)
    have hinv_eq : invPsiTree (psiTree (.node u bs)) = .node u bs := by
      rw [hpsi, invPsiTree_node_some_decode]
      have h_map_sub : bsMapped.map (Option.map fun cs ↦
          cs.map fun q ↦ (q.1, q.2.map invPsiTree)) = bs := by
        simp only [bsMapped, List.map_map]; conv_rhs => rw [← List.map_id bs]
        refine List.map_congr_left fun b hb ↦ ?_
        cases b with | none => rfl | some cs0 =>
          simp only [Function.comp_apply, Option.map_some, id_eq, List.map_map, Option.some.injEq]
          conv_rhs => rw [← List.map_id cs0]
          refine List.map_congr_left fun p hp ↦ ?_
          simp only [Function.comp_apply, List.map_map, id_eq]
          have hsub : p.2.map (invPsiTree ∘ psiTree) = p.2 :=
            (List.map_congr_left (f := invPsiTree ∘ psiTree) (g := id) fun e he ↦
              (ih' cs0 hb p hp e he).2).trans (List.map_id p.2)
          rw [hsub]
      have hmap_back : (enc.map blkToTree).map heToOpt = encodeBlocks u bs := by
        rw [List.map_map, ← h_map_sub, ← encodeBlocks_map_snd u (List.map invPsiTree) bsMapped]
        exact List.map_congr_left fun x _ ↦ heToOpt_blkToTree x
      rw [hmap_back]; congr 1; exact decodeBlocks_encodeBlocks u bs fun cs hcs ↦
        let h := (hasValidBlockLevels_node M u bs).mp hval (some cs) hcs cs rfl; ⟨h.1, h.2.1⟩
    exact ⟨by rw [hpsi, hasValidHalfEdgeLevels_false_some]; exact ⟨hvalid_isv, hvalid_children⟩,
      hinv_eq⟩

/-- `psiTree` sends every `BlockTree M m` into `HalfEdgeTree M m`. -/
theorem isHalfEdgeTree_psiTree {M : Multiset ℕ} {m : ℕ} {t : EvenBlockTree}
    (ht : IsBlockTree M m t) : IsHalfEdgeTree M m (psiTree t) := by
  obtain ⟨hM, hlbl, hev, hcnt, _⟩ := isBlockTree_iff.mp ht; rw [isHalfEdgeTree_iff]
  exact ⟨hM, by rw [psiTree_label, hlbl], by rw [psiTree_evenLabelsMultiset, hev],
    by rw [halfEdgeCount_psiTree, hcnt],
    (psiTree_aux M t (isValidBlockSubtree_of_isBlockTree ht)).1⟩

/-- Inverse identity `invPsiTree (psiTree t) = t` for every `t : BlockTree M m`. -/
theorem invPsiTree_psiTree_eq {M : Multiset ℕ} {m : ℕ} {t : EvenBlockTree}
    (ht : IsBlockTree M m t) : invPsiTree (psiTree t) = t :=
  (psiTree_aux M t (isValidBlockSubtree_of_isBlockTree ht)).2

private abbrev InvPsiSpec (M : Multiset ℕ) (t : OrderedTree (Option ℕ)) : Prop :=
  (∀ l : ℕ, t.label = some l → (invPsiTree t).label = l) ∧
  (invPsiTree t).evenLabelsMultiset = (t.preOrderLabels.filterMap id : Multiset ℕ) ∧
  (invPsiTree t).blockCount = halfEdgeCount t ∧ HasValidBlockLevels M (invPsiTree t) ∧
  psiTree (invPsiTree t) = t

private lemma invPsiTree_aux (M : Multiset ℕ) :
    ∀ t : OrderedTree (Option ℕ), HasValidHalfEdgeLevels M false t → InvPsiSpec M t
  | .node none cs, ht => False.elim ((hasValidHalfEdgeLevels_false_none M cs).mp ht)
  | .node (some u) cs, ht => by
    obtain ⟨hisv, hval_cs⟩ := (hasValidHalfEdgeLevels_false_some M u cs).mp ht
    obtain ⟨hNone, hComp, hHead, hLast⟩ := isValidHalfEdgeChildren_iff.mp hisv
    have ih (c) (hc : c ∈ cs) (v sub) (hceq : c = .node (some v) sub) (e) (he : e ∈ sub) :
        InvPsiSpec M e := invPsiTree_aux M e (by
      have hvc := hval_cs c hc; rw [hceq, hasValidHalfEdgeLevels_true_some] at hvc
      exact (hvc.2.2 e he).2)
    let xs := cs.map heToOpt
    have hfm_fst (comp : List (OrderedTree (Option ℕ))) :
        (comp.filterMap heToOpt).map Prod.fst = comp.filterMap OrderedTree.label := by
      induction comp with
      | nil => rfl
      | cons c rest ihc =>
        rcases c with ⟨_ | v, sub'⟩
        · rw [List.filterMap_cons_none (f := heToOpt) rfl,
            List.filterMap_cons_none (f := OrderedTree.label) rfl, ihc]
        · rw [List.filterMap_cons_some (f := heToOpt) rfl,
            List.filterMap_cons_some (f := OrderedTree.label) rfl,
            List.map_cons, ihc]
    have hpw_xs : ∀ comp ∈ optCompartments xs, (comp.map Prod.fst).Pairwise (· < ·) := by
      intro comp hc; rw [optCompartments_map_heToOpt cs hNone, List.mem_map] at hc
      obtain ⟨comp', hc', rfl⟩ := hc; rw [hfm_fst]; exact hComp comp' hc'
    have hhd_xs : ∀ x ∈ xs.head?, ∀ p, x = some p → u < p.1 := by
      intro x hx p hxp; cases cs with | nil => simp [xs] at hx | cons c0 _ =>
        simp only [xs, List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hx
        rcases c0 with ⟨_ | v, _⟩
        · simp [← hx, heToOpt] at hxp
        · simp only [← hx, heToOpt, Option.some.injEq] at hxp
          rw [← congrArg Prod.fst hxp]; exact hHead _ rfl v rfl
    have hlt_xs : ∀ x ∈ xs.getLast?, ∀ p, x = some p → p.1 < u := by
      intro x hx p hxp; cases hcs_eq : cs with | nil => simp [xs, hcs_eq] at hx | cons c0 rest =>
        have hne : cs ≠ [] := hcs_eq ▸ List.cons_ne_nil c0 rest
        rw [List.getLast?_map, List.getLast?_eq_some_getLast hne] at hx
        simp only [Option.mem_def, Option.map_some, Option.some.injEq] at hx
        rcases hgl : cs.getLast hne with ⟨_ | v, _⟩
        · simp [← hx, hgl, heToOpt] at hxp
        · simp only [← hx, hgl, heToOpt, Option.some.injEq] at hxp
          exact (congrArg Prod.fst hxp) ▸
            hLast _ (List.getLast?_eq_some_getLast hne) v (by rw [hgl]; rfl)
    obtain ⟨henc_dec, hdec_pw⟩ := decodeBlocks_encodeBlocks_valid u xs hpw_xs hhd_xs hlt_xs
    have hinv_eq := invPsiTree_node_some_decode u cs
    have hperm_enc : xs.Perm ((decodeBlocks xs).map wrapBlock).flatten := by
      conv_lhs => rw [← henc_dec]
      exact encodeBlocks_perm_flatten_uncond u (decodeBlocks xs)
    have hpsi_inv : psiTree (invPsiTree (.node (some u) cs)) = .node (some u) cs := by
      rw [hinv_eq, psiTree_node_encode]; congr 1
      rw [← encodeBlocks_map_snd u (List.map psiTree) (decodeBlocks xs), henc_dec]
      dsimp only [xs]
      rw [List.map_map, List.map_map]
      conv_rhs => rw [← List.map_id cs]
      refine List.map_congr_left fun c hc ↦ ?_
      cases hc_eq : c with | node lbl' sub' => cases lbl' with
      | none =>
        have hsub' : sub' = [] := hNone (.node none sub') (hc_eq ▸ hc) rfl
        subst hsub'; rfl
      | some v =>
        simp only [Function.comp_apply, heToOpt, Option.map_some, blkToTree, List.map_map]
        congr 1; conv_rhs => rw [← List.map_id sub']
        exact List.map_congr_left fun e he ↦ (ih c hc v sub' hc_eq e he).2.2.2.2
    have hev_eq : (invPsiTree (.node (some u) cs)).evenLabelsMultiset =
        ((OrderedTree.node (some u) cs).preOrderLabels.filterMap id : Multiset ℕ) := by
      rw [hinv_eq, EvenBlockTree.evenLabelsMultiset_node, OrderedTree.preOrderLabels_node,
        List.filterMap_cons_some (f := id) rfl, ← Multiset.cons_coe]; congr 1
      have h_sum : ((cs.map OrderedTree.preOrderLabels).flatten.filterMap id : Multiset ℕ) =
          (xs.map (Option.elim · (0 : Multiset ℕ) fun p ↦
            p.1 ::ₘ (p.2.map EvenBlockTree.evenLabelsMultiset).sum)).sum := by
        rw [coe_filterMap_id_flatten_map]; congr 1; simp only [xs, List.map_map]
        refine List.map_congr_left fun c hc ↦ ?_
        cases hc_eq : c with | node lbl' sub' => cases lbl' with
        | none =>
          have hsub' : sub' = [] := hNone (.node none sub') (hc_eq ▸ hc) rfl
          subst hsub'; simp [heToOpt]
        | some v =>
          simp only [heToOpt, Function.comp_apply, OrderedTree.preOrderLabels_node,
            List.filterMap_cons_some (f := id) rfl, ← Multiset.cons_coe, Option.elim_some,
            List.map_map, coe_filterMap_id_flatten_map]
          congr 2; exact List.map_congr_left fun e he ↦
            (ih (.node (some v) sub') (hc_eq ▸ hc) v sub' rfl e he).2.1.symm
      rw [h_sum, (hperm_enc.map _).sum_eq, ← sum_evenLabels_decode
        (fun l : List EvenBlockTree ↦ (l.map EvenBlockTree.evenLabelsMultiset).sum)]
    have hcnt_eq : (invPsiTree (.node (some u) cs)).blockCount =
        halfEdgeCount (.node (some u) cs) := by
      rw [hinv_eq, EvenBlockTree.blockCount_node, halfEdgeCount_node,
        ite_eq_right_iff.mpr (by simp), zero_add]
      have h_sum : (cs.map halfEdgeCount).sum =
          (xs.map (Option.elim · 1 fun p ↦ (p.2.map EvenBlockTree.blockCount).sum)).sum := by
        simp only [xs, List.map_map]; congr 1; refine List.map_congr_left fun c hc ↦ ?_
        cases hc_eq : c with | node lbl' sub' => cases lbl' with
        | none =>
          have hsub' : sub' = [] := hNone (.node none sub') (hc_eq ▸ hc) rfl
          subst hsub'; simp [heToOpt]
        | some v =>
          simp only [Function.comp_apply, heToOpt, Option.elim_some, halfEdgeCount_node,
            List.map_map, reduceCtorEq, ↓reduceIte, zero_add]
          congr 1; exact List.map_congr_left fun e he ↦
            (ih (.node (some v) sub') (hc_eq ▸ hc) v sub' rfl e he).2.2.1.symm
      have hb := sum_blockCount_decode
        (fun l : List EvenBlockTree ↦ (l.map EvenBlockTree.blockCount).sum) (decodeBlocks xs)
      simp only [Function.comp_def] at hb; rw [h_sum, (hperm_enc.map _).sum_eq, ← hb]
    have hval_blk : HasValidBlockLevels M (invPsiTree (.node (some u) cs)) := by
      rw [hinv_eq, hasValidBlockLevels_node]; intro blk hblk bs_c hbe; subst hbe
      obtain ⟨hne_b, hpw_b⟩ := hdec_pw bs_c hblk; refine ⟨hne_b, hpw_b, fun p hp ↦ ?_⟩
      have hp_xs : some p ∈ xs := hperm_enc.symm.mem_iff.mp (List.mem_flatten.mpr
        ⟨wrapBlock (some bs_c), List.mem_map.mpr ⟨some bs_c, hblk, rfl⟩,
          List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)⟩)
      obtain ⟨c, hc, hcp⟩ := List.mem_map.mp hp_xs
      cases hc_eq : c with | node lbl' sub' => cases lbl' with
      | none => simp [heToOpt, hc_eq] at hcp
      | some v =>
        simp only [heToOpt, hc_eq, Option.some.injEq] at hcp
        have hvc := hval_cs c hc; rw [hc_eq, hasValidHalfEdgeLevels_true_some] at hvc
        have hv1 : v = p.1 := congrArg Prod.fst hcp
        have hp2 : sub'.map invPsiTree = p.2 := congrArg Prod.snd hcp
        refine ⟨hv1 ▸ hvc.1, by rw [← hp2, List.length_map, hvc.2.1, hv1], fun e he ↦ ?_⟩
        rw [← hp2, List.mem_map] at he; obtain ⟨e', he', rfl⟩ := he
        have ih' := ih c hc v sub' hc_eq e' he'
        exact ⟨by rw [ih'.1 v (hvc.2.2 e' he').1, hv1], ih'.2.2.2.1⟩
    exact ⟨fun l hl ↦ by
        simp only [OrderedTree.label_node, Option.some.injEq] at hl; subst hl
        rw [hinv_eq, EvenBlockTree.label_node],
      hev_eq, hcnt_eq, hval_blk, hpsi_inv⟩
termination_by t => sizeOf t
decreasing_by exact orderedTree_grandchild_sizeOf_lt hc hceq he

/-- `invPsiTree` sends every `HalfEdgeTree M m` into `BlockTree M m`. -/
theorem isBlockTree_invPsiTree {M : Multiset ℕ} {m : ℕ} {t : OrderedTree (Option ℕ)}
    (ht : IsHalfEdgeTree M m t) : IsBlockTree M m (invPsiTree t) := by
  obtain ⟨hM, hlbl, hfm, hcnt, hval⟩ := isHalfEdgeTree_iff.mp ht
  have haux := invPsiTree_aux M t hval; rw [isBlockTree_iff]
  exact ⟨hM, haux.1 0 hlbl, by rw [haux.2.1, hfm], by rw [haux.2.2.1, hcnt], haux.2.2.2.1⟩

/-- Inverse identity `psiTree (invPsiTree t) = t` for every `t : HalfEdgeTree M m`. -/
theorem psiTree_invPsiTree_eq {M : Multiset ℕ} {m : ℕ} {t : OrderedTree (Option ℕ)}
    (ht : IsHalfEdgeTree M m t) : psiTree (invPsiTree t) = t :=
  (invPsiTree_aux M t (isHalfEdgeTree_iff.mp ht).2.2.2.2).2.2.2.2

/-- Bijection `ψ : \mathcal{BT}_{\mathcal{M}, m} \simeq \mathcal{T}^*_{\mathcal{M}, m}`
(`Theorem \ref{thpsi}` of `multis.tex`). -/
def psiEquiv (M : Multiset ℕ) (m : ℕ) : BlockTree M m ≃ HalfEdgeTree M m where
  toFun t := ⟨psiTree t.1, isHalfEdgeTree_psiTree t.2⟩
  invFun t := ⟨invPsiTree t.1, isBlockTree_invPsiTree t.2⟩
  left_inv t := Subtype.ext (invPsiTree_psiTree_eq t.2)
  right_inv t := Subtype.ext (psiTree_invPsiTree_eq t.2)

@[simp, grind =] theorem psiEquiv_apply_val (M : Multiset ℕ) (m : ℕ) (t : BlockTree M m) :
    (psiEquiv M m t : OrderedTree (Option ℕ)) = psiTree t.1 := by rfl

@[simp, grind =] theorem psiEquiv_symm_apply_val (M : Multiset ℕ) (m : ℕ)
    (t : HalfEdgeTree M m) : ((psiEquiv M m).symm t : EvenBlockTree) = invPsiTree t.1 := by rfl

/-! ### 5. Concrete Witness for Figure `\ref{psi}` (`11.pdf`) -/

/-- Concrete block tree on the left of Figure `\ref{psi}` (`11.pdf`), with `m = 9` blocks and
`M = {1, 2, 3^2, 4, 5^3, 6, 7^2}`. -/
def figurePsiBT : EvenBlockTree :=
  .node 0 [ some [(2, []), (7, [.node 7 [some [(1, [])]]])],
    some [(5, [.node 5 [some [(3, [.node 3 [none]]), (6, [])], none],
      .node 5 [none, none, some [(4, [])]]])] ]

theorem figurePsiBT_def : figurePsiBT =
    .node 0 [ some [(2, []), (7, [.node 7 [some [(1, [])]]])],
      some [(5, [.node 5 [some [(3, [.node 3 [none]]), (6, [])], none],
        .node 5 [none, none, some [(4, [])]]])] ] := by rfl

/-- Concrete half-edge tree on the right of Figure `\ref{psi}` (`11.pdf`), with `m = 9`
half-edges and `M = {1, 2, 3^2, 4, 5^3, 6, 7^2}`. -/
def figurePsiHET : OrderedTree (Option ℕ) :=
  .node (some 0) [ .node (some 2) [],
    .node (some 7) [.node (some 7) [.node none [], .node (some 1) []]], .node none [],
    .node (some 5) [ .node (some 5) [.node (some 6) [], .node none [], .node none [],
        .node (some 3) [.node (some 3) [.node none []]]],
      .node (some 5) [.node none [], .node none [], .node (some 4) [], .node none []] ],
    .node none [] ]

theorem figurePsiHET_def : figurePsiHET =
    .node (some 0) [ .node (some 2) [],
      .node (some 7) [.node (some 7) [.node none [], .node (some 1) []]], .node none [],
      .node (some 5) [ .node (some 5) [.node (some 6) [], .node none [], .node none [],
          .node (some 3) [.node (some 3) [.node none []]]],
        .node (some 5) [.node none [], .node none [], .node (some 4) [], .node none []] ],
      .node none [] ] := by rfl

private lemma figM_eq : (multisetOfMultiplicity 7 fun i ↦ if i = 5 then 3
    else if i = 3 ∨ i = 7 then 2 else 1) = ({1, 2, 3, 3, 4, 5, 5, 5, 6, 7, 7} : Multiset ℕ) := by
  simp only [multisetOfMultiplicity_succ, multisetOfMultiplicity_zero]; decide

/-- Verification that `figurePsiBT` belongs to `\mathcal{BT}_{\mathcal{M}, 9}` for
`\mathcal{M} = {1, 2, 3^2, 4, 5^3, 6, 7^2}`. -/
theorem isBlockTree_figurePsiBT : IsBlockTree
    (multisetOfMultiplicity 7 fun i ↦ if i = 5 then 3 else if i = 3 ∨ i = 7 then 2 else 1)
    9 figurePsiBT := by
  rw [figM_eq, isBlockTree_iff, figurePsiBT_def]
  refine ⟨by decide, by rw [EvenBlockTree.label_node], ?_, ?_, ?_⟩
  · simp only [EvenBlockTree.evenLabelsMultiset_node, List.map_cons, List.map_nil,
      Option.elim_some, Option.elim_none, List.sum_cons, List.sum_nil, add_zero]; decide
  · simp only [EvenBlockTree.blockCount_node, List.length_cons, List.length_nil, List.map_cons,
      List.map_nil, Option.elim_some, Option.elim_none, List.sum_cons, List.sum_nil, add_zero]
    decide
  · simp only [hasValidBlockLevels_node, List.mem_cons, List.not_mem_nil, or_false, or_imp,
      Option.some.injEq, forall_eq', forall_and, forall_eq, EvenBlockTree.label_node,
      reduceCtorEq, false_implies, implies_true, List.pairwise_cons, List.Pairwise.nil,
      List.map_cons, List.map_nil, ne_eq, List.cons_ne_nil, not_false_eq_true, true_and]; decide

/-- Verification that `figurePsiHET` belongs to `\mathcal{T}^*_{\mathcal{M}, 9}` for
`\mathcal{M} = {1, 2, 3^2, 4, 5^3, 6, 7^2}`. -/
theorem isHalfEdgeTree_figurePsiHET : IsHalfEdgeTree
    (multisetOfMultiplicity 7 fun i ↦ if i = 5 then 3 else if i = 3 ∨ i = 7 then 2 else 1)
    9 figurePsiHET := by
  rw [figM_eq, isHalfEdgeTree_iff, figurePsiHET_def]; refine ⟨by decide, rfl, by decide, ?_, ?_⟩
  · simp only [halfEdgeCount_node, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]; decide
  · simp only [hasValidHalfEdgeLevels_false_some, hasValidHalfEdgeLevels_true_some,
      hasValidHalfEdgeLevels_true_none_leaf, isValidHalfEdgeChildren_iff,
      halfEdgeCompartments_some_cons, halfEdgeCompartments_none_leaf_cons,
      halfEdgeCompartments_nil, List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
      Option.mem_def, Option.some.injEq, reduceCtorEq, List.mem_cons, List.not_mem_nil, or_false,
      or_imp, forall_and, forall_eq, forall_eq', OrderedTree.label_node, OrderedTree.children_node,
      List.filterMap_cons, List.filterMap_nil, List.pairwise_cons, List.Pairwise.nil,
      List.length_cons, List.length_nil, true_and, and_true, false_implies, implies_true]; decide

/-- Verification of Figure `\ref{psi}` (`11.pdf`): `psiTree figurePsiBT = figurePsiHET`. -/
theorem psiTree_figurePsiBT : psiTree figurePsiBT = figurePsiHET := by
  rw [figurePsiBT_def, figurePsiHET_def]; simp [psiTree_node]

end

end Papers.arxiv_2106_04347
