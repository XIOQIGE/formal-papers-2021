module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Andrews, Michael A. Forbes, "Ideals,
   Determinants, and Straightening: Proving and Using Lower Bounds for Polynomial Ideals",
   arXiv:2112.00792, https://arxiv.org/abs/2112.00792, DOI:
   https://doi.org/10.1145/3519935.3520025. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00792.TwoRowStraightening

import Mathlib.Data.List.Lex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Determinantal Straightening Law (Spanning)
-/
public section

namespace Papers.arxiv_2112_00792

open MvPolynomial Matrix

section StraighteningSpan

/-- Helper: inserting a positive length `l` into a descending list of positive lengths in sorted
position. -/
private def insertRowDesc {α β : Type*} (r : List α) (c : List β) :
    List (List α × List β) → List (List α × List β)
  | [] => if r.length = 0 then [] else [(r, c)]
  | (r', c') :: rest =>
    if r.length = 0 then (r', c') :: rest
    else if r'.length ≤ r.length then (r, c) :: (r', c') :: rest
    else (r', c') :: insertRowDesc r c rest

private theorem bidet_insertRowDesc {R : Type*} [CommRing R] {n m : ℕ}
    (r : List (Fin n)) (c : List (Fin m)) (hrc : r.length = c.length)
    (P : List (List (Fin n) × List (Fin m))) :
    bidet R ((insertRowDesc r c P).map Prod.fst) ((insertRowDesc r c P).map Prod.snd) =
      rowMinor R r c * bidet R (P.map Prod.fst) (P.map Prod.snd) := by
  induction P with
  | nil =>
    unfold insertRowDesc
    split_ifs with h0
    · have h0' : c.length = 0 := hrc.symm.trans h0
      simp only [List.map_nil, bidet_nil, mul_one]
      simp only [rowMinor_def]
      simp only [hrc, ↓reduceDIte]
      have hsub : IsEmpty (Fin r.length) := by rw [h0]; infer_instance
      exact (Matrix.det_isEmpty (A := _)).symm
    · simp [bidet_cons]
  | cons hd tl ih =>
    rcases hd with ⟨r', c'⟩
    unfold insertRowDesc
    split_ifs with h0 hle
    · simp only [List.map_cons, bidet_cons]
      have hdet1 : rowMinor R r c = 1 := by
        simp only [rowMinor_def]
        simp only [hrc, ↓reduceDIte]
        have hsub : IsEmpty (Fin r.length) := by rw [h0]; infer_instance
        exact Matrix.det_isEmpty
      rw [hdet1, one_mul]
    · simp [bidet_cons]
    · simp only [List.map_cons, bidet_cons, ih]
      ring

private theorem shape_insertRowDesc_isPartition {α β : Type*}
    (r : List α) (c : List β) (P : List (List α × List β))
    (hP : IsPartition (tabShape (P.map Prod.fst))) :
    IsPartition (tabShape ((insertRowDesc r c P).map Prod.fst)) := by
  induction P with
  | nil =>
    unfold insertRowDesc
    split_ifs with h0
    · exact ⟨List.Pairwise.nil, by simp [tabShape_def]⟩
    · refine ⟨List.pairwise_singleton _ _, ?_⟩
      intro x hx
      simp only [tabShape_def, List.map_cons, List.map_nil, List.mem_singleton] at hx
      omega
  | cons hd tl ih =>
    rcases hd with ⟨r', c'⟩
    unfold insertRowDesc
    split_ifs with h0 hle
    · exact hP
    · refine ⟨List.pairwise_cons.2 ⟨?_, hP.1⟩, ?_⟩
      · intro x hx
        simp only [List.map_cons] at hx
        rcases List.mem_cons.1 hx with rfl | hxtl
        · exact hle
        · have hge := (List.pairwise_cons.1 hP.1).1 x hxtl
          exact hge.trans hle
      · intro x hx
        simp only [tabShape_def, List.map_cons] at hx
        rcases List.mem_cons.1 hx with rfl | hx'
        · omega
        · exact hP.2 x hx'
    · have htlP : IsPartition (tabShape (tl.map Prod.fst)) :=
        ⟨(List.pairwise_cons.1 hP.1).2, fun x hx => hP.2 x (List.mem_cons_of_mem _ hx)⟩
      have ihtl := ih htlP
      refine ⟨List.pairwise_cons.2 ⟨?_, ihtl.1⟩, ?_⟩
      · intro x hx
        have hmem_sub : ∀ y ∈ tabShape ((insertRowDesc r c tl).map Prod.fst),
            y = r.length ∨ y ∈ tabShape (tl.map Prod.fst) := by
          clear ih ihtl hP htlP hle h0 hx
          induction tl with
          | nil =>
            intro y hy
            unfold insertRowDesc at hy
            split_ifs at hy
            · simp only [tabShape_def, List.map_nil, List.not_mem_nil] at hy
            · simp only [tabShape_def, List.map_cons, List.map_nil, List.mem_singleton] at hy
              exact Or.inl hy
          | cons a rest ih2 =>
            intro y hy
            rcases a with ⟨ra, ca⟩
            unfold insertRowDesc at hy
            split_ifs at hy with h0' hle'
            · exact Or.inr hy
            · simp only [tabShape_def, List.map_cons] at hy
              rcases List.mem_cons.1 hy with rfl | hy'
              · exact Or.inl rfl
              · exact Or.inr hy'
            · simp only [tabShape_def, List.map_cons] at hy
              rcases List.mem_cons.1 hy with rfl | hy'
              · exact Or.inr (List.mem_cons_self ..)
              · rcases ih2 y hy' with hEq | hIn
                · exact Or.inl hEq
                · exact Or.inr (List.mem_cons_of_mem _ hIn)
        rcases hmem_sub x hx with rfl | hxtl
        · dsimp only; omega
        · exact (List.pairwise_cons.1 hP.1).1 x hxtl
      · intro x hx
        simp only [tabShape_def, List.map_cons] at hx
        rcases List.mem_cons.1 hx with rfl | hx'
        · exact hP.2 _ (List.mem_cons_self ..)
        · exact ihtl.2 x hx'

private theorem shape_insertRowDesc_eq_match {α β : Type*}
    (r : List α) (c : List β) (hrc : r.length = c.length)
    (P : List (List α × List β)) (hP : ∀ p ∈ P, p.1.length = p.2.length) :
    ∀ p ∈ insertRowDesc r c P, p.1.length = p.2.length := by
  induction P with
  | nil =>
    unfold insertRowDesc
    split_ifs
    · simp
    · intro p hp
      rw [List.mem_singleton] at hp
      subst hp; exact hrc
  | cons hd tl ih =>
    rcases hd with ⟨r', c'⟩
    unfold insertRowDesc
    split_ifs
    · exact hP
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp'
      · exact hrc
      · exact hP p hp'
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp'
      · exact hP _ (List.mem_cons_self ..)
      · exact ih (fun x hx => hP x (List.mem_cons_of_mem _ hx)) p hp'

private theorem sum_insertRowDesc {α β : Type*} (r : List α) (c : List β)
    (P : List (List α × List β)) :
    (tabShape ((insertRowDesc r c P).map Prod.fst)).sum =
      r.length + (tabShape (P.map Prod.fst)).sum := by
  induction P with
  | nil =>
    unfold insertRowDesc
    split_ifs with h0
    · simp [tabShape_def, h0]
    · simp [tabShape_def]
  | cons hd tl ih =>
    rcases hd with ⟨r', c'⟩
    unfold insertRowDesc
    split_ifs with h0 hle
    · simp [tabShape_def, h0]
    · simp [tabShape_def]
    · simp only [tabShape_def, List.map_cons, List.sum_cons] at ih ⊢
      omega

/-- Inserting a length `p + 1` into a partition where a pair `(p, q)` was removed strictly
increases the shape in lexicographic order. -/
private theorem shapeLt_replace_two_rows {α β : Type*}
    (pref suf : List (List α × List β))
    (a c : List α) (b d : List β)
    (u v w : List α) (cu cv cw : List β)
    (hpart : IsPartition (tabShape ((pref ++ (a, b) :: (c, d) :: suf).map Prod.fst)))
    (hu : u.length = a.length + 1) :
    ShapeLt (tabShape ((pref ++ (a, b) :: (c, d) :: suf).map Prod.fst))
      (tabShape ((insertRowDesc u cu
        (insertRowDesc v cv (insertRowDesc w cw (pref ++ suf)))).map Prod.fst)) := by
  let oldL := tabShape ((pref ++ (a, b) :: (c, d) :: suf).map Prod.fst)
  let baseP := insertRowDesc v cv (insertRowDesc w cw (pref ++ suf))
  let newL := tabShape ((insertRowDesc u cu baseP).map Prod.fst)
  have hcount_insert : ∀ (r : List α) (cr : List β) (P : List (List α × List β)) (x : ℕ),
      0 < x →
      (tabShape ((insertRowDesc r cr P).map Prod.fst)).count x =
        (if r.length = x then 1 else 0) + (tabShape (P.map Prod.fst)).count x := by
    intro r cr P x hx
    induction P with
    | nil =>
      unfold insertRowDesc
      by_cases h0 : r.length = 0
      · have hne : (0 : ℕ) ≠ x := by omega
        simp [h0, hne, tabShape_def]
      · simp only [h0, ↓reduceIte, tabShape_def, List.map_cons, List.map_nil, List.count_cons,
          List.count_nil, beq_iff_eq]
        split_ifs <;> omega
    | cons hd tl ih =>
      rcases hd with ⟨r', c'⟩
      unfold insertRowDesc
      by_cases h0 : r.length = 0
      · have hne : (0 : ℕ) ≠ x := by omega
        simp [h0, hne]
      · simp only [h0, ↓reduceIte]
        by_cases hle : r'.length ≤ r.length
        · simp only [hle, ↓reduceIte, tabShape_def, List.map_cons, List.count_cons, beq_iff_eq]
          split_ifs <;> omega
        · simp only [hle, ↓reduceIte, tabShape_def, List.map_cons, List.count_cons, beq_iff_eq]
          rw [show (List.map List.length (List.map Prod.fst (insertRowDesc r cr tl))).count x =
            (if r.length = x then 1 else 0) +
              (List.map List.length (List.map Prod.fst tl)).count x from ih]
          split_ifs <;> omega
  have hnew_part : IsPartition newL := by
    have hps_part : IsPartition (tabShape ((pref ++ suf).map Prod.fst)) := by
      have hsub : (tabShape ((pref ++ suf).map Prod.fst)).Sublist oldL := by
        simp only [oldL, tabShape_def, List.map_append, List.map_cons]
        exact List.Sublist.append_left
          (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.refl _))) _
      exact ⟨hpart.1.sublist hsub, fun x hx => hpart.2 x (hsub.subset hx)⟩
    exact shape_insertRowDesc_isPartition u cu _
      (shape_insertRowDesc_isPartition v cv _
        (shape_insertRowDesc_isPartition w cw _ hps_part))
  have hcount_gt : ∀ x : ℕ, a.length + 1 < x → oldL.count x ≤ newL.count x := by
    intro x hx
    have hxpos : 0 < x := by omega
    have hc_le : c.length ≤ a.length := by
      have hpw := hpart.1
      simp only [tabShape_def, List.map_append, List.map_cons] at hpw
      have hpw2 := (List.pairwise_append.1 hpw).2.1
      exact (List.pairwise_cons.1 hpw2).1 c.length (List.mem_cons_self ..)
    have hold : oldL.count x = (tabShape ((pref ++ suf).map Prod.fst)).count x := by
      simp only [oldL, tabShape_def, List.map_append, List.map_cons, List.count_append,
        List.count_cons,
        beq_iff_eq]
      have hne1 : a.length ≠ x := by omega
      have hne2 : c.length ≠ x := by omega
      simp [hne1, hne2]
    have hnew : newL.count x = (if u.length = x then 1 else 0) +
        (if v.length = x then 1 else 0) + (if w.length = x then 1 else 0) +
        (tabShape ((pref ++ suf).map Prod.fst)).count x := by
      simp only [newL, baseP, hcount_insert _ _ _ x hxpos]
      omega
    omega
  have hcount_eq : oldL.count (a.length + 1) < newL.count (a.length + 1) := by
    have hxpos : 0 < a.length + 1 := by omega
    have hc_le : c.length ≤ a.length := by
      have hpw := hpart.1
      simp only [tabShape_def, List.map_append, List.map_cons] at hpw
      have hpw2 := (List.pairwise_append.1 hpw).2.1
      exact (List.pairwise_cons.1 hpw2).1 c.length (List.mem_cons_self ..)
    have hold : oldL.count (a.length + 1) =
        (tabShape ((pref ++ suf).map Prod.fst)).count (a.length + 1) := by
      simp only [oldL, tabShape_def, List.map_append, List.map_cons, List.count_append,
        List.count_cons,
        beq_iff_eq]
      have hne2 : c.length ≠ a.length + 1 := by omega
      simp [hne2]
    have hnew : newL.count (a.length + 1) = (if u.length = a.length + 1 then 1 else 0) +
        (if v.length = a.length + 1 then 1 else 0) + (if w.length = a.length + 1 then 1 else 0) +
        (tabShape ((pref ++ suf).map Prod.fst)).count (a.length + 1) := by
      simp only [newL, baseP, hcount_insert _ _ _ (a.length + 1) hxpos]
      omega
    rw [hu] at hnew
    simp only [↓reduceIte] at hnew
    omega
  -- General fact: if two descending lists `L₁, L₂` satisfy `L₁.count x ≤ L₂.count x` for all
  -- `x > M` and `L₁.count M < L₂.count M`, then `L₁ <_{lex} L₂`!
  have hdesc_lex : ∀ (L₁ L₂ : List ℕ) (M : ℕ),
      L₁.Pairwise (· ≥ ·) → L₂.Pairwise (· ≥ ·) →
      (∀ x > M, L₁.count x ≤ L₂.count x) →
      L₁.count M < L₂.count M →
      List.Lex (· < ·) L₁ L₂ := by
    intro L₁
    induction L₁ with
    | nil =>
      intro L₂ M _ _ _ hlt
      cases L₂ with
      | nil => simp at hlt
      | cons y ys => exact List.Lex.nil
    | cons x xs ih =>
      intro L₂ M h1 h2 hgt hlt
      cases L₂ with
      | nil => simp at hlt
      | cons y ys =>
        rcases lt_trichotomy x y with hxy | rfl | hyx
        · exact List.Lex.rel hxy
        · refine List.Lex.cons
            (ih ys M (List.pairwise_cons.1 h1).2 (List.pairwise_cons.1 h2).2 ?_ ?_)
          · intro z hz
            have := hgt z hz
            simp only [List.count_cons, beq_iff_eq] at this
            split_ifs at this <;> omega
          · simp only [List.count_cons, beq_iff_eq] at hlt
            split_ifs at hlt <;> omega
        · -- `y < x`: then `x` cannot appear in `y :: ys` (since `y :: ys` is descending), so
          -- `(y :: ys).count x = 0 < (x :: xs).count x`! Thus `x ≤ M`, so `y < M`, so
          -- `(y :: ys).count M = 0`, contradicting `hlt`!
          have hx_not_in : x ∉ y :: ys := by
            intro hm
            rcases List.mem_cons.1 hm with rfl | hys
            · exact lt_irrefl _ hyx
            · have := (List.pairwise_cons.1 h2).1 x hys
              omega
          have hcnt0 : (y :: ys).count x = 0 := List.count_eq_zero.2 hx_not_in
          have hcnt1 : 0 < (x :: xs).count x := by simp
          have hx_le : x ≤ M := by
            by_contra hxM
            have := hgt x (not_le.1 hxM)
            omega
          have hM_not_in : M ∉ y :: ys := by
            intro hm
            rcases List.mem_cons.1 hm with rfl | hys
            · omega
            · have := (List.pairwise_cons.1 h2).1 M hys
              omega
          have hM0 : (y :: ys).count M = 0 := List.count_eq_zero.2 hM_not_in
          omega
  exact hdesc_lex oldL newL (a.length + 1) hpart.1 hnew_part.1 hcount_gt hcount_eq

/-- Number of partitions of total sum `D` with parts `≤ B` is finite, so reverse-lex on such
partitions is well-founded. -/
private def boundedPartitions (D B : ℕ) : Set (List ℕ) :=
  {σ | IsPartition σ ∧ σ.sum = D ∧ ∀ x ∈ σ, x ≤ B}

private theorem finite_boundedPartitions (D B : ℕ) : (boundedPartitions D B).Finite := by
  have hsub : boundedPartitions D B ⊆
      {σ : List ℕ | σ.length ≤ D ∧ ∀ x ∈ σ, x < B + 1} := by
    intro σ ⟨hpart, hsum, hle⟩
    refine ⟨?_, fun x hx => Nat.lt_succ_of_le (hle x hx)⟩
    have h1 : σ.length ≤ σ.sum := by
      clear hsum hle
      induction σ with
      | nil => simp
      | cons a l ih =>
        simp only [List.length_cons, List.sum_cons]
        have ha : 0 < a := hpart.2 a (List.mem_cons_self ..)
        have hih := ih
          ⟨(List.pairwise_cons.1 hpart.1).2, fun x hx => hpart.2 x (List.mem_cons_of_mem _ hx)⟩
        omega
    omega
  -- Map `σ` injectively into `Σ k : Fin (D + 1), (Fin k → Fin (B + 1))`.
  let enc (σ : {σ : List ℕ // σ.length ≤ D ∧ ∀ x ∈ σ, x < B + 1}) :
      Σ k : Fin (D + 1), Fin (k : ℕ) → Fin (B + 1) :=
    ⟨⟨σ.1.length, Nat.lt_succ_of_le σ.2.1⟩,
      fun i => ⟨σ.1[i], σ.2.2 _ (List.getElem_mem _)⟩⟩
  have henc_inj : Function.Injective enc := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ hEq
    apply Subtype.ext
    have hlen : a.length = b.length := by
      have := congrArg (fun p => (p.1 : ℕ)) hEq
      simpa [enc] using this
    apply List.ext_getElem hlen
    intro i hi₁ hi₂
    have h1 : ∀ (k₁ k₂ : Fin (D + 1)) (hk : k₁ = k₂)
        (f₁ : Fin (k₁ : ℕ) → Fin (B + 1)) (f₂ : Fin (k₂ : ℕ) → Fin (B + 1)),
        HEq f₁ f₂ → ∀ (i : ℕ) (h1 : i < k₁) (h2 : i < k₂),
          (f₁ ⟨i, h1⟩ : ℕ) = (f₂ ⟨i, h2⟩ : ℕ) := by
      rintro k _ rfl f _ hheq i h1 h2
      cases eq_of_heq hheq
      rfl
    exact h1 _ _ (Fin.ext hlen) _ _ (Sigma.mk.inj_iff.1 hEq).2 i hi₁ hi₂
  have hfin : Finite {σ : List ℕ // σ.length ≤ D ∧ ∀ x ∈ σ, x < B + 1} :=
    Finite.of_injective enc henc_inj
  exact (Set.finite_coe_iff.1 hfin).subset hsub

/-- Finite set of all tableaux of a given shape `σ` with entries in `Fin n`. -/
private theorem finite_tableaux_of_shape {n : ℕ} (σ : List ℕ) :
    {S : List (List (Fin n)) | tabShape S = σ}.Finite := by
  induction σ with
  | nil =>
    have hEq : {S : List (List (Fin n)) | tabShape S = []} = {[]} := by
      ext S; simp [tabShape_def]
    rw [hEq]; exact Set.finite_singleton _
  | cons k σ' ih =>
    have hrow : {r : List (Fin n) | r.length = k}.Finite := by
      let f : (Fin k → Fin n) → List (Fin n) := List.ofFn
      have hsub : {r : List (Fin n) | r.length = k} ⊆ Set.range f := by
        intro r hr
        have hlen : r.length = k := hr
        refine ⟨fun i => r[i.1]'(hlen.symm ▸ i.2), ?_⟩
        apply List.ext_getElem (by simp [f, hlen])
        intro i hi₁ hi₂
        simp [f]
      exact (Set.finite_range f).subset hsub
    have hsub : {S : List (List (Fin n)) | tabShape S = k :: σ'} ⊆
        (fun p : List (Fin n) × List (List (Fin n)) => p.1 :: p.2) ''
          ({r : List (Fin n) | r.length = k} ×ˢ
            {S' : List (List (Fin n)) | tabShape S' = σ'}) := by
      intro S hS
      cases S with
      | nil => simp [tabShape_def] at hS
      | cons r S' =>
        have hS' : r.length :: tabShape S' = k :: σ' := by
          simpa [tabShape_def] using hS
        exact ⟨(r, S'), ⟨(List.cons.inj hS').1, (List.cons.inj hS').2⟩, rfl⟩
    exact ((hrow.prod ih).image _).subset hsub

/-- Well-foundedness of strict order on a finite set. -/
private theorem wf_on_finite {α : Type*} {r : α → α → Prop}
    (hirr : ∀ a, ¬ r a a) (htrans : ∀ a b c, r a b → r b c → r a c)
    {S : Set α} (hS : S.Finite) :
    WellFounded (fun a b : S => r a.1 b.1) := by
  have : Finite S := hS.to_subtype
  have : Std.Irrefl (fun a b : S => r a.1 b.1) := ⟨fun a => hirr a.1⟩
  have : IsTrans S (fun a b => r a.1 b.1) := ⟨fun a b c => htrans a.1 b.1 c.1⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

private theorem list_lex_irrefl {α : Type*} {r : α → α → Prop} (hirr : ∀ a, ¬ r a a) :
    ∀ l : List α, ¬ List.Lex r l l
  | [], h => by cases h
  | a :: l, h => by
    cases h with
    | rel h' => exact hirr a h'
    | cons h' => exact list_lex_irrefl hirr l h'

private theorem list_lex_trans {α : Type*} {r : α → α → Prop}
    (htrans : ∀ a b c, r a b → r b c → r a c) :
    ∀ {l₁ l₂ l₃ : List α}, List.Lex r l₁ l₂ → List.Lex r l₂ l₃ → List.Lex r l₁ l₃
  | _, _, _, .nil, .cons _ => .nil
  | _, _, _, .nil, .rel _ => .nil
  | _, _, _, .rel h₁, .rel h₂ => .rel (htrans _ _ _ h₁ h₂)
  | _, _, _, .rel h₁, .cons _ => .rel h₁
  | _, _, _, .cons _, .rel h₂ => .rel h₂
  | _, _, _, .cons h₁, .cons h₂ => .cons (list_lex_trans htrans h₁ h₂)

/-- Predicate that a polynomial is an integer linear combination of standard bideterminants of
shape `τ ≥_{lex} σ`. -/
@[expose] def IsStdBidetSpan {n m : ℕ} (σ : List ℕ) (f : MvPolynomial (Fin n × Fin m) ℤ) : Prop :=
  ∃ L : List (ℤ × List (List (Fin n)) × List (List (Fin m))),
    (∀ t ∈ L, IsStandardBitableau t.2.1 t.2.2 ∧ ShapeLe σ (tabShape t.2.1)) ∧
    f = (L.map fun t => (t.1 : MvPolynomial (Fin n × Fin m) ℤ) * bidet ℤ t.2.1 t.2.2).sum

private theorem isStdBidetSpan_zero {n m : ℕ} (σ : List ℕ) :
    IsStdBidetSpan (n := n) (m := m) σ 0 :=
  ⟨[], by simp, by simp⟩

private theorem isStdBidetSpan_smul {n m : ℕ} {σ : List ℕ} {f : MvPolynomial (Fin n × Fin m) ℤ}
    (c : ℤ) (hf : IsStdBidetSpan σ f) :
    IsStdBidetSpan σ ((c : MvPolynomial (Fin n × Fin m) ℤ) * f) := by
  rcases hf with ⟨L, hL, rfl⟩
  refine ⟨L.map fun t => (c * t.1, t.2), ?_, ?_⟩
  · intro t ht
    rcases List.mem_map.1 ht with ⟨t', ht', rfl⟩
    exact hL t' ht'
  · clear hL
    induction L with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, Int.cast_mul, mul_assoc] at ih ⊢
      rw [ih]

private theorem isStdBidetSpan_add {n m : ℕ} {σ : List ℕ} {f g : MvPolynomial (Fin n × Fin m) ℤ}
    (hf : IsStdBidetSpan σ f) (hg : IsStdBidetSpan σ g) :
    IsStdBidetSpan σ (f + g) := by
  rcases hf with ⟨L₁, hL₁, rfl⟩
  rcases hg with ⟨L₂, hL₂, rfl⟩
  refine ⟨L₁ ++ L₂, ?_, by simp [List.map_append, List.sum_append]⟩
  intro t ht
  rcases List.mem_append.1 ht with h | h
  · exact hL₁ t h
  · exact hL₂ t h

private theorem isStdBidetSpan_mono {n m : ℕ} {σ τ : List ℕ}
    {f : MvPolynomial (Fin n × Fin m) ℤ} (h : ShapeLe σ τ) (hf : IsStdBidetSpan τ f) :
    IsStdBidetSpan σ f := by
  rcases hf with ⟨L, hL, rfl⟩
  exact ⟨L, fun t ht => ⟨(hL t ht).1, shapeLe_trans h (hL t ht).2⟩, rfl⟩

/-- Normalizing a tableau pair (sorting rows to strictly increasing order) either yields `0` or
yields a sign `±1` times a row-increasing pair of the same shape. -/
private theorem bidet_sort_rows {n m : ℕ}
    (S : List (List (Fin n))) (T : List (List (Fin m)))
    (hshape : tabShape S = tabShape T) :
    bidet ℤ S T = 0 ∨
    ∃ (ε : ℤˣ) (S' : List (List (Fin n))) (T' : List (List (Fin m))),
      tabShape S' = tabShape S ∧ tabShape T' = tabShape T ∧
      (∀ r ∈ S', r.Pairwise (· < ·)) ∧ (∀ r ∈ T', r.Pairwise (· < ·)) ∧
      bidet ℤ S T = (ε : ℤ) * bidet ℤ S' T' := by
  induction S generalizing T with
  | nil =>
    cases T with
    | nil => right; exact ⟨1, [], [], rfl, rfl, by simp, by simp, by simp⟩
    | cons _ _ => simp [tabShape_def] at hshape
  | cons a S ih =>
    cases T with
    | nil => simp [tabShape_def] at hshape
    | cons b T =>
      simp only [tabShape_def, List.map_cons, List.cons.injEq] at hshape
      by_cases hnda : a.Nodup
      · by_cases hndb : b.Nodup
        · rcases rowMinor_mergeSort_left (R := ℤ) a b hnda with ⟨ε₁, hε₁⟩
          rcases rowMinor_mergeSort_right (R := ℤ) (a.mergeSort (· ≤ ·)) b hndb with ⟨ε₂, hε₂⟩
          rcases ih T hshape.2 with h0 | ⟨ε₃, S', T', hS', hT', hincS', hincT', hEq⟩
          · left; simp [bidet_cons, h0]
          · right
            refine ⟨ε₁ * ε₂ * ε₃, (a.mergeSort (· ≤ ·)) :: S', (b.mergeSort (· ≤ ·)) :: T',
              ?_, ?_, ?_, ?_, ?_⟩
            · simp only [tabShape_def, List.map_cons, List.cons.injEq] at hS' ⊢
              exact ⟨(List.mergeSort_perm a (· ≤ ·)).length_eq, hS'⟩
            · simp only [tabShape_def, List.map_cons, List.cons.injEq] at hT' ⊢
              exact ⟨(List.mergeSort_perm b (· ≤ ·)).length_eq, hT'⟩
            · intro r hr
              rcases List.mem_cons.1 hr with rfl | hr'
              · exact pairwise_lt_mergeSort hnda
              · exact hincS' r hr'
            · intro r hr
              rcases List.mem_cons.1 hr with rfl | hr'
              · exact pairwise_lt_mergeSort hndb
              · exact hincT' r hr'
            · simp only [bidet_cons, hε₁, hε₂, hEq, Units.val_mul, Int.cast_mul]
              ring
        · left; simp [bidet_cons, rowMinor_eq_zero_of_not_nodup_right hndb]
      · left; simp [bidet_cons, rowMinor_eq_zero_of_not_nodup_left hnda]

/-- **Theorem `thm:straightening` (spanning part, Doubilet–Rota–Stein 1974; Andrews–Forbes §2.5).**
Every bideterminant `(S | T)(X)` whose shape `σ = tabShape S = tabShape T` is a partition can be
written as an integer linear combination of standard bideterminants `(A | B)(X)` of shape
`τ ≥_lex σ`. -/
theorem straightening_span_int {n m : ℕ}
    (S : List (List (Fin n))) (T : List (List (Fin m)))
    (hshape : tabShape S = tabShape T) (hpart : IsPartition (tabShape S)) :
    IsStdBidetSpan (tabShape S) (bidet ℤ S T) := by
  classical
  let D : ℕ := (tabShape S).sum
  let B : ℕ := min n m
  have hzero_of_gt : ∀ (S₀ : List (List (Fin n))) (T₀ : List (List (Fin m))),
      tabShape S₀ = tabShape T₀ → (∃ x ∈ tabShape S₀, B < x) → bidet ℤ S₀ T₀ = 0 := by
    intro S₀ T₀ hsh ⟨x, hx, hgt⟩
    induction S₀ generalizing T₀ with
    | nil => simp [tabShape_def] at hx
    | cons a S' ih =>
      cases T₀ with
      | nil => simp [tabShape_def] at hsh
      | cons b T' =>
        simp only [tabShape_def, List.map_cons, List.cons.injEq] at hsh hx
        rcases List.mem_cons.1 hx with rfl | hx'
        · by_cases hlt1 : n < a.length
          · have hnd : ¬ a.Nodup := fun h => by
              have hle : a.length ≤ Fintype.card (Fin n) := by
                simpa [List.toFinset_card_of_nodup h] using Finset.card_le_univ a.toFinset
              simp at hle; omega
            simp [bidet_cons, rowMinor_eq_zero_of_not_nodup_left hnd]
          · have hlt2 : m < b.length := by omega
            have hnd : ¬ b.Nodup := fun h => by
              have hle : b.length ≤ Fintype.card (Fin m) := by
                simpa [List.toFinset_card_of_nodup h] using Finset.card_le_univ b.toFinset
              simp at hle; omega
            simp [bidet_cons, rowMinor_eq_zero_of_not_nodup_right hnd]
        · simp [bidet_cons, ih T' hsh.2 hx']
  have hwf_shape : WellFounded (fun σ₁ σ₂ : boundedPartitions D B => ShapeLt σ₂.1 σ₁.1) :=
    wf_on_finite (r := fun σ₁ σ₂ : List ℕ => ShapeLt σ₂ σ₁)
      (fun a => list_lex_irrefl (fun _ => lt_irrefl _) a)
      (fun a b c h1 h2 => shapeLt_trans h2 h1) (finite_boundedPartitions D B)
  -- Main induction: for every `σ ∈ boundedPartitions D B` and every `(S, T)` of shape `σ`,
  -- `IsStdBidetSpan σ (bidet ℤ S T)`.
  have hmain : ∀ σ : boundedPartitions D B,
      ∀ (S₀ : List (List (Fin n))) (T₀ : List (List (Fin m))),
        tabShape S₀ = σ.1 → tabShape T₀ = σ.1 → IsStdBidetSpan σ.1 (bidet ℤ S₀ T₀) := by
    intro σ
    induction σ using hwf_shape.induction with
    | h σ ih_shape =>
      -- Helper for any `(S₁, T₁)` of strictly larger shape `τ >_lex σ` with total sum `D`:
      have hlarger : ∀ (S₁ : List (List (Fin n))) (T₁ : List (List (Fin m))),
          tabShape S₁ = tabShape T₁ → IsPartition (tabShape S₁) →
          (tabShape S₁).sum = D → ShapeLt σ.1 (tabShape S₁) →
          IsStdBidetSpan σ.1 (bidet ℤ S₁ T₁) := by
        intro S₁ T₁ hsh₁ hpart₁ hsum₁ hlt₁
        by_cases hbd : ∀ x ∈ tabShape S₁, x ≤ B
        · let τ : boundedPartitions D B := ⟨tabShape S₁, hpart₁, hsum₁, hbd⟩
          exact isStdBidetSpan_mono (Or.inr hlt₁) (ih_shape τ hlt₁ S₁ T₁ rfl hsh₁.symm)
        · push Not at hbd
          rw [hzero_of_gt S₁ T₁ hsh₁ hbd]
          exact isStdBidetSpan_zero _
      -- Step 1: First show for ALL row-increasing `(S₀, T₀)` of shape `σ` where `S₀` is ALREADY
      -- conjugate semistandard, by WF induction on `T₀` in lex order!
      have hwf_T : WellFounded (fun T₁ T₂ : {T' : List (List (Fin m)) | tabShape T' = σ.1} =>
          List.Lex (List.Lex (· < ·)) T₁.1 T₂.1) :=
        wf_on_finite
          (list_lex_irrefl (list_lex_irrefl (fun _ => lt_irrefl _)))
          (fun _ _ _ h1 h2 =>
            list_lex_trans (r := List.Lex (· < ·))
              (fun _ _ _ a b => list_lex_trans (r := (· < ·)) (fun _ _ _ => lt_trans) a b)
              h1 h2)
          (finite_tableaux_of_shape σ.1)
      -- Helper: straighten a single adjacent column violation in `S` (keeping `T` fixed).
      have hstep_S : ∀ (S₁ : List (List (Fin n))) (T₁ : List (List (Fin m)))
          (hS₁ : tabShape S₁ = σ.1), tabShape T₁ = σ.1 →
          (∀ r ∈ S₁, r.Pairwise (· < ·)) →
          (∃ (i : ℕ) (hi : i + 1 < S₁.length) (k : ℕ)
            (hk : k < S₁[i + 1].length),
            S₁[i + 1][k]'hk < S₁[i][k]'(by
              have hpw := List.pairwise_iff_getElem.1 σ.2.1.1
              have hlen1 : S₁[i].length = σ.1[i]'(by simp [← hS₁, tabShape_def]; omega) := by
                simp [← hS₁, tabShape_def]
              have hlen2 : S₁[i + 1].length =
                  σ.1[i + 1]'(by simp [← hS₁, tabShape_def]; omega) := by
                simp [← hS₁, tabShape_def]
              have hge := hpw i (i + 1) (by simp [← hS₁, tabShape_def]; omega)
                (by simp [← hS₁, tabShape_def]; omega) (Nat.lt_succ_self i)
              omega)) →
          ∃ (L : List (ℤ × List (List (Fin n)))),
            (∀ p ∈ L, tabShape p.2 = σ.1 ∧ (∀ r ∈ p.2, r.Pairwise (· < ·)) ∧
              List.Lex (List.Lex (· < ·)) p.2 S₁) ∧
            IsStdBidetSpan σ.1 (bidet ℤ S₁ T₁ -
              (L.map fun p => (p.1 : MvPolynomial (Fin n × Fin m) ℤ) * bidet ℤ p.2 T₁).sum) := by
        intro S₁ T₁ hS₁ hT₁ hinc₁ ⟨i, hi, k, hk, hviol⟩
        have hlen_eq : S₁.length = T₁.length := by
          have := congrArg List.length (hS₁.trans hT₁.symm)
          simpa [tabShape_def] using this
        have hiT : i + 1 < T₁.length := hlen_eq ▸ hi
        let a := S₁[i]'(by omega)
        let c := S₁[i + 1]'hi
        let b := T₁[i]'(by omega)
        let d := T₁[i + 1]'hiT
        have hshape_ST : tabShape S₁ = tabShape T₁ := hS₁.trans hT₁.symm
        have hab : a.length = b.length := by
          have := congrArg (fun l : List ℕ => l[i]?) hshape_ST
          simpa [tabShape_def, show i < S₁.length by omega, show i < T₁.length by omega] using this
        have hcd : c.length = d.length := by
          have := congrArg (fun l : List ℕ => l[i + 1]?) hshape_ST
          simpa [tabShape_def, hi, hiT] using this
        have hc_le_a : c.length ≤ a.length := by
          have hpw := List.pairwise_iff_getElem.1 σ.2.1.1
          have h1 := hpw i (i + 1) (by simp [← hS₁, tabShape_def]; omega)
            (by simp [← hS₁, tabShape_def]; omega) (Nat.lt_succ_self i)
          simpa [← hS₁, tabShape_def, a, c] using h1
        have ha_inc : a.Pairwise (· < ·) := hinc₁ a (List.getElem_mem _)
        have hc_inc : c.Pairwise (· < ·) := hinc₁ c (List.getElem_mem _)
        rcases twoRow_straightening a c b d rfl rfl hab.symm hcd.symm hc_le_a hk ha_inc hc_inc hviol
          with ⟨L₁, L₂, hL₁, hL₂, hEq2⟩
        let S_pref := S₁.take i
        let S_suf := S₁.drop (i + 2)
        let T_pref := T₁.take i
        let T_suf := T₁.drop (i + 2)
        have hS₁_split : S₁ = S_pref ++ a :: c :: S_suf := by
          have h1 : S₁.drop i = a :: S₁.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
          have h2 : S₁.drop (i + 1) = c :: S_suf := List.drop_eq_getElem_cons hi
          rw [← List.take_append_drop i S₁, h1, h2]
        have hT₁_split : T₁ = T_pref ++ b :: d :: T_suf := by
          have h1 : T₁.drop i = b :: T₁.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
          have h2 : T₁.drop (i + 1) = d :: T_suf := List.drop_eq_getElem_cons hiT
          rw [← List.take_append_drop i T₁, h1, h2]
        have hpref_len : S_pref.length = T_pref.length := by
          simp [S_pref, T_pref, show i ≤ S₁.length by omega, show i ≤ T₁.length by omega]
        have hbidet_S₁ : bidet ℤ S₁ T₁ =
            bidet ℤ S_pref T_pref * (rowMinor ℤ a b * rowMinor ℤ c d) * bidet ℤ S_suf T_suf := by
          conv_lhs => rw [hS₁_split, hT₁_split]
          rw [bidet_append ℤ hpref_len, bidet_cons, bidet_cons]
          ring
        -- Build `L` from `L₁`, checking each new `S' = S_pref ++ a' :: c' :: S_suf` has shape `σ`
        -- Build `L` from `L₁`, sorting `c'` by `rowMinor_mergeSort_left`.
        have hL_build : ∃ L : List (ℤ × List (List (Fin n))),
            (∀ p ∈ L, tabShape p.2 = σ.1 ∧ (∀ r ∈ p.2, r.Pairwise (· < ·)) ∧
              List.Lex (List.Lex (· < ·)) p.2 S₁) ∧
            bidet ℤ S_pref T_pref *
              (L₁.map fun t => (t.1 : MvPolynomial (Fin n × Fin m) ℤ) *
                rowMinor ℤ t.2.1 b * rowMinor ℤ t.2.2 d).sum *
              bidet ℤ S_suf T_suf =
            (L.map fun p => (p.1 : MvPolynomial (Fin n × Fin m) ℤ) * bidet ℤ p.2 T₁).sum := by
          clear hEq2 hbidet_S₁
          induction L₁ with
          | nil => exact ⟨[], by simp, by simp⟩
          | cons t tl ih =>
            rcases ih (fun x hx => hL₁ x (List.mem_cons_of_mem _ hx)) with ⟨L', hL'prop, hL'sum⟩
            have ht := hL₁ t (List.mem_cons_self ..)
            simp only [List.map_cons, List.sum_cons, mul_add, add_mul, hL'sum]
            by_cases hndc : t.2.2.Nodup
            · rcases rowMinor_mergeSort_left (R := ℤ) t.2.2 d hndc with ⟨εc, hεc⟩
              let c' := t.2.2.mergeSort (· ≤ ·)
              let S' := S_pref ++ t.2.1 :: c' :: S_suf
              refine ⟨(t.1 * (εc : ℤ), S') :: L', ?_, ?_⟩
              · intro p hp
                rcases List.mem_cons.1 hp with rfl | hp'
                · refine ⟨?_, ?_, ?_⟩
                  · rw [← hS₁, hS₁_split]
                    simp [S', tabShape_def, ht.1, c',
                      (List.mergeSort_perm t.2.2 (· ≤ ·)).length_eq, ht.2.1]
                  · intro r hr
                    simp only [S', List.mem_append, List.mem_cons] at hr
                    rcases hr with hr | rfl | rfl | hr
                    · exact hinc₁ r (List.mem_of_mem_take hr)
                    · exact ht.2.2.1
                    · exact pairwise_lt_mergeSort hndc
                    · exact hinc₁ r (List.mem_of_mem_drop hr)
                  · rw [hS₁_split]
                    have happ : ∀ (P : List (List (Fin n))) (l₁ l₂ : List (List (Fin n))),
                        List.Lex (List.Lex (· < ·)) l₁ l₂ →
                        List.Lex (List.Lex (· < ·)) (P ++ l₁) (P ++ l₂) := by
                      intro P l₁ l₂ h
                      induction P with
                      | nil => exact h
                      | cons x xs ihP => exact List.Lex.cons ihP
                    exact happ S_pref _ _ (List.Lex.rel ht.2.2.2)
                · exact hL'prop p hp'
              · simp only [List.map_cons, List.sum_cons, Int.cast_mul]
                have hbidS' : bidet ℤ S' T₁ =
                    bidet ℤ S_pref T_pref * (rowMinor ℤ t.2.1 b * rowMinor ℤ c' d) *
                      bidet ℤ S_suf T_suf := by
                  conv_lhs => rw [hT₁_split]
                  rw [bidet_append ℤ hpref_len, bidet_cons, bidet_cons]
                  ring
                rw [hbidS', hεc]
                ring
            · refine ⟨L', hL'prop, ?_⟩
              rw [rowMinor_eq_zero_of_not_nodup_left hndc, mul_zero, mul_zero, zero_mul, zero_add]
        -- Show every term from `L₂` is in `IsStdBidetSpan σ.1` via `hlarger`!
        have hL₂_span : IsStdBidetSpan σ.1
            (bidet ℤ S_pref T_pref *
              (L₂.map fun t => (t.1 : MvPolynomial (Fin n × Fin m) ℤ) *
                rowMinor ℤ t.2.1 t.2.2.1 *
                rowMinor ℤ t.2.2.2.1 t.2.2.2.2.1 *
                rowMinor ℤ t.2.2.2.2.2.1 t.2.2.2.2.2.2).sum *
              bidet ℤ S_suf T_suf) := by
          clear hEq2 hbidet_S₁ hL_build
          induction L₂ with
          | nil => simp [isStdBidetSpan_zero]
          | cons t tl ih =>
            have ht := hL₂ t (List.mem_cons_self ..)
            simp only [List.map_cons, List.sum_cons, mul_add, add_mul]
            refine isStdBidetSpan_add ?_ (ih (fun x hx => hL₂ x (List.mem_cons_of_mem _ hx)))
            let P_pref := S_pref.zip T_pref
            let P_suf := S_suf.zip T_suf
            let P_base := P_pref ++ P_suf
            let P_new := insertRowDesc t.2.1 t.2.2.1
              (insertRowDesc t.2.2.2.1 t.2.2.2.2.1
                (insertRowDesc t.2.2.2.2.2.1 t.2.2.2.2.2.2 P_base))
            have hP_pref_fst : P_pref.map Prod.fst = S_pref :=
              List.map_fst_zip (le_of_eq hpref_len)
            have hP_pref_snd : P_pref.map Prod.snd = T_pref :=
              List.map_snd_zip (le_of_eq hpref_len.symm)
            have hsuf_len : S_suf.length = T_suf.length := by simp [S_suf, T_suf, hlen_eq]
            have hP_suf_fst : P_suf.map Prod.fst = S_suf :=
              List.map_fst_zip (le_of_eq hsuf_len)
            have hP_suf_snd : P_suf.map Prod.snd = T_suf :=
              List.map_snd_zip (le_of_eq hsuf_len.symm)
            have hbid_new : bidet ℤ (P_new.map Prod.fst) (P_new.map Prod.snd) =
                rowMinor ℤ t.2.1 t.2.2.1 * rowMinor ℤ t.2.2.2.1 t.2.2.2.2.1 *
                rowMinor ℤ t.2.2.2.2.2.1 t.2.2.2.2.2.2 *
                bidet ℤ S_pref T_pref * bidet ℤ S_suf T_suf := by
              rw [bidet_insertRowDesc _ _ (ht.1.trans ht.2.1.symm),
                bidet_insertRowDesc _ _ (ht.2.2.1.trans ht.2.2.2.1.symm),
                bidet_insertRowDesc _ _ (ht.2.2.2.2.1.trans ht.2.2.2.2.2.symm)]
              simp only [P_base, List.map_append, hP_pref_fst, hP_pref_snd, hP_suf_fst, hP_suf_snd]
              rw [bidet_append ℤ hpref_len]
              ring
            have hterm_eq : bidet ℤ S_pref T_pref *
                ((t.1 : MvPolynomial (Fin n × Fin m) ℤ) * rowMinor ℤ t.2.1 t.2.2.1 *
                  rowMinor ℤ t.2.2.2.1 t.2.2.2.2.1 *
                  rowMinor ℤ t.2.2.2.2.2.1 t.2.2.2.2.2.2) *
                bidet ℤ S_suf T_suf =
                (t.1 : MvPolynomial (Fin n × Fin m) ℤ) *
                  bidet ℤ (P_new.map Prod.fst) (P_new.map Prod.snd) := by
              rw [hbid_new]; ring
            rw [hterm_eq]
            refine isStdBidetSpan_smul t.1 (hlarger _ _ ?_ ?_ ?_ ?_)
            · -- `tabShape (P_new.map Prod.fst) = tabShape (P_new.map Prod.snd)`
              have hbase_match : ∀ p ∈ P_base, p.1.length = p.2.length := by
                intro p hp
                have hzip_eq : ∀ (A : List (List (Fin n))) (B : List (List (Fin m))),
                    tabShape A = tabShape B → ∀ q ∈ A.zip B, q.1.length = q.2.length := by
                  intro A
                  induction A with
                  | nil => simp
                  | cons x xs ihA =>
                    intro B hAB q hq
                    cases B with
                    | nil => simp [tabShape_def] at hAB
                    | cons y ys =>
                      simp only [tabShape_def, List.map_cons, List.cons.injEq] at hAB
                      simp only [List.zip_cons_cons, List.mem_cons] at hq
                      rcases hq with rfl | hq'
                      · exact hAB.1
                      · exact ihA ys hAB.2 q hq'
                rcases List.mem_append.1 hp with hp1 | hp2
                · exact hzip_eq S_pref T_pref (by
                    have := congrArg (List.take i) hshape_ST
                    simpa [S_pref, T_pref, tabShape_def, List.map_take] using this) p hp1
                · exact hzip_eq S_suf T_suf (by
                    have := congrArg (List.drop (i + 2)) hshape_ST
                    simpa [S_suf, T_suf, tabShape_def, List.map_drop] using this) p hp2
              have hnew_match :=
                shape_insertRowDesc_eq_match _ _ (ht.1.trans ht.2.1.symm) _
                  (shape_insertRowDesc_eq_match _ _ (ht.2.2.1.trans ht.2.2.2.1.symm) _
                    (shape_insertRowDesc_eq_match _ _ (ht.2.2.2.2.1.trans ht.2.2.2.2.2.symm) _
                      hbase_match))
              simp only [tabShape_def, List.map_map, Function.comp_def]
              exact List.map_congr_left fun p hp => hnew_match p hp
            · -- `IsPartition`
              have hold_eq : (P_pref ++ (a, b) :: (c, d) :: P_suf).map Prod.fst = S₁ := by
                rw [hS₁_split]; simp [hP_pref_fst, hP_suf_fst]
              have hps_part : IsPartition (tabShape (P_base.map Prod.fst)) := by
                have hsub : (tabShape (P_base.map Prod.fst)).Sublist σ.1 := by
                  rw [← hS₁, ← hold_eq]
                  simp only [P_base, tabShape_def, List.map_append, List.map_cons]
                  exact List.Sublist.append_left
                    (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.refl _))) _
                exact ⟨σ.2.1.1.sublist hsub, fun x hx => σ.2.1.2 x (hsub.subset hx)⟩
              exact shape_insertRowDesc_isPartition _ _ _
                (shape_insertRowDesc_isPartition _ _ _
                  (shape_insertRowDesc_isPartition _ _ _ hps_part))
            · -- `sum = D`
              have hsum_new : (tabShape (P_new.map Prod.fst)).sum =
                  t.2.1.length + t.2.2.2.1.length + t.2.2.2.2.2.1.length +
                    (tabShape (P_base.map Prod.fst)).sum := by
                simp only [P_new, sum_insertRowDesc]
                omega
              have hsum_old : D = a.length + c.length + (tabShape (P_base.map Prod.fst)).sum := by
                rw [← σ.2.2.1, ← hS₁, hS₁_split]
                simp only [P_base, tabShape_def, List.map_append, List.map_cons, List.sum_append,
                  List.sum_cons, hP_pref_fst, hP_suf_fst]
                omega
              have hkc : k < c.length := hk
              rw [hsum_new, hsum_old, ht.1, ht.2.2.1, ht.2.2.2.2.1]
              omega
            · -- `ShapeLt σ.1 (tabShape (P_new.map Prod.fst))`
              have hold_eq :
                  tabShape ((P_pref ++ (a, b) :: (c, d) :: P_suf).map Prod.fst) = σ.1 := by
                rw [← hS₁, hS₁_split]; simp [tabShape_def, hP_pref_fst, hP_suf_fst]
              rw [← hold_eq]
              exact shapeLt_replace_two_rows P_pref P_suf a c b d
                t.2.1 t.2.2.2.1 t.2.2.2.2.2.1 t.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.2
                (hold_eq.symm ▸ σ.2.1) ht.1
        rcases hL_build with ⟨L, hLprop, hLsum⟩
        refine ⟨L, hLprop, ?_⟩
        have hdiff : bidet ℤ S₁ T₁ -
            (L.map fun p => (p.1 : MvPolynomial (Fin n × Fin m) ℤ) * bidet ℤ p.2 T₁).sum =
            bidet ℤ S_pref T_pref *
              (L₂.map fun t => (t.1 : MvPolynomial (Fin n × Fin m) ℤ) *
                rowMinor ℤ t.2.1 t.2.2.1 *
                rowMinor ℤ t.2.2.2.1 t.2.2.2.2.1 *
                rowMinor ℤ t.2.2.2.2.2.1 t.2.2.2.2.2.2).sum *
              bidet ℤ S_suf T_suf := by
          rw [hbidet_S₁, hEq2, mul_add, add_mul, hLsum]
          ring
        rw [hdiff]
        exact hL₂_span
      -- Helper: column-nondecreasing iff adjacent rows are column-nondecreasing!
      have hnot_css_adj : ∀ {N : ℕ} (U : List (List (Fin N))) (hU : tabShape U = σ.1),
          (∀ r ∈ U, r.Pairwise (· < ·)) → ¬ IsConjSemistandard U →
          ∃ (i : ℕ) (hi : i + 1 < U.length) (k : ℕ) (hk : k < U[i + 1].length),
            U[i + 1][k]'hk < U[i][k]'(by
              have hpw := List.pairwise_iff_getElem.1 σ.2.1.1
              have h1 := hpw i (i + 1) (by simp [← hU, tabShape_def]; omega)
                (by simp [← hU, tabShape_def]; omega) (Nat.lt_succ_self i)
              simp only [← hU, tabShape_def, List.getElem_map] at h1
              omega) := by
        intro N U hU hinc hnot
        by_contra hall
        push Not at hall
        apply hnot
        refine ⟨hU.symm ▸ σ.2.1, hinc, ?_⟩
        intro i₁ i₂ h₁ h₂ hle j hj₁ hj₂
        -- Induction on `d = i₂ - i₁`.
        have hstep : ∀ d : ℕ, (hd : i₁ + d < U.length) →
            (hj : j < U[i₁ + d].length) → U[i₁][j]'hj₁ ≤ U[i₁ + d][j]'hj := by
          intro d
          induction d with
          | zero => intro _ _; exact le_rfl
          | succ d ihd =>
            intro hd hj
            have hpw := List.pairwise_iff_getElem.1 σ.2.1.1
            have hge := hpw (i₁ + d) (i₁ + d + 1)
              (by simp [← hU, tabShape_def]; omega)
              (by simp [← hU, tabShape_def]; omega) (Nat.lt_succ_self _)
            simp only [← hU, tabShape_def, List.getElem_map] at hge
            have hj' : j < U[i₁ + d + 1].length := by
              simpa [Nat.add_assoc] using hj
            have hj_prev : j < U[i₁ + d].length := by omega
            exact (ihd (by omega) hj_prev).trans (hall (i₁ + d) hd j hj')
        have hd_eq : i₁ + (i₂ - i₁) = i₂ := Nat.add_sub_cancel' hle
        have hres := hstep (i₂ - i₁) (hd_eq.symm ▸ h₂) (by simpa [hd_eq] using hj₂)
        simpa [hd_eq] using hres
      -- Prove the claim for fixed `S₀` (conjugate semistandard) and arbitrary row-increasing `T₀`
      -- by WF induction on `T₀` in lex order.
      have hstd_S : ∀ (T₀ : {T' : List (List (Fin m)) | tabShape T' = σ.1}),
          (∀ r ∈ T₀.1, r.Pairwise (· < ·)) →
          ∀ (S₀ : List (List (Fin n))),
            tabShape S₀ = σ.1 → IsConjSemistandard S₀ →
            IsStdBidetSpan σ.1 (bidet ℤ S₀ T₀.1) := by
        intro T₀
        induction T₀ using hwf_T.induction with
        | h T₀ ih_T =>
          intro hincT S₀ hS₀ hcssS
          have hT₀ : tabShape T₀.1 = σ.1 := T₀.2
          by_cases hcssT : IsConjSemistandard T₀.1
          · exact ⟨[(1, S₀, T₀.1)],
              by simp [IsStandardBitableau_def, hS₀, hT₀, hcssS, hcssT, shapeLe_refl], by simp⟩
          · rcases hnot_css_adj T₀.1 hT₀ hincT hcssT with ⟨i, hi, k, hk, hviol⟩
            have hlen_eq : S₀.length = T₀.1.length := by
              have := congrArg List.length (hS₀.trans hT₀.symm)
              simpa [tabShape_def] using this
            have hiS : i + 1 < S₀.length := hlen_eq.symm ▸ hi
            let a := T₀.1[i]'(by omega)
            let c := T₀.1[i + 1]'hi
            let b := S₀[i]'(by omega)
            let d := S₀[i + 1]'hiS
            have hshape_TS : tabShape T₀.1 = tabShape S₀ := hT₀.trans hS₀.symm
            have hab : a.length = b.length := by
              have := congrArg (fun l : List ℕ => l[i]?) hshape_TS
              simpa [tabShape_def, show i < T₀.1.length by omega,
                show i < S₀.length by omega] using this
            have hcd : c.length = d.length := by
              have := congrArg (fun l : List ℕ => l[i + 1]?) hshape_TS
              simpa [tabShape_def, hi, hiS] using this
            have hc_le_a : c.length ≤ a.length := by
              have hpw := List.pairwise_iff_getElem.1 σ.2.1.1
              have h1 := hpw i (i + 1) (by simp [← hT₀, tabShape_def]; omega)
                (by simp [← hT₀, tabShape_def]; omega) (Nat.lt_succ_self i)
              simpa [← hT₀, tabShape_def, a, c] using h1
            rcases twoRow_straightening a c b d rfl rfl hab.symm hcd.symm hc_le_a hk
              (hincT a (List.getElem_mem _)) (hincT c (List.getElem_mem _)) hviol
              with ⟨L₁, L₂, hL₁, hL₂, hEq2⟩
            -- Apply `MvPolynomial.rename Prod.swap` to `hEq2`!
            have hEq2' := congrArg (MvPolynomial.rename Prod.swap) hEq2
            simp only [map_add, map_mul, rename_swap_rowMinor] at hEq2'
            let S_pref := S₀.take i
            let S_suf := S₀.drop (i + 2)
            let T_pref := T₀.1.take i
            let T_suf := T₀.1.drop (i + 2)
            have hS₀_split : S₀ = S_pref ++ b :: d :: S_suf := by
              have h1 : S₀.drop i = b :: S₀.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
              have h2 : S₀.drop (i + 1) = d :: S_suf := List.drop_eq_getElem_cons hiS
              rw [← List.take_append_drop i S₀, h1, h2]
            have hT₀_split : T₀.1 = T_pref ++ a :: c :: T_suf := by
              have h1 : T₀.1.drop i = a :: T₀.1.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
              have h2 : T₀.1.drop (i + 1) = c :: T_suf := List.drop_eq_getElem_cons hi
              rw [← List.take_append_drop i T₀.1, h1, h2]
            have hpref_len : S_pref.length = T_pref.length := by
              simp [S_pref, T_pref, show i ≤ S₀.length by omega, show i ≤ T₀.1.length by omega]
            have hbid_T₀ : bidet ℤ S₀ T₀.1 =
                bidet ℤ S_pref T_pref * (rowMinor ℤ b a * rowMinor ℤ d c) *
                  bidet ℤ S_suf T_suf := by
              conv_lhs => rw [hS₀_split, hT₀_split]
              rw [bidet_append ℤ hpref_len, bidet_cons, bidet_cons]; ring
            rw [hbid_T₀, hEq2', mul_add, add_mul]
            refine isStdBidetSpan_add ?_ ?_
            · -- Part 1: every term in `L₁` has strictly lex-smaller `T' <_{lex} T₀` and same `S₀`!
              clear hEq2 hEq2' hbid_T₀
              induction L₁ with
              | nil => simp [isStdBidetSpan_zero]
              | cons t tl ih =>
                have ht := hL₁ t (List.mem_cons_self ..)
                simp only [List.map_cons, List.sum_cons, map_add, map_mul, map_intCast,
                  rename_swap_rowMinor, mul_add, add_mul]
                refine isStdBidetSpan_add ?_ (ih (fun x hx => hL₁ x (List.mem_cons_of_mem _ hx)))
                by_cases hndc : t.2.2.Nodup
                · rcases rowMinor_mergeSort_right (R := ℤ) d t.2.2 hndc with ⟨εc, hεc⟩
                  let c' := t.2.2.mergeSort (· ≤ ·)
                  let T' := T_pref ++ t.2.1 :: c' :: T_suf
                  have hT'_sh : tabShape T' = σ.1 := by
                    rw [← T₀.2, hT₀_split]
                    simp [T', tabShape_def, ht.1, c',
                      (List.mergeSort_perm t.2.2 (· ≤ ·)).length_eq, ht.2.1]
                  have hT'_inc : ∀ r ∈ T', r.Pairwise (· < ·) := by
                    intro r hr
                    simp only [T', List.mem_append, List.mem_cons] at hr
                    rcases hr with hr | rfl | rfl | hr
                    · exact hincT r (List.mem_of_mem_take hr)
                    · exact ht.2.2.1
                    · exact pairwise_lt_mergeSort hndc
                    · exact hincT r (List.mem_of_mem_drop hr)
                  have hT'_lex : List.Lex (List.Lex (· < ·)) T' T₀.1 := by
                    rw [hT₀_split]
                    have happ : ∀ (P : List (List (Fin m))) (l₁ l₂ : List (List (Fin m))),
                        List.Lex (List.Lex (· < ·)) l₁ l₂ →
                        List.Lex (List.Lex (· < ·)) (P ++ l₁) (P ++ l₂) := by
                      intro P l₁ l₂ h
                      induction P with
                      | nil => exact h
                      | cons x xs ihP => exact List.Lex.cons ihP
                    exact happ T_pref _ _ (List.Lex.rel ht.2.2.2)
                  have hbidT' : bidet ℤ S_pref T_pref *
                      ((t.1 : MvPolynomial (Fin n × Fin m) ℤ) *
                        rowMinor ℤ b t.2.1 * rowMinor ℤ d t.2.2) *
                      bidet ℤ S_suf T_suf =
                      ((t.1 * (εc : ℤ) : ℤ) : MvPolynomial (Fin n × Fin m) ℤ) *
                        bidet ℤ S₀ T' := by
                    have hb1 : bidet ℤ S₀ T' =
                        bidet ℤ S_pref T_pref * (rowMinor ℤ b t.2.1 * rowMinor ℤ d c') *
                          bidet ℤ S_suf T_suf := by
                      conv_lhs => rw [hS₀_split]
                      rw [bidet_append ℤ hpref_len, bidet_cons, bidet_cons]; ring
                    rw [hb1, hεc, Int.cast_mul]; ring
                  rw [hbidT']
                  exact isStdBidetSpan_smul _ (ih_T ⟨T', hT'_sh⟩ hT'_lex hT'_inc S₀ hS₀ hcssS)
                · rw [rowMinor_eq_zero_of_not_nodup_right hndc, mul_zero, mul_zero, zero_mul]
                  exact isStdBidetSpan_zero _
            · -- Part 2: every term in `L₂` has strictly larger shape `τ >_lex σ`!
              clear hEq2 hEq2' hbid_T₀
              induction L₂ with
              | nil => simp [isStdBidetSpan_zero]
              | cons t tl ih =>
                have ht := hL₂ t (List.mem_cons_self ..)
                simp only [List.map_cons, List.sum_cons, map_add, map_mul, map_intCast,
                  rename_swap_rowMinor, mul_add, add_mul]
                refine isStdBidetSpan_add ?_ (ih (fun x hx => hL₂ x (List.mem_cons_of_mem _ hx)))
                let P_pref := S_pref.zip T_pref
                let P_suf := S_suf.zip T_suf
                let P_base := P_pref ++ P_suf
                let P_new := insertRowDesc t.2.2.1 t.2.1
                  (insertRowDesc t.2.2.2.2.1 t.2.2.2.1
                    (insertRowDesc t.2.2.2.2.2.2 t.2.2.2.2.2.1 P_base))
                have hP_pref_fst : P_pref.map Prod.fst = S_pref :=
                  List.map_fst_zip (le_of_eq hpref_len)
                have hP_pref_snd : P_pref.map Prod.snd = T_pref :=
                  List.map_snd_zip (le_of_eq hpref_len.symm)
                have hsuf_len : S_suf.length = T_suf.length := by simp [S_suf, T_suf, hlen_eq]
                have hP_suf_fst : P_suf.map Prod.fst = S_suf :=
                  List.map_fst_zip (le_of_eq hsuf_len)
                have hP_suf_snd : P_suf.map Prod.snd = T_suf :=
                  List.map_snd_zip (le_of_eq hsuf_len.symm)
                have hbid_new : bidet ℤ (P_new.map Prod.fst) (P_new.map Prod.snd) =
                    rowMinor ℤ t.2.2.1 t.2.1 * rowMinor ℤ t.2.2.2.2.1 t.2.2.2.1 *
                    rowMinor ℤ t.2.2.2.2.2.2 t.2.2.2.2.2.1 *
                    bidet ℤ S_pref T_pref * bidet ℤ S_suf T_suf := by
                  rw [bidet_insertRowDesc _ _ (ht.2.1.trans ht.1.symm),
                    bidet_insertRowDesc _ _ (ht.2.2.2.1.trans ht.2.2.1.symm),
                    bidet_insertRowDesc _ _ (ht.2.2.2.2.2.trans ht.2.2.2.2.1.symm)]
                  simp only [P_base, List.map_append, hP_pref_fst, hP_pref_snd,
                    hP_suf_fst, hP_suf_snd]
                  rw [bidet_append ℤ hpref_len]; ring
                have hterm_eq : bidet ℤ S_pref T_pref *
                    ((t.1 : MvPolynomial (Fin n × Fin m) ℤ) * rowMinor ℤ t.2.2.1 t.2.1 *
                      rowMinor ℤ t.2.2.2.2.1 t.2.2.2.1 *
                      rowMinor ℤ t.2.2.2.2.2.2 t.2.2.2.2.2.1) *
                    bidet ℤ S_suf T_suf =
                    (t.1 : MvPolynomial (Fin n × Fin m) ℤ) *
                      bidet ℤ (P_new.map Prod.fst) (P_new.map Prod.snd) := by
                  rw [hbid_new]; ring
                rw [hterm_eq]
                refine isStdBidetSpan_smul t.1 (hlarger _ _ ?_ ?_ ?_ ?_)
                · have hbase_match : ∀ p ∈ P_base, p.1.length = p.2.length := by
                    intro p hp
                    have hzip_eq : ∀ (A : List (List (Fin n))) (B : List (List (Fin m))),
                        tabShape A = tabShape B → ∀ q ∈ A.zip B, q.1.length = q.2.length := by
                      intro A
                      induction A with
                      | nil => simp
                      | cons x xs ihA =>
                        intro B hAB q hq
                        cases B with
                        | nil => simp [tabShape_def] at hAB
                        | cons y ys =>
                          simp only [tabShape_def, List.map_cons, List.cons.injEq] at hAB
                          simp only [List.zip_cons_cons, List.mem_cons] at hq
                          rcases hq with rfl | hq'
                          · exact hAB.1
                          · exact ihA ys hAB.2 q hq'
                    rcases List.mem_append.1 hp with hp1 | hp2
                    · exact hzip_eq S_pref T_pref (by
                        have := congrArg (List.take i) hshape_TS.symm
                        simpa [S_pref, T_pref, tabShape_def, List.map_take] using this) p hp1
                    · exact hzip_eq S_suf T_suf (by
                        have := congrArg (List.drop (i + 2)) hshape_TS.symm
                        simpa [S_suf, T_suf, tabShape_def, List.map_drop] using this) p hp2
                  have hnew_match :=
                    shape_insertRowDesc_eq_match _ _ (ht.2.1.trans ht.1.symm) _
                      (shape_insertRowDesc_eq_match _ _ (ht.2.2.2.1.trans ht.2.2.1.symm) _
                        (shape_insertRowDesc_eq_match _ _ (ht.2.2.2.2.2.trans ht.2.2.2.2.1.symm) _
                          hbase_match))
                  simp only [tabShape_def, List.map_map, Function.comp_def]
                  exact List.map_congr_left fun p hp => hnew_match p hp
                · have hold_eq : (P_pref ++ (b, a) :: (d, c) :: P_suf).map Prod.fst = S₀ := by
                    rw [hS₀_split]; simp [hP_pref_fst, hP_suf_fst]
                  have hps_part : IsPartition (tabShape (P_base.map Prod.fst)) := by
                    have hsub : (tabShape (P_base.map Prod.fst)).Sublist σ.1 := by
                      rw [← hS₀, ← hold_eq]
                      simp only [P_base, tabShape_def, List.map_append, List.map_cons]
                      exact List.Sublist.append_left
                        (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.refl _))) _
                    exact ⟨σ.2.1.1.sublist hsub, fun x hx => σ.2.1.2 x (hsub.subset hx)⟩
                  exact shape_insertRowDesc_isPartition _ _ _
                    (shape_insertRowDesc_isPartition _ _ _
                      (shape_insertRowDesc_isPartition _ _ _ hps_part))
                · have hsum_new : (tabShape (P_new.map Prod.fst)).sum =
                      t.2.2.1.length + t.2.2.2.2.1.length + t.2.2.2.2.2.2.length +
                        (tabShape (P_base.map Prod.fst)).sum := by
                    simp only [P_new, sum_insertRowDesc]; omega
                  have hsum_old :
                      D = b.length + d.length + (tabShape (P_base.map Prod.fst)).sum := by
                    rw [← σ.2.2.1, ← hS₀, hS₀_split]
                    simp only [P_base, tabShape_def, List.map_append, List.map_cons,
                      List.sum_append,
                      List.sum_cons, hP_pref_fst, hP_suf_fst]
                    omega
                  have hkc : k < c.length := hk
                  rw [hsum_new, hsum_old, ht.2.1, ht.2.2.2.1, ht.2.2.2.2.2, hab, hcd]
                  omega
                · have hold_eq :
                      tabShape ((P_pref ++ (b, a) :: (d, c) :: P_suf).map Prod.fst) = σ.1 := by
                    rw [← hS₀, hS₀_split]; simp [tabShape_def, hP_pref_fst, hP_suf_fst]
                  rw [← hold_eq]
                  exact shapeLt_replace_two_rows P_pref P_suf b d a c
                    t.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.2 t.2.1 t.2.2.2.1 t.2.2.2.2.2.1
                    (hold_eq.symm ▸ σ.2.1) (by omega)
      -- Step 2: Now prove for ALL row-increasing `(S₀, T₀)` of shape `σ` by WF induction on `S₀`!
      have hwf_S : WellFounded (fun S₁ S₂ : {S' : List (List (Fin n)) | tabShape S' = σ.1} =>
          List.Lex (List.Lex (· < ·)) S₁.1 S₂.1) :=
        wf_on_finite
          (list_lex_irrefl (list_lex_irrefl (fun _ => lt_irrefl _)))
          (fun _ _ _ h1 h2 =>
            list_lex_trans (r := List.Lex (· < ·))
              (fun _ _ _ a b => list_lex_trans (r := (· < ·)) (fun _ _ _ => lt_trans) a b)
              h1 h2)
          (finite_tableaux_of_shape σ.1)
      have hall_inc : ∀ (S₀ : {S' : List (List (Fin n)) | tabShape S' = σ.1}),
          (∀ r ∈ S₀.1, r.Pairwise (· < ·)) →
          ∀ (T₀ : List (List (Fin m))),
            tabShape T₀ = σ.1 → (∀ r ∈ T₀, r.Pairwise (· < ·)) →
            IsStdBidetSpan σ.1 (bidet ℤ S₀.1 T₀) := by
        intro S₀
        induction S₀ using hwf_S.induction with
        | h S₀ ih_S =>
          intro hincS T₀ hT₀ hincT
          by_cases hcssS : IsConjSemistandard S₀.1
          · exact hstd_S ⟨T₀, hT₀⟩ hincT S₀.1 S₀.2 hcssS
          · rcases hnot_css_adj S₀.1 S₀.2 hincS hcssS with ⟨i, hi, k, hk, hviol⟩
            rcases hstep_S S₀.1 T₀ S₀.2 hT₀ hincS ⟨i, hi, k, hk, hviol⟩ with ⟨L, hLprop, hdiff⟩
            have hLspan : IsStdBidetSpan σ.1
                (L.map fun p => (p.1 : MvPolynomial (Fin n × Fin m) ℤ) * bidet ℤ p.2 T₀).sum := by
              clear hdiff
              induction L with
              | nil => simp [isStdBidetSpan_zero]
              | cons p tl ihL =>
                have hp := hLprop p (List.mem_cons_self ..)
                simp only [List.map_cons, List.sum_cons]
                exact isStdBidetSpan_add
                  (isStdBidetSpan_smul p.1 (ih_S ⟨p.2, hp.1⟩ hp.2.2 hp.2.1 T₀ hT₀ hincT))
                  (ihL (fun x hx => hLprop x (List.mem_cons_of_mem _ hx)))
            have hEq : bidet ℤ S₀.1 T₀ =
                (bidet ℤ S₀.1 T₀ -
                  (L.map fun p => (p.1 : MvPolynomial (Fin n × Fin m) ℤ) * bidet ℤ p.2 T₀).sum) +
                (L.map fun p => (p.1 : MvPolynomial (Fin n × Fin m) ℤ) * bidet ℤ p.2 T₀).sum := by
              ring
            rw [hEq]
            exact isStdBidetSpan_add hdiff hLspan
      -- Step 3: Reduce arbitrary `(S₀, T₀)` of shape `σ` to row-increasing via `bidet_sort_rows`.
      intro S₀ T₀ hS₀ hT₀
      rcases bidet_sort_rows S₀ T₀ (hS₀.trans hT₀.symm) with
        h0 | ⟨ε, S', T', hS', hT', hincS', hincT', hEq⟩
      · rw [h0]; exact isStdBidetSpan_zero _
      · rw [hEq]
        exact isStdBidetSpan_smul ε (hall_inc ⟨S', hS'.trans hS₀⟩ hincS' T' (hT'.trans hT₀) hincT')
  -- Apply `hmain` to `(S, T)`!
  by_cases hbd : ∀ x ∈ tabShape S, x ≤ B
  · exact hmain ⟨tabShape S, hpart, rfl, hbd⟩ S T rfl hshape.symm
  · push Not at hbd
    rw [hzero_of_gt S T hshape hbd]
    exact isStdBidetSpan_zero _

/-- Corollary: over any commutative ring `R`, every bideterminant `(S | T)` of partition shape `σ`
is an `R`-linear combination (in fact, integer-coefficient combination) of standard bideterminants
of shape `τ ≥_lex σ`. -/
theorem straightening_span {R : Type*} [CommRing R] {n m : ℕ}
    (S : List (List (Fin n))) (T : List (List (Fin m)))
    (hshape : tabShape S = tabShape T) (hpart : IsPartition (tabShape S)) :
    ∃ L : List (ℤ × List (List (Fin n)) × List (List (Fin m))),
      (∀ t ∈ L, IsStandardBitableau t.2.1 t.2.2 ∧ ShapeLe (tabShape S) (tabShape t.2.1)) ∧
      bidet R S T = (L.map fun t => (t.1 : MvPolynomial (Fin n × Fin m) R) *
        bidet R t.2.1 t.2.2).sum := by
  rcases straightening_span_int S T hshape hpart with ⟨L, hL, hEq⟩
  refine ⟨L, hL, ?_⟩
  have hmap := congrArg (MvPolynomial.map (Int.castRingHom R)) hEq
  rw [map_bidet] at hmap
  rw [hmap]
  clear hL hEq hmap
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, map_add, map_mul, map_intCast, map_bidet, ih]

end StraighteningSpan

end Papers.arxiv_2112_00792
