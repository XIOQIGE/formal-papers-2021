module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gal Amram, Amir Rubin, Gera Weiss, "A Cycle
   Joining Construction of the Prefer-Max De Bruijn Sequence", arXiv:2104.02999 (v1),
   https://arxiv.org/abs/2104.02999. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Cast.NeZero
public import Papers.arxiv_2104_02999.Preliminaries

/-!
# Key-Words and Cyclic Equivalence Classes

This module formalizes co-lexicographic key-words, their canonical cyclic periods, the
cycle decomposition `C_0, ..., C_{c(n, k) - 1}` of `DeBruijnVertex (Fin k) n`, and the
decrement-by-one closure property for key-words.

## Main declarations

- `Papers.arxiv_2104_02999.IsKeyWord`:
  predicate asserting that an `n`-word is co-lexicographically maximal among its cyclic
  rotations.
- `Papers.arxiv_2104_02999.isKeyWord_decrease`,
  `Papers.arxiv_2104_02999.isKeyWord_decrease_by_one`:
  decrementing the first nonzero symbol of a key-word preserves the key-word property.
- `Papers.arxiv_2104_02999.rotPeriod`, `Papers.arxiv_2104_02999.leadingZeros`,
  `Papers.arxiv_2104_02999.firstOfKey`, `Papers.arxiv_2104_02999.lastOfKey`,
  `Papers.arxiv_2104_02999.cycleOfKey`:
  computable cyclic period, leading-zero count, canonical endpoints `first(C_m)` and
  `last(C_m)`, and ordered cycle `C_m` of a key-word.
- `Papers.arxiv_2104_02999.keyWordList`, `Papers.arxiv_2104_02999.keyWordCount`,
  `Papers.arxiv_2104_02999.keyAt`, `Papers.arxiv_2104_02999.cycleAt`,
  `Papers.arxiv_2104_02999.keyOfVertex`, `Papers.arxiv_2104_02999.castSuccVertex`:
  sorted enumeration of all key-words of length `n` over `Fin k`, indexed cycles `C_m`,
  unique key-word rotation map, and alphabet-extension embedding.

## Source correspondence

Corresponds to Section 3.1 (cycles `C_m` and `key`, `first`, `last`, Example 5) and Section 3.2
(``) of `Cycle-joining.tex`
(`arXiv:2104.02999v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_02999

/-! ### Co-Lexicographic Key-Words -/

section KeyWords

/-- An `n`-word `u` over `[LT α]` is a key-word if every cyclic rotation of `u` is
co-lexicographically at most `u`. -/
def IsKeyWord {α : Type*} [LT α] {n : ℕ} (u : DeBruijnVertex α n) : Prop :=
  ∀ r : ℕ, vertexColexLE (rotateVertex u r) u

lemma isKeyWord_def {α : Type*} [LT α] {n : ℕ} (u : DeBruijnVertex α n) :
    IsKeyWord u = ∀ r : ℕ, vertexColexLE (rotateVertex u r) u := rfl

@[simp, grind =]
lemma isKeyWord_iff {α : Type*} [LT α] {n : ℕ} {u : DeBruijnVertex α n} :
    IsKeyWord u ↔ ∀ r : ℕ, vertexColexLE (rotateVertex u r) u := Iff.rfl

lemma isKeyWord_iff_forall_lt {α : Type*} [LT α] {n : ℕ} (hn : 0 < n)
    {u : DeBruijnVertex α n} :
    IsKeyWord u ↔ ∀ r : Fin n, vertexColexLE (rotateVertex u r.1) u := by
  rw [isKeyWord_iff]; refine ⟨fun h r ↦ h r.1, fun h r ↦ ?_⟩
  rw [← rotateVertex_mod u r]; exact h ⟨r % n, Nat.mod_lt r hn⟩

private lemma eq_of_length_zero {α : Type*} {u v : DeBruijnVertex α 0} : u = v := by
  ext1; rw [List.eq_nil_of_length_eq_zero u.length_val, List.eq_nil_of_length_eq_zero v.length_val]

private lemma pos_of_ne_length_zero {α : Type*} {n : ℕ} {u v : DeBruijnVertex α n}
    (h : u ≠ v) : 0 < n := by
  by_contra hn0; have hn_eq : n = 0 := by omega
  subst hn_eq; exact h eq_of_length_zero

/-- Decidability of the co-lexicographic key-word predicate `IsKeyWord`. -/
instance instDecidablePredIsKeyWord {α : Type*} [LinearOrder α] {n : ℕ} :
    DecidablePred (IsKeyWord (α := α) (n := n)) := by
  intro u; rcases n with _ | n'
  · exact decidable_of_iff True ⟨fun _ r ↦ by
      rw [eq_of_length_zero (u := rotateVertex u r) (v := u)]; exact vertexColexLE_refl u,
      fun _ ↦ trivial⟩
  · exact decidable_of_iff _ (isKeyWord_iff_forall_lt (Nat.succ_pos n')).symm

/-- `0^n` is a key-word. -/
lemma isKeyWord_allZeroVertex (k n : ℕ) [NeZero k] :
    IsKeyWord (allZeroVertex (Fin k) n) := fun r ↦ by
  have hrot : rotateVertex (allZeroVertex (Fin k) n) r = allZeroVertex (Fin k) n := by
    ext1; simp [val_allZeroVertex, List.rotate_replicate]
  rw [hrot]; exact vertexColexLE_refl _

/-- Two key-words that are rotations of one another must be equal. -/
lemma eq_of_isKeyWord_of_isRotation {α : Type*} [LinearOrder α] {n : ℕ}
    {u v : DeBruijnVertex α n} (hu : IsKeyWord u) (hv : IsKeyWord v)
    (hrot : IsRotation u v) : u = v := by
  rcases hrot with ⟨r, rfl⟩; obtain ⟨s, hs⟩ := isRotation_symm ⟨r, rfl⟩
  exact (vertexColexLE_antisymm (hu r) (by have := hv s; rwa [hs] at this)).symm

/-- Transitivity of `vertexColexLE` on `DeBruijnVertex α n`. -/
instance instIsTransVertexColexLE {α : Type*} [LinearOrder α] {n : ℕ} :
    IsTrans (DeBruijnVertex α n) vertexColexLE := ⟨fun _ _ _ ↦ vertexColexLE_trans⟩

/-- Antisymmetry of `vertexColexLE` on `DeBruijnVertex α n`. -/
instance instStdAntisymmVertexColexLE {α : Type*} [LinearOrder α] {n : ℕ} :
    Std.Antisymm (vertexColexLE (α := α) (n := n)) := ⟨fun _ _ ↦ vertexColexLE_antisymm⟩

/-- Totality of `vertexColexLE` on `DeBruijnVertex α n`. -/
instance instStdTotalVertexColexLE {α : Type*} [LinearOrder α] {n : ℕ} :
    Std.Total (vertexColexLE (α := α) (n := n)) := ⟨vertexColexLE_total⟩

private instance instIsTransFlipVertexColexLE {α : Type*} [LinearOrder α] {n : ℕ} :
    IsTrans (DeBruijnVertex α n) (fun a b ↦ vertexColexLE b a) :=
  ⟨fun _ _ _ hab hbc ↦ vertexColexLE_trans hbc hab⟩

private instance instStdAntisymmFlipVertexColexLE {α : Type*} [LinearOrder α] {n : ℕ} :
    Std.Antisymm (fun a b : DeBruijnVertex α n ↦ vertexColexLE b a) :=
  ⟨fun _ _ hab hba ↦ vertexColexLE_antisymm hba hab⟩

private instance instStdTotalFlipVertexColexLE {α : Type*} [LinearOrder α] {n : ℕ} :
    Std.Total (fun a b : DeBruijnVertex α n ↦ vertexColexLE b a) :=
  ⟨fun a b ↦ vertexColexLE_total b a⟩

private lemma head_sort_rotations_spec {n k : ℕ} (hn : 0 < n) (u : DeBruijnVertex (Fin k) n) :
    let S : Finset (DeBruijnVertex (Fin k) n) :=
      (Finset.univ : Finset (Fin n)).image (fun r ↦ rotateVertex u r.1)
    let L := S.sort (fun a b ↦ vertexColexLE b a)
    ∃ hL : L ≠ [], IsKeyWord (L.head hL) ∧ IsRotation u (L.head hL) := by
  intro S L
  have hmem0 : rotateVertex u 0 ∈ L := (Finset.mem_sort _).mpr
    (Finset.mem_image.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩)
  have hL : L ≠ [] := fun h0 ↦ by rw [h0] at hmem0; simp at hmem0
  obtain ⟨r₀, _, hr₀⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp (List.head_mem hL))
  refine ⟨hL, fun r ↦ ?_, ⟨r₀.1, hr₀⟩⟩
  have hrot_L : rotateVertex (L.head hL) r ∈ L := (Finset.mem_sort _).mpr (by
    rw [← hr₀, rotateVertex_add, ← rotateVertex_mod _ (r₀.1 + r)]
    exact Finset.mem_image.mpr ⟨⟨(r₀.1 + r) % n, Nat.mod_lt _ hn⟩, Finset.mem_univ _, rfl⟩)
  have hsorted := Finset.pairwise_sort S (fun a b : DeBruijnVertex (Fin k) n ↦ vertexColexLE b a)
  obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hrot_L
  have hhead_eq : L.head hL = L[0] := List.head_eq_getElem hL
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · rw [← hhead_eq] at hj_eq; rw [← hj_eq]; exact vertexColexLE_refl (L.head hL)
  · have hrel := List.pairwise_iff_getElem.mp hsorted 0 j (List.length_pos_of_ne_nil hL) hj hj_pos
    rw [← hhead_eq, hj_eq] at hrel; exact hrel

/-- Every `n`-word over `Fin k` (`k ≥ 1`) has a unique key-word among its rotations. -/
lemma existsUnique_isKeyWord_isRotation {n k : ℕ} (_hk : 1 ≤ k)
    (u : DeBruijnVertex (Fin k) n) :
    ∃! v : DeBruijnVertex (Fin k) n, IsKeyWord v ∧ IsRotation u v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨u, ⟨fun r ↦ ?_, isRotation_refl u⟩, fun _ _ ↦ eq_of_length_zero⟩
    rw [eq_of_length_zero (u := rotateVertex u r)]; exact vertexColexLE_refl u
  · obtain ⟨_, hkey, hrot⟩ := head_sort_rotations_spec hn u
    exact ⟨_, ⟨hkey, hrot⟩, fun _ ⟨hw1, hw2⟩ ↦
      eq_of_isKeyWord_of_isRotation hw1 hkey (isRotation_trans (isRotation_symm hw2) hrot)⟩

/-- Canonical representative: the unique key-word rotation of `u : DeBruijnVertex (Fin k) n`. -/
def keyOfVertex {n k : ℕ} (_hk : 1 ≤ k) (u : DeBruijnVertex (Fin k) n) :
    DeBruijnVertex (Fin k) n :=
  if n = 0 then u else
    let S := (Finset.univ : Finset (Fin n)).image (fun r ↦ rotateVertex u r.1)
    let L := S.sort (fun a b ↦ vertexColexLE b a)
    if hL : L = [] then u else L.head hL

lemma keyOfVertex_def {n k : ℕ} (hk : 1 ≤ k) (u : DeBruijnVertex (Fin k) n) :
    keyOfVertex hk u = if n = 0 then u else
      let S := (Finset.univ : Finset (Fin n)).image (fun r ↦ rotateVertex u r.1)
      let L := S.sort (fun a b ↦ vertexColexLE b a)
      if hL : L = [] then u else L.head hL := rfl

private lemma keyOfVertex_spec {n k : ℕ} (hk : 1 ≤ k) (u : DeBruijnVertex (Fin k) n) :
    IsKeyWord (keyOfVertex hk u) ∧ IsRotation u (keyOfVertex hk u) := by
  obtain ⟨v, hv, hv_uniq⟩ := existsUnique_isKeyWord_isRotation hk u
  have heq : keyOfVertex hk u = v := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [keyOfVertex, ↓reduceIte]
      exact hv_uniq u ⟨fun r ↦ by
        rw [eq_of_length_zero (u := rotateVertex u r)]; exact vertexColexLE_refl u,
        isRotation_refl u⟩
    · obtain ⟨hL, hkey, hrot⟩ := head_sort_rotations_spec hn u
      simp only [keyOfVertex, Nat.ne_of_gt hn, ↓reduceIte, hL, ↓reduceDIte]
      exact hv_uniq _ ⟨hkey, hrot⟩
  rw [heq]; exact hv

lemma keyOfVertex_isKeyWord {n k : ℕ} (hk : 1 ≤ k) (u : DeBruijnVertex (Fin k) n) :
    IsKeyWord (keyOfVertex hk u) := (keyOfVertex_spec hk u).1

lemma keyOfVertex_isRotation {n k : ℕ} (hk : 1 ≤ k) (u : DeBruijnVertex (Fin k) n) :
    IsRotation u (keyOfVertex hk u) := (keyOfVertex_spec hk u).2

lemma keyOfVertex_eq_of_isKeyWord_of_isRotation {n k : ℕ} (hk : 1 ≤ k)
    {u v : DeBruijnVertex (Fin k) n} (hv : IsKeyWord v) (hrot : IsRotation u v) :
    keyOfVertex hk u = v :=
  eq_of_isKeyWord_of_isRotation (keyOfVertex_isKeyWord hk u) hv
    (isRotation_trans (isRotation_symm (keyOfVertex_isRotation hk u)) hrot)

lemma keyOfVertex_eq_iff_isRotation {n k : ℕ} (hk : 1 ≤ k) (u v : DeBruijnVertex (Fin k) n) :
    keyOfVertex hk u = keyOfVertex hk v ↔ IsRotation u v := by
  refine ⟨fun heq ↦ ?_, fun hrot ↦ keyOfVertex_eq_of_isKeyWord_of_isRotation hk
    (keyOfVertex_isKeyWord hk v) (isRotation_trans hrot (keyOfVertex_isRotation hk v))⟩
  have h1 := keyOfVertex_isRotation hk u; rw [heq] at h1
  exact isRotation_trans h1 (isRotation_symm (keyOfVertex_isRotation hk v))

end KeyWords

/-! ### Key-Word Decomposition and Decrement Closure -/

section KeyWordStructure

private lemma exists_split_nonzero_last_of_ne_allZero {n k : ℕ} [NeZero k]
    {u : DeBruijnVertex (Fin k) n} (hne : u.val ≠ List.replicate n 0) :
    ∃ (p : List (Fin k)) (b : Fin k) (r : ℕ), 0 < b.1 ∧ u.val = p ++ [b] ++ List.replicate r 0 := by
  have hex : ∃ a ∈ u.val, a ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (List.eq_replicate_iff.mpr ⟨u.length_val, hall⟩)
  suffices h : ∀ (l : List (Fin k)), (∃ a ∈ l, a ≠ 0) →
      ∃ (r : ℕ) (p : List (Fin k)) (b : Fin k), 0 < b.1 ∧ l = p ++ [b] ++ List.replicate r 0 by
    obtain ⟨r, p, b, hb, hu⟩ := h u.val hex; exact ⟨p, b, r, hb, hu⟩
  intro l; induction l using List.reverseRecOn with
  | nil => rintro ⟨a, ha, _⟩; simp at ha
  | append_singleton xs x ih =>
    rintro ⟨a, ha, ha0⟩; by_cases hx : x = 0
    · subst hx
      have hex_xs : ∃ a ∈ xs, a ≠ 0 := by
        rcases List.mem_append.mp ha with h1 | h2
        · exact ⟨a, h1, ha0⟩
        · simp only [List.mem_singleton] at h2; exact absurd h2 ha0
      obtain ⟨r, p, b, hb, hxs⟩ := ih hex_xs
      exact ⟨r + 1, p, b, hb, by rw [hxs, List.replicate_succ']; simp only [List.append_assoc]⟩
    · exact ⟨0, xs, x, Nat.pos_of_ne_zero (fun h ↦ hx (Fin.ext h)), by simp⟩

/-- Any key-word `u ≠ 0^n` over `Fin k` has a nonzero final symbol. -/
lemma getLast_ne_zero_of_isKeyWord {n k : ℕ} [NeZero k] {u : DeBruijnVertex (Fin k) n}
    (hu : IsKeyWord u) (hne : u ≠ allZeroVertex (Fin k) n)
    (hne_nil : u.val ≠ []) : u.val.getLast hne_nil ≠ 0 := by
  intro hlast0
  obtain ⟨p, b, r, hb, hu_eq⟩ :=
    exists_split_nonzero_last_of_ne_allZero (fun h ↦ hne (DeBruijnVertex.ext h))
  have hr_pos : 0 < r := by
    by_contra hr0; obtain rfl : r = 0 := by omega
    rw [List.replicate_zero, List.append_nil] at hu_eq
    have hlast_eq : u.val.getLast hne_nil = b := by simp only [hu_eq, List.getLast_append_singleton]
    rw [← hlast_eq, hlast0] at hb; exact Nat.lt_irrefl 0 hb
  let v := rotateVertex u (p.length + 1)
  have hv_val : v.val = List.replicate r 0 ++ p ++ [b] := by
    simp only [v, val_rotateVertex, hu_eq]
    have hrot := List.rotate_append_length_eq (p ++ [b]) (List.replicate r (0 : Fin k))
    simp only [List.length_append, List.length_singleton] at hrot
    have hassoc : p ++ [b] ++ List.replicate r 0 = (p ++ [b]) ++ List.replicate r 0 := rfl
    rw [hassoc, hrot, List.append_assoc]
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
  have hlt : vertexColexLT u v := by
    rw [vertexColexLT_iff, colexLT_iff_exists_of_length_eq (by rw [u.length_val, v.length_val])]
    exact ⟨p ++ [b] ++ List.replicate r' 0, List.replicate (r' + 1) 0 ++ p, 0, b, [],
      by simp [hu_eq, List.replicate_succ', List.append_assoc],
      by simp [hv_val, List.append_assoc], Fin.lt_def.mpr hb⟩
  exact (not_vertexColexLT_iff_le.mpr (hu (p.length + 1))) hlt

private lemma eq_of_append_eq_of_length_eq {α : Type*} {a b c d : List α}
    (h : a ++ b = c ++ d) (hlen : b.length = d.length) : b = d := by
  have h1 := congrArg (List.drop a.length) h
  have ha : a.length = c.length := by
    have := congrArg List.length h; simp only [List.length_append] at this; omega
  rw [List.drop_left, ha, List.drop_left] at h1; exact h1

private lemma list_colexLT_append_right {α : Type*} [LinearOrder α] {u v s : List α}
    (h : colexLT u v) : colexLT (u ++ s) (v ++ s) := by
  rw [colexLT_iff, List.reverse_append, List.reverse_append]
  exact List.Lex.append_left (· < ·) (colexLT_iff.mp h) s.reverse

private lemma list_colexLT_of_append_right_lt {α : Type*} [LinearOrder α] {u v s : List α}
    (h : colexLT (u ++ s) (v ++ s)) : colexLT u v := by
  rcases lt_trichotomy u.reverse v.reverse with hlt | heq | hgt
  · exact colexLT_iff_lt_reverse.mpr hlt
  · rw [List.reverse_inj] at heq; subst heq
    exact absurd (colexLT_iff_lt_reverse.mp h) (lt_irrefl _)
  · have h' := list_colexLT_append_right (s := s) (colexLT_iff_lt_reverse.mpr hgt)
    exact absurd ((colexLT_iff_lt_reverse.mp h).trans (colexLT_iff_lt_reverse.mp h')) (lt_irrefl _)

private lemma list_colexLT_of_append_right_le {α : Type*} [LinearOrder α] {u v s : List α}
    (h : colexLE (u ++ s) (v ++ s)) : colexLE u v :=
  h.elim (fun hlt ↦ Or.inl (list_colexLT_of_append_right_lt hlt))
    (fun heq ↦ Or.inr (List.append_cancel_right heq))

private lemma colexLE_right_of_append_le {α : Type*} [LinearOrder α] {u₁ u₂ v₁ v₂ : List α}
    (hlen : u₂.length = v₂.length) (hle : colexLE (u₁ ++ u₂) (v₁ ++ v₂)) : colexLE u₂ v₂ := by
  rcases hle with hlt | heq
  · rcases colexLT_iff_strictSuffix_or_exists.mp hlt with ⟨⟨t, ht⟩, _⟩ |
        ⟨z₁, z₂, c, d, w, hz₁, hz₂, hcd⟩
    · exact Or.inr (eq_of_append_eq_of_length_eq ((List.append_assoc t u₁ u₂).trans ht) hlen)
    · by_cases hw : u₂.length ≤ w.length
      · set k := w.length - u₂.length
        have hw_eq : w = w.take k ++ w.drop k := (List.take_append_drop k w).symm
        have hdk : (w.drop k).length = u₂.length := by rw [List.length_drop]; omega
        have hu₂_eq : u₂ = w.drop k := by
          have h1 : (z₁ ++ c :: w.take k) ++ w.drop k = u₁ ++ u₂ := by
            rw [List.append_assoc]; change z₁ ++ c :: (w.take k ++ w.drop k) = u₁ ++ u₂
            rw [← hw_eq, ← hz₁]
          exact (eq_of_append_eq_of_length_eq h1 hdk).symm
        have hv₂_eq : v₂ = w.drop k := by
          have h1 : (z₂ ++ d :: w.take k) ++ w.drop k = v₁ ++ v₂ := by
            rw [List.append_assoc]; change z₂ ++ d :: (w.take k ++ w.drop k) = v₁ ++ v₂
            rw [← hw_eq, ← hz₂]
          exact (eq_of_append_eq_of_length_eq h1 (hdk.trans hlen)).symm
        exact Or.inr (hu₂_eq.trans hv₂_eq.symm)
      · have hw_lt : w.length + 1 ≤ u₂.length := by omega
        set k₁ := u₂.length - (w.length + 1); set k₂ := v₂.length - (w.length + 1)
        have hu₂_drop : u₂.drop k₁ = c :: w := eq_of_append_eq_of_length_eq
          (a := u₁ ++ u₂.take k₁) (c := z₁)
          (by rw [List.append_assoc, List.take_append_drop, hz₁])
          (by rw [List.length_drop, List.length_cons]; omega)
        have hv₂_drop : v₂.drop k₂ = d :: w := eq_of_append_eq_of_length_eq
          (a := v₁ ++ v₂.take k₂) (c := z₂)
          (by rw [List.append_assoc, List.take_append_drop, hz₂])
          (by rw [List.length_drop, List.length_cons]; omega)
        exact Or.inl (colexLT_iff_strictSuffix_or_exists.mpr (Or.inr ⟨u₂.take k₁, v₂.take k₂,
          c, d, w, by rw [← hu₂_drop, List.take_append_drop],
          by rw [← hv₂_drop, List.take_append_drop], hcd⟩))
  · exact Or.inr (eq_of_append_eq_of_length_eq heq hlen)

private lemma rotateVertex_replicate_cons {k n l q : ℕ} [NeZero k] (a : Fin k)
    (w : List (Fin k)) (hlen : (List.replicate l (0 : Fin k) ++ a :: w).length = n)
    (hq : q < w.length) :
    (rotateVertex (DeBruijnVertex.mk (List.replicate l (0 : Fin k) ++ a :: w) hlen)
      (l + 1 + q)).val = w.drop q ++ List.replicate l 0 ++ a :: w.take q := by
  have hw₁_len : (w.take q).length = q := List.length_take_of_le hq.le
  simp only [val_rotateVertex, DeBruijnVertex.val_mk]
  conv_lhs => rw [← List.take_append_drop q w]
  have hassoc : List.replicate l (0 : Fin k) ++ a :: (w.take q ++ w.drop q) =
      (List.replicate l (0 : Fin k) ++ a :: w.take q) ++ w.drop q := by simp [List.append_assoc]
  have hrot := List.rotate_append_length_eq
    (List.replicate l (0 : Fin k) ++ a :: w.take q) (w.drop q)
  have hpref_len : (List.replicate l (0 : Fin k) ++ a :: w.take q).length = l + 1 + q := by
    simp only [List.length_append, List.length_replicate, List.length_cons, hw₁_len]; omega
  rw [hpref_len] at hrot; rw [hassoc, hrot, List.append_assoc]

/-- General decrement closure: if `0^l ++ τ :: w` is a key-word and `σ < τ`, then
`0^l ++ σ :: w` is also a key-word. -/
theorem isKeyWord_decrease {n k : ℕ} [NeZero k] (l : ℕ) (σ τ : Fin k) (hστ : σ < τ)
    (w : List (Fin k)) (hlen : (List.replicate l (0 : Fin k) ++ τ :: w).length = n)
    (hkey : IsKeyWord (DeBruijnVertex.mk (List.replicate l (0 : Fin k) ++ τ :: w) hlen)) :
    IsKeyWord (DeBruijnVertex.mk (List.replicate l (0 : Fin k) ++ σ :: w)
      (calc (List.replicate l (0 : Fin k) ++ σ :: w).length = l + (w.length + 1) := by simp
        _ = (List.replicate l (0 : Fin k) ++ τ :: w).length := by simp
        _ = n := hlen)) := by
  let u : DeBruijnVertex (Fin k) n :=
    DeBruijnVertex.mk (List.replicate l (0 : Fin k) ++ τ :: w) hlen
  let u' : DeBruijnVertex (Fin k) n :=
    DeBruijnVertex.mk (List.replicate l (0 : Fin k) ++ σ :: w)
      (calc (List.replicate l (0 : Fin k) ++ σ :: w).length = l + (w.length + 1) := by simp
        _ = (List.replicate l (0 : Fin k) ++ τ :: w).length := by simp
        _ = n := hlen)
  change IsKeyWord u'
  by_cases hu'_zero : u' = allZeroVertex (Fin k) n
  · rw [hu'_zero]; exact isKeyWord_allZeroVertex k n
  · have hu_ne : u ≠ allZeroVertex (Fin k) n := fun hu0 ↦ by
      have hval : List.replicate l (0 : Fin k) ++ τ :: w = List.replicate n 0 := by
        simpa [u, val_allZeroVertex] using congrArg DeBruijnVertex.val hu0
      have hget : τ = 0 := by
        have h1 := congrArg (fun xs : List (Fin k) ↦ xs[l]?) hval
        simpa [show l < n by rw [← hlen]; simp] using h1
      have hlt : σ < (0 : Fin k) := hget ▸ hστ
      exact Nat.not_lt_zero σ.1 hlt
    have hu_ne_nil : u.val ≠ [] := fun h0 ↦ by have := congrArg List.length h0; simp [u] at this
    have hu_last := getLast_ne_zero_of_isKeyWord hkey hu_ne hu_ne_nil
    have hu'_ne_nil : u'.val ≠ [] := fun h0 ↦ by have := congrArg List.length h0; simp [u'] at this
    have hu'_last : 0 < (u'.val.getLast hu'_ne_nil).1 := by
      rcases w with _ | ⟨c, cs⟩
      · have hlast_eq : u'.val.getLast hu'_ne_nil = σ := by simp [u']
        rw [hlast_eq]; by_cases hσ0 : σ = 0
        · exfalso; apply hu'_zero; ext1
          simp only [u', val_allZeroVertex, DeBruijnVertex.val_mk, hσ0]
          have hlen' : l + 1 = n := by simpa [u] using hlen
          rw [← hlen', List.replicate_succ']
        · exact Nat.pos_of_ne_zero (fun h ↦ hσ0 (Fin.ext h))
      · have hassoc1 : List.replicate l (0 : Fin k) ++ τ :: c :: cs =
            (List.replicate l (0 : Fin k) ++ [τ]) ++ c :: cs := by simp [List.append_assoc]
        have hassoc2 : List.replicate l (0 : Fin k) ++ σ :: c :: cs =
            (List.replicate l (0 : Fin k) ++ [σ]) ++ c :: cs := by simp [List.append_assoc]
        have h1 : (List.replicate l (0 : Fin k) ++ τ :: c :: cs).getLast (by simp) =
            (c :: cs).getLast (List.cons_ne_nil c cs) := by
          simp only [hassoc1, List.getLast_append_of_ne_nil _ (List.cons_ne_nil c cs)]
        have h2 : u'.val.getLast hu'_ne_nil = (c :: cs).getLast (List.cons_ne_nil c cs) := by
          simp only [u', DeBruijnVertex.val_mk, hassoc2,
            List.getLast_append_of_ne_nil _ (List.cons_ne_nil c cs)]
        rw [h2, ← h1]; exact Nat.pos_of_ne_zero (fun h ↦ hu_last (Fin.ext h))
    have hlt_n : ∀ r' : ℕ, 0 < r' → r' < n → vertexColexLE (rotateVertex u' r') u' := by
      intro r' hr'_pos hr'_lt_n
      by_cases hr_le : r' ≤ l
      · have hsplit : List.replicate l (0 : Fin k) =
            List.replicate r' (0 : Fin k) ++ List.replicate (l - r') (0 : Fin k) := by
          rw [← List.replicate_add, Nat.add_sub_cancel' hr_le]
        have hrot_val : (rotateVertex u' r').val =
            (List.replicate (l - r') (0 : Fin k) ++ σ :: w) ++ List.replicate r' (0 : Fin k) := by
          simp only [val_rotateVertex, u', DeBruijnVertex.val_mk, hsplit, List.append_assoc]
          have hrot := List.rotate_append_length_eq (List.replicate r' (0 : Fin k))
            (List.replicate (l - r') (0 : Fin k) ++ σ :: w)
          simp only [List.length_replicate] at hrot; rw [hrot, List.append_assoc]
        obtain ⟨r'', hr''⟩ := Nat.exists_eq_succ_of_ne_zero hr'_pos.ne'
        have hrep_r : List.replicate r' (0 : Fin k) =
            List.replicate r'' (0 : Fin k) ++ [0] := by rw [hr'', List.replicate_succ']
        refine Or.inl ((colexLT_iff_exists_of_length_eq
          (by rw [(rotateVertex u' r').length_val, u'.length_val])).mpr
          ⟨List.replicate (l - r') 0 ++ σ :: w ++ List.replicate r'' 0, u'.val.dropLast, 0,
            u'.val.getLast hu'_ne_nil, [], by simp [hrot_val, hrep_r, List.append_assoc],
            by simpa using (List.dropLast_append_getLast hu'_ne_nil).symm,
            Fin.lt_def.mpr hu'_last⟩)
      · have hr_gt : l + 1 ≤ r' := by omega
        let q := r' - (l + 1)
        have hq_lt : q < w.length := by have := hlen; simp at this; omega
        have hr'_eq : r' = l + 1 + q := by omega
        let w₁ := w.take q; let w₂ := w.drop q
        have hw₁_len : w₁.length = q := List.length_take_of_le hq_lt.le
        have hrot_u : (rotateVertex u r').val = w₂ ++ List.replicate l 0 ++ τ :: w₁ := by
          rw [hr'_eq]; exact rotateVertex_replicate_cons τ w hlen hq_lt
        have hrot_u' : (rotateVertex u' r').val = w₂ ++ List.replicate l 0 ++ σ :: w₁ := by
          rw [hr'_eq]; exact rotateVertex_replicate_cons σ w _ hq_lt
        let p := w.take (w.length - (q + 1)); let rest := w.drop (w.length - (q + 1))
        have hrest_len : rest.length = q + 1 := by simp only [rest, List.length_drop]; omega
        obtain ⟨c, s, hrest_eq⟩ : ∃ (c : Fin k) (s : List (Fin k)), rest = c :: s := by
          rcases rest with _ | ⟨c, s⟩ <;> [simp at hrest_len; exact ⟨c, s, rfl⟩]
        have hs_len : s.length = q := by
          have := congrArg List.length hrest_eq; rw [hrest_len, List.length_cons] at this; omega
        have hw_cs : w = p ++ c :: s := by
          have h := (List.take_append_drop (w.length - (q + 1)) w).symm
          change w = p ++ rest at h; rw [hrest_eq] at h; exact h
        have hu_cs : u.val = (List.replicate l 0 ++ τ :: p) ++ c :: s := by
          simp [u, hw_cs, List.append_assoc]
        have hu'_cs : u'.val = (List.replicate l 0 ++ σ :: p) ++ c :: s := by
          simp [u', hw_cs, List.append_assoc]
        have hlen_u' : (rotateVertex u' r').val.length = u'.val.length := by
          rw [(rotateVertex u' r').length_val, u'.length_val]
        by_cases hw₁s : w₁ = s
        · have hle_u : colexLE ((w₂ ++ List.replicate l 0 ++ [τ]) ++ s)
              ((List.replicate l 0 ++ τ :: p ++ [c]) ++ s) := by
            have hrot_le := hkey r'
            rw [vertexColexLE_iff, colexLE_iff, hrot_u, hu_cs, hw₁s] at hrot_le
            simpa only [colexLE_iff, List.append_assoc, List.cons_append, List.nil_append]
              using hrot_le
          have hτc : τ ≤ c := by
            rcases list_colexLT_of_append_right_le hle_u with hlt | heq
            · rw [colexLT_iff] at hlt
              simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at hlt
              cases hlt with | rel h => exact h.le | cons _ => exact le_rfl
            · have := congrArg List.reverse heq
              simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
                List.cons.injEq] at this
              exact this.1.le
          refine Or.inl ((colexLT_iff_exists_of_length_eq hlen_u').mpr
            ⟨w₂ ++ List.replicate l 0, List.replicate l 0 ++ σ :: p, σ, c, s,
              by simp [hrot_u', hw₁s, List.append_assoc],
              by simp [hu'_cs, List.append_assoc], lt_of_lt_of_le hστ hτc⟩)
        · have hle_u : colexLE ((w₂ ++ List.replicate l 0 ++ [τ]) ++ w₁)
              ((List.replicate l 0 ++ τ :: p ++ [c]) ++ s) := by
            have hrot_le := hkey r'
            rw [vertexColexLE_iff, colexLE_iff, hrot_u, hu_cs] at hrot_le
            simpa only [colexLE_iff, List.append_assoc, List.cons_append, List.nil_append]
              using hrot_le
          have hlt_w₁s : colexLT w₁ s :=
            (colexLE_right_of_append_le (by simp [hw₁_len, hs_len]) hle_u).resolve_right hw₁s
          obtain ⟨y₁, y₂, a, b, x, hy₁, hy₂, hab⟩ :=
            (colexLT_iff_exists_of_length_eq (by simp [hw₁_len, hs_len])).mp hlt_w₁s
          refine Or.inl ((colexLT_iff_exists_of_length_eq hlen_u').mpr
            ⟨(w₂ ++ List.replicate l 0 ++ [σ]) ++ y₁,
              (List.replicate l 0 ++ σ :: p ++ [c]) ++ y₂, a, b, x,
              by simp [hrot_u', hy₁, List.append_assoc],
              by simp [hu'_cs, hy₂, List.append_assoc], hab⟩)
    intro r; have hn_pos : 0 < n := by simp at hlen; omega
    rw [← rotateVertex_mod u' r]
    rcases Nat.eq_zero_or_pos (r % n) with hmod0 | hmod_pos
    · rw [hmod0, rotateVertex_zero]; exact vertexColexLE_refl u'
    · exact hlt_n (r % n) hmod_pos (Nat.mod_lt r hn_pos)

/-- Decrement-by-one closure: if `0^l (σ + 1) w` is a key-word, then `0^l σ w` is also a
key-word. -/
theorem isKeyWord_decrease_by_one {n k : ℕ} [NeZero k] (l : ℕ) (σ : Fin k)
    (hσ : σ.1 + 1 < k) (w : List (Fin k))
    (hlen : (List.replicate l (0 : Fin k) ++ ⟨σ.1 + 1, hσ⟩ :: w).length = n)
    (hkey : IsKeyWord (DeBruijnVertex.mk
      (List.replicate l (0 : Fin k) ++ ⟨σ.1 + 1, hσ⟩ :: w) hlen)) :
    IsKeyWord (DeBruijnVertex.mk (List.replicate l (0 : Fin k) ++ σ :: w)
      (calc (List.replicate l (0 : Fin k) ++ σ :: w).length = l + (w.length + 1) := by simp
        _ = (List.replicate l (0 : Fin k) ++ ⟨σ.1 + 1, hσ⟩ :: w).length := by simp
        _ = n := hlen)) :=
  isKeyWord_decrease l σ ⟨σ.1 + 1, hσ⟩ (Fin.lt_def.mpr (Nat.lt_succ_self σ.1)) w hlen hkey

end KeyWordStructure

/-! ### Minimal Rotational Period and Leading Zeros -/

section RotationalPeriodAndLeadingZeros

/-- Minimal positive rotational period of `u : DeBruijnVertex α n` (`0` when `n = 0`, otherwise
the smallest `d ∈ {1, ..., n}` with `rotateVertex u d = u`). -/
def rotPeriod {α : Type*} [DecidableEq α] {n : ℕ} (u : DeBruijnVertex α n) : ℕ :=
  if n = 0 then 0
  else ((List.range n).find? (fun i ↦ decide (rotateVertex u (i + 1) = u))).getD (n - 1) + 1

lemma rotPeriod_def {α : Type*} [DecidableEq α] {n : ℕ} (u : DeBruijnVertex α n) :
    rotPeriod u = if n = 0 then 0
      else ((List.range n).find? (fun i ↦ decide (rotateVertex u (i + 1) = u))).getD (n - 1) + 1 :=
  rfl

@[simp, grind =]
lemma rotPeriod_zero {α : Type*} [DecidableEq α] (u : DeBruijnVertex α 0) : rotPeriod u = 0 := rfl

private lemma rotPeriod_spec {α : Type*} [DecidableEq α] {n : ℕ} (hn : 0 < n)
    (u : DeBruijnVertex α n) :
    0 < rotPeriod u ∧ rotPeriod u ≤ n ∧ rotateVertex u (rotPeriod u) = u ∧
      ∀ r : ℕ, 0 < r → r < rotPeriod u → rotateVertex u r ≠ u := by
  have hn0 : n ≠ 0 := hn.ne'
  let p : ℕ → Bool := fun i ↦ decide (rotateVertex u (i + 1) = u)
  have hmem_last : n - 1 ∈ List.range n := List.mem_range.mpr (Nat.sub_lt hn Nat.one_pos)
  have hp_last : p (n - 1) = true := by
    simp only [p, Nat.sub_add_cancel hn, rotateVertex_length, decide_true]
  have hne_none : (List.range n).find? p ≠ none := fun hnone ↦ by
    have hfalse := List.find?_eq_none.mp hnone (n - 1) hmem_last
    rw [hp_last] at hfalse; contradiction
  obtain ⟨i₀, hi₀⟩ := Option.ne_none_iff_exists'.mp hne_none
  have hper_eq : rotPeriod u = i₀ + 1 := by simp [rotPeriod, hn0, p, hi₀]
  obtain ⟨hp_i₀, k, hk_len, hk_get, hk_min⟩ := List.find?_eq_some_iff_getElem.mp hi₀
  have hk_lt : k < n := by simpa using hk_len
  have hi₀_eq : k = i₀ := by simpa [List.getElem_range] using hk_get
  subst hi₀_eq; rw [hper_eq]
  refine ⟨Nat.succ_pos k, hk_lt, of_decide_eq_true hp_i₀, fun r hr0 hr ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0.ne'
  have hp_j := hk_min j (by omega)
  simp only [List.getElem_range, p, Bool.not_eq_true', decide_eq_false_iff_not] at hp_j
  exact hp_j

lemma rotPeriod_pos {α : Type*} [DecidableEq α] {n : ℕ} (hn : 0 < n)
    (u : DeBruijnVertex α n) : 0 < rotPeriod u := (rotPeriod_spec hn u).1

lemma rotPeriod_le {α : Type*} [DecidableEq α] {n : ℕ} (u : DeBruijnVertex α n) :
    rotPeriod u ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  · exact (rotPeriod_spec hn u).2.1

@[simp, grind =]
lemma rotateVertex_rotPeriod {α : Type*} [DecidableEq α] {n : ℕ}
    (u : DeBruijnVertex α n) : rotateVertex u (rotPeriod u) = u := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  · exact (rotPeriod_spec hn u).2.2.1

lemma rotateVertex_ne_of_lt_rotPeriod {α : Type*} [DecidableEq α] {n : ℕ}
    (u : DeBruijnVertex α n) {r : ℕ} (hr0 : 0 < r) (hr : r < rotPeriod u) :
    rotateVertex u r ≠ u := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp at hr
  · exact (rotPeriod_spec hn u).2.2.2 r hr0 hr

private lemma rotateVertex_rotPeriod_mul {α : Type*} [DecidableEq α] {n : ℕ}
    (u : DeBruijnVertex α n) (q : ℕ) : rotateVertex u (rotPeriod u * q) = u := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← rotateVertex_add, ih, rotateVertex_rotPeriod]

lemma rotPeriod_dvd {α : Type*} [DecidableEq α] {n : ℕ} (hn : 0 < n)
    {u : DeBruijnVertex α n} {r : ℕ} (h : rotateVertex u r = u) : rotPeriod u ∣ r := by
  have hd_pos : 0 < rotPeriod u := rotPeriod_pos hn u
  have hmod : rotateVertex u (r % rotPeriod u) = u := by
    have hdiv := (Nat.div_add_mod r (rotPeriod u)).symm
    have h' := h
    conv_lhs at h' => rw [hdiv, ← rotateVertex_add, rotateVertex_rotPeriod_mul u (r / rotPeriod u)]
    exact h'
  rcases Nat.eq_zero_or_pos (r % rotPeriod u) with h0 | hpos
  · exact Nat.dvd_of_mod_eq_zero h0
  · exact absurd hmod (rotateVertex_ne_of_lt_rotPeriod u hpos (Nat.mod_lt r hd_pos))

lemma rotPeriod_dvd_length {α : Type*} [DecidableEq α] {n : ℕ} (hn : 0 < n)
    (u : DeBruijnVertex α n) : rotPeriod u ∣ n := rotPeriod_dvd hn (rotateVertex_length u)

lemma rotateVertex_mod_rotPeriod {α : Type*} [DecidableEq α] {n : ℕ}
    (u : DeBruijnVertex α n) (r : ℕ) : rotateVertex u (r % rotPeriod u) = rotateVertex u r := by
  conv_rhs =>
    rw [← Nat.div_add_mod r (rotPeriod u), ← rotateVertex_add,
      rotateVertex_rotPeriod_mul u (r / rotPeriod u)]

lemma rotateVertex_eq_iff_mod_rotPeriod {α : Type*} [DecidableEq α] {n : ℕ} (hn : 0 < n)
    (u : DeBruijnVertex α n) (r s : ℕ) :
    rotateVertex u r = rotateVertex u s ↔ r % rotPeriod u = s % rotPeriod u := by
  refine ⟨fun hrs ↦ ?_, fun hmod ↦ by rw [← rotateVertex_mod_rotPeriod u r, hmod,
    rotateVertex_mod_rotPeriod u s]⟩
  set d := rotPeriod u; have hd : 0 < d := rotPeriod_pos hn u
  set a := r % d; set b := s % d
  have ha : a < d := Nat.mod_lt r hd; have hb : b < d := Nat.mod_lt s hd
  have hab : rotateVertex u a = rotateVertex u b := by
    rw [rotateVertex_mod_rotPeriod, hrs, rotateVertex_mod_rotPeriod]
  have hstep : rotateVertex u (b + (d - a)) = u := by
    rw [← rotateVertex_add, ← hab, rotateVertex_add, Nat.add_sub_cancel' ha.le,
      rotateVertex_rotPeriod]
  obtain ⟨m, hm⟩ := rotPeriod_dvd hn hstep
  change b + (d - a) = d * m at hm
  have hm0 : m ≠ 0 := by rintro rfl; omega
  have hm2 : m < 2 := by
    by_contra hge; have hle : d * 2 ≤ d * m := Nat.mul_le_mul_left d (by omega); omega
  have hm1 : m = 1 := by omega
  rw [hm1, Nat.mul_one] at hm; omega

@[simp]
lemma rotPeriod_rotateVertex {α : Type*} [DecidableEq α] {n : ℕ}
    (u : DeBruijnVertex α n) (r : ℕ) : rotPeriod (rotateVertex u r) = rotPeriod u := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  · have h1 : rotPeriod (rotateVertex u r) ∣ rotPeriod u := rotPeriod_dvd hn
      (by rw [rotateVertex_add, Nat.add_comm, ← rotateVertex_add, rotateVertex_rotPeriod])
    obtain ⟨s, hs⟩ := isRotation_symm ⟨r, rfl⟩
    have h2 : rotPeriod u ∣ rotPeriod (rotateVertex u r) := by
      refine rotPeriod_dvd hn ?_
      calc rotateVertex u (rotPeriod (rotateVertex u r))
          = rotateVertex (rotateVertex (rotateVertex u r) s) (rotPeriod (rotateVertex u r)) := by
              rw [hs]
        _ = rotateVertex (rotateVertex u r) (rotPeriod (rotateVertex u r) + s) := by
              rw [rotateVertex_add, Nat.add_comm]
        _ = u := by rw [← rotateVertex_add, rotateVertex_rotPeriod, hs]
    exact Nat.dvd_antisymm h1 h2

lemma rotPeriod_eq_of_isRotation {α : Type*} [DecidableEq α] {n : ℕ}
    {u v : DeBruijnVertex α n} (h : IsRotation u v) : rotPeriod u = rotPeriod v := by
  rcases h with ⟨r, rfl⟩; exact (rotPeriod_rotateVertex u r).symm

@[simp]
lemma rotPeriod_allZeroVertex {α : Type*} [DecidableEq α] [Zero α] {n : ℕ} (hn : 0 < n) :
    rotPeriod (allZeroVertex α n) = 1 :=
  Nat.dvd_one.mp (rotPeriod_dvd hn (by ext1; simp [val_allZeroVertex, List.rotate_replicate]))

lemma lt_rotPeriod_of_replicate_prefix {k n l : ℕ} [NeZero k]
    {u : DeBruijnVertex (Fin k) n} (hne : u ≠ allZeroVertex (Fin k) n)
    (hpref : List.replicate l (0 : Fin k) <+: u.val) : l < rotPeriod u := by
  have hn : 0 < n := pos_of_ne_length_zero hne
  by_contra hle; have hd_le : rotPeriod u ≤ l := by omega
  have hd_pos : 0 < rotPeriod u := rotPeriod_pos hn u
  have hl_lt : l < n := by
    rcases hpref with ⟨rest, hrest⟩
    have hlen := congrArg List.length hrest
    simp only [List.length_append, List.length_replicate, u.length_val] at hlen
    by_contra hl_ge; have hrest0 : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hl_eq : l = n := by omega
    subst hrest0 hl_eq; apply hne; ext1; simpa [val_allZeroVertex] using hrest.symm
  apply hne; ext1
  refine List.ext_getElem (by rw [u.length_val, val_allZeroVertex, List.length_replicate])
    fun i hi₁ _ ↦ ?_
  have hi_u : i < u.val.length := hi₁
  rw [u.length_val] at hi₁; simp only [val_allZeroVertex, List.getElem_replicate]
  set d := rotPeriod u; set j := i % d; set s := d * (i / d)
  have hj_lt : j < d := Nat.mod_lt i hd_pos
  have hsj : s + j = i := Nat.div_add_mod i d
  have hs_lt : s < n := by omega
  have hj_l : j < l := lt_of_lt_of_le hj_lt hd_le
  have hj_u : j < u.val.length := by rw [u.length_val]; exact lt_trans hj_l hl_lt
  have hrot_s : (rotateVertex u s).val = u.val :=
    congrArg DeBruijnVertex.val (rotateVertex_rotPeriod_mul u (i / d))
  have hdrop_len : j < (u.val.drop s).length := by
    simp only [List.length_drop, u.length_val]; omega
  have hu_ij : u.val[i]'hi_u = u.val[j]'hj_u := by
    have h1 : (rotateVertex u s).val[j]? = u.val[j]? :=
      congrArg (fun xs : List (Fin k) ↦ xs[j]?) hrot_s
    rw [val_rotateVertex, List.rotate_eq_drop_append_take (by rw [u.length_val]; exact hs_lt.le),
      List.getElem?_append_left hdrop_len, List.getElem?_drop] at h1
    simp only [hsj, List.getElem?_eq_getElem hi_u, List.getElem?_eq_getElem hj_u,
      Option.some.injEq] at h1
    exact h1
  rw [hu_ij]; rcases hpref with ⟨rest, hrest⟩
  have hpref_len : j < (List.replicate l (0 : Fin k)).length := by
    simp only [List.length_replicate]; exact hj_l
  have hget : (List.replicate l (0 : Fin k) ++ rest)[j]'(by
      simp only [List.length_append, List.length_replicate]; omega) =
      (List.replicate l (0 : Fin k))[j]'hpref_len :=
    List.getElem_append_left hpref_len
  simp only [List.getElem_replicate] at hget
  exact (show u.val[j]'hj_u = (List.replicate l (0 : Fin k) ++ rest)[j]'(by
    simp only [List.length_append, List.length_replicate]; omega) by simp only [← hrest]).trans hget

/-- Number of leading zeros in `u : DeBruijnVertex (Fin k) n`. -/
def leadingZeros {k n : ℕ} (u : DeBruijnVertex (Fin k) n) : ℕ :=
  (u.val.takeWhile (fun a : Fin k ↦ decide (a.1 = 0))).length

lemma leadingZeros_def {k n : ℕ} (u : DeBruijnVertex (Fin k) n) :
    leadingZeros u = (u.val.takeWhile (fun a : Fin k ↦ decide (a.1 = 0))).length := rfl

lemma leadingZeros_eq_takeWhile {k n : ℕ} [NeZero k] (u : DeBruijnVertex (Fin k) n) :
    leadingZeros u = (u.val.takeWhile (· == 0)).length := by
  have hpred : (fun a : Fin k ↦ decide (a.1 = 0)) = (· == (0 : Fin k)) := by
    funext a; by_cases h : a.1 = 0 <;> simp [h, Fin.ext_iff]
  rw [leadingZeros_def, hpred]

private lemma exists_takeWhile_zero_cons_of_ne_replicate {k : ℕ} [NeZero k] :
    ∀ (xs : List (Fin k)), xs ≠ List.replicate xs.length 0 →
      ∃ (σ : Fin k) (hσ : σ.1 + 1 < k) (w : List (Fin k)),
        (xs.takeWhile (· == 0)).length < xs.length ∧
        xs = List.replicate (xs.takeWhile (· == 0)).length 0 ++ ⟨σ.1 + 1, hσ⟩ :: w
  | [], hne => absurd rfl hne
  | a :: tail, hne => by
    by_cases ha : a = 0
    · subst ha
      have htail : tail ≠ List.replicate tail.length 0 := fun h ↦
        hne (by rw [h]; simp only [List.length_cons, List.length_replicate, List.replicate_succ])
      obtain ⟨σ, hσ, w, hlt, heq⟩ := exists_takeWhile_zero_cons_of_ne_replicate tail htail
      have htw : ((0 : Fin k) :: tail).takeWhile (· == 0) =
          (0 : Fin k) :: tail.takeWhile (· == 0) := by simp
      rw [htw, List.length_cons, List.length_cons, List.replicate_succ]
      refine ⟨σ, hσ, w, Nat.succ_lt_succ hlt, ?_⟩
      conv_lhs => rw [heq]
      rfl
    · have ha_pos : 0 < a.1 := Nat.pos_of_ne_zero (fun h ↦ ha (Fin.ext h))
      let σ : Fin k := ⟨a.1 - 1, by omega⟩
      have hσ : σ.1 + 1 < k := by change a.1 - 1 + 1 < k; omega
      have ha_eq : (⟨σ.1 + 1, hσ⟩ : Fin k) = a := Fin.ext (by change a.1 - 1 + 1 = a.1; omega)
      have htw : (a :: tail).takeWhile (· == 0) = [] := by simp [ha]
      rw [htw, List.length_nil, List.replicate_zero]
      refine ⟨σ, hσ, tail, List.length_pos_of_ne_nil (List.cons_ne_nil a tail), ?_⟩
      simp [ha_eq]

/-- Every `u ≠ 0^n` over `Fin k` decomposes at its first nonzero symbol as
`0^(leadingZeros u) ++ (σ + 1) :: w` with `leadingZeros u < n`. -/
lemma exists_eq_replicate_zero_cons_of_ne_allZero {k n : ℕ} [NeZero k]
    {u : DeBruijnVertex (Fin k) n} (hne : u ≠ allZeroVertex (Fin k) n) :
    ∃ (σ : Fin k) (hσ : σ.1 + 1 < k) (w : List (Fin k)),
      leadingZeros u < n ∧
      u.val = List.replicate (leadingZeros u) 0 ++ ⟨σ.1 + 1, hσ⟩ :: w := by
  have hval_ne : u.val ≠ List.replicate u.val.length 0 := by
    rw [u.length_val]; exact fun h ↦ hne (DeBruijnVertex.ext h)
  obtain ⟨σ, hσ, w, hlt, heq⟩ := exists_takeWhile_zero_cons_of_ne_replicate u.val hval_ne
  rw [← leadingZeros_eq_takeWhile u] at hlt heq; rw [u.length_val] at hlt
  exact ⟨σ, hσ, w, hlt, heq⟩

@[simp]
lemma leadingZeros_allZeroVertex (k n : ℕ) [NeZero k] :
    leadingZeros (allZeroVertex (Fin k) n) = n := by
  rw [leadingZeros_eq_takeWhile, val_allZeroVertex]
  induction n with
  | zero => simp
  | succ _ _ => simp [List.replicate_succ]

lemma leadingZeros_lt_of_ne_allZero {k n : ℕ} [NeZero k]
    {u : DeBruijnVertex (Fin k) n} (hne : u ≠ allZeroVertex (Fin k) n) : leadingZeros u < n :=
  (exists_eq_replicate_zero_cons_of_ne_allZero hne).choose_spec.choose_spec.choose_spec.1

lemma replicate_leadingZeros_prefix {k n : ℕ} [NeZero k] (u : DeBruijnVertex (Fin k) n) :
    List.replicate (leadingZeros u) (0 : Fin k) <+: u.val := by
  by_cases h : u = allZeroVertex (Fin k) n
  · subst h; simp [val_allZeroVertex]
  · obtain ⟨σ, hσ, w, _, hu⟩ := exists_eq_replicate_zero_cons_of_ne_allZero h
    exact ⟨⟨σ.1 + 1, hσ⟩ :: w, hu.symm⟩

lemma leadingZeros_lt_rotPeriod {k n : ℕ} [NeZero k]
    {u : DeBruijnVertex (Fin k) n} (hne : u ≠ allZeroVertex (Fin k) n) :
    leadingZeros u < rotPeriod u :=
  lt_rotPeriod_of_replicate_prefix hne (replicate_leadingZeros_prefix u)

lemma leadingZeros_eq_of_eq_replicate_zero_cons {k n l : ℕ} [NeZero k]
    {u : DeBruijnVertex (Fin k) n} {σ : Fin k} {hσ : σ.1 + 1 < k} {w : List (Fin k)}
    (hu : u.val = List.replicate l 0 ++ ⟨σ.1 + 1, hσ⟩ :: w) : leadingZeros u = l := by
  rw [leadingZeros_eq_takeWhile, hu]
  induction l with
  | zero =>
    have hne0 : (⟨σ.1 + 1, hσ⟩ : Fin k) ≠ 0 := fun h ↦ by
      have := congrArg Fin.val h; simp at this
    simp [hne0]
  | succ _ _ => simp [List.replicate_succ]

end RotationalPeriodAndLeadingZeros

/-! ### Canonical Cycle Endpoints and Ordered Cycles -/

section CyclesOfKeyWords

/-- First word `first(C)` of the cycle of a key-word `u` (`0^n` if `u = 0^n`, otherwise
`w 0^l (σ + 1)` where `u = 0^l (σ + 1) w`). -/
def firstOfKey {k n : ℕ} [NeZero k] (u : DeBruijnVertex (Fin k) n) : DeBruijnVertex (Fin k) n :=
  if u = allZeroVertex (Fin k) n then u else rotateVertex u (leadingZeros u + 1)

/-- Last word `last(C)` of the cycle of a key-word `u` (`0^n` if `u = 0^n`, otherwise
`(σ + 1) w 0^l` where `u = 0^l (σ + 1) w`). -/
def lastOfKey {k n : ℕ} [NeZero k] (u : DeBruijnVertex (Fin k) n) : DeBruijnVertex (Fin k) n :=
  if u = allZeroVertex (Fin k) n then u else rotateVertex u (leadingZeros u)

/-- Ordered cycle `C` of a key-word `u`, starting at `firstOfKey u` and stepping by left cyclic
rotation through `rotPeriod u` vertices. -/
def cycleOfKey {k n : ℕ} [NeZero k] (u : DeBruijnVertex (Fin k) n) :
    List (DeBruijnVertex (Fin k) n) :=
  (List.range (rotPeriod u)).map (fun r ↦ rotateVertex (firstOfKey u) r)

lemma firstOfKey_def {k n : ℕ} [NeZero k] (u : DeBruijnVertex (Fin k) n) :
    firstOfKey u =
      if u = allZeroVertex (Fin k) n then u else rotateVertex u (leadingZeros u + 1) := rfl

lemma lastOfKey_def {k n : ℕ} [NeZero k] (u : DeBruijnVertex (Fin k) n) :
    lastOfKey u =
      if u = allZeroVertex (Fin k) n then u else rotateVertex u (leadingZeros u) := rfl

lemma cycleOfKey_def {k n : ℕ} [NeZero k] (u : DeBruijnVertex (Fin k) n) :
    cycleOfKey u = (List.range (rotPeriod u)).map (fun r ↦ rotateVertex (firstOfKey u) r) := rfl

@[simp] lemma firstOfKey_allZeroVertex (k n : ℕ) [NeZero k] :
    firstOfKey (allZeroVertex (Fin k) n) = allZeroVertex (Fin k) n := by simp [firstOfKey]

@[simp] lemma lastOfKey_allZeroVertex (k n : ℕ) [NeZero k] :
    lastOfKey (allZeroVertex (Fin k) n) = allZeroVertex (Fin k) n := by simp [lastOfKey]

@[simp] lemma cycleOfKey_allZeroVertex (k n : ℕ) [NeZero k] (hn : 0 < n) :
    cycleOfKey (allZeroVertex (Fin k) n) = [allZeroVertex (Fin k) n] := by simp [cycleOfKey, hn]

private lemma ne_allZero_of_eq_replicate_zero_cons {k n l : ℕ} [NeZero k]
    {u : DeBruijnVertex (Fin k) n} {σ : Fin k} {hσ : σ.1 + 1 < k} {w : List (Fin k)}
    (hu : u.val = List.replicate l 0 ++ ⟨σ.1 + 1, hσ⟩ :: w) :
    u ≠ allZeroVertex (Fin k) n := fun h0 ↦ by
  have hmem : (⟨σ.1 + 1, hσ⟩ : Fin k) ∈ u.val := by simp [hu]
  rw [h0, val_allZeroVertex] at hmem
  have := congrArg Fin.val (List.eq_of_mem_replicate hmem); simp at this

lemma firstOfKey_eq_of_eq_replicate_zero_cons {k n l : ℕ} [NeZero k]
    {u : DeBruijnVertex (Fin k) n} {σ : Fin k} {hσ : σ.1 + 1 < k} {w : List (Fin k)}
    (hu : u.val = List.replicate l 0 ++ ⟨σ.1 + 1, hσ⟩ :: w) :
    (firstOfKey u).val = w ++ List.replicate l 0 ++ [⟨σ.1 + 1, hσ⟩] := by
  have hne := ne_allZero_of_eq_replicate_zero_cons hu
  have hl := leadingZeros_eq_of_eq_replicate_zero_cons hu
  rw [firstOfKey]; split_ifs
  · contradiction
  · simp only [hl, val_rotateVertex, hu]
    have hrot := List.rotate_append_length_eq
      (List.replicate l (0 : Fin k) ++ ([⟨σ.1 + 1, hσ⟩] : List (Fin k))) w
    have hlen : (List.replicate l (0 : Fin k) ++ ([⟨σ.1 + 1, hσ⟩] : List (Fin k))).length =
        l + 1 := by simp
    have hassoc : List.replicate l (0 : Fin k) ++ ⟨σ.1 + 1, hσ⟩ :: w =
        (List.replicate l (0 : Fin k) ++ ([⟨σ.1 + 1, hσ⟩] : List (Fin k))) ++ w := by
      simp [List.append_assoc]
    rw [hlen] at hrot; rw [hassoc, hrot, List.append_assoc]

lemma lastOfKey_eq_of_eq_replicate_zero_cons {k n l : ℕ} [NeZero k]
    {u : DeBruijnVertex (Fin k) n} {σ : Fin k} {hσ : σ.1 + 1 < k} {w : List (Fin k)}
    (hu : u.val = List.replicate l 0 ++ ⟨σ.1 + 1, hσ⟩ :: w) :
    (lastOfKey u).val = ⟨σ.1 + 1, hσ⟩ :: w ++ List.replicate l 0 := by
  have hne := ne_allZero_of_eq_replicate_zero_cons hu
  have hl := leadingZeros_eq_of_eq_replicate_zero_cons hu
  rw [lastOfKey]; split_ifs
  · contradiction
  · simp only [hl, val_rotateVertex, hu]
    have hrot := List.rotate_append_length_eq
      (List.replicate l (0 : Fin k)) (⟨σ.1 + 1, hσ⟩ :: w)
    simp only [List.length_replicate] at hrot; rw [hrot, List.cons_append]

lemma isRotation_firstOfKey {k n : ℕ} [NeZero k] (u : DeBruijnVertex (Fin k) n) :
    IsRotation u (firstOfKey u) := by
  rw [firstOfKey]; split_ifs; · exact isRotation_refl u
  · exact ⟨leadingZeros u + 1, rfl⟩

lemma isRotation_lastOfKey {k n : ℕ} [NeZero k] (u : DeBruijnVertex (Fin k) n) :
    IsRotation u (lastOfKey u) := by
  rw [lastOfKey]; split_ifs; · exact isRotation_refl u
  · exact ⟨leadingZeros u, rfl⟩

lemma rotPeriod_firstOfKey {k n : ℕ} [NeZero k] (u : DeBruijnVertex (Fin k) n) :
    rotPeriod (firstOfKey u) = rotPeriod u :=
  (rotPeriod_eq_of_isRotation (isRotation_firstOfKey u)).symm

lemma cycleOfKey_nodup {k n : ℕ} [NeZero k] (u : DeBruijnVertex (Fin k) n) :
    (cycleOfKey u).Nodup := by
  rw [cycleOfKey]; refine List.nodup_range.map_on fun r hr s hs hrs ↦ ?_
  rw [List.mem_range] at hr hs
  have hn : 0 < n := by
    by_contra hn0; have hn_eq : n = 0 := by omega
    subst hn_eq; exact False.elim (by simp at hr)
  have hper : rotPeriod (firstOfKey u) = rotPeriod u := rotPeriod_firstOfKey u
  have hmod := (rotateVertex_eq_iff_mod_rotPeriod hn (firstOfKey u) r s).mp hrs
  rw [hper, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs] at hmod; exact hmod

@[simp, grind =] lemma length_cycleOfKey {k n : ℕ} [NeZero k] (u : DeBruijnVertex (Fin k) n) :
    (cycleOfKey u).length = rotPeriod u := by simp [cycleOfKey]

lemma mem_cycleOfKey_iff {k n : ℕ} [NeZero k] (hn : 0 < n)
    {u v : DeBruijnVertex (Fin k) n} : v ∈ cycleOfKey u ↔ IsRotation u v := by
  have hrot_equiv : IsRotation u v ↔ IsRotation (firstOfKey u) v :=
    ⟨fun huv ↦ isRotation_trans (isRotation_symm (isRotation_firstOfKey u)) huv,
      fun hfv ↦ isRotation_trans (isRotation_firstOfKey u) hfv⟩
  rw [hrot_equiv, cycleOfKey, List.mem_map]
  refine ⟨fun ⟨r, _, hr⟩ ↦ ⟨r, hr⟩, fun ⟨r, hr⟩ ↦ ⟨r % rotPeriod u,
    List.mem_range.mpr (Nat.mod_lt r (rotPeriod_pos hn u)), ?_⟩⟩
  rw [← rotPeriod_firstOfKey u, rotateVertex_mod_rotPeriod, hr]

lemma keyOfVertex_eq_of_mem_cycleOfKey {n k : ℕ} [NeZero k]
    {u v : DeBruijnVertex (Fin k) n} (hu : IsKeyWord u) (hv : v ∈ cycleOfKey u) :
    keyOfVertex NeZero.one_le v = u := by
  have hn : 0 < n := by
    by_contra hn0; have hn_eq : n = 0 := by omega
    subst hn_eq; exact False.elim (by simp [cycleOfKey] at hv)
  exact keyOfVertex_eq_of_isKeyWord_of_isRotation NeZero.one_le hu
    (isRotation_symm ((mem_cycleOfKey_iff hn).mp hv))

lemma head?_cycleOfKey {k n : ℕ} [NeZero k] (hn : 0 < n) (u : DeBruijnVertex (Fin k) n) :
    (cycleOfKey u).head? = some (firstOfKey u) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (rotPeriod_pos hn u).ne'
  simp [cycleOfKey, hd, List.range_succ_eq_map]

lemma cycleOfKey_ne_nil {k n : ℕ} [NeZero k] (hn : 0 < n) (u : DeBruijnVertex (Fin k) n) :
    cycleOfKey u ≠ [] := fun h0 ↦ by have := head?_cycleOfKey hn u; rw [h0] at this; simp at this

lemma getLast_cycleOfKey {k n : ℕ} [NeZero k] (u : DeBruijnVertex (Fin k) n)
    (hne : cycleOfKey u ≠ []) : (cycleOfKey u).getLast hne = lastOfKey u := by
  have hd_pos : 0 < rotPeriod u := by
    have hlen : 0 < (cycleOfKey u).length := List.length_pos_of_ne_nil hne
    simpa [length_cycleOfKey] using hlen
  rw [List.getLast_eq_getElem]
  simp only [cycleOfKey, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
  rw [firstOfKey, lastOfKey]; split_ifs with h0
  · subst h0
    have hn : 0 < n := by
      by_contra hn0; have hn_eq : n = 0 := by omega
      subst hn_eq; exact False.elim (by simp at hd_pos)
    simp [hn]
  · rw [rotateVertex_add, show leadingZeros u + 1 + (rotPeriod u - 1) =
      rotPeriod u + leadingZeros u by omega, ← rotateVertex_add, rotateVertex_rotPeriod]

lemma isChain_cycleOfKey {k n : ℕ} [NeZero k] (hn : 1 ≤ n) (u : DeBruijnVertex (Fin k) n) :
    (cycleOfKey u).IsChain DeBruijnAdj := by
  rw [List.isChain_iff_getElem]; intro i hi
  simp only [cycleOfKey, List.length_map, List.length_range] at hi
  simp only [cycleOfKey, List.getElem_map, List.getElem_range]
  rw [← rotateVertex_add]; exact deBruijnAdj_rotateVertex_one hn (rotateVertex (firstOfKey u) i)

lemma firstOfKey_eq_rotateVertex_lastOfKey {k n : ℕ} [NeZero k]
    (u : DeBruijnVertex (Fin k) n) : rotateVertex (lastOfKey u) 1 = firstOfKey u := by
  rw [firstOfKey, lastOfKey]; split_ifs with h0
  · subst h0; ext1; simp [val_allZeroVertex, List.rotate_replicate]
  · exact rotateVertex_add u (leadingZeros u) 1

lemma deBruijnAdj_lastOfKey_firstOfKey {k n : ℕ} [NeZero k] (hn : 1 ≤ n)
    (u : DeBruijnVertex (Fin k) n) : DeBruijnAdj (lastOfKey u) (firstOfKey u) := by
  rw [← firstOfKey_eq_rotateVertex_lastOfKey u]; exact deBruijnAdj_rotateVertex_one hn (lastOfKey u)

lemma firstOfKey_eq_of_isKeyWord_of_isRotation {k n : ℕ} [NeZero k]
    {u v : DeBruijnVertex (Fin k) n} (hu : IsKeyWord u) (hv : IsKeyWord v)
    (hrot : IsRotation u v) : firstOfKey v = firstOfKey u := by
  rw [eq_of_isKeyWord_of_isRotation hu hv hrot]

lemma lastOfKey_eq_of_isKeyWord_of_isRotation {k n : ℕ} [NeZero k]
    {u v : DeBruijnVertex (Fin k) n} (hu : IsKeyWord u) (hv : IsKeyWord v)
    (hrot : IsRotation u v) : lastOfKey v = lastOfKey u := by
  rw [eq_of_isKeyWord_of_isRotation hu hv hrot]

lemma firstOfKey_keyOfVertex_eq_of_isRotation {n k : ℕ} [NeZero k]
    {u v : DeBruijnVertex (Fin k) n} (hrot : IsRotation u v) :
    firstOfKey (keyOfVertex NeZero.one_le v) = firstOfKey (keyOfVertex NeZero.one_le u) := by
  rw [(keyOfVertex_eq_iff_isRotation NeZero.one_le u v).mpr hrot]

lemma lastOfKey_keyOfVertex_eq_of_isRotation {n k : ℕ} [NeZero k]
    {u v : DeBruijnVertex (Fin k) n} (hrot : IsRotation u v) :
    lastOfKey (keyOfVertex NeZero.one_le v) = lastOfKey (keyOfVertex NeZero.one_le u) := by
  rw [(keyOfVertex_eq_iff_isRotation NeZero.one_le u v).mpr hrot]

/-- Helper constructor for length-6 words over `Fin 3`. -/
def mkWord6 (a b c d e f : Fin 3) : DeBruijnVertex (Fin 3) 6 :=
  DeBruijnVertex.mk [a, b, c, d, e, f] rfl

/-- Explicit evaluation of `IsKeyWord`, `firstOfKey`, `lastOfKey`, and `cycleOfKey` on
`u = 002012` over `Fin 3` (`n = 6`): `firstOfKey u = 012002`, `lastOfKey u = 201200`, and
`cycleOfKey u = [012002, 120020, 200201, 002012, 020120, 201200]`. -/
theorem exmpCycle_002012 :
    let u := mkWord6 0 0 2 0 1 2
    IsKeyWord u ∧ firstOfKey u = mkWord6 0 1 2 0 0 2 ∧ lastOfKey u = mkWord6 2 0 1 2 0 0 ∧
      cycleOfKey u =
        [ mkWord6 0 1 2 0 0 2, mkWord6 1 2 0 0 2 0, mkWord6 2 0 0 2 0 1,
          mkWord6 0 0 2 0 1 2, mkWord6 0 2 0 1 2 0, mkWord6 2 0 1 2 0 0 ] := by
  decide

end CyclesOfKeyWords

/-! ### Key-Word Enumeration, Cycle Partition, and Alphabet Extension -/

section KeyWordEnumeration

/-- Co-lexicographically sorted list of all key-words of length `n` over `Fin k`. -/
def keyWordList (n k : ℕ) : List (DeBruijnVertex (Fin k) n) :=
  ((Finset.univ : Finset (DeBruijnVertex (Fin k) n)).filter IsKeyWord).sort vertexColexLE

lemma keyWordList_def (n k : ℕ) : keyWordList n k =
    ((Finset.univ : Finset (DeBruijnVertex (Fin k) n)).filter IsKeyWord).sort vertexColexLE := rfl

/-- Number `c(n, k)` of key-words of length `n` over `Fin k`. -/
def keyWordCount (n k : ℕ) : ℕ := (keyWordList n k).length

lemma keyWordCount_def (n k : ℕ) : keyWordCount n k = (keyWordList n k).length := rfl

/-- The `m`-th key-word `key_m` (`m < c(n, k)`) in co-lexicographic order. -/
def keyAt (n k m : ℕ) (hm : m < keyWordCount n k) : DeBruijnVertex (Fin k) n :=
  (keyWordList n k)[m]'hm

lemma keyAt_def (n k m : ℕ) (hm : m < keyWordCount n k) :
    keyAt n k m hm = (keyWordList n k)[m]'hm := rfl

/-- The `m`-th cycle `C_m` (`m < c(n, k)`) associated with `keyAt n k m hm`. -/
def cycleAt (n k : ℕ) [NeZero k] (m : ℕ) (hm : m < keyWordCount n k) :
    List (DeBruijnVertex (Fin k) n) :=
  cycleOfKey (keyAt n k m hm)

lemma cycleAt_def (n k : ℕ) [NeZero k] (m : ℕ) (hm : m < keyWordCount n k) :
    cycleAt n k m hm = cycleOfKey (keyAt n k m hm) := rfl

lemma keyWordList_nodup (n k : ℕ) : (keyWordList n k).Nodup := Finset.sort_nodup _ _

@[simp, grind =] lemma mem_keyWordList_iff {n k : ℕ} {u : DeBruijnVertex (Fin k) n} :
    u ∈ keyWordList n k ↔ IsKeyWord u := by simp [keyWordList]

lemma isKeyWord_keyAt (n k m : ℕ) (hm : m < keyWordCount n k) :
    IsKeyWord (keyAt n k m hm) := mem_keyWordList_iff.mp (List.getElem_mem hm)

lemma keyAt_strictMono_colex {n k i j : ℕ}
    (hi : i < keyWordCount n k) (hj : j < keyWordCount n k) (hij : i < j) :
    vertexColexLT (keyAt n k i hi) (keyAt n k j hj) := by
  have hsorted : (keyWordList n k).Pairwise vertexColexLE := Finset.pairwise_sort _ vertexColexLE
  have hle : vertexColexLE (keyAt n k i hi) (keyAt n k j hj) :=
    (List.pairwise_iff_getElem.mp hsorted) i j hi hj hij
  have hne : keyAt n k i hi ≠ keyAt n k j hj := fun heq ↦ by
    have := (List.Nodup.getElem_inj_iff (keyWordList_nodup n k)).mp heq; omega
  exact vertexColexLT_iff_le_and_ne.mpr ⟨hle, hne⟩

lemma keyAt_eq_iff {n k i j : ℕ} (hi : i < keyWordCount n k) (hj : j < keyWordCount n k) :
    keyAt n k i hi = keyAt n k j hj ↔ i = j := (keyWordList_nodup n k).getElem_inj_iff

lemma vertexColexLT_keyAt_iff {n k i j : ℕ}
    (hi : i < keyWordCount n k) (hj : j < keyWordCount n k) :
    vertexColexLT (keyAt n k i hi) (keyAt n k j hj) ↔ i < j := by
  refine ⟨fun hlt ↦ ?_, keyAt_strictMono_colex hi hj⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hij
  · exact absurd hlt (vertexColexLT_irrefl _)
  · exact absurd (keyAt_strictMono_colex hj hi hji) (vertexColexLT_asymm hlt)

lemma vertexColexLE_keyAt_iff {n k i j : ℕ}
    (hi : i < keyWordCount n k) (hj : j < keyWordCount n k) :
    vertexColexLE (keyAt n k i hi) (keyAt n k j hj) ↔ i ≤ j := by
  constructor
  · intro hle; by_contra hlt; have hji : j < i := by omega
    have hlt' := vertexColexLT_iff_le_and_ne.mp (keyAt_strictMono_colex hj hi hji)
    exact hlt'.2 (vertexColexLE_antisymm hle hlt'.1).symm
  · rintro hij; rcases eq_or_lt_of_le hij with rfl | hlt
    · exact vertexColexLE_refl _
    · exact Or.inl (keyAt_strictMono_colex hi hj hlt)

lemma keyWordCount_pos (n k : ℕ) (hk : 1 ≤ k) : 0 < keyWordCount n k := by
  have : NeZero k := ⟨by omega⟩
  exact List.length_pos_of_mem (mem_keyWordList_iff.mpr (isKeyWord_allZeroVertex k n))

lemma allZeroVertex_vertexColexLT {k n : ℕ} [NeZero k]
    {v : DeBruijnVertex (Fin k) n} (hne : v ≠ allZeroVertex (Fin k) n) :
    vertexColexLT (allZeroVertex (Fin k) n) v := by
  obtain ⟨p, b, r, hb, hv⟩ :=
    exists_split_nonzero_last_of_ne_allZero (fun h ↦ hne (DeBruijnVertex.ext h))
  have hlen : p.length + 1 + r = n := by
    have := congrArg List.length hv
    simp only [v.length_val, List.length_append, List.length_singleton,
      List.length_replicate] at this
    omega
  rw [vertexColexLT_iff, colexLT_iff_exists_of_length_eq
    (by rw [(allZeroVertex (Fin k) n).length_val, v.length_val])]
  refine ⟨List.replicate p.length 0, p, 0, b, List.replicate r 0, ?_, ?_,
    Fin.lt_def.mpr (by simpa using hb)⟩
  · rw [val_allZeroVertex, ← hlen, List.replicate_add, List.replicate_add, List.replicate_one]
    simp [List.append_assoc]
  · simp [hv, List.append_assoc]

lemma allZeroVertex_vertexColexLE {k n : ℕ} [NeZero k] (v : DeBruijnVertex (Fin k) n) :
    vertexColexLE (allZeroVertex (Fin k) n) v := by
  by_cases h : v = allZeroVertex (Fin k) n
  · subst h; exact vertexColexLE_refl _
  · exact Or.inl (allZeroVertex_vertexColexLT h)

private lemma getElem_zero_le_of_pairwise {α : Type*} {n : ℕ} [LinearOrder α]
    {L : List (DeBruijnVertex α n)} (hsorted : L.Pairwise vertexColexLE) (h0 : 0 < L.length)
    {z : DeBruijnVertex α n} (hz : z ∈ L) : vertexColexLE (L[0]'h0) z := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · exact vertexColexLE_refl _
  · exact (List.pairwise_iff_getElem.mp hsorted) 0 j h0 hj hj_pos

/-- The `0`-th key-word `key_0` over `Fin k` (`1 ≤ k`) is `0^n`. -/
lemma keyAt_zero (n k : ℕ) (hk : 1 ≤ k) :
    keyAt n k 0 (keyWordCount_pos n k hk) =
      DeBruijnVertex.mk (List.replicate n ⟨0, hk⟩) List.length_replicate := by
  have : NeZero k := ⟨by omega⟩
  let z : DeBruijnVertex (Fin k) n :=
    DeBruijnVertex.mk (List.replicate n ⟨0, hk⟩) List.length_replicate
  have hz_eq : z = allZeroVertex (Fin k) n := by ext1; simp [z, val_allZeroVertex]
  have hz_mem : z ∈ keyWordList n k := by
    rw [hz_eq, mem_keyWordList_iff]; exact isKeyWord_allZeroVertex k n
  exact vertexColexLE_antisymm
    (getElem_zero_le_of_pairwise (Finset.pairwise_sort _ vertexColexLE)
      (keyWordCount_pos n k hk) hz_mem)
    (show vertexColexLE z (keyAt n k 0 (keyWordCount_pos n k hk)) from
      hz_eq ▸ allZeroVertex_vertexColexLE _)

@[simp] lemma keyAt_zero_allZeroVertex (n k : ℕ) [NeZero k] :
    keyAt n k 0 (keyWordCount_pos n k NeZero.one_le) = allZeroVertex (Fin k) n := by
  ext1; simp [keyAt_zero n k NeZero.one_le]

lemma mem_cycleAt_iff_keyOfVertex {n k : ℕ} [NeZero k]
    (hn : 1 ≤ n) (u : DeBruijnVertex (Fin k) n) (m : ℕ) (hm : m < keyWordCount n k) :
    u ∈ cycleAt n k m hm ↔ keyOfVertex NeZero.one_le u = keyAt n k m hm := by
  rw [cycleAt, mem_cycleOfKey_iff hn]
  exact ⟨fun hrot ↦ keyOfVertex_eq_of_isKeyWord_of_isRotation NeZero.one_le
      (isKeyWord_keyAt n k m hm) (isRotation_symm hrot),
    fun heq ↦ by rw [← heq]; exact isRotation_symm (keyOfVertex_isRotation NeZero.one_le u)⟩

/-- Cycle partition of `DeBruijnVertex (Fin k) n`: every word belongs to a unique `cycleAt`. -/
theorem existsUnique_cycleAt_mem {n k : ℕ} [NeZero k] (hn : 1 ≤ n)
    (u : DeBruijnVertex (Fin k) n) :
    ∃! m : ℕ, ∃ hm : m < keyWordCount n k, u ∈ cycleAt n k m hm := by
  have hk : 1 ≤ k := NeZero.one_le
  have hmem : keyOfVertex hk u ∈ keyWordList n k :=
    mem_keyWordList_iff.mpr (keyOfVertex_isKeyWord hk u)
  obtain ⟨m, hm, hm_eq⟩ := List.getElem_of_mem hmem
  have hm_eq' : keyAt n k m hm = keyOfVertex hk u := hm_eq
  refine ⟨m, ⟨hm, (mem_cycleAt_iff_keyOfVertex hn u m hm).mpr hm_eq'.symm⟩, ?_⟩
  rintro m' ⟨hm', hmem'⟩
  rw [mem_cycleAt_iff_keyOfVertex hn u m' hm'] at hmem'
  exact (keyAt_eq_iff hm' hm).mp (hmem'.symm.trans hm_eq'.symm)

/-- Canonical embedding of `DeBruijnVertex (Fin k) n` into `DeBruijnVertex (Fin (k + 1)) n`
induced by `Fin.castSucc`. -/
def castSuccVertex {k n : ℕ} (u : DeBruijnVertex (Fin k) n) : DeBruijnVertex (Fin (k + 1)) n :=
  DeBruijnVertex.mk (u.val.map Fin.castSucc) (by simp)

@[simp, grind =] lemma val_castSuccVertex {k n : ℕ} (u : DeBruijnVertex (Fin k) n) :
    (castSuccVertex u).val = u.val.map Fin.castSucc := rfl

lemma castSuccVertex_injective {k n : ℕ} :
    Function.Injective (castSuccVertex (k := k) (n := n)) := fun _ _ huv ↦ by
  ext1; exact List.map_injective_iff.mpr (@Fin.castSucc_injective k)
    (congrArg DeBruijnVertex.val huv)

@[simp] lemma castSuccVertex_inj {k n : ℕ} {u v : DeBruijnVertex (Fin k) n} :
    castSuccVertex u = castSuccVertex v ↔ u = v := castSuccVertex_injective.eq_iff

@[simp] lemma castSuccVertex_allZeroVertex (k n : ℕ) [NeZero k] :
    castSuccVertex (allZeroVertex (Fin k) n) = allZeroVertex (Fin (k + 1)) n := by
  ext1; simp [val_allZeroVertex, Fin.castSucc_zero]

@[simp] lemma rotateVertex_castSuccVertex {k n : ℕ} (u : DeBruijnVertex (Fin k) n) (r : ℕ) :
    rotateVertex (castSuccVertex u) r = castSuccVertex (rotateVertex u r) := by
  ext1; simp [List.map_rotate]

private lemma lex_map_iff_of_strictMono {α β : Type*} [LinearOrder α] [LT β]
    (f : α → β) (hf : ∀ a b : α, f a < f b ↔ a < b) :
    ∀ {l₁ l₂ : List α}, List.Lex (· < ·) (l₁.map f) (l₂.map f) ↔ List.Lex (· < ·) l₁ l₂
  | [], [] => by simp
  | [], _ :: _ => by simp
  | _ :: _, [] => by simp
  | a :: s, b :: t => by
    simp only [List.map_cons]
    constructor
    · intro h; generalize hx : f a = x, hy : f b = y at h
      cases h with
      | rel hab => subst hx hy; exact List.Lex.rel ((hf a b).mp hab)
      | cons hs =>
        have hab : a = b := by
          by_contra hne; rcases lt_trichotomy a b with hlt | rfl | hgt
          · exact lt_irrefl a ((hf a a).mp ((hx.trans hy.symm) ▸ ((hf a b).mpr hlt)))
          · exact hne rfl
          · exact lt_irrefl b ((hf b b).mp ((hy.trans hx.symm) ▸ ((hf b a).mpr hgt)))
        subst hab; exact List.Lex.cons ((lex_map_iff_of_strictMono f hf).mp hs)
    · intro h; cases h with
      | rel hab => exact List.Lex.rel ((hf a b).mpr hab)
      | cons hs => exact List.Lex.cons ((lex_map_iff_of_strictMono f hf).mpr hs)

lemma vertexColexLT_castSuccVertex_iff {k n : ℕ} {u v : DeBruijnVertex (Fin k) n} :
    vertexColexLT (castSuccVertex u) (castSuccVertex v) ↔ vertexColexLT u v := by
  rw [vertexColexLT_iff, colexLT_iff, vertexColexLT_iff, colexLT_iff]
  simp only [val_castSuccVertex, ← List.map_reverse]
  exact lex_map_iff_of_strictMono Fin.castSucc (fun _ _ ↦ Fin.castSucc_lt_castSucc_iff)

lemma vertexColexLE_castSuccVertex_iff {k n : ℕ} {u v : DeBruijnVertex (Fin k) n} :
    vertexColexLE (castSuccVertex u) (castSuccVertex v) ↔ vertexColexLE u v := by
  simp only [vertexColexLE_iff, colexLE_iff, ← vertexColexLT_iff,
    vertexColexLT_castSuccVertex_iff, ← DeBruijnVertex.ext_iff, castSuccVertex_inj]

lemma isKeyWord_castSuccVertex_iff {k n : ℕ} {u : DeBruijnVertex (Fin k) n} :
    IsKeyWord (castSuccVertex u) ↔ IsKeyWord u := by
  simp only [IsKeyWord, rotateVertex_castSuccVertex, vertexColexLE_castSuccVertex_iff]

private lemma mem_range_castSuccVertex_iff {k n : ℕ} {v : DeBruijnVertex (Fin (k + 1)) n} :
    (∃ u : DeBruijnVertex (Fin k) n, castSuccVertex u = v) ↔ Fin.last k ∉ v.val := by
  constructor
  · rintro ⟨u, rfl⟩ hmem
    obtain ⟨a, _, ha⟩ := List.mem_map.mp hmem
    have h1 := congrArg Fin.val ha
    simp only [Fin.val_castSucc, Fin.val_last] at h1; omega
  · intro hnot
    have hlt : ∀ a ∈ v.val, a.1 < k := fun a ha ↦ by
      have h1 : a.1 ≠ k := fun h ↦ hnot ((Fin.ext h : a = Fin.last k) ▸ ha)
      omega
    refine ⟨DeBruijnVertex.mk (v.val.pmap (fun a (ha : a.1 < k) ↦ ⟨a.1, ha⟩) hlt) (by simp), ?_⟩
    ext1; refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp only [val_castSuccVertex, DeBruijnVertex.val_mk, List.getElem_map, List.getElem_pmap]
    exact Fin.ext rfl

private lemma getLast_eq_last_of_isKeyWord_of_mem_last {k n : ℕ}
    {v : DeBruijnVertex (Fin (k + 1)) n} (hv : IsKeyWord v)
    (hmem : Fin.last k ∈ v.val) (hne : v.val ≠ []) : v.val.getLast hne = Fin.last k := by
  obtain ⟨p, s, hp⟩ := List.append_of_mem hmem
  let v' := rotateVertex v (p.length + 1)
  have hv' : v'.val = s ++ p ++ [Fin.last k] := by
    simp only [v', val_rotateVertex, hp]
    have hrot := List.rotate_append_length_eq (p ++ [Fin.last k]) s
    simp only [List.length_append, List.length_singleton] at hrot
    have hassoc : p ++ Fin.last k :: s = (p ++ [Fin.last k]) ++ s := by simp [List.append_assoc]
    rw [hassoc, hrot, List.append_assoc]
  by_contra hlast_ne
  have hlast_lt : v.val.getLast hne < Fin.last k := by
    rw [Fin.lt_def, Fin.val_last]
    have hlt := (v.val.getLast hne).2
    have hne' : (v.val.getLast hne).1 ≠ k := fun h ↦ hlast_ne (Fin.ext h)
    omega
  have hlt : vertexColexLT v v' := by
    rw [vertexColexLT_iff, colexLT_iff_exists_of_length_eq (by rw [v.length_val, v'.length_val])]
    exact ⟨v.val.dropLast, s ++ p, v.val.getLast hne, Fin.last k, [],
      (List.dropLast_append_getLast hne).symm, by simp [hv', List.append_assoc], hlast_lt⟩
  exact (not_vertexColexLT_iff_le.mpr (hv (p.length + 1))) hlt

private lemma vertexColexLT_castSuccVertex_of_isKeyWord {k n : ℕ} (hn : 1 ≤ n)
    (u : DeBruijnVertex (Fin k) n) {v : DeBruijnVertex (Fin (k + 1)) n}
    (hv : IsKeyWord v) (hmem : Fin.last k ∈ v.val) : vertexColexLT (castSuccVertex u) v := by
  have hne_u : (castSuccVertex u).val ≠ [] := fun h0 ↦ by
    have := congrArg List.length h0
    rw [(castSuccVertex u).length_val, List.length_nil] at this; omega
  have hne_v : v.val ≠ [] := fun h0 ↦ by
    have := congrArg List.length h0; rw [v.length_val, List.length_nil] at this; omega
  have hlast_v : v.val.getLast hne_v = Fin.last k :=
    getLast_eq_last_of_isKeyWord_of_mem_last hv hmem hne_v
  have hlast_u_lt : (castSuccVertex u).val.getLast hne_u < Fin.last k := by
    obtain ⟨a, _, ha⟩ := List.mem_map.mp (List.getLast_mem hne_u)
    rw [← ha]; exact Fin.lt_def.mpr a.2
  rw [vertexColexLT_iff, colexLT_iff_exists_of_length_eq
    (by rw [(castSuccVertex u).length_val, v.length_val])]
  exact ⟨(castSuccVertex u).val.dropLast, v.val.dropLast,
    (castSuccVertex u).val.getLast hne_u, Fin.last k, [],
    (List.dropLast_append_getLast hne_u).symm,
    by rw [← hlast_v]; exact (List.dropLast_append_getLast hne_v).symm, hlast_u_lt⟩

private lemma list_eq_filter_append_filter_not {α : Type*} [LinearOrder α] {n : ℕ}
    (p : DeBruijnVertex α n → Bool) :
    ∀ (L : List (DeBruijnVertex α n)), L.Pairwise vertexColexLE →
      (∀ x ∈ L, ∀ y ∈ L, p x = true → p y = false → vertexColexLT x y) →
      L = L.filter p ++ L.filter (fun x ↦ !p x)
  | [], _, _ => rfl
  | a :: t, hpair, hlt => by
    have ih := list_eq_filter_append_filter_not p t hpair.of_cons
      (fun x hx y hy ↦ hlt x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))
    cases hpa : p a
    · have hfilter_nil : t.filter p = [] := by
        by_contra hne; obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil (t.filter p) hne
        rw [List.mem_filter] at hx
        exact (not_vertexColexLT_iff_le.mpr (List.rel_of_pairwise_cons hpair hx.1))
          (hlt x (List.mem_cons_of_mem a hx.1) a List.mem_cons_self hx.2 hpa)
      simp only [List.filter_cons, hpa, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        hfilter_nil, List.nil_append]
      rw [hfilter_nil, List.nil_append] at ih; conv_lhs => rw [ih]
    · simp only [List.filter_cons, hpa, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.cons_append]; congr 1

private lemma eq_of_perm_of_pairwise {α : Type*} {R : α → α → Prop}
    (hanti : ∀ a b : α, R a b → R b a → a = b) :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise R → l₂.Pairwise R → l₁.Perm l₂ → l₁ = l₂
  | [], _, _, _, hperm => hperm.nil_eq
  | _ :: _, [], _, _, hperm => by have := hperm.length_eq; simp at this
  | a :: _, b :: _, h1, h2, hperm => by
    by_cases hab : a = b
    · subst hab; congr 1; exact eq_of_perm_of_pairwise hanti h1.of_cons h2.of_cons hperm.cons_inv
    · have ha_s := (List.mem_cons.mp (hperm.mem_iff.mp List.mem_cons_self)).resolve_left hab
      have hb_t :=
        (List.mem_cons.mp (hperm.symm.mem_iff.mp List.mem_cons_self)).resolve_left (Ne.symm hab)
      exact absurd (hanti a b (List.rel_of_pairwise_cons h1 hb_t)
        (List.rel_of_pairwise_cons h2 ha_s)) hab

private lemma keyWordList_succ_eq_append (n k : ℕ) (hn : 1 ≤ n) :
    keyWordList n (k + 1) =
      (keyWordList n k).map castSuccVertex ++
        (keyWordList n (k + 1)).filter
          (fun v ↦ !decide (v ∈ (keyWordList n k).map castSuccVertex)) := by
  let L₁ := (keyWordList n k).map castSuccVertex
  let L₂ := keyWordList n (k + 1)
  let p : DeBruijnVertex (Fin (k + 1)) n → Bool := fun v ↦ decide (v ∈ L₁)
  have hsub : ∀ x ∈ L₁, x ∈ L₂ := fun x hx ↦ by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    rw [mem_keyWordList_iff, isKeyWord_castSuccVertex_iff]; exact mem_keyWordList_iff.mp hu
  have hlt_split : ∀ x ∈ L₂, ∀ y ∈ L₂, p x = true → p y = false → vertexColexLT x y := by
    intro x _ y hy hpx hpy
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp (of_decide_eq_true hpx)
    have hy_key : IsKeyWord y := mem_keyWordList_iff.mp hy
    have hy_not_mem : y ∉ L₁ := fun hmem ↦ by
      dsimp only [p] at hpy; rw [decide_eq_true hmem] at hpy; exact Bool.false_ne_true hpy.symm
    have hy_last : Fin.last k ∈ y.val := by
      by_contra hnot
      obtain ⟨u', hu'⟩ := (mem_range_castSuccVertex_iff (k := k) (n := n) (v := y)).mpr hnot
      exact hy_not_mem (List.mem_map.mpr
        ⟨u', mem_keyWordList_iff.mpr (isKeyWord_castSuccVertex_iff.mp (hu' ▸ hy_key)), hu'⟩)
    exact vertexColexLT_castSuccVertex_of_isKeyWord hn u hy_key hy_last
  have hL₂_sorted : L₂.Pairwise vertexColexLE := Finset.pairwise_sort _ vertexColexLE
  have hsplit := list_eq_filter_append_filter_not p L₂ hL₂_sorted hlt_split
  have hL₁_eq : L₁ = L₂.filter p := by
    have hperm : L₁.Perm (L₂.filter p) := by
      refine (List.perm_ext_iff_of_nodup ((keyWordList_nodup n k).map castSuccVertex_injective)
        ((keyWordList_nodup n (k + 1)).filter p)).mpr fun x ↦ ?_
      simp only [List.mem_filter, p, decide_eq_true_eq]
      exact ⟨fun hx ↦ ⟨hsub x hx, hx⟩, fun ⟨_, hx⟩ ↦ hx⟩
    have hpair₁ : L₁.Pairwise vertexColexLE := by
      dsimp only [L₁]; rw [List.pairwise_map]
      exact (Finset.pairwise_sort _ vertexColexLE).imp
        (fun hab ↦ vertexColexLE_castSuccVertex_iff.mpr hab)
    exact eq_of_perm_of_pairwise (fun _ _ ↦ vertexColexLE_antisymm)
      hpair₁ (hL₂_sorted.filter p) hperm
  rw [← hL₁_eq] at hsplit; exact hsplit

/-- Every key-word of length `n` over `Fin k` embeds into `keyWordList n (k + 1)` as a
prefix (`1 ≤ n`, `1 ≤ k`). -/
theorem keyWordList_succ_prefix (n k : ℕ) (hn : 1 ≤ n) (_hk : 1 ≤ k) :
    (keyWordList n k).map castSuccVertex <+: keyWordList n (k + 1) :=
  ⟨_, (keyWordList_succ_eq_append n k hn).symm⟩

private def lastKeyWord (n k : ℕ) (hn : 1 ≤ n) : DeBruijnVertex (Fin (k + 1)) n :=
  DeBruijnVertex.mk (List.replicate (n - 1) 0 ++ [Fin.last k])
    (by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
        exact Nat.sub_add_cancel hn)

private lemma isKeyWord_lastKeyWord (n k : ℕ) (hn : 1 ≤ n) :
    IsKeyWord (lastKeyWord n k hn) := by
  let z := lastKeyWord n k hn; change IsKeyWord z
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hz_eq : z = allZeroVertex (Fin 1) n := by
      ext1; have h0 : Fin.last 0 = (0 : Fin 1) := Fin.ext rfl
      simp only [z, lastKeyWord, DeBruijnVertex.val_mk, h0, val_allZeroVertex]
      rw [← List.replicate_succ', Nat.sub_add_cancel hn]
    rw [hz_eq]; exact isKeyWord_allZeroVertex 1 n
  · intro r; rw [← rotateVertex_mod z r]
    rcases Nat.eq_zero_or_pos (r % n) with hmod0 | hmod_pos
    · rw [hmod0, rotateVertex_zero]; exact vertexColexLE_refl z
    · set r' := r % n
      have hr'_lt : r' < n := Nat.mod_lt r hn; have hr'_le : r' ≤ n - 1 := by omega
      have hsplit : List.replicate (n - 1) (0 : Fin (k + 1)) =
          List.replicate r' 0 ++ List.replicate (n - 1 - r') 0 := by
        rw [← List.replicate_add, Nat.add_sub_cancel' hr'_le]
      have hrot_val : (rotateVertex z r').val =
          (List.replicate (n - 1 - r') 0 ++ [Fin.last k]) ++ List.replicate r' 0 := by
        simp only [val_rotateVertex, z, lastKeyWord, DeBruijnVertex.val_mk, hsplit,
          List.append_assoc]
        have hrot := List.rotate_append_length_eq (List.replicate r' (0 : Fin (k + 1)))
          (List.replicate (n - 1 - r') 0 ++ [Fin.last k])
        simp only [List.length_replicate] at hrot; rw [hrot, List.append_assoc]
      obtain ⟨r'', hr''⟩ := Nat.exists_eq_succ_of_ne_zero hmod_pos.ne'
      have hrep_r : List.replicate r' (0 : Fin (k + 1)) =
          List.replicate r'' (0 : Fin (k + 1)) ++ [0] := by rw [hr'', List.replicate_succ']
      refine Or.inl ((colexLT_iff_exists_of_length_eq
        (by rw [(rotateVertex z r').length_val, z.length_val])).mpr
        ⟨List.replicate (n - 1 - r') 0 ++ [Fin.last k] ++ List.replicate r'' 0,
          List.replicate (n - 1) 0, 0, Fin.last k, [],
          by simp [hrot_val, hrep_r, List.append_assoc], by simp [z, lastKeyWord],
          Fin.lt_def.mpr (by simpa using hk_pos)⟩)

lemma keyWordCount_lt_succ (n k : ℕ) (hn : 1 ≤ n) :
    keyWordCount n k < keyWordCount n (k + 1) := by
  let z := lastKeyWord n k hn
  have hz_not_mem : z ∉ (keyWordList n k).map castSuccVertex := fun hmem ↦ by
    obtain ⟨u, _, hu⟩ := List.mem_map.mp hmem
    exact (mem_range_castSuccVertex_iff (k := k) (n := n) (v := z)).mp ⟨u, hu⟩
      (by simp [z, lastKeyWord])
  have hz_filt : z ∈ (keyWordList n (k + 1)).filter
      (fun v ↦ !decide (v ∈ (keyWordList n k).map castSuccVertex)) :=
    List.mem_filter.mpr ⟨mem_keyWordList_iff.mpr (isKeyWord_lastKeyWord n k hn),
      by simp [hz_not_mem]⟩
  have hlen := congrArg List.length (keyWordList_succ_eq_append n k hn)
  simp only [List.length_append, List.length_map, ← keyWordCount_def] at hlen
  have hpos := List.length_pos_of_mem hz_filt
  omega

/-- The `c(n, k)`-th key-word in `keyWordList n (k + 1)` (`1 ≤ n`) is `0^{n - 1} k`. -/
theorem keyAt_succ_boundary (n k : ℕ) (hn : 1 ≤ n) :
    keyAt n (k + 1) (keyWordCount n k) (keyWordCount_lt_succ n k hn) =
      DeBruijnVertex.mk (List.replicate (n - 1) 0 ++ [Fin.last k])
        (by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
            exact Nat.sub_add_cancel hn) := by
  let L₁ := (keyWordList n k).map castSuccVertex
  let tail := (keyWordList n (k + 1)).filter (fun v ↦ !decide (v ∈ L₁))
  have hsplit : keyWordList n (k + 1) = L₁ ++ tail := keyWordList_succ_eq_append n k hn
  have hL₁_len : L₁.length = keyWordCount n k := by simp [L₁, keyWordCount]
  have htail_pos : 0 < tail.length := by
    have hlen := congrArg List.length hsplit
    rw [List.length_append, hL₁_len, ← keyWordCount_def] at hlen
    have hlt := keyWordCount_lt_succ n k hn; omega
  have hkey_eq : keyAt n (k + 1) (keyWordCount n k) (keyWordCount_lt_succ n k hn) =
      tail[0]'htail_pos := by
    rw [keyAt]; simp only [hsplit]; rw [List.getElem_append_right (by rw [hL₁_len])]; congr 1; omega
  let z := lastKeyWord n k hn
  change keyAt n (k + 1) (keyWordCount n k) (keyWordCount_lt_succ n k hn) = z; rw [hkey_eq]
  have hz_not_L₁ : z ∉ L₁ := fun hmem ↦ by
    obtain ⟨u, _, hu⟩ := List.mem_map.mp hmem
    exact (mem_range_castSuccVertex_iff (k := k) (n := n) (v := z)).mp ⟨u, hu⟩
      (by simp [z, lastKeyWord])
  have hz_mem : z ∈ tail :=
    List.mem_filter.mpr ⟨mem_keyWordList_iff.mpr (isKeyWord_lastKeyWord n k hn),
      by simp [hz_not_L₁]⟩
  have hle1 : vertexColexLE (tail[0]'htail_pos) z :=
    getElem_zero_le_of_pairwise ((Finset.pairwise_sort _ vertexColexLE).filter _) htail_pos hz_mem
  have hle2 : vertexColexLE z (tail[0]'htail_pos) := by
    set v := tail[0]'htail_pos
    obtain ⟨hv_key, hv_not⟩ := List.mem_filter.mp (List.getElem_mem htail_pos)
    rw [mem_keyWordList_iff] at hv_key
    have hv_not_L₁ : v ∉ L₁ := by simpa [v] using hv_not
    have hv_last_mem : Fin.last k ∈ v.val := by
      by_contra hnot
      obtain ⟨u, hu⟩ := (mem_range_castSuccVertex_iff (k := k) (n := n) (v := v)).mpr hnot
      exact hv_not_L₁ (List.mem_map.mpr
        ⟨u, mem_keyWordList_iff.mpr (isKeyWord_castSuccVertex_iff.mp (hu ▸ hv_key)), hu⟩)
    have hne_v : v.val ≠ [] := fun h0 ↦ by
      have := congrArg List.length h0; rw [v.length_val, List.length_nil] at this; omega
    have hv_last : v.val.getLast hne_v = Fin.last k :=
      getLast_eq_last_of_isKeyWord_of_mem_last hv_key hv_last_mem hne_v
    have hdrop_len : v.val.dropLast.length = n - 1 := by simp [v.length_val]
    let q : DeBruijnVertex (Fin (k + 1)) (n - 1) :=
      DeBruijnVertex.mk v.val.dropLast hdrop_len
    by_cases hq : q = allZeroVertex (Fin (k + 1)) (n - 1)
    · have hv_eq : v = z := by
        ext1
        have hq_val : v.val.dropLast = List.replicate (n - 1) 0 := by
          simpa [q, val_allZeroVertex] using congrArg DeBruijnVertex.val hq
        conv_lhs => rw [← List.dropLast_append_getLast hne_v, hv_last, hq_val]
        rfl
      rw [hv_eq]; exact vertexColexLE_refl z
    · have hlt_q : colexLT (List.replicate (n - 1) (0 : Fin (k + 1))) v.val.dropLast := by
        simpa [q, val_allZeroVertex, vertexColexLT_iff] using allZeroVertex_vertexColexLT hq
      have hlt_v : vertexColexLT z v := by
        rw [vertexColexLT_iff]
        conv_rhs => rw [← List.dropLast_append_getLast hne_v, hv_last]
        exact list_colexLT_append_right hlt_q
      exact Or.inl hlt_v
  exact vertexColexLE_antisymm hle1 hle2

end KeyWordEnumeration

end Papers.arxiv_2104_02999
