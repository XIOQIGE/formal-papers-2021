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

public import PaperLib.Combinatorics.Words.DeBruijn
public import Mathlib.Data.Finset.Sort

import Mathlib.Data.List.Lex

/-!
# Preliminaries for Cycle-Joining Construction of the Prefer-Max De Bruijn Sequence

This module sets up the canonical word and vertex carriers, cyclic rotations, co-lexicographic
ordering, finite and infinite De Bruijn sequence predicates, greedy prefer-max and prefer-min
constructions, complementation and reversal symmetries, and uniqueness characterizations used in
Amram, Rubin, and Weiss (`arXiv:2104.02999v1`).

## Main declarations

- `Papers.arxiv_2104_02999.allZeroVertex`, `Papers.arxiv_2104_02999.liftVertex`,
  `Papers.arxiv_2104_02999.revVertex`, `Papers.arxiv_2104_02999.complVertex`,
  `Papers.arxiv_2104_02999.rotateVertex`, `Papers.arxiv_2104_02999.IsRotation`:
  canonical operations and rotation equivalence on `DeBruijnVertex α n`.
- `Papers.arxiv_2104_02999.colexLT`, `Papers.arxiv_2104_02999.colexLE`,
  `Papers.arxiv_2104_02999.vertexColexLT`, `Papers.arxiv_2104_02999.vertexColexLE`:
  co-lexicographic order on words and `n`-words (`u ≤_colex v ↔ R(u) ≤_lex R(v)`).
- `Papers.arxiv_2104_02999.IsDeBruijnSeq`, `Papers.arxiv_2104_02999.IsInfDeBruijnSeq`,
  `Papers.arxiv_2104_02999.listLt`, `Papers.arxiv_2104_02999.listLe`:
  finite `(n, k)`-De Bruijn sequences, infinite `n`-De Bruijn sequences, and sequence orderings.
- `Papers.arxiv_2104_02999.prefMax`, `Papers.arxiv_2104_02999.prefMin`,
  `Papers.arxiv_2104_02999.revPrefMax`, `Papers.arxiv_2104_02999.revPrefMin`,
  `Papers.arxiv_2104_02999.eq_revPrefMax_of_isDeBruijnSeq`:
  greedy prefer-max / prefer-min sequences, their reversals, complementation dualities, and the
  uniqueness characterization of `rev_Pmax(n, k)`.
- `Papers.arxiv_2104_02999.exmpPrefMax_3_3`, `Papers.arxiv_2104_02999.exmpPrefMin_3_3`,
  `Papers.arxiv_2104_02999.exmpRevPrefMax_3_3`, `Papers.arxiv_2104_02999.exmpRevPrefMin_3_3`:
  concrete verification of the `(3, 3)` examples.

## Source correspondence

Corresponds to Section 2 (``) of `Cycle-joining.tex`
(`arXiv:2104.02999v1`):
- Finite `(n, k)`-DB and infinite `n`-DB sequences — `IsDeBruijnSeq`, `IsInfDeBruijnSeq`.
- Greedy `Pmax`, `Pmin`, `rev_Pmax`, `rev_Pmin` and complementation symmetry — `prefMax`, `prefMin`,
  `revPrefMax`, `revPrefMin`, `prefMin_eq_compl_prefMax`, `revPrefMin_eq_compl_revPrefMax`.
- `` and `` — `exmpPrefMax_3_3`, `exmpPrefMin_3_3`,
  `exmpRevPrefMax_3_3`, `exmpRevPrefMin_3_3`.
- Co-lexicographic ordering `\leq_{\colex}` — `colexLT`, `colexLE`,
  `colexLT_iff_strictSuffix_or_exists`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_02999

/-! ### Canonical Vertex Operations and Rotations -/

section VertexOps

variable {α : Type*}

/-- The all-zero `n`-word `0^n` as a vertex in `DeBruijnVertex α n`. -/
def allZeroVertex (α : Type*) [Zero α] (n : ℕ) : DeBruijnVertex α n :=
  DeBruijnVertex.mk (List.replicate n 0) List.length_replicate

@[simp, grind =]
lemma val_allZeroVertex (α : Type*) [Zero α] (n : ℕ) :
    (allZeroVertex α n).val = List.replicate n 0 :=
  rfl

/-- Canonical embedding of `DeBruijnVertex (Fin k) n` into `DeBruijnVertex ℕ n`. -/
def liftVertex {k n : ℕ} (u : DeBruijnVertex (Fin k) n) : DeBruijnVertex ℕ n :=
  DeBruijnVertex.mk (u.val.map Fin.val) (by simp)

@[simp, grind =]
lemma val_liftVertex {k n : ℕ} (u : DeBruijnVertex (Fin k) n) :
    (liftVertex u).val = u.val.map Fin.val :=
  rfl

/-- `liftVertex` is injective. -/
lemma liftVertex_injective {k n : ℕ} : Function.Injective (liftVertex (k := k) (n := n)) := by
  intro u v huv
  ext1
  exact List.map_injective_iff.mpr Fin.val_injective (congrArg DeBruijnVertex.val huv)

@[simp]
lemma liftVertex_inj {k n : ℕ} {u v : DeBruijnVertex (Fin k) n} :
    liftVertex u = liftVertex v ↔ u = v :=
  liftVertex_injective.eq_iff

@[simp]
lemma liftVertex_allZeroVertex (k n : ℕ) [NeZero k] :
    liftVertex (allZeroVertex (Fin k) n) = allZeroVertex ℕ n := by
  ext1
  simp

/-- `liftVertex` preserves and reflects `DeBruijnAdj`. -/
lemma deBruijnAdj_liftVertex {k n : ℕ} {u v : DeBruijnVertex (Fin k) n} :
    DeBruijnAdj (liftVertex u) (liftVertex v) ↔ DeBruijnAdj u v := by
  constructor
  · rintro ⟨x, a, b, hu, hv⟩
    rcases hu_eq : u.val with _ | ⟨a', x'⟩
    · simp [hu_eq] at hu
    · simp only [val_liftVertex, hu_eq, List.map_cons, List.cons.injEq] at hu
      rcases hu with ⟨rfl, rfl⟩
      have hv_len : v.val.length = n := v.length_val
      have hu_len : (a' :: x').length = n := hu_eq ▸ u.length_val
      obtain ⟨y, b', hvb⟩ := (List.eq_nil_or_concat v.val).resolve_left (by
        rintro h0
        rw [h0, List.length_nil] at hv_len
        simp only [List.length_cons] at hu_len
        omega)
      rw [val_liftVertex, hvb, List.concat_eq_append, List.map_append, List.map_singleton] at hv
      have hy_len : y.length = n - 1 := by
        have hlen := congrArg List.length hv
        simp only [List.length_append, List.length_map, List.length_cons] at hlen hu_len
        omega
      have hv_take := congrArg (List.take (n - 1)) hv
      rw [List.take_left' (by simp [hy_len]),
        List.take_left' (by simp only [List.length_map, List.length_cons] at *; omega)] at hv_take
      obtain rfl := List.map_injective_iff.mpr Fin.val_injective hv_take
      exact ⟨y, a', b', hu_eq, by simpa [List.concat_eq_append] using hvb⟩
  · rintro ⟨x, a, b, hu, hv⟩
    exact ⟨x.map Fin.val, a.1, b.1, by simp [hu], by simp [hv]⟩

/-- Word reversal `R` on `DeBruijnVertex α n`. -/
def revVertex {n : ℕ} (u : DeBruijnVertex α n) : DeBruijnVertex α n :=
  DeBruijnVertex.mk u.val.reverse (by simp)

@[simp, grind =]
lemma val_revVertex {n : ℕ} (u : DeBruijnVertex α n) : (revVertex u).val = u.val.reverse :=
  rfl

@[simp]
lemma revVertex_revVertex {n : ℕ} (u : DeBruijnVertex α n) : revVertex (revVertex u) = u := by
  ext1
  simp

/-- `revVertex` is injective. -/
lemma revVertex_injective {n : ℕ} : Function.Injective (revVertex (α := α) (n := n)) :=
  Function.LeftInverse.injective revVertex_revVertex

@[simp]
lemma revVertex_inj {n : ℕ} {u v : DeBruijnVertex α n} : revVertex u = revVertex v ↔ u = v :=
  revVertex_injective.eq_iff

/-- Reversing words reverses directed edges in the de Bruijn digraph. -/
lemma deBruijnAdj_revVertex_iff {n : ℕ} {u v : DeBruijnVertex α n} :
    DeBruijnAdj (revVertex v) (revVertex u) ↔ DeBruijnAdj u v := by
  constructor
  · rintro ⟨x, b, a, hv, hu⟩
    have hu' := congrArg List.reverse hu
    have hv' := congrArg List.reverse hv
    simp only [val_revVertex, List.reverse_reverse, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.singleton_append] at hu' hv'
    exact ⟨x.reverse, a, b, hu', hv'⟩
  · rintro ⟨x, a, b, hu, hv⟩
    exact ⟨x.reverse, b, a, by simp [hv], by simp [hu]⟩

/-- Symbol complementation `σ ↦ k - 1 - σ` on `Fin k`. -/
def complFin {k : ℕ} (a : Fin k) : Fin k :=
  ⟨k - 1 - a.1, by omega⟩

@[simp]
lemma val_complFin {k : ℕ} (a : Fin k) : (complFin a).1 = k - 1 - a.1 :=
  rfl

@[simp]
lemma complFin_complFin {k : ℕ} (a : Fin k) : complFin (complFin a) = a := by
  ext
  simp only [val_complFin]
  omega

/-- `complFin` is injective. -/
lemma complFin_injective {k : ℕ} : Function.Injective (complFin (k := k)) :=
  Function.LeftInverse.injective complFin_complFin

@[simp]
lemma complFin_inj {k : ℕ} {a b : Fin k} : complFin a = complFin b ↔ a = b :=
  complFin_injective.eq_iff

/-- `complFin` reverses the strict order on `Fin k`. -/
@[simp]
lemma complFin_lt_iff {k : ℕ} {a b : Fin k} : complFin b < complFin a ↔ a < b := by
  simp only [Fin.lt_def, val_complFin]
  omega

/-- `complFin` reverses the weak order on `Fin k`. -/
@[simp]
lemma complFin_le_iff {k : ℕ} {a b : Fin k} : complFin b ≤ complFin a ↔ a ≤ b := by
  simp only [Fin.le_def, val_complFin]
  omega

/-- Symbol-wise complementation `σ ↦ k - 1 - σ` on `DeBruijnVertex (Fin k) n`. -/
def complVertex {k n : ℕ} (u : DeBruijnVertex (Fin k) n) : DeBruijnVertex (Fin k) n :=
  DeBruijnVertex.mk (u.val.map complFin) (by simp)

@[simp, grind =]
lemma val_complVertex {k n : ℕ} (u : DeBruijnVertex (Fin k) n) :
    (complVertex u).val = u.val.map complFin :=
  rfl

@[simp]
lemma complVertex_complVertex {k n : ℕ} (u : DeBruijnVertex (Fin k) n) :
    complVertex (complVertex u) = u := by
  ext1
  simp [Function.comp_def]

/-- `complVertex` is injective. -/
lemma complVertex_injective {k n : ℕ} :
    Function.Injective (complVertex (k := k) (n := n)) :=
  Function.LeftInverse.injective complVertex_complVertex

@[simp]
lemma complVertex_inj {k n : ℕ} {u v : DeBruijnVertex (Fin k) n} :
    complVertex u = complVertex v ↔ u = v :=
  complVertex_injective.eq_iff

lemma revVertex_complVertex {k n : ℕ} (u : DeBruijnVertex (Fin k) n) :
    revVertex (complVertex u) = complVertex (revVertex u) := by
  ext1
  simp [List.map_reverse]

/-- `complVertex` preserves and reflects `DeBruijnAdj`. -/
lemma deBruijnAdj_complVertex_iff {k n : ℕ} {u v : DeBruijnVertex (Fin k) n} :
    DeBruijnAdj (complVertex u) (complVertex v) ↔ DeBruijnAdj u v := by
  constructor
  · intro h
    rcases h with ⟨x, a, b, hu, hv⟩
    have hu' := congrArg (List.map complFin) hu
    have hv' := congrArg (List.map complFin) hv
    simp only [val_complVertex, List.map_map, Function.comp_def, complFin_complFin,
      List.map_id', List.map_cons, List.map_append] at hu' hv'
    exact ⟨x.map complFin, complFin a, complFin b, hu', hv'⟩
  · rintro ⟨x, a, b, hu, hv⟩
    exact ⟨x.map complFin, complFin a, complFin b, by simp [hu], by simp [hv]⟩

/-- Left cyclic rotation of `u : DeBruijnVertex α n` by `r` positions. -/
def rotateVertex {n : ℕ} (u : DeBruijnVertex α n) (r : ℕ) : DeBruijnVertex α n :=
  DeBruijnVertex.mk (u.val.rotate r) (by simp)

@[simp, grind =]
lemma val_rotateVertex {n : ℕ} (u : DeBruijnVertex α n) (r : ℕ) :
    (rotateVertex u r).val = u.val.rotate r :=
  rfl

@[simp]
lemma rotateVertex_zero {n : ℕ} (u : DeBruijnVertex α n) : rotateVertex u 0 = u := by
  ext1
  simp

@[simp]
lemma rotateVertex_length {n : ℕ} (u : DeBruijnVertex α n) : rotateVertex u n = u := by
  ext1
  have h : u.val.rotate u.val.length = u.val := List.rotate_length u.val
  rwa [u.length_val] at h

lemma rotateVertex_add {n : ℕ} (u : DeBruijnVertex α n) (r s : ℕ) :
    rotateVertex (rotateVertex u r) s = rotateVertex u (r + s) := by
  ext1
  simp [List.rotate_rotate]

lemma rotateVertex_mod {n : ℕ} (u : DeBruijnVertex α n) (r : ℕ) :
    rotateVertex u (r % n) = rotateVertex u r := by
  have hdiv : r = n * (r / n) + r % n := (Nat.div_add_mod r n).symm
  conv_rhs => rw [hdiv]
  induction r / n with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Nat.add_assoc, Nat.add_comm n (r % n), ← Nat.add_assoc,
      ← rotateVertex_add, rotateVertex_length, ih]

/-- For `1 ≤ n`, shifting left by `1` yields a directed edge in `deBruijnDigraph α n`. -/
lemma deBruijnAdj_rotateVertex_one {n : ℕ} (hn : 1 ≤ n) (u : DeBruijnVertex α n) :
    DeBruijnAdj u (rotateVertex u 1) := by
  rcases hu : u.val with _ | ⟨a, x⟩
  · have hlen := u.length_val; rw [hu, List.length_nil] at hlen; omega
  · exact ⟨x, a, a, hu, by simp [hu]⟩

/-- Two `n`-words are rotations of one another if one is obtained by rotating the other. -/
def IsRotation {n : ℕ} (u v : DeBruijnVertex α n) : Prop :=
  ∃ r : ℕ, rotateVertex u r = v

@[simp, grind =]
lemma isRotation_iff {n : ℕ} {u v : DeBruijnVertex α n} :
    IsRotation u v ↔ ∃ r : ℕ, rotateVertex u r = v :=
  Iff.rfl

lemma isRotation_iff_lt {n : ℕ} (hn : 0 < n) {u v : DeBruijnVertex α n} :
    IsRotation u v ↔ ∃ r < n, rotateVertex u r = v := by
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r % n, Nat.mod_lt r hn, rotateVertex_mod u r⟩
  · rintro ⟨r, _, rfl⟩
    exact ⟨r, rfl⟩

lemma isRotation_iff_exists_append {n : ℕ} {u v : DeBruijnVertex α n} :
    IsRotation u v ↔ ∃ x y : List α, u.val = x ++ y ∧ v.val = y ++ x := by
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨u.val.take (r % u.val.length), u.val.drop (r % u.val.length),
      (List.take_append_drop _ _).symm, ?_⟩
    rw [val_rotateVertex, List.rotate_eq_drop_append_take_mod]
  · rintro ⟨x, y, hu, hv⟩
    refine ⟨x.length, ?_⟩
    ext1
    rw [val_rotateVertex, hu, hv, List.rotate_append_length_eq]

@[refl]
lemma isRotation_refl {n : ℕ} (u : DeBruijnVertex α n) : IsRotation u u :=
  ⟨0, rotateVertex_zero u⟩

@[symm]
lemma isRotation_symm {n : ℕ} {u v : DeBruijnVertex α n} (h : IsRotation u v) :
    IsRotation v u := by
  rcases isRotation_iff_exists_append.mp h with ⟨x, y, hu, hv⟩
  exact isRotation_iff_exists_append.mpr ⟨y, x, hv, hu⟩

@[trans]
lemma isRotation_trans {n : ℕ} {u v w : DeBruijnVertex α n}
    (huv : IsRotation u v) (hvw : IsRotation v w) : IsRotation u w := by
  rcases huv with ⟨r, rfl⟩
  rcases hvw with ⟨s, rfl⟩
  exact ⟨r + s, (rotateVertex_add u r s).symm⟩

/-- Decidability of cyclic rotation equivalence on `DeBruijnVertex α n`. -/
instance instDecidableRelIsRotation [DecidableEq α] {n : ℕ} :
    DecidableRel (IsRotation (α := α) (n := n)) := by
  intro u v
  by_cases hn : n = 0
  · subst hn
    exact decidable_of_iff (u = v)
      ⟨fun h ↦ h ▸ isRotation_refl u, fun _ ↦ by
        ext1
        have hu0 : u.val = [] := List.eq_nil_of_length_eq_zero u.length_val
        have hv0 : v.val = [] := List.eq_nil_of_length_eq_zero v.length_val
        rw [hu0, hv0]⟩
  · exact decidable_of_iff _ (isRotation_iff_lt (Nat.pos_of_ne_zero hn)).symm

lemma count_mem_rotateVertex [DecidableEq α] {n : ℕ} (u v : DeBruijnVertex α n)
    (h : IsRotation u v) (a : α) :
    u.val.count a = v.val.count a := by
  rcases h with ⟨r, rfl⟩
  exact (List.rotate_perm u.val r).symm.count_eq a

end VertexOps

/-! ### Co-Lexicographic Order -/

section ColexOrder

variable {α : Type*}

/-- Strict co-lexicographic order on finite words: `u <_{co-lex} v` iff `R(u) <_{lex} R(v)`. -/
def colexLT [LT α] (u v : List α) : Prop :=
  List.Lex (· < ·) u.reverse v.reverse

@[simp, grind =]
lemma colexLT_iff [LT α] {u v : List α} :
    colexLT u v ↔ List.Lex (· < ·) u.reverse v.reverse :=
  Iff.rfl

/-- Weak co-lexicographic order on finite words: `u ≤_{co-lex} v` iff `u <_{co-lex} v` or
`u = v`. -/
def colexLE [LT α] (u v : List α) : Prop :=
  colexLT u v ∨ u = v

@[simp, grind =]
lemma colexLE_iff [LT α] {u v : List α} : colexLE u v ↔ colexLT u v ∨ u = v :=
  Iff.rfl

lemma colexLT_iff_lt_reverse [LinearOrder α] {u v : List α} :
    colexLT u v ↔ u.reverse < v.reverse :=
  (List.lt_iff_lex_lt u.reverse v.reverse).symm

lemma colexLE_iff_le_reverse [LinearOrder α] {u v : List α} :
    colexLE u v ↔ u.reverse ≤ v.reverse := by
  rw [colexLE_iff, colexLT_iff_lt_reverse, le_iff_lt_or_eq, List.reverse_inj]

private lemma lex_iff_strictPrefix_or_exists [LinearOrder α] {l₁ l₂ : List α} :
    List.Lex (· < ·) l₁ l₂ ↔
      (l₁ <+: l₂ ∧ l₁ ≠ l₂) ∨
        ∃ p : List α, ∃ a b : α, ∃ s₁ s₂ : List α,
          l₁ = p ++ a :: s₁ ∧ l₂ = p ++ b :: s₂ ∧ a < b := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp
    | cons b t =>
      refine ⟨fun _ ↦ Or.inl ⟨List.nil_prefix, by simp⟩, fun _ ↦ List.Lex.nil⟩
  | cons a s₁ ih =>
    cases l₂ with
    | nil => simp
    | cons b s₂ =>
      constructor
      · intro h
        cases h with
        | rel hab =>
          exact Or.inr ⟨[], a, b, s₁, s₂, rfl, rfl, hab⟩
        | cons hs =>
          rcases (ih (l₂ := s₂)).mp hs with ⟨hp, hne⟩ | ⟨p, c, d, t₁, t₂, rfl, rfl, hcd⟩
          · exact Or.inl ⟨List.cons_prefix_cons.mpr ⟨rfl, hp⟩, fun h ↦ hne (List.cons.inj h).2⟩
          · exact Or.inr ⟨a :: p, c, d, t₁, t₂, rfl, rfl, hcd⟩
      · rintro (⟨hp, hne⟩ | ⟨p, c, d, t₁, t₂, h1, h2, hcd⟩)
        · obtain ⟨rfl, hp'⟩ := List.cons_prefix_cons.mp hp
          exact List.Lex.cons ((ih (l₂ := s₂)).mpr (Or.inl ⟨hp', fun h ↦ hne (congrArg _ h)⟩))
        · cases p with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at h1 h2
            rcases h1 with ⟨rfl, rfl⟩
            rcases h2 with ⟨rfl, rfl⟩
            exact List.Lex.rel hcd
          | cons x p' =>
            simp only [List.cons_append, List.cons.injEq] at h1 h2
            rcases h1 with ⟨rfl, rfl⟩
            rcases h2 with ⟨rfl, rfl⟩
            exact List.Lex.cons ((ih (l₂ := p' ++ d :: t₂)).mpr
              (Or.inr ⟨p', c, d, t₁, t₂, rfl, rfl, hcd⟩))

/-- Co-lexicographic characterization: `u <_{co-lex} v` iff `u` is a strict suffix of `v` or
`u = y₁ ++ a :: x`, `v = y₂ ++ b :: x` with `a < b`. -/
theorem colexLT_iff_strictSuffix_or_exists [LinearOrder α] {u v : List α} :
    colexLT u v ↔
      (u <:+ v ∧ u ≠ v) ∨
        ∃ y₁ y₂ : List α, ∃ a b : α, ∃ x : List α,
          u = y₁ ++ a :: x ∧ v = y₂ ++ b :: x ∧ a < b := by
  rw [colexLT_iff, lex_iff_strictPrefix_or_exists]
  constructor
  · rintro (⟨hp, hne⟩ | ⟨p, a, b, s₁, s₂, h1, h2, hab⟩)
    · refine Or.inl ⟨?_, fun h ↦ hne (congrArg List.reverse h)⟩
      rcases hp with ⟨t, ht⟩
      refine ⟨t.reverse, ?_⟩
      have hrev := congrArg List.reverse ht
      simpa only [List.reverse_append, List.reverse_reverse] using hrev
    · refine Or.inr ⟨s₁.reverse, s₂.reverse, a, b, p.reverse, ?_, ?_, hab⟩
      · have hrev := congrArg List.reverse h1
        simpa only [List.reverse_reverse, List.reverse_append, List.reverse_cons,
          List.append_assoc, List.singleton_append] using hrev
      · have hrev := congrArg List.reverse h2
        simpa only [List.reverse_reverse, List.reverse_append, List.reverse_cons,
          List.append_assoc, List.singleton_append] using hrev
  · rintro (⟨hs, hne⟩ | ⟨y₁, y₂, a, b, x, rfl, rfl, hab⟩)
    · refine Or.inl ⟨?_, fun h ↦ hne (List.reverse_inj.mp h)⟩
      rcases hs with ⟨t, rfl⟩
      exact ⟨t.reverse, List.reverse_append.symm⟩
    · refine Or.inr ⟨x.reverse, a, b, y₁.reverse, y₂.reverse, ?_, ?_, hab⟩
      · simp only [List.reverse_append, List.reverse_cons, List.append_assoc,
          List.singleton_append]
      · simp only [List.reverse_append, List.reverse_cons, List.append_assoc,
          List.singleton_append]

/-- For equal-length words, `colexLT u v` reduces to `u = y₁ ++ a :: x` and `v = y₂ ++ b :: x`
with `a < b`. -/
lemma colexLT_iff_exists_of_length_eq [LinearOrder α] {u v : List α}
    (hlen : u.length = v.length) :
    colexLT u v ↔
      ∃ y₁ y₂ : List α, ∃ a b : α, ∃ x : List α,
        u = y₁ ++ a :: x ∧ v = y₂ ++ b :: x ∧ a < b := by
  rw [colexLT_iff_strictSuffix_or_exists]
  refine or_iff_right ?_
  rintro ⟨hs, hne⟩
  exact hne (hs.eq_of_length hlen)

/-- Strict co-lexicographic order on `DeBruijnVertex α n`. -/
def vertexColexLT [LT α] {n : ℕ} (u v : DeBruijnVertex α n) : Prop :=
  colexLT u.val v.val

@[simp, grind =]
lemma vertexColexLT_iff [LT α] {n : ℕ} {u v : DeBruijnVertex α n} :
    vertexColexLT u v ↔ colexLT u.val v.val :=
  Iff.rfl

/-- Weak co-lexicographic order on `DeBruijnVertex α n`. -/
def vertexColexLE [LT α] {n : ℕ} (u v : DeBruijnVertex α n) : Prop :=
  colexLE u.val v.val

@[simp, grind =]
lemma vertexColexLE_iff [LT α] {n : ℕ} {u v : DeBruijnVertex α n} :
    vertexColexLE u v ↔ colexLE u.val v.val :=
  Iff.rfl

/-- Decidability of strict co-lexicographic order on `DeBruijnVertex α n`. -/
instance instDecidableRelVertexColexLT [DecidableEq α] [LT α] [DecidableLT α] {n : ℕ} :
    DecidableRel (vertexColexLT (α := α) (n := n)) :=
  fun u v ↦ inferInstanceAs (Decidable (List.Lex (· < ·) u.val.reverse v.val.reverse))

/-- Decidability of weak co-lexicographic order on `DeBruijnVertex α n`. -/
instance instDecidableRelVertexColexLE [DecidableEq α] [LT α] [DecidableLT α] {n : ℕ} :
    DecidableRel (vertexColexLE (α := α) (n := n)) :=
  fun u v ↦ decidable_of_iff
    (List.Lex (· < ·) u.val.reverse v.val.reverse ∨ u.val = v.val)
    (by simp [vertexColexLE_iff, colexLE_iff, colexLT_iff])

lemma vertexColexLT_irrefl [LinearOrder α] {n : ℕ} (u : DeBruijnVertex α n) :
    ¬ vertexColexLT u u := by
  rw [vertexColexLT_iff, colexLT_iff_lt_reverse]
  exact lt_irrefl _

lemma vertexColexLT_trans [LinearOrder α] {n : ℕ} {u v w : DeBruijnVertex α n}
    (huv : vertexColexLT u v) (hvw : vertexColexLT v w) : vertexColexLT u w := by
  rw [vertexColexLT_iff, colexLT_iff_lt_reverse] at huv hvw ⊢
  exact huv.trans hvw

lemma vertexColexLT_asymm [LinearOrder α] {n : ℕ} {u v : DeBruijnVertex α n}
    (huv : vertexColexLT u v) : ¬ vertexColexLT v u :=
  fun hvu ↦ vertexColexLT_irrefl u (vertexColexLT_trans huv hvu)

lemma vertexColexLT_trichotomy [LinearOrder α] {n : ℕ} (u v : DeBruijnVertex α n) :
    vertexColexLT u v ∨ u = v ∨ vertexColexLT v u := by
  rw [vertexColexLT_iff, colexLT_iff_lt_reverse, vertexColexLT_iff, colexLT_iff_lt_reverse]
  rcases lt_trichotomy u.val.reverse v.val.reverse with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (DeBruijnVertex.ext (List.reverse_inj.mp h)))
  · exact Or.inr (Or.inr h)

lemma vertexColexLE_refl [LinearOrder α] {n : ℕ} (u : DeBruijnVertex α n) :
    vertexColexLE u u :=
  Or.inr rfl

lemma vertexColexLE_trans [LinearOrder α] {n : ℕ} {u v w : DeBruijnVertex α n}
    (huv : vertexColexLE u v) (hvw : vertexColexLE v w) : vertexColexLE u w := by
  rw [vertexColexLE_iff, colexLE_iff_le_reverse] at huv hvw ⊢
  exact huv.trans hvw

lemma vertexColexLE_antisymm [LinearOrder α] {n : ℕ} {u v : DeBruijnVertex α n}
    (huv : vertexColexLE u v) (hvu : vertexColexLE v u) : u = v := by
  rw [vertexColexLE_iff, colexLE_iff_le_reverse] at huv hvu
  exact DeBruijnVertex.ext (List.reverse_inj.mp (le_antisymm huv hvu))

lemma vertexColexLE_total [LinearOrder α] {n : ℕ} (u v : DeBruijnVertex α n) :
    vertexColexLE u v ∨ vertexColexLE v u := by
  rw [vertexColexLE_iff, colexLE_iff_le_reverse, vertexColexLE_iff, colexLE_iff_le_reverse]
  exact le_total _ _

lemma vertexColexLT_iff_le_and_ne [LinearOrder α] {n : ℕ} {u v : DeBruijnVertex α n} :
    vertexColexLT u v ↔ vertexColexLE u v ∧ u ≠ v := by
  rw [vertexColexLT_iff, colexLT_iff_lt_reverse, vertexColexLE_iff, colexLE_iff_le_reverse,
    lt_iff_le_and_ne]
  simp [DeBruijnVertex.ext_iff]

lemma not_vertexColexLT_iff_le [LinearOrder α] {n : ℕ} {u v : DeBruijnVertex α n} :
    ¬ vertexColexLT u v ↔ vertexColexLE v u := by
  rw [vertexColexLT_iff, colexLT_iff_lt_reverse, vertexColexLE_iff, colexLE_iff_le_reverse,
    not_lt]

/-- Complementation reverses `vertexColexLT` on `DeBruijnVertex (Fin k) n`. -/
lemma complVertex_vertexColexLT_iff {k n : ℕ} {u v : DeBruijnVertex (Fin k) n} :
    vertexColexLT (complVertex v) (complVertex u) ↔ vertexColexLT u v := by
  rw [vertexColexLT_iff, colexLT_iff_exists_of_length_eq (by simp),
    vertexColexLT_iff, colexLT_iff_exists_of_length_eq (by simp)]
  constructor
  · rintro ⟨y₁, y₂, a, b, x, hv, hu, hab⟩
    refine ⟨y₂.map complFin, y₁.map complFin, complFin b, complFin a, x.map complFin, ?_, ?_,
      complFin_lt_iff.mpr hab⟩
    · have h := congrArg (List.map complFin) hu
      simpa only [val_complVertex, List.map_map, Function.comp_def, complFin_complFin,
        List.map_id', List.map_append, List.map_cons] using h
    · have h := congrArg (List.map complFin) hv
      simpa only [val_complVertex, List.map_map, Function.comp_def, complFin_complFin,
        List.map_id', List.map_append, List.map_cons] using h
  · rintro ⟨y₁, y₂, a, b, x, hu, hv, hab⟩
    exact ⟨y₂.map complFin, y₁.map complFin, complFin b, complFin a, x.map complFin,
      by simp [hv], by simp [hu], complFin_lt_iff.mpr hab⟩

end ColexOrder

/-! ### Finite and Infinite De Bruijn Sequences and Sequence Orderings -/

section DeBruijnSequences

/-- An `(n, k)`-De Bruijn sequence is a duplicate-free list containing all `n`-words over `Fin k`
such that each adjacent pair `(τ w, w σ)` and the wrap-around pair `(last, first)` are directed
edges in the de Bruijn digraph. -/
def IsDeBruijnSeq (n k : ℕ) (L : List (DeBruijnVertex (Fin k) n)) : Prop :=
  L.Nodup ∧
    (∀ u : DeBruijnVertex (Fin k) n, u ∈ L) ∧
    L.IsChain DeBruijnAdj ∧
    ∀ hne : L ≠ [], DeBruijnAdj (L.getLast hne) (L.head hne)

lemma isDeBruijnSeq_def (n k : ℕ) (L : List (DeBruijnVertex (Fin k) n)) :
    IsDeBruijnSeq n k L =
      (L.Nodup ∧ (∀ u : DeBruijnVertex (Fin k) n, u ∈ L) ∧ L.IsChain DeBruijnAdj ∧
        ∀ hne : L ≠ [], DeBruijnAdj (L.getLast hne) (L.head hne)) :=
  rfl

/-- Every `(n, k)`-De Bruijn sequence has length `k ^ n`. -/
lemma IsDeBruijnSeq.length_eq {n k : ℕ} {L : List (DeBruijnVertex (Fin k) n)}
    (hL : IsDeBruijnSeq n k L) : L.length = k ^ n := by
  have hperm : L.Perm (Finset.univ : Finset (DeBruijnVertex (Fin k) n)).toList :=
    (List.perm_ext_iff_of_nodup hL.1 (Finset.nodup_toList _)).mpr fun u ↦
      ⟨fun _ ↦ Finset.mem_toList.mpr (Finset.mem_univ u), fun _ ↦ hL.2.1 u⟩
  rw [hperm.length_eq, Finset.length_toList, Finset.card_univ, DeBruijnVertex.card,
    Fintype.card_fin]

/-- Reversing the list and every word preserves `(n, k)`-De Bruijn sequences. -/
lemma IsDeBruijnSeq.rev_map_revVertex {n k : ℕ} {L : List (DeBruijnVertex (Fin k) n)}
    (hL : IsDeBruijnSeq n k L) :
    IsDeBruijnSeq n k ((L.map revVertex).reverse) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.nodup_reverse]
    exact hL.1.map revVertex_injective
  · intro u
    rw [List.mem_reverse, List.mem_map]
    exact ⟨revVertex u, hL.2.1 (revVertex u), revVertex_revVertex u⟩
  · rw [List.isChain_reverse]
    have hmap : (L.map revVertex).IsChain (fun a b ↦ DeBruijnAdj b a) := by
      rw [List.isChain_map]
      exact hL.2.2.1.imp fun u v huv ↦ deBruijnAdj_revVertex_iff.mpr huv
    exact hmap
  · intro hne
    have hneL : L ≠ [] := by
      intro h0
      simp [h0] at hne
    have hneMap : L.map revVertex ≠ [] := mt List.map_eq_nil_iff.mp hneL
    rw [List.getLast_reverse _, List.head_reverse _,
      List.head_map _, List.getLast_map _, deBruijnAdj_revVertex_iff]
    exact hL.2.2.2 hneL

/-- Symbol-wise complementation preserves `(n, k)`-De Bruijn sequences. -/
lemma IsDeBruijnSeq.map_complVertex {n k : ℕ} {L : List (DeBruijnVertex (Fin k) n)}
    (hL : IsDeBruijnSeq n k L) :
    IsDeBruijnSeq n k (L.map complVertex) := by
  refine ⟨hL.1.map complVertex_injective, ?_, ?_, ?_⟩
  · intro u
    rw [List.mem_map]
    exact ⟨complVertex u, hL.2.1 (complVertex u), complVertex_complVertex u⟩
  · rw [List.isChain_map]
    exact hL.2.2.1.imp fun u v huv ↦ deBruijnAdj_complVertex_iff.mpr huv
  · intro hne
    have hneL : L ≠ [] := mt List.map_eq_nil_iff.mpr hne
    rw [List.getLast_map _, List.head_map _, deBruijnAdj_complVertex_iff]
    exact hL.2.2.2 hneL

/-- An infinite `n`-De Bruijn sequence is a bijection `S : ℕ → DeBruijnVertex ℕ n` such that
every consecutive pair `(S i, S (i + 1))` is a directed edge in `deBruijnDigraph ℕ n`. -/
def IsInfDeBruijnSeq (n : ℕ) (S : ℕ → DeBruijnVertex ℕ n) : Prop :=
  Function.Bijective S ∧ ∀ i : ℕ, DeBruijnAdj (S i) (S (i + 1))

lemma isInfDeBruijnSeq_def (n : ℕ) (S : ℕ → DeBruijnVertex ℕ n) :
    IsInfDeBruijnSeq n S =
      (Function.Bijective S ∧ ∀ i : ℕ, DeBruijnAdj (S i) (S (i + 1))) :=
  rfl

/-- Strict precedence `u < v` in a list `L : List α`. -/
def listLt {α : Type*} (L : List α) (u v : α) : Prop :=
  ∃ i j : ℕ, ∃ (hi : i < L.length) (hj : j < L.length), L[i] = u ∧ L[j] = v ∧ i < j

/-- Weak precedence `u ≤ v` in a list `L : List α`. -/
def listLe {α : Type*} (L : List α) (u v : α) : Prop :=
  listLt L u v ∨ u = v

lemma listLt_iff {α : Type*} (L : List α) (u v : α) :
    listLt L u v ↔
      ∃ i j : ℕ, ∃ (hi : i < L.length) (hj : j < L.length), L[i] = u ∧ L[j] = v ∧ i < j :=
  Iff.rfl

lemma listLe_iff {α : Type*} (L : List α) (u v : α) :
    listLe L u v ↔ listLt L u v ∨ u = v :=
  Iff.rfl

lemma listLt.ne {α : Type*} {L : List α} (hnd : L.Nodup) {u v : α} (h : listLt L u v) :
    u ≠ v := by
  rcases h with ⟨i, j, hi, hj, rfl, rfl, hij⟩
  intro heq
  have := (List.Nodup.getElem_inj_iff hnd).mp heq
  omega

lemma listLt.irrefl {α : Type*} {L : List α} (hnd : L.Nodup) (u : α) : ¬ listLt L u u :=
  fun h ↦ h.ne hnd rfl

lemma listLt.trans {α : Type*} {L : List α} (hnd : L.Nodup) {u v w : α}
    (huv : listLt L u v) (hvw : listLt L v w) : listLt L u w := by
  rcases huv with ⟨i, j₁, hi, hj₁, rfl, hv1, hij⟩
  rcases hvw with ⟨j₂, k, hj₂, hk, hv2, rfl, hjk⟩
  have hj : j₁ = j₂ := (List.Nodup.getElem_inj_iff hnd).mp (hv1.trans hv2.symm)
  exact ⟨i, k, hi, hk, rfl, rfl, by omega⟩

lemma listLt.asymm {α : Type*} {L : List α} (hnd : L.Nodup) {u v : α}
    (huv : listLt L u v) : ¬ listLt L v u :=
  fun hvu ↦ (huv.trans hnd hvu).irrefl hnd u

lemma listLt_trichotomy {α : Type*} {L : List α} {u v : α} (hu : u ∈ L) (hv : v ∈ L) :
    listLt L u v ∨ u = v ∨ listLt L v u := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact Or.inl ⟨i, j, hi, hj, rfl, rfl, hij⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨j, i, hj, hi, rfl, rfl, hij⟩)

lemma listLe.trans {α : Type*} {L : List α} (hnd : L.Nodup) {u v w : α}
    (huv : listLe L u v) (hvw : listLe L v w) : listLe L u w := by
  rcases huv with huv | rfl
  · rcases hvw with hvw | rfl
    · exact Or.inl (huv.trans hnd hvw)
    · exact Or.inl huv
  · exact hvw

lemma listLt_of_listLt_of_listLe {α : Type*} {L : List α} (hnd : L.Nodup) {u v w : α}
    (huv : listLt L u v) (hvw : listLe L v w) : listLt L u w := by
  rcases hvw with hvw | rfl
  · exact huv.trans hnd hvw
  · exact huv

lemma listLt_of_listLe_of_listLt {α : Type*} {L : List α} (hnd : L.Nodup) {u v w : α}
    (huv : listLe L u v) (hvw : listLt L v w) : listLt L u w := by
  rcases huv with huv | rfl
  · exact huv.trans hnd hvw
  · exact hvw

lemma listLt.mem_left {α : Type*} {L : List α} {u v : α} (h : listLt L u v) : u ∈ L := by
  rcases h with ⟨i, _, hi, _, rfl, _, _⟩
  exact List.getElem_mem hi

lemma listLt.mem_right {α : Type*} {L : List α} {u v : α} (h : listLt L u v) : v ∈ L := by
  rcases h with ⟨_, j, _, hj, _, rfl, _⟩
  exact List.getElem_mem hj

lemma listLt_reverse_iff {α : Type*} {L : List α} {u v : α} :
    listLt L.reverse v u ↔ listLt L u v := by
  constructor
  · rintro ⟨i, j, hi, hj, rfl, rfl, hij⟩
    rw [List.length_reverse] at hi hj
    refine ⟨L.length - 1 - j, L.length - 1 - i, by omega, by omega, ?_, ?_, by omega⟩
    · rw [List.getElem_reverse]
    · rw [List.getElem_reverse]
  · rintro ⟨i, j, hi, hj, rfl, rfl, hij⟩
    refine ⟨L.length - 1 - j, L.length - 1 - i, by rw [List.length_reverse]; omega,
      by rw [List.length_reverse]; omega, ?_, ?_, by omega⟩
    · rw [List.getElem_reverse]; congr 1; omega
    · rw [List.getElem_reverse]; congr 1; omega

lemma listLt_map_iff {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {L : List α} {u v : α} :
    listLt (L.map f) (f u) (f v) ↔ listLt L u v := by
  constructor
  · rintro ⟨i, j, hi, hj, hu, hv, hij⟩
    rw [List.length_map] at hi hj
    rw [List.getElem_map] at hu hv
    exact ⟨i, j, hi, hj, hf hu, hf hv, hij⟩
  · rintro ⟨i, j, hi, hj, rfl, rfl, hij⟩
    exact ⟨i, j, by simpa using hi, by simpa using hj, by simp, by simp, hij⟩

lemma listLt_prefix {α : Type*} {L₁ L₂ : List α} (hp : L₁ <+: L₂) {u v : α}
    (h : listLt L₁ u v) : listLt L₂ u v := by
  rcases hp with ⟨t, rfl⟩
  rcases h with ⟨i, j, hi, hj, rfl, rfl, hij⟩
  refine ⟨i, j, by simp; omega, by simp; omega, ?_, ?_, hij⟩
  · rw [List.getElem_append_left hi]
  · rw [List.getElem_append_left hj]

/-- Immediate successor relation `v` immediately follows `u` in `L`. -/
def listSucc {α : Type*} (L : List α) (u v : α) : Prop :=
  ∃ i : ℕ, ∃ hi : i + 1 < L.length, L[i] = u ∧ L[i + 1] = v

lemma listSucc.listLt {α : Type*} {L : List α} {u v : α} (h : listSucc L u v) :
    listLt L u v := by
  rcases h with ⟨i, hi, rfl, rfl⟩
  exact ⟨i, i + 1, by omega, hi, rfl, rfl, Nat.lt_succ_self i⟩

lemma listSucc.unique_right {α : Type*} {L : List α} (hnd : L.Nodup) {u v₁ v₂ : α}
    (h₁ : listSucc L u v₁) (h₂ : listSucc L u v₂) : v₁ = v₂ := by
  rcases h₁ with ⟨i₁, hi₁, hu₁, rfl⟩
  rcases h₂ with ⟨i₂, hi₂, hu₂, rfl⟩
  have hi : i₁ = i₂ := (List.Nodup.getElem_inj_iff hnd).mp (hu₁.trans hu₂.symm)
  subst hi
  rfl

lemma listSucc.unique_left {α : Type*} {L : List α} (hnd : L.Nodup) {u₁ u₂ v : α}
    (h₁ : listSucc L u₁ v) (h₂ : listSucc L u₂ v) : u₁ = u₂ := by
  rcases h₁ with ⟨i₁, hi₁, rfl, hv₁⟩
  rcases h₂ with ⟨i₂, hi₂, rfl, hv₂⟩
  have hi : i₁ + 1 = i₂ + 1 := (List.Nodup.getElem_inj_iff hnd).mp (hv₁.trans hv₂.symm)
  have heq : i₁ = i₂ := by omega
  subst heq
  rfl

lemma listSucc.deBruijnAdj {α : Type*} {L : List α} {R : α → α → Prop}
    (hch : L.IsChain R) {u v : α} (h : listSucc L u v) : R u v := by
  rcases h with ⟨i, hi, rfl, rfl⟩
  exact (List.isChain_iff_getElem.mp hch) i hi

lemma listSucc.no_between {α : Type*} {L : List α} (hnd : L.Nodup) {u v w : α}
    (huv : listSucc L u v) (huw : Papers.arxiv_2104_02999.listLt L u w) : listLe L v w := by
  rcases huv with ⟨i, hi, hu, rfl⟩
  rcases huw with ⟨i', j, hi', hj, hu', rfl, hij⟩
  have hi_eq : i = i' := (List.Nodup.getElem_inj_iff hnd).mp (hu.trans hu'.symm)
  subst hi_eq
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with hjeq | hjgt
  · subst hjeq; exact Or.inr rfl
  · exact Or.inl ⟨i + 1, j, hi, hj, rfl, rfl, hjgt⟩

end DeBruijnSequences

/-! ### Greedy Prefer-Max and Prefer-Min De Bruijn Sequences -/

section GreedyPreferMax

/-- Shift-and-append vertex `x ++ [τ]` from `u = a :: x` when `1 ≤ n`. -/
def snocDropVertex {α : Type*} {n : ℕ} (hn : 1 ≤ n) (u : DeBruijnVertex α n) (τ : α) :
    DeBruijnVertex α n :=
  DeBruijnVertex.mk (u.val.drop 1 ++ [τ]) (by simp [u.length_val]; omega)

@[simp, grind =]
lemma val_snocDropVertex {α : Type*} {n : ℕ} (hn : 1 ≤ n) (u : DeBruijnVertex α n) (τ : α) :
    (snocDropVertex hn u τ).val = u.val.drop 1 ++ [τ] :=
  rfl

lemma deBruijnAdj_snocDropVertex {α : Type*} {n : ℕ} (hn : 1 ≤ n)
    (u : DeBruijnVertex α n) (τ : α) :
    DeBruijnAdj u (snocDropVertex hn u τ) := by
  rcases hu : u.val with _ | ⟨a, x⟩
  · have hlen := u.length_val; rw [hu, List.length_nil] at hlen; omega
  · exact ⟨x, a, τ, hu, by simp [hu]⟩

lemma exists_snocDropVertex_of_deBruijnAdj {α : Type*} {n : ℕ} (hn : 1 ≤ n)
    {u v : DeBruijnVertex α n} (h : DeBruijnAdj u v) :
    ∃ τ : α, v = snocDropVertex hn u τ := by
  rcases h with ⟨x, a, τ, hu, hv⟩
  refine ⟨τ, ?_⟩
  ext1
  simp [hu, hv]

lemma complVertex_snocDropVertex {k n : ℕ} (hn : 1 ≤ n)
    (u : DeBruijnVertex (Fin k) n) (τ : Fin k) :
    complVertex (snocDropVertex hn u τ) = snocDropVertex hn (complVertex u) (complFin τ) := by
  ext1
  simp

/-- Initial word `0^{n - 1} (k - 1)` of `Pmax(n, k)` for `1 ≤ n` and `1 ≤ k`. -/
def prefMaxStart (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) : DeBruijnVertex (Fin k) n :=
  DeBruijnVertex.mk (List.replicate (n - 1) ⟨0, hk⟩ ++ [⟨k - 1, by omega⟩])
    (by simp; omega)

/-- Initial word `(k - 1)^{n - 1} 0` of `Pmin(n, k)` for `1 ≤ n` and `1 ≤ k`. -/
def prefMinStart (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) : DeBruijnVertex (Fin k) n :=
  DeBruijnVertex.mk (List.replicate (n - 1) ⟨k - 1, by omega⟩ ++ [⟨0, hk⟩])
    (by simp; omega)

lemma complVertex_prefMaxStart (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    complVertex (prefMaxStart n k hn hk) = prefMinStart n k hn hk := by
  ext1
  simp [prefMaxStart, prefMinStart, complFin]

lemma revVertex_prefMaxStart (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    revVertex (prefMaxStart n k hn hk) =
      DeBruijnVertex.mk (⟨k - 1, by omega⟩ :: List.replicate (n - 1) ⟨0, hk⟩)
        (by simp; omega) := by
  ext1
  simp [prefMaxStart]

/-- One greedy step for `Pmax`: choose the maximal symbol `τ : Fin k` such that
`snocDropVertex hn u τ` is not yet in `visited`. -/
def prefMaxStep {n k : ℕ} (hn : 1 ≤ n) (visited : List (DeBruijnVertex (Fin k) n))
    (u : DeBruijnVertex (Fin k) n) : Option (DeBruijnVertex (Fin k) n) :=
  ((List.finRange k).reverse.find? (fun τ ↦ decide (snocDropVertex hn u τ ∉ visited))).map
    (snocDropVertex hn u)

/-- One greedy step for `Pmin`: choose the minimal symbol `τ : Fin k` such that
`snocDropVertex hn u τ` is not yet in `visited`. -/
def prefMinStep {n k : ℕ} (hn : 1 ≤ n) (visited : List (DeBruijnVertex (Fin k) n))
    (u : DeBruijnVertex (Fin k) n) : Option (DeBruijnVertex (Fin k) n) :=
  ((List.finRange k).find? (fun τ ↦ decide (snocDropVertex hn u τ ∉ visited))).map
    (snocDropVertex hn u)

private lemma finRange_reverse_eq_map_complFin (k : ℕ) :
    (List.finRange k).reverse = (List.finRange k).map complFin := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    rw [List.length_reverse, List.length_finRange] at hi1
    rw [List.getElem_reverse, List.getElem_map, List.getElem_finRange, List.getElem_finRange]
    simp only [List.length_finRange]
    ext
    simp only [Fin.val_cast, val_complFin]

private lemma prefMinStep_map_complVertex {n k : ℕ} (hn : 1 ≤ n)
    (visited : List (DeBruijnVertex (Fin k) n)) (u : DeBruijnVertex (Fin k) n) :
    prefMinStep hn (visited.map complVertex) (complVertex u) =
      (prefMaxStep hn visited u).map complVertex := by
  rw [prefMinStep, prefMaxStep, finRange_reverse_eq_map_complFin, List.find?_map]
  have hpred : (fun τ ↦ decide (snocDropVertex hn (complVertex u) τ ∉
      visited.map complVertex)) =
      ((fun τ ↦ decide (snocDropVertex hn u τ ∉ visited)) ∘ complFin) := by
    funext τ
    have heq : snocDropVertex hn (complVertex u) τ =
        complVertex (snocDropVertex hn u (complFin τ)) := by
      rw [complVertex_snocDropVertex, complFin_complFin]
    simp only [Function.comp_apply, heq, List.mem_map_of_injective complVertex_injective]
  rw [hpred]
  cases ((List.finRange k).find?
      ((fun τ ↦ decide (snocDropVertex hn u τ ∉ visited)) ∘ complFin)) <;>
    simp [complVertex_snocDropVertex]

/-- Iterate a greedy transition step `m` times from `curr` with reverse accumulator `acc`. -/
def greedyLoop {α : Type*} (step : List α → α → Option α) : ℕ → List α → α → List α
  | 0, acc, _ => acc.reverse
  | m + 1, acc, curr =>
    match step acc curr with
    | none => acc.reverse
    | some nxt => greedyLoop step m (nxt :: acc) nxt

private lemma greedyLoop_map {α β : Type*} (f : α → β)
    (step₁ : List α → α → Option α) (step₂ : List β → β → Option β)
    (hstep : ∀ acc curr, step₂ (acc.map f) (f curr) = (step₁ acc curr).map f) :
    ∀ (m : ℕ) (acc : List α) (curr : α),
      greedyLoop step₂ m (acc.map f) (f curr) = (greedyLoop step₁ m acc curr).map f
  | 0, acc, _ => by simp [greedyLoop, List.map_reverse]
  | m + 1, acc, curr => by
    simp only [greedyLoop, hstep acc curr]
    cases step₁ acc curr with
    | none => simp [List.map_reverse]
    | some nxt =>
      simpa only [Option.map_some, List.map_cons] using greedyLoop_map f step₁ step₂ hstep m
        (nxt :: acc) nxt

/-- The prefer-max `(n, k)`-De Bruijn sequence `Pmax(n, k)`. -/
def prefMax (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) : List (DeBruijnVertex (Fin k) n) :=
  greedyLoop (prefMaxStep hn) (k ^ n - 1) [prefMaxStart n k hn hk] (prefMaxStart n k hn hk)

/-- The prefer-min `(n, k)`-De Bruijn sequence `Pmin(n, k)`. -/
def prefMin (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) : List (DeBruijnVertex (Fin k) n) :=
  greedyLoop (prefMinStep hn) (k ^ n - 1) [prefMinStart n k hn hk] (prefMinStart n k hn hk)

/-- The reversed prefer-max sequence `rev_Pmax(n, k)`. -/
def revPrefMax (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) : List (DeBruijnVertex (Fin k) n) :=
  (prefMax n k hn hk).reverse.map revVertex

/-- The reversed prefer-min sequence `rev_Pmin(n, k)`. -/
def revPrefMin (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) : List (DeBruijnVertex (Fin k) n) :=
  (prefMin n k hn hk).reverse.map revVertex

/-- Complementation duality: `Pmin(n, k)` is obtained from `Pmax(n, k)` by replacing each symbol
`σ` with `k - 1 - σ`. -/
theorem prefMin_eq_compl_prefMax (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    prefMin n k hn hk = (prefMax n k hn hk).map complVertex := by
  rw [prefMin, prefMax, ← complVertex_prefMaxStart n k hn hk]
  exact greedyLoop_map complVertex (prefMaxStep hn) (prefMinStep hn)
    (prefMinStep_map_complVertex hn) (k ^ n - 1) [prefMaxStart n k hn hk]
    (prefMaxStart n k hn hk)

/-- Complementation duality: `rev_Pmin(n, k)` is obtained from `rev_Pmax(n, k)` by replacing
each symbol `σ` with `k - 1 - σ`. -/
theorem revPrefMin_eq_compl_revPrefMax (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    revPrefMin n k hn hk = (revPrefMax n k hn hk).map complVertex := by
  simp only [revPrefMin, revPrefMax, prefMin_eq_compl_prefMax, List.map_reverse, List.map_map,
    Function.comp_def, revVertex_complVertex]

private lemma mem_finRange_reverse (k : ℕ) (τ : Fin k) : τ ∈ (List.finRange k).reverse :=
  List.mem_reverse.mpr (List.mem_finRange τ)

private lemma idxOf_finRange_reverse_lt {k : ℕ} {τ₁ τ₂ : Fin k} (h : τ₁ < τ₂) :
    (List.finRange k).reverse.idxOf τ₂ < (List.finRange k).reverse.idxOf τ₁ := by
  have hi₂ : (List.finRange k).reverse.idxOf τ₂ < (List.finRange k).reverse.length :=
    List.idxOf_lt_length_of_mem (mem_finRange_reverse k τ₂)
  have hi₁ : (List.finRange k).reverse.idxOf τ₁ < (List.finRange k).reverse.length :=
    List.idxOf_lt_length_of_mem (mem_finRange_reverse k τ₁)
  have hget₂ : (List.finRange k).reverse[(List.finRange k).reverse.idxOf τ₂] = τ₂ :=
    List.getElem_idxOf hi₂
  have hget₁ : (List.finRange k).reverse[(List.finRange k).reverse.idxOf τ₁] = τ₁ :=
    List.getElem_idxOf hi₁
  rw [List.length_reverse, List.length_finRange] at hi₂ hi₁
  rw [List.getElem_reverse, List.getElem_finRange] at hget₂ hget₁
  have hval₂ : τ₂.1 = k - 1 - (List.finRange k).reverse.idxOf τ₂ := by
    have := congrArg Fin.val hget₂
    simp only [List.length_finRange, Fin.val_cast] at this
    exact this.symm
  have hval₁ : τ₁.1 = k - 1 - (List.finRange k).reverse.idxOf τ₁ := by
    have := congrArg Fin.val hget₁
    simp only [List.length_finRange, Fin.val_cast] at this
    exact this.symm
  have hlt : τ₁.1 < τ₂.1 := h
  omega

private lemma prefMaxStep_eq_some {n k : ℕ} (hn : 1 ≤ n)
    (visited : List (DeBruijnVertex (Fin k) n)) (u : DeBruijnVertex (Fin k) n)
    (τ : Fin k) (hnot : snocDropVertex hn u τ ∉ visited)
    (hmax : ∀ τ' : Fin k, τ < τ' → snocDropVertex hn u τ' ∈ visited) :
    prefMaxStep hn visited u = some (snocDropVertex hn u τ) := by
  rw [prefMaxStep]
  have hnd : (List.finRange k).reverse.Nodup := List.nodup_reverse.mpr (List.nodup_finRange k)
  have hfind : (List.finRange k).reverse.find?
      (fun a ↦ decide (snocDropVertex hn u a ∉ visited)) = some τ := by
    rw [List.find?_eq_some_iff_getElem]
    have hτ_mem := mem_finRange_reverse k τ
    have hτ_lt_len : (List.finRange k).reverse.idxOf τ < (List.finRange k).reverse.length :=
      List.idxOf_lt_length_of_mem hτ_mem
    refine ⟨decide_eq_true hnot, (List.finRange k).reverse.idxOf τ,
      hτ_lt_len, List.getElem_idxOf hτ_lt_len, ?_⟩
    intro j hj
    have hj_len : j < (List.finRange k).reverse.length := lt_trans hj hτ_lt_len
    set τ' := (List.finRange k).reverse[j]'hj_len
    have hidx : (List.finRange k).reverse.idxOf τ' = j := hnd.idxOf_getElem j hj_len
    have hτ_lt : τ < τ' := by
      rcases lt_trichotomy τ τ' with hlt | rfl | hgt
      · exact hlt
      · omega
      · have := idxOf_finRange_reverse_lt hgt
        omega
    have hmem' : snocDropVertex hn u τ' ∈ visited := hmax τ' hτ_lt
    simp [hmem']
  simp only [hfind, Option.map_some]

private lemma greedyLoop_prefMax_eq_of_chain {n k : ℕ} (hn : 1 ≤ n)
    (S : List (DeBruijnVertex (Fin k) n)) (hnd : S.Nodup) (hall : ∀ u, u ∈ S)
    (hch : S.IsChain DeBruijnAdj)
    (hprefMax : ∀ (u : DeBruijnVertex (Fin k) n) (τ₁ τ₂ : Fin k), τ₁ < τ₂ →
      listLt S (snocDropVertex hn u τ₂) (snocDropVertex hn u τ₁)) :
    ∀ (m : ℕ) (acc rest : List (DeBruijnVertex (Fin k) n)) (curr : DeBruijnVertex (Fin k) n),
      rest.length = m →
      acc.reverse ++ rest = S →
      acc.head? = some curr →
      greedyLoop (prefMaxStep hn) m acc curr = S
  | 0, acc, rest, _, hlen, happ, _ => by
    obtain rfl : rest = [] := List.eq_nil_of_length_eq_zero hlen
    simpa [greedyLoop] using happ
  | m + 1, acc, rest, curr, hlen, happ, hhead => by
    rcases rest with _ | ⟨nxt, rest'⟩
    · simp at hlen
    · simp only [List.length_cons, Nat.succ.injEq] at hlen
      obtain ⟨acc', rfl⟩ : ∃ acc', acc = curr :: acc' := by
        cases acc with
        | nil => simp at hhead
        | cons a t =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          exact ⟨t, hhead ▸ rfl⟩
      have hadj : DeBruijnAdj curr nxt := by
        have hch' := happ ▸ hch
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hch'
        exact (List.isChain_split.mp hch').2.rel
      obtain ⟨τ, rfl⟩ := exists_snocDropVertex_of_deBruijnAdj hn hadj
      have hnot : snocDropVertex hn curr τ ∉ curr :: acc' := by
        intro hmem
        have hnd' : ((curr :: acc').reverse ++ snocDropVertex hn curr τ :: rest').Nodup :=
          happ ▸ hnd
        rw [List.nodup_append] at hnd'
        exact hnd'.2.2 _ (List.mem_reverse.mpr hmem) _ List.mem_cons_self rfl
      have hmax : ∀ τ' : Fin k, τ < τ' → snocDropVertex hn curr τ' ∈ curr :: acc' := by
        intro τ' hτ
        have hlt : listLt S (snocDropVertex hn curr τ') (snocDropVertex hn curr τ) :=
          hprefMax curr τ τ' hτ
        have hmemS : snocDropVertex hn curr τ' ∈ S := hall _
        rw [← happ, List.mem_append] at hmemS
        rcases hmemS with hmem_acc | hmem_rest
        · exact List.mem_reverse.mp hmem_acc
        · exfalso
          rcases List.mem_cons.mp hmem_rest with heq | hmem_rest'
          · exact hlt.ne hnd heq
          · have hlt2 : listLt S (snocDropVertex hn curr τ) (snocDropVertex hn curr τ') := by
              rw [← happ]
              obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hmem_rest'
              let p := (curr :: acc').reverse.length
              have hp_lt : p <
                  ((curr :: acc').reverse ++ snocDropVertex hn curr τ :: rest').length := by
                simp only [p, List.length_append, List.length_cons, List.length_reverse]
                omega
              have hpj_lt : p + (1 + j) <
                  ((curr :: acc').reverse ++ snocDropVertex hn curr τ :: rest').length := by
                simp only [p, List.length_append, List.length_cons, List.length_reverse]
                omega
              have h1j : p + (1 + j) - (curr :: acc').reverse.length = j + 1 := by
                simp only [p]
                omega
              refine ⟨p, p + (1 + j), hp_lt, hpj_lt, ?_, ?_, by omega⟩
              · simp [p]
              · rw [List.getElem_append_right (Nat.le_add_right p (1 + j))]
                simp only [h1j, List.getElem_cons_succ, hj_eq]
            exact hlt.asymm hnd hlt2
      have hstep := prefMaxStep_eq_some hn (curr :: acc') curr τ hnot hmax
      simp only [greedyLoop, hstep]
      refine greedyLoop_prefMax_eq_of_chain hn S hnd hall hch hprefMax m
        (snocDropVertex hn curr τ :: curr :: acc') rest' (snocDropVertex hn curr τ) hlen ?_ rfl
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at happ ⊢
      exact happ

/-- Uniqueness of `Pmax(n, k)`: any `(n, k)`-De Bruijn sequence starting with `0^{n - 1}(k - 1)`
in which `x(τ + 1)` precedes `xτ` for all `x` and `τ < k - 1` equals `prefMax n k hn hk`. -/
theorem eq_prefMax_of_isDeBruijnSeq {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {S : List (DeBruijnVertex (Fin k) n)} (hDB : IsDeBruijnSeq n k S)
    (hhead : S.head? = some (prefMaxStart n k hn hk))
    (hrule : ∀ (x : List (Fin k)) (hx : x.length = n - 1) (τ : Fin k) (hτ : τ.1 + 1 < k),
      listLt S
        (DeBruijnVertex.mk (x ++ [⟨τ.1 + 1, hτ⟩]) (by simp [hx]; omega))
        (DeBruijnVertex.mk (x ++ [τ]) (by simp [hx]; omega))) :
    S = prefMax n k hn hk := by
  rcases S with _ | ⟨s₀, rest⟩
  · simp at hhead
  · simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hlenS : (prefMaxStart n k hn hk :: rest).length = k ^ n := hDB.length_eq
    have hlenRest : rest.length = k ^ n - 1 := by simp only [List.length_cons] at hlenS; omega
    have hprefMax : ∀ (u : DeBruijnVertex (Fin k) n) (τ₁ τ₂ : Fin k), τ₁ < τ₂ →
        listLt (prefMaxStart n k hn hk :: rest)
          (snocDropVertex hn u τ₂) (snocDropVertex hn u τ₁) := by
      intro u τ₁ τ₂ hlt
      have hdiff : ∃ d : ℕ, τ₂.1 = τ₁.1 + (d + 1) := ⟨τ₂.1 - τ₁.1 - 1, by omega⟩
      rcases hdiff with ⟨d, hd⟩
      induction d generalizing τ₁ τ₂ with
      | zero =>
        have hτ₁ : τ₁.1 + 1 < k := by omega
        have hτ₂ : (⟨τ₁.1 + 1, hτ₁⟩ : Fin k) = τ₂ :=
          Fin.ext (by change τ₁.1 + 1 = τ₂.1; omega)
        simpa [snocDropVertex, hτ₂] using
          hrule (u.val.drop 1) (by simp [u.length_val]) τ₁ hτ₁
      | succ d ih =>
        have hτm : τ₁.1 + 1 < k := by omega
        let τm : Fin k := ⟨τ₁.1 + 1, hτm⟩
        have hlt_m : τm < τ₂ := by
          rw [Fin.lt_def]
          change τ₁.1 + 1 < τ₂.1
          omega
        have hdiff_m : τ₂.1 = τm.1 + (d + 1) := by
          change τ₂.1 = (τ₁.1 + 1) + (d + 1)
          omega
        have h1 : listLt (prefMaxStart n k hn hk :: rest)
            (snocDropVertex hn u τ₂) (snocDropVertex hn u τm) :=
          ih τm τ₂ hlt_m hdiff_m
        have h2 : listLt (prefMaxStart n k hn hk :: rest)
            (snocDropVertex hn u τm) (snocDropVertex hn u τ₁) := by
          simpa [snocDropVertex, τm] using
            hrule (u.val.drop 1) (by simp [u.length_val]) τ₁ hτm
        exact h1.trans hDB.1 h2
    exact (greedyLoop_prefMax_eq_of_chain hn (prefMaxStart n k hn hk :: rest)
      hDB.1 hDB.2.1 hDB.2.2.1 hprefMax (k ^ n - 1) [prefMaxStart n k hn hk] rest
      (prefMaxStart n k hn hk) hlenRest rfl rfl).symm

/-- Uniqueness of `rev_Pmax(n, k)`: any `(n, k)`-De Bruijn sequence starting with `0^n` in which
`τ w` precedes `(τ + 1) w` for all `w` and `τ < k - 1` equals `revPrefMax n k hn hk`. -/
theorem eq_revPrefMax_of_isDeBruijnSeq {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {L : List (DeBruijnVertex (Fin k) n)} (hDB : IsDeBruijnSeq n k L)
    (hhead : L.head? = some (DeBruijnVertex.mk (List.replicate n ⟨0, hk⟩) List.length_replicate))
    (hrule : ∀ (w : List (Fin k)) (hw : w.length = n - 1) (τ : Fin k) (hτ : τ.1 + 1 < k),
      listLt L
        (DeBruijnVertex.mk (τ :: w) (by simp [hw]; omega))
        (DeBruijnVertex.mk (⟨τ.1 + 1, hτ⟩ :: w) (by simp [hw]; omega))) :
    L = revPrefMax n k hn hk := by
  let S := (L.map revVertex).reverse
  have hS_DB : IsDeBruijnSeq n k S := hDB.rev_map_revVertex
  have hneL : L ≠ [] := by
    intro h0
    simp [h0] at hhead
  let z0 : DeBruijnVertex (Fin k) n :=
    DeBruijnVertex.mk (List.replicate n ⟨0, hk⟩) List.length_replicate
  have hlastL : L.getLast hneL =
      DeBruijnVertex.mk (⟨k - 1, by omega⟩ :: List.replicate (n - 1) ⟨0, hk⟩)
        (by simp; omega) := by
    have hadj := hDB.2.2.2 hneL
    have hheadL : L.head hneL = z0 := by
      cases L with
      | nil => contradiction
      | cons hd tl => simpa using hhead
    rw [hheadL] at hadj
    rcases hadj with ⟨x, a, b, hlast, hzero⟩
    have hx : x = List.replicate (n - 1) ⟨0, hk⟩ := by
      have h1 := congrArg (List.take (n - 1)) hzero
      simp only [z0, DeBruijnVertex.val_mk] at h1
      have hxlen : x.length = n - 1 := by
        have := congrArg List.length hzero
        simp only [z0, DeBruijnVertex.val_mk, List.length_replicate, List.length_append,
          List.length_singleton] at this
        omega
      rw [List.take_left' hxlen, List.take_replicate, Nat.min_eq_left (Nat.sub_le n 1)] at h1
      exact h1.symm
    subst hx
    have ha_max : a = ⟨k - 1, by omega⟩ := by
      by_contra hne_a
      have ha_ne : a.1 ≠ k - 1 := fun h ↦ hne_a (Fin.ext h)
      have ha_lt : a.1 + 1 < k := by omega
      let u : DeBruijnVertex (Fin k) n :=
        DeBruijnVertex.mk (⟨a.1 + 1, ha_lt⟩ :: List.replicate (n - 1) ⟨0, hk⟩)
          (by simp; omega)
      have hlt : listLt L (L.getLast hneL) u := by
        obtain ⟨i, j, hi, hj, h1, h2, hij⟩ :=
          hrule (List.replicate (n - 1) ⟨0, hk⟩) List.length_replicate a ha_lt
        exact ⟨i, j, hi, hj, h1.trans (DeBruijnVertex.ext hlast).symm, h2, hij⟩
      rcases hlt with ⟨i, j, hi, hj, hi_eq, _, hij⟩
      have hlen_pos : 0 < L.length := List.length_pos_of_ne_nil hneL
      have hi_last : i = L.length - 1 := by
        rw [List.getLast_eq_getElem] at hi_eq
        exact (List.Nodup.getElem_inj_iff hDB.1).mp hi_eq
      omega
    ext1
    rw [hlast, ha_max]
    rfl
  have hS_head : S.head? = some (prefMaxStart n k hn hk) := by
    rw [List.head?_reverse, List.getLast?_map, List.getLast?_eq_some_getLast hneL,
      Option.map_some, hlastL]
    congr 1
    ext1
    simp [prefMaxStart]
  have hS_rule : ∀ (x : List (Fin k)) (hx : x.length = n - 1) (τ : Fin k) (hτ : τ.1 + 1 < k),
      listLt S
        (DeBruijnVertex.mk (x ++ [⟨τ.1 + 1, hτ⟩]) (by simp [hx]; omega))
        (DeBruijnVertex.mk (x ++ [τ]) (by simp [hx]; omega)) := by
    intro x hx τ hτ
    have hltL : listLt L
        (revVertex (DeBruijnVertex.mk (x ++ [τ]) (by simp [hx]; omega)))
        (revVertex (DeBruijnVertex.mk (x ++ [⟨τ.1 + 1, hτ⟩]) (by simp [hx]; omega))) := by
      simpa [revVertex] using hrule x.reverse (by simp [hx]) τ hτ
    rw [← listLt_map_iff revVertex_injective, ← listLt_reverse_iff] at hltL
    simpa [S, revVertex_revVertex] using hltL
  have hS_eq : S = prefMax n k hn hk :=
    eq_prefMax_of_isDeBruijnSeq hn hk hS_DB hS_head hS_rule
  have hL_eq : L = (S.reverse).map revVertex := by
    simp [S, List.reverse_reverse, List.map_map, Function.comp_def]
  rw [hL_eq, hS_eq, revPrefMax]

end GreedyPreferMax

/-! ### Concrete Verification of Examples 1 and 2 -/

section ExamplesPre

/-- Helper constructor for length-3 words over `Fin 3`. -/
def mkWord3 (a b c : Fin 3) : DeBruijnVertex (Fin 3) 3 :=
  DeBruijnVertex.mk [a, b, c] rfl

/-- Explicit 27-word evaluation of the prefer-max De Bruijn sequence `Pmax(3, 3)`. -/
theorem exmpPrefMax_3_3 :
    prefMax 3 3 (by decide) (by decide) =
      [ mkWord3 0 0 2, mkWord3 0 2 2, mkWord3 2 2 2, mkWord3 2 2 1, mkWord3 2 1 2,
        mkWord3 1 2 2, mkWord3 2 2 0, mkWord3 2 0 2, mkWord3 0 2 1, mkWord3 2 1 1,
        mkWord3 1 1 2, mkWord3 1 2 1, mkWord3 2 1 0, mkWord3 1 0 2, mkWord3 0 2 0,
        mkWord3 2 0 1, mkWord3 0 1 2, mkWord3 1 2 0, mkWord3 2 0 0, mkWord3 0 0 1,
        mkWord3 0 1 1, mkWord3 1 1 1, mkWord3 1 1 0, mkWord3 1 0 1, mkWord3 0 1 0,
        mkWord3 1 0 0, mkWord3 0 0 0 ] := by
  decide

/-- Explicit 27-word evaluation of the prefer-min De Bruijn sequence `Pmin(3, 3)`. -/
theorem exmpPrefMin_3_3 :
    prefMin 3 3 (by decide) (by decide) =
      [ mkWord3 2 2 0, mkWord3 2 0 0, mkWord3 0 0 0, mkWord3 0 0 1, mkWord3 0 1 0,
        mkWord3 1 0 0, mkWord3 0 0 2, mkWord3 0 2 0, mkWord3 2 0 1, mkWord3 0 1 1,
        mkWord3 1 1 0, mkWord3 1 0 1, mkWord3 0 1 2, mkWord3 1 2 0, mkWord3 2 0 2,
        mkWord3 0 2 1, mkWord3 2 1 0, mkWord3 1 0 2, mkWord3 0 2 2, mkWord3 2 2 1,
        mkWord3 2 1 1, mkWord3 1 1 1, mkWord3 1 1 2, mkWord3 1 2 1, mkWord3 2 1 2,
        mkWord3 1 2 2, mkWord3 2 2 2 ] := by
  decide

/-- Explicit 27-word evaluation of the reversed prefer-max De Bruijn sequence `rev_Pmax(3, 3)`. -/
theorem exmpRevPrefMax_3_3 :
    revPrefMax 3 3 (by decide) (by decide) =
      [ mkWord3 0 0 0, mkWord3 0 0 1, mkWord3 0 1 0, mkWord3 1 0 1, mkWord3 0 1 1,
        mkWord3 1 1 1, mkWord3 1 1 0, mkWord3 1 0 0, mkWord3 0 0 2, mkWord3 0 2 1,
        mkWord3 2 1 0, mkWord3 1 0 2, mkWord3 0 2 0, mkWord3 2 0 1, mkWord3 0 1 2,
        mkWord3 1 2 1, mkWord3 2 1 1, mkWord3 1 1 2, mkWord3 1 2 0, mkWord3 2 0 2,
        mkWord3 0 2 2, mkWord3 2 2 1, mkWord3 2 1 2, mkWord3 1 2 2, mkWord3 2 2 2,
        mkWord3 2 2 0, mkWord3 2 0 0 ] := by
  decide

/-- Explicit 27-word evaluation of the reversed prefer-min De Bruijn sequence `rev_Pmin(3, 3)`. -/
theorem exmpRevPrefMin_3_3 :
    revPrefMin 3 3 (by decide) (by decide) =
      [ mkWord3 2 2 2, mkWord3 2 2 1, mkWord3 2 1 2, mkWord3 1 2 1, mkWord3 2 1 1,
        mkWord3 1 1 1, mkWord3 1 1 2, mkWord3 1 2 2, mkWord3 2 2 0, mkWord3 2 0 1,
        mkWord3 0 1 2, mkWord3 1 2 0, mkWord3 2 0 2, mkWord3 0 2 1, mkWord3 2 1 0,
        mkWord3 1 0 1, mkWord3 0 1 1, mkWord3 1 1 0, mkWord3 1 0 2, mkWord3 0 2 0,
        mkWord3 2 0 0, mkWord3 0 0 1, mkWord3 0 1 0, mkWord3 1 0 0, mkWord3 0 0 0,
        mkWord3 0 0 2, mkWord3 0 2 2 ] := by
  decide

end ExamplesPre

end Papers.arxiv_2104_02999

