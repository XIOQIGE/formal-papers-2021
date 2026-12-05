module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Sinnl,
   "An iterative exact algorithm for the weighted fair sequences problem",
   arXiv:2108.03024 (v1), https://arxiv.org/abs/2108.03024.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Sort

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Weighted Fair Sequences: Circular Distance, Occurrences, and Gap Bounds

This module formalizes the foundational circular distance function, rotational and
alphabet-relabeling symmetries, ordered symbol occurrence lists, circular predecessor and
successor maps, and the ceiling circular gap lower bound with Beatty even-distribution
tightness from Markus Sinnl, *"An iterative exact algorithm for the weighted fair sequences
problem"*, `arXiv:2108.03024v1` (`wfs-techreport.tex`).

## Main declarations

- **Circular distance and rotational symmetry**:
  `Papers.arxiv_2108_03024.circDist`, `Papers.arxiv_2108_03024.cyclicShiftEquiv`,
  `Papers.arxiv_2108_03024.circDist_cyclicShiftEquiv`.
- **Symbol occurrences, consecutive gaps, and circular predecessor/successor**:
  `Papers.arxiv_2108_03024.occFinset`, `Papers.arxiv_2108_03024.occCount`,
  `Papers.arxiv_2108_03024.occPositions`, `Papers.arxiv_2108_03024.symbolConsecDists`,
  `Papers.arxiv_2108_03024.maxSymbolDist`, `Papers.arxiv_2108_03024.circPred`,
  `Papers.arxiv_2108_03024.circSucc`,
  `Papers.arxiv_2108_03024.maxSymbolDist_eq_sup_circPred`,
  `Papers.arxiv_2108_03024.maxSymbolDist_eq_sup_circSucc`.
- **Ceiling gap bound and Beatty even-distribution tightness**:
  `Papers.arxiv_2108_03024.len_le_occCount_mul_maxSymbolDist`,
  `Papers.arxiv_2108_03024.ceil_div_le_maxSymbolDist`,
  `Papers.arxiv_2108_03024.exists_seq_maxSymbolDist_eq_ceil_div`.

## Source correspondence

Anchored to `wfs-techreport.tex`:

- Circular sequence positions and consecutive circular gaps (`wfs-techreport.tex`, line 103):
  `occPositions`, `symbolConsecDists`, `maxSymbolDist`.
- Circular distance `dist(t, t')` (`wfs-techreport.tex`, line 183): `circDist`.
- Minimum maximal circular gap of `k` occurrences (`` proof, line 247):
  `ceil_div_le_maxSymbolDist`, `exists_seq_maxSymbolDist_eq_ceil_div`.
- Rotational symmetry of circular distances (`wfs-techreport.tex`, line 272):
  `cyclicShiftEquiv`, `circDist_cyclicShiftEquiv`, `maxSymbolDist_comp_cyclicShiftEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_03024

/-! ### 1. Circular Distance and Rotational Symmetry -/

section CircularDistance

/-- Circular backward distance from position `t'` to position `t` in a circular sequence of
length `T'`, equal to `t - t'` when `t' < t` and `T' + t - t'` when `t ≤ t'`. Note that for
`t = t'`, this equals the full cycle length `T'`. -/
def circDist {T' : ℕ} (t t' : Fin T') : ℕ :=
  if t'.val < t.val then t.val - t'.val else T' + t.val - t'.val

lemma circDist_def {T' : ℕ} (t t' : Fin T') :
    circDist t t' = if t'.val < t.val then t.val - t'.val else T' + t.val - t'.val := rfl

@[simp, grind =] lemma circDist_of_lt {T' : ℕ} {t t' : Fin T'} (h : t'.val < t.val) :
    circDist t t' = t.val - t'.val := by simp [circDist_def, h]

@[grind =] lemma circDist_of_le {T' : ℕ} {t t' : Fin T'} (h : t.val ≤ t'.val) :
    circDist t t' = T' + t.val - t'.val := by simp [circDist_def, Nat.not_lt.mpr h]

@[simp, grind =] lemma circDist_self {T' : ℕ} (t : Fin T') : circDist t t = T' := by
  rw [circDist_of_le (le_refl _)]; omega

/-- Every circular distance on `Fin T'` is at least `1`. -/
theorem one_le_circDist {T' : ℕ} (t t' : Fin T') : 1 ≤ circDist t t' := by
  rw [circDist_def]; split_ifs <;> omega

/-- Every circular distance on `Fin T'` is at most the cycle length `T'`. -/
theorem circDist_le {T' : ℕ} (t t' : Fin T') : circDist t t' ≤ T' := by
  rw [circDist_def]; split_ifs <;> omega

@[simp] lemma circDist_eq_len_iff {T' : ℕ} {t t' : Fin T'} : circDist t t' = T' ↔ t = t' := by
  rw [circDist_def, Fin.ext_iff]; split_ifs <;> omega

/-- Opposite circular distances between distinct positions sum to the cycle length `T'`. -/
theorem circDist_add_circDist_of_ne {T' : ℕ} {t t' : Fin T'} (h : t ≠ t') :
    circDist t t' + circDist t' t = T' := by
  have hval : t.val ≠ t'.val := fun heq ↦ h (Fin.ext heq)
  rw [circDist_def, circDist_def]; split_ifs <;> omega

/-- From any fixed position `t`, the backward circular distance `circDist t` is injective. -/
theorem circDist_injective_right {T' : ℕ} (t : Fin T') : Function.Injective (circDist t) := by
  intro q₁ q₂ hq
  ext
  simp only [circDist_def] at hq
  split_ifs at hq <;> omega

/-- Cyclic shift equivalence `t ↦ (t + k) mod T'` on `Fin T'`. -/
def cyclicShiftEquiv (T' k : ℕ) : Fin T' ≃ Fin T' where
  toFun t := ⟨(t.val + k) % T', Nat.mod_lt _ t.pos⟩
  invFun u := ⟨(u.val + (T' - k % T')) % T', Nat.mod_lt _ u.pos⟩
  left_inv t := by
    ext; dsimp only
    have hk : k % T' < T' := Nat.mod_lt _ t.pos
    have hdiv := Nat.div_add_mod k T'
    have hsum : t.val + k + (T' - k % T') = (t.val + T') + T' * (k / T') := by omega
    rw [Nat.mod_add_mod, hsum, Nat.add_mul_mod_self_left, Nat.add_mod_right,
      Nat.mod_eq_of_lt t.isLt]
  right_inv u := by
    ext; dsimp only
    have hk : k % T' < T' := Nat.mod_lt _ u.pos
    have hdiv := Nat.div_add_mod k T'
    have hsum : u.val + (T' - k % T') + k = (u.val + T') + T' * (k / T') := by omega
    rw [Nat.mod_add_mod, hsum, Nat.add_mul_mod_self_left, Nat.add_mod_right,
      Nat.mod_eq_of_lt u.isLt]

lemma cyclicShiftEquiv_apply (T' k : ℕ) (t : Fin T') :
    cyclicShiftEquiv T' k t = ⟨(t.val + k) % T', Nat.mod_lt _ t.pos⟩ := rfl

lemma cyclicShiftEquiv_symm_apply (T' k : ℕ) (u : Fin T') :
    (cyclicShiftEquiv T' k).symm u = ⟨(u.val + (T' - k % T')) % T', Nat.mod_lt _ u.pos⟩ := rfl

@[simp] lemma val_cyclicShiftEquiv (T' k : ℕ) (t : Fin T') :
    (cyclicShiftEquiv T' k t).val = (t.val + k) % T' := rfl

@[simp] lemma val_cyclicShiftEquiv_symm (T' k : ℕ) (u : Fin T') :
    ((cyclicShiftEquiv T' k).symm u).val = (u.val + (T' - k % T')) % T' := rfl

@[simp] lemma cyclicShiftEquiv_zero (T' : ℕ) : cyclicShiftEquiv T' 0 = Equiv.refl (Fin T') := by
  ext t; simp [Nat.mod_eq_of_lt t.isLt]

private lemma add_mod_eq_ite {T' a k : ℕ} (ha : a < T') :
    (a + k) % T' = if a + k % T' < T' then a + k % T' else a + k % T' - T' := by
  have hk : k % T' < T' := Nat.mod_lt _ (Nat.zero_lt_of_lt ha)
  have hmod : (a + k) % T' = (a + k % T') % T' := by
    conv_lhs => rw [← Nat.mod_add_div k T']
    rw [← Nat.add_assoc, Nat.add_mul_mod_self_left]
  rw [hmod]
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · have hsub : a + k % T' - T' < T' := by omega
    have heq : a + k % T' = (a + k % T' - T') + T' := by omega
    conv_lhs => rw [heq]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]

/-- Circular distance is invariant under cyclic shifts of the sequence positions. -/
@[simp]
theorem circDist_cyclicShiftEquiv {T' : ℕ} (k : ℕ) (t t' : Fin T') :
    circDist (cyclicShiftEquiv T' k t) (cyclicShiftEquiv T' k t') = circDist t t' := by
  have ht := add_mod_eq_ite (k := k) t.isLt
  have ht' := add_mod_eq_ite (k := k) t'.isLt
  have hk : k % T' < T' := Nat.mod_lt _ t.pos
  simp only [circDist_def, cyclicShiftEquiv_apply, ht, ht']
  split_ifs <;> omega

end CircularDistance

/-! ### 2. Symbol Occurrences, Consecutive Circular Gaps, and Predecessor/Successor -/

section SymbolOccurrences

/-- Finset of positions in `S : Fin T' → α` at which symbol `a` occurs. -/
noncomputable def occFinset {T' : ℕ} {α : Type*} (S : Fin T' → α) (a : α) : Finset (Fin T') :=
  @Finset.filter (Fin T') (fun t ↦ S t = a) (Classical.decPred _) Finset.univ

lemma occFinset_def {T' : ℕ} {α : Type*} (S : Fin T' → α) (a : α) :
    occFinset S a =
      @Finset.filter (Fin T') (fun t ↦ S t = a) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
lemma mem_occFinset_iff {T' : ℕ} {α : Type*} {S : Fin T' → α} {a : α} {t : Fin T'} :
    t ∈ occFinset S a ↔ S t = a := by simp [occFinset_def]

@[simp]
lemma occFinset_comp_equiv {T' : ℕ} {α β : Type*} (e : α ≃ β) (S : Fin T' → α) (a : α) :
    occFinset (e ∘ S) (e a) = occFinset S a := by ext t; simp

lemma occFinset_comp_cyclicShiftEquiv {T' : ℕ} {α : Type*} (k : ℕ) (S : Fin T' → α) (a : α) :
    occFinset (S ∘ cyclicShiftEquiv T' k) a =
      (occFinset S a).map (cyclicShiftEquiv T' k).symm.toEmbedding := by
  ext t
  simp only [mem_occFinset_iff, Function.comp_apply, Finset.mem_map_equiv, Equiv.symm_symm]

/-- Number of occurrences of symbol `a` in sequence `S : Fin T' → α`. -/
noncomputable def occCount {T' : ℕ} {α : Type*} (S : Fin T' → α) (a : α) : ℕ :=
  (occFinset S a).card

lemma occCount_def {T' : ℕ} {α : Type*} (S : Fin T' → α) (a : α) :
    occCount S a = (occFinset S a).card := rfl

/-- `occCount S a` is positive if and only if `a` appears at some position in `S`. -/
theorem occCount_pos_iff {T' : ℕ} {α : Type*} {S : Fin T' → α} {a : α} :
    0 < occCount S a ↔ ∃ t, S t = a := by
  simp [occCount_def, Finset.card_pos, Finset.Nonempty]

/-- `occCount S a` is zero if and only if `a` appears nowhere in `S`. -/
theorem occCount_eq_zero_iff {T' : ℕ} {α : Type*} {S : Fin T' → α} {a : α} :
    occCount S a = 0 ↔ ∀ t, S t ≠ a := by
  simp [occCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]

/-- The occurrence counts of all symbols in a sequence of length `T'` sum to `T'`. -/
theorem sum_occCount {T' : ℕ} {α : Type*} [Fintype α] (S : Fin T' → α) :
    ∑ a, occCount S a = T' := by
  classical
  have hcard : (Finset.univ : Finset (Fin T')).card =
      ∑ a ∈ (Finset.univ : Finset α),
        ((Finset.univ : Finset (Fin T')).filter (fun t ↦ S t = a)).card :=
    Finset.card_eq_sum_card_fiberwise (fun t _ ↦ Finset.mem_univ (S t))
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  refine Eq.trans ?_ hcard.symm
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [occCount_def]; congr

/-- Symbol occurrence counts are invariant under cyclic shifts of the sequence. -/
@[simp]
theorem occCount_comp_cyclicShiftEquiv {T' : ℕ} {α : Type*} (k : ℕ) (S : Fin T' → α) (a : α) :
    occCount (S ∘ cyclicShiftEquiv T' k) a = occCount S a := by
  rw [occCount_def, occFinset_comp_cyclicShiftEquiv, Finset.card_map, ← occCount_def]

/-- Symbol occurrence counts are invariant under bijective relabelings of the alphabet. -/
@[simp]
theorem occCount_comp_equiv {T' : ℕ} {α β : Type*} (e : α ≃ β) (S : Fin T' → α) (a : α) :
    occCount (e ∘ S) (e a) = occCount S a := by
  rw [occCount_def, occFinset_comp_equiv, ← occCount_def]

@[simp]
lemma occCount_comp_cast {T₁ T₂ : ℕ} {α : Type*} (h : T₁ = T₂) (S : Fin T₂ → α) (a : α) :
    occCount (S ∘ Fin.cast h) a = occCount S a := by subst h; rfl

/-- Increasing list of positions in `Fin T'` where symbol `a` occurs in `S`. -/
noncomputable def occPositions {T' : ℕ} {α : Type*} (S : Fin T' → α) (a : α) : List (Fin T') :=
  (occFinset S a).sort (· ≤ ·)

lemma occPositions_def {T' : ℕ} {α : Type*} (S : Fin T' → α) (a : α) :
    occPositions S a = (occFinset S a).sort (· ≤ ·) := rfl

@[simp]
lemma length_occPositions {T' : ℕ} {α : Type*} (S : Fin T' → α) (a : α) :
    (occPositions S a).length = occCount S a := by
  rw [occPositions_def, occCount_def, Finset.length_sort]

@[simp]
lemma mem_occPositions_iff {T' : ℕ} {α : Type*} {S : Fin T' → α} {a : α} {t : Fin T'} :
    t ∈ occPositions S a ↔ S t = a := by
  rw [occPositions_def, Finset.mem_sort, mem_occFinset_iff]

/-- The occurrence position list `occPositions S a` is strictly increasing. -/
theorem pairwise_lt_occPositions {T' : ℕ} {α : Type*} (S : Fin T' → α) (a : α) :
    (occPositions S a).Pairwise (· < ·) :=
  ((occFinset S a).sortedLT_sort).pairwise

/-- List of consecutive circular distances between successive occurrences of symbol `a` in `S`,
including the wrap-around distance `T' + p₁ - pₖ` from the last occurrence `pₖ` back to the
first occurrence `p₁` (empty if `a` does not occur in `S`). -/
noncomputable def symbolConsecDists {T' : ℕ} {α : Type*} (S : Fin T' → α) (a : α) : List ℕ :=
  match occPositions S a with
  | [] => []
  | p₁ :: rest =>
      List.zipWith (fun p q : Fin T' ↦ q.val - p.val) (p₁ :: rest) rest ++
        [T' + p₁.val - ((p₁ :: rest).getLast (List.cons_ne_nil _ _)).val]

lemma symbolConsecDists_def {T' : ℕ} {α : Type*} (S : Fin T' → α) (a : α) :
    symbolConsecDists S a =
      match occPositions S a with
      | [] => []
      | p₁ :: rest =>
          List.zipWith (fun p q : Fin T' ↦ q.val - p.val) (p₁ :: rest) rest ++
            [T' + p₁.val - ((p₁ :: rest).getLast (List.cons_ne_nil _ _)).val] := rfl

/-- The number of consecutive circular gaps for symbol `a` equals `occCount S a`. -/
@[simp]
theorem length_symbolConsecDists {T' : ℕ} {α : Type*} (S : Fin T' → α) (a : α) :
    (symbolConsecDists S a).length = occCount S a := by
  rw [← length_occPositions S a, symbolConsecDists_def]
  cases occPositions S a with
  | nil => rfl
  | cons p₁ rest => simp

private lemma val_le_getLast_of_pairwise {T' : ℕ} (p₁ : Fin T') (rest : List (Fin T'))
    (hp : (p₁ :: rest).Pairwise (· < ·)) :
    p₁.val ≤ ((p₁ :: rest).getLast (List.cons_ne_nil _ _)).val := by
  have hmem : (p₁ :: rest).getLast (List.cons_ne_nil _ _) ∈ p₁ :: rest := List.getLast_mem _
  rcases List.mem_cons.mp hmem with heq | hmem'
  · exact Nat.le_of_eq (congrArg Fin.val heq.symm)
  · exact Nat.le_of_lt ((List.pairwise_cons.mp hp).1 _ hmem')

private lemma sum_zipWith_sub_eq_last_sub {T' : ℕ} (p₁ : Fin T') (rest : List (Fin T'))
    (hp : (p₁ :: rest).Pairwise (· < ·)) :
    (List.zipWith (fun p q : Fin T' ↦ q.val - p.val) (p₁ :: rest) rest).sum =
      ((p₁ :: rest).getLast (List.cons_ne_nil _ _)).val - p₁.val := by
  induction rest generalizing p₁ with
  | nil => simp
  | cons p₂ rest' ih =>
    rw [List.pairwise_cons] at hp
    have hp₁₂ : p₁.val < p₂.val := hp.1 p₂ List.mem_cons_self
    have hp₂_last := val_le_getLast_of_pairwise p₂ rest' hp.2
    simp only [List.zipWith_cons_cons, List.sum_cons, ih p₂ hp.2, List.getLast_cons_cons]
    omega

/-- Whenever `a` occurs at least once in `S`, its consecutive circular distances sum to `T'`. -/
theorem sum_symbolConsecDists {T' : ℕ} {α : Type*} {S : Fin T' → α} {a : α}
    (h : 0 < occCount S a) : (symbolConsecDists S a).sum = T' := by
  rw [← length_occPositions S a] at h
  have hp := pairwise_lt_occPositions S a
  rw [symbolConsecDists_def]
  revert h hp
  cases occPositions S a with
  | nil => simp
  | cons p₁ rest =>
    intro _ hp
    have hsum := sum_zipWith_sub_eq_last_sub p₁ rest hp
    have hp₁_last := val_le_getLast_of_pairwise p₁ rest hp
    have hlast_lt := ((p₁ :: rest).getLast (List.cons_ne_nil _ _)).isLt
    simp only [List.sum_append, List.sum_cons, List.sum_nil, hsum]
    omega

private lemma pos_of_mem_zipWith_sub {T' : ℕ} {p₁ : Fin T'} {rest : List (Fin T')}
    (hp : (p₁ :: rest).Pairwise (· < ·)) {d : ℕ}
    (hd : d ∈ List.zipWith (fun p q : Fin T' ↦ q.val - p.val) (p₁ :: rest) rest) :
    0 < d := by
  induction rest generalizing p₁ with
  | nil => simp at hd
  | cons p₂ rest' ih =>
    rw [List.pairwise_cons] at hp
    simp only [List.zipWith_cons_cons, List.mem_cons] at hd
    rcases hd with rfl | hd'
    · have hp₁₂ : p₁.val < p₂.val := hp.1 p₂ List.mem_cons_self
      omega
    · exact ih hp.2 hd'

/-- Every entry in `symbolConsecDists S a` is strictly positive. -/
theorem pos_of_mem_symbolConsecDists {T' : ℕ} {α : Type*} {S : Fin T' → α} {a : α} {d : ℕ}
    (hd : d ∈ symbolConsecDists S a) : 0 < d := by
  have hp := pairwise_lt_occPositions S a
  rw [symbolConsecDists_def] at hd
  revert hd hp
  cases occPositions S a with
  | nil => simp
  | cons p₁ rest =>
    intro hd hp
    simp only [List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | rfl
    · exact pos_of_mem_zipWith_sub hp hd
    · have hlast_lt := ((p₁ :: rest).getLast (List.cons_ne_nil _ _)).isLt
      omega

/-- Maximum consecutive circular distance `D_i` between successive occurrences of symbol `a`
in `S` (`0` when `a` does not occur in `S`). -/
noncomputable def maxSymbolDist {T' : ℕ} {α : Type*} (S : Fin T' → α) (a : α) : ℕ :=
  (symbolConsecDists S a).foldr max 0

lemma maxSymbolDist_def {T' : ℕ} {α : Type*} (S : Fin T' → α) (a : α) :
    maxSymbolDist S a = (symbolConsecDists S a).foldr max 0 := rfl

private lemma le_foldr_max_of_mem {l : List ℕ} {d : ℕ} (hd : d ∈ l) : d ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hd
  | cons x xs ih =>
    rcases List.mem_cons.mp hd with rfl | hxs
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hxs) (Nat.le_max_right _ _)

private lemma foldr_max_le_iff {l : List ℕ} {M : ℕ} :
    l.foldr max 0 ≤ M ↔ ∀ d ∈ l, d ≤ M := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, Nat.max_le, ih, List.mem_cons, forall_eq_or_imp]

private lemma le_list_sum_of_mem {l : List ℕ} {d : ℕ} (hd : d ∈ l) : d ≤ l.sum := by
  induction l with
  | nil => simp at hd
  | cons x xs ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp hd with rfl | hxs
    · omega
    · have hxs_le := ih hxs; omega

/-- Every consecutive circular gap of `a` in `S` is at most `maxSymbolDist S a`. -/
theorem le_maxSymbolDist_of_mem {T' : ℕ} {α : Type*} {S : Fin T' → α} {a : α} {d : ℕ}
    (hd : d ∈ symbolConsecDists S a) : d ≤ maxSymbolDist S a :=
  le_foldr_max_of_mem hd

/-- `maxSymbolDist S a = 0` if and only if symbol `a` has zero occurrences in `S`. -/
@[simp]
theorem maxSymbolDist_eq_zero_iff {T' : ℕ} {α : Type*} {S : Fin T' → α} {a : α} :
    maxSymbolDist S a = 0 ↔ occCount S a = 0 := by
  constructor
  · intro hmax
    by_contra hne
    have hpos : 0 < (symbolConsecDists S a).length := by
      rw [length_symbolConsecDists]; exact Nat.pos_of_ne_zero hne
    obtain ⟨d, hd⟩ := List.exists_mem_of_length_pos hpos
    have hd_pos := pos_of_mem_symbolConsecDists hd
    have hd_le := le_maxSymbolDist_of_mem hd
    omega
  · intro hzero
    have hlen : (symbolConsecDists S a).length = 0 := by rw [length_symbolConsecDists, hzero]
    rw [maxSymbolDist_def, List.eq_nil_of_length_eq_zero hlen]; rfl

/-- If `a` occurs in `S`, then `1 ≤ maxSymbolDist S a`. -/
theorem one_le_maxSymbolDist_of_pos {T' : ℕ} {α : Type*} {S : Fin T' → α} {a : α}
    (h : 0 < occCount S a) : 1 ≤ maxSymbolDist S a := by
  have hne : maxSymbolDist S a ≠ 0 := by rw [ne_eq, maxSymbolDist_eq_zero_iff]; omega
  omega

/-- `maxSymbolDist S a` never exceeds the sequence length `T'`. -/
theorem maxSymbolDist_le_len {T' : ℕ} {α : Type*} (S : Fin T' → α) (a : α) :
    maxSymbolDist S a ≤ T' := by
  by_cases h : occCount S a = 0
  · rw [maxSymbolDist_eq_zero_iff.mpr h]; exact Nat.zero_le _
  · rw [maxSymbolDist_def, foldr_max_le_iff]
    intro d hd
    exact sum_symbolConsecDists (Nat.pos_of_ne_zero h) ▸ le_list_sum_of_mem hd

/-- Circular predecessor of position `t` among occurrences of `S t` in `S`: the largest
position `< t` carrying `S t` if one exists, and otherwise the largest occurrence of `S t`
overall. -/
noncomputable def circPred {T' : ℕ} {α : Type*} (S : Fin T' → α) (t : Fin T') : Fin T' :=
  if h : ((occFinset S (S t)).filter (· < t)).Nonempty then
    ((occFinset S (S t)).filter (· < t)).max' h
  else
    (occFinset S (S t)).max' ⟨t, by simp⟩

lemma circPred_def {T' : ℕ} {α : Type*} (S : Fin T' → α) (t : Fin T') :
    circPred S t =
      if h : ((occFinset S (S t)).filter (· < t)).Nonempty then
        ((occFinset S (S t)).filter (· < t)).max' h
      else (occFinset S (S t)).max' ⟨t, by simp⟩ := rfl

/-- Circular successor of position `t` among occurrences of `S t` in `S`: the smallest
position `> t` carrying `S t` if one exists, and otherwise the smallest occurrence of `S t`
overall. -/
noncomputable def circSucc {T' : ℕ} {α : Type*} (S : Fin T' → α) (t : Fin T') : Fin T' :=
  if h : ((occFinset S (S t)).filter (t < ·)).Nonempty then
    ((occFinset S (S t)).filter (t < ·)).min' h
  else (occFinset S (S t)).min' ⟨t, by simp⟩

lemma circSucc_def {T' : ℕ} {α : Type*} (S : Fin T' → α) (t : Fin T') :
    circSucc S t =
      if h : ((occFinset S (S t)).filter (t < ·)).Nonempty then
        ((occFinset S (S t)).filter (t < ·)).min' h
      else (occFinset S (S t)).min' ⟨t, by simp⟩ := rfl

private lemma circPred_eq_of_nonempty {T' : ℕ} {α : Type*} {S : Fin T' → α} {t : Fin T'}
    {a : α} (ht : S t = a) (h : ((occFinset S a).filter (· < t)).Nonempty) :
    circPred S t = ((occFinset S a).filter (· < t)).max' h := by subst ht; simp [circPred, h]

private lemma circPred_eq_of_not_nonempty {T' : ℕ} {α : Type*} {S : Fin T' → α} {t : Fin T'}
    {a : α} (ht : S t = a) (h : ¬ ((occFinset S a).filter (· < t)).Nonempty) :
    circPred S t = (occFinset S a).max' ⟨t, by simp [ht]⟩ := by subst ht; simp [circPred, h]

private lemma circSucc_eq_of_nonempty {T' : ℕ} {α : Type*} {S : Fin T' → α} {t : Fin T'}
    {a : α} (ht : S t = a) (h : ((occFinset S a).filter (t < ·)).Nonempty) :
    circSucc S t = ((occFinset S a).filter (t < ·)).min' h := by subst ht; simp [circSucc, h]

private lemma circSucc_eq_of_not_nonempty {T' : ℕ} {α : Type*} {S : Fin T' → α} {t : Fin T'}
    {a : α} (ht : S t = a) (h : ¬ ((occFinset S a).filter (t < ·)).Nonempty) :
    circSucc S t = (occFinset S a).min' ⟨t, by simp [ht]⟩ := by subst ht; simp [circSucc, h]

/-- The circular predecessor of `t` carries the same symbol `S t` as `t`. -/
theorem apply_circPred {T' : ℕ} {α : Type*} (S : Fin T' → α) (t : Fin T') :
    S (circPred S t) = S t := by
  unfold circPred; split_ifs with h
  · exact mem_occFinset_iff.mp (Finset.mem_filter.mp (Finset.max'_mem _ h)).1
  · exact mem_occFinset_iff.mp (Finset.max'_mem (occFinset S (S t)) ⟨t, by simp⟩)

/-- The circular successor of `t` carries the same symbol `S t` as `t`. -/
theorem apply_circSucc {T' : ℕ} {α : Type*} (S : Fin T' → α) (t : Fin T') :
    S (circSucc S t) = S t := by
  unfold circSucc; split_ifs with h
  · exact mem_occFinset_iff.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1
  · exact mem_occFinset_iff.mp (Finset.min'_mem (occFinset S (S t)) ⟨t, by simp⟩)

lemma mem_occFinset_circPred {T' : ℕ} {α : Type*} (S : Fin T' → α) (t : Fin T') (a : α) :
    circPred S t ∈ occFinset S a ↔ t ∈ occFinset S a := by
  simp only [mem_occFinset_iff, apply_circPred]

lemma mem_occFinset_circSucc {T' : ℕ} {α : Type*} (S : Fin T' → α) (t : Fin T') (a : α) :
    circSucc S t ∈ occFinset S a ↔ t ∈ occFinset S a := by
  simp only [mem_occFinset_iff, apply_circSucc]

@[simp]
theorem circSucc_circPred {T' : ℕ} {α : Type*} (S : Fin T' → α) (t : Fin T') :
    circSucc S (circPred S t) = t := by
  have hSp : S (circPred S t) = S t := apply_circPred S t
  set p := circPred S t
  by_cases hlt : ((occFinset S (S t)).filter (· < t)).Nonempty
  · have hp_def : p = ((occFinset S (S t)).filter (· < t)).max' hlt :=
      circPred_eq_of_nonempty rfl hlt
    have hp_mem : p ∈ (occFinset S (S t)).filter (· < t) := by
      rw [hp_def]; exact Finset.max'_mem _ hlt
    have hp_lt_t : p < t := (Finset.mem_filter.mp hp_mem).2
    have ht_in : t ∈ (occFinset S (S t)).filter (p < ·) := by simp [hp_lt_t]
    have hne : ((occFinset S (S t)).filter (p < ·)).Nonempty := ⟨t, ht_in⟩
    rw [circSucc_eq_of_nonempty hSp hne]
    apply le_antisymm (Finset.min'_le _ t ht_in)
    by_contra hnot
    rw [not_le] at hnot
    have hmin_mem := Finset.mem_filter.mp (Finset.min'_mem _ hne)
    have hle_p : ((occFinset S (S t)).filter (p < ·)).min' hne ≤ p := by
      conv_rhs => rw [hp_def]
      exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hmin_mem.1, hnot⟩)
    exact not_lt_of_ge hle_p hmin_mem.2
  · have hp_def : p = (occFinset S (S t)).max' ⟨t, by simp⟩ :=
      circPred_eq_of_not_nonempty rfl hlt
    have hno_gt : ¬ ((occFinset S (S t)).filter (p < ·)).Nonempty := by
      rintro ⟨q, hq⟩
      have hq' := Finset.mem_filter.mp hq
      have hqp : q ≤ p := by rw [hp_def]; exact Finset.le_max' _ q hq'.1
      exact not_lt_of_ge hqp hq'.2
    rw [circSucc_eq_of_not_nonempty hSp hno_gt]
    apply le_antisymm (Finset.min'_le _ t (by simp))
    have hmin_mem := Finset.min'_mem (occFinset S (S t)) ⟨p, by simp [hSp]⟩
    by_contra hnot
    rw [not_le] at hnot
    exact hlt ⟨_, Finset.mem_filter.mpr ⟨hmin_mem, hnot⟩⟩

@[simp]
theorem circPred_circSucc {T' : ℕ} {α : Type*} (S : Fin T' → α) (t : Fin T') :
    circPred S (circSucc S t) = t := by
  have hSs : S (circSucc S t) = S t := apply_circSucc S t
  set s := circSucc S t
  by_cases hgt : ((occFinset S (S t)).filter (t < ·)).Nonempty
  · have hs_def : s = ((occFinset S (S t)).filter (t < ·)).min' hgt :=
      circSucc_eq_of_nonempty rfl hgt
    have hs_mem : s ∈ (occFinset S (S t)).filter (t < ·) := by
      rw [hs_def]; exact Finset.min'_mem _ hgt
    have ht_lt_s : t < s := (Finset.mem_filter.mp hs_mem).2
    have ht_in : t ∈ (occFinset S (S t)).filter (· < s) := by simp [ht_lt_s]
    have hne : ((occFinset S (S t)).filter (· < s)).Nonempty := ⟨t, ht_in⟩
    rw [circPred_eq_of_nonempty hSs hne]
    apply le_antisymm ?_ (Finset.le_max' _ t ht_in)
    by_contra hnot
    rw [not_le] at hnot
    have hmax_mem := Finset.mem_filter.mp (Finset.max'_mem _ hne)
    have hs_le : s ≤ ((occFinset S (S t)).filter (· < s)).max' hne := by
      conv_lhs => rw [hs_def]
      exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hmax_mem.1, hnot⟩)
    exact not_lt_of_ge hs_le hmax_mem.2
  · have hs_def : s = (occFinset S (S t)).min' ⟨t, by simp⟩ :=
      circSucc_eq_of_not_nonempty rfl hgt
    have hno_lt : ¬ ((occFinset S (S t)).filter (· < s)).Nonempty := by
      rintro ⟨q, hq⟩
      have hq' := Finset.mem_filter.mp hq
      have hsq : s ≤ q := by rw [hs_def]; exact Finset.min'_le _ q hq'.1
      exact not_lt_of_ge hsq hq'.2
    rw [circPred_eq_of_not_nonempty hSs hno_lt]
    apply le_antisymm ?_ (Finset.le_max' _ t (by simp))
    have hmax_mem := Finset.max'_mem (occFinset S (S t)) ⟨s, by simp [hSs]⟩
    by_contra hnot
    rw [not_le] at hnot
    exact hgt ⟨_, Finset.mem_filter.mpr ⟨hmax_mem, hnot⟩⟩

/-- Pointwise backward optimality: among all occurrences `q` of `S t`, `circPred S t` minimizes
the backward circular distance `circDist t q`. -/
theorem circDist_circPred_le_of_eq {T' : ℕ} {α : Type*} {S : Fin T' → α} {q t : Fin T'}
    (h : S q = S t) : circDist t (circPred S t) ≤ circDist t q := by
  have hq_mem : q ∈ occFinset S (S t) := mem_occFinset_iff.mpr h
  by_cases hlt : ((occFinset S (S t)).filter (· < t)).Nonempty
  · rw [circPred_eq_of_nonempty rfl hlt]
    set p := ((occFinset S (S t)).filter (· < t)).max' hlt
    have hp_lt : p.val < t.val := (Finset.mem_filter.mp (Finset.max'_mem _ hlt)).2
    rw [circDist_of_lt hp_lt, circDist_def]
    split_ifs with hqt
    · have hqp : q.val ≤ p.val := Finset.le_max' _ q (Finset.mem_filter.mpr ⟨hq_mem, hqt⟩)
      omega
    · omega
  · rw [circPred_eq_of_not_nonempty rfl hlt]
    set p := (occFinset S (S t)).max' ⟨t, by simp⟩
    have hqp : q.val ≤ p.val := Finset.le_max' _ q hq_mem
    have htp : t.val ≤ p.val := Finset.le_max' _ t (by simp)
    have htq : t.val ≤ q.val := by
      by_contra hnot; rw [not_le] at hnot
      exact hlt ⟨q, Finset.mem_filter.mpr ⟨hq_mem, hnot⟩⟩
    rw [circDist_of_le htp, circDist_of_le htq]; omega

/-- Pointwise forward optimality: among all occurrences `q` of `S t`, `circSucc S t` minimizes
the forward circular distance `circDist q t`. -/
theorem circDist_circSucc_le_of_eq {T' : ℕ} {α : Type*} {S : Fin T' → α} {q t : Fin T'}
    (h : S q = S t) : circDist (circSucc S t) t ≤ circDist q t := by
  have hq_mem : q ∈ occFinset S (S t) := mem_occFinset_iff.mpr h
  by_cases hgt : ((occFinset S (S t)).filter (t < ·)).Nonempty
  · rw [circSucc_eq_of_nonempty rfl hgt]
    set s := ((occFinset S (S t)).filter (t < ·)).min' hgt
    have ht_lt : t.val < s.val := (Finset.mem_filter.mp (Finset.min'_mem _ hgt)).2
    rw [circDist_of_lt ht_lt, circDist_def]
    split_ifs with htq
    · have hsq : s.val ≤ q.val := Finset.min'_le _ q (Finset.mem_filter.mpr ⟨hq_mem, htq⟩)
      omega
    · omega
  · rw [circSucc_eq_of_not_nonempty rfl hgt]
    set s := (occFinset S (S t)).min' ⟨t, by simp⟩
    have hsq : s.val ≤ q.val := Finset.min'_le _ q hq_mem
    have hst : s.val ≤ t.val := Finset.min'_le _ t (by simp)
    have hqt : q.val ≤ t.val := by
      by_contra hnot; rw [not_le] at hnot
      exact hgt ⟨q, Finset.mem_filter.mpr ⟨hq_mem, hnot⟩⟩
    rw [circDist_of_le hst, circDist_of_le hqt]; omega

private lemma zipWith_sub_eq_map_circPred {T' : ℕ} {α : Type*} (S : Fin T' → α) (a : α)
    (pre : List (Fin T')) (p : Fin T') (rest : List (Fin T'))
    (hsort : occPositions S a = pre ++ p :: rest) :
    List.zipWith (fun u v : Fin T' ↦ v.val - u.val) (p :: rest) rest =
      rest.map (fun t ↦ circDist t (circPred S t)) := by
  induction rest generalizing pre p with
  | nil => rfl
  | cons q suf ih =>
    have hp_all := pairwise_lt_occPositions S a
    rw [hsort] at hp_all
    have h_split := List.pairwise_append.mp hp_all
    have hpq_cons := List.pairwise_cons.mp h_split.2.1
    have hpq : p < q := hpq_cons.1 q List.mem_cons_self
    have hSq : S q = a := mem_occPositions_iff.mp (by rw [hsort]; simp)
    have hSp : S p = a := mem_occPositions_iff.mp (by rw [hsort]; simp)
    have hpred_q : circPred S q = p := by
      have hp_in : p ∈ (occFinset S a).filter (· < q) := by simp [hSp, hpq]
      have hne : ((occFinset S a).filter (· < q)).Nonempty := ⟨p, hp_in⟩
      rw [circPred_eq_of_nonempty hSq hne]
      apply le_antisymm ?_ (Finset.le_max' _ p hp_in)
      have hmax_mem := Finset.mem_filter.mp (Finset.max'_mem _ hne)
      have hmem_pos : ((occFinset S a).filter (· < q)).max' hne ∈ pre ++ p :: q :: suf := by
        rw [← hsort, mem_occPositions_iff]; exact mem_occFinset_iff.mp hmax_mem.1
      simp only [List.mem_append, List.mem_cons] at hmem_pos
      rcases hmem_pos with hpre | heq | heq | hsuf
      · exact le_of_lt (h_split.2.2 _ hpre p List.mem_cons_self)
      · exact le_of_eq heq
      · exact False.elim (lt_irrefl q (by rw [heq] at hmax_mem; exact hmax_mem.2))
      · exact False.elim (lt_asymm hmax_mem.2 ((List.pairwise_cons.mp hpq_cons.2).1 _ hsuf))
    have h_step : (pre ++ [p]) ++ q :: suf = pre ++ p :: q :: suf := by simp
    simp only [List.zipWith_cons_cons, List.map_cons, ih (pre ++ [p]) q (hsort.trans h_step.symm),
      hpred_q, circDist_of_lt hpq]

private lemma perm_symbolConsecDists_map_circPred {T' : ℕ} {α : Type*} (S : Fin T' → α) (a : α) :
    (symbolConsecDists S a).Perm
      ((occPositions S a).map (fun t ↦ circDist t (circPred S t))) := by
  cases hpos : occPositions S a with
  | nil => simp [symbolConsecDists_def, hpos]
  | cons p₁ rest =>
    have hsd : symbolConsecDists S a =
        List.zipWith (fun p q : Fin T' ↦ q.val - p.val) (p₁ :: rest) rest ++
          [T' + p₁.val - ((p₁ :: rest).getLast (List.cons_ne_nil _ _)).val] := by
      simp [symbolConsecDists_def, hpos]
    rw [hsd]
    have hzip := zipWith_sub_eq_map_circPred S a [] p₁ rest hpos
    have hp_all := pairwise_lt_occPositions S a
    rw [hpos] at hp_all
    have hSp₁ : S p₁ = a := mem_occPositions_iff.mp (by rw [hpos]; simp)
    have hno_lt : ¬ ((occFinset S a).filter (· < p₁)).Nonempty := by
      rintro ⟨q, hq⟩
      have hq' := Finset.mem_filter.mp hq
      have hq_mem : q ∈ p₁ :: rest := by
        rw [← hpos, mem_occPositions_iff]; exact mem_occFinset_iff.mp hq'.1
      rcases List.mem_cons.mp hq_mem with heq | hrest
      · exact lt_irrefl p₁ (heq ▸ hq'.2)
      · exact lt_asymm hq'.2 ((List.pairwise_cons.mp hp_all).1 q hrest)
    have hlast_eq_max : (p₁ :: rest).getLast (List.cons_ne_nil _ _) =
        (occFinset S a).max' ⟨p₁, by simp [hSp₁]⟩ := by
      apply le_antisymm
      · refine Finset.le_max' _ _ ?_
        rw [mem_occFinset_iff, ← mem_occPositions_iff, hpos]; exact List.getLast_mem _
      · have hmax_mem : (occFinset S a).max' ⟨p₁, by simp [hSp₁]⟩ ∈ p₁ :: rest := by
          rw [← hpos, mem_occPositions_iff, ← mem_occFinset_iff]; exact Finset.max'_mem _ _
        exact (hp_all.imp le_of_lt).rel_getLast hmax_mem
    have hpred_p₁ : circPred S p₁ = (p₁ :: rest).getLast (List.cons_ne_nil _ _) := by
      rw [circPred_eq_of_not_nonempty hSp₁ hno_lt, hlast_eq_max]
    have hp₁_le_last := val_le_getLast_of_pairwise p₁ rest hp_all
    have hwrap : T' + p₁.val - ((p₁ :: rest).getLast (List.cons_ne_nil _ _)).val =
        circDist p₁ (circPred S p₁) := by
      rw [hpred_p₁, circDist_of_le hp₁_le_last]
    rw [hzip, hwrap, List.map_cons]
    exact List.perm_append_singleton _ _

/-- The set of consecutive circular distances for symbol `a` coincides with the image of
`t ↦ circDist t (circPred S t)` over `occFinset S a`. -/
theorem setOf_mem_symbolConsecDists_eq_image_circPred {T' : ℕ} {α : Type*} (S : Fin T' → α)
    (a : α) :
    {d | d ∈ symbolConsecDists S a} =
      (fun t ↦ circDist t (circPred S t)) '' (occFinset S a : Set (Fin T')) := by
  ext d
  simp only [Set.mem_ofPred_eq, (perm_symbolConsecDists_map_circPred S a).mem_iff, List.mem_map,
    mem_occPositions_iff, Set.mem_image, Finset.mem_coe, mem_occFinset_iff]

/-- `maxSymbolDist S a` equals the supremum of backward circular distances from occurrences of
`a` to their circular predecessors. -/
theorem maxSymbolDist_eq_sup_circPred {T' : ℕ} {α : Type*} (S : Fin T' → α) (a : α) :
    maxSymbolDist S a = (occFinset S a).sup (fun t ↦ circDist t (circPred S t)) := by
  apply le_antisymm
  · rw [maxSymbolDist_def, foldr_max_le_iff]
    intro d hd
    have hd_img : d ∈ (fun t ↦ circDist t (circPred S t)) '' (occFinset S a : Set (Fin T')) := by
      rw [← setOf_mem_symbolConsecDists_eq_image_circPred]; exact hd
    rcases hd_img with ⟨t, ht, rfl⟩
    exact Finset.le_sup (f := fun u ↦ circDist u (circPred S u)) ht
  · refine Finset.sup_le fun t ht ↦ le_maxSymbolDist_of_mem ?_
    change circDist t (circPred S t) ∈ {d | d ∈ symbolConsecDists S a}
    rw [setOf_mem_symbolConsecDists_eq_image_circPred]
    exact ⟨t, ht, rfl⟩

/-- `maxSymbolDist S a` equals the supremum of forward circular distances from occurrences of
`a` to their circular successors. -/
theorem maxSymbolDist_eq_sup_circSucc {T' : ℕ} {α : Type*} (S : Fin T' → α) (a : α) :
    maxSymbolDist S a = (occFinset S a).sup (fun t ↦ circDist (circSucc S t) t) := by
  rw [maxSymbolDist_eq_sup_circPred]
  apply le_antisymm
  · refine Finset.sup_le fun t ht ↦ ?_
    have hp_mem : circPred S t ∈ occFinset S a := (mem_occFinset_circPred S t a).mpr ht
    have heq : circDist t (circPred S t) =
        circDist (circSucc S (circPred S t)) (circPred S t) := by rw [circSucc_circPred]
    rw [heq]
    exact Finset.le_sup (f := fun u ↦ circDist (circSucc S u) u) hp_mem
  · refine Finset.sup_le fun t ht ↦ ?_
    have hs_mem : circSucc S t ∈ occFinset S a := (mem_occFinset_circSucc S t a).mpr ht
    have heq : circDist (circSucc S t) t =
        circDist (circSucc S t) (circPred S (circSucc S t)) := by rw [circPred_circSucc]
    rw [heq]
    exact Finset.le_sup (f := fun u ↦ circDist u (circPred S u)) hs_mem

@[simp]
lemma circPred_comp_cyclicShiftEquiv {T' : ℕ} {α : Type*} (k : ℕ) (S : Fin T' → α)
    (t : Fin T') :
    circPred (S ∘ cyclicShiftEquiv T' k) t =
      (cyclicShiftEquiv T' k).symm (circPred S (cyclicShiftEquiv T' k t)) := by
  let σ := cyclicShiftEquiv T' k
  apply circDist_injective_right t
  apply le_antisymm
  · have hS : (S ∘ σ) (σ.symm (circPred S (σ t))) = (S ∘ σ) t := by
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
      exact apply_circPred S (σ t)
    exact circDist_circPred_le_of_eq hS
  · have hdist : circDist t (σ.symm (circPred S (σ t))) = circDist (σ t) (circPred S (σ t)) := by
      rw [← circDist_cyclicShiftEquiv k t (σ.symm (circPred S (σ t))), Equiv.apply_symm_apply]
    rw [hdist, ← circDist_cyclicShiftEquiv k t (circPred (S ∘ σ) t)]
    exact circDist_circPred_le_of_eq (apply_circPred (S ∘ σ) t)

@[simp]
lemma circPred_comp_equiv {T' : ℕ} {α β : Type*} (e : α ≃ β) (S : Fin T' → α) (t : Fin T') :
    circPred (e ∘ S) t = circPred S t := by
  unfold circPred
  simp only [Function.comp_apply, occFinset_comp_equiv]

/-- Maximum circular gap `maxSymbolDist S a` is invariant under cyclic shifts of `S`. -/
@[simp]
theorem maxSymbolDist_comp_cyclicShiftEquiv {T' : ℕ} {α : Type*} (k : ℕ) (S : Fin T' → α)
    (a : α) :
    maxSymbolDist (S ∘ cyclicShiftEquiv T' k) a = maxSymbolDist S a := by
  let σ := cyclicShiftEquiv T' k
  rw [maxSymbolDist_eq_sup_circPred, maxSymbolDist_eq_sup_circPred, occFinset_comp_cyclicShiftEquiv,
    Finset.sup_map]
  refine Finset.sup_congr rfl fun u _ ↦ ?_
  change circDist (σ.symm u) (circPred (S ∘ σ) (σ.symm u)) = circDist u (circPred S u)
  rw [circPred_comp_cyclicShiftEquiv, Equiv.apply_symm_apply,
    ← circDist_cyclicShiftEquiv k (σ.symm u) (σ.symm (circPred S u)),
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Maximum circular gap `maxSymbolDist` is invariant under bijective alphabet relabelings. -/
@[simp]
theorem maxSymbolDist_comp_equiv {T' : ℕ} {α β : Type*} (e : α ≃ β) (S : Fin T' → α) (a : α) :
    maxSymbolDist (e ∘ S) (e a) = maxSymbolDist S a := by
  rw [maxSymbolDist_eq_sup_circPred, maxSymbolDist_eq_sup_circPred, occFinset_comp_equiv]
  refine Finset.sup_congr rfl fun t _ ↦ ?_
  rw [circPred_comp_equiv]

@[simp]
lemma maxSymbolDist_comp_cast {T₁ T₂ : ℕ} {α : Type*} (h : T₁ = T₂) (S : Fin T₂ → α) (a : α) :
    maxSymbolDist (S ∘ Fin.cast h) a = maxSymbolDist S a := by subst h; rfl

end SymbolOccurrences

/-! ### 3. Ceiling Gap Lower Bound and Beatty Even-Distribution Tightness -/

section CeilingGap

private lemma list_sum_le_length_mul {l : List ℕ} {M : ℕ} (h : ∀ d ∈ l, d ≤ M) :
    l.sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    have hxs := ih h.2; omega

/-- For any symbol `a` occurring at least once in `S : Fin T' → α`, the sequence length `T'` is
at most `occCount S a * maxSymbolDist S a`. -/
theorem len_le_occCount_mul_maxSymbolDist {T' : ℕ} {α : Type*} (S : Fin T' → α) (a : α)
    (hk : 0 < occCount S a) : T' ≤ occCount S a * maxSymbolDist S a :=
  calc
    T' = (symbolConsecDists S a).sum := (sum_symbolConsecDists hk).symm
    _ ≤ (symbolConsecDists S a).length * maxSymbolDist S a :=
      list_sum_le_length_mul fun _ hd ↦ le_maxSymbolDist_of_mem hd
    _ = occCount S a * maxSymbolDist S a := by rw [length_symbolConsecDists]

/-- Ceiling lower bound on the maximum circular gap: if symbol `a` occurs `k > 0` times in a
sequence of length `T'`, then `⌈T' / k⌉ = (T' + k - 1) / k ≤ maxSymbolDist S a`. -/
theorem ceil_div_le_maxSymbolDist {T' : ℕ} {α : Type*} (S : Fin T' → α) (a : α)
    (hk : 0 < occCount S a) :
    (T' + occCount S a - 1) / occCount S a ≤ maxSymbolDist S a := by
  have hmul := len_le_occCount_mul_maxSymbolDist S a hk
  rw [Nat.div_le_iff_le_mul_add_pred hk]
  omega

/-- Tightness of the ceiling gap lower bound: for any alphabet with at least two symbols and any
count `1 ≤ k ≤ T'`, evenly spacing `k` copies of `a` at Beatty positions `⌊r T' / k⌋` achieves
`occCount S a = k` and `maxSymbolDist S a = ⌈T' / k⌉ = (T' + k - 1) / k`. -/
theorem exists_seq_maxSymbolDist_eq_ceil_div {T' k : ℕ} {α : Type*} [Nontrivial α] (a : α)
    (hk : 1 ≤ k) (hkT : k ≤ T') :
    ∃ S : Fin T' → α, occCount S a = k ∧ maxSymbolDist S a = (T' + k - 1) / k := by
  obtain ⟨b, hb⟩ := exists_ne a
  have hk_pos : 0 < k := hk
  have hT_pos : 0 < T' := Nat.lt_of_lt_of_le hk_pos hkT
  let g : Fin k → Fin T' := fun r ↦
    ⟨r.val * T' / k, (Nat.div_lt_iff_lt_mul hk_pos).mpr (by
      rw [Nat.mul_comm T' k]
      exact Nat.mul_lt_mul_of_pos_right r.isLt hT_pos)⟩
  have hg_mono : StrictMono g := by
    intro r₁ r₂ hr
    change r₁.val * T' / k < r₂.val * T' / k
    have hr_le : (r₁.val + 1) * T' ≤ r₂.val * T' := Nat.mul_le_mul_right T' hr
    have hk_add : r₁.val * T' + k ≤ r₂.val * T' := by rw [Nat.add_one_mul] at hr_le; omega
    have hdiv := Nat.div_le_div_right (c := k) hk_add
    rw [Nat.add_div_right _ hk_pos] at hdiv; omega
  let P : Finset (Fin T') := Finset.univ.image g
  let S : Fin T' → α := fun t ↦ @ite _ (t ∈ P) (Classical.propDecidable _) a b
  have hocc_eq : occFinset S a = P := by
    ext t; simp only [mem_occFinset_iff, S]
    split_ifs with ht <;> simp [ht, hb]
  have hcount : occCount S a = k := by
    rw [occCount_def, hocc_eq, Finset.card_image_of_injective _ hg_mono.injective,
      Finset.card_univ, Fintype.card_fin]
  refine ⟨S, hcount, le_antisymm ?_ ?_⟩
  · set D := (T' + k - 1) / k
    have hT_le_Dk : T' ≤ D * k := by
      have hmod : k * D + (T' + k - 1) % k = T' + k - 1 := Nat.div_add_mod (T' + k - 1) k
      have hrem : (T' + k - 1) % k < k := Nat.mod_lt _ hk_pos
      have hkD : k * D = D * k := Nat.mul_comm k D
      omega
    rw [maxSymbolDist_eq_sup_circPred, hocc_eq]
    refine Finset.sup_le fun t ht ↦ ?_
    rcases Finset.mem_image.mp ht with ⟨r, _, rfl⟩
    have hSr : S (g r) = a := by
      have hrP : g r ∈ P := Finset.mem_image_of_mem g (Finset.mem_univ r)
      simp [S, hrP]
    by_cases hr0 : r.val = 0
    · let q := g ⟨k - 1, by omega⟩
      have hSq : S q = S (g r) := by
        have hqP : q ∈ P := Finset.mem_image_of_mem g (Finset.mem_univ _)
        simp [S, hqP, hSr]
      refine le_trans (circDist_circPred_le_of_eq hSq) ?_
      have hgr_val : (g r).val = 0 := by simp [g, hr0]
      have hle_q : (g r).val ≤ q.val := by simp [hgr_val]
      rw [circDist_of_le hle_q, hgr_val, Nat.add_zero]
      change T' - (k - 1) * T' / k ≤ (T' + k - 1) / k
      rw [Nat.le_div_iff_mul_le hk_pos]
      set X := (k - 1) * T'
      have hX_div : k * (X / k) + X % k = X := Nat.div_add_mod X k
      have hX_rem : X % k < k := Nat.mod_lt X hk_pos
      have hX_sum : X + T' = T' * k := by
        have h1 : (k - 1) * T' + 1 * T' = (k - 1 + 1) * T' := (Nat.add_mul (k - 1) 1 T').symm
        have hk1 : k - 1 + 1 = k := by omega
        rw [Nat.one_mul, hk1] at h1
        exact h1.trans (Nat.mul_comm k T')
      have hsub_mul : (T' - X / k) * k = T' * k - (X / k) * k := Nat.sub_mul T' (X / k) k
      have hcomm : k * (X / k) = (X / k) * k := Nat.mul_comm k (X / k)
      omega
    · let r' : Fin k := ⟨r.val - 1, by omega⟩
      have hr'_lt : r' < r := by change r.val - 1 < r.val; omega
      have hSq : S (g r') = S (g r) := by
        have hqP : g r' ∈ P := Finset.mem_image_of_mem g (Finset.mem_univ _)
        simp [S, hqP, hSr]
      refine le_trans (circDist_circPred_le_of_eq hSq) ?_
      rw [circDist_of_lt (hg_mono hr'_lt)]
      change r.val * T' / k - (r.val - 1) * T' / k ≤ D
      have hr_mul : r.val * T' = (r.val - 1) * T' + T' := by
        have h1 := Nat.add_mul (r.val - 1) 1 T'
        have hr1 : r.val - 1 + 1 = r.val := by omega
        rw [hr1, Nat.one_mul] at h1; exact h1
      have h_upper : r.val * T' ≤ (r.val - 1) * T' + D * k := by omega
      have hdiv_le := Nat.div_le_div_right (c := k) h_upper
      rw [Nat.add_mul_div_right _ _ hk_pos] at hdiv_le
      exact Nat.sub_le_iff_le_add'.mpr hdiv_le
  · rw [← hcount]
    exact ceil_div_le_maxSymbolDist S a (by omega)

end CeilingGap

end Papers.arxiv_2108_03024
