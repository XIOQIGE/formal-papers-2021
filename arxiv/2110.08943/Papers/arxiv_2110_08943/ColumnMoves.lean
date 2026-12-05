module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Slobodin, Gary MacGillivray, Wendy
   Myrvold, "Proving exact values for the $2$-limited broadcast domination number on grid
   graphs", arXiv:2110.08943, https://arxiv.org/abs/2110.08943, DOI:
   https://doi.org/10.46298/dmtcs.11478. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.BroadcastPacking
public import Papers.arxiv_2110_08943.Defs

/-!
# Six-Bit Row Masks, Column Moves, and Pareto Coverage Certificates

Column-level bitmask operations, row-permutation actions, metric step bridges, and finite Pareto
coverage verification for proving exact $2$-limited broadcast domination lower bounds on narrow
cylinders and tori $G \mathbin{\square} C_n$ ($1 \le m \le 6$), proved under standard Lean axioms
inside `namespace Papers.arxiv_2110_08943`.

Given an optimal $2$-packing normal-form $2$-limited dominating broadcast $f$ on
$G \mathbin{\square} C_n$, each column $j : \mathrm{Fin}\, n$ induces a `ColMove` recording its
horizontal row-coverage masks `(c0, c1, c2)` at circular column distances `0, 1, 2` together with
its column broadcast cost, and `exists_colMove_seq_of_checkParetoCoversAllCols` extracts a sequence
of moves from a finite Pareto-dominating move catalog.

## Main declarations

- **Six-bit row masks and permutations**: `Papers.arxiv_2110_08943.Mask6.zero`,
  `Papers.arxiv_2110_08943.Mask6.ofFn`, `Papers.arxiv_2110_08943.Mask6.get`,
  `Papers.arxiv_2110_08943.Mask6.or`, `Papers.arxiv_2110_08943.Mask6.and`,
  `Papers.arxiv_2110_08943.Mask6.andNot`, `Papers.arxiv_2110_08943.Mask6.isZero`,
  `Papers.arxiv_2110_08943.Mask6.subset`, `Papers.arxiv_2110_08943.Mask6.full`,
  `Papers.arxiv_2110_08943.Mask6.le`, `Papers.arxiv_2110_08943.Mask6.lt`,
  `Papers.arxiv_2110_08943.Perm6.id`, `Papers.arxiv_2110_08943.Perm6.ap`,
  `Papers.arxiv_2110_08943.Perm6.comp`, `Papers.arxiv_2110_08943.Perm6.checkValid`,
  `Papers.arxiv_2110_08943.Mask6.perm`.
- **Column moves, metric bridges, and Pareto dominance**:
  `Papers.arxiv_2110_08943.ColMove.perm`, `Papers.arxiv_2110_08943.ColMove.dominates`,
  `Papers.arxiv_2110_08943.checkAdjMatch`, `Papers.arxiv_2110_08943.colMoveOf`,
  `Papers.arxiv_2110_08943.colFn`,
  `Papers.arxiv_2110_08943.eq_of_cycleDist_eq_zero`,
  `Papers.arxiv_2110_08943.eq_sub_one_or_eq_add_one_of_cycleDist_eq_one`,
  `Papers.arxiv_2110_08943.eq_sub_two_or_eq_add_two_of_cycleDist_eq_two`,
  `Papers.arxiv_2110_08943.cycleDist_le_two_of_broadcastHears`,
  `Papers.arxiv_2110_08943.colMoveOf_c0_of_cycleDist_eq_zero`,
  `Papers.arxiv_2110_08943.colMoveOf_c1_of_cycleDist_eq_one`,
  `Papers.arxiv_2110_08943.colMoveOf_c2_of_cycleDist_eq_two`,
  `Papers.arxiv_2110_08943.isTwoPackingCol`,
  `Papers.arxiv_2110_08943.checkParetoCoversAllCols`,
  `Papers.arxiv_2110_08943.forall_checkParetoCoversAllCols`,
  `Papers.arxiv_2110_08943.exists_colMove_seq_of_checkParetoCoversAllCols`.

## Source correspondence

Corresponds to `computational_paper.tex` (`arXiv:2110.08943`):
- ``, ``, and ``: column-distance `≤ 2`
  domination decomposition and `2`-packing single-column filtering (`colMoveOf`, `isTwoPackingCol`,
  `checkParetoCoversAllCols`, `exists_colMove_seq_of_checkParetoCoversAllCols`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_08943

open SimpleGraph

/-! ### 1. Six-Bit Boolean Row Masks and Row Permutations -/

/-- The all-`false` six-bit mask. -/
@[expose] def Mask6.zero : Mask6 := ⟨false, false, false, false, false, false⟩
/-- Construct a `Mask6` by sampling `f` at `0, 1, 2, 3, 4, 5`. -/
@[expose] def Mask6.ofFn (f : Nat → Bool) : Mask6 := ⟨f 0, f 1, f 2, f 3, f 4, f 5⟩
/-- Read bit `i` of `x : Mask6` (`false` for `6 ≤ i`). -/
@[expose] def Mask6.get (x : Mask6) : Nat → Bool
  | 0 => x.b0 | 1 => x.b1 | 2 => x.b2 | 3 => x.b3 | 4 => x.b4 | 5 => x.b5 | _ => false
/-- Bitwise OR on `Mask6`. -/
@[expose] def Mask6.or (x y : Mask6) : Mask6 :=
  ⟨x.b0 || y.b0, x.b1 || y.b1, x.b2 || y.b2, x.b3 || y.b3, x.b4 || y.b4, x.b5 || y.b5⟩
/-- Bitwise AND on `Mask6`. -/
@[expose] def Mask6.and (x y : Mask6) : Mask6 :=
  ⟨x.b0 && y.b0, x.b1 && y.b1, x.b2 && y.b2, x.b3 && y.b3, x.b4 && y.b4, x.b5 && y.b5⟩
/-- Bitwise relative complement `x \ y` on `Mask6`. -/
@[expose] def Mask6.andNot (x y : Mask6) : Mask6 :=
  ⟨x.b0 && !y.b0, x.b1 && !y.b1, x.b2 && !y.b2, x.b3 && !y.b3, x.b4 && !y.b4, x.b5 && !y.b5⟩
/-- Test whether every bit of `x : Mask6` is `false`. -/
@[expose] def Mask6.isZero (x : Mask6) : Bool :=
  !x.b0 && !x.b1 && !x.b2 && !x.b3 && !x.b4 && !x.b5
/-- Bitwise subset test `x ⊆ y` on `Mask6`. -/
@[expose] def Mask6.subset (x y : Mask6) : Bool := (x.andNot y).isZero
/-- Full mask on `{0, ..., m - 1}` (bits `< m` are `true`, bits `≥ m` are `false`). -/
@[expose] def Mask6.full (m : Nat) : Mask6 :=
  ⟨Nat.blt 0 m, Nat.blt 1 m, Nat.blt 2 m, Nat.blt 3 m, Nat.blt 4 m, Nat.blt 5 m⟩

@[simp] theorem Mask6.get_zero (i : Nat) : Mask6.zero.get i = false := by
  match i with | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl
@[simp] theorem Mask6.isZero_zero : Mask6.zero.isZero = true := rfl
/-- Reading `(Mask6.ofFn f)` at `i < 6` returns `f i`. -/
theorem Mask6.get_ofFn (f : Nat → Bool) {i : Nat} (hi : i < 6) :
    (Mask6.ofFn f).get i = f i := by
  match i with | 0 | 1 | 2 | 3 | 4 | 5 => rfl | _ + 6 => omega
/-- Reading `x : Mask6` at `6 ≤ i` returns `false`. -/
theorem Mask6.get_of_ge (x : Mask6) {i : Nat} (hi : 6 ≤ i) : x.get i = false := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 6 := ⟨i - 6, by omega⟩; rfl
/-- Extensionality of `Mask6` via `Mask6.get` on `i < 6`. -/
theorem Mask6.ext_get {x y : Mask6} (h : ∀ i < 6, x.get i = y.get i) : x = y :=
  Mask6.ext (h 0 (by omega)) (h 1 (by omega)) (h 2 (by omega))
    (h 3 (by omega)) (h 4 (by omega)) (h 5 (by omega))
@[simp] theorem Mask6.get_or (x y : Mask6) (i : Nat) :
    (x.or y).get i = (x.get i || y.get i) := by
  match i with | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl
@[simp] theorem Mask6.get_and (x y : Mask6) (i : Nat) :
    (x.and y).get i = (x.get i && y.get i) := by
  match i with | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl
@[simp] theorem Mask6.get_andNot (x y : Mask6) (i : Nat) :
    (x.andNot y).get i = (x.get i && !y.get i) := by
  match i with | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl
@[simp] theorem Mask6.andNot_or_self (f a : Mask6) : f.andNot (f.or a) = Mask6.zero := by
  have hb : ∀ x y : Bool, (x && !(x || y)) = false := fun x _ ↦ by cases x <;> rfl
  exact Mask6.ext (hb _ _) (hb _ _) (hb _ _) (hb _ _) (hb _ _) (hb _ _)
@[simp] theorem Mask6.andNot_or_self_or (f a b : Mask6) :
    f.andNot ((f.or a).or b) = Mask6.zero := by
  have hb : ∀ x y z : Bool, (x && !((x || y) || z)) = false := fun x _ _ ↦ by cases x <;> rfl
  exact Mask6.ext (hb _ _ _) (hb _ _ _) (hb _ _ _) (hb _ _ _) (hb _ _ _) (hb _ _ _)
@[simp] theorem Mask6.zero_andNot (a : Mask6) : Mask6.zero.andNot a = Mask6.zero := rfl

/-- `x.isZero = true` iff every bit of `x` is `false`. -/
theorem Mask6.isZero_eq_true_iff {x : Mask6} :
    x.isZero = true ↔ ∀ i, x.get i = false := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · cases x
    simp only [Mask6.isZero, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    rcases h with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
    match i with
    | 0 => exact h0 | 1 => exact h1 | 2 => exact h2
    | 3 => exact h3 | 4 => exact h4 | 5 => exact h5 | _ + 6 => rfl
  · have h0 := h 0; have h1 := h 1; have h2 := h 2
    have h3 := h 3; have h4 := h 4; have h5 := h 5
    cases x; simp_all [Mask6.isZero, Mask6.get]

/-- `x.subset y = true` iff `x.get i = true → y.get i = true` for all `i`. -/
theorem Mask6.subset_eq_true_iff {x y : Mask6} :
    x.subset y = true ↔ ∀ i, x.get i = true → y.get i = true := by
  rw [Mask6.subset, Mask6.isZero_eq_true_iff]
  refine ⟨fun h i hx ↦ ?_, fun h i ↦ ?_⟩
  · have hi := h i; rwa [Mask6.get_andNot, hx, Bool.true_and, Bool.not_eq_false'] at hi
  · rw [Mask6.get_andNot]; cases hx : x.get i <;> simp [h i, hx]

@[simp] theorem Mask6.subset_refl (x : Mask6) : x.subset x = true :=
  Mask6.subset_eq_true_iff.mpr fun _ h ↦ h
/-- Transitivity of `Mask6.subset`. -/
theorem Mask6.subset_trans {x y z : Mask6} (hxy : x.subset y = true) (hyz : y.subset z = true) :
    x.subset z = true :=
  Mask6.subset_eq_true_iff.mpr fun i hi ↦
    Mask6.subset_eq_true_iff.mp hyz i (Mask6.subset_eq_true_iff.mp hxy i hi)
/-- For `m ≤ 6`, bit `i` of `Mask6.full m` is `true` iff `i < m`. -/
theorem Mask6.get_full_eq_true_iff {m i : Nat} (hm : m ≤ 6) :
    (Mask6.full m).get i = true ↔ i < m := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 => simp [Mask6.full, Mask6.get, Nat.blt_eq]
  | _ + 6 => simp [Mask6.get]; omega

/-- Lexicographic combinator returning `rest` when `a1 = a2` and `leA a1 a2` otherwise. -/
@[expose] def lexCombine {α : Type*} [DecidableEq α] (leA : α → α → Bool) (a1 a2 : α)
    (rest : Bool) : Bool :=
  if a1 == a2 then rest else leA a1 a2

/-- Reflexivity of `lexCombine` when the tie-breaker is `true`. -/
@[simp] theorem lexCombine_refl {α : Type*} [DecidableEq α] (leA : α → α → Bool) (a : α) :
    lexCombine leA a a true = true := by simp [lexCombine]

/-- Antisymmetry step for `lexCombine`. -/
theorem lexCombine_antisymm {α : Type*} [DecidableEq α] {leA : α → α → Bool}
    (hanti : ∀ a b, leA a b = true → leA b a = true → a = b) {a1 a2 : α} {r12 r21 : Bool}
    (h1 : lexCombine leA a1 a2 r12 = true) (h2 : lexCombine leA a2 a1 r21 = true) :
    a1 = a2 ∧ r12 = true ∧ r21 = true := by
  dsimp only [lexCombine] at h1 h2
  by_cases heq : a1 = a2
  · subst heq; simp_all
  · rw [beq_false_of_ne heq] at h1; rw [beq_false_of_ne (Ne.symm heq)] at h2
    exact absurd (hanti a1 a2 h1 h2) heq

/-- Transitivity step for `lexCombine`. -/
theorem lexCombine_trans {α : Type*} [DecidableEq α] {leA : α → α → Bool}
    (hanti : ∀ a b, leA a b = true → leA b a = true → a = b)
    (htrans : ∀ a b c, leA a b = true → leA b c = true → leA a c = true)
    {a1 a2 a3 : α} {r12 r23 r13 : Bool} (hr : r12 = true → r23 = true → r13 = true)
    (h12 : lexCombine leA a1 a2 r12 = true) (h23 : lexCombine leA a2 a3 r23 = true) :
    lexCombine leA a1 a3 r13 = true := by
  dsimp only [lexCombine] at h12 h23 ⊢
  by_cases h1 : a1 = a2
  · subst h1; simp only [beq_self_eq_true, ↓reduceIte] at h12
    by_cases h2 : a1 = a3
    · subst h2; simp only [beq_self_eq_true, ↓reduceIte] at h23 ⊢; exact hr h12 h23
    · rw [beq_false_of_ne h2] at h23 ⊢; exact h23
  · rw [beq_false_of_ne h1] at h12
    by_cases h2 : a2 = a3
    · subst h2; rwa [beq_false_of_ne h1]
    · rw [beq_false_of_ne h2] at h23
      have h13 : a1 ≠ a3 := fun heq ↦ by subst heq; exact h1 (hanti a1 a2 h12 h23)
      rw [beq_false_of_ne h13]; exact htrans a1 a2 a3 h12 h23

/-- Totality step for `lexCombine`. -/
theorem lexCombine_total {α : Type*} [DecidableEq α] {leA : α → α → Bool}
    (htotal : ∀ a b, leA a b = true ∨ leA b a = true) {a1 a2 : α} {r12 r21 : Bool}
    (hr : r12 = true ∨ r21 = true) :
    lexCombine leA a1 a2 r12 = true ∨ lexCombine leA a2 a1 r21 = true := by
  dsimp only [lexCombine]
  by_cases heq : a1 = a2
  · subst heq; simpa using hr
  · rw [beq_false_of_ne heq, beq_false_of_ne (Ne.symm heq)]; exact htotal a1 a2

/-- Pure boolean `≤` (`false ≤ true`). -/
@[expose] def boolLe (a b : Bool) : Bool := !a || b
private lemma boolLe_antisymm (a b : Bool) (h1 : boolLe a b = true) (h2 : boolLe b a = true) :
    a = b := by cases a <;> cases b <;> simp_all [boolLe]
private lemma boolLe_trans (a b c : Bool) (h1 : boolLe a b = true) (h2 : boolLe b c = true) :
    boolLe a c = true := by cases a <;> cases b <;> cases c <;> simp_all [boolLe]
private lemma boolLe_total (a b : Bool) : boolLe a b = true ∨ boolLe b a = true := by
  cases a <;> cases b <;> simp [boolLe]

/-- Lexicographic linear order `≤` on `Mask6` (`b0` most significant, `b5` least significant). -/
@[expose] def Mask6.le (x y : Mask6) : Bool :=
  lexCombine boolLe x.b0 y.b0 (lexCombine boolLe x.b1 y.b1 (lexCombine boolLe x.b2 y.b2
    (lexCombine boolLe x.b3 y.b3
      (lexCombine boolLe x.b4 y.b4 (lexCombine boolLe x.b5 y.b5 true)))))
/-- Strict lexicographic order `<` on `Mask6`. -/
@[expose] def Mask6.lt (x y : Mask6) : Bool := x.le y && !(y.le x)

@[simp] theorem Mask6.le_refl (x : Mask6) : x.le x = true := by simp [Mask6.le]
/-- Antisymmetry of `Mask6.le`. -/
theorem Mask6.le_antisymm {x y : Mask6} (h1 : x.le y = true) (h2 : y.le x = true) : x = y := by
  obtain ⟨e0, h1, h2⟩ := lexCombine_antisymm boolLe_antisymm h1 h2
  obtain ⟨e1, h1, h2⟩ := lexCombine_antisymm boolLe_antisymm h1 h2
  obtain ⟨e2, h1, h2⟩ := lexCombine_antisymm boolLe_antisymm h1 h2
  obtain ⟨e3, h1, h2⟩ := lexCombine_antisymm boolLe_antisymm h1 h2
  obtain ⟨e4, h1, h2⟩ := lexCombine_antisymm boolLe_antisymm h1 h2
  obtain ⟨e5, _, _⟩ := lexCombine_antisymm boolLe_antisymm h1 h2
  exact Mask6.ext e0 e1 e2 e3 e4 e5
/-- Transitivity of `Mask6.le`. -/
theorem Mask6.le_trans {x y z : Mask6} (h1 : x.le y = true) (h2 : y.le z = true) :
    x.le z = true :=
  lexCombine_trans boolLe_antisymm boolLe_trans (lexCombine_trans boolLe_antisymm boolLe_trans
    (lexCombine_trans boolLe_antisymm boolLe_trans (lexCombine_trans boolLe_antisymm boolLe_trans
      (lexCombine_trans boolLe_antisymm boolLe_trans
        (lexCombine_trans boolLe_antisymm boolLe_trans (fun _ _ ↦ rfl)))))) h1 h2
/-- Totality of `Mask6.le`. -/
theorem Mask6.le_total (x y : Mask6) : x.le y = true ∨ y.le x = true :=
  lexCombine_total boolLe_total <| lexCombine_total boolLe_total <|
    lexCombine_total boolLe_total <| lexCombine_total boolLe_total <|
      lexCombine_total boolLe_total <| lexCombine_total boolLe_total (Or.inl rfl)

/-- Identity permutation on `{0, ..., 5}`. -/
@[expose] def Perm6.id : Perm6 := ⟨0, 1, 2, 3, 4, 5⟩
/-- Apply `g : Perm6` to a natural index (`i` for `6 ≤ i`). -/
@[expose] def Perm6.ap (g : Perm6) : Nat → Nat
  | 0 => g.p0 | 1 => g.p1 | 2 => g.p2 | 3 => g.p3 | 4 => g.p4 | 5 => g.p5 | i => i
/-- Composition `(g.comp h)` satisfying `(g.comp h).ap i = g.ap (h.ap i)` on `0..5`. -/
@[expose] def Perm6.comp (g h : Perm6) : Perm6 :=
  ⟨g.ap h.p0, g.ap h.p1, g.ap h.p2, g.ap h.p3, g.ap h.p4, g.ap h.p5⟩
@[simp] theorem Perm6.ap_id (i : Nat) : Perm6.id.ap i = i := by
  match i with | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl
@[simp] theorem Perm6.comp_id (g : Perm6) : g.comp Perm6.id = g := rfl
@[simp] theorem Perm6.id_comp (g : Perm6) : Perm6.id.comp g = g := by
  cases g; simp [Perm6.comp]

/-- Boolean existential quantifier over `{0, ..., m - 1}`. -/
@[expose] def anyLt : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | k + 1, p => anyLt k p || p k
/-- Boolean universal quantifier over `{0, ..., m - 1}`. -/
@[expose] def allLt : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, p => allLt k p && p k
/-- Sum `∑ r < m, b r` computed by structural recursion on `m`. -/
@[expose] def sumLt : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, b => sumLt k b + b k

/-- `anyLt m p = true` iff `p r = true` for some `r < m`. -/
theorem anyLt_eq_true_iff {m : Nat} {p : Nat → Bool} :
    anyLt m p = true ↔ ∃ r < m, p r = true := by
  induction m with
  | zero => simp [anyLt]
  | succ k ih =>
    simp only [anyLt, Bool.or_eq_true, ih]
    refine ⟨fun h ↦ h.elim (fun ⟨r, hr, hp⟩ ↦ ⟨r, by omega, hp⟩) (fun hp ↦ ⟨k, by omega, hp⟩),
      fun ⟨r, hr, hp⟩ ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · exact Or.inl ⟨r, hlt, hp⟩
    · exact Or.inr hp

/-- `allLt m p = true` iff `p r = true` for all `r < m`. -/
theorem allLt_eq_true_iff {m : Nat} {p : Nat → Bool} :
    allLt m p = true ↔ ∀ r < m, p r = true := by
  induction m with
  | zero => simp [allLt]
  | succ k ih =>
    simp only [allLt, Bool.and_eq_true, ih]
    refine ⟨fun ⟨h1, h2⟩ r hr ↦ ?_, fun h ↦ ⟨fun r hr ↦ h r (by omega), h k (by omega)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · exact h1 r hlt
    · exact h2

/-- `sumLt m b` equals the finite sum `∑ r : Fin m, b r.val`. -/
theorem sumLt_eq_sum_fin (m : Nat) (b : Nat → Nat) :
    sumLt m b = ∑ r : Fin m, b r.val := by
  induction m with
  | zero => simp [sumLt]
  | succ k ih => rw [sumLt, ih, Fin.sum_univ_castSucc]; simp [Fin.val_castSucc]

/-- Check that `g : Perm6` maps `{0, ..., m - 1}` surjectively onto `{0, ..., m - 1}` and fixes
every `i` with `m ≤ i < 6`. -/
@[expose] def Perm6.checkValid (m : Nat) (g : Perm6) : Bool :=
  (allLt 6 fun i ↦ if Nat.blt i m then Nat.blt (g.ap i) m else g.ap i == i) &&
    (allLt m fun j ↦ anyLt m fun i ↦ g.ap i == j)

@[simp] theorem Perm6.checkValid_id (m : Nat) : Perm6.id.checkValid m = true := by
  rw [Perm6.checkValid, Bool.and_eq_true_iff, allLt_eq_true_iff, allLt_eq_true_iff]
  refine ⟨fun i _ ↦ ?_, fun j hj ↦ anyLt_eq_true_iff.mpr ⟨j, hj, by simp⟩⟩
  rw [Perm6.ap_id]; cases Nat.blt i m <;> simp

private lemma Perm6.ap_lt_m_iff_of_checkValid {m : Nat} {g : Perm6}
    (hg : g.checkValid m = true) {i : Nat} (hi : i < 6) : g.ap i < m ↔ i < m := by
  obtain ⟨h1, _⟩ := Bool.and_eq_true_iff.mp hg
  have hi' := allLt_eq_true_iff.mp h1 i hi
  by_cases hlt : i < m
  · simp only [Nat.blt_eq.mpr hlt, ↓reduceIte, Nat.blt_eq] at hi'
    exact ⟨fun _ ↦ hlt, fun _ ↦ hi'⟩
  · have hbf : Nat.blt i m = false := Bool.eq_false_iff.mpr (by simpa [Nat.blt_eq] using hlt)
    rw [hbf] at hi'; simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hi'; omega

private lemma Perm6.ap_lt_six_of_checkValid {m : Nat} {g : Perm6} (hm : m ≤ 6)
    (hg : g.checkValid m = true) {i : Nat} (hi : i < 6) : g.ap i < 6 := by
  obtain ⟨h1, _⟩ := Bool.and_eq_true_iff.mp hg
  have hi' := allLt_eq_true_iff.mp h1 i hi
  by_cases hlt : i < m
  · simp only [Nat.blt_eq.mpr hlt, ↓reduceIte, Nat.blt_eq] at hi'; omega
  · have hbf : Nat.blt i m = false := Bool.eq_false_iff.mpr (by simpa [Nat.blt_eq] using hlt)
    rw [hbf] at hi'; simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hi'; omega

/-- Permute a six-bit mask `x : Mask6` by pulling back along `g : Perm6`. -/
@[expose] def Mask6.perm (x : Mask6) (g : Perm6) : Mask6 :=
  ⟨x.get g.p0, x.get g.p1, x.get g.p2, x.get g.p3, x.get g.p4, x.get g.p5⟩
/-- Reading `(x.perm g)` at `i < 6` returns `x.get (g.ap i)`. -/
theorem Mask6.get_perm (x : Mask6) (g : Perm6) {i : Nat} (hi : i < 6) :
    (x.perm g).get i = x.get (g.ap i) := by
  match i with | 0 | 1 | 2 | 3 | 4 | 5 => rfl | _ + 6 => omega
@[simp] theorem Mask6.perm_id (x : Mask6) : x.perm Perm6.id = x := by cases x; rfl
@[simp] theorem Mask6.zero_perm (g : Perm6) : Mask6.zero.perm g = Mask6.zero :=
  Mask6.ext (Mask6.get_zero g.p0) (Mask6.get_zero g.p1) (Mask6.get_zero g.p2)
    (Mask6.get_zero g.p3) (Mask6.get_zero g.p4) (Mask6.get_zero g.p5)

/-- `Mask6.perm` distributes over `Mask6.or`. -/
theorem Mask6.or_perm (x y : Mask6) (g : Perm6) :
    (x.or y).perm g = (x.perm g).or (y.perm g) :=
  Mask6.ext (x.get_or y g.p0) (x.get_or y g.p1) (x.get_or y g.p2)
    (x.get_or y g.p3) (x.get_or y g.p4) (x.get_or y g.p5)

/-- `Mask6.perm` distributes over `Mask6.and`. -/
theorem Mask6.and_perm (x y : Mask6) (g : Perm6) :
    (x.and y).perm g = (x.perm g).and (y.perm g) :=
  Mask6.ext (x.get_and y g.p0) (x.get_and y g.p1) (x.get_and y g.p2)
    (x.get_and y g.p3) (x.get_and y g.p4) (x.get_and y g.p5)

/-- `Mask6.perm` distributes over `Mask6.andNot`. -/
theorem Mask6.andNot_perm (x y : Mask6) (g : Perm6) :
    (x.andNot y).perm g = (x.perm g).andNot (y.perm g) :=
  Mask6.ext (x.get_andNot y g.p0) (x.get_andNot y g.p1) (x.get_andNot y g.p2)
    (x.get_andNot y g.p3) (x.get_andNot y g.p4) (x.get_andNot y g.p5)

/-- Composition law `(x.perm g).perm h = x.perm (g.comp h)` when `h.checkValid m = true`. -/
theorem Mask6.perm_comp {m : Nat} (hm : m ≤ 6) (x : Mask6) (g : Perm6) {h : Perm6}
    (hh : h.checkValid m = true) : (x.perm g).perm h = x.perm (g.comp h) := by
  refine Mask6.ext_get fun i hi ↦ ?_
  rw [Mask6.get_perm _ _ hi, Mask6.get_perm _ _ (Perm6.ap_lt_six_of_checkValid hm hh hi),
    Mask6.get_perm _ _ hi]
  match i with | 0 | 1 | 2 | 3 | 4 | 5 => rfl | _ + 6 => omega

/-- Any valid permutation `g` on `{0, ..., m - 1}` (`m ≤ 6`) fixes `Mask6.full m`. -/
theorem Mask6.full_perm {m : Nat} {g : Perm6} (hm : m ≤ 6) (hg : g.checkValid m = true) :
    (Mask6.full m).perm g = Mask6.full m := by
  refine Mask6.ext_get fun i hi ↦ ?_
  rw [Mask6.get_perm _ _ hi]
  exact Bool.eq_iff_iff.mpr ((Mask6.get_full_eq_true_iff hm).trans <|
    (Perm6.ap_lt_m_iff_of_checkValid hg hi).trans (Mask6.get_full_eq_true_iff hm).symm)

/-- A permutation `g` with right inverse `h` (`g.comp h = Perm6.id`) preserves `Mask6.isZero`. -/
theorem Mask6.isZero_perm_of_comp_id {m : Nat} {g h : Perm6} (hm : m ≤ 6)
    (hh : h.checkValid m = true) (hinv : g.comp h = Perm6.id) (x : Mask6) :
    (x.perm g).isZero = x.isZero := by
  refine Bool.eq_iff_iff.mpr ⟨fun hpg ↦ ?_, fun hx ↦ ?_⟩
  · have hx_eq : x = (x.perm g).perm h := by
      rw [Mask6.perm_comp hm x g hh, hinv, Mask6.perm_id]
    rw [hx_eq, Mask6.isZero_eq_true_iff]
    intro i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 => exact Mask6.isZero_eq_true_iff.mp hpg _
    | _ + 6 => rfl
  · rw [Mask6.isZero_eq_true_iff]
    intro i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 => exact Mask6.isZero_eq_true_iff.mp hx _
    | _ + 6 => rfl

/-! ### 2. Column Moves, Metric Step Bridges, and Pareto Dominance -/

/-- Permute the three row-coverage masks of `mv : ColMove` by `g : Perm6`. -/
@[expose] def ColMove.perm (mv : ColMove) (g : Perm6) : ColMove :=
  ⟨mv.c0.perm g, mv.c1.perm g, mv.c2.perm g, mv.cost⟩

@[simp] theorem ColMove.perm_c0 (mv : ColMove) (g : Perm6) : (mv.perm g).c0 = mv.c0.perm g := rfl
@[simp] theorem ColMove.perm_c1 (mv : ColMove) (g : Perm6) : (mv.perm g).c1 = mv.c1.perm g := rfl
@[simp] theorem ColMove.perm_c2 (mv : ColMove) (g : Perm6) : (mv.perm g).c2 = mv.c2.perm g := rfl
@[simp] theorem ColMove.perm_cost (mv : ColMove) (g : Perm6) : (mv.perm g).cost = mv.cost := rfl

@[simp] theorem ColMove.perm_id (mv : ColMove) : mv.perm Perm6.id = mv := by
  cases mv; simp [ColMove.perm]

/-- Move `mv` Pareto-dominates `col` if `mv.cost ≤ col.cost` and `col.c_d ⊆ mv.c_d` for
`d ∈ {0, 1, 2}`. -/
@[expose] def ColMove.dominates (mv col : ColMove) : Bool :=
  Nat.ble mv.cost col.cost &&
    col.c0.subset mv.c0 && col.c1.subset mv.c1 && col.c2.subset mv.c2

/-- Check that `adj : Nat → Nat → Bool` agrees with `G.Adj` on `Fin m × Fin m`. -/
@[expose] def checkAdjMatch {m : Nat} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (adj : Nat → Nat → Bool) : Bool :=
  (List.finRange m).all fun i ↦
    (List.finRange m).all fun j ↦ adj i.val j.val == decide (G.Adj i j)

private lemma adj_iff_of_checkAdjMatch {m : Nat} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
    {adj : Nat → Nat → Bool} (hadj : checkAdjMatch G adj = true) (i j : Fin m) :
    adj i.val j.val = true ↔ G.Adj i j := by
  have hj := List.all_eq_true.mp (List.all_eq_true.mp hadj i (List.mem_finRange i))
    j (List.mem_finRange j)
  rw [beq_iff_eq.mp hj, decide_eq_true_eq]

/-- Compute the `ColMove` induced by a single column assignment `b : Nat → Nat` on `m` rows
with boolean adjacency predicate `adj`. -/
@[expose] def colMoveOf (m : Nat) (adj : Nat → Nat → Bool) (b : Nat → Nat) : ColMove where
  c0 := Mask6.ofFn fun r ↦
    Nat.blt r m &&
      (Nat.ble 1 (b r) || anyLt m (fun r' ↦ adj r' r && Nat.ble 1 (b r')) ||
        anyLt m (fun r' ↦ anyLt m fun w ↦ adj r' w && adj w r && (b r' == 2)))
  c1 := Mask6.ofFn fun r ↦
    Nat.blt r m && (Nat.ble 1 (b r) || anyLt m fun r' ↦ adj r' r && (b r' == 2))
  c2 := Mask6.ofFn fun r ↦ Nat.blt r m && (b r == 2)
  cost := sumLt m b

/-- Lift column `j : Fin n` of `f : Fin m × Fin n → ℕ` to `Nat → Nat` (zero for `m ≤ i`). -/
@[expose] def colFn {m n : Nat} (f : Fin m × Fin n → ℕ) (j : Fin n) (i : Nat) : Nat :=
  if h : i < m then f (⟨i, h⟩, j) else 0

@[simp] theorem colFn_val {m n : Nat} (f : Fin m × Fin n → ℕ) (j : Fin n) (r : Fin m) :
    colFn f j r.val = f (r, j) := by simp [colFn, r.isLt]

/-- The cost of `colMoveOf m adj (colFn f j)` equals `∑ r : Fin m, f (r, j)`. -/
theorem colMoveOf_colFn_cost {m n : Nat} (adj : Nat → Nat → Bool) (f : Fin m × Fin n → ℕ)
    (j : Fin n) : (colMoveOf m adj (colFn f j)).cost = ∑ r : Fin m, f (r, j) := by
  simp [colMoveOf, sumLt_eq_sum_fin]

private lemma eq_sub_or_eq_add_of_cycleDist_eq {n d : ℕ} [NeZero n] {c' c : Fin n}
    (h : cycleDist n c' c = d) : c' = c - Fin.ofNat n d ∨ c' = c + Fin.ofNat n d := by
  rw [cycleDist_def] at h
  have hmin : (c - c').val = d ∨ (c' - c).val = d := by omega
  rcases hmin with h1 | h2
  · left
    have hof : c - c' = Fin.ofNat n d := by
      ext; simp [Nat.mod_eq_of_lt (h1 ▸ (c - c').isLt), h1]
    calc c' = c - (c - c') := by abel
      _ = c - Fin.ofNat n d := by rw [hof]
  · right
    have hof : c' - c = Fin.ofNat n d := by
      ext; simp [Nat.mod_eq_of_lt (h2 ▸ (c' - c).isLt), h2]
    calc c' = c + (c' - c) := by abel
      _ = c + Fin.ofNat n d := by rw [hof]

/-- Circular distance `0` on `Fin n` forces vertex equality. -/
theorem eq_of_cycleDist_eq_zero {n : ℕ} {c' c : Fin n} (h : cycleDist n c' c = 0) : c' = c := by
  have : NeZero n := c.neZero
  rcases eq_sub_or_eq_add_of_cycleDist_eq h with h1 | h2
  · simpa using h1
  · simpa using h2

/-- Circular distance `1` on `Fin n` (`[NeZero n]`) forces `c' = c - 1` or `c' = c + 1`. -/
theorem eq_sub_one_or_eq_add_one_of_cycleDist_eq_one {n : ℕ} [NeZero n] {c' c : Fin n}
    (h : cycleDist n c' c = 1) : c' = c - 1 ∨ c' = c + 1 :=
  eq_sub_or_eq_add_of_cycleDist_eq h

/-- Circular distance `2` on `Fin n` (`[NeZero n]`) forces `c' = c - 2` or `c' = c + 2`. -/
theorem eq_sub_two_or_eq_add_two_of_cycleDist_eq_two {n : ℕ} [NeZero n] {c' c : Fin n}
    (h : cycleDist n c' c = 2) : c' = c - 2 ∨ c' = c + 2 :=
  eq_sub_or_eq_add_of_cycleDist_eq h

/-- If `(r, c)` hears `(r', c')` under a `2`-limited broadcast `f` on `G □ cycleGraph n`, then
`cycleDist n c' c ≤ 2`. -/
theorem cycleDist_le_two_of_broadcastHears {m n : ℕ} {G : SimpleGraph (Fin m)}
    {f : Fin m × Fin n → ℕ} (hf : IsLimitedBroadcast 2 f) {r' r : Fin m} {c' c : Fin n}
    (h : (G □ cycleGraph n).BroadcastHears f (r', c') (r, c)) :
    cycleDist n c' c ≤ 2 := by
  have hed := h.edist_le.trans (Nat.cast_le.mpr (isLimitedBroadcast_iff.mp hf (r', c')))
  rw [edist_boxProd, edist_cycleGraph] at hed
  dsimp only at hed
  exact_mod_cast (le_add_self.trans hed : (cycleDist n c' c : ℕ∞) ≤ 2)

/-- Semantic bridge at horizontal distance `0`: if `(r, c)` hears `(r', c')` with
`cycleDist n c' c = 0`, then `c' = c` and `c0` of column `c` covers `r`. -/
theorem colMoveOf_c0_of_cycleDist_eq_zero {m n : ℕ} {G : SimpleGraph (Fin m)}
    [DecidableRel G.Adj] {adj : ℕ → ℕ → Bool} {f : Fin m × Fin n → ℕ}
    (hm : m ≤ 6) (hadj : checkAdjMatch G adj = true) (hf : IsLimitedBroadcast 2 f)
    {r' r : Fin m} {c' c : Fin n}
    (h : (G □ cycleGraph n).BroadcastHears f (r', c') (r, c))
    (hd : cycleDist n c' c = 0) :
    c' = c ∧ (colMoveOf m adj (colFn f c)).c0.get r.val = true := by
  obtain rfl : c' = c := eq_of_cycleDist_eq_zero hd
  refine ⟨rfl, ?_⟩
  have hpos : 0 < f (r', c') := h.pos
  have hlim : f (r', c') ≤ 2 := isLimitedBroadcast_iff.mp hf (r', c')
  have hed : G.edist r' r ≤ f (r', c') := by
    simpa [edist_boxProd, edist_cycleGraph, hd] using h.edist_le
  have hed2 : G.edist r' r ≤ 2 := hed.trans (Nat.cast_le.mpr hlim)
  rw [colMoveOf, Mask6.get_ofFn _ (by omega)]
  simp only [Nat.blt_eq.mpr r.isLt, Bool.true_and, Bool.or_eq_true, Nat.ble_eq, anyLt_eq_true_iff,
    Bool.and_eq_true, beq_iff_eq]
  obtain ⟨w, hw⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by decide) hed2)
  have hw_le : w.length ≤ f (r', c') := by
    exact_mod_cast (hw ▸ hed : (w.length : ℕ∞) ≤ f (r', c'))
  match w with
  | .nil => left; left; simp only [colFn_val]; omega
  | .cons hadj1 .nil =>
    left; right
    exact ⟨r'.val, r'.isLt, (adj_iff_of_checkAdjMatch hadj r' r).mpr hadj1,
      by simp only [colFn_val]; omega⟩
  | .cons (v := u) hadj1 (.cons hadj2 .nil) =>
    right
    have hf2 : f (r', c') = 2 := by simp only [Walk.length_cons, Walk.length_nil] at hw_le; omega
    exact ⟨r'.val, r'.isLt, u.val, u.isLt,
      ⟨(adj_iff_of_checkAdjMatch hadj r' u).mpr hadj1,
        (adj_iff_of_checkAdjMatch hadj u r).mpr hadj2⟩, by simp [hf2]⟩
  | .cons _ (.cons _ (.cons _ _)) => simp only [Walk.length_cons] at hw_le; omega

/-- Semantic bridge at horizontal distance `1`: if `(r, c)` hears `(r', c')` with
`cycleDist n c' c = 1`, then `c' ∈ {c - 1, c + 1}` and `c1` of column `c'` covers `r`. -/
theorem colMoveOf_c1_of_cycleDist_eq_one {m n : ℕ} [NeZero n]
    {G : SimpleGraph (Fin m)} [DecidableRel G.Adj] {adj : ℕ → ℕ → Bool}
    {f : Fin m × Fin n → ℕ} (hm : m ≤ 6) (hadj : checkAdjMatch G adj = true)
    (hf : IsLimitedBroadcast 2 f) {r' r : Fin m} {c' c : Fin n}
    (h : (G □ cycleGraph n).BroadcastHears f (r', c') (r, c))
    (hd : cycleDist n c' c = 1) :
    (c' = c - 1 ∨ c' = c + 1) ∧ (colMoveOf m adj (colFn f c')).c1.get r.val = true := by
  refine ⟨eq_sub_one_or_eq_add_one_of_cycleDist_eq_one hd, ?_⟩
  have hpos : 0 < f (r', c') := h.pos
  have hlim : f (r', c') ≤ 2 := isLimitedBroadcast_iff.mp hf (r', c')
  have hbox := h.edist_le
  rw [edist_boxProd, edist_cycleGraph, hd, Nat.cast_one] at hbox
  rw [colMoveOf, Mask6.get_ofFn _ (by omega)]
  simp only [Nat.blt_eq.mpr r.isLt, Bool.true_and, Bool.or_eq_true, Nat.ble_eq, anyLt_eq_true_iff,
    Bool.and_eq_true, beq_iff_eq]
  have hf_cases : f (r', c') = 1 ∨ f (r', c') = 2 := by omega
  rcases hf_cases with hf1 | hf2
  · rw [hf1, Nat.cast_one] at hbox
    have hed0 : G.edist r' r = 0 := nonpos_iff_eq_zero.mp
      ((ENat.add_le_add_iff_right ENat.one_ne_top).mp (by simpa using hbox))
    obtain rfl : r' = r := edist_eq_zero_iff.mp hed0
    left; simp [hf1]
  · rw [hf2] at hbox
    have hed1 : G.edist r' r ≤ 1 := by
      have h12 : (1 : ℕ∞) + 1 = 2 := by norm_num
      exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp (hbox.trans_eq h12.symm)
    rcases edist_le_one_iff_adj_or_eq.mp hed1 with hadj1 | rfl
    · right; exact ⟨r'.val, r'.isLt, (adj_iff_of_checkAdjMatch hadj r' r).mpr hadj1, by simp [hf2]⟩
    · left; simp [hf2]

/-- Semantic bridge at horizontal distance `2`: if `(r, c)` hears `(r', c')` with
`cycleDist n c' c = 2`, then `c' ∈ {c - 2, c + 2}` and `c2` of column `c'` covers `r`. -/
theorem colMoveOf_c2_of_cycleDist_eq_two {m n : ℕ} [NeZero n]
    {G : SimpleGraph (Fin m)} {adj : ℕ → ℕ → Bool} {f : Fin m × Fin n → ℕ}
    (hm : m ≤ 6) (hf : IsLimitedBroadcast 2 f) {r' r : Fin m} {c' c : Fin n}
    (h : (G □ cycleGraph n).BroadcastHears f (r', c') (r, c))
    (hd : cycleDist n c' c = 2) :
    (c' = c - 2 ∨ c' = c + 2) ∧ (colMoveOf m adj (colFn f c')).c2.get r.val = true := by
  refine ⟨eq_sub_two_or_eq_add_two_of_cycleDist_eq_two hd, ?_⟩
  have hlim : f (r', c') ≤ 2 := isLimitedBroadcast_iff.mp hf (r', c')
  have hbox := h.edist_le
  rw [edist_boxProd, edist_cycleGraph, hd] at hbox
  have hle2 : G.edist r' r + (2 : ℕ∞) ≤ 0 + (2 : ℕ∞) := by
    simpa using hbox.trans (Nat.cast_le.mpr hlim)
  have hed0 : G.edist r' r = 0 :=
    nonpos_iff_eq_zero.mp ((ENat.add_le_add_iff_right (by decide : (2 : ℕ∞) ≠ ⊤)).mp hle2)
  obtain rfl : r = r' := (edist_eq_zero_iff.mp hed0).symm
  have hge2 : 2 ≤ f (r, c') := by
    exact_mod_cast (by simpa [hed0] using hbox : (2 : ℕ∞) ≤ f (r, c'))
  rw [colMoveOf, Mask6.get_ofFn _ (by omega)]
  simp [Nat.blt_eq.mpr r.isLt, show f (r, c') = 2 by omega]

/-- Single-column `2`-packing filter satisfied by every optimal `2`-packing normal-form broadcast:
no distinct `r₁ ≠ r₂ < m` at distance `≤ 2` both have strength `1`, and no `r₁, r₂ < m` at
distance `≤ 1` have `b r₁ = 2` and `b r₂ = 1`. -/
@[expose] def isTwoPackingCol (m : Nat) (adj : Nat → Nat → Bool) (b : Nat → Nat) : Bool :=
  allLt m fun r1 ↦ allLt m fun r2 ↦
    let ed1 := (r1 == r2) || adj r1 r2
    let ed2 := ed1 || anyLt m fun w ↦ adj r1 w && adj w r2
    (!(r1 != r2 && ed2 && (b r1 == 1) && (b r2 == 1))) &&
      (!(ed1 && (b r1 == 2) && (b r2 == 1)))

private lemma isTwoPackingCol_colFn_of_optimal {m n : ℕ} {G : SimpleGraph (Fin m)}
    [DecidableRel G.Adj] {adj : ℕ → ℕ → Bool} {f : Fin m × Fin n → ℕ}
    (hadj : checkAdjMatch G adj = true)
    (hpack : (G □ cycleGraph n).IsTwoPacking {v | f v = 1})
    (h21 : ∀ u v, f u = 2 → f v = 1 → 2 ≤ (G □ cycleGraph n).edist u v) (j : Fin n) :
    isTwoPackingCol m adj (colFn f j) = true := by
  rw [isTwoPackingCol, allLt_eq_true_iff]; intro r1 hr1
  rw [allLt_eq_true_iff]; intro r2 hr2
  let i1 : Fin m := ⟨r1, hr1⟩; let i2 : Fin m := ⟨r2, hr2⟩
  have hedist_col : (G □ cycleGraph n).edist (i1, j) (i2, j) = G.edist i1 i2 := by
    simp [edist_boxProd]
  refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
  · rw [Bool.not_eq_true', Bool.eq_false_iff]; intro hbad
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq, anyLt_eq_true_iff,
      colFn, hr1, hr2, ↓reduceDIte] at hbad
    rcases hbad with ⟨⟨⟨hne, hed2⟩, hb1⟩, hb2⟩
    have h3 : 3 ≤ G.edist i1 i2 := hedist_col ▸
      (isTwoPacking_iff_three_le_edist _ _).mp hpack hb1 hb2
        (fun h ↦ hne (congrArg (fun p ↦ p.1.val) h))
    have hle2 : G.edist i1 i2 ≤ 2 := by
      rcases hed2 with (heq | hadj12) | ⟨w, hw, hw1, hw2⟩
      · exact absurd heq hne
      · exact (edist_le_one_iff_adj_or_eq.mpr
          (Or.inl ((adj_iff_of_checkAdjMatch hadj i1 i2).mp hadj12))).trans (by decide)
      · exact edist_le (.cons ((adj_iff_of_checkAdjMatch hadj i1 ⟨w, hw⟩).mp hw1)
          (.cons ((adj_iff_of_checkAdjMatch hadj ⟨w, hw⟩ i2).mp hw2) .nil))
    have h32 : (3 : ℕ∞) ≤ 2 := h3.trans hle2; norm_num at h32
  · rw [Bool.not_eq_true', Bool.eq_false_iff]; intro hbad
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, colFn, hr1, hr2, ↓reduceDIte] at hbad
    rcases hbad with ⟨⟨hed1, hb1⟩, hb2⟩
    have h2 : 2 ≤ G.edist i1 i2 := hedist_col ▸ h21 (i1, j) (i2, j) hb1 hb2
    have hle1 : G.edist i1 i2 ≤ 1 := by
      rcases hed1 with heq | hadj12
      · have hi_eq : i1 = i2 := Fin.ext heq; rw [hi_eq]; simp
      · exact edist_le_one_iff_adj_or_eq.mpr
          (Or.inl ((adj_iff_of_checkAdjMatch hadj i1 i2).mp hadj12))
    have h21' : (2 : ℕ∞) ≤ 1 := h2.trans hle1; norm_num at h21'

/-- Recursively check `pred` over all `{0, 1, 2}` assignments on `{idx, ..., idx + rem - 1}`. -/
@[expose] def forallColsFrom (pred : (Nat → Nat) → Bool) : Nat → Nat → (Nat → Nat) → Bool
  | _, 0, b => pred b
  | idx, rem + 1, b =>
    forallColsFrom pred (idx + 1) rem (fun i ↦ if i == idx then 0 else b i) &&
    forallColsFrom pred (idx + 1) rem (fun i ↦ if i == idx then 1 else b i) &&
    forallColsFrom pred (idx + 1) rem (fun i ↦ if i == idx then 2 else b i)

private lemma forallColsFrom_eq_true {pred : (Nat → Nat) → Bool} :
    ∀ (rem idx : Nat) (b g : Nat → Nat),
      forallColsFrom pred idx rem b = true →
      (∀ i < idx, g i = b i) → (∀ i, idx ≤ i → i < idx + rem → g i ≤ 2) →
      (∀ i, idx + rem ≤ i → g i = b i) → pred g = true
  | 0, idx, b, g, hfor, hlt, _, hge =>
    (funext fun i ↦ if h : i < idx then hlt i h else hge i (by omega) : g = b) ▸ hfor
  | rem + 1, idx, b, g, hfor, hlt, hmid, hge => by
    simp only [forallColsFrom, Bool.and_eq_true] at hfor
    rcases hfor with ⟨⟨h0, h1⟩, h2⟩
    have hstep : ∀ (v : Nat), g idx = v →
        forallColsFrom pred (idx + 1) rem (fun i ↦ if i == idx then v else b i) = true →
        pred g = true := fun v hv hrec ↦
      forallColsFrom_eq_true rem (idx + 1) _ g hrec
        (fun i hi ↦ by
          by_cases heq : i = idx
          · subst heq; simp [hv]
          · simp [beq_false_of_ne heq, hlt i (by omega)])
        (fun i hi1 hi2 ↦ hmid i (by omega) (by omega))
        (fun i hi ↦ by simp [beq_false_of_ne (by omega : i ≠ idx), hge i (by omega)])
    have hv_cases : g idx = 0 ∨ g idx = 1 ∨ g idx = 2 := by
      have := hmid idx (le_refl idx) (by omega); omega
    rcases hv_cases with hv | hv | hv
    · exact hstep 0 hv h0
    · exact hstep 1 hv h1
    · exact hstep 2 hv h2

/-- Flatten a six-row assignment `b` into pattern matching on `0..5` (`0` for `6 ≤ i`). -/
@[expose] def flattenCol6 (b : Nat → Nat) : Nat → Nat :=
  let v0 := b 0; let v1 := b 1; let v2 := b 2; let v3 := b 3; let v4 := b 4; let v5 := b 5
  fun | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4 | 5 => v5 | _ => 0

private lemma flattenCol6_eq_of_ge_six {b : Nat → Nat} (hb : ∀ i, 6 ≤ i → b i = 0) :
    flattenCol6 b = b := by
  funext i
  match i with | 0 | 1 | 2 | 3 | 4 | 5 => rfl | k + 6 => exact (hb (k + 6) (by omega)).symm

/-- Check that every single-column `2`-packing-valid assignment on `{0, ..., m - 1}` with
`b 0 = b0.val` is Pareto-dominated by some move in `mvs` (at most `3^5 = 243` assignments). -/
@[expose] def checkParetoCoversAllCols (m : Nat) (adj : Nat → Nat → Bool) (mvs : List ColMove)
    (b0 : Fin 3) : Bool :=
  forallColsFrom
    (fun b ↦
      let bf := flattenCol6 b
      if isTwoPackingCol m adj bf then mvs.any (·.dominates (colMoveOf m adj bf)) else true)
    1 (m - 1) (fun i ↦ if i == 0 then b0.val else 0)

/-- Combine the three `b0 ∈ {0, 1, 2}` slices of `checkParetoCoversAllCols` into a universal
statement over `b0 : Fin 3`, keeping each `decide` domain at most `3^5 = 243`. -/
theorem forall_checkParetoCoversAllCols {m : Nat} {adj : Nat → Nat → Bool} {mvs : List ColMove}
    (h0 : checkParetoCoversAllCols m adj mvs 0 = true)
    (h1 : checkParetoCoversAllCols m adj mvs 1 = true)
    (h2 : checkParetoCoversAllCols m adj mvs 2 = true) :
    ∀ b0 : Fin 3, checkParetoCoversAllCols m adj mvs b0 = true
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2

/-- When `checkParetoCoversAllCols` holds for all `b0 : Fin 3`, `G □ cycleGraph n` admits an
optimal `2`-limited dominating broadcast `f` and a sequence `mvSeq : Fin n → ColMove` drawn from
`mvs` Pareto-dominating every column of `f`. -/
theorem exists_colMove_seq_of_checkParetoCoversAllCols {m n : ℕ} {G : SimpleGraph (Fin m)}
    [DecidableRel G.Adj] {adj : ℕ → ℕ → Bool} {mvs : List ColMove}
    (hm1 : 1 ≤ m) (hm6 : m ≤ 6) (hadj : checkAdjMatch G adj = true)
    (hpareto : ∀ b0 : Fin 3, checkParetoCoversAllCols m adj mvs b0 = true) :
    ∃ (f : Fin m × Fin n → ℕ) (mvSeq : Fin n → ColMove),
      (G □ cycleGraph n).IsLimitedDominatingBroadcast 2 f ∧
      broadcastCost f = (G □ cycleGraph n).limitedBroadcastDomNum 2 ∧
      (∀ j : Fin n, mvSeq j ∈ mvs ∧ (mvSeq j).cost ≤ ∑ r : Fin m, f (r, j) ∧
        (colMoveOf m adj (colFn f j)).c0.subset (mvSeq j).c0 = true ∧
        (colMoveOf m adj (colFn f j)).c1.subset (mvSeq j).c1 = true ∧
        (colMoveOf m adj (colFn f j)).c2.subset (mvSeq j).c2 = true) := by
  obtain ⟨f, hf, hcost, hpack, h21, _⟩ :=
    exists_optimal_isLimitedDominatingBroadcast_two_packing (G □ cycleGraph n)
  have hex : ∀ j : Fin n, ∃ mv ∈ mvs,
      mv.dominates (colMoveOf m adj (colFn f j)) = true := fun j ↦ by
    have hf0 := isLimitedBroadcast_iff.mp hf.1 (⟨0, hm1⟩, j)
    let b0 : Fin 3 := ⟨f (⟨0, hm1⟩, j), by omega⟩
    have hp := forallColsFrom_eq_true (m - 1) 1 (fun i ↦ if i == 0 then b0.val else 0)
      (colFn f j) (hpareto b0)
      (fun i hi ↦ by
        obtain rfl : i = 0 := by omega
        simpa [b0] using colFn_val f j ⟨0, hm1⟩)
      (fun i _ hi2 ↦ by
        have him : i < m := by omega
        simpa [colFn, him] using isLimitedBroadcast_iff.mp hf.1 (⟨i, him⟩, j))
      (fun i hi ↦ by simp [colFn, show ¬ i < m by omega, beq_false_of_ne (by omega : i ≠ 0)])
    have hflat : flattenCol6 (colFn f j) = colFn f j :=
      flattenCol6_eq_of_ge_six fun i hi ↦ by simp [colFn, show ¬ i < m by omega]
    dsimp only at hp
    simp only [hflat, isTwoPackingCol_colFn_of_optimal hadj hpack h21 j, ↓reduceIte,
      List.any_eq_true] at hp
    exact hp
  choose mvSeq hmv_mem hmv_dom using hex
  refine ⟨f, mvSeq, hf, hcost, fun j ↦ ?_⟩
  have hdom := hmv_dom j
  simp only [ColMove.dominates, Bool.and_eq_true, Nat.ble_eq, colMoveOf_colFn_cost] at hdom
  exact ⟨hmv_mem j, hdom.1.1.1, hdom.1.1.2, hdom.1.2, hdom.2⟩

end Papers.arxiv_2110_08943

end
