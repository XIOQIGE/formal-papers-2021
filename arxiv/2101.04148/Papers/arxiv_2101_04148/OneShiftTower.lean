module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard A. Brualdi, Geir Dahl, "Convex
   $(0,1)$-Matrices and Their Epitopes", arXiv:2101.04148 (v1),
   https://arxiv.org/abs/2101.04148. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2101_04148.Defs

/-!
# Nested 1-Shift Towers and $2^k$-Element Convex-Classes

Formalization of the Section 4 algorithm and `\ref{cor:convex-class-example}` from Richard A.
Brualdi and Geir Dahl, *Convex $(0,1)$-Matrices and Their Epitopes* (`arXiv:2101.04148v1`):
a tower of `k` nested 1-shift pairs of intervals constructs a `2k × n` convex `{0, 1}`-matrix
whose Ryser class $\mathcal{A}(R, S)$ is a convex-class of cardinality $2^k$ (with no zero
columns when `k > 0`).

## Main declarations

* `Papers.arxiv_2101_04148.OneShiftTower`: interval specification of `k` nested 1-shift pairs
  on `Fin n`.
* `Papers.arxiv_2101_04148.OneShiftTower.matrix`,
  `Papers.arxiv_2101_04148.OneShiftTower.flipChoice`: the base matrix and the $2^k$ choice
  matrices obtained by independently swapping `(I_i, I'_i)` in rows `i` and `2*k - 1 - i`.
* `Papers.arxiv_2101_04148.OneShiftTower.isConvex`,
  `Papers.arxiv_2101_04148.OneShiftTower.isConvex_flipChoice`: convexity of `T.matrix` and of
  every `T.flipChoice s`.
* `Papers.arxiv_2101_04148.OneShiftTower.isConvexClass`,
  `Papers.arxiv_2101_04148.OneShiftTower.card_zeroOneClass`,
  `Papers.arxiv_2101_04148.OneShiftTower.hasNoZeroLines`: `\ref{cor:convex-class-example}`.
* `Papers.arxiv_2101_04148.OneShiftTower.standard`: explicit `2k × (2k + 1)` tower witnessing
  non-vacuity for all `k ≥ 1`, together with `OneShiftTower.standard_convexClass` and a `k = 2`
  concrete verification.

## Source correspondence

Corresponds to Section 4 (algorithm on L1014–1024 and `\ref{cor:convex-class-example}` on
L1028–1036) of `main.tex` (`arXiv:2101.04148v1`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_04148

open Finset
open scoped Matrix

/-! ### 1. Nested 1-shift towers and choice matrices -/

/-- Interval specification for the Brualdi–Dahl Section 4 construction of a $2^k$-element
convex-class: `k` nested 1-shift pairs `[left i, right i]` and `[left i + 1, right i + 1]` on
`Fin n` such that `left i < right i`, `right i + 1 < n`, each outer pair
`[left (i + 1) + 1, right (i + 1)]` contains `[left i, right i + 1]`, and the outermost pair
covers all of `Fin n` (ensuring no zero columns when `k > 0`). -/
structure OneShiftTower (k n : ℕ) where
  /-- Left endpoint of the `i`-th base interval `[left i, right i]`. -/
  left : Fin k → ℕ
  /-- Right endpoint of the `i`-th base interval `[left i, right i]`. -/
  right : Fin k → ℕ
  lt_right : ∀ i : Fin k, left i < right i
  right_succ_lt : ∀ i : Fin k, right i + 1 < n
  nested : ∀ i : Fin k, ∀ hi : i.1 + 1 < k,
    left ⟨i.1 + 1, hi⟩ + 1 ≤ left i ∧ right i + 1 ≤ right ⟨i.1 + 1, hi⟩
  noZeroCols : ∀ hk : 0 < k,
    left ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = 0 ∧
    right ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ + 1 + 1 = n

/-- Matrix constructed by Brualdi–Dahl's Section 4 algorithm from `T : OneShiftTower k n`:
row `i` (`0 ≤ i < k`) holds the interval `[left i, right i]` and row `2 * k - 1 - i` holds
the 1-shifted interval `[left i + 1, right i + 1]`. -/
@[expose] def OneShiftTower.matrix {k n : ℕ} (T : OneShiftTower k n) :
    Matrix (Fin (2 * k)) (Fin n) ℕ :=
  Matrix.of fun i j ↦
    if h : i.1 < k then
      if T.left ⟨i.1, h⟩ ≤ j.1 ∧ j.1 ≤ T.right ⟨i.1, h⟩ then 1 else 0
    else
      let idx : Fin k := ⟨2 * k - 1 - i.1, by omega⟩
      if T.left idx + 1 ≤ j.1 ∧ j.1 ≤ T.right idx + 1 then 1 else 0

lemma OneShiftTower.matrix_def {k n : ℕ} (T : OneShiftTower k n) :
    T.matrix = Matrix.of fun i j ↦
      if h : i.1 < k then
        if T.left ⟨i.1, h⟩ ≤ j.1 ∧ j.1 ≤ T.right ⟨i.1, h⟩ then 1 else 0
      else
        let idx : Fin k := ⟨2 * k - 1 - i.1, by omega⟩
        if T.left idx + 1 ≤ j.1 ∧ j.1 ≤ T.right idx + 1 then 1 else 0 := rfl

@[simp] lemma OneShiftTower.matrix_apply {k n : ℕ} (T : OneShiftTower k n)
    (i : Fin (2 * k)) (j : Fin n) :
    T.matrix i j =
      if h : i.1 < k then
        if T.left ⟨i.1, h⟩ ≤ j.1 ∧ j.1 ≤ T.right ⟨i.1, h⟩ then 1 else 0
      else
        let idx : Fin k := ⟨2 * k - 1 - i.1, by omega⟩
        if T.left idx + 1 ≤ j.1 ∧ j.1 ≤ T.right idx + 1 then 1 else 0 := rfl

lemma OneShiftTower.matrix_apply_lt {k n : ℕ} (T : OneShiftTower k n)
    {i : Fin (2 * k)} (hi : i.1 < k) (j : Fin n) :
    T.matrix i j = if T.left ⟨i.1, hi⟩ ≤ j.1 ∧ j.1 ≤ T.right ⟨i.1, hi⟩ then 1 else 0 := by
  rw [OneShiftTower.matrix_apply, dite_eq_left hi]

lemma OneShiftTower.matrix_apply_ge {k n : ℕ} (T : OneShiftTower k n)
    {i : Fin (2 * k)} (hi : k ≤ i.1) (j : Fin n) :
    T.matrix i j =
      if T.left ⟨2 * k - 1 - i.1, by omega⟩ + 1 ≤ j.1 ∧
          j.1 ≤ T.right ⟨2 * k - 1 - i.1, by omega⟩ + 1 then 1 else 0 := by
  rw [OneShiftTower.matrix_apply, dite_eq_right (not_lt.mpr hi)]

private lemma nat_mirror_mirror {k : ℕ} (i : Fin k) :
    2 * k - 1 - (2 * k - 1 - i.1) = i.1 := by omega

private lemma mirror_mirror {k : ℕ} (i : Fin k) :
    (⟨2 * k - 1 - (2 * k - 1 - i.1), by omega⟩ : Fin k) = i := by
  ext; exact nat_mirror_mirror i

private lemma OneShiftTower.matrix_apply_lo {k n : ℕ} (T : OneShiftTower k n)
    (i : Fin k) (j : Fin n) :
    T.matrix ⟨i.1, by omega⟩ j = if T.left i ≤ j.1 ∧ j.1 ≤ T.right i then 1 else 0 :=
  T.matrix_apply_lt i.2 j

private lemma OneShiftTower.matrix_apply_hi {k n : ℕ} (T : OneShiftTower k n)
    (i : Fin k) (j : Fin n) :
    T.matrix ⟨2 * k - 1 - i.1, by omega⟩ j =
      if T.left i + 1 ≤ j.1 ∧ j.1 ≤ T.right i + 1 then 1 else 0 := by
  rw [T.matrix_apply_ge (by omega : k ≤ 2 * k - 1 - i.1), mirror_mirror]

lemma OneShiftTower.isZeroOneValued {k n : ℕ} (T : OneShiftTower k n) :
    T.matrix.IsZeroOneValued := by
  intro i j
  rw [OneShiftTower.matrix_apply]
  by_cases hi : i.1 < k
  · simp only [hi, ↓reduceDIte]
    split_ifs <;> simp
  · simp only [hi, ↓reduceDIte]
    split_ifs <;> simp

/-- Any choice matrix obtained from `T : OneShiftTower k n` by independently selecting
`(I_i, I'_i)` (`s i = false`) or `(I'_i, I_i)` (`s i = true`) on each row pair
`(i, 2 * k - 1 - i)`. -/
@[expose] def OneShiftTower.flipChoice {k n : ℕ} (T : OneShiftTower k n) (s : Fin k → Bool) :
    Matrix (Fin (2 * k)) (Fin n) ℕ :=
  Matrix.of fun r j ↦
    if h : r.1 < k then
      let i : Fin k := ⟨r.1, h⟩
      if s i then T.matrix ⟨2 * k - 1 - i.1, by omega⟩ j else T.matrix r j
    else
      let i : Fin k := ⟨2 * k - 1 - r.1, by omega⟩
      if s i then T.matrix ⟨i.1, by omega⟩ j else T.matrix r j

lemma OneShiftTower.flipChoice_def {k n : ℕ} (T : OneShiftTower k n) (s : Fin k → Bool) :
    T.flipChoice s = Matrix.of fun r j ↦
      if h : r.1 < k then
        let i : Fin k := ⟨r.1, h⟩
        if s i then T.matrix ⟨2 * k - 1 - i.1, by omega⟩ j else T.matrix r j
      else
        let i : Fin k := ⟨2 * k - 1 - r.1, by omega⟩
        if s i then T.matrix ⟨i.1, by omega⟩ j else T.matrix r j := rfl

@[simp] lemma OneShiftTower.flipChoice_apply {k n : ℕ} (T : OneShiftTower k n)
    (s : Fin k → Bool) (r : Fin (2 * k)) (j : Fin n) :
    T.flipChoice s r j =
      if h : r.1 < k then
        let i : Fin k := ⟨r.1, h⟩
        if s i then T.matrix ⟨2 * k - 1 - i.1, by omega⟩ j else T.matrix r j
      else
        let i : Fin k := ⟨2 * k - 1 - r.1, by omega⟩
        if s i then T.matrix ⟨i.1, by omega⟩ j else T.matrix r j := rfl

private lemma OneShiftTower.flipChoice_apply_lo {k n : ℕ} (T : OneShiftTower k n)
    (s : Fin k → Bool) (i : Fin k) (j : Fin n) :
    T.flipChoice s ⟨i.1, by omega⟩ j =
      if s i then T.matrix ⟨2 * k - 1 - i.1, by omega⟩ j else T.matrix ⟨i.1, by omega⟩ j := by
  rw [OneShiftTower.flipChoice_apply, dite_eq_left i.2]

private lemma OneShiftTower.flipChoice_apply_hi {k n : ℕ} (T : OneShiftTower k n)
    (s : Fin k → Bool) (i : Fin k) (j : Fin n) :
    T.flipChoice s ⟨2 * k - 1 - i.1, by omega⟩ j =
      if s i then T.matrix ⟨i.1, by omega⟩ j else T.matrix ⟨2 * k - 1 - i.1, by omega⟩ j := by
  have hnot : ¬ 2 * k - 1 - i.1 < k := by omega
  rw [OneShiftTower.flipChoice_apply, dite_eq_right hnot]
  dsimp only
  rw [mirror_mirror]
  simp only [nat_mirror_mirror]

lemma OneShiftTower.isZeroOneValued_flipChoice {k n : ℕ} (T : OneShiftTower k n)
    (s : Fin k → Bool) : (T.flipChoice s).IsZeroOneValued := by
  intro r j
  rw [OneShiftTower.flipChoice_apply]
  by_cases hr : r.1 < k
  · simp only [hr, ↓reduceDIte]
    split_ifs <;> exact T.isZeroOneValued _ _
  · simp only [hr, ↓reduceDIte]
    split_ifs <;> exact T.isZeroOneValued _ _

private lemma OneShiftTower.nested_mono {k n : ℕ} (T : OneShiftTower k n)
    {a b : Fin k} (hab : a ≤ b) :
    T.left b ≤ T.left a ∧ T.right a ≤ T.right b ∧
      (a < b → T.left b + 1 ≤ T.left a ∧ T.right a + 1 ≤ T.right b) := by
  have aux : ∀ d : ℕ, ∀ x y : Fin k, y.1 - x.1 = d → x ≤ y →
      T.left y ≤ T.left x ∧ T.right x ≤ T.right y ∧
        (x < y → T.left y + 1 ≤ T.left x ∧ T.right x + 1 ≤ T.right y) := by
    intro d
    induction d with
    | zero =>
      intro x y hd hle
      have heq : x = y := Fin.ext (by omega)
      subst heq
      exact ⟨le_rfl, le_rfl, fun hlt ↦ absurd hlt (lt_irrefl _)⟩
    | succ d ih =>
      intro x y hd hle
      have hx1 : x.1 + 1 < k := by omega
      let x' : Fin k := ⟨x.1 + 1, hx1⟩
      obtain ⟨hl, hr⟩ := T.nested x hx1
      obtain ⟨hsl, hsr, _⟩ :=
        ih x' y (by dsimp [x']; omega) (Fin.le_iff_val_le_val.mpr (by dsimp [x']; omega))
      dsimp only [x'] at hsl hsr
      exact ⟨by omega, by omega, fun _ ↦ ⟨by omega, by omega⟩⟩
  exact aux (b.1 - a.1) a b rfl hab

/-! ### 2. Convexity of `T.flipChoice s` and `T.matrix` -/

private def layerIdx {k : ℕ} (r : Fin (2 * k)) : Fin k :=
  if hr : r.1 < k then ⟨r.1, hr⟩ else ⟨2 * k - 1 - r.1, by omega⟩

private lemma ite_one_zero_eq_one_iff (P : Prop) [Decidable P] :
    ((if P then (1 : ℕ) else 0) = 1) ↔ P := by
  split_ifs with h <;> simp [h]

private lemma OneShiftTower.flipChoice_eq_one_iff {k n : ℕ} (T : OneShiftTower k n)
    (s : Fin k → Bool) (r : Fin (2 * k)) (j : Fin n) :
    T.flipChoice s r j = 1 ↔
      if xor (decide (k ≤ r.1)) (s (layerIdx r)) then
        T.left (layerIdx r) + 1 ≤ j.1 ∧ j.1 ≤ T.right (layerIdx r) + 1
      else
        T.left (layerIdx r) ≤ j.1 ∧ j.1 ≤ T.right (layerIdx r) := by
  by_cases hr : r.1 < k
  · let i : Fin k := ⟨r.1, hr⟩
    have hlayer : layerIdx r = i := dite_eq_left hr
    have hnot : ¬ k ≤ r.1 := not_le.mpr hr
    have hfl : T.flipChoice s r j =
        if s i then T.matrix ⟨2 * k - 1 - i.1, by omega⟩ j else T.matrix ⟨i.1, by omega⟩ j :=
      T.flipChoice_apply_lo s i j
    rw [hlayer, hfl]
    simp only [hnot, decide_false, Bool.false_xor]
    cases hs : s i
    · simp only [Bool.false_eq_true, ↓reduceIte, T.matrix_apply_lo i j, ite_one_zero_eq_one_iff]
    · simp only [↓reduceIte, T.matrix_apply_hi i j, ite_one_zero_eq_one_iff]
  · have hge : k ≤ r.1 := not_lt.mp hr
    let i : Fin k := ⟨2 * k - 1 - r.1, by omega⟩
    have hlayer : layerIdx r = i := dite_eq_right hr
    have hr_eq : r = ⟨2 * k - 1 - i.1, by omega⟩ := by ext; dsimp [i]; omega
    have hfl : T.flipChoice s r j =
        if s i then T.matrix ⟨i.1, by omega⟩ j else T.matrix ⟨2 * k - 1 - i.1, by omega⟩ j := by
      conv_lhs => rw [hr_eq]
      exact T.flipChoice_apply_hi s i j
    rw [hlayer, hfl]
    simp only [hge, decide_true, Bool.true_xor]
    cases hs : s i
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, T.matrix_apply_hi i j,
        ite_one_zero_eq_one_iff]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, T.matrix_apply_lo i j,
        ite_one_zero_eq_one_iff]

private lemma OneShiftTower.flipChoice_bounds_of_eq_one {k n : ℕ} (T : OneShiftTower k n)
    {s : Fin k → Bool} {r : Fin (2 * k)} {j : Fin n} (h : T.flipChoice s r j = 1) :
    T.left (layerIdx r) ≤ j.1 ∧ j.1 ≤ T.right (layerIdx r) + 1 := by
  rw [T.flipChoice_eq_one_iff] at h
  split_ifs at h <;> omega

private lemma OneShiftTower.flipChoice_eq_one_of_layer_lt {k n : ℕ} (T : OneShiftTower k n)
    (s : Fin k → Bool) {r₀ r : Fin (2 * k)} {j : Fin n} (hlt : layerIdx r₀ < layerIdx r)
    (hj : T.left (layerIdx r₀) ≤ j.1 ∧ j.1 ≤ T.right (layerIdx r₀) + 1) :
    T.flipChoice s r j = 1 := by
  have hm := (T.nested_mono hlt.le).2.2 hlt
  rw [T.flipChoice_eq_one_iff]
  split_ifs <;> exact ⟨by omega, by omega⟩

/-- Every sign-choice matrix `T.flipChoice s` is convex (`\ref{cor:convex-class-example}`). -/
theorem OneShiftTower.isConvex_flipChoice {k n : ℕ} (T : OneShiftTower k n) (s : Fin k → Bool) :
    IsConvex (T.flipChoice s) := by
  have hzo := T.isZeroOneValued_flipChoice s
  refine isConvex_mk hzo (fun r j₁ j₂ j₃ h12 h23 h1 h3 ↦ ?_)
    (fun j r₁ r₂ r₃ h12 h23 h1 h3 ↦ ?_)
  · rw [T.flipChoice_eq_one_iff] at h1 h3 ⊢
    split_ifs at h1 h3 ⊢ <;> exact ⟨le_trans (by omega) h12, le_trans h23 (by omega)⟩
  · by_cases hr2 : r₂.1 < k
    · have hr1 : r₁.1 < k := lt_of_le_of_lt h12 hr2
      by_cases heq : r₁ = r₂
      · rwa [← heq]
      · have hlt : layerIdx r₁ < layerIdx r₂ := Fin.lt_def.mpr (by
          simp only [layerIdx, hr1, hr2, ↓reduceDIte]
          exact lt_of_le_of_ne h12 (Fin.val_injective.ne heq))
        exact T.flipChoice_eq_one_of_layer_lt s hlt (T.flipChoice_bounds_of_eq_one h1)
    · have hge2 : k ≤ r₂.1 := not_lt.mp hr2
      have hr3 : ¬ r₃.1 < k := not_lt.mpr (hge2.trans h23)
      by_cases heq : r₂ = r₃
      · rwa [heq]
      · have hlt : layerIdx r₃ < layerIdx r₂ := Fin.lt_def.mpr (by
          simp only [layerIdx, hr2, hr3, ↓reduceDIte]
          have hlt23 : r₂.1 < r₃.1 := lt_of_le_of_ne h23 (Fin.val_injective.ne heq)
          omega)
        exact T.flipChoice_eq_one_of_layer_lt s hlt (T.flipChoice_bounds_of_eq_one h3)

/-- The base matrix `T.matrix` constructed from `T : OneShiftTower k n` is convex. -/
theorem OneShiftTower.isConvex {k n : ℕ} (T : OneShiftTower k n) : IsConvex T.matrix := by
  have h : T.matrix = T.flipChoice (fun _ ↦ false) := by
    ext r j
    rw [OneShiftTower.flipChoice_apply]
    split_ifs <;> rfl
  rw [h]
  exact T.isConvex_flipChoice _

/-! ### 3. Characterization and cardinality of the Ryser class $\mathcal{A}(R, S)$ -/

private lemma card_filter_between_fin (n a b : ℕ) (hab : a ≤ b) (hb : b < n) :
    (univ.filter (fun j : Fin n ↦ a ≤ j.1 ∧ j.1 ≤ b)).card = b + 1 - a := by
  have hset : univ.filter (fun j : Fin n ↦ a ≤ j.1 ∧ j.1 ≤ b) =
      Finset.Icc ⟨a, by omega⟩ ⟨b, hb⟩ := by
    ext j
    simp [Finset.mem_Icc, Fin.le_iff_val_le_val]
  rw [hset, Fin.card_Icc]

private lemma eq_one_of_le_one_of_sum_eq_card {α : Type*} (S : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ S, f x ≤ 1) (hsum : ∑ x ∈ S, f x = S.card) {x : α} (hx : x ∈ S) : f x = 1 := by
  classical
  by_contra hne
  have h0 : f x = 0 := by have := hf x hx; omega
  have hle := Finset.sum_le_sum (s := S.erase x) fun y hy ↦ hf y (Finset.mem_of_mem_erase hy)
  have hadd := Finset.add_sum_erase S f hx
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hx] at hle
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨x, hx⟩
  omega

private lemma colSum_eq_sum_pairs {k n : ℕ} (M : Matrix (Fin (2 * k)) (Fin n) ℕ) (j : Fin n) :
    M.colSum j = ∑ i : Fin k, (M ⟨i.1, by omega⟩ j + M ⟨2 * k - 1 - i.1, by omega⟩ j) := by
  let e : Fin k ⊕ Fin k ≃ Fin (2 * k) :=
    { toFun := Sum.elim (fun i ↦ ⟨i.1, by omega⟩) (fun i ↦ ⟨2 * k - 1 - i.1, by omega⟩)
      invFun := fun r ↦
        if h : r.1 < k then Sum.inl ⟨r.1, h⟩ else Sum.inr ⟨2 * k - 1 - r.1, by omega⟩
      left_inv := by
        rintro (i | i)
        · simp [i.2]
        · have hnot : ¬ 2 * k - 1 - i.1 < k := by omega
          simp [hnot, mirror_mirror]
      right_inv := by
        intro r
        by_cases h : r.1 < k
        · simp [h]
        · simp only [h, ↓reduceDIte]; exact Fin.ext (by dsimp; omega) }
  rw [Matrix.colSum_apply, ← Equiv.sum_comp e, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  rfl

private lemma OneShiftTower.rowSum_lo {k n : ℕ} (T : OneShiftTower k n) (i : Fin k) :
    T.matrix.rowSum ⟨i.1, by omega⟩ = T.right i + 1 - T.left i := by
  rw [rowSum_eq_card_filter T.isZeroOneValued]
  have hset : univ.filter (fun j : Fin n ↦ T.matrix ⟨i.1, by omega⟩ j = 1) =
      univ.filter (fun j : Fin n ↦ T.left i ≤ j.1 ∧ j.1 ≤ T.right i) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, T.matrix_apply_lo]
    split_ifs with hc <;> simp [hc]
  have hlt := T.lt_right i
  have hr := T.right_succ_lt i
  rw [hset, card_filter_between_fin n (T.left i) (T.right i) hlt.le (by omega)]

private lemma OneShiftTower.rowSum_hi {k n : ℕ} (T : OneShiftTower k n) (i : Fin k) :
    T.matrix.rowSum ⟨2 * k - 1 - i.1, by omega⟩ = T.right i + 1 - T.left i := by
  rw [rowSum_eq_card_filter T.isZeroOneValued]
  have hset : univ.filter (fun j : Fin n ↦ T.matrix ⟨2 * k - 1 - i.1, by omega⟩ j = 1) =
      univ.filter (fun j : Fin n ↦ T.left i + 1 ≤ j.1 ∧ j.1 ≤ T.right i + 1) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, T.matrix_apply_hi]
    split_ifs with hc
    · exact iff_of_true rfl hc
    · exact iff_of_false (by decide) hc
  have hlt := T.lt_right i
  have hr := T.right_succ_lt i
  rw [hset, card_filter_between_fin n (T.left i + 1) (T.right i + 1) (by omega) hr]
  omega

private lemma OneShiftTower.flipChoice_mem_zeroOneClass {k n : ℕ} (T : OneShiftTower k n)
    (s : Fin k → Bool) : T.flipChoice s ∈ zeroOneClass T.matrix.rowSum T.matrix.colSum := by
  refine ⟨T.isZeroOneValued_flipChoice s, ?_, ?_⟩
  · ext r
    by_cases hr : r.1 < k
    · let i : Fin k := ⟨r.1, hr⟩
      have hr_eq : r = ⟨i.1, by omega⟩ := rfl
      rw [hr_eq, Matrix.rowSum_apply, Matrix.rowSum_apply]
      cases hs : s i
      · exact Finset.sum_congr rfl fun j _ ↦ by
          have hfl := T.flipChoice_apply_lo s i j
          simp only [hfl, hs, Bool.false_eq_true, ↓reduceIte]
      · calc ∑ j : Fin n, T.flipChoice s ⟨i.1, by omega⟩ j
            = ∑ j : Fin n, T.matrix ⟨2 * k - 1 - i.1, by omega⟩ j :=
                Finset.sum_congr rfl fun j _ ↦ by
                  have hfl := T.flipChoice_apply_lo s i j
                  simp only [hfl, hs, ↓reduceIte]
          _ = T.matrix.rowSum ⟨2 * k - 1 - i.1, by omega⟩ := (Matrix.rowSum_apply _ _).symm
          _ = T.matrix.rowSum ⟨i.1, by omega⟩ := by
                rw [T.rowSum_hi i, T.rowSum_lo i]
          _ = ∑ j : Fin n, T.matrix ⟨i.1, by omega⟩ j := Matrix.rowSum_apply _ _
    · let i : Fin k := ⟨2 * k - 1 - r.1, by omega⟩
      have hr_eq : r = ⟨2 * k - 1 - i.1, by omega⟩ := by ext; dsimp [i]; omega
      rw [hr_eq, Matrix.rowSum_apply, Matrix.rowSum_apply]
      cases hs : s i
      · exact Finset.sum_congr rfl fun j _ ↦ by rw [T.flipChoice_apply_hi, hs]; rfl
      · calc ∑ j : Fin n, T.flipChoice s ⟨2 * k - 1 - i.1, by omega⟩ j
            = ∑ j : Fin n, T.matrix ⟨i.1, by omega⟩ j :=
                Finset.sum_congr rfl fun j _ ↦ by rw [T.flipChoice_apply_hi, hs]; rfl
          _ = T.matrix.rowSum ⟨i.1, by omega⟩ := (Matrix.rowSum_apply _ _).symm
          _ = T.matrix.rowSum ⟨2 * k - 1 - i.1, by omega⟩ := by
                rw [T.rowSum_lo i, T.rowSum_hi i]
          _ = ∑ j : Fin n, T.matrix ⟨2 * k - 1 - i.1, by omega⟩ j := Matrix.rowSum_apply _ _
  · ext j
    rw [colSum_eq_sum_pairs, colSum_eq_sum_pairs]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [T.flipChoice_apply_lo, T.flipChoice_apply_hi]
    cases s i <;> simp [add_comm]

private lemma OneShiftTower.flipChoice_injective {k n : ℕ} (T : OneShiftTower k n) :
    Function.Injective T.flipChoice := by
  intro s₁ s₂ heq
  ext i
  have hL : T.left i < n := by have := T.lt_right i; have := T.right_succ_lt i; omega
  have hval := congrArg
    (fun M : Matrix (Fin (2 * k)) (Fin n) ℕ ↦ M ⟨i.1, by omega⟩ ⟨T.left i, hL⟩) heq
  rw [T.flipChoice_apply_lo, T.flipChoice_apply_lo, T.matrix_apply_lo, T.matrix_apply_hi] at hval
  have hlt := T.lt_right i
  cases hs1 : s₁ i <;> cases hs2 : s₂ i <;> simp_all <;> omega

private lemma OneShiftTower.prefix_col_sum_eq_one {k n : ℕ} (T : OneShiftTower k n)
    (i : Fin k) (j : Fin n) (hj : j.1 = T.left i ∨ j.1 = T.right i + 1) :
    (∑ i' : Fin k, if i'.1 ≤ i.1 then
      T.matrix ⟨i'.1, by omega⟩ j + T.matrix ⟨2 * k - 1 - i'.1, by omega⟩ j else 0) = 1 := by
  rw [Finset.sum_eq_single i]
  · simp only [le_rfl, ↓reduceIte, T.matrix_apply_lo, T.matrix_apply_hi]
    have hlt := T.lt_right i
    rcases hj with h | h <;> simp [h, hlt.le]
  · intro i' _ hne
    split_ifs with hle
    · have hlt : i' < i := lt_of_le_of_ne hle hne
      have hm := (T.nested_mono hlt.le).2.2 hlt
      rw [T.matrix_apply_lo, T.matrix_apply_hi]
      have h1 : ¬ (T.left i' ≤ j.1 ∧ j.1 ≤ T.right i') := by omega
      have h2 : ¬ (T.left i' + 1 ≤ j.1 ∧ j.1 ≤ T.right i' + 1) := by omega
      simp only [h1, h2, ↓reduceIte, add_zero]
    · rfl
  · intro h; exact absurd (mem_univ i) h

private lemma OneShiftTower.pair_row_eq_of_boundary {k n : ℕ} (T : OneShiftTower k n)
    (i : Fin k) {B : Matrix (Fin (2 * k)) (Fin n) ℕ}
    (h_out : ∀ j : Fin n, j.1 < T.left i ∨ T.right i + 1 < j.1 →
      B ⟨i.1, by omega⟩ j = 0 ∧ B ⟨2 * k - 1 - i.1, by omega⟩ j = 0)
    (h_mid : ∀ j : Fin n, T.left i + 1 ≤ j.1 → j.1 ≤ T.right i →
      B ⟨i.1, by omega⟩ j = 1 ∧ B ⟨2 * k - 1 - i.1, by omega⟩ j = 1)
    {a b c d : ℕ}
    (ha : B ⟨i.1, by omega⟩ ⟨T.left i, by
        have := T.lt_right i; have := T.right_succ_lt i; omega⟩ = a)
    (hb : B ⟨i.1, by omega⟩ ⟨T.right i + 1, T.right_succ_lt i⟩ = b)
    (hc : B ⟨2 * k - 1 - i.1, by omega⟩ ⟨T.left i, by
        have := T.lt_right i; have := T.right_succ_lt i; omega⟩ = c)
    (hd : B ⟨2 * k - 1 - i.1, by omega⟩ ⟨T.right i + 1, T.right_succ_lt i⟩ = d)
    (h_vals : (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨ (a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 0)) :
    (∀ j : Fin n, B ⟨i.1, by omega⟩ j = T.matrix ⟨i.1, by omega⟩ j ∧
      B ⟨2 * k - 1 - i.1, by omega⟩ j = T.matrix ⟨2 * k - 1 - i.1, by omega⟩ j) ∨
    (∀ j : Fin n, B ⟨i.1, by omega⟩ j = T.matrix ⟨2 * k - 1 - i.1, by omega⟩ j ∧
      B ⟨2 * k - 1 - i.1, by omega⟩ j = T.matrix ⟨i.1, by omega⟩ j) := by
  have hlt := T.lt_right i
  have hL : T.left i < n := by have := T.right_succ_lt i; omega
  have hR := T.right_succ_lt i
  have hcase : ∀ j : Fin n,
      (j.1 = T.left i → (B ⟨i.1, by omega⟩ j = a ∧ B ⟨2 * k - 1 - i.1, by omega⟩ j = c)) ∧
      (j.1 = T.right i + 1 →
        (B ⟨i.1, by omega⟩ j = b ∧ B ⟨2 * k - 1 - i.1, by omega⟩ j = d)) := by
    intro j
    refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
    · have hjeq : j = ⟨T.left i, hL⟩ := Fin.ext hj
      subst hjeq; exact ⟨ha, hc⟩
    · have hjeq : j = ⟨T.right i + 1, hR⟩ := Fin.ext hj
      subst hjeq; exact ⟨hb, hd⟩
  rcases h_vals with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · left
    intro j
    rw [T.matrix_apply_lo, T.matrix_apply_hi]
    by_cases hjL : j.1 = T.left i
    · have := (hcase j).1 hjL
      simp [this.1, this.2, hjL, show ¬ (T.left i + 1 ≤ T.left i) by omega, hlt.le]
    · by_cases hjR : j.1 = T.right i + 1
      · have := (hcase j).2 hjR
        simp [this.1, this.2, hjR, show ¬ (T.right i + 1 ≤ T.right i) by omega,
          show T.left i + 1 ≤ T.right i + 1 by omega]
      · by_cases hmid : T.left i + 1 ≤ j.1 ∧ j.1 ≤ T.right i
        · obtain ⟨hm1, hm2⟩ := h_mid j hmid.1 hmid.2
          simp [hm1, hm2, hmid.1, hmid.2, show T.left i ≤ j.1 by omega,
            show j.1 ≤ T.right i + 1 by omega]
        · obtain ⟨ho1, ho2⟩ := h_out j (by omega)
          have h1 : ¬ (T.left i ≤ j.1 ∧ j.1 ≤ T.right i) := by omega
          have h2 : ¬ (T.left i + 1 ≤ j.1 ∧ j.1 ≤ T.right i + 1) := by omega
          simp only [ho1, ho2, h1, h2, ↓reduceIte, and_self]
  · right
    intro j
    rw [T.matrix_apply_lo, T.matrix_apply_hi]
    by_cases hjL : j.1 = T.left i
    · have := (hcase j).1 hjL
      simp [this.1, this.2, hjL, show ¬ (T.left i + 1 ≤ T.left i) by omega, hlt.le]
    · by_cases hjR : j.1 = T.right i + 1
      · have := (hcase j).2 hjR
        simp [this.1, this.2, hjR, show ¬ (T.right i + 1 ≤ T.right i) by omega,
          show T.left i + 1 ≤ T.right i + 1 by omega]
      · by_cases hmid : T.left i + 1 ≤ j.1 ∧ j.1 ≤ T.right i
        · obtain ⟨hm1, hm2⟩ := h_mid j hmid.1 hmid.2
          simp [hm1, hm2, hmid.1, hmid.2, show T.left i ≤ j.1 by omega,
            show j.1 ≤ T.right i + 1 by omega]
        · obtain ⟨ho1, ho2⟩ := h_out j (by omega)
          have h1 : ¬ (T.left i ≤ j.1 ∧ j.1 ≤ T.right i) := by omega
          have h2 : ¬ (T.left i + 1 ≤ j.1 ∧ j.1 ≤ T.right i + 1) := by omega
          simp only [ho1, ho2, h1, h2, ↓reduceIte, and_self]

private lemma OneShiftTower.pair_cases_of_mem_zeroOneClass {k n : ℕ} (T : OneShiftTower k n)
    {B : Matrix (Fin (2 * k)) (Fin n) ℕ}
    (hB : B ∈ zeroOneClass T.matrix.rowSum T.matrix.colSum) :
    ∀ i : Fin k,
      (∀ j : Fin n, B ⟨i.1, by omega⟩ j = T.matrix ⟨i.1, by omega⟩ j ∧
        B ⟨2 * k - 1 - i.1, by omega⟩ j = T.matrix ⟨2 * k - 1 - i.1, by omega⟩ j) ∨
      (∀ j : Fin n, B ⟨i.1, by omega⟩ j = T.matrix ⟨2 * k - 1 - i.1, by omega⟩ j ∧
        B ⟨2 * k - 1 - i.1, by omega⟩ j = T.matrix ⟨i.1, by omega⟩ j) := by
  obtain ⟨hBzo, hBR, hBS⟩ := hB
  have hrev : ∀ t : ℕ, t ≤ k → ∀ i : Fin k, k - t ≤ i.1 →
      (∀ j : Fin n, B ⟨i.1, by omega⟩ j = T.matrix ⟨i.1, by omega⟩ j ∧
        B ⟨2 * k - 1 - i.1, by omega⟩ j = T.matrix ⟨2 * k - 1 - i.1, by omega⟩ j) ∨
      (∀ j : Fin n, B ⟨i.1, by omega⟩ j = T.matrix ⟨2 * k - 1 - i.1, by omega⟩ j ∧
        B ⟨2 * k - 1 - i.1, by omega⟩ j = T.matrix ⟨i.1, by omega⟩ j) := by
    intro t
    induction t with
    | zero => intro _ i hi; omega
    | succ t ih =>
      intro htk i hit
      by_cases hprev : k - t ≤ i.1
      · exact ih (Nat.le_of_succ_le htk) i hprev
      · have hi_eq : i.1 = k - (t + 1) := by omega
        have hhigher : ∀ i' : Fin k, i < i' → ∀ j : Fin n,
            B ⟨i'.1, by omega⟩ j + B ⟨2 * k - 1 - i'.1, by omega⟩ j =
            T.matrix ⟨i'.1, by omega⟩ j + T.matrix ⟨2 * k - 1 - i'.1, by omega⟩ j := by
          intro i' hi' j
          rcases ih (Nat.le_of_succ_le htk) i' (by have : i.1 < i'.1 := hi'; omega) with h | h
          · rw [(h j).1, (h j).2]
          · rw [(h j).1, (h j).2, add_comm]
        let r1 : Fin (2 * k) := ⟨i.1, by omega⟩
        let r2 : Fin (2 * k) := ⟨2 * k - 1 - i.1, by omega⟩
        have hsub_col : ∀ j : Fin n,
            (∑ i' : Fin k, if i'.1 ≤ i.1 then
              B ⟨i'.1, by omega⟩ j + B ⟨2 * k - 1 - i'.1, by omega⟩ j else 0) =
            (∑ i' : Fin k, if i'.1 ≤ i.1 then
              T.matrix ⟨i'.1, by omega⟩ j + T.matrix ⟨2 * k - 1 - i'.1, by omega⟩ j else 0) := by
          intro j
          have hcs := congrFun hBS j
          rw [colSum_eq_sum_pairs B j, colSum_eq_sum_pairs T.matrix j] at hcs
          have hsplit : ∀ M : Matrix (Fin (2 * k)) (Fin n) ℕ,
              (∑ i' : Fin k, (M ⟨i'.1, by omega⟩ j + M ⟨2 * k - 1 - i'.1, by omega⟩ j)) =
              (∑ i' : Fin k, if i'.1 ≤ i.1 then
                M ⟨i'.1, by omega⟩ j + M ⟨2 * k - 1 - i'.1, by omega⟩ j else 0) +
              (∑ i' : Fin k, if ¬ i'.1 ≤ i.1 then
                M ⟨i'.1, by omega⟩ j + M ⟨2 * k - 1 - i'.1, by omega⟩ j else 0) := by
            intro M
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i' _ ↦ by split_ifs <;> omega
          rw [hsplit B, hsplit T.matrix] at hcs
          have htail : (∑ i' : Fin k, if ¬ i'.1 ≤ i.1 then
                B ⟨i'.1, by omega⟩ j + B ⟨2 * k - 1 - i'.1, by omega⟩ j else 0) =
              (∑ i' : Fin k, if ¬ i'.1 ≤ i.1 then
                T.matrix ⟨i'.1, by omega⟩ j + T.matrix ⟨2 * k - 1 - i'.1, by omega⟩ j else 0) :=
            Finset.sum_congr rfl fun i' _ ↦ by
              split_ifs with hgt
              · rfl
              · exact hhigher i' (Fin.lt_def.mpr (not_le.mp hgt)) j
          rw [htail] at hcs
          omega
        have hB_out : ∀ j : Fin n, j.1 < T.left i ∨ T.right i + 1 < j.1 →
            B r1 j = 0 ∧ B r2 j = 0 := by
          intro j hj_out
          have hzero : (∑ i' : Fin k, if i'.1 ≤ i.1 then
              T.matrix ⟨i'.1, by omega⟩ j + T.matrix ⟨2 * k - 1 - i'.1, by omega⟩ j else 0) =
              0 := by
            refine Finset.sum_eq_zero fun i' _ ↦ ?_
            split_ifs with hle
            · have hm := T.nested_mono (Fin.le_iff_val_le_val.mpr hle)
              rw [T.matrix_apply_lo, T.matrix_apply_hi]
              have h1 : ¬ (T.left i' ≤ j.1 ∧ j.1 ≤ T.right i') := by omega
              have h2 : ¬ (T.left i' + 1 ≤ j.1 ∧ j.1 ≤ T.right i' + 1) := by omega
              simp only [h1, h2, ↓reduceIte, add_zero]
            · rfl
          have hBs := hsub_col j
          rw [hzero] at hBs
          have hterm := Finset.single_le_sum (f := fun i' : Fin k ↦ if i'.1 ≤ i.1 then
              B ⟨i'.1, by omega⟩ j + B ⟨2 * k - 1 - i'.1, by omega⟩ j else 0)
            (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
          simp only [le_rfl, ↓reduceIte] at hterm
          dsimp only [r1, r2]
          omega
        let L := T.left i
        let R' := T.right i
        have hL_lt : L < R' := T.lt_right i
        have hR_lt : R' + 1 < n := T.right_succ_lt i
        have hbd_sum1 : ∀ j : Fin n, j.1 = L ∨ j.1 = R' + 1 → B r1 j + B r2 j ≤ 1 := by
          intro j hj
          have hBs := hsub_col j
          rw [T.prefix_col_sum_eq_one i j hj] at hBs
          have hterm := Finset.single_le_sum (f := fun i' : Fin k ↦ if i'.1 ≤ i.1 then
              B ⟨i'.1, by omega⟩ j + B ⟨2 * k - 1 - i'.1, by omega⟩ j else 0)
            (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
          simp only [le_rfl, ↓reduceIte] at hterm
          exact hterm.trans hBs.le
        have hL_sum1 := hbd_sum1 ⟨L, by omega⟩ (Or.inl rfl)
        have hR_sum1 := hbd_sum1 ⟨R' + 1, hR_lt⟩ (Or.inr rfl)
        let Smid : Finset (Fin n) := univ.filter (fun j : Fin n ↦ L + 1 ≤ j.1 ∧ j.1 ≤ R')
        have hSmid_card : Smid.card = R' - L := by
          rw [card_filter_between_fin n (L + 1) R' (by omega) (by omega)]
          omega
        have hsplit_row : ∀ r : Fin (2 * k), r = r1 ∨ r = r2 →
            B.rowSum r = B r ⟨L, by omega⟩ + B r ⟨R' + 1, hR_lt⟩ + ∑ j ∈ Smid, B r j := by
          intro r hr_or
          have h12_eq : B.rowSum r =
              ∑ j ∈ univ.filter (fun j : Fin n ↦ L ≤ j.1 ∧ j.1 ≤ R' + 1), B r j := by
            rw [Matrix.rowSum_apply]
            refine (Finset.sum_subset (subset_univ _) fun j _ hnj ↦ ?_).symm
            simp only [mem_filter, mem_univ, true_and] at hnj
            rcases hr_or with rfl | rfl
            · exact (hB_out j (by omega)).1
            · exact (hB_out j (by omega)).2
          rw [h12_eq]
          have hpart : univ.filter (fun j : Fin n ↦ L ≤ j.1 ∧ j.1 ≤ R' + 1) =
              insert ⟨L, by omega⟩ (insert ⟨R' + 1, hR_lt⟩ Smid) := by
            ext j
            simp only [Smid, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
            omega
          have hmem1 : (⟨L, by omega⟩ : Fin n) ∉ insert ⟨R' + 1, hR_lt⟩ Smid := by
            simp only [Smid, mem_insert, mem_filter, mem_univ, true_and, Fin.ext_iff]; omega
          have hmem2 : (⟨R' + 1, hR_lt⟩ : Fin n) ∉ Smid := by
            simp only [Smid, mem_filter, mem_univ, true_and]; omega
          rw [hpart, Finset.sum_insert hmem1, Finset.sum_insert hmem2, add_assoc]
        have hmid_le : ∀ r : Fin (2 * k), ∑ j ∈ Smid, B r j ≤ R' - L := by
          intro r
          have hle := Finset.sum_le_sum (s := Smid) fun j _ ↦ entry_le_one hBzo r j
          simp only [Finset.sum_const, smul_eq_mul, mul_one, hSmid_card] at hle
          exact hle
        have hsr1 := hsplit_row r1 (Or.inl rfl)
        have hsr2 := hsplit_row r2 (Or.inr rfl)
        have hBR1 : B.rowSum r1 = R' + 1 - L := by
          rw [congrFun hBR r1]; exact T.rowSum_lo i
        have hBR2 : B.rowSum r2 = R' + 1 - L := by
          rw [congrFun hBR r2]; exact T.rowSum_hi i
        have hm1 := hmid_le r1
        have hm2 := hmid_le r2
        have hmid_eq1 : ∑ j ∈ Smid, B r1 j = R' - L := by omega
        have hmid_eq2 : ∑ j ∈ Smid, B r2 j = R' - L := by omega
        have hmid_all : ∀ j : Fin n, L + 1 ≤ j.1 → j.1 ≤ R' → B r1 j = 1 ∧ B r2 j = 1 := by
          intro j hj1 hj2
          have hjmem : j ∈ Smid := mem_filter.mpr ⟨mem_univ j, hj1, hj2⟩
          exact ⟨eq_one_of_le_one_of_sum_eq_card Smid (B r1) (fun x _ ↦ entry_le_one hBzo r1 x)
              (hmid_eq1.trans hSmid_card.symm) hjmem,
            eq_one_of_le_one_of_sum_eq_card Smid (B r2) (fun x _ ↦ entry_le_one hBzo r2 x)
              (hmid_eq2.trans hSmid_card.symm) hjmem⟩
        refine T.pair_row_eq_of_boundary i hB_out hmid_all rfl rfl rfl rfl ?_
        dsimp only [r1, r2, L, R'] at *
        rcases hBzo ⟨i.1, by omega⟩ ⟨T.left i, by omega⟩ with hL0 | hL1
        · right; omega
        · left; omega
  exact fun i ↦ hrev k le_rfl i (by omega)

private lemma OneShiftTower.eq_flipChoice_of_pair_cases {k n : ℕ} (T : OneShiftTower k n)
    {B : Matrix (Fin (2 * k)) (Fin n) ℕ}
    (hpairs : ∀ i : Fin k,
      (∀ j : Fin n, B ⟨i.1, by omega⟩ j = T.matrix ⟨i.1, by omega⟩ j ∧
        B ⟨2 * k - 1 - i.1, by omega⟩ j = T.matrix ⟨2 * k - 1 - i.1, by omega⟩ j) ∨
      (∀ j : Fin n, B ⟨i.1, by omega⟩ j = T.matrix ⟨2 * k - 1 - i.1, by omega⟩ j ∧
        B ⟨2 * k - 1 - i.1, by omega⟩ j = T.matrix ⟨i.1, by omega⟩ j)) :
    ∃ s : Fin k → Bool, B = T.flipChoice s := by
  let s : Fin k → Bool := fun i ↦
    if B ⟨i.1, by omega⟩
        ⟨T.left i, by have := T.lt_right i; have := T.right_succ_lt i; omega⟩ =
        T.matrix ⟨i.1, by omega⟩
          ⟨T.left i, by have := T.lt_right i; have := T.right_succ_lt i; omega⟩ then
      false
    else
      true
  refine ⟨s, ?_⟩
  ext r j
  have hrow : ∀ i : Fin k,
      B ⟨i.1, by omega⟩ j = T.flipChoice s ⟨i.1, by omega⟩ j ∧
      B ⟨2 * k - 1 - i.1, by omega⟩ j = T.flipChoice s ⟨2 * k - 1 - i.1, by omega⟩ j := by
    intro i
    have hL : T.left i < n := by have := T.lt_right i; have := T.right_succ_lt i; omega
    have h1_L : T.matrix ⟨i.1, by omega⟩ ⟨T.left i, hL⟩ = 1 := by
      rw [T.matrix_apply_lo]; simp [(T.lt_right i).le]
    have h2_L : T.matrix ⟨2 * k - 1 - i.1, by omega⟩ ⟨T.left i, hL⟩ = 0 := by
      rw [T.matrix_apply_hi]; simp
    rw [T.flipChoice_apply_lo, T.flipChoice_apply_hi]
    rcases hpairs i with h | h
    · have hs : s i = false := by simp [s, (h ⟨T.left i, hL⟩).1]
      simp [hs, (h j).1, (h j).2]
    · have hs : s i = true := by
        dsimp only [s]
        rw [(h ⟨T.left i, hL⟩).1, h2_L, h1_L]
        decide
      simp [hs, (h j).1, (h j).2]
  by_cases hr : r.1 < k
  · exact (hrow ⟨r.1, hr⟩).1
  · let i : Fin k := ⟨2 * k - 1 - r.1, by omega⟩
    have hr_eq : r = ⟨2 * k - 1 - i.1, by omega⟩ := by ext; dsimp [i]; omega
    rw [hr_eq]
    exact (hrow i).2

private lemma OneShiftTower.zeroOneClass_eq_range_flipChoice {k n : ℕ} (T : OneShiftTower k n) :
    zeroOneClass T.matrix.rowSum T.matrix.colSum = Set.range T.flipChoice := by
  ext B
  constructor
  · intro hB
    obtain ⟨s, hs⟩ := T.eq_flipChoice_of_pair_cases (T.pair_cases_of_mem_zeroOneClass hB)
    exact ⟨s, hs.symm⟩
  · rintro ⟨s, rfl⟩
    exact T.flipChoice_mem_zeroOneClass s

/-- **Corollary (`\ref{cor:convex-class-example}`, convex-class):** The Ryser class
$\mathcal{A}(R(A), S(A))$ of `T.matrix` is a convex-class. -/
theorem OneShiftTower.isConvexClass {k n : ℕ} (T : OneShiftTower k n) :
    IsConvexClass T.matrix.rowSum T.matrix.colSum := by
  rw [isConvexClass_iff, T.zeroOneClass_eq_range_flipChoice]
  rintro _ ⟨s, rfl⟩
  exact T.isConvex_flipChoice s

/-- **Corollary (`\ref{cor:convex-class-example}`, cardinality and positive column sums):**
The convex-class constructed from `T : OneShiftTower k n` has cardinality `2 ^ k`, and every column
sum is positive when `0 < k`. -/
theorem OneShiftTower.card_zeroOneClass {k n : ℕ} (T : OneShiftTower k n) :
    (zeroOneClass T.matrix.rowSum T.matrix.colSum).ncard = 2 ^ k ∧
    (0 < k → ∀ j : Fin n, 0 < T.matrix.colSum j) := by
  constructor
  · rw [T.zeroOneClass_eq_range_flipChoice, Set.ncard_range_of_injective T.flipChoice_injective,
      Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  · intro hk j
    obtain ⟨h0, hn⟩ := T.noZeroCols hk
    let ilast : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
    have h0' : T.left ilast = 0 := h0
    have hn' : T.right ilast + 1 + 1 = n := hn
    have hjlt := j.isLt
    rw [colSum_eq_card_filter T.isZeroOneValued, Finset.card_pos]
    by_cases hj : j.1 ≤ T.right ilast
    · refine ⟨⟨ilast.1, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      rw [T.matrix_apply_lo]
      have hc : T.left ilast ≤ j.1 ∧ j.1 ≤ T.right ilast := ⟨by omega, hj⟩
      simp [hc]
    · refine ⟨⟨2 * k - 1 - ilast.1, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      rw [T.matrix_apply_hi]
      have hlt := T.lt_right ilast
      have hc : T.left ilast + 1 ≤ j.1 ∧ j.1 ≤ T.right ilast + 1 := ⟨by omega, by omega⟩
      simp [hc]

/-- For `0 < k`, `T.matrix` has no zero lines (every row sum and every column sum is
positive). -/
theorem OneShiftTower.hasNoZeroLines {k n : ℕ} (T : OneShiftTower k n) (hk : 0 < k) :
    HasNoZeroLines T.matrix := by
  refine ⟨fun r ↦ ?_, T.card_zeroOneClass.2 hk⟩
  by_cases hr : r.1 < k
  · let i : Fin k := ⟨r.1, hr⟩
    have hr_eq : r = ⟨i.1, by omega⟩ := rfl
    rw [hr_eq, T.rowSum_lo i]
    have hlt := T.lt_right i
    omega
  · let i : Fin k := ⟨2 * k - 1 - r.1, by omega⟩
    have hr_eq : r = ⟨2 * k - 1 - i.1, by omega⟩ := by ext; dsimp [i]; omega
    rw [hr_eq, T.rowSum_hi i]
    have hlt := T.lt_right i
    omega

/-! ### 4. Universal inhabitation witness (`k ≥ 1`) and concrete `k = 2` verification -/

/-- Explicit `2k × (2k + 1)` nested 1-shift tower with `left i := k - 1 - i` and
`right i := k + i`, witnessing non-vacuity of `OneShiftTower k (2 * k + 1)` for all `k ≥ 1`. -/
@[expose] def OneShiftTower.standard (k : ℕ) (hk : 0 < k) : OneShiftTower k (2 * k + 1) where
  left i := k - 1 - i.1
  right i := k + i.1
  lt_right i := by omega
  right_succ_lt i := by omega
  nested i hi := by dsimp; omega
  noZeroCols _ := by dsimp; constructor <;> omega

@[simp] lemma OneShiftTower.standard_left {k : ℕ} (hk : 0 < k) (i : Fin k) :
    (OneShiftTower.standard k hk).left i = k - 1 - i.1 := rfl

@[simp] lemma OneShiftTower.standard_right {k : ℕ} (hk : 0 < k) (i : Fin k) :
    (OneShiftTower.standard k hk).right i = k + i.1 := rfl

/-- For every `k ≥ 1`, `OneShiftTower.standard k hk` constructs an explicit `2k × (2k + 1)`
convex `{0, 1}`-matrix with no zero lines (`HasNoZeroLines T.matrix`, i.e., positive row and
column sums) whose Ryser class is a convex-class of cardinality `2 ^ k`. -/
theorem OneShiftTower.standard_convexClass (k : ℕ) (hk : 0 < k) :
    let T := OneShiftTower.standard k hk
    IsConvex T.matrix ∧ IsConvexClass T.matrix.rowSum T.matrix.colSum ∧
      (zeroOneClass T.matrix.rowSum T.matrix.colSum).ncard = 2 ^ k ∧
      HasNoZeroLines T.matrix := by
  let T := OneShiftTower.standard k hk
  exact ⟨T.isConvex, T.isConvexClass, T.card_zeroOneClass.1, T.hasNoZeroLines hk⟩

/-- Concrete `k = 2` verification (`4 × 5` matrix): checks exact matrix entries, convexity of all
four `flipChoice` matrices by kernel reduction (`decide`), `IsConvexClass`, and `ncard = 4`. -/
theorem convexClass_card_four_witness :
    let T := OneShiftTower.standard 2 (by decide)
    T.matrix = Matrix.of (fun (i : Fin 4) (j : Fin 5) ↦
      match i.1, j.1 with
      | 0, 1 | 0, 2 => 1
      | 1, 0 | 1, 1 | 1, 2 | 1, 3 => 1
      | 2, 1 | 2, 2 | 2, 3 | 2, 4 => 1
      | 3, 2 | 3, 3 => 1
      | _, _ => 0) ∧
    (∀ s : Fin 2 → Bool, IsConvex (T.flipChoice s)) ∧
    IsConvexClass T.matrix.rowSum T.matrix.colSum ∧
    (zeroOneClass T.matrix.rowSum T.matrix.colSum).ncard = 4 ∧
    (∀ j : Fin 5, 0 < T.matrix.colSum j) := by
  let T := OneShiftTower.standard 2 (by decide)
  refine ⟨by decide, by decide, T.isConvexClass, ?_, by decide⟩
  simpa using T.card_zeroOneClass.1

end Papers.arxiv_2101_04148
