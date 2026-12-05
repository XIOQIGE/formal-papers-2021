module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Casteels, "Scaffoldings of Totally
   Positive Matrices and Line Insertion", arXiv:2109.06369, https://arxiv.org/abs/2109.06369.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.TotalPositivity.PartialTotalPositivity
public import Papers.arxiv_2109_06369.GammaTurns

/-!
# Cauchon's Algorithm and the $\Gamma$-Scaffolding Bijection (`arXiv:2109.06369v1`)

This module formalizes Section 3.3 of Karel Casteels, *Scaffoldings of Totally Positive Matrices
and Line Insertion* (`arXiv:2109.06369v1`): Cauchon's deleting derivations algorithm on explicit
examples and early stabilization, the Adm–Garloff positivity and partial total positivity theorem,
the path-deletion formula for intermediate Cauchon matrices of a $\Gamma$-scaffolding `X(T)`,
and the bijection between entrywise positive matrices and totally positive matrices via
`gammaScaffoldingMatrix` and `Matrix.cauchonOutput`.

## Main declarations

* Example & stabilization: `cauchonOutput_eq_cauchonAt_pred_mul`,
  `cauchonOutput_eq_cauchonMatrix_one_zero`, `cauchonMatrix_example1X_one_one`,
  `cauchonMatrix_example1X_one_zero`, `cauchonOutput_example1X`.
* Positivity & partial total positivity: `cauchonAt_isPositiveMatrix`,
  `cauchonMatrix_isPositiveMatrix`, `cauchonOutput_isPositiveMatrix`,
  `cauchonMatrix_partialTP`, `cauchonMatrix_partialTP_revIdx`.
* Path deletion: `hasAllLTurnsGe`, `hasAllLTurnsGe_def`,
  `cauchonAt_gammaScaffoldingMatrix_eq_sum`, `cauchonMatrix_gammaScaffoldingMatrix_eq_sum`,
  `cauchonOutput_gammaScaffoldingMatrix`.
* Scaffolding bijection: `gammaScaffoldingMatrix_isTotallyPositive`,
  `gammaScaffoldingMatrix_cauchonOutput`, `gammaScaffolding_eq_cauchonOutput_of_eq`,
  `gammaScaffoldingMatrix_bijOn`, `isTotallyPositive_iff_exists_gammaScaffolding`.

## Source correspondence

* `casteels1.tex` (`arXiv:2109.06369v1`), Section 3.3:
  - Example 3.10 & early stabilization (`m ≥ 2`): `cauchonMatrix_example1X_one_one`,
    `cauchonMatrix_example1X_one_zero`, `cauchonOutput_example1X`,
    `cauchonOutput_eq_cauchonAt_pred_mul`, `cauchonOutput_eq_cauchonMatrix_one_zero`.
  - `\label{CauchonTheorem}`: `cauchonAt_isPositiveMatrix`, `cauchonMatrix_isPositiveMatrix`,
    `cauchonOutput_isPositiveMatrix`, `cauchonMatrix_partialTP`,
    `cauchonMatrix_partialTP_revIdx`.
  - Path-deletion formula & unlabeled Corollary: `hasAllLTurnsGe`,
    `cauchonAt_gammaScaffoldingMatrix_eq_sum`, `cauchonMatrix_gammaScaffoldingMatrix_eq_sum`,
    `cauchonOutput_gammaScaffoldingMatrix`, `gammaScaffoldingMatrix_isTotallyPositive`,
    `gammaScaffoldingMatrix_cauchonOutput`, `gammaScaffolding_eq_cauchonOutput_of_eq`,
    `gammaScaffoldingMatrix_bijOn`, `isTotallyPositive_iff_exists_gammaScaffolding`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_06369

open scoped Matrix BigOperators

/-! ### 1. Early stabilization and Example 3.10 -/

section EarlyStabilization

/-- Cauchon's algorithm already stabilizes after `(m - 1) * n` steps because row-`0` pivot
steps act as the identity. -/
theorem cauchonOutput_eq_cauchonAt_pred_mul {m n : ℕ} {R : Type*} [Field R]
    (X : Matrix (Fin m) (Fin n) R) :
    Matrix.cauchonOutput X = Matrix.cauchonAt X ((m - 1) * n) := by
  rw [Matrix.cauchonOutput_def]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have haux : ∀ d ≤ n, Matrix.cauchonAt X ((m - 1) * n + d) =
          Matrix.cauchonAt X ((m - 1) * n) := by
        intro d hd
        induction d with
        | zero => rfl
        | succ d ih =>
          have hlt : (m - 1) * n + d < m * n := by
            have : (m - 1) * n + n = m * n := by
              calc (m - 1) * n + n = (m - 1 + 1) * n := by ring
                _ = m * n := by rw [Nat.sub_add_cancel hm]
            omega
          have hdiv : ((m - 1) * n + d) / n = m - 1 := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt (by omega),
              Nat.zero_add]
          rw [← Nat.add_assoc, Matrix.cauchonAt_succ_of_lt X hlt,
            Matrix.cauchonStep_of_row_eq_zero (by
              change m - 1 - ((m - 1) * n + d) / n = 0
              rw [hdiv, Nat.sub_self]), ih (by omega)]
      have hmn : (m - 1) * n + n = m * n := by
        calc (m - 1) * n + n = (m - 1 + 1) * n := by ring
          _ = m * n := by rw [Nat.sub_add_cancel hm]
      rw [← hmn]
      exact haux n le_rfl

/-- For `2 ≤ m` and `0 < n`, Cauchon's algorithm reaches its final output immediately before
pivot `(1, 0)`. -/
theorem cauchonOutput_eq_cauchonMatrix_one_zero {m n : ℕ} {R : Type*} [Field R]
    (X : Matrix (Fin m) (Fin n) R) (hm : 2 ≤ m) (hn : 0 < n) :
    Matrix.cauchonOutput X = Matrix.cauchonMatrix X ⟨1, hm⟩ ⟨0, hn⟩ := by
  rw [cauchonOutput_eq_cauchonAt_pred_mul X]
  have hrev : Matrix.cauchonRevIdx (⟨1, hm⟩ : Fin m) ⟨0, hn⟩ + 1 = (m - 1) * n := by
    rw [Matrix.cauchonRevIdx_def, show m - 1 - 1 = m - 2 by omega]
    calc (m - 2) * n + (n - 1 - 0) + 1 = (m - 2) * n + n := by omega
      _ = (m - 2 + 1) * n := by ring
      _ = (m - 1) * n := by congr 1; omega
  rw [← hrev, Matrix.cauchonAt_succ_revIdx, Matrix.cauchonStep_of_col_eq_zero _ rfl]

private lemma example1X_entry_eq (i : Fin 2) (j : Fin 3) :
    example1X i j = match i.1, j.1 with
      | 0, 0 => 8 | 0, 1 => 7 / 2 | 0, _ => 1 | _, 0 => 1 | _, 1 => 1 / 2 | _, _ => 1 := rfl

private lemma example1T_entry_eq (i : Fin 2) (j : Fin 3) :
    example1T i j = match i.1, j.1 with
      | 0, 0 => 1 | 0, 1 => 3 | 0, _ => 1 | _, 0 => 1 | _, 1 => 1 / 2 | _, _ => 1 := rfl

/-- First nontrivial Cauchon matrix `X^{(1,1)}` in the `2 × 3` benchmark `example1X`. -/
theorem cauchonMatrix_example1X_one_one :
    Matrix.cauchonMatrix example1X 1 1 = Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 0 => (7 : ℝ) | 0, 1 => 3 | 0, _ => 1
      | _, 0 => 1 | _, 1 => 1 / 2 | _, _ => 1 := by
  have hrev : Matrix.cauchonRevIdx (1 : Fin 2) (1 : Fin 3) =
      Matrix.cauchonRevIdx (1 : Fin 2) (2 : Fin 3) + 1 := by
    rw [Matrix.cauchonRevIdx_def, Matrix.cauchonRevIdx_def]; decide
  have hrev0 : Matrix.cauchonRevIdx (1 : Fin 2) (2 : Fin 3) = 0 := by
    rw [Matrix.cauchonRevIdx_def]; decide
  rw [Matrix.cauchonMatrix_def, hrev, Matrix.cauchonAt_succ_revIdx, Matrix.cauchonMatrix_def,
    hrev0, Matrix.cauchonAt_zero]
  ext i j
  rw [Matrix.cauchonStep_apply, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp [example1X_entry_eq] <;> norm_num

/-- Next Cauchon matrix `X^{(1,0)}` in `example1X` already equals `example1T`. -/
theorem cauchonMatrix_example1X_one_zero :
    Matrix.cauchonMatrix example1X 1 0 = example1T := by
  have hrev : Matrix.cauchonRevIdx (1 : Fin 2) (0 : Fin 3) =
      Matrix.cauchonRevIdx (1 : Fin 2) (1 : Fin 3) + 1 := by
    rw [Matrix.cauchonRevIdx_def, Matrix.cauchonRevIdx_def]; decide
  rw [Matrix.cauchonMatrix_def, hrev, Matrix.cauchonAt_succ_revIdx,
    cauchonMatrix_example1X_one_one]
  ext i j
  rw [Matrix.cauchonStep_apply, example1T_entry_eq]
  fin_cases i <;> fin_cases j <;> simp; norm_num

/-- Final Cauchon output of `example1X` equals `example1T`. -/
theorem cauchonOutput_example1X : Matrix.cauchonOutput example1X = example1T := by
  rw [cauchonOutput_eq_cauchonMatrix_one_zero example1X le_rfl (by decide)]
  exact cauchonMatrix_example1X_one_zero

end EarlyStabilization

/-! ### 2. Adm–Garloff positivity and partial total positivity -/

section PositivityAndPartialTP

/-- Every intermediate matrix `Matrix.cauchonAt X s` of a totally positive matrix `X` is
entrywise strictly positive. -/
theorem cauchonAt_isPositiveMatrix {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : X.IsTotallyPositive) (s : ℕ) : IsPositiveMatrix (Matrix.cauchonAt X s) :=
  isPositiveMatrix_iff _ |>.mpr fun k l ↦ hX.cauchonAt_entry_pos s k l

/-- Every pivot matrix `Matrix.cauchonMatrix X i j` of a totally positive matrix `X` is
entrywise strictly positive. -/
theorem cauchonMatrix_isPositiveMatrix {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : X.IsTotallyPositive) (i : Fin m) (j : Fin n) :
    IsPositiveMatrix (Matrix.cauchonMatrix X i j) :=
  isPositiveMatrix_iff _ |>.mpr fun k l ↦ hX.cauchonMatrix_entry_pos i j k l

/-- The final Cauchon output `Matrix.cauchonOutput X` of a totally positive matrix `X` is
entrywise strictly positive. -/
theorem cauchonOutput_isPositiveMatrix {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : X.IsTotallyPositive) : IsPositiveMatrix (Matrix.cauchonOutput X) :=
  isPositiveMatrix_iff _ |>.mpr fun k l ↦ hX.cauchonOutput_entry_pos k l

/-- Adm–Garloff partial total positivity: every minor of `Matrix.cauchonMatrix X i j` using
positions `(0, 0) ≻ ⋯ ≻ (i, j)` (rows `< i`, or row `i` with columns `≤ j`) is strictly
positive when `X` is totally positive. -/
theorem cauchonMatrix_partialTP {m n r : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : X.IsTotallyPositive) (i : Fin m) (j : Fin n)
    {rows : Fin r → Fin m} {cols : Fin r → Fin n} (hrows : StrictMono rows)
    (hcols : StrictMono cols)
    (hcond : ∀ a b, (rows a).1 < i.1 ∨ ((rows a).1 = i.1 ∧ (cols b).1 ≤ j.1)) :
    0 < ((Matrix.cauchonMatrix X i j).submatrix rows cols).det :=
  hX.cauchonMatrix_partialTP i j hrows hcols hcond

/-- Reverse-lexicographic index formulation of `cauchonMatrix_partialTP`. -/
theorem cauchonMatrix_partialTP_revIdx {m n r : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : X.IsTotallyPositive) (i : Fin m) (j : Fin n)
    {rows : Fin r → Fin m} {cols : Fin r → Fin n} (hrows : StrictMono rows)
    (hcols : StrictMono cols)
    (hcond : ∀ a b, Matrix.cauchonRevIdx i j ≤ Matrix.cauchonRevIdx (rows a) (cols b)) :
    0 < ((Matrix.cauchonMatrix X i j).submatrix rows cols).det := by
  refine cauchonMatrix_partialTP hX i j hrows hcols fun a b ↦ ?_
  by_contra hnot
  have hlt : Matrix.cauchonRevIdx (rows a) (cols b) < Matrix.cauchonRevIdx i j := by
    rw [Matrix.cauchonRevIdx_lt_iff]
    push Not at hnot
    by_cases hgt : i.1 < (rows a).1
    · exact Or.inl hgt
    · have hle : (rows a).1 ≤ i.1 := not_lt.mp hgt
      have heq : (rows a).1 = i.1 := le_antisymm hle hnot.1
      exact Or.inr ⟨heq, hnot.2 heq⟩
  exact hlt.not_ge (hcond a b)

end PositivityAndPartialTP

/-! ### 3. Turn-sequence combinatorics and path deletion along Cauchon's algorithm -/

section PathDeletion

/-- Predicate asserting that every $\reflectbox{L}$-turn `(a, b, false)` of a walk `p` has
reverse-lexicographic index `≥ s`. -/
def hasAllLTurnsGe {m n : ℕ} (s : ℕ) {k : Fin m} {l : Fin n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row k) (.col l)) : Prop :=
  ∀ t ∈ gammaPathTurnSeq p, t.2.2 = false → s ≤ Matrix.cauchonRevIdx t.1 t.2.1

theorem hasAllLTurnsGe_def {m n : ℕ} (s : ℕ) {k : Fin m} {l : Fin n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row k) (.col l)) :
    hasAllLTurnsGe s p ↔
      ∀ t ∈ gammaPathTurnSeq p, t.2.2 = false → s ≤ Matrix.cauchonRevIdx t.1 t.2.1 :=
  Iff.rfl

instance instDecidablePredHasAllLTurnsGe {m n : ℕ} (s : ℕ) (k : Fin m) (l : Fin n) :
    DecidablePred (hasAllLTurnsGe (m := m) (n := n) s (k := k) (l := l)) := fun p ↦
  inferInstanceAs (Decidable (∀ t ∈ gammaPathTurnSeq p, t.2.2 = false →
    s ≤ Matrix.cauchonRevIdx t.1 t.2.1))

private lemma isGammaVertStep_row_grid {m n : ℕ} (i i' : Fin m) (j' : Fin n) :
    isGammaVertStep (.row i) (.grid i' j') = false := rfl

private lemma isGammaVertStep_grid_grid {m n : ℕ} (i₁ i₂ : Fin m) (j₁ j₂ : Fin n) :
    isGammaVertStep (.grid i₁ j₁) (.grid i₂ j₂) = (i₁ != i₂) := rfl

private lemma gammaVerticesTurnSeq_nil {m n : ℕ} :
    gammaVerticesTurnSeq ([] : List (GammaVertex m n)) = [] := rfl

private lemma gammaVerticesTurnSeq_singleton {m n : ℕ} (u : GammaVertex m n) :
    gammaVerticesTurnSeq [u] = [] := rfl

private lemma gammaVerticesTurnSeq_pair {m n : ℕ} (u v : GammaVertex m n) :
    gammaVerticesTurnSeq [u, v] = [] := rfl

private lemma gammaVerticesTurnSeq_cons₃ {m n : ℕ} (u v w : GammaVertex m n)
    (t : List (GammaVertex m n)) :
    gammaVerticesTurnSeq (u :: v :: w :: t) =
      (gammaTripleTurn u v w).toList ++ gammaVerticesTurnSeq (v :: w :: t) := rfl

private lemma gammaLTurnCount_eq_countP {m n : ℕ} {x y : GammaVertex m n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x y) :
    gammaLTurnCount p = (gammaPathTurnSeq p).countP fun t ↦ !t.2.2 := rfl

private lemma gammaVerticesTurnSeq_append_three {m n : ℕ} :
    ∀ (l : List (GammaVertex m n)) (u v w : GammaVertex m n),
      gammaVerticesTurnSeq (l ++ [u, v, w]) =
        gammaVerticesTurnSeq (l ++ [u, v]) ++ (gammaTripleTurn u v w).toList
  | [], u, v, w => by simp [gammaVerticesTurnSeq_cons₃, gammaVerticesTurnSeq_pair]
  | [x], u, v, w => by simp [gammaVerticesTurnSeq_cons₃, gammaVerticesTurnSeq_pair]
  | [x, y], u, v, w => by simp [gammaVerticesTurnSeq_cons₃, gammaVerticesTurnSeq_pair]
  | x :: y :: z :: t, u, v, w => by
    simp only [List.cons_append, gammaVerticesTurnSeq_cons₃, List.append_assoc]
    exact congrArg _ (gammaVerticesTurnSeq_append_three (y :: z :: t) u v w)

private lemma gammaVerticesTurnSeq_join {m n : ℕ} :
    ∀ (l₁ : List (GammaVertex m n)) (u v w : GammaVertex m n) (l₂ : List (GammaVertex m n)),
      gammaVerticesTurnSeq (l₁ ++ [u, v] ++ (w :: l₂)) =
        gammaVerticesTurnSeq (l₁ ++ [u, v]) ++
          (gammaTripleTurn u v w).toList ++ gammaVerticesTurnSeq (v :: w :: l₂)
  | [], u, v, w, l₂ => by simp [gammaVerticesTurnSeq_cons₃, gammaVerticesTurnSeq_pair]
  | [x], u, v, w, l₂ => by
    simp [gammaVerticesTurnSeq_cons₃, gammaVerticesTurnSeq_pair, List.append_assoc]
  | [x, y], u, v, w, l₂ => by
    simp [gammaVerticesTurnSeq_cons₃, gammaVerticesTurnSeq_pair, List.append_assoc]
  | x :: y :: z :: t, u, v, w, l₂ => by
    have ih := gammaVerticesTurnSeq_join (y :: z :: t) u v w l₂
    simp only [List.cons_append, gammaVerticesTurnSeq_cons₃, List.append_assoc] at ih ⊢
    exact congrArg _ ih

private lemma gammaTripleTurn_adj_step {m n : ℕ} {u y : GammaVertex m n} {a : Fin m} {b : Fin n}
    (h₀ : (gammaDigraph m n).Adj u (.grid a b)) (h₁ : (gammaDigraph m n).Adj (.grid a b) y) :
    gammaTripleTurn u (.grid a b) y =
      if isGammaVertStep u (.grid a b) == isGammaVertStep (.grid a b) y then none
      else some (a, b, isGammaVertStep (.grid a b) y) := by
  cases u with
  | col _ => exact absurd h₀ (not_gammaDigraph_adj_col _ _)
  | row ir => cases y with
    | row _ => exact absurd h₁ (not_gammaDigraph_adj_row _ _)
    | col c =>
      change some (a, b, true) = _
      simp [isGammaVertStep_row_grid]
    | grid a' b' =>
      change (if a != a' then some (a, b, true) else none) = _
      by_cases ha : a = a' <;>
        simp [isGammaVertStep_row_grid, isGammaVertStep_grid_grid, bne_iff_ne, ha]
  | grid i₁ j₁ => cases y with
    | row _ => exact absurd h₁ (not_gammaDigraph_adj_row _ _)
    | col c =>
      change (if i₁ == a then some (a, b, true) else none) = _
      by_cases hi : i₁ = a <;> simp [isGammaVertStep_grid_grid, bne_iff_ne, hi]
    | grid i₂ j₂ =>
      change (if i₁ == a && i₂ != a then some (a, b, true)
        else if i₁ != a && i₂ == a then some (a, b, false) else none) = _
      by_cases hi : i₁ = a <;> by_cases ha : a = i₂
      · subst hi ha; simp [isGammaVertStep_grid_grid]
      · subst hi; simp [isGammaVertStep_grid_grid, bne_iff_ne, ha, Ne.symm ha]
      · subst ha; simp [isGammaVertStep_grid_grid, bne_iff_ne, hi]
      · have h1 : (i₁ != a) = true := bne_iff_ne.mpr hi
        have h2 : (a != i₂) = true := bne_iff_ne.mpr ha
        simp [isGammaVertStep_grid_grid, beq_iff_eq, h1, h2, hi, Ne.symm ha]

private lemma eq_of_gammaTripleTurn_eq_some_false {m n : ℕ} {u v w : GammaVertex m n}
    {a : Fin m} {b : Fin n} (h : gammaTripleTurn u v w = some (a, b, false)) :
    ∃ i₁ j₁ j₂, u = .grid i₁ j₁ ∧ v = .grid a b ∧ w = .grid a j₂ ∧ i₁ ≠ a := by
  cases u with
  | col _ => cases v <;> cases w <;> (change none = some (a, b, false) at h; cases h)
  | row _ =>
    cases v with
    | row _ | col _ => cases w <;> (change none = some (a, b, false) at h; cases h)
    | grid ia ja =>
      cases w with
      | row _ => change none = some (a, b, false) at h; cases h
      | col _ => change some (ia, ja, true) = some (a, b, false) at h; cases h
      | grid ib _ =>
        change (if ia != ib then some (ia, ja, true) else none) = some (a, b, false) at h
        split_ifs at h; cases h
  | grid i₁ j₁ =>
    cases v with
    | row _ | col _ => cases w <;> (change none = some (a, b, false) at h; cases h)
    | grid ia ja =>
      cases w with
      | row _ => change none = some (a, b, false) at h; cases h
      | col _ =>
        change (if i₁ == ia then some (ia, ja, true) else none) = some (a, b, false) at h
        split_ifs at h; cases h
      | grid i₂ j₂ =>
        change (if i₁ == ia && i₂ != ia then some (ia, ja, true)
          else if i₁ != ia && i₂ == ia then some (ia, ja, false) else none) =
          some (a, b, false) at h
        split_ifs at h with h1 h2
        · cases h
        · obtain ⟨rfl, rfl, _⟩ := Option.some.inj h
          simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h2
          rw [h2.2]
          exact ⟨i₁, j₁, j₂, rfl, rfl, rfl, h2.1⟩

private lemma gammaWalk_vertices_cons₂ {m n : ℕ} {x u z y : GammaVertex m n}
    (q : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x u)
    (e₀ : (gammaDigraph m n).AdjHom u z) (e : (gammaDigraph m n).AdjHom z y) :
    TauCeti.ArrowWalk.vertices (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.cons q e₀) e) =
      (TauCeti.ArrowWalk.vertices q).dropLast ++ [u, z, y] ∧
    TauCeti.ArrowWalk.vertices (TauCeti.ArrowWalk.cons q e₀) =
      (TauCeti.ArrowWalk.vertices q).dropLast ++ [u, z] := by
  have hd : (TauCeti.ArrowWalk.vertices q).dropLast ++ [u] = TauCeti.ArrowWalk.vertices q :=
    @_root_.Quiver.Path.dropLast_append_end_eq _ ⟨(gammaDigraph m n).AdjHom⟩ _ _ q
  have hq1 : TauCeti.ArrowWalk.vertices (TauCeti.ArrowWalk.cons q e₀) =
      (TauCeti.ArrowWalk.vertices q).dropLast ++ [u, z] := by
    have h1 : TauCeti.ArrowWalk.vertices (TauCeti.ArrowWalk.cons q e₀) =
        TauCeti.ArrowWalk.vertices q ++ [z] := by
      rw [@TauCeti.ArrowWalk.vertices_cons _ (gammaDigraph m n).AdjHom, List.concat_eq_append]
    exact h1.trans ((congrArg (· ++ [z]) hd.symm).trans (by simp only [List.append_assoc]; rfl))
  refine ⟨?_, hq1⟩
  have h2 : TauCeti.ArrowWalk.vertices (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.cons q e₀) e) =
      TauCeti.ArrowWalk.vertices (TauCeti.ArrowWalk.cons q e₀) ++ [y] := by
    rw [@TauCeti.ArrowWalk.vertices_cons _ (gammaDigraph m n).AdjHom, List.concat_eq_append]
  exact h2.trans ((congrArg (· ++ [y]) hq1).trans (by simp only [List.append_assoc]; rfl))

private lemma gammaVerticesTurnSeq_of_vertStep_const {m n : ℕ} (bval : Bool)
    {x y : GammaVertex m n} (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x y)
    (hstep : ∀ {u v}, (gammaDigraph m n).Adj u v →
      u ∈ TauCeti.ArrowWalk.vertices p → v ∈ TauCeti.ArrowWalk.vertices p →
      isGammaVertStep u v = bval) :
    gammaVerticesTurnSeq (TauCeti.ArrowWalk.vertices p) = [] := by
  induction p with
  | nil => rfl
  | @cons z w q e ih =>
    cases q with
    | nil => rfl
    | @cons u _ q' e₀ =>
      have hsub : ∀ {a}, a ∈ TauCeti.ArrowWalk.vertices (TauCeti.ArrowWalk.cons q' e₀) →
          a ∈ TauCeti.ArrowWalk.vertices
            (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.cons q' e₀) e) :=
        fun ha ↦ by
          rw [@TauCeti.ArrowWalk.vertices_cons _ (gammaDigraph m n).AdjHom,
            List.concat_eq_append, List.mem_append]
          exact Or.inl ha
      obtain ⟨h1, h2⟩ := gammaWalk_vertices_cons₂ q' e₀ e
      have hmem : ∀ a ∈ [u, z, w], a ∈
          TauCeti.ArrowWalk.vertices (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.cons q' e₀) e) :=
        fun a ha ↦ h1 ▸ List.mem_append.mpr (Or.inr ha)
      have hv₀ := hstep e₀.down (hmem u (by simp)) (hmem z (by simp))
      have hv₁ := hstep e.down (hmem z (by simp)) (hmem w (by simp))
      rw [h1, gammaVerticesTurnSeq_append_three, ← h2,
        ih (fun hadj ha hb ↦ hstep hadj (hsub ha) (hsub hb)), List.nil_append]
      cases z with
      | row _ => exact absurd e₀.down (not_gammaDigraph_adj_row _ _)
      | col _ => exact absurd e.down (not_gammaDigraph_adj_col _ _)
      | grid az bz => rw [gammaTripleTurn_adj_step e₀.down e.down, hv₀, hv₁]; simp

private lemma gammaVerticesTurnSeq_of_row_walk {m n : ℕ} {i : Fin m} {x y : GammaVertex m n}
    (hx : gammaRowBound x = i.1) (hy : gammaRowBound y = i.1)
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x y) :
    gammaVerticesTurnSeq (TauCeti.ArrowWalk.vertices p) = [] :=
  gammaVerticesTurnSeq_of_vertStep_const false p fun {u v} hadj hu hv ↦ by
    have hru := gammaRowBound_mem_vertices p hu; have hrv := gammaRowBound_mem_vertices p hv
    cases u with
    | col _ => exact absurd hadj (not_gammaDigraph_adj_col _ _)
    | row _ => cases v with
      | row _ => exact absurd hadj (not_gammaDigraph_adj_row _ _)
      | col _ => exact absurd hadj (not_gammaDigraph_adj_row_col _ _)
      | grid _ _ => rfl
    | grid iu _ => cases v with
      | row _ => exact absurd hadj (not_gammaDigraph_adj_row _ _)
      | col _ => simp at hrv; have := i.isLt; omega
      | grid iv _ =>
        have hiu : iu = i := Fin.ext (by simp at hru; omega)
        have hiv : iv = i := Fin.ext (by simp at hrv; omega)
        subst hiu hiv; simp [isGammaVertStep_grid_grid]

private lemma gammaVerticesTurnSeq_of_col_walk {m n : ℕ} {j : Fin n} {x y : GammaVertex m n}
    (hx : gammaColBound x = j.1) (hy : gammaColBound y = j.1)
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x y) :
    gammaVerticesTurnSeq (TauCeti.ArrowWalk.vertices p) = [] :=
  gammaVerticesTurnSeq_of_vertStep_const true p fun {u v} hadj hu hv ↦ by
    have hcu := gammaColBound_mem_vertices p hu; have hcv := gammaColBound_mem_vertices p hv
    cases v with
    | row _ => exact absurd hadj (not_gammaDigraph_adj_row _ _) | col _ => simp
    | grid iv jv =>
      have hjv : jv = j := Fin.ext (by simp at hcv; omega); subst jv
      cases u with
      | row _ => simp at hcu; have := j.isLt; omega
      | col _ => exact absurd hadj (not_gammaDigraph_adj_col _ _)
      | grid iu ju =>
        have hju : ju = j := Fin.ext (by simp at hcu; omega); subst ju
        rcases (gammaDigraph_adj_grid_grid iu iv j j).mp hadj with ⟨_, _⟩ | ⟨hi, _⟩
        · omega
        · rw [isGammaVertStep_grid_grid, bne_iff_ne]; omega

private lemma gammaPathTurnSeq_comp {m n : ℕ} {x z y : GammaVertex m n}
    {u : GammaVertex m n} (q₀ : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x u)
    (e₀ : (gammaDigraph m n).AdjHom u z) (r : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom z y)
    {w : GammaVertex m n} {l₂ : List (GammaVertex m n)}
    (hr : r.vertices = z :: w :: l₂) :
    gammaVerticesTurnSeq ((q₀.cons e₀).comp r).vertices =
      gammaVerticesTurnSeq (q₀.cons e₀).vertices ++
        (gammaTripleTurn u z w).toList ++ gammaVerticesTurnSeq r.vertices := by
  have hd : q₀.vertices.dropLast ++ [u] = q₀.vertices :=
    @_root_.Quiver.Path.dropLast_append_end_eq _ ⟨(gammaDigraph m n).AdjHom⟩ _ _ q₀
  have hq : (q₀.cons e₀).vertices = q₀.vertices.dropLast ++ [u, z] := by
    have h1 : (q₀.cons e₀).vertices = q₀.vertices ++ [z] := by
      rw [@TauCeti.ArrowWalk.vertices_cons _ (gammaDigraph m n).AdjHom, List.concat_eq_append]
    exact h1.trans ((congrArg (· ++ [z]) hd.symm).trans (by simp only [List.append_assoc]; rfl))
  have hdl : (q₀.cons e₀).vertices.dropLast = q₀.vertices.dropLast ++ [u] := by
    rw [hq, List.dropLast_append_of_ne_nil (by simp)]; rfl
  rw [TauCeti.ArrowWalk.vertices_comp, hdl, hr]
  have hjoin := gammaVerticesTurnSeq_join q₀.vertices.dropLast u z w l₂
  simp only [List.append_assoc] at hjoin ⊢
  rw [← hq] at hjoin
  exact hjoin

private lemma mem_gammaVerticesTurnSeq_comp_left {m n : ℕ} {x z y : GammaVertex m n}
    {u : GammaVertex m n} (q₀ : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x u)
    (e₀ : (gammaDigraph m n).AdjHom u z) (r : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom z y)
    {t : Fin m × Fin n × Bool} (ht : t ∈ gammaVerticesTurnSeq (q₀.cons e₀).vertices) :
    t ∈ gammaVerticesTurnSeq ((q₀.cons e₀).comp r).vertices := by
  cases r with
  | nil => exact ht
  | @cons w _ r' e =>
    let _ : _root_.Quiver (GammaVertex m n) := ⟨(gammaDigraph m n).AdjHom⟩
    let r1 : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom z y := TauCeti.ArrowWalk.cons r' e
    have hlen : 2 ≤ r1.vertices.length := by
      have hv : r1.vertices = r'.vertices ++ [y] := by
        rw [@TauCeti.ArrowWalk.vertices_cons _ (gammaDigraph m n).AdjHom, List.concat_eq_append]
      rw [hv, List.length_append, List.length_singleton]
      cases r' <;> simp
    cases hv : r1.vertices with
    | nil => simp [hv] at hlen
    | cons v₀ tl =>
      cases tl with
      | nil => simp [hv] at hlen
      | cons w₀ l₂ =>
        have hv₀ : v₀ = z := by
          have hh := @_root_.Quiver.Path.vertices_head? _ ⟨(gammaDigraph m n).AdjHom⟩ _ _ r1
          change r1.vertices.head? = some z at hh
          rw [hv] at hh; exact Option.some.inj hh
        subst hv₀
        change t ∈ gammaVerticesTurnSeq ((q₀.cons e₀).comp r1).vertices
        rw [gammaPathTurnSeq_comp q₀ e₀ r1 hv]
        exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl ht)))

private lemma lTurn_mem_vertices_bounds {m n : ℕ} {k : Fin m} {l : Fin n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row k) (.col l))
    {a : Fin m} {b : Fin n} (ht : (a, b, false) ∈ gammaPathTurnSeq p) :
    k < a ∧ l < b := by
  have haux : ∀ (lv : List (GammaVertex m n)), lv.IsChain (gammaDigraph m n).Adj →
      (a, b, false) ∈ gammaVerticesTurnSeq lv →
      ∃ i₁ j₁ j₂, GammaVertex.grid i₁ j₁ ∈ lv ∧ GammaVertex.grid a j₂ ∈ lv ∧
        i₁.1 + 1 = a.1 ∧ j₂.1 + 1 = b.1 := by
    intro lv hc hmem
    induction lv with
    | nil => rw [gammaVerticesTurnSeq_nil] at hmem; cases hmem
    | cons x tl ih =>
      cases tl with
      | nil => rw [gammaVerticesTurnSeq_singleton] at hmem; cases hmem
      | cons y tl' =>
        cases tl' with
        | nil => rw [gammaVerticesTurnSeq_pair] at hmem; cases hmem
        | cons z rest =>
          rw [gammaVerticesTurnSeq_cons₃, List.mem_append] at hmem
          rcases hmem with htr | hrest
          · rw [Option.mem_toList] at htr
            obtain ⟨i₁, j₁, j₂, rfl, heq, rfl, hne⟩ := eq_of_gammaTripleTurn_eq_some_false htr
            cases heq
            rw [List.isChain_cons_cons] at hc
            obtain ⟨hadj1, hc2⟩ := hc
            rw [List.isChain_cons_cons] at hc2
            obtain ⟨hadj2, _⟩ := hc2
            rcases (gammaDigraph_adj_grid_grid i₁ a j₁ b).mp hadj1 with ⟨rfl, _⟩ | ⟨hi, _⟩
            · exact absurd rfl hne
            · rcases (gammaDigraph_adj_grid_grid a a b j₂).mp hadj2 with ⟨_, hj⟩ | ⟨ha, _⟩
              · exact ⟨i₁, j₁, j₂, by simp, by simp, hi, hj⟩
              · omega
          · rw [List.isChain_cons_cons] at hc
            obtain ⟨i₁, j₁, j₂, hm1, hm2, hi, hj⟩ := ih hc.2 hrest
            exact ⟨i₁, j₁, j₂, List.mem_cons_of_mem _ hm1, List.mem_cons_of_mem _ hm2, hi, hj⟩
  rw [gammaPathTurnSeq_def] at ht
  obtain ⟨i₁, j₁, j₂, hm1, hm2, hi, hj⟩ := haux p.vertices (Digraph.isChain_vertices p) ht
  have hb1 := (grid_bounds_of_mem_vertices p hm1).1
  have hb2 := (grid_bounds_of_mem_vertices p hm2).2
  exact ⟨Fin.lt_def.mpr (by have : k.1 ≤ i₁.1 := hb1; omega),
    Fin.lt_def.mpr (by have : l.1 ≤ j₂.1 := hb2; omega)⟩

private lemma row_eq_primaryGammaPath_of_hasAllLTurnsGe {m n : ℕ} {i : Fin m} {j v : Fin n}
    {p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row i) (.col v)}
    (hp : hasAllLTurnsGe (Matrix.cauchonRevIdx i j) p) :
    p = primaryGammaPath i v := by
  have hnoL : ∀ t ∈ gammaPathTurnSeq p, t.2.2 = true := by
    intro t ht
    by_contra hf
    have htf : t.2.2 = false := Bool.eq_false_iff.mpr hf
    have hteq : t = (t.1, t.2.1, false) := Prod.ext rfl (Prod.ext rfl htf)
    have hlt_row : i < t.1 := (lTurn_mem_vertices_bounds p (hteq ▸ ht)).1
    have hlt_rev : Matrix.cauchonRevIdx t.1 t.2.1 < Matrix.cauchonRevIdx i j :=
      (Matrix.cauchonRevIdx_lt_iff i t.1 j t.2.1).mpr (Or.inl hlt_row)
    exact hlt_rev.not_ge (hp t ht htf)
  have hL0 : gammaLTurnCount p = 0 := by
    rw [gammaLTurnCount_eq_countP, List.countP_eq_zero]
    intro t ht
    simp [hnoL t ht]
  rw [← gammaGammaTurnCount_eq_one_iff, gammaGammaTurnCount_eq_LTurnCount_succ, hL0]

private lemma exists_LTurn_of_horiz_in_row {m n : ℕ} {k a : Fin m} (hka : k < a) :
    ∀ (b : Fin n) (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row k) (.grid a b)),
      (∃ (p₀ : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row k)
            (.grid ⟨a.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le a.1 1) a.2⟩ b))
         (e : (gammaDigraph m n).AdjHom
            (.grid ⟨a.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le a.1 1) a.2⟩ b) (.grid a b)),
         p = p₀.cons e) ∨
      (∃ b₁ : Fin n, b < b₁ ∧ (a, b₁, false) ∈ gammaVerticesTurnSeq p.vertices) := by
  intro b p
  have haux : ∀ (y : GammaVertex m n)
      (q : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row k) y)
      (b' : Fin n) (hy : y = .grid a b'),
      (∃ (p₀ : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row k)
            (.grid ⟨a.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le a.1 1) a.2⟩ b'))
         (e : (gammaDigraph m n).AdjHom
            (.grid ⟨a.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le a.1 1) a.2⟩ b') (.grid a b')),
         TauCeti.ArrowWalk.castTarget hy q = p₀.cons e) ∨
      (∃ b₁ : Fin n, b' < b₁ ∧ (a, b₁, false) ∈ gammaVerticesTurnSeq q.vertices) := by
    intro y q
    induction q with
    | nil => intro b' heq; cases heq
    | @cons z y q' e ih =>
      intro b' hy
      subst hy
      cases z with
      | col _ => exact absurd e.down (not_gammaDigraph_adj_col _ _)
      | row ir =>
        obtain ⟨hir, _⟩ := (gammaDigraph_adj_row_grid ir a b').mp e.down
        cases q' with
        | nil => exact absurd hir hka.ne
        | cons _ e₀ => exact absurd e₀.down (not_gammaDigraph_adj_row _ _)
      | grid iz jz =>
        rcases (gammaDigraph_adj_grid_grid iz a jz b').mp e.down with ⟨hiz, hb⟩ | ⟨ha, rfl⟩
        · subst iz
          right
          rcases ih jz rfl with ⟨p₀, e₀, hq'⟩ | ⟨b₁, hb₁, hmem⟩
          · refine ⟨jz, Fin.lt_def.mpr (by omega), ?_⟩
            have hq'' : q' = p₀.cons e₀ := hq'
            have hcons₂ := gammaWalk_vertices_cons₂ p₀ e₀ e
            rw [hq'', hcons₂.1, gammaVerticesTurnSeq_append_three, List.mem_append,
              Option.mem_toList]
            right
            have hne : (⟨a.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le a.1 1) a.2⟩ : Fin m) ≠ a :=
              Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp; have : k.1 < a.1 := hka; omega))
            change (if _ == a && a != a then some (a, jz, true)
              else if _ != a && a == a then some (a, jz, false) else none) = some (a, jz, false)
            simp [hne]
          · refine ⟨b₁, lt_trans (Fin.lt_def.mpr (by omega)) hb₁, ?_⟩
            cases q' with
            | @cons u _ q'' e₀ =>
              have hcons₂ := gammaWalk_vertices_cons₂ q'' e₀ e
              rw [hcons₂.1, gammaVerticesTurnSeq_append_three, ← hcons₂.2, List.mem_append]
              exact Or.inl hmem
        · left
          obtain rfl : iz = ⟨a.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le a.1 1) a.2⟩ :=
            Fin.ext (by dsimp; omega)
          exact ⟨q', e, rfl⟩
  exact haux (.grid a b) p b rfl

private lemma exists_horiz_step_of_col_lt {m n : ℕ} {x y : GammaVertex m n} {a : Fin m} {b : Fin n}
    (hx : x = .grid a b) (hy : gammaColBound y < b.1)
    (r : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x y) :
    ∃ (a' : Fin m) (b₁ b₂ : Fin n)
      (r₁ : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x (.grid a' b₁))
      (e : (gammaDigraph m n).AdjHom (.grid a' b₁) (.grid a' b₂))
      (r₂ : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.grid a' b₂) y),
      a ≤ a' ∧ b₂.1 + 1 = b₁.1 ∧ r = (r₁.cons e).comp r₂ := by
  subst hx
  induction r with
  | nil => simp at hy
  | @cons z y r' e ih =>
    by_cases hz : gammaColBound z < b.1
    · obtain ⟨a', b₁, b₂, r₁, e', r₂, ha', hb', hr'⟩ := ih hz
      exact ⟨a', b₁, b₂, r₁, e', r₂.cons e, ha', hb', by rw [hr']; rfl⟩
    · have hbz : b.1 ≤ gammaColBound z := not_lt.mp hz
      cases z with
      | row ir =>
        cases r' with
        | cons _ e₀ => exact absurd e₀.down (not_gammaDigraph_adj_row _ _)
      | col _ => exact absurd e.down (not_gammaDigraph_adj_col _ _)
      | grid a' b₁ =>
        cases y with
        | row _ => exact absurd e.down (not_gammaDigraph_adj_row _ _)
        | col cy =>
          obtain ⟨_, rfl⟩ := (gammaDigraph_adj_grid_col a' b₁ cy).mp e.down
          simp only [gammaColBound_col, gammaColBound_grid] at hy hbz
          omega
        | grid ay b₂ =>
          rcases (gammaDigraph_adj_grid_grid a' ay b₁ b₂).mp e.down with ⟨rfl, hb⟩ | ⟨_, rfl⟩
          · exact ⟨a', b₁, b₂, r', e, TauCeti.ArrowWalk.nil _,
              gammaRowBound_le_of_walk r', hb, rfl⟩
          · simp only [gammaColBound_grid] at hy hbz; omega

private lemma exists_grid_in_row_of_bounds {m n : ℕ} {x y : GammaVertex m n} {a : Fin m}
    (hx : gammaRowBound x < a.1) (hy : a.1 < gammaRowBound y)
    (r : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x y) :
    ∃ b : Fin n, GammaVertex.grid a b ∈ r.vertices := by
  let _ : _root_.Quiver (GammaVertex m n) := ⟨(gammaDigraph m n).AdjHom⟩
  induction r with
  | nil => omega
  | @cons z y r' e ih =>
    by_cases hz : a.1 < gammaRowBound z
    · obtain ⟨b, hb⟩ := ih hz
      refine ⟨b, ?_⟩
      rw [@TauCeti.ArrowWalk.vertices_cons _ (gammaDigraph m n).AdjHom, List.concat_eq_append,
        List.mem_append]
      exact Or.inl hb
    · have hza : gammaRowBound z ≤ a.1 := not_lt.mp hz
      cases z with
      | col _ => exact absurd e.down (not_gammaDigraph_adj_col _ _)
      | row ir =>
        cases y with
        | row _ => exact absurd e.down (not_gammaDigraph_adj_row _ _)
        | col _ => exact absurd e.down (not_gammaDigraph_adj_row_col _ _)
        | grid ay by' =>
          obtain ⟨rfl, _⟩ := (gammaDigraph_adj_row_grid ir ay by').mp e.down
          simp only [gammaRowBound_row, gammaRowBound_grid] at hza hy
          omega
      | grid az bz =>
        rcases eq_or_lt_of_le hza with hzeq | hzlt
        · have haz : az = a := Fin.ext (by simpa using hzeq)
          subst haz
          refine ⟨bz, ?_⟩
          rw [@TauCeti.ArrowWalk.vertices_cons _ (gammaDigraph m n).AdjHom, List.concat_eq_append,
            List.mem_append]
          exact Or.inl (@_root_.Quiver.Path.end_mem_vertices _ ⟨(gammaDigraph m n).AdjHom⟩ _ _ r')
        · cases y with
          | row _ => exact absurd e.down (not_gammaDigraph_adj_row _ _)
          | col cy =>
            obtain ⟨ha', _⟩ := (gammaDigraph_adj_grid_col az bz cy).mp e.down
            simp only [gammaRowBound_grid, gammaRowBound_col] at hzlt hy
            have := a.2; omega
          | grid ay by' =>
            rcases (gammaDigraph_adj_grid_grid az ay bz by').mp e.down with ⟨rfl, _⟩ | ⟨ha', _⟩
            · simp only [gammaRowBound_grid] at hzlt hy; omega
            · simp only [gammaRowBound_grid] at hzlt hy
              have haya : ay = a := Fin.ext (by omega)
              subst haya
              exact ⟨by', @_root_.Quiver.Path.end_mem_vertices _ ⟨(gammaDigraph m n).AdjHom⟩
                _ _ (r'.cons e)⟩

private lemma col_eq_of_row_gt_of_hasAllLTurnsGe {m n : ℕ} {i k : Fin m} {j l : Fin n}
    (hki : k ≤ i)
    {p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row k) (.col l)}
    (hp : hasAllLTurnsGe (Matrix.cauchonRevIdx i j) p)
    {a : Fin m} {b : Fin n} (hia : i < a) (hab : GammaVertex.grid a b ∈ p.vertices) :
    b = l := by
  let _ : _root_.Quiver (GammaVertex m n) := ⟨(gammaDigraph m n).AdjHom⟩
  by_contra hbl
  have hlb : l < b := lt_of_le_of_ne (grid_bounds_of_mem_vertices p hab).2 (Ne.symm hbl)
  let p₁ := TauCeti.splitPrefix p hab
  let p₂ := TauCeti.splitSuffix p hab
  obtain ⟨a', b₁, b₂, r₁, e, r₂, ha', _, hp₂⟩ :=
    exists_horiz_step_of_col_lt rfl (by simpa using hlb) p₂
  have hp_eq : p = ((p₁.comp r₁).cons e).comp r₂ := by
    have hsp := TauCeti.splitPrefix_comp_splitSuffix p hab
    change p₁.comp p₂ = p at hsp
    rw [← hsp, hp₂]
    exact (Quiver.Path.comp_assoc p₁ (r₁.cons e) r₂).symm
  have hka' : k < a' := lt_of_lt_of_le (lt_of_le_of_lt hki hia) ha'
  have hia' : i < a' := lt_of_lt_of_le hia ha'
  have heq_or := exists_LTurn_of_horiz_in_row hka' b₂ ((p₁.comp r₁).cons e)
  rcases heq_or with ⟨p₀, e₀, hcontra⟩ | ⟨b_enter, _, hmem⟩
  · have hverts := congrArg (fun q :
        TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row k) (.grid a' b₂) ↦ q.vertices) hcontra
    have hrow1 : (p₁.comp r₁).vertices = (p₁.comp r₁).vertices.dropLast ++ [.grid a' b₁] :=
      (@_root_.Quiver.Path.dropLast_append_end_eq _ ⟨(gammaDigraph m n).AdjHom⟩ _ _
        (p₁.comp r₁)).symm
    have hrow2 : p₀.vertices = p₀.vertices.dropLast ++
        [.grid ⟨a'.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le a'.1 1) a'.2⟩ b₂] :=
      (@_root_.Quiver.Path.dropLast_append_end_eq _ ⟨(gammaDigraph m n).AdjHom⟩ _ _ p₀).symm
    have hev : (p₁.comp r₁).vertices ++ [.grid a' b₂] = p₀.vertices ++ [.grid a' b₂] := by
      simpa [@TauCeti.ArrowWalk.vertices_cons _ (gammaDigraph m n).AdjHom,
        List.concat_eq_append] using hverts
    have hev' := List.append_cancel_right hev
    rw [hrow1, hrow2] at hev'
    have hrev := congrArg List.reverse hev'
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at hrev
    have ha_eq := (GammaVertex.grid.inj (List.cons.inj hrev).1).1
    have ha_ne : a'.1 ≠ a'.1 - 1 := by have : k.1 < a'.1 := hka'; omega
    exact absurd (congrArg Fin.val ha_eq) ha_ne
  · have hmem_p : (a', b_enter, false) ∈ gammaPathTurnSeq p := by
      rw [gammaPathTurnSeq_def, hp_eq]
      exact mem_gammaVerticesTurnSeq_comp_left (p₁.comp r₁) e r₂ hmem
    have hlt_rev : Matrix.cauchonRevIdx a' b_enter < Matrix.cauchonRevIdx i j :=
      (Matrix.cauchonRevIdx_lt_iff i a' j b_enter).mpr (Or.inl hia')
    exact hlt_rev.not_ge (hp _ hmem_p rfl)

private lemma exists_pred_in_splitPrefix {m n : ℕ} {x y z₀ : GammaVertex m n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x z₀)
    (hv : y ∈ p.vertices) (hxy : x ≠ y) :
    ∃ u : GammaVertex m n, (gammaDigraph m n).Adj u y ∧ u ∈ p.vertices := by
  have hs₁ : ∀ {a b : GammaVertex m n} (q : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom a b),
      a ≠ b → ∃ u, (gammaDigraph m n).Adj u b ∧ u ∈ q.vertices.dropLast := by
    intro a b q hne
    cases q with
    | nil => exact absurd rfl hne
    | @cons u _ q' e =>
      refine ⟨u, e.down, ?_⟩
      rw [@TauCeti.ArrowWalk.vertices_cons _ (gammaDigraph m n).AdjHom, List.concat_eq_append,
        List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil]
      exact @_root_.Quiver.Path.end_mem_vertices _ ⟨(gammaDigraph m n).AdjHom⟩ _ _ q'
  obtain ⟨u, hadj, hu⟩ := hs₁ (TauCeti.splitPrefix p hv) hxy
  refine ⟨u, hadj, ?_⟩
  rw [← TauCeti.splitPrefix_comp_splitSuffix p hv, TauCeti.ArrowWalk.vertices_comp,
    List.mem_append]
  exact Or.inl hu

private lemma mem_vertices_grid_of_hasAllLTurnsGe {m n : ℕ} {i k : Fin m} {j : Fin n}
    (hki : k < i)
    {p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row k) (.col j)}
    (hp : hasAllLTurnsGe (Matrix.cauchonRevIdx i j) p) :
    GammaVertex.grid i j ∈ p.vertices := by
  by_cases him : i.1 + 1 = m
  · have hlast := grid_last_row_mem_vertices p
    rwa [show (⟨m - 1, Nat.sub_lt i.pos zero_lt_one⟩ : Fin m) = i from
      Fin.ext (by dsimp; omega)] at hlast
  · have hi1_lt : i.1 + 1 < m := by have := i.2; omega
    let i1 : Fin m := ⟨i.1 + 1, hi1_lt⟩
    obtain ⟨b, hb⟩ := exists_grid_in_row_of_bounds (a := i1)
      (by simp [i1]; have : k.1 < i.1 := hki; omega)
      (by simp [i1]; omega) p
    have hbj : b = j := col_eq_of_row_gt_of_hasAllLTurnsGe hki.le hp
      (Fin.lt_def.mpr (by dsimp [i1]; omega)) hb
    have hb' : GammaVertex.grid i1 j ∈ p.vertices := hbj ▸ hb
    obtain ⟨z, hadj, hzp⟩ := exists_pred_in_splitPrefix p hb' (by simp)
    cases z with
    | col _ => exact absurd hadj (not_gammaDigraph_adj_col _ _)
    | row ir =>
      obtain ⟨hir, _⟩ := (gammaDigraph_adj_row_grid ir i1 j).mp hadj
      have hir_k : ir = k := (row_mem_vertices_iff p).mp hzp
      have : k.1 = i.1 + 1 := by simp [i1, ← hir_k, hir]
      have : k.1 < i.1 := hki; omega
    | grid iz jz =>
      rcases (gammaDigraph_adj_grid_grid iz i1 jz j).mp hadj with ⟨rfl, hjz⟩ | ⟨hiz, rfl⟩
      · have hjz_eq : jz = j := col_eq_of_row_gt_of_hasAllLTurnsGe hki.le hp
          (Fin.lt_def.mpr (by dsimp [i1]; omega)) hzp
        have hjz_val : jz.1 = j.1 := congrArg Fin.val hjz_eq
        omega
      · rwa [show iz = i from Fin.ext (by dsimp [i1] at hiz; omega)] at hzp

private lemma prefix_enters_vert_of_hasAllLTurnsGe {m n : ℕ} {i k : Fin m} {j : Fin n}
    (hki : k < i)
    {q : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row k) (.col j)}
    (hq : hasAllLTurnsGe (Matrix.cauchonRevIdx i j) q)
    (hv : GammaVertex.grid i j ∈ q.vertices) :
    ∃ (q₀ : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row k)
          (.grid ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩ j))
      (e : (gammaDigraph m n).AdjHom
          (.grid ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩ j) (.grid i j)),
      TauCeti.splitPrefix q hv = q₀.cons e := by
  let _ : _root_.Quiver (GammaVertex m n) := ⟨(gammaDigraph m n).AdjHom⟩
  let q₂ := TauCeti.splitSuffix q hv
  rcases exists_LTurn_of_horiz_in_row hki j (TauCeti.splitPrefix q hv) with
      ⟨q₀, e, heq⟩ | ⟨b₁, hb₁, hmem⟩
  · exact ⟨q₀, e, heq⟩
  · exfalso
    cases hq₁ : TauCeti.splitPrefix q hv with
    | @cons u _ q' e' =>
      have hmem_v : (i, b₁, false) ∈ gammaVerticesTurnSeq (q'.cons e').vertices := by
        rw [← hq₁]; exact hmem
      have hmem_q : (i, b₁, false) ∈ gammaPathTurnSeq q := by
        rw [gammaPathTurnSeq_def, ← TauCeti.splitPrefix_comp_splitSuffix q hv, hq₁]
        exact mem_gammaVerticesTurnSeq_comp_left q' e' q₂ hmem_v
      have hlt_rev : Matrix.cauchonRevIdx i b₁ < Matrix.cauchonRevIdx i j :=
        (Matrix.cauchonRevIdx_lt_iff i i j b₁).mpr (Or.inr ⟨rfl, hb₁⟩)
      exact hlt_rev.not_ge (hq _ hmem_q rfl)

private lemma walk_vertices_length_ge_two {m n : ℕ} {x y : GammaVertex m n} (hxy : x ≠ y)
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x y) :
    2 ≤ p.vertices.length := by
  cases p with
  | nil => exact absurd rfl hxy
  | cons _ _ => rw [@TauCeti.ArrowWalk.vertices_cons _ (gammaDigraph m n).AdjHom]; simp

private lemma pathTurnSeq_join_gridToCol {m n : ℕ} {i k : Fin m} {j : Fin n}
    (hki : k < i)
    (q₀ : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row k)
      (.grid ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩ j))
    (e : (gammaDigraph m n).AdjHom
      (.grid ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩ j) (.grid i j)) :
    gammaPathTurnSeq ((q₀.cons e).comp (gammaGridToCol i j)) =
      gammaVerticesTurnSeq (q₀.cons e).vertices := by
  have hcol := gammaVerticesTurnSeq_of_col_walk (j := j) rfl rfl (gammaGridToCol i j)
  have hlen := walk_vertices_length_ge_two (by simp) (gammaGridToCol i j)
  obtain ⟨v₀, w, l₂, hcons⟩ :
      ∃ v₀ w l₂, (gammaGridToCol i j).vertices = v₀ :: w :: l₂ := by
    cases hv : (gammaGridToCol i j).vertices with
    | nil => simp [hv] at hlen
    | cons a t => cases t with | nil => simp [hv] at hlen | cons b l₂ => exact ⟨a, b, l₂, rfl⟩
  have hhead : v₀ = .grid i j := by
    have hh := @_root_.Quiver.Path.vertices_head? _ ⟨(gammaDigraph m n).AdjHom⟩ _ _
      (gammaGridToCol i j)
    change (gammaGridToCol i j).vertices.head? = some (.grid i j) at hh
    rw [hcons] at hh; exact Option.some.inj hh
  subst hhead
  have hch := Digraph.isChain_vertices (gammaGridToCol i j)
  rw [hcons, List.isChain_cons_cons] at hch
  have hwmem : w ∈ (gammaGridToCol i j).vertices := by rw [hcons]; simp
  have hwcol_b := gammaColBound_mem_vertices (gammaGridToCol i j) hwmem
  have hwcol : gammaColBound w = j.1 := le_antisymm hwcol_b.2 hwcol_b.1
  have htr : gammaTripleTurn (.grid ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩ j)
      (.grid i j) w = none := by
    have hne : (⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩ : Fin m) ≠ i :=
      Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp; have : k.1 < i.1 := hki; omega))
    have hv₀ : isGammaVertStep (.grid ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩ j)
        (.grid i j) = true := by
      rw [isGammaVertStep_grid_grid, bne_iff_ne]; exact hne
    have hv₁ : isGammaVertStep (.grid i j) w = true := by
      cases w with
      | row _ => exact absurd hch.1 (not_gammaDigraph_adj_row _ _)
      | col _ => exact isGammaVertStep_col _ _
      | grid aw bw =>
        have hbw : bw = j := Fin.ext (by simpa using hwcol); subst bw
        rcases (gammaDigraph_adj_grid_grid i aw j j).mp hch.1 with ⟨_, _⟩ | ⟨hi, _⟩
        · omega
        · rw [isGammaVertStep_grid_grid, bne_iff_ne]; omega
    rw [gammaTripleTurn_adj_step e.down hch.1, hv₀, hv₁]; rfl
  rw [gammaPathTurnSeq_def, gammaPathTurnSeq_comp q₀ e (gammaGridToCol i j) hcons, htr,
    hcol, Option.toList_none, List.append_nil, List.append_nil]

private lemma pathTurnSeq_join_horiz_gridToCol {m n : ℕ} {i k : Fin m} {j l : Fin n}
    (hki : k < i) (hlj : l < j)
    (q₀ : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row k)
      (.grid ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩ j))
    (e : (gammaDigraph m n).AdjHom
      (.grid ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩ j) (.grid i j)) :
    gammaPathTurnSeq
        ((q₀.cons e).comp ((gammaHorizWalk i hlj.le).comp (gammaGridToCol i l))) =
      gammaVerticesTurnSeq (q₀.cons e).vertices ++ [(i, j, false), (i, l, true)] := by
  have hcol := gammaVerticesTurnSeq_of_col_walk (j := l) rfl rfl (gammaGridToCol i l)
  have hrow := gammaVerticesTurnSeq_of_row_walk (i := i) rfl rfl (gammaHorizWalk i hlj.le)
  have hh_last : ∃ (h₀ : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.grid i j)
        (.grid i ⟨l.1 + 1, Nat.lt_of_le_of_lt hlj j.2⟩))
      (eh : (gammaDigraph m n).AdjHom (.grid i ⟨l.1 + 1, Nat.lt_of_le_of_lt hlj j.2⟩)
        (.grid i l)),
      gammaHorizWalk i hlj.le = h₀.cons eh := by
    have hgen : ∀ (w : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.grid i j) (.grid i l)),
        ∃ (h₀ : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.grid i j)
            (.grid i ⟨l.1 + 1, Nat.lt_of_le_of_lt hlj j.2⟩))
          (eh : (gammaDigraph m n).AdjHom (.grid i ⟨l.1 + 1, Nat.lt_of_le_of_lt hlj j.2⟩)
            (.grid i l)), w = h₀.cons eh := by
      intro w
      cases w with
      | nil => exact absurd rfl hlj.ne
      | @cons z _ h₀ eh =>
        cases z with
        | row ir =>
          exact absurd ((mem_vertices_row_iff h₀ ir).mp
            (@_root_.Quiver.Path.end_mem_vertices _ ⟨(gammaDigraph m n).AdjHom⟩ _ _ h₀))
            (by simp)
        | col _ => exact absurd eh.down (not_gammaDigraph_adj_col _ _)
        | grid az bz =>
          have haz : az = i := Fin.ext (by
            have h1 := gammaRowBound_le_of_walk h₀
            have h2 := gammaRowBound_le_of_adj eh.down
            simp at h1 h2; omega)
          subst az
          rcases (gammaDigraph_adj_grid_grid i i bz l).mp eh.down with ⟨_, hb⟩ | ⟨ha, _⟩
          · obtain rfl : bz = ⟨l.1 + 1, Nat.lt_of_le_of_lt hlj j.2⟩ :=
              Fin.ext (by dsimp; omega)
            exact ⟨h₀, eh, rfl⟩
          · omega
    exact hgen (gammaHorizWalk i hlj.le)
  obtain ⟨h₀, eh, hheq⟩ := hh_last
  have hlen_c := walk_vertices_length_ge_two (by simp) (gammaGridToCol i l)
  obtain ⟨vc, wc, lc, hcons_c⟩ :
      ∃ vc wc lc, (gammaGridToCol i l).vertices = vc :: wc :: lc := by
    cases hv : (gammaGridToCol i l).vertices with
    | nil => simp [hv] at hlen_c
    | cons a t => cases t with | nil => simp [hv] at hlen_c | cons b lc => exact ⟨a, b, lc, rfl⟩
  have hvc : vc = .grid i l := by
    have hh := @_root_.Quiver.Path.vertices_head? _ ⟨(gammaDigraph m n).AdjHom⟩ _ _
      (gammaGridToCol i l)
    change (gammaGridToCol i l).vertices.head? = some (.grid i l) at hh
    rw [hcons_c] at hh; exact Option.some.inj hh
  subst hvc
  have hch_c := Digraph.isChain_vertices (gammaGridToCol i l)
  rw [hcons_c, List.isChain_cons_cons] at hch_c
  have hwc_mem : wc ∈ (gammaGridToCol i l).vertices := by rw [hcons_c]; simp
  have hwc_b := gammaColBound_mem_vertices (gammaGridToCol i l) hwc_mem
  have hwc_col : gammaColBound wc = l.1 := le_antisymm hwc_b.2 hwc_b.1
  have htr_c : gammaTripleTurn (.grid i ⟨l.1 + 1, Nat.lt_of_le_of_lt hlj j.2⟩) (.grid i l) wc =
      some (i, l, true) := by
    have hv₀ : isGammaVertStep (.grid i ⟨l.1 + 1, Nat.lt_of_le_of_lt hlj j.2⟩) (.grid i l) =
        false := by
      rw [isGammaVertStep_grid_grid]; simp
    have hv₁ : isGammaVertStep (.grid i l) wc = true := by
      cases wc with
      | row _ => exact absurd hch_c.1 (not_gammaDigraph_adj_row _ _)
      | col _ => exact isGammaVertStep_col _ _
      | grid aw bw =>
        have hbw : bw = l := Fin.ext (by simpa using hwc_col); subst bw
        rcases (gammaDigraph_adj_grid_grid i aw l l).mp hch_c.1 with ⟨_, _⟩ | ⟨hi, _⟩
        · omega
        · rw [isGammaVertStep_grid_grid, bne_iff_ne]; omega
    rw [gammaTripleTurn_adj_step eh.down hch_c.1, hv₀, hv₁]; rfl
  have hmid : gammaVerticesTurnSeq ((gammaHorizWalk i hlj.le).comp (gammaGridToCol i l)).vertices =
      [(i, l, true)] := by
    rw [hheq, gammaPathTurnSeq_comp h₀ eh (gammaGridToCol i l) hcons_c, ← hheq, hrow,
      hcol, htr_c]
    simp
  have hlen_m := walk_vertices_length_ge_two (by simp)
    ((gammaHorizWalk i hlj.le).comp (gammaGridToCol i l))
  obtain ⟨vm, wm, lm, hcons_m⟩ : ∃ vm wm lm,
      ((gammaHorizWalk i hlj.le).comp (gammaGridToCol i l)).vertices = vm :: wm :: lm := by
    cases hv : ((gammaHorizWalk i hlj.le).comp (gammaGridToCol i l)).vertices with
    | nil => simp [hv] at hlen_m
    | cons a t => cases t with | nil => simp [hv] at hlen_m | cons b lm => exact ⟨a, b, lm, rfl⟩
  have hvm : vm = .grid i j := by
    have hh := @_root_.Quiver.Path.vertices_head? _ ⟨(gammaDigraph m n).AdjHom⟩ _ _
      ((gammaHorizWalk i hlj.le).comp (gammaGridToCol i l))
    change ((gammaHorizWalk i hlj.le).comp (gammaGridToCol i l)).vertices.head? =
      some (.grid i j) at hh
    rw [hcons_m] at hh; exact Option.some.inj hh
  subst hvm
  have hch_m := Digraph.isChain_vertices ((gammaHorizWalk i hlj.le).comp (gammaGridToCol i l))
  rw [hcons_m, List.isChain_cons_cons] at hch_m
  have hmem_wm : wm ∈ (gammaHorizWalk i hlj.le).vertices := by
    have h1 := walk_vertices_length_ge_two
      (by intro h; exact hlj.ne (GammaVertex.grid.inj h).2.symm) (gammaHorizWalk i hlj.le)
    cases hvh : (gammaHorizWalk i hlj.le).vertices with
    | nil => simp [hvh] at h1
    | cons a t =>
      cases t with
      | nil => simp [hvh] at h1
      | cons b t' =>
        have hcv : ((gammaHorizWalk i hlj.le).comp (gammaGridToCol i l)).vertices =
            (gammaHorizWalk i hlj.le).vertices.dropLast ++ .grid i l :: wc :: lc := by
          rw [TauCeti.ArrowWalk.vertices_comp, hcons_c]
        cases t' with
        | nil =>
          have hlast_h : b = .grid i l := by
            have hlh := (@_root_.Quiver.Path.dropLast_append_end_eq _
              ⟨(gammaDigraph m n).AdjHom⟩ _ _ (gammaHorizWalk i hlj.le)).symm
            change (gammaHorizWalk i hlj.le).vertices =
              (gammaHorizWalk i hlj.le).vertices.dropLast ++ [.grid i l] at hlh
            rw [hvh, List.dropLast_cons_of_ne_nil (by simp), List.dropLast_singleton] at hlh
            exact (List.cons.inj (List.cons.inj hlh).2).1
          rw [hvh, List.dropLast_cons_of_ne_nil (by simp), List.dropLast_singleton] at hcv
          rw [hcons_m] at hcv
          have hwm_eq : wm = .grid i l := (List.cons.inj (List.cons.inj hcv).2).1
          rw [hwm_eq, hlast_h]; simp
        | cons c t'' =>
          rw [hvh, List.dropLast_cons_of_ne_nil (by simp),
            List.dropLast_cons_of_ne_nil (by simp)] at hcv
          rw [hcons_m] at hcv
          have hwm_eq : wm = b := (List.cons.inj (List.cons.inj hcv).2).1
          rw [hwm_eq]; simp
  have hwm_r := gammaRowBound_mem_vertices (gammaHorizWalk i hlj.le) hmem_wm
  have hwm_row : wm = .grid i ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.1 1) j.2⟩ := by
    cases wm with
    | row _ => exact absurd hch_m.1 (not_gammaDigraph_adj_row _ _)
    | col _ => simp at hwm_r; have := i.2; omega
    | grid am bm =>
      have ham : am = i := Fin.ext (by simp at hwm_r; omega)
      subst am
      rcases (gammaDigraph_adj_grid_grid i i j bm).mp hch_m.1 with ⟨_, hb⟩ | ⟨ha, _⟩
      · exact congrArg (GammaVertex.grid i) (Fin.ext (by dsimp; omega))
      · omega
  have htr_m : gammaTripleTurn (.grid ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩ j)
      (.grid i j) wm = some (i, j, false) := by
    have hne : (⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩ : Fin m) ≠ i :=
      Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp; have : k.1 < i.1 := hki; omega))
    have hv₀ : isGammaVertStep (.grid ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩ j)
        (.grid i j) = true := by
      rw [isGammaVertStep_grid_grid, bne_iff_ne]; exact hne
    have hv₁ : isGammaVertStep (.grid i j) wm = false := by
      rw [hwm_row, isGammaVertStep_grid_grid]; simp
    rw [gammaTripleTurn_adj_step e.down hch_m.1, hv₀, hv₁]; rfl
  rw [gammaPathTurnSeq_def,
    gammaPathTurnSeq_comp q₀ e ((gammaHorizWalk i hlj.le).comp (gammaGridToCol i l)) hcons_m,
    hmid, htr_m]
  simp [List.append_assoc]

private lemma split_LTurn_at_pivot {m n : ℕ} {i k : Fin m} {j l : Fin n}
    (hki : k < i) (hlj : l < j)
    {p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row k) (.col l)}
    (hp : hasAllLTurnsGe (Matrix.cauchonRevIdx i j) p)
    (hij : (i, j, false) ∈ gammaPathTurnSeq p) :
    ∃ (p₀ : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row k)
          (.grid ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩ j))
      (e : (gammaDigraph m n).AdjHom
          (.grid ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩ j) (.grid i j)),
      p = (p₀.cons e).comp ((gammaHorizWalk i hlj.le).comp (gammaGridToCol i l)) := by
  have haux : ∀ (lv : List (GammaVertex m n)), lv.IsChain (gammaDigraph m n).Adj →
      (i, j, false) ∈ gammaVerticesTurnSeq lv →
      GammaVertex.grid i j ∈ lv ∧
        GammaVertex.grid i ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.1 1) j.2⟩ ∈ lv := by
    intro lv hc hmem
    induction lv with
    | nil => rw [gammaVerticesTurnSeq_nil] at hmem; cases hmem
    | cons x tl ih =>
      cases tl with
      | nil => rw [gammaVerticesTurnSeq_singleton] at hmem; cases hmem
      | cons y tl' =>
        cases tl' with
        | nil => rw [gammaVerticesTurnSeq_pair] at hmem; cases hmem
        | cons z rest =>
          rw [gammaVerticesTurnSeq_cons₃, List.mem_append] at hmem
          rcases hmem with htr | hrest
          · rw [Option.mem_toList] at htr
            obtain ⟨i₁, j₁, j₂, rfl, heq, rfl, hne⟩ := eq_of_gammaTripleTurn_eq_some_false htr
            cases heq
            rw [List.isChain_cons_cons] at hc
            obtain ⟨_, hc2⟩ := hc
            rw [List.isChain_cons_cons] at hc2
            obtain ⟨hadj2, _⟩ := hc2
            rcases (gammaDigraph_adj_grid_grid i i j j₂).mp hadj2 with ⟨_, hj₂⟩ | ⟨ha, _⟩
            · obtain rfl : j₂ = ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.1 1) j.2⟩ :=
                Fin.ext (by dsimp; omega)
              exact ⟨by simp, by simp⟩
            · omega
          · rw [List.isChain_cons_cons] at hc
            obtain ⟨hm1, hm2⟩ := ih hc.2 hrest
            exact ⟨List.mem_cons_of_mem _ hm1, List.mem_cons_of_mem _ hm2⟩
  rw [gammaPathTurnSeq_def] at hij
  obtain ⟨hv_ij, hv_prev⟩ := haux p.vertices (Digraph.isChain_vertices p) hij
  let p₁ := TauCeti.splitPrefix p hv_ij
  let p₂ := TauCeti.splitSuffix p hv_ij
  have hp₂_eq : p₂ = (gammaHorizWalk i hlj.le).comp (gammaGridToCol i l) := by
    have hv_il : GammaVertex.grid i l ∈ p₂.vertices := by
      by_cases him : i.1 + 1 = m
      · have hlast := grid_last_row_mem_vertices_of_ne_col p₂ (by simp) i.pos
        rwa [show (⟨m - 1, Nat.sub_lt i.pos zero_lt_one⟩ : Fin m) = i from
          Fin.ext (by dsimp; omega)] at hlast
      · have hi1_lt : i.1 + 1 < m := by have := i.2; omega
        let i1 : Fin m := ⟨i.1 + 1, hi1_lt⟩
        obtain ⟨b, hb⟩ := exists_grid_in_row_of_bounds (a := i1)
          (by simp [i1]) (by simp [i1]; omega) p₂
        have hbp : GammaVertex.grid i1 b ∈ p.vertices := by
          rw [← TauCeti.splitPrefix_comp_splitSuffix p hv_ij, TauCeti.ArrowWalk.vertices_comp,
            List.mem_append]
          exact Or.inr hb
        have hbl : b = l := col_eq_of_row_gt_of_hasAllLTurnsGe hki.le hp
          (Fin.lt_def.mpr (by dsimp [i1]; omega)) hbp
        have hb' : GammaVertex.grid i1 l ∈ p₂.vertices := hbl ▸ hb
        obtain ⟨z, hadj, hzp₂⟩ := exists_pred_in_splitPrefix p₂ hb' (by
          intro h
          have heq := congrArg Fin.val (GammaVertex.grid.inj h).1
          dsimp [i1] at heq
          omega)
        have hzp : z ∈ p.vertices := by
          rw [← TauCeti.splitPrefix_comp_splitSuffix p hv_ij, TauCeti.ArrowWalk.vertices_comp,
            List.mem_append]
          exact Or.inr hzp₂
        cases z with
        | col _ => exact absurd hadj (not_gammaDigraph_adj_col _ _)
        | row ir =>
          have hrow_in : ir = k := (row_mem_vertices_iff p).mp hzp
          have hrb := (gammaRowBound_mem_vertices p₂ hzp₂).1
          simp only [gammaRowBound_grid, gammaRowBound_row] at hrb
          have : k.1 < i.1 := hki; subst hrow_in; omega
        | grid iz jz =>
          rcases (gammaDigraph_adj_grid_grid iz i1 jz l).mp hadj with
              ⟨rfl, hjz⟩ | ⟨hiz, rfl⟩
          · have hjz_eq : jz = l := col_eq_of_row_gt_of_hasAllLTurnsGe hki.le hp
              (Fin.lt_def.mpr (by dsimp [i1]; omega)) hzp
            have hjz_val : jz.1 = l.1 := congrArg Fin.val hjz_eq
            omega
          · rwa [show iz = i from Fin.ext (by dsimp [i1] at hiz; omega)] at hzp₂
    rw [← TauCeti.splitPrefix_comp_splitSuffix p₂ hv_il,
      eq_gammaHorizWalk i hlj.le (TauCeti.splitPrefix p₂ hv_il),
      eq_gammaGridToCol i l (TauCeti.splitSuffix p₂ hv_il)]
  rcases exists_LTurn_of_horiz_in_row hki j (TauCeti.splitPrefix p hv_ij) with
      ⟨p₀, e, heq⟩ | ⟨b₁, hb₁, hmem⟩
  · refine ⟨p₀, e, ?_⟩
    rw [← TauCeti.splitPrefix_comp_splitSuffix p hv_ij, heq, ← hp₂_eq]
  · exfalso
    let _ : _root_.Quiver (GammaVertex m n) := ⟨(gammaDigraph m n).AdjHom⟩
    cases hp₁ : TauCeti.splitPrefix p hv_ij with
    | @cons u _ p' e' =>
      have hmem_v : (i, b₁, false) ∈ gammaVerticesTurnSeq (p'.cons e').vertices := by
        rw [← hp₁]; exact hmem
      have hmem_p : (i, b₁, false) ∈ gammaPathTurnSeq p := by
        rw [gammaPathTurnSeq_def, ← TauCeti.splitPrefix_comp_splitSuffix p hv_ij, hp₁]
        exact mem_gammaVerticesTurnSeq_comp_left p' e' p₂ hmem_v
      have hlt_rev : Matrix.cauchonRevIdx i b₁ < Matrix.cauchonRevIdx i j :=
        (Matrix.cauchonRevIdx_lt_iff i i j b₁).mpr (Or.inr ⟨rfl, hb₁⟩)
      exact hlt_rev.not_ge (hp _ hmem_p rfl)

/-- **Path-deletion theorem**: after `s` steps of Cauchon's deleting derivations algorithm on
`gammaScaffoldingMatrix T` (for a positive matrix `T`), entry `(k, l)` equals the sum of path
weights over walks `row k → col l` whose $\reflectbox{L}$-turns all have reverse-lexicographic
index `≥ s`. -/
theorem cauchonAt_gammaScaffoldingMatrix_eq_sum {m n : ℕ}
    {T : Matrix (Fin m) (Fin n) ℝ} (hT : IsPositiveMatrix T)
    (s : ℕ) (k : Fin m) (l : Fin n) :
    Matrix.cauchonAt (gammaScaffoldingMatrix T) s k l =
      ∑ p ∈ (TauCeti.arrowWalkFinset (gammaQuiver_isAcyclic m n) (.row k) (.col l)).filter
          (hasAllLTurnsGe s),
        TauCeti.pathWeight (gammaEdgeWeight T) p := by
  classical
  induction s generalizing k l with
  | zero =>
    rw [Matrix.cauchonAt_zero, gammaScaffoldingMatrix_apply, TauCeti.totalPathWeight_def,
      Finset.filter_eq_self.mpr]
    intro p _ t _ _
    exact Nat.zero_le _
  | succ s ih =>
    by_cases hs : s < m * n
    · let i : Fin m := ⟨m - 1 - s / n, Matrix.cauchonAt_rowLt hs⟩
      let j : Fin n := ⟨n - 1 - s % n, Matrix.cauchonAt_colLt hs⟩
      have hrev : Matrix.cauchonRevIdx i j = s := by
        have hn : 0 < n := l.pos
        have hq : s / n < m := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hr : s % n < n := Nat.mod_lt s hn
        rw [Matrix.cauchonRevIdx_def]
        change (m - 1 - (m - 1 - s / n)) * n + (n - 1 - (n - 1 - s % n)) = s
        rw [Nat.sub_sub_self (Nat.le_sub_one_of_lt hq),
          Nat.sub_sub_self (Nat.le_sub_one_of_lt hr), mul_comm, Nat.div_add_mod]
      rw [Matrix.cauchonAt_succ_of_lt _ hs, Matrix.cauchonStep_apply]
      change (if k < i ∧ l < j then
          Matrix.cauchonAt (gammaScaffoldingMatrix T) s k l -
            Matrix.cauchonAt (gammaScaffoldingMatrix T) s k j *
              (Matrix.cauchonAt (gammaScaffoldingMatrix T) s i j)⁻¹ *
              Matrix.cauchonAt (gammaScaffoldingMatrix T) s i l
        else Matrix.cauchonAt (gammaScaffoldingMatrix T) s k l) = _
      split_ifs with hkl
      · obtain ⟨hki, hlj⟩ := hkl
        have hrow_i : ∀ v : Fin n,
            Matrix.cauchonAt (gammaScaffoldingMatrix T) s i v = T i v := by
          intro v
          rw [ih i v]
          have hfilt :
              (TauCeti.arrowWalkFinset (gammaQuiver_isAcyclic m n) (.row i) (.col v)).filter
                  (hasAllLTurnsGe s) = {primaryGammaPath i v} := by
            ext p
            simp only [Finset.mem_filter, TauCeti.mem_arrowWalkFinset, true_and,
              Finset.mem_singleton]
            constructor
            · intro hp
              exact row_eq_primaryGammaPath_of_hasAllLTurnsGe (hrev.symm ▸ hp)
            · rintro rfl
              intro t ht htf
              rw [gammaPathTurnSeq_primaryGammaPath, List.mem_singleton] at ht
              rw [ht] at htf
              cases htf
          rw [hfilt, Finset.sum_singleton, pathWeight_primaryGammaPath hT]
        rw [hrow_i j, hrow_i l, ih k l, ih k j]
        let Fkl := (TauCeti.arrowWalkFinset (gammaQuiver_isAcyclic m n) (.row k) (.col l)).filter
          (hasAllLTurnsGe s)
        have hsplit : ∑ p ∈ Fkl, TauCeti.pathWeight (gammaEdgeWeight T) p =
            (∑ p ∈ Fkl.filter (fun p ↦ (i, j, false) ∈ gammaPathTurnSeq p),
              TauCeti.pathWeight (gammaEdgeWeight T) p) +
            (∑ p ∈ Fkl.filter (fun p ↦ (i, j, false) ∉ gammaPathTurnSeq p),
              TauCeti.pathWeight (gammaEdgeWeight T) p) :=
          (Finset.sum_filter_add_sum_filter_not Fkl
            (fun p ↦ (i, j, false) ∈ gammaPathTurnSeq p) _).symm
        have hnot_eq : Fkl.filter (fun p ↦ (i, j, false) ∉ gammaPathTurnSeq p) =
            (TauCeti.arrowWalkFinset (gammaQuiver_isAcyclic m n) (.row k) (.col l)).filter
              (hasAllLTurnsGe (s + 1)) := by
          ext p
          simp only [Fkl, Finset.mem_filter, TauCeti.mem_arrowWalkFinset, true_and]
          constructor
          · rintro ⟨hp, hnot⟩ t ht htf
            have hge := hp t ht htf
            have hne : Matrix.cauchonRevIdx t.1 t.2.1 ≠ s := by
              intro heq
              obtain ⟨ha, hb⟩ := Matrix.cauchonRevIdx_inj (heq.trans hrev.symm)
              have ht_eq : t = (i, j, false) := Prod.ext ha (Prod.ext hb htf)
              exact hnot (ht_eq ▸ ht)
            omega
          · intro hp
            refine ⟨fun t ht htf ↦ Nat.le_of_succ_le (hp t ht htf), fun hmem ↦ ?_⟩
            have hlt : s + 1 ≤ Matrix.cauchonRevIdx i j := hp (i, j, false) hmem rfl
            rw [hrev] at hlt
            omega
        have hhas_eq :
            (∑ p ∈ Fkl.filter (fun p ↦ (i, j, false) ∈ gammaPathTurnSeq p),
              TauCeti.pathWeight (gammaEdgeWeight T) p) =
            (∑ q ∈ (TauCeti.arrowWalkFinset (gammaQuiver_isAcyclic m n) (.row k) (.col j)).filter
                (hasAllLTurnsGe s),
              TauCeti.pathWeight (gammaEdgeWeight T) q) * (T i j)⁻¹ * T i l := by
          let Fkj := (TauCeti.arrowWalkFinset (gammaQuiver_isAcyclic m n) (.row k) (.col j)).filter
            (hasAllLTurnsGe s)
          have hsum_eq :
              (∑ q ∈ Fkj, TauCeti.pathWeight (gammaEdgeWeight T) q) * (T i j)⁻¹ * T i l =
              ∑ q ∈ Fkj, TauCeti.pathWeight (gammaEdgeWeight T) q * ((T i j)⁻¹ * T i l) := by
            rw [mul_assoc, Finset.sum_mul]
          rw [hsum_eq]
          refine (Finset.sum_bij
            (fun q hq ↦ (TauCeti.splitPrefix q
              (mem_vertices_grid_of_hasAllLTurnsGe hki
                (hrev.symm ▸ (Finset.mem_filter.mp hq).2))).comp
              ((gammaHorizWalk i hlj.le).comp (gammaGridToCol i l)))
            ?_ ?_ ?_ ?_).symm
          · intro q hq
            have hv := mem_vertices_grid_of_hasAllLTurnsGe hki
              (hrev.symm ▸ (Finset.mem_filter.mp hq).2)
            obtain ⟨q₀, e, heq⟩ := prefix_enters_vert_of_hasAllLTurnsGe hki
              (hrev.symm ▸ (Finset.mem_filter.mp hq).2) hv
            have hq_form : q = (q₀.cons e).comp (gammaGridToCol i j) := by
              rw [← TauCeti.splitPrefix_comp_splitSuffix q hv, heq,
                eq_gammaGridToCol i j (TauCeti.splitSuffix q hv)]
            have hseq_q := pathTurnSeq_join_gridToCol hki q₀ e
            have hseq_p := pathTurnSeq_join_horiz_gridToCol hki hlj q₀ e
            rw [heq]
            simp only [Fkl, Finset.mem_filter, TauCeti.mem_arrowWalkFinset, true_and]
            refine ⟨fun t ht htf ↦ ?_, ?_⟩
            · rw [hseq_p, List.mem_append] at ht
              rcases ht with htq | htail
              · rw [← hseq_q, ← hq_form] at htq
                exact (Finset.mem_filter.mp hq).2 t htq htf
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at htail
                rcases htail with rfl | rfl
                · exact hrev.ge
                · cases htf
            · rw [hseq_p, List.mem_append]
              exact Or.inr (by simp)
          · intro q₁ hq₁ q₂ hq₂ heq
            have hv₁ := mem_vertices_grid_of_hasAllLTurnsGe hki
              (hrev.symm ▸ (Finset.mem_filter.mp hq₁).2)
            have hv₂ := mem_vertices_grid_of_hasAllLTurnsGe hki
              (hrev.symm ▸ (Finset.mem_filter.mp hq₂).2)
            have hpre := (TauCeti.arrowWalk_comp_inj_of_isAcyclic (gammaQuiver_isAcyclic m n) heq).1
            rw [← TauCeti.splitPrefix_comp_splitSuffix q₁ hv₁,
              ← TauCeti.splitPrefix_comp_splitSuffix q₂ hv₂, hpre,
              eq_gammaGridToCol i j (TauCeti.splitSuffix q₁ hv₁),
              eq_gammaGridToCol i j (TauCeti.splitSuffix q₂ hv₂)]
          · intro p hp
            simp only [Fkl, Finset.mem_filter, TauCeti.mem_arrowWalkFinset, true_and] at hp
            obtain ⟨hp_ge, hp_mem⟩ := hp
            obtain ⟨p₀, e, hp_eq⟩ := split_LTurn_at_pivot hki hlj (hrev.symm ▸ hp_ge) hp_mem
            let q := (p₀.cons e).comp (gammaGridToCol i j)
            have hseq_q := pathTurnSeq_join_gridToCol hki p₀ e
            have hseq_p := pathTurnSeq_join_horiz_gridToCol hki hlj p₀ e
            have hq_ge : hasAllLTurnsGe s q := by
              intro t ht htf
              rw [hseq_q] at ht
              have htp : t ∈ gammaPathTurnSeq p := by
                rw [hp_eq, hseq_p, List.mem_append]
                exact Or.inl ht
              exact hp_ge t htp htf
            have hmem_q : q ∈ Fkj :=
              Finset.mem_filter.mpr ⟨TauCeti.mem_arrowWalkFinset _ _, hq_ge⟩
            have hpre : TauCeti.splitPrefix q
                (mem_vertices_grid_of_hasAllLTurnsGe hki
                  (hrev.symm ▸ (Finset.mem_filter.mp hmem_q).2)) = p₀.cons e :=
              (TauCeti.splitPrefix_splitSuffix_eq_of_comp (gammaQuiver_isAcyclic m n)
                (mem_vertices_grid_of_hasAllLTurnsGe hki
                  (hrev.symm ▸ (Finset.mem_filter.mp hmem_q).2))
                (p₀.cons e) (gammaGridToCol i j) rfl).1
            refine ⟨q, hmem_q, ?_⟩
            rw [hpre, ← hp_eq]
          · intro q hq
            have hv := mem_vertices_grid_of_hasAllLTurnsGe hki
              (hrev.symm ▸ (Finset.mem_filter.mp hq).2)
            have hq_eq : q = (TauCeti.splitPrefix q hv).comp (gammaGridToCol i j) := by
              rw [← eq_gammaGridToCol i j (TauCeti.splitSuffix q hv),
                TauCeti.splitPrefix_comp_splitSuffix]
            conv_lhs => rw [hq_eq]
            rw [TauCeti.pathWeight_comp, TauCeti.pathWeight_comp, TauCeti.pathWeight_comp,
              pathWeight_gammaGridToCol, pathWeight_gammaGridToCol,
              pathWeight_gammaHorizWalk_of_lt T i hlj (fun c _ _ ↦ (hT i c).ne'),
              mul_one, mul_one, mul_comm (T i l) (T i j)⁻¹]
        rw [hsplit, hnot_eq, hhas_eq, add_sub_cancel_left]
      · rw [ih k l]
        congr 1
        ext p
        simp only [Finset.mem_filter, TauCeti.mem_arrowWalkFinset, true_and]
        refine ⟨fun hp t ht htf ↦ ?_, fun hp t ht htf ↦ Nat.le_of_succ_le (hp t ht htf)⟩
        have hge := hp t ht htf
        have hne : Matrix.cauchonRevIdx t.1 t.2.1 ≠ s := by
          intro heq
          obtain ⟨ha, hb⟩ := Matrix.cauchonRevIdx_inj (heq.trans hrev.symm)
          have ht_eq : t = (i, j, false) := Prod.ext ha (Prod.ext hb htf)
          exact hkl (lTurn_mem_vertices_bounds p (ht_eq ▸ ht))
        omega
    · have hs_ge : m * n ≤ s := not_lt.mp hs
      rw [Matrix.cauchonAt_succ_of_ge _ hs_ge, ih k l]
      congr 1
      ext p
      simp only [Finset.mem_filter, TauCeti.mem_arrowWalkFinset, true_and]
      refine ⟨fun hp t ht htf ↦ ?_, fun hp t ht htf ↦ Nat.le_of_succ_le (hp t ht htf)⟩
      have hlt := Matrix.cauchonRevIdx_lt_mul t.1 t.2.1
      have hge := hp t ht htf
      omega

/-- Path-deletion formula for the intermediate Cauchon matrix `Matrix.cauchonMatrix
(gammaScaffoldingMatrix T) i j`, summing over walks `row k → col l` whose $\reflectbox{L}$-turns
all lie in `{(0, 0) ≻ ⋯ ≻ (i, j)}`. -/
theorem cauchonMatrix_gammaScaffoldingMatrix_eq_sum {m n : ℕ}
    {T : Matrix (Fin m) (Fin n) ℝ} (hT : IsPositiveMatrix T)
    (i k : Fin m) (j l : Fin n) :
    Matrix.cauchonMatrix (gammaScaffoldingMatrix T) i j k l =
      ∑ p ∈ (TauCeti.arrowWalkFinset (gammaQuiver_isAcyclic m n) (.row k) (.col l)).filter
          (fun p ↦ ∀ t ∈ gammaPathTurnSeq p, t.2.2 = false →
            t.1.1 < i.1 ∨ (t.1.1 = i.1 ∧ t.2.1.1 ≤ j.1)),
        TauCeti.pathWeight (gammaEdgeWeight T) p := by
  classical
  rw [Matrix.cauchonMatrix_def, cauchonAt_gammaScaffoldingMatrix_eq_sum hT]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext p
  simp only [Finset.mem_filter, TauCeti.mem_arrowWalkFinset, true_and, hasAllLTurnsGe_def,
    Matrix.cauchonRevIdx_le_iff, eq_comm]

/-- Applying Cauchon's deleting derivations algorithm to `gammaScaffoldingMatrix T` recovers `T`
for every entrywise positive matrix `T`. -/
theorem cauchonOutput_gammaScaffoldingMatrix {m n : ℕ}
    {T : Matrix (Fin m) (Fin n) ℝ} (hT : IsPositiveMatrix T) :
    Matrix.cauchonOutput (gammaScaffoldingMatrix T) = T := by
  classical
  ext k l
  rw [Matrix.cauchonOutput_def, cauchonAt_gammaScaffoldingMatrix_eq_sum hT]
  have hfilt :
      (TauCeti.arrowWalkFinset (gammaQuiver_isAcyclic m n) (.row k) (.col l)).filter
          (hasAllLTurnsGe (m * n)) = {primaryGammaPath k l} := by
    ext p
    simp only [Finset.mem_filter, TauCeti.mem_arrowWalkFinset, true_and, Finset.mem_singleton]
    constructor
    · intro hp
      have hnoL : ∀ t ∈ gammaPathTurnSeq p, t.2.2 = true := by
        intro t ht
        by_contra hf
        have htf : t.2.2 = false := Bool.eq_false_iff.mpr hf
        exact (Matrix.cauchonRevIdx_lt_mul t.1 t.2.1).not_ge (hp t ht htf)
      have hL0 : gammaLTurnCount p = 0 := by
        rw [gammaLTurnCount_eq_countP, List.countP_eq_zero]
        intro t ht
        simp [hnoL t ht]
      rw [← gammaGammaTurnCount_eq_one_iff, gammaGammaTurnCount_eq_LTurnCount_succ, hL0]
    · rintro rfl
      intro t ht htf
      rw [gammaPathTurnSeq_primaryGammaPath, List.mem_singleton] at ht
      rw [ht] at htf
      cases htf
  rw [hfilt, Finset.sum_singleton, pathWeight_primaryGammaPath hT]

end PathDeletion

/-! ### 4. Corollary 3.12 and the $\Gamma$-scaffolding bijection -/

section ScaffoldingBijection

/-- If `T` is entrywise strictly positive, then its $\Gamma$-scaffolding matrix
`gammaScaffoldingMatrix T` is totally positive. -/
theorem gammaScaffoldingMatrix_isTotallyPositive {m n : ℕ}
    {T : Matrix (Fin m) (Fin n) ℝ} (hT : IsPositiveMatrix T) :
    (gammaScaffoldingMatrix T).IsTotallyPositive := by
  refine Matrix.isTotallyPositive_of_forall_cauchonOutput_pos fun i j ↦ ?_
  rw [cauchonOutput_gammaScaffoldingMatrix hT]
  exact hT.pos i j

/-- For every totally positive matrix `X`, `Matrix.cauchonOutput X` is a $\Gamma$-scaffolding
of `X`. -/
theorem gammaScaffoldingMatrix_cauchonOutput {m n : ℕ}
    {X : Matrix (Fin m) (Fin n) ℝ} (hX : X.IsTotallyPositive) :
    gammaScaffoldingMatrix (Matrix.cauchonOutput X) = X := by
  apply Matrix.cauchonOutput_injective
  exact cauchonOutput_gammaScaffoldingMatrix (cauchonOutput_isPositiveMatrix hX)

/-- Uniqueness of $\Gamma$-scaffolding: any entrywise positive matrix `T` with
`gammaScaffoldingMatrix T = X` equals `Matrix.cauchonOutput X`. -/
theorem gammaScaffolding_eq_cauchonOutput_of_eq {m n : ℕ}
    {X T : Matrix (Fin m) (Fin n) ℝ} (hT : IsPositiveMatrix T)
    (hXT : gammaScaffoldingMatrix T = X) :
    T = Matrix.cauchonOutput X := by
  rw [← hXT, cauchonOutput_gammaScaffoldingMatrix hT]

/-- `gammaScaffoldingMatrix` restricts to a bijection from entrywise strictly positive
`m × n` real matrices onto totally positive `m × n` real matrices. -/
theorem gammaScaffoldingMatrix_bijOn (m n : ℕ) :
    Set.BijOn (gammaScaffoldingMatrix (m := m) (n := n))
      {T : Matrix (Fin m) (Fin n) ℝ | IsPositiveMatrix T}
      {X : Matrix (Fin m) (Fin n) ℝ | X.IsTotallyPositive} := by
  refine ⟨fun T hT ↦ gammaScaffoldingMatrix_isTotallyPositive hT, ?_, ?_⟩
  · intro T₁ hT₁ T₂ hT₂ heq
    rw [← cauchonOutput_gammaScaffoldingMatrix hT₁, heq,
      cauchonOutput_gammaScaffoldingMatrix hT₂]
  · intro X hX
    exact ⟨Matrix.cauchonOutput X, cauchonOutput_isPositiveMatrix hX,
      gammaScaffoldingMatrix_cauchonOutput hX⟩

/-- A real `m × n` matrix `X` is totally positive if and only if it is the $\Gamma$-scaffolding
matrix of some entrywise positive matrix `T`. -/
theorem isTotallyPositive_iff_exists_gammaScaffolding {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) :
    X.IsTotallyPositive ↔ ∃ T, IsPositiveMatrix T ∧ gammaScaffoldingMatrix T = X :=
  ⟨fun hX ↦ ⟨Matrix.cauchonOutput X, cauchonOutput_isPositiveMatrix hX,
      gammaScaffoldingMatrix_cauchonOutput hX⟩,
    fun ⟨_, hT, hXT⟩ ↦ hXT ▸ gammaScaffoldingMatrix_isTotallyPositive hT⟩

end ScaffoldingBijection

end Papers.arxiv_2109_06369
