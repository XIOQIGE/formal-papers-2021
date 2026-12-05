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

public import Papers.arxiv_2109_06369.GammaDigraph

/-!
# Turn Weights and Path-Weight Examples in $\Gamma$-Digraphs (`arXiv:2109.06369v1`)

This module formalizes the alternating turn-weight formula, single-turn
characterization of primary $\Gamma$-paths, and explicit small-matrix scaffolding verifications
from Section 3.1 of Karel Casteels, *Scaffoldings of Totally Positive Matrices and Line Insertion*
(`arXiv:2109.06369v1`).

## Main declarations

* `isGammaVertStep`, `gammaTripleTurn`, `gammaVerticesTurnSeq`, `gammaPathTurnSeq`,
  `gammaPathTurnWeight`, `gammaGammaTurnCount`, `gammaLTurnCount`.
* `gammaTurnWeightFormula_of_ne_zero`, `gammaTurnWeightFormula`,
  `gammaGammaTurnCount_eq_LTurnCount_succ`, `gammaGammaTurnCount_eq_one_iff`.
* `example1T`, `example1X`, `example1_matrix_eq`, `example1_isTotallyPositive`,
  `gammaScaffoldingMatrix_finThree_formula`.

## Source correspondence

* `casteels1.tex` (`arXiv:2109.06369v1`), Section 3.1 &
  `\label{PathNotation}` & Example 1.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_06369

open scoped Matrix BigOperators

section GammaTurns

/-- Step direction helper: `true` on vertical edges, `false` on horizontal edges. -/
def isGammaVertStep {m n : ℕ} : GammaVertex m n → GammaVertex m n → Bool
  | .grid i₁ _, .grid i₂ _ => i₁ != i₂
  | _, .col _ => true
  | _, _ => false

@[simp] theorem isGammaVertStep_col {m n : ℕ} (x : GammaVertex m n) (j : Fin n) :
    isGammaVertStep x (.col j) = true := by cases x <;> rfl

/-- Turn classification of a triple `(u, v, w)` in `gammaDigraph m n`: `some (a, b, true)` at
a $\Gamma$-turn, `some (a, b, false)` at an $\reflectbox{L}$-turn, else `none`. -/
def gammaTripleTurn {m n : ℕ} : GammaVertex m n → GammaVertex m n → GammaVertex m n →
    Option (Fin m × Fin n × Bool)
  | .row _, .grid a b, .grid a' _ => if a != a' then some (a, b, true) else none
  | .row _, .grid a b, .col _ => some (a, b, true)
  | .grid i₁ _, .grid a b, .grid i₂ _ =>
    if i₁ == a && i₂ != a then some (a, b, true)
    else if i₁ != a && i₂ == a then some (a, b, false) else none
  | .grid i₁ _, .grid a b, .col _ => if i₁ == a then some (a, b, true) else none
  | _, _, _ => none

/-- Sequence of $\Gamma$-turns (`true`) and $\reflectbox{L}$-turns (`false`) along a vertex list. -/
def gammaVerticesTurnSeq {m n : ℕ} : List (GammaVertex m n) → List (Fin m × Fin n × Bool)
  | u :: v :: w :: t => (gammaTripleTurn u v w).toList ++ gammaVerticesTurnSeq (v :: w :: t)
  | _ => []

/-- Turn sequence of a walk `p` in `gammaDigraph m n`. -/
def gammaPathTurnSeq {m n : ℕ} {x y : GammaVertex m n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x y) : List (Fin m × Fin n × Bool) :=
  gammaVerticesTurnSeq p.vertices

/-- Alternating turn-weight product `∏ T(Γ_k) / ∏ T(L_k)` along a walk `p`. -/
noncomputable def gammaPathTurnWeight {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ)
    {x y : GammaVertex m n} (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x y) : ℝ :=
  ((gammaPathTurnSeq p).map fun t ↦ if t.2.2 then T t.1 t.2.1 else (T t.1 t.2.1)⁻¹).prod

/-- Number of $\Gamma$-turns along a walk `p`. -/
def gammaGammaTurnCount {m n : ℕ} {x y : GammaVertex m n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x y) : ℕ :=
  (gammaPathTurnSeq p).countP fun t ↦ t.2.2

/-- Number of $\reflectbox{L}$-turns along a walk `p`. -/
def gammaLTurnCount {m n : ℕ} {x y : GammaVertex m n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x y) : ℕ :=
  (gammaPathTurnSeq p).countP fun t ↦ !t.2.2

theorem gammaPathTurnSeq_def {m n : ℕ} {x y : GammaVertex m n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x y) :
    gammaPathTurnSeq p = gammaVerticesTurnSeq p.vertices := rfl

theorem gammaPathTurnWeight_def {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ)
    {x y : GammaVertex m n} (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x y) :
    gammaPathTurnWeight T p =
      ((gammaPathTurnSeq p).map fun t ↦ if t.2.2 then T t.1 t.2.1 else (T t.1 t.2.1)⁻¹).prod :=
  rfl

private theorem gammaVerticesTurnSeq_append_three {m n : ℕ} :
    ∀ (l : List (GammaVertex m n)) (u v w : GammaVertex m n),
      gammaVerticesTurnSeq (l ++ [u, v, w]) =
        gammaVerticesTurnSeq (l ++ [u, v]) ++ (gammaTripleTurn u v w).toList
  | [], u, v, w | [_], u, v, w | [_, _], u, v, w => by simp [gammaVerticesTurnSeq]
  | _ :: y :: z :: t, u, v, w => by
    simp only [List.cons_append, gammaVerticesTurnSeq, List.append_assoc]
    exact congrArg _ (gammaVerticesTurnSeq_append_three (y :: z :: t) u v w)

private theorem gammaVerticesTurnSeq_join {m n : ℕ} :
    ∀ (l₁ : List (GammaVertex m n)) (u v w : GammaVertex m n) (l₂ : List (GammaVertex m n)),
      gammaVerticesTurnSeq (l₁ ++ [u, v] ++ (w :: l₂)) =
        gammaVerticesTurnSeq (l₁ ++ [u, v]) ++
          (gammaTripleTurn u v w).toList ++ gammaVerticesTurnSeq (v :: w :: l₂)
  | [], u, v, w, l₂ => by simp [gammaVerticesTurnSeq]
  | [_], u, v, w, l₂ => by simp [gammaVerticesTurnSeq, List.append_assoc]
  | [_, _], u, v, w, l₂ => by simp [gammaVerticesTurnSeq, List.append_assoc]
  | x :: y :: z :: t, u, v, w, l₂ => by
    have ih := gammaVerticesTurnSeq_join (y :: z :: t) u v w l₂
    simp only [List.cons_append, gammaVerticesTurnSeq, List.append_assoc] at ih ⊢
    exact congrArg _ ih

private theorem gammaTripleTurn_adj_step {m n : ℕ} {u y : GammaVertex m n} {a : Fin m} {b : Fin n}
    (h₀ : (gammaDigraph m n).Adj u (.grid a b)) (h₁ : (gammaDigraph m n).Adj (.grid a b) y) :
    gammaTripleTurn u (.grid a b) y =
      if isGammaVertStep u (.grid a b) == isGammaVertStep (.grid a b) y then none
      else some (a, b, isGammaVertStep (.grid a b) y) := by
  cases u with
  | col _ => exact absurd h₀ (not_gammaDigraph_adj_col _ _)
  | row _ => cases y with
    | row _ => exact absurd h₁ (not_gammaDigraph_adj_row _ _) | col _ => rfl
    | grid a' _ => by_cases ha : a = a' <;> simp [gammaTripleTurn, isGammaVertStep, bne_iff_ne, ha]
  | grid i₁ _ => cases y with
    | row _ => exact absurd h₁ (not_gammaDigraph_adj_row _ _)
    | col _ => by_cases hi : i₁ = a <;> simp [gammaTripleTurn, isGammaVertStep, bne_iff_ne, hi]
    | grid i₂ _ =>
      by_cases hi : i₁ = a <;> by_cases ha : a = i₂
      · subst hi ha; simp [gammaTripleTurn, isGammaVertStep]
      · subst hi; simp [gammaTripleTurn, isGammaVertStep, bne_iff_ne, ha, Ne.symm ha]
      · subst ha; simp [gammaTripleTurn, isGammaVertStep, bne_iff_ne, hi]
      · have h1 : (i₁ != a) = true := bne_iff_ne.mpr hi
        have h2 : (a != i₂) = true := bne_iff_ne.mpr ha
        simp [gammaTripleTurn, isGammaVertStep, beq_iff_eq, h1, h2, hi, Ne.symm ha]

private theorem gammaWalk_vertices_cons₂ {m n : ℕ} {x u z y : GammaVertex m n}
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

private theorem gammaTurnInvariant {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ)
    (hT : ∀ a b, T a b ≠ 0) (i : Fin m) :
    ∀ {z y : GammaVertex m n} (q' : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row i) z)
      (e : (gammaDigraph m n).AdjHom z y),
      if isGammaVertStep z y then
        TauCeti.pathWeight (gammaEdgeWeight T) (TauCeti.ArrowWalk.cons q' e) =
          gammaPathTurnWeight T (TauCeti.ArrowWalk.cons q' e) ∧
          gammaGammaTurnCount (TauCeti.ArrowWalk.cons q' e) =
            gammaLTurnCount (TauCeti.ArrowWalk.cons q' e) + 1
      else
        ∃ a b, y = .grid a b ∧
          TauCeti.pathWeight (gammaEdgeWeight T) (TauCeti.ArrowWalk.cons q' e) =
            gammaPathTurnWeight T (TauCeti.ArrowWalk.cons q' e) * T a b ∧
          gammaGammaTurnCount (TauCeti.ArrowWalk.cons q' e) =
            gammaLTurnCount (TauCeti.ArrowWalk.cons q' e) := by
  intro z y q' e; induction q' generalizing y with
  | nil => cases y with
    | row _ => exact absurd e.down (not_gammaDigraph_adj_row _ _)
    | col _ => exact absurd e.down (not_gammaDigraph_adj_row_col _ _)
    | grid a b => simp [isGammaVertStep, gammaPathTurnWeight, gammaPathTurnSeq,
        gammaGammaTurnCount, gammaLTurnCount, gammaVerticesTurnSeq]
  | @cons u z q'' e₀ ih =>
    obtain ⟨hq, hq'⟩ := gammaWalk_vertices_cons₂ q'' e₀ e
    have hseq : gammaPathTurnSeq (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.cons q'' e₀) e) =
        gammaPathTurnSeq (TauCeti.ArrowWalk.cons q'' e₀) ++ (gammaTripleTurn u z y).toList := by
      simp only [gammaPathTurnSeq, hq, hq']; exact gammaVerticesTurnSeq_append_three _ u z y
    have hih := ih e₀
    cases z with
    | row _ => exact absurd e₀.down (not_gammaDigraph_adj_row _ _)
    | col _ => exact absurd e.down (not_gammaDigraph_adj_col _ _)
    | grid a b =>
      have htr := gammaTripleTurn_adj_step e₀.down e.down
      have hwt : gammaPathTurnWeight T (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.cons q'' e₀) e) =
          gammaPathTurnWeight T (TauCeti.ArrowWalk.cons q'' e₀) *
            ((gammaTripleTurn u (.grid a b) y).toList.map
              fun t ↦ if t.2.2 then T t.1 t.2.1 else (T t.1 t.2.1)⁻¹).prod := by
        simp only [gammaPathTurnWeight, hseq, List.map_append, List.prod_append]
      have hcntG : gammaGammaTurnCount (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.cons q'' e₀) e) =
          gammaGammaTurnCount (TauCeti.ArrowWalk.cons q'' e₀) +
            (gammaTripleTurn u (.grid a b) y).toList.countP (fun t ↦ t.2.2) := by
        simp only [gammaGammaTurnCount, hseq, List.countP_append]
      have hcntL : gammaLTurnCount (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.cons q'' e₀) e) =
          gammaLTurnCount (TauCeti.ArrowWalk.cons q'' e₀) +
            (gammaTripleTurn u (.grid a b) y).toList.countP (fun t ↦ !t.2.2) := by
        simp only [gammaLTurnCount, hseq, List.countP_append]
      have hedge : isGammaVertStep (.grid a b) y = false → ∃ a' b', y = .grid a' b' ∧ a' = a ∧
          gammaEdgeWeight T (.grid a b) y e = T a b' * (T a b)⁻¹ := by
        intro hyv; cases y with
        | row _ => exact absurd e.down (not_gammaDigraph_adj_row _ _)
        | col _ => simp [isGammaVertStep] at hyv
        | grid a' b' =>
          have ha' : a = a' := by simpa [isGammaVertStep] using hyv
          exact ⟨a', b', rfl, ha'.symm, by simp [gammaEdgeWeight_grid_grid, ha']⟩
      have hedge1 : isGammaVertStep (.grid a b) y = true →
          gammaEdgeWeight T (.grid a b) y e = 1 := by
        intro hyv; cases y with
        | row _ => exact absurd e.down (not_gammaDigraph_adj_row _ _)
        | col _ => exact gammaEdgeWeight_grid_col T a b _ e
        | grid a' _ =>
          have ha' : a ≠ a' := by simpa [isGammaVertStep] using hyv
          simp [gammaEdgeWeight_grid_grid, ha']
      cases hv₀ : isGammaVertStep u (.grid a b) <;> cases hv₁ : isGammaVertStep (.grid a b) y
      · simp only [hv₀, hv₁, Bool.false_eq_true, ite_false] at hih htr
        obtain ⟨_, _, heq, hw', hc'⟩ := hih; cases heq
        obtain ⟨a', b', rfl, rfl, hew⟩ := hedge hv₁
        refine ⟨a', b', rfl, ?_, by rw [hcntG, hcntL, htr]; simpa using hc'⟩
        rw [hwt, htr, TauCeti.pathWeight_cons, hew, hw']; simp; field_simp [hT a' b]
      · simp only [hv₀, hv₁, Bool.false_eq_true, ite_false, ite_true] at hih htr ⊢
        obtain ⟨_, _, heq, hw', hc'⟩ := hih; cases heq
        exact ⟨by rw [hwt, htr, TauCeti.pathWeight_cons, hedge1 hv₁, hw']; simp [mul_one],
          by rw [hcntG, hcntL, htr]; simpa using hc'⟩
      · simp only [hv₀, hv₁, Bool.false_eq_true, ite_true, ite_false] at hih htr ⊢
        obtain ⟨hw', hc'⟩ := hih; obtain ⟨a', b', rfl, rfl, hew⟩ := hedge hv₁
        refine ⟨a', b', rfl, ?_, by rw [hcntG, hcntL, htr]; simp; omega⟩
        rw [hwt, htr, TauCeti.pathWeight_cons, hew, hw']; simp; field_simp [hT a' b]
      · simp only [hv₀, hv₁, ite_true] at hih htr ⊢
        obtain ⟨hw', hc'⟩ := hih
        exact ⟨by rw [hwt, htr, TauCeti.pathWeight_cons, hedge1 hv₁, hw']; simp [mul_one],
          by rw [hcntG, hcntL, htr]; simpa using hc'⟩

/-- Alternating turn-weight formula `\mathrm{wt}(p) = \prod T(\Gamma_k) / \prod T(\reflectbox{L}_k)`
for any nonzero-entry matrix `T`. -/
theorem gammaTurnWeightFormula_of_ne_zero {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ)
    (hT : ∀ a b, T a b ≠ 0) {i : Fin m} {j : Fin n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row i) (.col j)) :
    TauCeti.pathWeight (gammaEdgeWeight T) p = gammaPathTurnWeight T p := by
  cases p with
  | @cons z _ q' e =>
    have h := gammaTurnInvariant T hT i q' e
    rw [ite_eq_left (isGammaVertStep_col z j)] at h
    simpa using h.1

theorem gammaTurnWeightFormula {m n : ℕ} {T : Matrix (Fin m) (Fin n) ℝ}
    (hT : IsPositiveMatrix T) {i : Fin m} {j : Fin n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row i) (.col j)) :
    TauCeti.pathWeight (gammaEdgeWeight T) p = gammaPathTurnWeight T p :=
  gammaTurnWeightFormula_of_ne_zero T (fun a b ↦ (hT a b).ne') p

theorem gammaGammaTurnCount_eq_LTurnCount_succ {m n : ℕ} {i : Fin m} {j : Fin n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row i) (.col j)) :
    gammaGammaTurnCount p = gammaLTurnCount p + 1 := by
  cases p with
  | @cons z _ q' e =>
    have h := gammaTurnInvariant (Matrix.of fun _ _ ↦ 1) (fun _ _ ↦ one_ne_zero) i q' e
    rw [ite_eq_left (isGammaVertStep_col z j)] at h
    exact h.2

private theorem gammaVerticesTurnSeq_of_vertStep_const {m n : ℕ} (bval : Bool)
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

private theorem gammaVerticesTurnSeq_of_row_walk {m n : ℕ} {i : Fin m} {x y : GammaVertex m n}
    (hx : gammaRowBound x = i.1) (hy : gammaRowBound y = i.1)
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x y) :
    gammaVerticesTurnSeq (TauCeti.ArrowWalk.vertices p) = [] :=
  gammaVerticesTurnSeq_of_vertStep_const false p fun {u v} hadj hu hv ↦ by
    have hru := gammaRowBound_mem_vertices p hu; have hrv := gammaRowBound_mem_vertices p hv
    cases u with
    | col _ => exact absurd hadj (not_gammaDigraph_adj_col _ _)
    | row _ => cases v <;> first | exact absurd hadj (not_gammaDigraph_adj_row _ _) |
        exact absurd hadj (not_gammaDigraph_adj_row_col _ _) | rfl
    | grid iu _ => cases v with
      | row _ => exact absurd hadj (not_gammaDigraph_adj_row _ _)
      | col _ => simp at hrv; have := i.isLt; omega
      | grid iv _ => simp [isGammaVertStep, Fin.ext (by simp at hru hrv; omega : iu.1 = iv.1)]

private theorem gammaVerticesTurnSeq_of_col_walk {m n : ℕ} {j : Fin n} {x y : GammaVertex m n}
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
        · exact bne_iff_ne.mpr (by omega)

theorem gammaPathTurnSeq_primaryGammaPath {m n : ℕ} (i : Fin m) (j : Fin n) :
    gammaPathTurnSeq (primaryGammaPath i j) = [(i, j, true)] := by
  cases hr : gammaRowToGrid i j with
  | @cons u _ q e₀ =>
    have hd : (TauCeti.ArrowWalk.vertices q).dropLast ++ [u] = TauCeti.ArrowWalk.vertices q :=
      @_root_.Quiver.Path.dropLast_append_end_eq _ ⟨(gammaDigraph m n).AdjHom⟩ _ _ q
    have hl₁ : TauCeti.ArrowWalk.vertices (gammaRowToGrid i j) =
        (TauCeti.ArrowWalk.vertices q).dropLast ++ [u, .grid i j] := by
      have h1' : TauCeti.ArrowWalk.vertices (gammaRowToGrid i j) =
          TauCeti.ArrowWalk.vertices q ++ [.grid i j] := by
        rw [hr, @TauCeti.ArrowWalk.vertices_cons _ (gammaDigraph m n).AdjHom,
          List.concat_eq_append]
      exact h1'.trans ((congrArg (· ++ [.grid i j]) hd.symm).trans
        (by simp only [List.append_assoc]; rfl))
    have h1 : gammaVerticesTurnSeq
        ((TauCeti.ArrowWalk.vertices q).dropLast ++ [u, .grid i j]) = [] :=
      hl₁ ▸ gammaVerticesTurnSeq_of_row_walk rfl rfl (gammaRowToGrid i j)
    cases hc : gammaGridToCol i j with
    | @cons z _ q₂ e₂ =>
      have hlen : (TauCeti.ArrowWalk.vertices (gammaGridToCol i j)).length ≥ 2 := by
        rw [hc, @TauCeti.ArrowWalk.vertices_cons _ (gammaDigraph m n).AdjHom]; simp
      obtain ⟨v₀, w, l₂, hcons⟩ :
          ∃ v₀ w l₂, TauCeti.ArrowWalk.vertices (gammaGridToCol i j) = v₀ :: w :: l₂ := by
        cases hv : TauCeti.ArrowWalk.vertices (gammaGridToCol i j) with
        | nil => simp [hv] at hlen
        | cons a t => cases t with | nil => simp [hv] at hlen | cons b l₂ => exact ⟨a, b, l₂, rfl⟩
      have hhead : v₀ = .grid i j := by
        have hh := @_root_.Quiver.Path.vertices_head? _ ⟨(gammaDigraph m n).AdjHom⟩ _ _
          (gammaGridToCol i j)
        change (TauCeti.ArrowWalk.vertices (gammaGridToCol i j)).head? = some (.grid i j) at hh
        rw [hcons] at hh; exact Option.some.inj hh
      subst hhead
      have h2 : gammaVerticesTurnSeq (.grid i j :: w :: l₂) = [] := by
        rw [← hcons]; exact gammaVerticesTurnSeq_of_col_walk rfl rfl (gammaGridToCol i j)
      have hch := Digraph.isChain_vertices (gammaGridToCol i j)
      rw [hcons, List.isChain_cons_cons] at hch
      have hwmem : w ∈ TauCeti.ArrowWalk.vertices (gammaGridToCol i j) := by rw [hcons]; simp
      have htr : gammaTripleTurn u (.grid i j) w = some (i, j, true) := by
        have hu : gammaRowBound u = i.1 := by
          have := gammaRowBound_le_of_walk q; have := gammaRowBound_le_of_adj e₀.down
          simp at *; omega
        have hwcol : gammaColBound w = j.1 := by
          have := gammaColBound_mem_vertices (gammaGridToCol i j) hwmem; simp at this; omega
        have hv₀ : isGammaVertStep u (.grid i j) = false := by
          cases u with
          | row _ => rfl | col _ => exact absurd e₀.down (not_gammaDigraph_adj_col _ _)
          | grid iu _ =>
            have hiu : iu.1 = i.1 := by simpa using hu
            simp [isGammaVertStep, Fin.ext hiu]
        have hv₁ : isGammaVertStep (.grid i j) w = true := by
          cases w with
          | row _ => exact absurd hch.1 (not_gammaDigraph_adj_row _ _) | col _ => rfl
          | grid aw bw =>
            have hbw : bw = j := Fin.ext hwcol; subst bw
            rcases (gammaDigraph_adj_grid_grid i aw j j).mp hch.1 with ⟨_, _⟩ | ⟨hi, _⟩
            · omega
            · exact bne_iff_ne.mpr (by omega)
        rw [gammaTripleTurn_adj_step e₀.down hch.1, hv₀, hv₁]; rfl
      rw [gammaPathTurnSeq, primaryGammaPath_def, TauCeti.ArrowWalk.vertices_comp, hl₁, hcons]
      simp only [List.dropLast_append_of_ne_nil (by simp : [u, GammaVertex.grid i j] ≠ []),
        List.dropLast_cons_of_ne_nil (by simp : [GammaVertex.grid i j] ≠ []),
        List.dropLast_singleton]
      rw [show (TauCeti.ArrowWalk.vertices q).dropLast ++ [u] ++ (.grid i j :: w :: l₂) =
          (TauCeti.ArrowWalk.vertices q).dropLast ++ [u, .grid i j] ++ (w :: l₂) by
        simp only [List.append_assoc, List.cons_append, List.nil_append]]
      rw [gammaVerticesTurnSeq_join, h1, h2, htr]
      rfl

@[simp] theorem gammaGammaTurnCount_primaryGammaPath {m n : ℕ} (i : Fin m) (j : Fin n) :
    gammaGammaTurnCount (primaryGammaPath i j) = 1 := by
  simp [gammaGammaTurnCount, gammaPathTurnSeq_primaryGammaPath]

private theorem eq_primaryGammaPath_of_mem_col {m n : ℕ} {i : Fin m} {j c₀ : Fin n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row i) (.col j))
    (hc₀ : GammaVertex.grid i c₀ ∈ p.vertices) (heq : c₀ = j) : p = primaryGammaPath i j := by
  subst heq
  rw [← TauCeti.splitPrefix_comp_splitSuffix p hc₀,
    eq_gammaRowToGrid i c₀ (TauCeti.splitPrefix p hc₀),
    eq_gammaGridToCol i c₀ (TauCeti.splitSuffix p hc₀), primaryGammaPath_def]

private theorem suffix_col_eq_of_no_LTurn {m n : ℕ} {i : Fin m} {c₀ : Fin n}
    (l₀ : List (GammaVertex m n)) (u : GammaVertex m n)
    (hl_row : gammaVerticesTurnSeq (l₀ ++ [u] ++ [.grid i c₀]) = []) :
    ∀ {y : GammaVertex m n} (r : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.grid i c₀) y),
      (∀ b' < c₀, GammaVertex.grid i b' ∉ TauCeti.ArrowWalk.vertices r) →
      (∀ t ∈ gammaVerticesTurnSeq (l₀ ++ [u] ++ TauCeti.ArrowWalk.vertices r), t.2.2 = true) →
      (∀ v ∈ TauCeti.ArrowWalk.vertices r, gammaColBound v = c₀.1) ∧
        (∀ {z} (r' : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.grid i c₀) z)
          (e : (gammaDigraph m n).AdjHom z y), r = TauCeti.ArrowWalk.cons r' e →
          isGammaVertStep z y = true) := by
  intro y r hr₁ hr₂; induction r with
  | nil =>
    refine ⟨fun v hv ↦ ?_, fun r' e h ↦ by cases h⟩
    have hv' : v = .grid i c₀ := by simpa using hv
    rw [hv']; rfl
  | @cons z y r' e ih =>
    have hr'₁ : ∀ b' < c₀, GammaVertex.grid i b' ∉ TauCeti.ArrowWalk.vertices r' :=
      fun b' hb' hm ↦ hr₁ b' hb'
        (by rw [@TauCeti.ArrowWalk.vertices_cons _ (gammaDigraph m n).AdjHom]; simp [hm])
    have hr'₂ : ∀ t ∈ gammaVerticesTurnSeq (l₀ ++ [u] ++ TauCeti.ArrowWalk.vertices r'),
        t.2.2 = true := by
      cases r' with
      | nil => intro t ht; change t ∈ gammaVerticesTurnSeq (l₀ ++ [u] ++ [.grid i c₀]) at ht
               rw [hl_row] at ht; cases ht
      | @cons v₀ _ r'' e₀ =>
        intro t ht; obtain ⟨h1, h2⟩ := gammaWalk_vertices_cons₂ r'' e₀ e
        have hseq' : gammaVerticesTurnSeq (l₀ ++ [u] ++ TauCeti.ArrowWalk.vertices
              (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.cons r'' e₀) e)) =
            gammaVerticesTurnSeq (l₀ ++ [u] ++ TauCeti.ArrowWalk.vertices
              (TauCeti.ArrowWalk.cons r'' e₀)) ++ (gammaTripleTurn v₀ z y).toList := by
          rw [h1, h2]; simp only [← List.append_assoc]
          exact gammaVerticesTurnSeq_append_three _ v₀ z y
        exact hr₂ t (hseq' ▸ List.mem_append.mpr (Or.inl ht))
    obtain ⟨ihc, ihv⟩ := ih hr'₁ hr'₂
    have hzcol : gammaColBound z = c₀.1 :=
      ihc z (@_root_.Quiver.Path.end_mem_vertices _ ⟨(gammaDigraph m n).AdjHom⟩ _ _ r')
    have hvert : isGammaVertStep z y = true := by
      cases r' with
      | nil => cases y with
        | col _ => rfl | row _ => exact absurd e.down (not_gammaDigraph_adj_row _ _)
        | grid ay by' =>
          rcases (gammaDigraph_adj_grid_grid i ay c₀ by').mp e.down with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact absurd (by simp : GammaVertex.grid i by' ∈
                TauCeti.ArrowWalk.vertices (TauCeti.ArrowWalk.cons
                  (TauCeti.ArrowWalk.nil (.grid i c₀)) e))
              (hr₁ by' (Fin.lt_def.mpr (by omega)))
          · exact bne_iff_ne.mpr (by omega)
      | @cons v₀ _ r'' e₀ =>
        have hv₀ := ihv r'' e₀ rfl; by_contra hf; have hf' := Bool.eq_false_iff.mpr hf
        cases z with
        | row _ => exact absurd e₀.down (not_gammaDigraph_adj_row _ _)
        | col _ => exact absurd e.down (not_gammaDigraph_adj_col _ _)
        | grid az bz =>
          have hbz : bz = c₀ := Fin.ext hzcol; subst bz
          have htr : gammaTripleTurn v₀ (.grid az c₀) y = some (az, c₀, false) := by
            rw [gammaTripleTurn_adj_step e₀.down e.down, hv₀, hf']; rfl
          obtain ⟨h1, _⟩ := gammaWalk_vertices_cons₂ r'' e₀ e
          have hmem : (az, c₀, false) ∈ gammaVerticesTurnSeq (l₀ ++ [u] ++
              TauCeti.ArrowWalk.vertices
                (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.cons r'' e₀) e)) := by
            rw [h1]; simp only [← List.append_assoc]
            rw [gammaVerticesTurnSeq_append_three, htr]; simp
          exact Bool.false_ne_true (hr₂ _ hmem)
    have hycol : gammaColBound y = c₀.1 := by
      cases z with
      | row _ => exact absurd ((mem_vertices_row_iff r' _).mp
          (@_root_.Quiver.Path.end_mem_vertices _ ⟨(gammaDigraph m n).AdjHom⟩ _ _ r')) (by simp)
      | col _ => exact absurd e.down (not_gammaDigraph_adj_col _ _)
      | grid az bz =>
        have hbz : bz = c₀ := Fin.ext hzcol; subst bz; cases y with
        | row _ => exact absurd e.down (not_gammaDigraph_adj_row _ _)
        | col cy => obtain ⟨_, rfl⟩ := (gammaDigraph_adj_grid_col az c₀ cy).mp e.down; rfl
        | grid ay by' =>
          have hne : az ≠ ay := by simpa [isGammaVertStep] using hvert
          rcases (gammaDigraph_adj_grid_grid az ay c₀ by').mp e.down with ⟨h, _⟩ | ⟨_, rfl⟩
          · exact absurd h hne
          · rfl
    refine ⟨fun v hv ↦ ?_, fun r'' e' heq ↦ by cases heq; exact hvert⟩
    rw [@TauCeti.ArrowWalk.vertices_cons _ (gammaDigraph m n).AdjHom, List.concat_eq_append,
      List.mem_append, List.mem_singleton] at hv
    exact hv.elim (ihc v) fun h ↦ h ▸ hycol

theorem eq_primaryGammaPath_of_gammaGammaTurnCount_eq_one {m n : ℕ} {i : Fin m} {j : Fin n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row i) (.col j))
    (hp : gammaGammaTurnCount p = 1) : p = primaryGammaPath i j := by
  have hL0 : gammaLTurnCount p = 0 := by have := gammaGammaTurnCount_eq_LTurnCount_succ p; omega
  have hnoL : ∀ t ∈ gammaPathTurnSeq p, t.2.2 = true := fun t ht ↦ by
    by_contra hf; have : 0 < gammaLTurnCount p := List.countP_pos_iff.mpr ⟨t, ht, by simp [hf]⟩
    omega
  let c₀ := gammaFirstTurnCol p; have hc₀ := gammaFirstTurnCol_mem_vertices p
  let s := TauCeti.splitSuffix p hc₀
  have hpre : TauCeti.splitPrefix p hc₀ = gammaRowToGrid i c₀ :=
    eq_gammaRowToGrid i c₀ (TauCeti.splitPrefix p hc₀)
  cases hr : gammaRowToGrid i c₀ with
  | @cons u _ q₀ e₀ =>
    have hd₀ := @_root_.Quiver.Path.dropLast_append_end_eq _ ⟨(gammaDigraph m n).AdjHom⟩ _ _ q₀
    change (TauCeti.ArrowWalk.vertices q₀).dropLast ++ [u] = TauCeti.ArrowWalk.vertices q₀ at hd₀
    have hdl : (TauCeti.ArrowWalk.vertices (gammaRowToGrid i c₀)).dropLast =
        (TauCeti.ArrowWalk.vertices q₀).dropLast ++ [u] := by
      rw [hr, @TauCeti.ArrowWalk.vertices_cons _ (gammaDigraph m n).AdjHom, ← hd₀]; simp
    have hl_row : gammaVerticesTurnSeq ((TauCeti.ArrowWalk.vertices q₀).dropLast ++ [u] ++
        [.grid i c₀]) = [] := by
      have hrg : (TauCeti.ArrowWalk.vertices q₀).dropLast ++ [u] ++ [.grid i c₀] =
          TauCeti.ArrowWalk.vertices (gammaRowToGrid i c₀) := by
        rw [hr, @TauCeti.ArrowWalk.vertices_cons _ (gammaDigraph m n).AdjHom, ← hd₀]; simp
      exact hrg ▸ gammaVerticesTurnSeq_of_row_walk rfl rfl (gammaRowToGrid i c₀)
    let l₀ := (TauCeti.ArrowWalk.vertices q₀).dropLast
    have hpv : TauCeti.ArrowWalk.vertices p = l₀ ++ [u] ++ TauCeti.ArrowWalk.vertices s := by
      have hsp := TauCeti.splitPrefix_comp_splitSuffix p hc₀
      conv_lhs => rw [← hsp]
      rw [hpre, TauCeti.ArrowWalk.vertices_comp, hdl, List.append_assoc]
    have hs_mem : ∀ b' < c₀, GammaVertex.grid i b' ∉ TauCeti.ArrowWalk.vertices s :=
      fun b' hb' hm ↦ hb'.not_ge ((gammaFirstTurnCol_le_iff_mem_vertices p).mpr
        (by rw [hpv, List.mem_append]; exact Or.inr hm))
    obtain ⟨hc_all, _⟩ := suffix_col_eq_of_no_LTurn l₀ u hl_row s hs_mem (hpv ▸ hnoL)
    exact eq_primaryGammaPath_of_mem_col p hc₀
      (Fin.ext (hc_all (.col j)
        (@_root_.Quiver.Path.end_mem_vertices _ ⟨(gammaDigraph m n).AdjHom⟩ _ _ s)).symm)

theorem gammaGammaTurnCount_eq_one_iff {m n : ℕ} {i : Fin m} {j : Fin n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row i) (.col j)) :
    gammaGammaTurnCount p = 1 ↔ p = primaryGammaPath i j :=
  ⟨eq_primaryGammaPath_of_gammaGammaTurnCount_eq_one p,
    fun h ↦ h ▸ gammaGammaTurnCount_primaryGammaPath i j⟩

/-- Benchmark `2 × 3` positive matrix `T` used to verify the scaffolding formula. -/
noncomputable def example1T : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦
  match i.1, j.1 with
  | 0, 0 => 1 | 0, 1 => 3 | 0, _ => 1
  | _, 0 => 1 | _, 1 => 1 / 2 | _, _ => 1

/-- Expected `2 × 3` totally positive scaffolding matrix `X(T)` for `example1T`. -/
noncomputable def example1X : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦
  match i.1, j.1 with
  | 0, 0 => 8 | 0, 1 => 7 / 2 | 0, _ => 1
  | _, 0 => 1 | _, 1 => 1 / 2 | _, _ => 1

theorem example1T_isPositive : IsPositiveMatrix example1T := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> norm_num [example1T]

private theorem gbtw_step {m n : ℕ} {T : Matrix (Fin m) (Fin n) ℝ} (hT : IsPositiveMatrix T)
    (i i' : Fin m) (j l l' : Fin n) (hl : 0 < l.1) (hl' : l'.1 = l.1 - 1)
    (hi : i.1 + 1 < m) (hi' : i'.1 = i.1 + 1) :
    gammaBoundedTotalWeight T i j l = gammaBoundedTotalWeight T i j l' +
      T i l * (T i' l)⁻¹ * gammaBoundedTotalWeight T i' j l := by
  rw [gammaBoundedTotalWeight_rec hT, dite_eq_left hl, dite_eq_left hi,
    show (⟨l.1 - 1, by omega⟩ : Fin n) = l' from Fin.ext hl'.symm,
    show (⟨i.1 + 1, hi⟩ : Fin m) = i' from Fin.ext hi'.symm]

private theorem gammaBoundedTotalWeight_rowLast_two {n : ℕ} {T : Matrix (Fin 2) (Fin n) ℝ}
    (hT : IsPositiveMatrix T) (j l : Fin n) (hj : j ≤ l) :
    gammaBoundedTotalWeight T 1 j l = T 1 j := by
  induction k : l.1 generalizing l with
  | zero => rw [gammaBoundedTotalWeight_rec hT, dite_eq_right (by omega),
      dite_eq_right (by omega), zero_add, ite_eq_left (Fin.ext (by omega))]
  | succ _ ih =>
    rw [gammaBoundedTotalWeight_rec hT, dite_eq_left (by omega), dite_eq_right (by omega)]
    rcases eq_or_lt_of_le hj with rfl | hlt
    · rw [ite_eq_left rfl, gammaBoundedTotalWeight_lt T 1 (Fin.lt_def.mpr (by dsimp; omega)),
        zero_add]
    · rw [ite_eq_right (Fin.ne_of_gt hlt), add_zero]
      exact ih ⟨l.1 - 1, by omega⟩ (Fin.le_def.mpr (by dsimp; have : j.1 < l.1 := hlt; omega))
        (by dsimp; omega)

theorem example1_matrix_eq : gammaScaffoldingMatrix example1T = example1X := by
  have h01_1 : gammaBoundedTotalWeight example1T 0 1 1 = 3 := by
    rw [gbtw_step example1T_isPositive 0 1 1 1 0 (by decide) rfl (by decide) rfl,
      gammaBoundedTotalWeight_lt example1T 0 (by decide),
      gammaBoundedTotalWeight_rowLast_two example1T_isPositive 1 1 le_rfl, zero_add]
    norm_num [example1T]
  have h00_1 : gammaBoundedTotalWeight example1T 0 0 1 = 7 := by
    rw [gbtw_step example1T_isPositive 0 1 0 1 0 (by decide) rfl (by decide) rfl,
      gammaBoundedTotalWeight_self example1T_isPositive,
      gammaBoundedTotalWeight_rowLast_two example1T_isPositive 0 1 (by decide)]
    norm_num [example1T]
  have h00 : gammaScaffoldingMatrix example1T 0 0 = example1X 0 0 := by
    rw [← gammaBoundedTotalWeight_last, show (Fin.last 2 : Fin 3) = 2 from rfl,
      gbtw_step example1T_isPositive 0 1 0 2 1 (by decide) rfl (by decide) rfl, h00_1,
      gammaBoundedTotalWeight_rowLast_two example1T_isPositive 0 2 (by decide)]
    norm_num [example1T, example1X]
  have h01 : gammaScaffoldingMatrix example1T 0 1 = example1X 0 1 := by
    rw [← gammaBoundedTotalWeight_last, show (Fin.last 2 : Fin 3) = 2 from rfl,
      gbtw_step example1T_isPositive 0 1 1 2 1 (by decide) rfl (by decide) rfl, h01_1,
      gammaBoundedTotalWeight_rowLast_two example1T_isPositive 1 2 (by decide)]
    norm_num [example1T, example1X]
  ext i j; fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact gammaScaffoldingMatrix_last_col example1T_isPositive 0 2 rfl
  · exact gammaScaffoldingMatrix_last_row example1T_isPositive 1 rfl 0
  · exact gammaScaffoldingMatrix_last_row example1T_isPositive 1 rfl 1
  · exact gammaScaffoldingMatrix_last_col example1T_isPositive 1 2 rfl

theorem example1X_isTotallyPositive : example1X.IsTotallyPositive := by
  intro k f g hf hg; rcases k with _ | _ | _ | k
  · simp
  · obtain ⟨a, ha⟩ : ∃ a, f 0 = a := ⟨_, rfl⟩; obtain ⟨b, hb⟩ : ∃ b, g 0 = b := ⟨_, rfl⟩
    rw [Matrix.det_fin_one, Matrix.submatrix_apply, ha, hb]
    fin_cases a <;> fin_cases b <;> norm_num [example1X]
  · have h2 : ∀ a0 a1 : Fin 2, ∀ b0 b1 : Fin 3, a0 < a1 → b0 < b1 →
        0 < example1X a0 b0 * example1X a1 b1 - example1X a0 b1 * example1X a1 b0 := by
      intro a0 a1 b0 b1 h1 h2; fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;>
        first | exact absurd h1 (by decide) | exact absurd h2 (by decide) | norm_num [example1X]
    simpa [Matrix.det_fin_two] using
      h2 (f 0) (f 1) (g 0) (g 1) (hf Fin.zero_lt_one) (hg Fin.zero_lt_one)
  · have h01 : (f ⟨0, by omega⟩).1 < (f ⟨1, by omega⟩).1 := hf (Fin.lt_def.mpr Nat.zero_lt_one)
    have h12 : (f ⟨1, by omega⟩).1 < (f ⟨2, by omega⟩).1 := hf (Fin.lt_def.mpr Nat.one_lt_two)
    have := (f ⟨2, by omega⟩).isLt; omega

theorem example1_isTotallyPositive : (gammaScaffoldingMatrix example1T).IsTotallyPositive :=
  example1_matrix_eq ▸ example1X_isTotallyPositive

/-- Explicit closed-form formula for the `3 × 3` $\Gamma$-scaffolding matrix `X(T)`. -/
theorem gammaScaffoldingMatrix_finThree_formula {T : Matrix (Fin 3) (Fin 3) ℝ}
    (hT : IsPositiveMatrix T) :
    gammaScaffoldingMatrix T = Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 0 => T 0 0 + T 0 1 * T 1 0 * (T 1 1)⁻¹ + T 0 1 * T 2 0 * (T 2 1)⁻¹ +
          T 0 2 * T 1 0 * (T 1 2)⁻¹ + T 0 2 * T 1 1 * T 2 0 * (T 1 2 * T 2 1)⁻¹ +
          T 0 2 * T 2 0 * (T 2 2)⁻¹
      | 0, 1 => T 0 1 + T 0 2 * T 1 1 * (T 1 2)⁻¹ + T 0 2 * T 2 1 * (T 2 2)⁻¹
      | 0, _ => T 0 2
      | 1, 0 => T 1 0 + T 1 1 * T 2 0 * (T 2 1)⁻¹ + T 1 2 * T 2 0 * (T 2 2)⁻¹
      | 1, 1 => T 1 1 + T 1 2 * T 2 1 * (T 2 2)⁻¹
      | 1, _ => T 1 2
      | _, 0 => T 2 0
      | _, 1 => T 2 1
      | _, _ => T 2 2 := by
  have hpos : ∀ a b : Fin 3, T a b ≠ 0 := fun a b ↦ (hT a b).ne'
  have h20 : gammaBoundedTotalWeight T 2 0 1 = T 2 0 := by
    rw [gammaBoundedTotalWeight_rec hT, dite_eq_left (by decide), dite_eq_right (by decide),
      show (⟨↑(1 : Fin 3) - 1, _⟩ : Fin 3) = 0 from rfl, gammaBoundedTotalWeight_self hT,
      ite_eq_right (by decide), add_zero]
  have h20' : gammaBoundedTotalWeight T 2 0 2 = T 2 0 := by
    rw [show (2 : Fin 3) = Fin.last 2 from rfl, gammaBoundedTotalWeight_last]
    exact gammaScaffoldingMatrix_last_row hT 2 rfl 0
  have h21' : gammaBoundedTotalWeight T 2 1 2 = T 2 1 := by
    rw [show (2 : Fin 3) = Fin.last 2 from rfl, gammaBoundedTotalWeight_last]
    exact gammaScaffoldingMatrix_last_row hT 2 rfl 1
  have h10_1 : gammaBoundedTotalWeight T 1 0 1 = T 1 0 + T 1 1 * T 2 0 * (T 2 1)⁻¹ := by
    rw [gbtw_step hT 1 2 0 1 0 (by decide) rfl (by decide) rfl,
      gammaBoundedTotalWeight_self hT, h20]; ring
  have h10_2 : gammaBoundedTotalWeight T 1 0 2 =
      T 1 0 + T 1 1 * T 2 0 * (T 2 1)⁻¹ + T 1 2 * T 2 0 * (T 2 2)⁻¹ := by
    rw [gbtw_step hT 1 2 0 2 1 (by decide) rfl (by decide) rfl, h10_1, h20']; ring
  have h11_2 : gammaBoundedTotalWeight T 1 1 2 = T 1 1 + T 1 2 * T 2 1 * (T 2 2)⁻¹ := by
    rw [gbtw_step hT 1 2 1 2 1 (by decide) rfl (by decide) rfl,
      gammaBoundedTotalWeight_self hT, h21']; ring
  have h00_1 : gammaBoundedTotalWeight T 0 0 1 =
      T 0 0 + T 0 1 * (T 1 1)⁻¹ * (T 1 0 + T 1 1 * T 2 0 * (T 2 1)⁻¹) := by
    rw [gbtw_step hT 0 1 0 1 0 (by decide) rfl (by decide) rfl,
      gammaBoundedTotalWeight_self hT, h10_1]
  have h01_1 : gammaBoundedTotalWeight T 0 1 1 = T 0 1 := by
    rw [gbtw_step hT 0 1 1 1 0 (by decide) rfl (by decide) rfl,
      gammaBoundedTotalWeight_lt T 0 (by decide), gammaBoundedTotalWeight_self hT, zero_add]
    field_simp [hpos]
  have h00 : gammaScaffoldingMatrix T 0 0 = T 0 0 + T 0 1 * T 1 0 * (T 1 1)⁻¹ +
      T 0 1 * T 2 0 * (T 2 1)⁻¹ + T 0 2 * T 1 0 * (T 1 2)⁻¹ +
      T 0 2 * T 1 1 * T 2 0 * (T 1 2 * T 2 1)⁻¹ + T 0 2 * T 2 0 * (T 2 2)⁻¹ := by
    rw [← gammaBoundedTotalWeight_last, show (Fin.last 2 : Fin 3) = 2 from rfl,
      gbtw_step hT 0 1 0 2 1 (by decide) rfl (by decide) rfl, h00_1, h10_2]
    field_simp [hpos]; ring
  have h01 : gammaScaffoldingMatrix T 0 1 =
      T 0 1 + T 0 2 * T 1 1 * (T 1 2)⁻¹ + T 0 2 * T 2 1 * (T 2 2)⁻¹ := by
    rw [← gammaBoundedTotalWeight_last, show (Fin.last 2 : Fin 3) = 2 from rfl,
      gbtw_step hT 0 1 1 2 1 (by decide) rfl (by decide) rfl, h01_1, h11_2]
    field_simp [hpos]; ring
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply]
  · exact h00
  · exact h01
  · exact gammaScaffoldingMatrix_last_col hT 0 2 rfl
  · rw [← gammaBoundedTotalWeight_last]; exact h10_2
  · rw [← gammaBoundedTotalWeight_last]; exact h11_2
  · exact gammaScaffoldingMatrix_last_col hT 1 2 rfl
  · exact gammaScaffoldingMatrix_last_row hT 2 rfl 0
  · exact gammaScaffoldingMatrix_last_row hT 2 rfl 1
  · exact gammaScaffoldingMatrix_last_col hT 2 2 rfl

end GammaTurns

end Papers.arxiv_2109_06369
