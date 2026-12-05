module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Ovenhouse, "$q$-Rationals and
   Finite Schubert Varieties", arXiv:2111.07912, https://arxiv.org/abs/2111.07912, DOI:
   https://doi.org/10.5802/crmath.446. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_07912.GaussianGenerating
public import Papers.arxiv_2111_07912.SnakeGraph
public import TauCeti.Combinatorics.Young.Diagram

import Mathlib.Tactic.Linarith

/-!
# Bounding Partitions and Skew Shapes of Snake Graphs

This module formalizes Definition 2.2.4, Example 2.2.2 (Figure 6), and Proposition 2.2.2
(`qrats.tex` lines 753–864) of Nicholas Ovenhouse, *"$q$-Rationals and Finite Schubert
Varieties"* (`arXiv:2111.07912`, `qrats.tex`), associating to
any snake graph $G$ (and rational $x > 1$) its bounding partitions $\mu(G) < \lambda(G)$ such
that $G$ is the skew Young diagram $\lambda(G) / \mu(G)$, and proving the explicit block row-length
formulas under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_07912.SnakeGraph.lambda`,
  `Papers.arxiv_2111_07912.SnakeGraph.mu`,
  `Papers.arxiv_2111_07912.ratLambda`,
  `Papers.arxiv_2111_07912.ratMu`: bounding partitions $\lambda(G)$ and $\mu(G)$ such that $G$
  is the skew Young diagram $\lambda(G) / \mu(G)$.
- `Papers.arxiv_2111_07912.SnakeGraph.mu_lt_lambda`,
  `Papers.arxiv_2111_07912.SnakeGraph.lambda_fitsInBox`,
  `Papers.arxiv_2111_07912.SnakeGraph.mem_lambda_and_notMem_mu_iff`: structural bounds and skew
  diagram characterization.
- `Papers.arxiv_2111_07912.EvenCF.lambdaRowLens`,
  `Papers.arxiv_2111_07912.EvenCF.muRowLens`,
  `Papers.arxiv_2111_07912.lambda_snakeGraph_eq_ofRowLens`,
  `Papers.arxiv_2111_07912.mu_snakeGraph_eq_ofRowLens`: explicit partition formulas for
  $\lambda(r/s)$ and $\mu(r/s)$, together with concrete evaluations on $4/1$, $12/5$, and $31/18$.

## Source correspondence

- `qrats.tex`, Subsection 2.2 (lines 753–864):
  - Definition 2.2.4 (lines 760–764): `SnakeGraph.lambda`, `SnakeGraph.mu`, `ratLambda`,
    `ratMu`.
  - `\label{fig:lambda_mu}` (Example 2.2.2, Figure 6, lines 768–810): `ratLambda_four_ones`,
    `ratMu_four_ones`, `ratLambda_twelve_fifths`, `ratMu_twelve_fifths`,
    `ratLambda_thirtyOne_eighteenths`, `ratMu_thirtyOne_eighteenths`.
  - Proposition 2.2.2 (lines 821–864): `EvenCF.prefixOddSum`, `EvenCF.lambdaRowLens`,
    `EvenCF.muRowLens`, `lambda_snakeGraph_eq_ofRowLens`, `rowLens_lambda_snakeGraph`,
    `mu_snakeGraph_eq_ofRowLens`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2111_07912

/-! ### Part 1: Row interval geometry and bounding partitions `λ(G)` and `μ(G)` -/

/-- Minimum occupied `x`-coordinate in row `y` of the snake graph of word `w`. -/
def wordRowMin : List Step → ℕ → ℕ
  | [], _ => 0
  | Step.U :: _, 0 => 0
  | Step.U :: rest, k + 1 => wordRowMin rest k
  | Step.R :: _, 0 => 0
  | Step.R :: rest, k + 1 => wordRowMin rest (k + 1) + 1

/-- Maximum occupied `x`-coordinate in row `y` of the snake graph of word `w`. -/
def wordRowMax : List Step → ℕ → ℕ
  | [], _ => 0
  | Step.U :: _, 0 => 0
  | Step.U :: rest, k + 1 => wordRowMax rest k
  | Step.R :: rest, y => wordRowMax rest y + 1

theorem wordRowMin_zero (w : List Step) : wordRowMin w 0 = 0 := by
  cases w with | nil => rfl | cons s _ => cases s <;> rfl

theorem wordRowMin_le_wordRowMax :
    ∀ (w : List Step) (y : ℕ), wordRowMin w y ≤ wordRowMax w y
  | [], _ => le_rfl
  | Step.U :: _, 0 => le_rfl
  | Step.U :: rest, k + 1 => wordRowMin_le_wordRowMax rest k
  | Step.R :: _, 0 => Nat.zero_le _
  | Step.R :: rest, k + 1 => Nat.succ_le_succ (wordRowMin_le_wordRowMax rest (k + 1))

theorem wordRowMin_succ :
    ∀ (w : List Step) (y : ℕ), wordRowMin w (y + 1) = wordRowMax w y
  | [], _ => rfl
  | Step.U :: rest, 0 => wordRowMin_zero rest
  | Step.U :: rest, k + 1 => wordRowMin_succ rest k
  | Step.R :: rest, y => congrArg Nat.succ (wordRowMin_succ rest y)

theorem wordRowMin_mono (w : List Step) : Monotone (wordRowMin w) :=
  monotone_nat_of_le_succ fun y ↦ by
    rw [wordRowMin_succ]; exact wordRowMin_le_wordRowMax w y

theorem wordRowMax_mono (w : List Step) : Monotone (wordRowMax w) :=
  monotone_nat_of_le_succ fun y ↦ by
    rw [← wordRowMin_succ]; exact wordRowMin_le_wordRowMax w (y + 1)

theorem wordRowMax_last :
    ∀ w : List Step, wordRowMax w (w.count Step.U) = w.count Step.R
  | [] => rfl
  | Step.U :: rest => by
    rw [List.count_cons_of_ne (by decide : Step.U ≠ Step.R), List.count_cons_self]
    exact wordRowMax_last rest
  | Step.R :: rest => by
    rw [List.count_cons_of_ne (by decide : Step.R ≠ Step.U), List.count_cons_self,
      wordRowMax, wordRowMax_last rest]

/-- Row-wise characterization of occupied lattice squares `(x, y)` of a snake graph
`SnakeGraph.mk w`. -/
theorem exists_tilePos_eq_row_iff :
    ∀ (w : List Step) (x y : ℕ),
      (∃ t : Fin (SnakeGraph.mk w).numTiles, (SnakeGraph.mk w).tilePos t = (x, y)) ↔
        y < w.count Step.U + 1 ∧ wordRowMin w y ≤ x ∧ x ≤ wordRowMax w y
  | [], x, y => by
    constructor
    · rintro ⟨t, ht⟩
      rw [SnakeGraph.tilePos_def, List.take_nil, List.count_nil] at ht
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ht
      exact ⟨Nat.zero_lt_one, le_rfl, le_rfl⟩
    · rintro ⟨hy, _, hx2⟩
      have hy0 : y = 0 := by simp at hy; omega
      have hx0 : x = 0 := by
        change x ≤ 0 at hx2; omega
      refine ⟨⟨0, by simp [SnakeGraph.numTiles_def]⟩, ?_⟩
      rw [SnakeGraph.tilePos_def]; simp [hx0, hy0]
  | Step.U :: rest, x, y => by
    have hsplit : (∃ t : Fin (SnakeGraph.mk (Step.U :: rest)).numTiles,
        (SnakeGraph.mk (Step.U :: rest)).tilePos t = (x, y)) ↔
        (x = 0 ∧ y = 0) ∨ ∃ t' : Fin (SnakeGraph.mk rest).numTiles,
          ((SnakeGraph.mk rest).tilePos t').1 = x ∧
            ((SnakeGraph.mk rest).tilePos t').2 + 1 = y := by
      constructor
      · rintro ⟨t, ht⟩
        by_cases ht0 : t.val = 0
        · rw [SnakeGraph.tilePos_def, ht0, List.take_zero, List.count_nil, List.count_nil] at ht
          exact Or.inl (Prod.mk.inj ht.symm)
        · have ht_lt : t.val < (Step.U :: rest).length + 1 :=
            t.isLt.trans_eq (SnakeGraph.numTiles_def _)
          let k : ℕ := t.val - 1
          have hk_lt : k < (SnakeGraph.mk rest).numTiles := by
            rw [SnakeGraph.numTiles_def]; dsimp only
            simp only [List.length_cons] at ht_lt; omega
          let t' : Fin (SnakeGraph.mk rest).numTiles := ⟨k, hk_lt⟩
          have htake : (Step.U :: rest).take t.val = Step.U :: rest.take k := by
            have : t.val = k + 1 := by omega
            rw [this, List.take_succ_cons]
          rw [SnakeGraph.tilePos_def, htake] at ht
          have ht' : (SnakeGraph.mk rest).tilePos t' =
              ((rest.take k).count Step.R, (rest.take k).count Step.U) := by
            rw [SnakeGraph.tilePos_def]
          rw [List.count_cons_of_ne (by decide : Step.U ≠ Step.R), List.count_cons_self] at ht
          obtain ⟨hx, hy⟩ := Prod.mk.inj ht
          exact Or.inr ⟨t', ht' ▸ hx, ht' ▸ hy⟩
      · rintro (⟨rfl, rfl⟩ | ⟨t', hx', hy'⟩)
        · exact ⟨⟨0, by simp [SnakeGraph.numTiles_def]⟩, by rw [SnakeGraph.tilePos_def]; simp⟩
        · have ht'_lt : t'.val < rest.length + 1 :=
            t'.isLt.trans_eq (SnakeGraph.numTiles_def _)
          have ht'' : t'.val + 1 < (SnakeGraph.mk (Step.U :: rest)).numTiles :=
            lt_of_lt_of_eq (by simp only [List.length_cons]; omega)
              (SnakeGraph.numTiles_def _).symm
          refine ⟨⟨t'.val + 1, ht''⟩, ?_⟩
          rw [SnakeGraph.tilePos_def, List.take_succ_cons,
            List.count_cons_of_ne (by decide : Step.U ≠ Step.R), List.count_cons_self]
          rw [SnakeGraph.tilePos_def] at hx' hy'
          exact Prod.ext hx' hy'
    rw [hsplit, List.count_cons_self]
    cases y with
    | zero =>
      simp only [and_true, Nat.succ_ne_zero, and_false, exists_false, or_false,
        Nat.zero_lt_succ, true_and]
      change x = 0 ↔ 0 ≤ x ∧ x ≤ 0
      exact ⟨fun hx ↦ ⟨Nat.zero_le _, hx.le⟩, fun h ↦ Nat.le_zero.mp h.2⟩
    | succ k =>
      simp only [Nat.succ_ne_zero, and_false, Nat.add_right_cancel_iff, false_or]
      have ih := exists_tilePos_eq_row_iff rest x k
      simp only [Prod.ext_iff] at ih
      rw [ih]
      exact ⟨fun ⟨hk, h1, h2⟩ ↦ ⟨Nat.succ_lt_succ hk, h1, h2⟩,
        fun ⟨hk, h1, h2⟩ ↦ ⟨Nat.lt_of_succ_lt_succ hk, h1, h2⟩⟩
  | Step.R :: rest, x, y => by
    have hsplit : (∃ t : Fin (SnakeGraph.mk (Step.R :: rest)).numTiles,
        (SnakeGraph.mk (Step.R :: rest)).tilePos t = (x, y)) ↔
        (x = 0 ∧ y = 0) ∨ ∃ t' : Fin (SnakeGraph.mk rest).numTiles,
          ((SnakeGraph.mk rest).tilePos t').1 + 1 = x ∧
            ((SnakeGraph.mk rest).tilePos t').2 = y := by
      constructor
      · rintro ⟨t, ht⟩
        by_cases ht0 : t.val = 0
        · rw [SnakeGraph.tilePos_def, ht0, List.take_zero, List.count_nil, List.count_nil] at ht
          exact Or.inl (Prod.mk.inj ht.symm)
        · have ht_lt : t.val < (Step.R :: rest).length + 1 :=
            t.isLt.trans_eq (SnakeGraph.numTiles_def _)
          let k : ℕ := t.val - 1
          have hk_lt : k < (SnakeGraph.mk rest).numTiles := by
            rw [SnakeGraph.numTiles_def]; dsimp only
            simp only [List.length_cons] at ht_lt; omega
          let t' : Fin (SnakeGraph.mk rest).numTiles := ⟨k, hk_lt⟩
          have htake : (Step.R :: rest).take t.val = Step.R :: rest.take k := by
            have : t.val = k + 1 := by omega
            rw [this, List.take_succ_cons]
          rw [SnakeGraph.tilePos_def, htake] at ht
          have ht' : (SnakeGraph.mk rest).tilePos t' =
              ((rest.take k).count Step.R, (rest.take k).count Step.U) := by
            rw [SnakeGraph.tilePos_def]
          rw [List.count_cons_self, List.count_cons_of_ne (by decide : Step.R ≠ Step.U)] at ht
          obtain ⟨hx, hy⟩ := Prod.mk.inj ht
          exact Or.inr ⟨t', ht' ▸ hx, ht' ▸ hy⟩
      · rintro (⟨rfl, rfl⟩ | ⟨t', hx', hy'⟩)
        · exact ⟨⟨0, by simp [SnakeGraph.numTiles_def]⟩, by rw [SnakeGraph.tilePos_def]; simp⟩
        · have ht'_lt : t'.val < rest.length + 1 :=
            t'.isLt.trans_eq (SnakeGraph.numTiles_def _)
          have ht'' : t'.val + 1 < (SnakeGraph.mk (Step.R :: rest)).numTiles :=
            lt_of_lt_of_eq (by simp only [List.length_cons]; omega)
              (SnakeGraph.numTiles_def _).symm
          refine ⟨⟨t'.val + 1, ht''⟩, ?_⟩
          rw [SnakeGraph.tilePos_def, List.take_succ_cons, List.count_cons_self,
            List.count_cons_of_ne (by decide : Step.R ≠ Step.U)]
          rw [SnakeGraph.tilePos_def] at hx' hy'
          exact Prod.ext hx' hy'
    rw [hsplit, List.count_cons_of_ne (by decide : Step.R ≠ Step.U)]
    cases x with
    | zero =>
      cases y with
      | zero => simp [wordRowMin]
      | succ k => simp [wordRowMin]
    | succ x' =>
      simp only [Nat.succ_ne_zero, false_and, Nat.add_right_cancel_iff, false_or]
      have ih := exists_tilePos_eq_row_iff rest x' y
      simp only [Prod.ext_iff] at ih
      rw [ih]
      cases y with
      | zero =>
        have hm0 := wordRowMin_zero rest
        exact ⟨fun ⟨hy, _, h2⟩ ↦ ⟨hy, Nat.zero_le _, Nat.succ_le_succ h2⟩,
          fun ⟨hy, _, h2⟩ ↦ ⟨hy, by rw [hm0]; exact Nat.zero_le _, Nat.le_of_succ_le_succ h2⟩⟩
      | succ k =>
        exact ⟨fun ⟨hy, h1, h2⟩ ↦ ⟨hy, Nat.succ_le_succ h1, Nat.succ_le_succ h2⟩,
          fun ⟨hy, h1, h2⟩ ↦ ⟨hy, Nat.le_of_succ_le_succ h1, Nat.le_of_succ_le_succ h2⟩⟩

private lemma antitone_lambdaRow (G : SnakeGraph) :
    Antitone (fun i : Fin G.height ↦ wordRowMax G.word (G.height - 1 - i.val) + 1) :=
  fun _ _ hij ↦ Nat.succ_le_succ (wordRowMax_mono G.word (by omega))

private lemma antitone_muRow (G : SnakeGraph) :
    Antitone (fun i : Fin G.height ↦ wordRowMin G.word (G.height - 1 - i.val)) :=
  fun _ _ hij ↦ wordRowMin_mono G.word (by omega)

/-- Bounding partition $\lambda(G)$ whose bottom-right boundary path follows the bottom boundary
of the snake graph `G`. -/
def SnakeGraph.lambda (G : SnakeGraph) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun i : Fin G.height ↦ wordRowMax G.word (G.height - 1 - i.val) + 1)
    (antitone_lambdaRow G)

/-- Inner bounding partition $\mu(G) < \lambda(G)$ such that `G` is the skew Young diagram
$\lambda(G) / \mu(G)$. -/
def SnakeGraph.mu (G : SnakeGraph) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun i : Fin G.height ↦ wordRowMin G.word (G.height - 1 - i.val))
    (antitone_muRow G)

/-- Bounding partition $\lambda(x) = \lambda(G(x))$ for a rational $x > 1$. -/
def ratLambda (x : ℚ) (hx : 1 < x) : YoungDiagram := (ratSnakeGraph x hx).lambda

/-- Inner bounding partition $\mu(x) = \mu(G(x))$ for a rational $x > 1$. -/
def ratMu (x : ℚ) (hx : 1 < x) : YoungDiagram := (ratSnakeGraph x hx).mu

theorem ratLambda_def (x : ℚ) (hx : 1 < x) :
    ratLambda x hx = (ratSnakeGraph x hx).lambda := by rfl

theorem ratMu_def (x : ℚ) (hx : 1 < x) :
    ratMu x hx = (ratSnakeGraph x hx).mu := by rfl

/-- Row length of `G.lambda` for row index `i < G.height`. -/
theorem rowLen_lambda_of_lt (G : SnakeGraph) {i : ℕ} (hi : i < G.height) :
    G.lambda.rowLen i = wordRowMax G.word (G.height - 1 - i) + 1 := by
  simpa [SnakeGraph.lambda] using
    YoungDiagram.rowLen_ofRowLensFin _ (antitone_lambdaRow G) ⟨i, hi⟩

/-- Row length of `G.lambda` vanishes for `G.height ≤ i`. -/
theorem rowLen_lambda_of_le (G : SnakeGraph) {i : ℕ} (hi : G.height ≤ i) :
    G.lambda.rowLen i = 0 :=
  YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ (antitone_lambdaRow G) hi

/-- Row length of `G.mu` for row index `i < G.height`. -/
theorem rowLen_mu_of_lt (G : SnakeGraph) {i : ℕ} (hi : i < G.height) :
    G.mu.rowLen i = wordRowMin G.word (G.height - 1 - i) := by
  simpa [SnakeGraph.mu] using
    YoungDiagram.rowLen_ofRowLensFin _ (antitone_muRow G) ⟨i, hi⟩

/-- Row length of `G.mu` vanishes for `G.height ≤ i`. -/
theorem rowLen_mu_of_le (G : SnakeGraph) {i : ℕ} (hi : G.height ≤ i) :
    G.mu.rowLen i = 0 :=
  YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ (antitone_muRow G) hi

private lemma fitsInBox_mono {k m : ℕ} {ν lam : YoungDiagram} (h : ν ≤ lam)
    (hlam : lam.FitsInBox k m) : ν.FitsInBox k m := by
  rw [YoungDiagram.fitsInBox_iff] at hlam ⊢
  exact ⟨not_lt.mp fun hc ↦ (YoungDiagram.mem_iff_lt_colLen.mp
      (h (YoungDiagram.mem_iff_lt_colLen.mpr hc))).not_ge hlam.1,
    not_lt.mp fun hr ↦ (YoungDiagram.mem_iff_lt_rowLen.mp
      (h (YoungDiagram.mem_iff_lt_rowLen.mpr hr))).not_ge hlam.2⟩

/-- Strict partition containment $\mu(G) < \lambda(G)$. -/
theorem SnakeGraph.mu_lt_lambda (G : SnakeGraph) : G.mu < G.lambda := by
  have hle : G.mu ≤ G.lambda := YoungDiagram.le_of_forall_rowLen_le fun i ↦ by
    by_cases hi : i < G.height
    · rw [rowLen_mu_of_lt G hi, rowLen_lambda_of_lt G hi]
      exact Nat.le_succ_of_le (wordRowMin_le_wordRowMax G.word (G.height - 1 - i))
    · rw [rowLen_mu_of_le G (not_lt.mp hi), rowLen_lambda_of_le G (not_lt.mp hi)]
  have hne : G.mu ≠ G.lambda := fun h ↦ by
    have hH : 0 < G.height := by rw [SnakeGraph.height_def]; exact Nat.succ_pos _
    have hr := congrArg (fun ν : YoungDiagram ↦ ν.rowLen 0) h
    rw [rowLen_mu_of_lt G hH, rowLen_lambda_of_lt G hH] at hr
    have := wordRowMin_le_wordRowMax G.word (G.height - 1 - 0)
    omega
  exact lt_of_le_of_ne hle hne

theorem SnakeGraph.mu_le_lambda (G : SnakeGraph) : G.mu ≤ G.lambda := G.mu_lt_lambda.le

theorem ratMu_lt_ratLambda {x : ℚ} (hx : 1 < x) : ratMu x hx < ratLambda x hx :=
  (ratSnakeGraph x hx).mu_lt_lambda

theorem ratMu_le_ratLambda {x : ℚ} (hx : 1 < x) : ratMu x hx ≤ ratLambda x hx :=
  (ratMu_lt_ratLambda hx).le

/-- The bounding partition $\lambda(G)$ fits inside the $G.\mathrm{height} \times G.\mathrm{width}$
rectangle. -/
theorem SnakeGraph.lambda_fitsInBox (G : SnakeGraph) : G.lambda.FitsInBox G.height G.width := by
  rw [YoungDiagram.fitsInBox_iff]
  have hcol : G.lambda.colLen 0 ≤ G.height :=
    YoungDiagram.colLen_zero_ofRowLensFin_le _ (antitone_lambdaRow G)
  have hH : 0 < G.height := by rw [SnakeGraph.height_def]; exact Nat.succ_pos _
  refine ⟨hcol, ?_⟩
  rw [rowLen_lambda_of_lt G hH, Nat.sub_zero, SnakeGraph.height_def, Nat.add_sub_cancel,
    wordRowMax_last, SnakeGraph.width_def]

theorem SnakeGraph.mu_fitsInBox (G : SnakeGraph) : G.mu.FitsInBox G.height G.width :=
  fitsInBox_mono G.mu_le_lambda G.lambda_fitsInBox

theorem ratLambda_fitsInBox {x : ℚ} (hx : 1 < x) :
    (ratLambda x hx).FitsInBox (EvenCF.ofRat x hx).evenSum (EvenCF.ofRat x hx).oddSum := by
  simpa [ratLambda_def, height_ratSnakeGraph, width_ratSnakeGraph] using
    (ratSnakeGraph x hx).lambda_fitsInBox

theorem ratMu_fitsInBox {x : ℚ} (hx : 1 < x) :
    (ratMu x hx).FitsInBox (EvenCF.ofRat x hx).evenSum (EvenCF.ofRat x hx).oddSum :=
  fitsInBox_mono (ratMu_le_ratLambda hx) (ratLambda_fitsInBox hx)

/-- Boundary row-interval characterization: row `i < G.height` of a diagram `ν` satisfies
`G.mu.rowLen i ≤ ν.rowLen i` and `ν.rowLen i ≤ G.lambda.rowLen i` iff its length lies in
`[wordRowMin G.word y, wordRowMax G.word y + 1]` at `y = G.height - 1 - i`. -/
theorem SnakeGraph.rowLen_mem_Icc_iff (G : SnakeGraph) {ν : YoungDiagram}
    (hν : ν.colLen 0 ≤ G.height) :
    (G.mu ≤ ν ∧ ν ≤ G.lambda) ↔
      ∀ y : Fin G.height,
        wordRowMin G.word y.val ≤ ν.rowLen (G.height - 1 - y.val) ∧
          ν.rowLen (G.height - 1 - y.val) ≤ wordRowMax G.word y.val + 1 := by
  constructor
  · rintro ⟨hmu, hlam⟩ y
    have hi : G.height - 1 - y.val < G.height := by omega
    have h1 := YoungDiagram.rowLen_le_of_le hmu (G.height - 1 - y.val)
    have h2 := YoungDiagram.rowLen_le_of_le hlam (G.height - 1 - y.val)
    rw [rowLen_mu_of_lt G hi] at h1
    rw [rowLen_lambda_of_lt G hi] at h2
    have hy_eq : G.height - 1 - (G.height - 1 - y.val) = y.val := by omega
    rw [hy_eq] at h1 h2
    exact ⟨h1, h2⟩
  · intro hrow
    refine ⟨YoungDiagram.le_of_forall_rowLen_le fun i ↦ ?_,
      YoungDiagram.le_of_forall_rowLen_le fun i ↦ ?_⟩
    · by_cases hi : i < G.height
      · rw [rowLen_mu_of_lt G hi]
        have hy := (hrow ⟨G.height - 1 - i, by omega⟩).1
        have heq : G.height - 1 - (G.height - 1 - i) = i := by omega
        rwa [heq] at hy
      · rw [rowLen_mu_of_le G (not_lt.mp hi)]; exact Nat.zero_le _
    · by_cases hi : i < G.height
      · rw [rowLen_lambda_of_lt G hi]
        have hy := (hrow ⟨G.height - 1 - i, by omega⟩).2
        have heq : G.height - 1 - (G.height - 1 - i) = i := by omega
        rwa [heq] at hy
      · rw [ν.rowLen_eq_zero_of_colLen_le (hν.trans (not_lt.mp hi))]; exact Nat.zero_le _

/-- Skew Young diagram characterization: a box `(i, j)` lies in $\lambda(G) \setminus \mu(G)$
iff `i < G.height` and `(j, G.height - 1 - i)` is a tile position of `G`. -/
theorem SnakeGraph.mem_lambda_and_notMem_mu_iff (G : SnakeGraph) (i j : ℕ) :
    ((i, j) ∈ G.lambda ∧ (i, j) ∉ G.mu) ↔
      i < G.height ∧ ∃ t : Fin G.numTiles, G.tilePos t = (j, G.height - 1 - i) := by
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, not_lt]
  by_cases hi : i < G.height
  · rw [rowLen_lambda_of_lt G hi, rowLen_mu_of_lt G hi, Nat.lt_succ_iff,
      show G.tilePos = (SnakeGraph.mk G.word).tilePos from rfl,
      exists_tilePos_eq_row_iff G.word j (G.height - 1 - i)]
    have hy : G.height - 1 - i < G.word.count Step.U + 1 := by
      rw [SnakeGraph.height_def]; omega
    simp only [hi, hy, true_and]; exact and_comm
  · rw [rowLen_lambda_of_le G (not_lt.mp hi)]; simp [hi]

/-! ### Part 2: Explicit block formulas (Proposition 2.2.2) and Example 2.2.2 -/

namespace EvenCF

/-- Running prefix sum $\sum_{i=1}^{j+1} a_{2i-1}$ of odd-indexed partial quotients. -/
def prefixOddSum (cf : EvenCF) (j : ℕ) : ℕ :=
  ((cf.pairs.take (j + 1)).map Prod.fst).sum

private lemma prefixOddSum_pos (cf : EvenCF) {j : ℕ} (hj : j < cf.pairs.length) :
    0 < cf.prefixOddSum j := by
  have hle : (cf.pairs[j]).1 ≤ cf.prefixOddSum j := by
    have htake : cf.pairs.take (j + 1) = cf.pairs.take j ++ [cf.pairs[j]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hj]; rfl
    dsimp [prefixOddSum]
    rw [htake, List.map_append, List.sum_append]
    simp
  have hpos := cf.pos_fst cf.pairs[j] (List.getElem_mem hj)
  omega

/-- Explicit row-length list $(\lambda_1^{b_m}, \lambda_2^{b_{m-1}}, \dots, \lambda_m^{b_1})$
where $\lambda_k = \sum_{i=1}^{m+1-k} a_i$. -/
def lambdaRowLens (cf : EvenCF) : List ℕ :=
  (List.range cf.pairs.length).reverse.flatMap fun j ↦
    List.replicate (cf.pairs.getD j (0, 0)).2 (cf.prefixOddSum j)

/-- Explicit row-length list $(\mu_1^{c_1}, \dots, \mu_m^{c_m})$ where
$\mu_i = \lambda_i - 1$, $c_1 = b_m - 1$, and $c_i = b_{m+1-i}$ otherwise. -/
def muRowLens (cf : EvenCF) : List ℕ :=
  (List.range cf.pairs.length).reverse.flatMap fun j ↦
    List.replicate
      (if j + 1 = cf.pairs.length then (cf.pairs.getD j (0, 0)).2 - 1
      else (cf.pairs.getD j (0, 0)).2)
      (cf.prefixOddSum j - 1)

@[simp] theorem lambdaRowLens_single (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (single a b ha hb).lambdaRowLens = List.replicate b a := by
  rw [lambdaRowLens, single_pairs]
  simp [prefixOddSum]

@[simp] theorem muRowLens_single (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (single a b ha hb).muRowLens = List.replicate (b - 1) (a - 1) := by
  rw [muRowLens, single_pairs]
  simp [prefixOddSum]

private lemma list_flatMap_congr {α β : Type*} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons]
    rw [h a List.mem_cons_self, ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb)]

@[simp] theorem lambdaRowLens_cons (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (cf : EvenCF) :
    (cons a b ha hb cf).lambdaRowLens =
      cf.lambdaRowLens.map (a + ·) ++ List.replicate b a := by
  rw [lambdaRowLens, lambdaRowLens]
  simp only [prefixOddSum, cons_pairs]
  rw [List.length_cons, List.range_succ_eq_map, List.reverse_cons, List.flatMap_append,
    List.flatMap_singleton, ← List.map_reverse, List.flatMap_map, List.map_flatMap]
  simp only [List.getD_cons_zero]
  rw [show (List.map Prod.fst (List.take (0 + 1) ((a, b) :: cf.pairs))).sum = a by simp]
  congr 1
  refine list_flatMap_congr fun j _ ↦ ?_
  simp only [List.getD_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons,
    List.map_replicate]

@[simp] theorem muRowLens_cons (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (cf : EvenCF) :
    (cons a b ha hb cf).muRowLens =
      cf.muRowLens.map (a + ·) ++ List.replicate b (a - 1) := by
  have hlen : cf.pairs.length ≠ 0 := fun h ↦ cf.nonempty (List.length_eq_zero_iff.mp h)
  rw [muRowLens, muRowLens]
  simp only [prefixOddSum, cons_pairs]
  rw [List.length_cons, List.range_succ_eq_map, List.reverse_cons, List.flatMap_append,
    List.flatMap_singleton, ← List.map_reverse, List.flatMap_map, List.map_flatMap]
  simp only [List.getD_cons_zero, Nat.succ_inj, hlen.symm, ↓reduceIte]
  rw [show (List.map Prod.fst (List.take (0 + 1) ((a, b) :: cf.pairs))).sum = a by simp]
  congr 1
  refine list_flatMap_congr fun j hj ↦ ?_
  rw [List.mem_reverse, List.mem_range] at hj
  have hpos := cf.prefixOddSum_pos hj
  dsimp [prefixOddSum] at hpos ⊢
  simp only [List.getD_cons_succ, List.map_cons, List.sum_cons, List.map_replicate]
  rw [show a + ((cf.pairs.take (j + 1)).map Prod.fst).sum - 1 =
    a + (((cf.pairs.take (j + 1)).map Prod.fst).sum - 1) by omega]

@[simp] theorem length_lambdaRowLens (cf : EvenCF) : cf.lambdaRowLens.length = cf.evenSum := by
  induction cf using EvenCF.induction_on with
  | single a b ha hb => simp
  | cons a b ha hb rest ih => simp [ih]; omega

@[simp] theorem length_muRowLens (cf : EvenCF) : cf.muRowLens.length = cf.evenSum - 1 := by
  induction cf using EvenCF.induction_on with
  | single a b ha hb => simp
  | cons a b ha hb rest ih => have := rest.evenSum_pos; simp [ih]; omega

private lemma sortedGE_replicate (n x : ℕ) : (List.replicate n x).SortedGE :=
  List.sortedGE_iff_pairwise.mpr (List.pairwise_replicate.mpr (Or.inr le_rfl))

private lemma sortedGE_append_replicate {l : List ℕ} {b x : ℕ}
    (hl : l.SortedGE) (hle : ∀ y ∈ l, x ≤ y) : (l ++ List.replicate b x).SortedGE := by
  rw [List.sortedGE_iff_pairwise, List.pairwise_append]
  refine ⟨List.sortedGE_iff_pairwise.mp hl,
    List.sortedGE_iff_pairwise.mp (sortedGE_replicate b x), fun y hy z hz ↦ ?_⟩
  rw [List.mem_replicate] at hz
  exact hz.2 ▸ hle y hy

theorem sortedGE_lambdaRowLens (cf : EvenCF) : cf.lambdaRowLens.SortedGE := by
  induction cf using EvenCF.induction_on with
  | single a b ha hb => rw [lambdaRowLens_single]; exact sortedGE_replicate b a
  | cons a b ha hb rest ih =>
    rw [lambdaRowLens_cons]
    refine sortedGE_append_replicate
      (List.sortedGE_iff_pairwise.mpr (List.pairwise_map.mpr ?_)) fun y hy ↦ ?_
    · exact (List.sortedGE_iff_pairwise.mp ih).imp fun h ↦ Nat.add_le_add_left h a
    · obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy; exact Nat.le_add_right a z

theorem sortedGE_muRowLens (cf : EvenCF) : cf.muRowLens.SortedGE := by
  induction cf using EvenCF.induction_on with
  | single a b ha hb => rw [muRowLens_single]; exact sortedGE_replicate (b - 1) (a - 1)
  | cons a b ha hb rest ih =>
    rw [muRowLens_cons]
    refine sortedGE_append_replicate
      (List.sortedGE_iff_pairwise.mpr (List.pairwise_map.mpr ?_)) fun y hy ↦ ?_
    · exact (List.sortedGE_iff_pairwise.mp ih).imp fun h ↦ Nat.add_le_add_left h a
    · obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy; omega

end EvenCF

private lemma wordRowMax_replicate_R :
    ∀ (k : ℕ) (w : List Step) (y : ℕ),
      wordRowMax (List.replicate k Step.R ++ w) y = wordRowMax w y + k
  | 0, w, y => by simp
  | k + 1, w, y => by
    rw [List.replicate_succ, List.cons_append, wordRowMax, wordRowMax_replicate_R k w y]; omega

private lemma wordRowMin_replicate_R_succ :
    ∀ (k : ℕ) (w : List Step) (y : ℕ),
      wordRowMin (List.replicate k Step.R ++ w) (y + 1) = wordRowMin w (y + 1) + k
  | 0, w, y => by simp
  | k + 1, w, y => by
    rw [List.replicate_succ, List.cons_append, wordRowMin, wordRowMin_replicate_R_succ k w y]; omega

private lemma wordRowMax_replicate_U :
    ∀ (b : ℕ) (w : List Step) (y : ℕ),
      wordRowMax (List.replicate b Step.U ++ w) y = if y < b then 0 else wordRowMax w (y - b)
  | 0, w, y => by simp
  | b + 1, w, 0 => by rw [List.replicate_succ, List.cons_append, wordRowMax]; simp
  | b + 1, w, y + 1 => by
    rw [List.replicate_succ, List.cons_append, wordRowMax, wordRowMax_replicate_U b w y]
    simp

private lemma wordRowMin_replicate_U :
    ∀ (b : ℕ) (w : List Step) (y : ℕ),
      wordRowMin (List.replicate b Step.U ++ w) y = if y < b then 0 else wordRowMin w (y - b)
  | 0, w, y => by simp
  | b + 1, w, 0 => by rw [List.replicate_succ, List.cons_append, wordRowMin]; simp
  | b + 1, w, y + 1 => by
    rw [List.replicate_succ, List.cons_append, wordRowMin, wordRowMin_replicate_U b w y]
    simp

private lemma wordRowMax_cons_snakeWord (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (cf : EvenCF) (y : ℕ) :
    wordRowMax (EvenCF.cons a b ha hb cf).snakeWord y + 1 =
      if y < b then a else (wordRowMax cf.snakeWord (y - b) + 1) + a := by
  rw [EvenCF.snakeWord_cons, List.append_assoc, wordRowMax_replicate_R, wordRowMax_replicate_U]
  by_cases hy : y < b
  · simp [hy]; omega
  · simp only [hy, ↓reduceIte]
    rcases hk : y - b with _ | k <;> simp [wordRowMax] <;> omega

private lemma wordRowMin_cons_snakeWord_succ (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (cf : EvenCF)
    (k : ℕ) :
    wordRowMin (EvenCF.cons a b ha hb cf).snakeWord (k + 1) =
      if k + 1 ≤ b then a - 1 else wordRowMin cf.snakeWord (k + 1 - b) + a := by
  rw [EvenCF.snakeWord_cons, List.append_assoc, wordRowMin_replicate_R_succ, wordRowMin_replicate_U]
  by_cases hlt : k + 1 < b
  · simp [hlt, hlt.le]
  · by_cases hle : k + 1 ≤ b
    · have heq : k + 1 = b := by omega
      simp [heq, wordRowMin_zero]
    · simp only [hlt, ↓reduceIte, hle]
      have hpos : 0 < k + 1 - b := by omega
      obtain ⟨d, hd⟩ : ∃ d : ℕ, k + 1 - b = d + 1 := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [hd, wordRowMin]; omega

private lemma rowLen_ofRowLens_eq {w : List ℕ} (hw : w.SortedGE) (i : ℕ) :
    (YoungDiagram.ofRowLens w hw).rowLen i = if h : i < w.length then w[i] else 0 := by
  split_ifs with hi
  · exact YoungDiagram.rowLen_ofRowLens ⟨i, hi⟩
  · exact YoungDiagram.rowLen_eq_zero_of_colLen_le
      (not_lt.mp fun hcol ↦ by
        obtain ⟨h', -⟩ := YoungDiagram.mem_ofRowLens.mp (YoungDiagram.mem_iff_lt_colLen.mpr hcol)
        exact hi h')

/-- The upper bounding partition $\lambda(r/s)$ has row lengths
$(\lambda_1^{b_m}, \lambda_2^{b_{m-1}}, \dots, \lambda_m^{b_1})$ with
$\lambda_k = \sum_{i=1}^{m+1-k} a_i$. -/
theorem lambda_snakeGraph_eq_ofRowLens (cf : EvenCF) :
    cf.snakeGraph.lambda = YoungDiagram.ofRowLens cf.lambdaRowLens cf.sortedGE_lambdaRowLens := by
  apply YoungDiagram.rowLen_injective; ext i
  rw [rowLen_ofRowLens_eq]
  induction cf using EvenCF.induction_on generalizing i with
  | single a b ha hb =>
    simp only [EvenCF.lambdaRowLens_single, List.length_replicate]
    by_cases hi : i < b
    · simp only [hi, ↓reduceDIte, List.getElem_replicate]
      rw [rowLen_lambda_of_lt _ (by simp [hi])]
      simp only [height_snakeGraph, EvenCF.evenSum_single, EvenCF.word_snakeGraph,
        EvenCF.snakeWord_single, wordRowMax_replicate_R]
      rw [← List.append_nil (List.replicate (b - 1) Step.U), wordRowMax_replicate_U]
      by_cases hsub : b - 1 - i < b - 1 <;> simp [hsub, wordRowMax] <;> omega
    · simp only [hi, ↓reduceDIte]
      rw [rowLen_lambda_of_le _ (by simp [not_lt.mp hi])]
  | cons a b ha hb rest ih =>
    simp only [EvenCF.lambdaRowLens_cons, EvenCF.length_lambdaRowLens, List.length_append,
      List.length_map, List.length_replicate]
    by_cases hi : i < rest.evenSum + b
    · simp only [hi, ↓reduceDIte]
      rw [rowLen_lambda_of_lt _ (by simp; omega)]
      rw [show (EvenCF.cons a b ha hb rest).snakeGraph.height = b + rest.evenSum by simp]
      by_cases hi' : i < rest.evenSum
      · have hy : b ≤ b + rest.evenSum - 1 - i := by omega
        have hy_sub : b + rest.evenSum - 1 - i - b = rest.evenSum - 1 - i := by omega
        rw [List.getElem_append_left (by simp [hi']), List.getElem_map, EvenCF.word_snakeGraph,
          wordRowMax_cons_snakeWord]
        simp only [not_lt.mpr hy, ↓reduceIte, hy_sub]
        have ih_i := ih i
        simp only [EvenCF.length_lambdaRowLens, hi', ↓reduceDIte] at ih_i
        rw [rowLen_lambda_of_lt _ (by simp [hi'])] at ih_i
        simp only [height_snakeGraph, EvenCF.word_snakeGraph] at ih_i
        rw [← ih_i]; omega
      · have hy : b + rest.evenSum - 1 - i < b := by omega
        rw [List.getElem_append_right (by simp [not_lt.mp hi']), List.getElem_replicate,
          EvenCF.word_snakeGraph, wordRowMax_cons_snakeWord]
        simp only [hy, ↓reduceIte]
    · simp only [hi, ↓reduceDIte]
      rw [rowLen_lambda_of_le _ (by simp; omega)]

/-- The row-length list of `cf.snakeGraph.lambda` equals `cf.lambdaRowLens`. -/
theorem rowLens_lambda_snakeGraph (cf : EvenCF) :
    cf.snakeGraph.lambda.rowLens = cf.lambdaRowLens := by
  rw [lambda_snakeGraph_eq_ofRowLens]
  refine YoungDiagram.rowLens_ofRowLens_eq_self fun x hx ↦ ?_
  dsimp [EvenCF.lambdaRowLens] at hx
  rw [List.mem_flatMap] at hx
  obtain ⟨j, hj, hx⟩ := hx
  rw [List.mem_reverse, List.mem_range] at hj
  rw [List.mem_replicate] at hx
  exact hx.2 ▸ cf.prefixOddSum_pos hj

/-- The lower bounding partition $\mu(r/s)$ has row lengths
$(\mu_1^{c_1}, \dots, \mu_m^{c_m})$ with $\mu_i = \lambda_i - 1$, $c_1 = b_m - 1$, and
$c_i = b_{m+1-i}$ otherwise. -/
theorem mu_snakeGraph_eq_ofRowLens (cf : EvenCF) :
    cf.snakeGraph.mu = YoungDiagram.ofRowLens cf.muRowLens cf.sortedGE_muRowLens := by
  apply YoungDiagram.rowLen_injective; ext i
  rw [rowLen_ofRowLens_eq]
  induction cf using EvenCF.induction_on generalizing i with
  | single a b ha hb =>
    simp only [EvenCF.muRowLens_single, List.length_replicate]
    by_cases hi : i < b - 1
    · simp only [hi, ↓reduceDIte, List.getElem_replicate]
      rw [rowLen_mu_of_lt _ (by simp; omega)]
      simp only [height_snakeGraph, EvenCF.evenSum_single, EvenCF.word_snakeGraph,
        EvenCF.snakeWord_single]
      obtain ⟨k, hk⟩ : ∃ k : ℕ, b - 1 - i = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      rw [hk, wordRowMin_replicate_R_succ,
        ← List.append_nil (List.replicate (b - 1) Step.U), wordRowMin_replicate_U]
      by_cases hk_lt : k + 1 < b - 1 <;> simp [hk_lt, wordRowMin]
    · have hi' : b - 1 ≤ i := not_lt.mp hi
      simp only [hi, ↓reduceDIte]
      by_cases hib : i < b
      · rw [rowLen_mu_of_lt _ (by simp [hib])]
        have hsub : (EvenCF.single a b ha hb).snakeGraph.height - 1 - i = 0 := by
          simp only [height_snakeGraph, EvenCF.evenSum_single]; omega
        rw [hsub, wordRowMin_zero]
      · rw [rowLen_mu_of_le _ (by simp [not_lt.mp hib])]
  | cons a b ha hb rest ih =>
    have hrest : 0 < rest.evenSum := rest.evenSum_pos
    simp only [EvenCF.muRowLens_cons, EvenCF.length_muRowLens, List.length_append,
      List.length_map, List.length_replicate]
    by_cases hi : i < rest.evenSum - 1 + b
    · simp only [hi, ↓reduceDIte]
      rw [rowLen_mu_of_lt _ (by simp; omega)]
      rw [show (EvenCF.cons a b ha hb rest).snakeGraph.height = b + rest.evenSum by simp]
      by_cases hi1 : i < rest.evenSum - 1
      · obtain ⟨k, hk⟩ : ∃ k : ℕ, b + rest.evenSum - 1 - i = k + 1 :=
          Nat.exists_eq_succ_of_ne_zero (by omega)
        have hlt_rest : rest.evenSum - 1 - i ≠ 0 := by omega
        obtain ⟨k', hk'⟩ : ∃ k' : ℕ, rest.evenSum - 1 - i = k' + 1 :=
          Nat.exists_eq_succ_of_ne_zero hlt_rest
        have hk_gt : ¬ k + 1 ≤ b := by omega
        have hk_sub : k + 1 - b = k' + 1 := by omega
        rw [List.getElem_append_left (by simp [hi1]), List.getElem_map, EvenCF.word_snakeGraph,
          hk, wordRowMin_cons_snakeWord_succ]
        simp only [hk_gt, ↓reduceIte, hk_sub]
        have ih_i := ih i
        simp only [EvenCF.length_muRowLens, hi1, ↓reduceDIte] at ih_i
        rw [rowLen_mu_of_lt _ (by simp; omega)] at ih_i
        simp only [height_snakeGraph, EvenCF.word_snakeGraph] at ih_i
        rw [hk'] at ih_i
        rw [← ih_i]; omega
      · have hle_rest : rest.evenSum - 1 ≤ i := not_lt.mp hi1
        obtain ⟨k, hk⟩ : ∃ k : ℕ, b + rest.evenSum - 1 - i = k + 1 :=
          Nat.exists_eq_succ_of_ne_zero (by omega)
        rw [List.getElem_append_right (by simp [hle_rest]), List.getElem_replicate,
          EvenCF.word_snakeGraph, hk, wordRowMin_cons_snakeWord_succ]
        simp only [show k + 1 ≤ b by omega, ↓reduceIte]
    · have hi' : b + rest.evenSum - 1 ≤ i := by omega
      simp only [hi, ↓reduceDIte]
      by_cases hib : i < b + rest.evenSum
      · rw [rowLen_mu_of_lt _ (by simp; omega)]
        have hsub : (EvenCF.cons a b ha hb rest).snakeGraph.height - 1 - i = 0 := by
          simp only [height_snakeGraph, EvenCF.evenSum_cons]; omega
        rw [hsub, wordRowMin_zero]
      · rw [rowLen_mu_of_le _ (by simp; omega)]

/-- For $4/1 = [3, 1]$, the upper bounding partition is $\lambda(4/1) = (3)$. -/
theorem ratLambda_four_ones :
    ratLambda (4 / 1) (by norm_num) = YoungDiagram.ofRowLens [3] (by decide) := by
  have hcf : EvenCF.ofRat (4 / 1) (by norm_num) = EvenCF.single 3 1 (by decide) (by decide) := by
    have h : (EvenCF.single 3 1 (by decide) (by decide)).toRat = (4 / 1 : ℚ) := by
      rw [EvenCF.toRat_single]; norm_num
    simpa [h] using (EvenCF.single 3 1 (by decide) (by decide)).ofRat_toRat
  rw [ratLambda_def, ratSnakeGraph_def, hcf, lambda_snakeGraph_eq_ofRowLens]
  apply YoungDiagram.rowLen_injective; ext i
  rw [rowLen_ofRowLens_eq, rowLen_ofRowLens_eq]; simp

/-- For $4/1 = [3, 1]$, the lower bounding partition is $\mu(4/1) = \varnothing$. -/
theorem ratMu_four_ones : ratMu (4 / 1) (by norm_num) = ⊥ := by
  have hcf : EvenCF.ofRat (4 / 1) (by norm_num) = EvenCF.single 3 1 (by decide) (by decide) := by
    have h : (EvenCF.single 3 1 (by decide) (by decide)).toRat = (4 / 1 : ℚ) := by
      rw [EvenCF.toRat_single]; norm_num
    simpa [h] using (EvenCF.single 3 1 (by decide) (by decide)).ofRat_toRat
  rw [ratMu_def, ratSnakeGraph_def, hcf, mu_snakeGraph_eq_ofRowLens]
  apply YoungDiagram.rowLen_injective; ext i
  rw [rowLen_ofRowLens_eq, YoungDiagram.rowLen_bot]; simp

/-- For $12/5 = [2, 2, 1, 1]$, the upper bounding partition is $\lambda(12/5) = (3, 2, 2)$. -/
theorem ratLambda_twelve_fifths :
    ratLambda (12 / 5) (by norm_num) = YoungDiagram.ofRowLens [3, 2, 2] (by decide) := by
  let cf := EvenCF.cons 2 2 (by decide) (by decide) (EvenCF.single 1 1 (by decide) (by decide))
  have hcf : EvenCF.ofRat (12 / 5) (by norm_num) = cf := by
    have h : cf.toRat = (12 / 5 : ℚ) := by
      simp only [cf, EvenCF.toRat_cons, EvenCF.toRat_single]; norm_num
    simpa [h] using cf.ofRat_toRat
  rw [ratLambda_def, ratSnakeGraph_def, hcf, lambda_snakeGraph_eq_ofRowLens]
  apply YoungDiagram.rowLen_injective; ext i
  rw [rowLen_ofRowLens_eq, rowLen_ofRowLens_eq]; simp [cf]

/-- For $12/5 = [2, 2, 1, 1]$, the lower bounding partition is $\mu(12/5) = (1, 1)$. -/
theorem ratMu_twelve_fifths :
    ratMu (12 / 5) (by norm_num) = YoungDiagram.ofRowLens [1, 1] (by decide) := by
  let cf := EvenCF.cons 2 2 (by decide) (by decide) (EvenCF.single 1 1 (by decide) (by decide))
  have hcf : EvenCF.ofRat (12 / 5) (by norm_num) = cf := by
    have h : cf.toRat = (12 / 5 : ℚ) := by
      simp only [cf, EvenCF.toRat_cons, EvenCF.toRat_single]; norm_num
    simpa [h] using cf.ofRat_toRat
  rw [ratMu_def, ratSnakeGraph_def, hcf, mu_snakeGraph_eq_ofRowLens]
  apply YoungDiagram.rowLen_injective; ext i
  rw [rowLen_ofRowLens_eq, rowLen_ofRowLens_eq]; simp [cf]

/-- For $31/18 = [1, 1, 2, 1, 1, 2]$, $\lambda(31/18) = (4, 4, 3, 1)$. -/
theorem ratLambda_thirtyOne_eighteenths :
    ratLambda (31 / 18) (by norm_num) = YoungDiagram.ofRowLens [4, 4, 3, 1] (by decide) := by
  let cf := EvenCF.cons 1 1 (by decide) (by decide)
    (EvenCF.cons 2 1 (by decide) (by decide) (EvenCF.single 1 2 (by decide) (by decide)))
  have hcf : EvenCF.ofRat (31 / 18) (by norm_num) = cf := by
    have h : cf.toRat = (31 / 18 : ℚ) := by
      simp only [cf, EvenCF.toRat_cons, EvenCF.toRat_single]; norm_num
    simpa [h] using cf.ofRat_toRat
  rw [ratLambda_def, ratSnakeGraph_def, hcf, lambda_snakeGraph_eq_ofRowLens]
  apply YoungDiagram.rowLen_injective; ext i
  rw [rowLen_ofRowLens_eq, rowLen_ofRowLens_eq]; simp [cf]

/-- For $31/18 = [1, 1, 2, 1, 1, 2]$, $\mu(31/18) = (3, 2)$. -/
theorem ratMu_thirtyOne_eighteenths :
    ratMu (31 / 18) (by norm_num) = YoungDiagram.ofRowLens [3, 2] (by decide) := by
  let cf := EvenCF.cons 1 1 (by decide) (by decide)
    (EvenCF.cons 2 1 (by decide) (by decide) (EvenCF.single 1 2 (by decide) (by decide)))
  have hcf : EvenCF.ofRat (31 / 18) (by norm_num) = cf := by
    have h : cf.toRat = (31 / 18 : ℚ) := by
      simp only [cf, EvenCF.toRat_cons, EvenCF.toRat_single]; norm_num
    simpa [h] using cf.ofRat_toRat
  rw [ratMu_def, ratSnakeGraph_def, hcf, mu_snakeGraph_eq_ofRowLens]
  apply YoungDiagram.rowLen_injective; ext i
  rw [rowLen_ofRowLens_eq, rowLen_ofRowLens_eq]
  simp only [cf, EvenCF.muRowLens_cons, EvenCF.muRowLens_single]
  rcases i with _ | _ | _ | i <;> simp

end Papers.arxiv_2111_07912
