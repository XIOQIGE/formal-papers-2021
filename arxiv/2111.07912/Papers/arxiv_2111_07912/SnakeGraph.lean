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

public import Mathlib.Data.Set.Card
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.Order.UpperLower.CompleteLattice
public import Papers.arxiv_2111_07912.FencePoset
public import Papers.arxiv_2111_07912.GaussianGenerating
public import Papers.arxiv_2111_07912.QRational

import Mathlib.Tactic.Linarith

/-!
# Snake Graphs and Lattice-Path Generating Functions

This module formalizes Subsection 2.2a (`qrats.tex` lines 481–750) of Nicholas Ovenhouse,
*"$q$-Rationals and Finite Schubert Varieties"* (`arXiv:2111.07912`,
`qrats.tex`), constructing planar snake graphs $G$ and $G(r/s)$,
valid lattice paths $P(G)$, the order isomorphism $P(G) \simeq L(F(G))$, Proposition 2.2.1, and
Theorem 2.2.1 under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_07912.SnakeGraph`, `Papers.arxiv_2111_07912.SnakeGraph.dual`,
  `Papers.arxiv_2111_07912.SnakeGraph.tilePos`, `Papers.arxiv_2111_07912.EvenCF.snakeGraph`,
  `Papers.arxiv_2111_07912.ratSnakeGraph`, `Papers.arxiv_2111_07912.SnakePath`,
  `Papers.arxiv_2111_07912.RatSnakePath`, `Papers.arxiv_2111_07912.SnakePath.tilesAbove`,
  `Papers.arxiv_2111_07912.SnakePath.rank`,
  `Papers.arxiv_2111_07912.snakePathOrderIsoFence`: planar snake graphs, lattice paths $P(G)$,
  boxes above a path, and the order isomorphism $P(G) \simeq L(F(G))$.
- `Papers.arxiv_2111_07912.sum_snakePath_rank_eq_numPoly`,
  `Papers.arxiv_2111_07912.sum_ratSnakePath_rank_eq_qRationalNum`,
  `Papers.arxiv_2111_07912.card_snakePath_eq_num`,
  `Papers.arxiv_2111_07912.card_ratSnakePath_eq_num`: rank-generating function of $P(r/s)$ and
  path count $|P(r/s)| = r$, together with concrete evaluations on $4/1$, $7/3$, $13/8$, and $11/4$.

## Source correspondence

- `qrats.tex`, Subsection 2.2 (lines 481–750):
  - Definition 2.2.1 (lines 526–531): `SnakeGraph`, `SnakeGraph.dual`.
  - Definition 2.2.2 (lines 545–549): `EvenCF.snakeGraph`, `ratSnakeGraph`.
  - Definition 2.2.3 (lines 555–559): `SnakeGraph.IsValidGridPath`, `SnakePath`, `RatSnakePath`.
  - `\label{thm:path_count}` (Theorem 2.2.1, lines 563–565): `card_snakePath_eq_num`,
    `card_ratSnakePath_eq_num`.
  - `\label{prop:rank_function}` and `\label{fig:snake_core}` (Proposition 2.2.1, Figure 4,
    lines 571–664): `SnakePath.tilesAbove`, `SnakePath.rank`, `snakePathOrderIsoFence`,
    `sum_snakePath_rank_eq_numPoly`, `sum_ratSnakePath_rank_eq_qRationalNum`,
    `sum_ratSnakePath_rank_eq_eval_qRationalNum`.
  - `\label{fig:snakes}` and `\label{ex:seven_thirds_again}` (Figure 3, Example 2.2.1 & Figure 5,
    lines 490–522 and 668–749): `word_ratSnakeGraph_four_ones`, `card_ratSnakePath_four_ones`,
    `word_ratSnakeGraph_seven_thirds`, `card_ratSnakePath_seven_thirds`,
    `word_ratSnakeGraph_thirteen_eighths`, `card_ratSnakePath_thirteen_eighths`,
    `word_ratSnakeGraph_eleven_fourths`, `card_ratSnakePath_eleven_fourths`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2111_07912

open scoped Polynomial

private theorem beq_R_R : (Step.R == Step.R) = true := rfl
private theorem beq_U_U : (Step.U == Step.U) = true := rfl
private theorem beq_R_U : (Step.R == Step.U) = false := rfl
private theorem beq_U_R : (Step.U == Step.R) = false := rfl
attribute [local simp] beq_R_R beq_U_U beq_R_U beq_U_R

/-! ### Part 1: Snake graphs and lattice paths $P(G)$ -/

/-- A planar snake graph determined by its step word $W(G) \in \{R, U\}^*$. -/
@[ext]
structure SnakeGraph where
  /-- The sequence of `Step.R` (right) and `Step.U` (up) transitions between adjacent tiles. -/
  word : List Step
  deriving DecidableEq, Repr

/-- The dual snake graph $G^*$ with word $W(G^*) = W(G)^*$. -/
def SnakeGraph.dual (G : SnakeGraph) : SnakeGraph := ⟨dualWord G.word⟩

theorem SnakeGraph.dual_def (G : SnakeGraph) : G.dual = ⟨dualWord G.word⟩ := by rfl
@[simp] theorem SnakeGraph.word_dual (G : SnakeGraph) : G.dual.word = dualWord G.word := by rfl
@[simp] theorem SnakeGraph.dual_dual (G : SnakeGraph) : G.dual.dual = G := by ext; simp

/-- Number of square tiles in a snake graph `G`. -/
@[expose] def SnakeGraph.numTiles (G : SnakeGraph) : ℕ := G.word.length + 1

theorem SnakeGraph.numTiles_def (G : SnakeGraph) : G.numTiles = G.word.length + 1 := by rfl

instance instNeZeroSnakeGraphNumTiles (G : SnakeGraph) : NeZero G.numTiles :=
  ⟨by rw [SnakeGraph.numTiles_def]; exact Nat.succ_ne_zero _⟩

@[simp] theorem SnakeGraph.numTiles_dual (G : SnakeGraph) : G.dual.numTiles = G.numTiles := by
  simp [SnakeGraph.numTiles_def]

/-- Bottom-left lattice coordinates `(x, y)` of tile `t` of `G`, starting at `(0, 0)`. -/
def SnakeGraph.tilePos (G : SnakeGraph) (t : Fin G.numTiles) : ℕ × ℕ :=
  ((G.word.take t.val).count Step.R, (G.word.take t.val).count Step.U)

theorem SnakeGraph.tilePos_def (G : SnakeGraph) (t : Fin G.numTiles) :
    G.tilePos t = ((G.word.take t.val).count Step.R, (G.word.take t.val).count Step.U) := by rfl

@[simp] theorem SnakeGraph.tilePos_zero (G : SnakeGraph) : G.tilePos 0 = (0, 0) := by
  rw [SnakeGraph.tilePos_def]; simp

/-- Advancing from tile `i` to tile `i + 1` adds `((G.word[i]).dx, (G.word[i]).dy)`. -/
theorem SnakeGraph.tilePos_succ (G : SnakeGraph) (i : Fin G.word.length) :
    G.tilePos (i.succ.cast G.numTiles_def.symm) =
      ((G.tilePos (i.castSucc.cast G.numTiles_def.symm)).1 + (G.word[i.val]).dx,
       (G.tilePos (i.castSucc.cast G.numTiles_def.symm)).2 + (G.word[i.val]).dy) := by
  have htake : G.word.take (i.val + 1) = G.word.take i.val ++ [G.word[i.val]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem i.isLt]; rfl
  rw [SnakeGraph.tilePos_def, SnakeGraph.tilePos_def]
  simp only [Fin.val_cast, Fin.val_succ, Fin.val_castSucc, htake, List.count_append]
  cases G.word[i.val] with
  | R =>
    rw [List.count_cons_self, List.count_nil,
      List.count_cons_of_ne (by decide : Step.R ≠ Step.U), List.count_nil]
    simp
  | U =>
    rw [List.count_cons_of_ne (by decide : Step.U ≠ Step.R), List.count_nil,
      List.count_cons_self, List.count_nil]
    simp

private lemma count_R_add_count_U : ∀ l : List Step, l.count Step.R + l.count Step.U = l.length
  | [] => rfl
  | Step.R :: rest => by
    rw [List.count_cons_self, List.count_cons_of_ne (by decide : Step.R ≠ Step.U),
      List.length_cons]
    have := count_R_add_count_U rest; omega
  | Step.U :: rest => by
    rw [List.count_cons_of_ne (by decide : Step.U ≠ Step.R), List.count_cons_self,
      List.length_cons]
    have := count_R_add_count_U rest; omega

/-- Manhattan sum of the coordinates of tile `t` equals `t.val`. -/
theorem SnakeGraph.fst_tilePos_add_snd_tilePos (G : SnakeGraph) (t : Fin G.numTiles) :
    (G.tilePos t).1 + (G.tilePos t).2 = t.val := by
  rw [SnakeGraph.tilePos_def, count_R_add_count_U, List.length_take]
  have hlt : t.val < G.word.length + 1 := t.isLt.trans_eq (SnakeGraph.numTiles_def G)
  exact Nat.min_eq_left (Nat.le_of_lt_succ hlt)

/-- Distinct tiles of a snake graph occupy distinct lattice squares. -/
theorem SnakeGraph.tilePos_injective (G : SnakeGraph) : Function.Injective G.tilePos :=
  fun t₁ t₂ h ↦ Fin.ext <| by
    rw [← G.fst_tilePos_add_snd_tilePos t₁, ← G.fst_tilePos_add_snd_tilePos t₂, h]

/-- Bounding grid width of `G` (top-right `x`-coordinate of its last tile). -/
@[expose] def SnakeGraph.width (G : SnakeGraph) : ℕ := G.word.count Step.R + 1

/-- Bounding grid height of `G` (top-right `y`-coordinate of its last tile). -/
@[expose] def SnakeGraph.height (G : SnakeGraph) : ℕ := G.word.count Step.U + 1

theorem SnakeGraph.width_def (G : SnakeGraph) : G.width = G.word.count Step.R + 1 := by rfl
theorem SnakeGraph.height_def (G : SnakeGraph) : G.height = G.word.count Step.U + 1 := by rfl

@[simp] theorem SnakeGraph.tilePos_last (G : SnakeGraph) :
    G.tilePos ((Fin.last G.word.length).cast G.numTiles_def.symm) =
      (G.width - 1, G.height - 1) := by
  rw [SnakeGraph.tilePos_def, SnakeGraph.width_def, SnakeGraph.height_def]
  simp

/-- Snake graph $G(r/s)$ associated to an even-length positive continued fraction `cf`. -/
def EvenCF.snakeGraph (cf : EvenCF) : SnakeGraph := ⟨cf.snakeWord⟩

/-- Snake graph $G(x)$ associated to a rational number $x > 1$. -/
def ratSnakeGraph (x : ℚ) (hx : 1 < x) : SnakeGraph := (EvenCF.ofRat x hx).snakeGraph

theorem ratSnakeGraph_def (x : ℚ) (hx : 1 < x) :
    ratSnakeGraph x hx = (EvenCF.ofRat x hx).snakeGraph := by rfl

@[simp] theorem EvenCF.word_snakeGraph (cf : EvenCF) : cf.snakeGraph.word = cf.snakeWord := by rfl
@[simp] theorem word_ratSnakeGraph {x : ℚ} (hx : 1 < x) :
    (ratSnakeGraph x hx).word = (EvenCF.ofRat x hx).snakeWord := by rfl

@[simp] theorem width_snakeGraph (cf : EvenCF) : cf.snakeGraph.width = cf.oddSum := by
  have := cf.oddSum_pos; simp [EvenCF.snakeGraph, SnakeGraph.width, count_R_snakeWord]; omega

@[simp] theorem height_snakeGraph (cf : EvenCF) : cf.snakeGraph.height = cf.evenSum := by
  have := cf.evenSum_pos; simp [EvenCF.snakeGraph, SnakeGraph.height, count_U_snakeWord]; omega

@[simp] theorem numTiles_snakeGraph (cf : EvenCF) : cf.snakeGraph.numTiles = cf.totalSum - 1 := by
  have := cf.two_le_totalSum; simp [EvenCF.snakeGraph, SnakeGraph.numTiles]; omega

@[simp] theorem width_ratSnakeGraph {x : ℚ} (hx : 1 < x) :
    (ratSnakeGraph x hx).width = (EvenCF.ofRat x hx).oddSum :=
  width_snakeGraph (EvenCF.ofRat x hx)

@[simp] theorem height_ratSnakeGraph {x : ℚ} (hx : 1 < x) :
    (ratSnakeGraph x hx).height = (EvenCF.ofRat x hx).evenSum :=
  height_snakeGraph (EvenCF.ofRat x hx)

@[simp] theorem numTiles_ratSnakeGraph {x : ℚ} (hx : 1 < x) :
    (ratSnakeGraph x hx).numTiles = (EvenCF.ofRat x hx).totalSum - 1 :=
  numTiles_snakeGraph (EvenCF.ofRat x hx)

/-- Predicate specifying that a rectangular lattice path `p` from `(0, 0)` to
`(G.width, G.height)` travels exclusively along boundary edges of tiles of `G`. -/
def SnakeGraph.IsValidGridPath (G : SnakeGraph)
    (p : GridPath (G.width + G.height) G.height) : Prop :=
  ∀ s : Fin (G.width + G.height),
    let xy := p.pos s.castSucc
    match p.steps s with
    | Step.R =>
        ∃ t : Fin G.numTiles, G.tilePos t = xy ∨ (0 < xy.2 ∧ G.tilePos t = (xy.1, xy.2 - 1))
    | Step.U =>
        ∃ t : Fin G.numTiles, G.tilePos t = xy ∨ (0 < xy.1 ∧ G.tilePos t = (xy.1 - 1, xy.2))

theorem SnakeGraph.isValidGridPath_def (G : SnakeGraph)
    (p : GridPath (G.width + G.height) G.height) :
    G.IsValidGridPath p = ∀ s : Fin (G.width + G.height),
      let xy := p.pos s.castSucc
      match p.steps s with
      | Step.R =>
          ∃ t : Fin G.numTiles, G.tilePos t = xy ∨ (0 < xy.2 ∧ G.tilePos t = (xy.1, xy.2 - 1))
      | Step.U =>
          ∃ t : Fin G.numTiles, G.tilePos t = xy ∨ (0 < xy.1 ∧ G.tilePos t = (xy.1 - 1, xy.2)) := by
  rfl

/-- Decidability of `G.IsValidGridPath p`. -/
instance instDecidablePredIsValidGridPath (G : SnakeGraph) : DecidablePred G.IsValidGridPath :=
  fun p ↦ by
    refine decidable_of_iff (∀ s : Fin (G.width + G.height),
      (p.steps s = Step.R → ∃ t : Fin G.numTiles,
        G.tilePos t = p.pos s.castSucc ∨
          (0 < (p.pos s.castSucc).2 ∧
            G.tilePos t = ((p.pos s.castSucc).1, (p.pos s.castSucc).2 - 1))) ∧
      (p.steps s = Step.U → ∃ t : Fin G.numTiles,
        G.tilePos t = p.pos s.castSucc ∨
          (0 < (p.pos s.castSucc).1 ∧
            G.tilePos t = ((p.pos s.castSucc).1 - 1, (p.pos s.castSucc).2)))) ?_
    rw [SnakeGraph.isValidGridPath_def]
    exact forall_congr' fun s ↦ by cases p.steps s <;> simp

/-- A lattice path in $P(G)$ from `(0, 0)` to `(G.width, G.height)` along edges of `G`. -/
@[ext]
structure SnakePath (G : SnakeGraph) where
  /-- Underlying rectangular lattice path from `(0, 0)` to `(G.width, G.height)`. -/
  toGridPath : GridPath (G.width + G.height) G.height
  /-- Every step of `toGridPath` lies on a boundary edge of a tile of `G`. -/
  valid : G.IsValidGridPath toGridPath

instance instDecidableEqSnakePath (G : SnakeGraph) : DecidableEq (SnakePath G) :=
  fun p q ↦ decidable_of_iff (p.toGridPath = q.toGridPath) SnakePath.ext_iff.symm

/-- Finite-type structure on `SnakePath G` as a decidable subtype of `GridPath`. -/
instance instFintypeSnakePath (G : SnakeGraph) : Fintype (SnakePath G) :=
  Fintype.ofEquiv {p : GridPath (G.width + G.height) G.height // G.IsValidGridPath p}
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun p ↦ ⟨p.1, p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Lattice paths $P(r/s) = P(G(r/s))$ for a rational number $x > 1$. -/
abbrev RatSnakePath (x : ℚ) (hx : 1 < x) : Type := SnakePath (ratSnakeGraph x hx)

/-- Finset of tiles of `G` lying geometrically above a snake path `p : SnakePath G`. -/
def SnakePath.tilesAbove {G : SnakeGraph} (p : SnakePath G) : Finset (Fin G.numTiles) :=
  Finset.univ.filter fun t ↦ G.tilePos t ∈ p.toGridPath.boxesAbove

theorem SnakePath.tilesAbove_def {G : SnakeGraph} (p : SnakePath G) :
    p.tilesAbove = Finset.univ.filter fun t ↦ G.tilePos t ∈ p.toGridPath.boxesAbove := by rfl

@[simp] theorem SnakePath.mem_tilesAbove_iff {G : SnakeGraph} {p : SnakePath G}
    {t : Fin G.numTiles} : t ∈ p.tilesAbove ↔ G.tilePos t ∈ p.toGridPath.boxesAbove := by
  simp [SnakePath.tilesAbove_def]

/-! ### Part 2: Column interval geometry and column heights for `SnakeGraph` and `SnakePath` -/

private def wordColMin : List Step → ℕ → ℕ
  | [], _ => 0
  | Step.R :: _, 0 => 0
  | Step.R :: rest, k + 1 => wordColMin rest k
  | Step.U :: _, 0 => 0
  | Step.U :: rest, k + 1 => wordColMin rest (k + 1) + 1

private def wordColMax : List Step → ℕ → ℕ
  | [], _ => 0
  | Step.R :: _, 0 => 0
  | Step.R :: rest, k + 1 => wordColMax rest k
  | Step.U :: rest, x => wordColMax rest x + 1

private lemma wordColMin_zero (w : List Step) : wordColMin w 0 = 0 := by
  cases w with | nil => rfl | cons s _ => cases s <;> rfl

private lemma wordColMin_le_wordColMax :
    ∀ (w : List Step) (x : ℕ), wordColMin w x ≤ wordColMax w x
  | [], _ => le_rfl
  | Step.R :: _, 0 => le_rfl
  | Step.R :: rest, k + 1 => wordColMin_le_wordColMax rest k
  | Step.U :: _, 0 => Nat.zero_le _
  | Step.U :: rest, k + 1 => Nat.succ_le_succ (wordColMin_le_wordColMax rest (k + 1))

private lemma wordColMin_succ :
    ∀ (w : List Step) (x : ℕ), wordColMin w (x + 1) = wordColMax w x
  | [], _ => rfl
  | Step.R :: rest, 0 => wordColMin_zero rest
  | Step.R :: rest, k + 1 => wordColMin_succ rest k
  | Step.U :: rest, x => congrArg Nat.succ (wordColMin_succ rest x)

private lemma wordColMax_last :
    ∀ w : List Step, wordColMax w (w.count Step.R) = w.count Step.U
  | [] => rfl
  | Step.R :: rest => by
    rw [List.count_cons_of_ne (by decide : Step.R ≠ Step.U),
      List.count_cons_self]
    exact wordColMax_last rest
  | Step.U :: rest => by
    rw [List.count_cons_of_ne (by decide : Step.U ≠ Step.R), List.count_cons_self,
      wordColMax, wordColMax_last rest]

private lemma exists_tilePos_eq_iff :
    ∀ (w : List Step) (x y : ℕ),
      (∃ t : Fin (SnakeGraph.mk w).numTiles, (SnakeGraph.mk w).tilePos t = (x, y)) ↔
        x < w.count Step.R + 1 ∧ wordColMin w x ≤ y ∧ y ≤ wordColMax w x
  | [], x, y => by
    constructor
    · rintro ⟨t, ht⟩
      rw [SnakeGraph.tilePos_def, List.take_nil, List.count_nil] at ht
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ht
      exact ⟨Nat.zero_lt_one, le_rfl, le_rfl⟩
    · rintro ⟨hx, _, hy2⟩
      have hx0 : x = 0 := by simp at hx; omega
      have hy0 : y = 0 := by simp [wordColMax] at hy2; omega
      refine ⟨⟨0, by simp [SnakeGraph.numTiles_def]⟩, ?_⟩
      rw [SnakeGraph.tilePos_def]; simp [hx0, hy0]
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
        · exact ⟨⟨0, by simp [SnakeGraph.numTiles_def]⟩,
            by rw [SnakeGraph.tilePos_def]; simp⟩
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
    rw [hsplit, List.count_cons_self]
    cases x with
    | zero =>
      simp only [true_and, Nat.succ_ne_zero, false_and, exists_false, or_false,
        Nat.zero_lt_succ, wordColMin, wordColMax, zero_le]
      exact ⟨fun hy ↦ hy.le, Nat.le_zero.mp⟩
    | succ k =>
      simp only [Nat.succ_ne_zero, false_and, Nat.add_right_cancel_iff, false_or]
      have ih := exists_tilePos_eq_iff rest k y
      simp only [Prod.ext_iff] at ih
      rw [ih]
      exact ⟨fun ⟨hk, h1, h2⟩ ↦ ⟨Nat.succ_lt_succ hk, h1, h2⟩,
        fun ⟨hk, h1, h2⟩ ↦ ⟨Nat.lt_of_succ_lt_succ hk, h1, h2⟩⟩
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
        · exact ⟨⟨0, by simp [SnakeGraph.numTiles_def]⟩,
            by rw [SnakeGraph.tilePos_def]; simp⟩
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
    rw [hsplit, List.count_cons_of_ne (by decide : Step.U ≠ Step.R)]
    cases y with
    | zero =>
      cases x with
      | zero => simp [wordColMin, wordColMax]
      | succ k => simp [wordColMin]
    | succ y' =>
      simp only [Nat.succ_ne_zero, and_false, Nat.add_right_cancel_iff, false_or]
      have ih := exists_tilePos_eq_iff rest x y'
      simp only [Prod.ext_iff] at ih
      rw [ih]
      cases x with
      | zero =>
        have hm0 := wordColMin_zero rest
        exact ⟨fun ⟨hx, _, h2⟩ ↦ ⟨hx, Nat.zero_le _, Nat.succ_le_succ h2⟩,
          fun ⟨hx, _, h2⟩ ↦ ⟨hx, by rw [hm0]; exact Nat.zero_le _, Nat.le_of_succ_le_succ h2⟩⟩
      | succ k =>
        exact ⟨fun ⟨hx, h1, h2⟩ ↦ ⟨hx, Nat.succ_le_succ h1, Nat.succ_le_succ h2⟩,
          fun ⟨hx, h1, h2⟩ ↦ ⟨hx, Nat.le_of_succ_le_succ h1, Nat.le_of_succ_le_succ h2⟩⟩

private def rightFinset {W H : ℕ} (p : GridPath (W + H) H) : Finset (Fin (W + H)) :=
  p.upFinsetᶜ

private lemma mem_rightFinset_iff {W H : ℕ} {p : GridPath (W + H) H} {i : Fin (W + H)} :
    i ∈ rightFinset p ↔ p.steps i = Step.R := by
  rw [rightFinset, Finset.mem_compl, GridPath.mem_upFinset_iff]
  cases p.steps i <;> simp

private lemma card_rightFinset {W H : ℕ} (p : GridPath (W + H) H) :
    (rightFinset p).card = W := by
  rw [rightFinset, Finset.card_compl, Fintype.card_fin, p.card_upFinset, Nat.add_sub_cancel_right]

private def rightStepEmb {W H : ℕ} (p : GridPath (W + H) H) : Fin W ↪o Fin (W + H) :=
  (rightFinset p).orderEmbOfFin (card_rightFinset p)

private lemma steps_rightStepEmb {W H : ℕ} (p : GridPath (W + H) H) (x : Fin W) :
    p.steps (rightStepEmb p x) = Step.R :=
  mem_rightFinset_iff.mp (Finset.orderEmbOfFin_mem (rightFinset p) (card_rightFinset p) x)

private lemma orderEmb_bounds {W H : ℕ} (e : Fin W ↪o Fin (W + H)) (x : Fin W) :
    x.val ≤ (e x).val ∧ (e x).val ≤ x.val + H := by
  have hlow : ∀ k : ℕ, (hk : k < W) → k ≤ (e ⟨k, hk⟩).val := fun k hk ↦ by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hlt : (e ⟨k, Nat.lt_of_succ_lt hk⟩).val < (e ⟨k + 1, hk⟩).val :=
        Fin.lt_def.mp (e.lt_iff_lt.mpr (Fin.lt_def.mpr (Nat.lt_succ_self k)))
      have := ih (Nat.lt_of_succ_lt hk); omega
  have hgap : ∀ d : ℕ, (hd : x.val + d < W) → (e x).val + d ≤ (e ⟨x.val + d, hd⟩).val :=
    fun d hd ↦ by
      induction d with
      | zero => simp
      | succ d ih =>
        have hlt : (e ⟨x.val + d, Nat.lt_of_succ_lt hd⟩).val < (e ⟨x.val + (d + 1), hd⟩).val :=
          Fin.lt_def.mp (e.lt_iff_lt.mpr (Fin.lt_def.mpr (Nat.lt_succ_self _)))
        have := ih (Nat.lt_of_succ_lt hd); omega
  have htop := hgap (W - 1 - x.val) (by have := x.isLt; omega)
  have hlt_top := (e ⟨x.val + (W - 1 - x.val), by have := x.isLt; omega⟩).isLt
  exact ⟨hlow x.val x.isLt, by have := x.isLt; omega⟩

private def colHeight {W H : ℕ} (p : GridPath (W + H) H) (x : Fin W) : ℕ :=
  (rightStepEmb p x).val - x.val

private lemma pos_rightStepEmb {W H : ℕ} (p : GridPath (W + H) H) (x : Fin W) :
    p.pos (rightStepEmb p x).castSucc = (x.val, colHeight p x) := by
  have hfilt : (Finset.univ.filter fun m : Fin (W + H) ↦
      m.val < (rightStepEmb p x).val ∧ p.steps m = Step.R) =
      (Finset.Iio x).image (rightStepEmb p) := by
    ext m; rw [Finset.mem_filter_univ, Finset.mem_image]
    refine ⟨fun ⟨hmlt, hmR⟩ ↦ ?_, fun ⟨r, hr, hm⟩ ↦ ?_⟩
    · have hm_in : m ∈ Finset.univ.image (rightStepEmb p) := by
        rw [rightStepEmb, Finset.image_orderEmbOfFin_univ]; exact mem_rightFinset_iff.mpr hmR
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hm_in
      exact ⟨r, Finset.mem_Iio.mpr ((rightStepEmb p).lt_iff_lt.mp (Fin.lt_def.mpr hmlt)), rfl⟩
    · subst hm
      exact ⟨Fin.lt_def.mp ((rightStepEmb p).lt_iff_lt.mpr (Finset.mem_Iio.mp hr)),
        steps_rightStepEmb p r⟩
  have hfst : (p.pos (rightStepEmb p x).castSucc).1 = x.val := by
    rw [GridPath.pos_def, Fin.val_castSucc]; dsimp only
    rw [hfilt, Finset.card_image_of_injective _ (rightStepEmb p).injective, Fin.card_Iio]
  have hsum := p.fst_pos_add_snd_pos (rightStepEmb p x).castSucc
  have hbnd := (orderEmb_bounds (rightStepEmb p) x).1
  rw [Fin.val_castSucc, hfst] at hsum
  ext; · exact hfst
  · dsimp [colHeight]; omega

private lemma colHeight_le {W H : ℕ} (p : GridPath (W + H) H) (x : Fin W) :
    colHeight p x ≤ H := by
  have hbnd := orderEmb_bounds (rightStepEmb p) x; dsimp [colHeight]; omega

private lemma colHeight_mono {W H : ℕ} (p : GridPath (W + H) H) : Monotone (colHeight p) := by
  intro x₁ x₂ hle
  have h1 := congrArg Prod.snd (pos_rightStepEmb p x₁)
  have h2 := congrArg Prod.snd (pos_rightStepEmb p x₂)
  dsimp only at h1 h2
  rw [← h1, ← h2, GridPath.pos_def, GridPath.pos_def, Fin.val_castSucc, Fin.val_castSucc]
  dsimp only
  refine Finset.card_le_card fun m hm ↦ ?_
  rw [Finset.mem_filter_univ] at hm ⊢
  exact ⟨hm.1.trans_le (Fin.le_def.mp ((rightStepEmb p).le_iff_le.mpr hle)), hm.2⟩

private lemma mem_boxesAbove_iff_colHeight {W H : ℕ} (p : GridPath (W + H) H) (x y : ℕ) :
    (x, y) ∈ p.boxesAbove ↔ ∃ hx : x < W, y < H ∧ colHeight p ⟨x, hx⟩ ≤ y := by
  rw [p.mem_boxesAbove_iff]
  constructor
  · rintro ⟨hyH, i, hiR, hx_eq, hle⟩
    have hi_mem : i ∈ Finset.univ.image (rightStepEmb p) := by
      rw [rightStepEmb, Finset.image_orderEmbOfFin_univ]; exact mem_rightFinset_iff.mpr hiR
    obtain ⟨x', -, rfl⟩ := Finset.mem_image.mp hi_mem
    have hpos := pos_rightStepEmb p x'
    rw [hpos] at hx_eq hle; dsimp only at hx_eq hle; subst hx_eq
    exact ⟨x'.isLt, hyH, hle⟩
  · rintro ⟨hx, hyH, hle⟩
    exact ⟨hyH, rightStepEmb p ⟨x, hx⟩, steps_rightStepEmb p ⟨x, hx⟩,
      congrArg Prod.fst (pos_rightStepEmb p ⟨x, hx⟩),
      (congrArg Prod.snd (pos_rightStepEmb p ⟨x, hx⟩)).trans_le hle⟩

private lemma rightFinset_injective {W H : ℕ} :
    Function.Injective (rightFinset (W := W) (H := H)) := fun p q h ↦ by
  have hup : p.upFinset = q.upFinset := compl_injective h
  ext i; cases hs : p.steps i <;> cases ht : q.steps i
  · rfl
  · exfalso; have := Finset.ext_iff.mp hup i; simp [hs, ht] at this
  · exfalso; have := Finset.ext_iff.mp hup i; simp [hs, ht] at this
  · rfl

private lemma colHeight_injective {W H : ℕ} :
    Function.Injective (colHeight (W := W) (H := H)) := fun p q h ↦ by
  have hemb : rightStepEmb p = rightStepEmb q := by
    ext x
    have hp := (orderEmb_bounds (rightStepEmb p) x).1
    have hq := (orderEmb_bounds (rightStepEmb q) x).1
    have hx := congrFun h x; dsimp [colHeight] at hx; omega
  apply rightFinset_injective
  rw [← Finset.image_orderEmbOfFin_univ (rightFinset p) (card_rightFinset p),
    ← Finset.image_orderEmbOfFin_univ (rightFinset q) (card_rightFinset q)]
  exact congrArg (fun e : Fin W ↪o Fin (W + H) ↦ Finset.univ.image e) hemb

private def gridPathOfColHeight {W H : ℕ} (h : Fin W → ℕ) (hmono : Monotone h)
    (hle : ∀ x, h x ≤ H) : GridPath (W + H) H := by
  let emb : Fin W ↪o Fin (W + H) :=
    OrderEmbedding.ofStrictMono (fun x ↦ ⟨x.val + h x, by have := hle x; omega⟩)
      fun a b hab ↦ Fin.lt_def.mpr (by dsimp only; have := hmono hab.le; omega)
  let Rset : Finset (Fin (W + H)) := Finset.univ.map emb.toEmbedding
  have hUcard : Rsetᶜ.card = H := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_map, Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel_left]
  exact powersetCardEquivGridPath (W + H) H ⟨Rsetᶜ, Set.powersetCard.mem_iff.mpr hUcard⟩

private lemma colHeight_gridPathOfColHeight {W H : ℕ} (h : Fin W → ℕ) (hmono : Monotone h)
    (hle : ∀ x, h x ≤ H) : colHeight (gridPathOfColHeight h hmono hle) = h := by
  let emb : Fin W ↪o Fin (W + H) :=
    OrderEmbedding.ofStrictMono (fun x ↦ ⟨x.val + h x, by have := hle x; omega⟩)
      fun a b hab ↦ Fin.lt_def.mpr (by dsimp only; have := hmono hab.le; omega)
  have hrset : rightFinset (gridPathOfColHeight h hmono hle) = Finset.univ.map emb.toEmbedding := by
    rw [rightFinset, gridPathOfColHeight, upFinset_powersetCardEquivGridPath_apply, compl_compl]
  have hemb : rightStepEmb (gridPathOfColHeight h hmono hle) = emb := by
    apply DFunLike.coe_injective; ext x
    have hu := Finset.orderEmbOfFin_unique (card_rightFinset (gridPathOfColHeight h hmono hle))
      (fun i ↦ hrset ▸ Finset.mem_map_of_mem emb.toEmbedding (Finset.mem_univ i)) emb.strictMono
    exact (congrArg Fin.val (congrFun hu x)).symm
  ext x; dsimp [colHeight]; rw [hemb]; exact Nat.add_sub_cancel_left _ _

private lemma isValidGridPath_iff_colHeight (G : SnakeGraph)
    (p : GridPath (G.width + G.height) G.height) :
    G.IsValidGridPath p ↔
      ∀ x : Fin G.width,
        wordColMin G.word x.val ≤ colHeight p x ∧ colHeight p x ≤ wordColMax G.word x.val + 1 := by
  constructor
  · intro hvalid x
    have hs := hvalid (rightStepEmb p x)
    rw [steps_rightStepEmb, pos_rightStepEmb] at hs; dsimp only at hs
    obtain ⟨t, ht | ⟨hy0, ht⟩⟩ := hs
    · obtain ⟨_, h1, h2⟩ := (exists_tilePos_eq_iff G.word x.val (colHeight p x)).mp ⟨t, ht⟩
      exact ⟨h1, by omega⟩
    · obtain ⟨_, h1, h2⟩ := (exists_tilePos_eq_iff G.word x.val (colHeight p x - 1)).mp ⟨t, ht⟩
      omega
  · intro hbnd s
    cases hs : p.steps s with
    | R =>
      have hs_in : s ∈ Finset.univ.image (rightStepEmb p) := by
        rw [rightStepEmb, Finset.image_orderEmbOfFin_univ]; exact mem_rightFinset_iff.mpr hs
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hs_in
      rw [pos_rightStepEmb]; dsimp only
      obtain ⟨h1, h2⟩ := hbnd x
      have hxW : x.val < G.word.count Step.R + 1 := G.width_def ▸ x.isLt
      by_cases hmax : colHeight p x ≤ wordColMax G.word x.val
      · obtain ⟨t, ht⟩ :=
          (exists_tilePos_eq_iff G.word x.val (colHeight p x)).mpr ⟨hxW, h1, hmax⟩
        exact ⟨t, Or.inl ht⟩
      · have heq : colHeight p x = wordColMax G.word x.val + 1 := by omega
        have hle := wordColMin_le_wordColMax G.word x.val
        obtain ⟨t, ht⟩ := (exists_tilePos_eq_iff G.word x.val (wordColMax G.word x.val)).mpr
          ⟨hxW, hle, le_rfl⟩
        exact ⟨t, Or.inr ⟨by omega, by rw [heq, Nat.add_sub_cancel]; exact ht⟩⟩
    | U =>
      set x := (p.pos s.castSucc).1; set y := (p.pos s.castSucc).2
      have hx_le : x ≤ G.width := by
        have hlast : (p.pos (Fin.last _)).1 = G.width := by simp
        rw [← hlast]; dsimp only [x]; rw [GridPath.pos_def, GridPath.pos_def]; dsimp only
        exact Finset.card_le_card fun m hm ↦ by
          rw [Finset.mem_filter_univ] at hm ⊢; exact ⟨m.isLt, hm.2⟩
      have hy_lt : y < G.height := by
        have hlast : (p.pos (Fin.last _)).2 = G.height := by simp
        rw [← hlast]; dsimp only [y]
        rw [GridPath.pos_def, GridPath.pos_def, Fin.val_castSucc, Fin.val_last]; dsimp only
        refine Finset.card_lt_card ⟨fun m hm ↦ ?_, fun hsub ↦ ?_⟩
        · rw [Finset.mem_filter_univ] at hm ⊢; exact ⟨m.isLt, hm.2⟩
        · exact lt_irrefl s.val (Finset.mem_filter.mp
            (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ s, s.isLt, hs⟩))).2.1
      have h_lt_col : ∀ hx : x < G.width, y < colHeight p ⟨x, hx⟩ := fun hx ↦ by
        let r := rightStepEmb p ⟨x, hx⟩
        have hsr : s < r := by
          by_contra hnot
          have hne : r ≠ s := fun h ↦ by
            have := steps_rightStepEmb p ⟨x, hx⟩; simp [r, h, hs] at this
          have hr_lt : r < s := lt_of_le_of_ne (not_lt.mp hnot) hne
          have hstrict : (p.pos r.castSucc).1 < (p.pos s.castSucc).1 := by
            rw [GridPath.pos_def, GridPath.pos_def, Fin.val_castSucc, Fin.val_castSucc]; dsimp only
            refine Finset.card_lt_card ⟨fun m hm ↦ ?_, fun hsub ↦ ?_⟩
            · rw [Finset.mem_filter_univ] at hm ⊢; exact ⟨hm.1.trans hr_lt, hm.2⟩
            · exact lt_irrefl r.val (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr
                ⟨Finset.mem_univ r, hr_lt, steps_rightStepEmb p ⟨x, hx⟩⟩))).2.1
          rw [pos_rightStepEmb] at hstrict; exact lt_irrefl x hstrict
        have hpos := congrArg Prod.snd (pos_rightStepEmb p ⟨x, hx⟩)
        dsimp only at hpos
        rw [← hpos]; dsimp only [y]
        rw [GridPath.pos_def, GridPath.pos_def, Fin.val_castSucc, Fin.val_castSucc]; dsimp only
        refine Finset.card_lt_card ⟨fun m hm ↦ ?_, fun hsub ↦ ?_⟩
        · rw [Finset.mem_filter_univ] at hm ⊢; exact ⟨hm.1.trans hsr, hm.2⟩
        · exact lt_irrefl s.val (Finset.mem_filter.mp
            (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hsr, hs⟩))).2.1
      have h_ge_prev : ∀ hx0 : 0 < x, colHeight p ⟨x - 1, by omega⟩ ≤ y := fun hx0 ↦ by
        let r := rightStepEmb p ⟨x - 1, by omega⟩
        have hrs : r < s := by
          by_contra hnot
          have hle_pos : (p.pos s.castSucc).1 ≤ (p.pos r.castSucc).1 := by
            rw [GridPath.pos_def, GridPath.pos_def, Fin.val_castSucc, Fin.val_castSucc]; dsimp only
            exact Finset.card_le_card fun m hm ↦ by
              rw [Finset.mem_filter_univ] at hm ⊢
              exact ⟨hm.1.trans_le (Fin.le_def.mp (not_lt.mp hnot)), hm.2⟩
          rw [pos_rightStepEmb] at hle_pos; dsimp only at hle_pos; omega
        have hpos := congrArg Prod.snd (pos_rightStepEmb p ⟨x - 1, by omega⟩)
        dsimp only at hpos
        rw [← hpos]; dsimp only [y]
        rw [GridPath.pos_def, GridPath.pos_def, Fin.val_castSucc, Fin.val_castSucc]; dsimp only
        exact Finset.card_le_card fun m hm ↦ by
          rw [Finset.mem_filter_univ] at hm ⊢; exact ⟨hm.1.trans hrs, hm.2⟩
      change ∃ t : Fin G.numTiles, G.tilePos t = (x, y) ∨ (0 < x ∧ G.tilePos t = (x - 1, y))
      by_cases hx0 : x = 0
      · have hxW : x < G.width := by rw [hx0, SnakeGraph.width_def]; exact Nat.zero_lt_succ _
        have hxR : x < G.word.count Step.R + 1 := G.width_def ▸ hxW
        have hy_col := h_lt_col hxW; have hb := (hbnd ⟨x, hxW⟩).2
        dsimp only at hb
        have hm0 : wordColMin G.word x = 0 := by rw [hx0]; exact wordColMin_zero G.word
        obtain ⟨t, ht⟩ := (exists_tilePos_eq_iff G.word x y).mpr ⟨hxR, by omega, by omega⟩
        exact ⟨t, Or.inl ht⟩
      · have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
        have hprev := h_ge_prev hxpos; have hb_prev := (hbnd ⟨x - 1, by omega⟩).1
        dsimp only at hb_prev
        have hx1R : x - 1 < G.word.count Step.R + 1 := by
          have := SnakeGraph.width_def G; omega
        by_cases hy_prev : y ≤ wordColMax G.word (x - 1)
        · obtain ⟨t, ht⟩ := (exists_tilePos_eq_iff G.word (x - 1) y).mpr
            ⟨hx1R, by omega, hy_prev⟩
          exact ⟨t, Or.inr ⟨hxpos, ht⟩⟩
        · have hxW : x < G.width := by
            by_contra hge
            have hx_eq : x = G.width := by omega
            have hsub : x - 1 = G.word.count Step.R := by rw [hx_eq, SnakeGraph.width_def]; omega
            rw [hsub, wordColMax_last] at hy_prev
            rw [SnakeGraph.height_def] at hy_lt; omega
          have hxR : x < G.word.count Step.R + 1 := G.width_def ▸ hxW
          have hy_col := h_lt_col hxW; have hb := (hbnd ⟨x, hxW⟩).2
          dsimp only at hb
          have hjoin : wordColMin G.word x = wordColMax G.word (x - 1) := by
            rw [← wordColMin_succ G.word (x - 1), Nat.sub_add_cancel hxpos]
          obtain ⟨t, ht⟩ := (exists_tilePos_eq_iff G.word x y).mpr ⟨hxR, by omega, by omega⟩
          exact ⟨t, Or.inl ht⟩

/-- Distinct snake paths have distinct tile sets `tilesAbove`. -/
theorem SnakePath.tilesAbove_injective (G : SnakeGraph) :
    Function.Injective (SnakePath.tilesAbove (G := G)) := fun p q h ↦ by
  apply SnakePath.ext; apply colHeight_injective; ext x
  obtain ⟨hp1, hp2⟩ := (isValidGridPath_iff_colHeight G p.toGridPath).mp p.valid x
  obtain ⟨hq1, hq2⟩ := (isValidGridPath_iff_colHeight G q.toGridPath).mp q.valid x
  by_contra hne
  let y := min (colHeight p.toGridPath x) (colHeight q.toGridPath x)
  have hy_min : wordColMin G.word x.val ≤ y := le_min hp1 hq1
  have hy_max : y ≤ wordColMax G.word x.val := by dsimp [y]; omega
  have hxR : x.val < G.word.count Step.R + 1 := G.width_def ▸ x.isLt
  obtain ⟨t, ht⟩ := (exists_tilePos_eq_iff G.word x.val y).mpr ⟨hxR, hy_min, hy_max⟩
  have hmem := Finset.ext_iff.mp h t
  rw [SnakePath.mem_tilesAbove_iff, SnakePath.mem_tilesAbove_iff, ht,
    mem_boxesAbove_iff_colHeight, mem_boxesAbove_iff_colHeight] at hmem
  simp only [Fin.eta] at hmem
  have hyH : y < G.height := by
    have ht2 : (G.tilePos t).2 < G.height := by
      rw [SnakeGraph.tilePos_def, SnakeGraph.height_def]; dsimp only
      exact Nat.lt_succ_of_le ((List.take_sublist _ _).count_le Step.U)
    rwa [ht] at ht2
  have hp_iff : colHeight p.toGridPath x ≤ y ↔ colHeight q.toGridPath x ≤ y :=
    ⟨fun hp ↦ by obtain ⟨_, _, hq⟩ := hmem.mp ⟨x.isLt, hyH, hp⟩; exact hq,
     fun hq ↦ by obtain ⟨_, _, hp⟩ := hmem.mpr ⟨x.isLt, hyH, hq⟩; exact hp⟩
  dsimp [y] at hp_iff; omega

/-- Partial order on `SnakePath G` ordered by inclusion of `tilesAbove`. -/
instance instPartialOrderSnakePath (G : SnakeGraph) : PartialOrder (SnakePath G) :=
  PartialOrder.lift SnakePath.tilesAbove (SnakePath.tilesAbove_injective G)

theorem SnakePath.le_iff {G : SnakeGraph} {p q : SnakePath G} :
    p ≤ q ↔ p.tilesAbove ⊆ q.tilesAbove := Iff.rfl

/-- Rank $|p|$ of a snake path `p : SnakePath G`, defined as the number of tiles of `G` above `p`.
-/
def SnakePath.rank {G : SnakeGraph} (p : SnakePath G) : ℕ := p.tilesAbove.card

theorem SnakePath.rank_def {G : SnakeGraph} (p : SnakePath G) : p.rank = p.tilesAbove.card := by rfl

/-! ### Part 3: Order isomorphism $P(G) \simeq L(F(G))$, Proposition 2.2.1, and Theorem 2.2.1 -/

private lemma step_eq_of_adj_tiles (G : SnakeGraph) {x y dx dy : ℕ} (_hsum : dx + dy = 1)
    {t₁ t₂ : Fin G.numTiles} (ht₁ : G.tilePos t₁ = (x, y))
    (ht₂ : G.tilePos t₂ = (x + dx, y + dy)) :
    ∃ k : Fin G.word.length, k.val = t₁.val ∧ t₂.val = t₁.val + 1 ∧
      (dx = 1 → G.word[k] = Step.R) ∧ (dy = 1 → G.word[k] = Step.U) := by
  have hv₁ := G.fst_tilePos_add_snd_tilePos t₁
  have hv₂ := G.fst_tilePos_add_snd_tilePos t₂
  rw [ht₁] at hv₁; rw [ht₂] at hv₂; dsimp only at hv₁ hv₂
  have ht₂_eq : t₂.val = t₁.val + 1 := by omega
  have hk_lt : t₁.val < G.word.length := by
    have hlt := t₂.isLt.trans_eq (SnakeGraph.numTiles_def G); omega
  let k : Fin G.word.length := ⟨t₁.val, hk_lt⟩
  have hsucc : G.tilePos (k.succ.cast G.numTiles_def.symm) =
      (x + (G.word[k.val]).dx, y + (G.word[k.val]).dy) := by
    have hcast : k.castSucc.cast G.numTiles_def.symm = t₁ := Fin.ext rfl
    rw [G.tilePos_succ k, hcast, ht₁]
  have hk_succ : k.succ.cast G.numTiles_def.symm = t₂ := Fin.ext (by simp [k, ht₂_eq])
  rw [hk_succ, ht₂] at hsucc
  refine ⟨k, rfl, ht₂_eq, fun hdx ↦ ?_, fun hdy ↦ ?_⟩
  · cases hg : G.word[k.val]
    · rfl
    · simp [hg, hdx] at hsucc
  · cases hg : G.word[k.val]
    · simp [hg, hdy] at hsucc
    · rfl

private def toFenceLowerSet {G : SnakeGraph} (p : SnakePath G) : LowerSet (FenceElem G.word) where
  carrier := {z : FenceElem G.word | (⟨z.val, z.isLt⟩ : Fin G.numTiles) ∈ p.tilesAbove}
  lower' := by
    rw [isLowerSet_fenceElem_iff]; intro k
    have hsucc := G.tilePos_succ k
    set xy := G.tilePos (k.castSucc.cast G.numTiles_def.symm)
    have hk0_lt : k.val < G.numTiles := by rw [SnakeGraph.numTiles_def]; omega
    have hk1_lt : k.val + 1 < G.numTiles := by rw [SnakeGraph.numTiles_def]; omega
    have hk0_eq : (⟨k.val, hk0_lt⟩ : Fin G.numTiles) = k.castSucc.cast G.numTiles_def.symm :=
      Fin.ext rfl
    have hk1_eq : (⟨k.val + 1, hk1_lt⟩ : Fin G.numTiles) = k.succ.cast G.numTiles_def.symm :=
      Fin.ext rfl
    refine ⟨fun hR hk1 ↦ ?_, fun hU hk0 ↦ ?_⟩
    · simp only [Set.mem_ofPred_eq, SnakePath.mem_tilesAbove_iff] at hk1 ⊢
      have hk1' : G.tilePos (k.succ.cast G.numTiles_def.symm) ∈ p.toGridPath.boxesAbove := by
        rwa [← hk1_eq]
      rw [hsucc, show G.word[k.val] = Step.R from hR, Step.dx_R, Step.dy_R, add_zero,
        mem_boxesAbove_iff_colHeight] at hk1'
      obtain ⟨hx1, hyH, hle⟩ := hk1'
      have hx0 : xy.1 < G.width := Nat.lt_of_succ_lt hx1
      have hmono := colHeight_mono p.toGridPath (Fin.le_def.mpr (Nat.le_succ xy.1) :
        (⟨xy.1, hx0⟩ : Fin G.width) ≤ ⟨xy.1 + 1, hx1⟩)
      rw [hk0_eq]
      exact (mem_boxesAbove_iff_colHeight p.toGridPath xy.1 xy.2).mpr ⟨hx0, hyH, hmono.trans hle⟩
    · simp only [Set.mem_ofPred_eq, SnakePath.mem_tilesAbove_iff] at hk0 ⊢
      have hk0' : xy ∈ p.toGridPath.boxesAbove := by
        have hmem := hk0
        change G.tilePos ⟨k.val, hk0_lt⟩ ∈ p.toGridPath.boxesAbove at hmem
        rwa [hk0_eq] at hmem
      obtain ⟨hx0, _, hle⟩ := (mem_boxesAbove_iff_colHeight p.toGridPath xy.1 xy.2).mp hk0'
      have hy1_lt : xy.2 + 1 < G.height := by
        have ht2 : (G.tilePos (k.succ.cast G.numTiles_def.symm)).2 < G.height := by
          rw [SnakeGraph.tilePos_def, SnakeGraph.height_def]; dsimp only
          exact Nat.lt_succ_of_le ((List.take_sublist _ _).count_le Step.U)
        rw [hsucc, show G.word[k.val] = Step.U from hU, Step.dx_U, Step.dy_U] at ht2
        exact ht2
      rw [hk1_eq, hsucc, show G.word[k.val] = Step.U from hU, Step.dx_U, Step.dy_U, add_zero,
        mem_boxesAbove_iff_colHeight]
      exact ⟨hx0, hy1_lt, hle.trans (Nat.le_succ _)⟩

private def fenceTileMem (G : SnakeGraph) (I : LowerSet (FenceElem G.word)) (x y : ℕ) : Prop :=
  ∃ hlt : x + y < G.word.length + 1, (⟨x + y, hlt⟩ : FenceElem G.word) ∈ I

private noncomputable def fenceColHeight (G : SnakeGraph) (I : LowerSet (FenceElem G.word))
    (x : Fin G.width) : ℕ := by
  classical
  exact wordColMin G.word x.val +
    ((Finset.Icc (wordColMin G.word x.val) (wordColMax G.word x.val)).filter
      fun y ↦ ¬ fenceTileMem G I x.val y).card

private lemma fenceTileMem_up_closed (G : SnakeGraph) (I : LowerSet (FenceElem G.word))
    (x : Fin G.width) {y₁ y₂ : ℕ}
    (hm : wordColMin G.word x.val ≤ y₁) (h12 : y₁ ≤ y₂) (hM : y₂ ≤ wordColMax G.word x.val)
    (hmem : fenceTileMem G I x.val y₁) : fenceTileMem G I x.val y₂ := by
  have hxR : x.val < G.word.count Step.R + 1 := G.width_def ▸ x.isLt
  have hstep : ∀ d : ℕ, y₁ + d ≤ y₂ → fenceTileMem G I x.val (y₁ + d) := fun d hd ↦ by
    induction d with
    | zero => simpa using hmem
    | succ d ih =>
      obtain ⟨hlt_d, hd_in⟩ := ih (by omega)
      obtain ⟨t₁, ht₁⟩ := (exists_tilePos_eq_iff G.word x.val (y₁ + d)).mpr
        ⟨hxR, by omega, by omega⟩
      obtain ⟨t₂, ht₂⟩ := (exists_tilePos_eq_iff G.word x.val (y₁ + d + 1)).mpr
        ⟨hxR, by omega, by omega⟩
      obtain ⟨k, _, _, -, hU⟩ := step_eq_of_adj_tiles G (dx := 0) (dy := 1) rfl ht₁
        (by simpa using ht₂)
      have ht₁_val := G.fst_tilePos_add_snd_tilePos t₁
      rw [ht₁] at ht₁_val; dsimp only at ht₁_val
      have hk_val : k.val = x.val + (y₁ + d) := by omega
      have hk_in : (⟨k.val, by omega⟩ : FenceElem G.word) ∈ I :=
        (FenceElem.ext hk_val :
          (⟨k.val, _⟩ : FenceElem G.word) = ⟨x.val + (y₁ + d), hlt_d⟩) ▸ hd_in
      have hk1_in := (isLowerSet_fenceElem_iff.mp I.lower k).2 (hU rfl) hk_in
      have ht₂_lt : x.val + (y₁ + (d + 1)) < G.word.length + 1 := by
        have hlt := t₂.isLt.trans_eq (SnakeGraph.numTiles_def G); omega
      refine ⟨ht₂_lt, ?_⟩
      exact (FenceElem.ext (by dsimp only; omega) :
        (⟨x.val + (y₁ + (d + 1)), ht₂_lt⟩ : FenceElem G.word) = ⟨k.val + 1, _⟩) ▸ hk1_in
  simpa [Nat.add_sub_of_le h12] using hstep (y₂ - y₁) (by omega)

private lemma fenceColHeight_bnd (G : SnakeGraph) (I : LowerSet (FenceElem G.word))
    (x : Fin G.width) :
    wordColMin G.word x.val ≤ fenceColHeight G I x ∧
      fenceColHeight G I x ≤ wordColMax G.word x.val + 1 := by
  classical
  have hsub : ((Finset.Icc (wordColMin G.word x.val) (wordColMax G.word x.val)).filter
      fun y ↦ ¬ fenceTileMem G I x.val y).card ≤
      (Finset.Icc (wordColMin G.word x.val) (wordColMax G.word x.val)).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hle := wordColMin_le_wordColMax G.word x.val
  rw [Nat.card_Icc] at hsub
  dsimp only [fenceColHeight]
  omega

private lemma fenceTileMem_iff_fenceColHeight_le (G : SnakeGraph) (I : LowerSet (FenceElem G.word))
    (x : Fin G.width) {y : ℕ}
    (hm : wordColMin G.word x.val ≤ y) (hM : y ≤ wordColMax G.word x.val) :
    fenceTileMem G I x.val y ↔ fenceColHeight G I x ≤ y := by
  classical
  set S : Finset ℕ := (Finset.Icc (wordColMin G.word x.val) (wordColMax G.word x.val)).filter
    fun z ↦ ¬ fenceTileMem G I x.val z
  dsimp only [fenceColHeight]
  refine ⟨fun hy ↦ ?_, fun hle_y ↦ ?_⟩
  · have hsub : S ⊆ Finset.Ico (wordColMin G.word x.val) y := fun z hz ↦ by
      obtain ⟨hz_icc, hz_not⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz1, hz2⟩ := Finset.mem_Icc.mp hz_icc
      refine Finset.mem_Ico.mpr ⟨hz1, ?_⟩
      by_contra hnot
      exact hz_not (fenceTileMem_up_closed G I x hm (not_lt.mp hnot) hz2 hy)
    have hcard := (Finset.card_le_card hsub).trans_eq (Nat.card_Ico _ _)
    change wordColMin G.word x.val + S.card ≤ y
    omega
  · by_contra hnot
    have hsub : Finset.Icc (wordColMin G.word x.val) y ⊆ S := fun z hz ↦ by
      obtain ⟨hz1, hz2⟩ := Finset.mem_Icc.mp hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hz1, hz2.trans hM⟩,
        fun hz_in ↦ hnot (fenceTileMem_up_closed G I x hz1 hz2 hM hz_in)⟩
    have hcard := (Nat.card_Icc (wordColMin G.word x.val) y).symm.trans_le
      (Finset.card_le_card hsub)
    change wordColMin G.word x.val + S.card ≤ y at hle_y
    omega

private lemma fenceColHeight_mono (G : SnakeGraph) (I : LowerSet (FenceElem G.word)) :
    Monotone (fenceColHeight G I) := by
  have hstep : ∀ (k : ℕ) (hk : k + 1 < G.width),
      fenceColHeight G I ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ fenceColHeight G I ⟨k + 1, hk⟩ :=
    fun k hk ↦ by
      let x₀ : Fin G.width := ⟨k, Nat.lt_of_succ_lt hk⟩
      let x₁ : Fin G.width := ⟨k + 1, hk⟩
      have hx₀R : k < G.word.count Step.R + 1 := G.width_def ▸ x₀.isLt
      have hx₁R : k + 1 < G.word.count Step.R + 1 := G.width_def ▸ x₁.isLt
      have hjoin : wordColMin G.word (k + 1) = wordColMax G.word k := wordColMin_succ G.word k
      have hb₀ := (fenceColHeight_bnd G I x₀).2
      have hb₁ := (fenceColHeight_bnd G I x₁).1
      dsimp only [x₀, x₁] at hb₀ hb₁
      by_contra hgt
      have hx₀_eq : fenceColHeight G I x₀ = wordColMax G.word k + 1 := by dsimp [x₀]; omega
      have hx₁_eq : fenceColHeight G I x₁ = wordColMin G.word (k + 1) := by dsimp [x₁]; omega
      have hm₁ : fenceTileMem G I (k + 1) (wordColMin G.word (k + 1)) :=
        (fenceTileMem_iff_fenceColHeight_le G I x₁ le_rfl
          (wordColMin_le_wordColMax G.word (k + 1))).mpr (by rw [hx₁_eq])
      obtain ⟨t₁, ht₁⟩ := (exists_tilePos_eq_iff G.word k (wordColMax G.word k)).mpr
        ⟨hx₀R, wordColMin_le_wordColMax G.word k, le_rfl⟩
      obtain ⟨t₂, ht₂⟩ := (exists_tilePos_eq_iff G.word (k + 1) (wordColMax G.word k)).mpr
        ⟨hx₁R, hjoin.le, hjoin ▸ wordColMin_le_wordColMax G.word (k + 1)⟩
      obtain ⟨idx, _, -, hR, -⟩ := step_eq_of_adj_tiles G (dx := 1) (dy := 0) rfl ht₁
        (by simpa using ht₂)
      have ht₁_val := G.fst_tilePos_add_snd_tilePos t₁
      rw [ht₁] at ht₁_val; dsimp only at ht₁_val
      obtain ⟨hm₁_lt, hm₁_in⟩ := hm₁
      have hidx1_in : (⟨idx.val + 1, by omega⟩ : FenceElem G.word) ∈ I :=
        (FenceElem.ext (by dsimp only; omega) :
          (⟨idx.val + 1, _⟩ : FenceElem G.word) = ⟨k + 1 + wordColMin G.word (k + 1), hm₁_lt⟩) ▸
          hm₁_in
      have hidx_in := (isLowerSet_fenceElem_iff.mp I.lower idx).1 (hR rfl) hidx1_in
      have hm₀_lt : k + wordColMax G.word k < G.word.length + 1 := by omega
      have hm₀ : fenceTileMem G I k (wordColMax G.word k) :=
        ⟨hm₀_lt, (FenceElem.ext (by dsimp only; omega) :
          (⟨k + wordColMax G.word k, hm₀_lt⟩ : FenceElem G.word) = ⟨idx.val, _⟩) ▸ hidx_in⟩
      have hle_x0 := (fenceTileMem_iff_fenceColHeight_le G I x₀
        (wordColMin_le_wordColMax G.word k) le_rfl).mp hm₀
      omega
  intro a b hab
  have hd : ∀ d : ℕ, (hd : a.val + d < G.width) →
      fenceColHeight G I a ≤ fenceColHeight G I ⟨a.val + d, hd⟩ := fun d hd ↦ by
    induction d with
    | zero => rfl
    | succ d ih => exact (ih (Nat.lt_of_succ_lt hd)).trans (hstep (a.val + d) hd)
  have hres := hd (b.val - a.val) (by have := b.isLt; omega)
  exact (Fin.ext (Nat.add_sub_of_le hab) :
    (⟨a.val + (b.val - a.val), _⟩ : Fin G.width) = b) ▸ hres

private lemma fenceColHeight_le_height (G : SnakeGraph) (I : LowerSet (FenceElem G.word))
    (x : Fin G.width) : fenceColHeight G I x ≤ G.height := by
  have hmax_le : wordColMax G.word x.val ≤ G.word.count Step.U := by
    have hxR : x.val < G.word.count Step.R + 1 := G.width_def ▸ x.isLt
    obtain ⟨t, ht⟩ := (exists_tilePos_eq_iff G.word x.val (wordColMax G.word x.val)).mpr
      ⟨hxR, wordColMin_le_wordColMax G.word x.val, le_rfl⟩
    have ht2 : (G.tilePos t).2 ≤ G.word.count Step.U := by
      rw [SnakeGraph.tilePos_def]; dsimp only
      exact (List.take_sublist _ _).count_le Step.U
    rwa [ht] at ht2
  have := (fenceColHeight_bnd G I x).2
  rw [SnakeGraph.height_def]; omega

private noncomputable def snakePathOfFenceLowerSet (G : SnakeGraph)
    (I : LowerSet (FenceElem G.word)) : SnakePath G :=
  ⟨gridPathOfColHeight (fenceColHeight G I) (fenceColHeight_mono G I)
      (fenceColHeight_le_height G I),
    (isValidGridPath_iff_colHeight G _).mpr fun x ↦ by
      rw [colHeight_gridPathOfColHeight]; exact fenceColHeight_bnd G I x⟩

private lemma toFenceLowerSet_snakePathOfFenceLowerSet (G : SnakeGraph)
    (I : LowerSet (FenceElem G.word)) :
    toFenceLowerSet (snakePathOfFenceLowerSet G I) = I := by
  ext z
  have hz_lt : z.val < G.numTiles := G.numTiles_def ▸ z.isLt
  let t : Fin G.numTiles := ⟨z.val, hz_lt⟩
  set xy := G.tilePos t
  obtain ⟨_, hm, hM⟩ := (exists_tilePos_eq_iff G.word xy.1 xy.2).mp ⟨t, rfl⟩
  have hsum : xy.1 + xy.2 = z.val := G.fst_tilePos_add_snd_tilePos t
  have hyH : xy.2 < G.height := by
    have ht2 : (G.tilePos t).2 < G.height := by
      rw [SnakeGraph.tilePos_def, SnakeGraph.height_def]; dsimp only
      exact Nat.lt_succ_of_le ((List.take_sublist _ _).count_le Step.U)
    exact ht2
  have hxW : xy.1 < G.width := by
    have ht1 : (G.tilePos t).1 < G.width := by
      rw [SnakeGraph.tilePos_def, SnakeGraph.width_def]; dsimp only
      exact Nat.lt_succ_of_le ((List.take_sublist _ _).count_le Step.R)
    exact ht1
  change t ∈ (snakePathOfFenceLowerSet G I).tilesAbove ↔ z ∈ I
  rw [SnakePath.mem_tilesAbove_iff, show G.tilePos t = (xy.1, xy.2) from rfl,
    mem_boxesAbove_iff_colHeight, snakePathOfFenceLowerSet]
  dsimp only
  rw [colHeight_gridPathOfColHeight]
  have hmem_z : fenceTileMem G I xy.1 xy.2 ↔ z ∈ I :=
    ⟨fun ⟨hlt, hz⟩ ↦ by
      have heq : (⟨xy.1 + xy.2, hlt⟩ : FenceElem G.word) = z := FenceElem.ext hsum
      rwa [← heq],
     fun hz ↦ ⟨hsum ▸ z.isLt, by
      have heq : (⟨xy.1 + xy.2, hsum ▸ z.isLt⟩ : FenceElem G.word) = z := FenceElem.ext hsum
      rwa [heq]⟩⟩
  rw [← hmem_z, fenceTileMem_iff_fenceColHeight_le G I ⟨xy.1, hxW⟩ hm hM]
  exact ⟨fun ⟨_, _, hle⟩ ↦ hle, fun hle ↦ ⟨hxW, hyH, hle⟩⟩

/-- Order isomorphism $P(G) \simeq L(F(G))$ sending a snake path `p : SnakePath G` to the lower
order ideal of tiles of `G` lying above `p`. -/
noncomputable def snakePathOrderIsoFence (G : SnakeGraph) :
    SnakePath G ≃o LowerSet (FenceElem G.word) where
  toFun := toFenceLowerSet
  invFun := snakePathOfFenceLowerSet G
  left_inv p := by
    have hinj : Function.Injective (toFenceLowerSet (G := G)) := fun a b h ↦
      SnakePath.tilesAbove_injective G <| Finset.ext fun t ↦
        Set.ext_iff.mp (congrArg SetLike.coe h) ⟨t.val, G.numTiles_def ▸ t.isLt⟩
    exact hinj (toFenceLowerSet_snakePathOfFenceLowerSet G (toFenceLowerSet p))
  right_inv := toFenceLowerSet_snakePathOfFenceLowerSet G
  map_rel_iff' {p q} := by
    rw [SnakePath.le_iff]
    exact ⟨fun h t ht ↦ h (a := (⟨t.val, G.numTiles_def ▸ t.isLt⟩ : FenceElem G.word)) ht,
      fun h z hz ↦ h hz⟩

@[simp] theorem mem_snakePathOrderIsoFence_iff {G : SnakeGraph} (p : SnakePath G)
    (z : FenceElem G.word) :
    z ∈ snakePathOrderIsoFence G p ↔
      (⟨z.val, G.numTiles_def ▸ z.isLt⟩ : Fin G.numTiles) ∈ p.tilesAbove :=
  Iff.rfl

/-- Under `snakePathOrderIsoFence`, the cardinality of the image lower set equals `p.rank`. -/
@[simp] theorem rank_eq_ncard_snakePathOrderIsoFence {G : SnakeGraph} (p : SnakePath G) :
    (snakePathOrderIsoFence G p : Set (FenceElem G.word)).ncard = p.rank := by
  let e : FenceElem G.word ≃ Fin G.numTiles :=
    (FenceElem.equivFin G.word).trans (Fin.castOrderIso G.numTiles_def.symm).toEquiv
  have himg : e '' (snakePathOrderIsoFence G p : Set (FenceElem G.word)) =
      (p.tilesAbove : Set (Fin G.numTiles)) := by
    ext t
    simp only [Set.mem_image, SetLike.mem_coe, mem_snakePathOrderIsoFence_iff]
    refine ⟨fun ⟨z, hz, hzt⟩ ↦ ?_, fun ht ↦ ⟨⟨t.val, G.numTiles_def ▸ t.isLt⟩, ht, ?_⟩⟩
    · have hcast : (⟨z.val, G.numTiles_def ▸ z.isLt⟩ : Fin G.numTiles) = e z :=
        Fin.ext (by simp [e])
      rw [← hzt, ← hcast]; exact hz
    · exact Fin.ext (by simp [e])
  rw [← Set.ncard_image_of_injective _ e.injective, himg, Set.ncard_coe_finset, SnakePath.rank_def]

private lemma sum_fenceElem_congr {w₁ w₂ : List Step} (h : w₁ = w₂) :
    ∑ I : LowerSet (FenceElem w₁), (Polynomial.X : ℤ[X]) ^ (I : Set (FenceElem w₁)).ncard =
      ∑ I : LowerSet (FenceElem w₂), (Polynomial.X : ℤ[X]) ^ (I : Set (FenceElem w₂)).ncard := by
  subst h; rfl

/-- The rank-generating polynomial of `SnakePath cf.snakeGraph` equals `cf.numPoly`. -/
theorem sum_snakePath_rank_eq_numPoly (cf : EvenCF) :
    ∑ p : SnakePath cf.snakeGraph, (Polynomial.X : ℤ[X]) ^ p.rank = cf.numPoly := by
  rw [numPoly_eq_sum_fenceLattice]
  rw [← sum_fenceElem_congr (EvenCF.word_snakeGraph cf)]
  exact Fintype.sum_equiv (snakePathOrderIsoFence cf.snakeGraph).toEquiv _ _ fun p ↦ by simp

/-- Rational-input rank-generating identity $\sum_{p \in P(x)} X^{|p|} = \mathcal{R}_x(X)$ for
$x > 1$. -/
theorem sum_ratSnakePath_rank_eq_qRationalNum {x : ℚ} (hx : 1 < x) :
    ∑ p : RatSnakePath x hx, (Polynomial.X : ℤ[X]) ^ p.rank = qRationalNum x hx := by
  dsimp only [RatSnakePath]
  rw [ratSnakeGraph_def, qRationalNum_def, ← sum_snakePath_rank_eq_numPoly]

/-- Integer-evaluated rank-generating identity $\sum_{p \in P(x)} q^{|p|} = \mathcal{R}(q)$. -/
theorem sum_ratSnakePath_rank_eq_eval_qRationalNum {x : ℚ} (hx : 1 < x) (q : ℤ) :
    ∑ p : RatSnakePath x hx, q ^ p.rank = (qRationalNum x hx).eval q := by
  rw [← sum_ratSnakePath_rank_eq_qRationalNum hx, ← Polynomial.coe_evalRingHom q, map_sum]
  simp

/-- Commutative-ring specialization $\sum_{p \in P(x)} q^{|p|} = \mathcal{R}(q)$ via
`Polynomial.aeval`. -/
theorem sum_ratSnakePath_rank_eq_aeval_qRationalNum {R : Type*} [CommRing R] (q : R) {x : ℚ}
    (hx : 1 < x) :
    ∑ p : RatSnakePath x hx, q ^ p.rank = Polynomial.aeval q (qRationalNum x hx) := by
  rw [← sum_ratSnakePath_rank_eq_qRationalNum hx, map_sum]
  simp

/-- The number of lattice paths on `cf.snakeGraph` equals the reduced numerator of `cf.toRat`. -/
theorem card_snakePath_eq_num (cf : EvenCF) :
    Fintype.card (SnakePath cf.snakeGraph) = cf.toRat.num.natAbs := by
  have heval := congrArg (Polynomial.eval (1 : ℤ)) (sum_snakePath_rank_eq_numPoly cf)
  rw [EvenCF.eval_one_numPoly, ← Polynomial.coe_evalRingHom (1 : ℤ), map_sum] at heval
  simp only [map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X, one_pow, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one] at heval
  have hpos : 0 < cf.toRat.num := Rat.num_pos.mpr (lt_trans zero_lt_one cf.one_lt_toRat)
  have hnat : (cf.toRat.num.natAbs : ℤ) = cf.toRat.num := Int.natAbs_of_nonneg hpos.le
  exact Int.ofNat.inj (heval.trans hnat.symm)

/-- Rational-input path count $|P(x)| = r$ for any reduced rational $x = r/s > 1$. -/
theorem card_ratSnakePath_eq_num {x : ℚ} (hx : 1 < x) :
    Fintype.card (RatSnakePath x hx) = x.num.natAbs := by
  dsimp only [RatSnakePath]
  rw [ratSnakeGraph_def, card_snakePath_eq_num, EvenCF.toRat_ofRat]

/-! ### Part 4: Concrete examples (`qrats.tex` Example 2.2.1, Figure 3, and Figure 5) -/

/-- For $4/1 = [3, 1]$, the snake word is $W(G(4/1)) = RR$. -/
theorem word_ratSnakeGraph_four_ones :
    (ratSnakeGraph (4 / 1) (by norm_num)).word = [Step.R, Step.R] := by
  have hcf : EvenCF.ofRat (4 / 1) (by norm_num) = EvenCF.single 3 1 (by decide) (by decide) := by
    have h : (EvenCF.single 3 1 (by decide) (by decide)).toRat = (4 / 1 : ℚ) := by
      rw [EvenCF.toRat_single]; norm_num
    simpa [h] using (EvenCF.single 3 1 (by decide) (by decide)).ofRat_toRat
  rw [word_ratSnakeGraph, hcf]; simp

/-- The number of lattice paths on $G(4/1)$ is $|P(4/1)| = 4$. -/
theorem card_ratSnakePath_four_ones :
    Fintype.card (RatSnakePath (4 / 1) (by norm_num)) = 4 := by
  rw [card_ratSnakePath_eq_num]; norm_num

/-- For $7/3 = [2, 3]$, the snake word is $W(G(7/3)) = RUU$. -/
theorem word_ratSnakeGraph_seven_thirds :
    (ratSnakeGraph (7 / 3) (by norm_num)).word = [Step.R, Step.U, Step.U] := by
  simp [evenCF_seven_thirds]

/-- The number of lattice paths on $G(7/3)$ is $|P(7/3)| = 7$. -/
theorem card_ratSnakePath_seven_thirds :
    Fintype.card (RatSnakePath (7 / 3) (by norm_num)) = 7 := by
  rw [card_ratSnakePath_eq_num]; norm_num

/-- For $13/8 = [1, 1, 1, 1, 1, 1]$, the snake word is $W(G(13/8)) = URUR$. -/
theorem word_ratSnakeGraph_thirteen_eighths :
    (ratSnakeGraph (13 / 8) (by norm_num)).word = [Step.U, Step.R, Step.U, Step.R] := by
  let cf := EvenCF.cons 1 1 (by decide) (by decide)
    (EvenCF.cons 1 1 (by decide) (by decide) (EvenCF.single 1 1 (by decide) (by decide)))
  have hcf : EvenCF.ofRat (13 / 8) (by norm_num) = cf := by
    have h : cf.toRat = (13 / 8 : ℚ) := by
      simp only [cf, EvenCF.toRat_cons, EvenCF.toRat_single]; norm_num
    simpa [h] using cf.ofRat_toRat
  rw [word_ratSnakeGraph, hcf]; simp [cf]

/-- The number of lattice paths on $G(13/8)$ is $|P(13/8)| = 13$. -/
theorem card_ratSnakePath_thirteen_eighths :
    Fintype.card (RatSnakePath (13 / 8) (by norm_num)) = 13 := by
  rw [card_ratSnakePath_eq_num]; norm_num

/-- For $11/4 = [2, 1, 2, 1]$, the snake word is $W(G(11/4)) = RURR$. -/
theorem word_ratSnakeGraph_eleven_fourths :
    (ratSnakeGraph (11 / 4) (by norm_num)).word = [Step.R, Step.U, Step.R, Step.R] := by
  let cf := EvenCF.cons 2 1 (by decide) (by decide) (EvenCF.single 2 1 (by decide) (by decide))
  have hcf : EvenCF.ofRat (11 / 4) (by norm_num) = cf := by
    have h : cf.toRat = (11 / 4 : ℚ) := by
      simp only [cf, EvenCF.toRat_cons, EvenCF.toRat_single]; norm_num
    simpa [h] using cf.ofRat_toRat
  rw [word_ratSnakeGraph, hcf]; simp [cf]

/-- The number of lattice paths on $G(11/4)$ is $|P(11/4)| = 11$. -/
theorem card_ratSnakePath_eleven_fourths :
    Fintype.card (RatSnakePath (11 / 4) (by norm_num)) = 11 := by
  rw [card_ratSnakePath_eq_num]; norm_num

end Papers.arxiv_2111_07912
