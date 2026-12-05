module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urban Larsson, Richard J. Nowakowski,
   Carlos P. Santos, "Impartial games with entailing moves", arXiv:2101.11699 (v1),
   https://arxiv.org/abs/2101.11699. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Prod
public import Papers.arxiv_2101_11699.ImpartialTheory

/-!
# Nimstring Ruleset, Board Symmetry, and Evaluation Lemmas

Formalization of the general Nimstring grid ruleset, embedding into $\mathbb{Im}^\infty$,
vertical reflection invariance, completed-top-box reduction, and Nimstring mex-evaluation
criteria for Section 1.1 and Section 4 ("Case study: Nimstring") of Urban Larsson, Richard J.
Nowakowski, and Carlos P. Santos, *Impartial games with entailing moves*, arXiv:2101.11699 (v1),
under standard Lean axioms. Concrete Section 1.1 and Section 4 positions are evaluated in
`Papers.«arxiv-2101.11699».NimstringPositions`.

## Main declarations

- `Papers.«arxiv-2101.11699».Nimstring.Board`: finite grid Nimstring board (`rows`, `cols`, and
  drawn horizontal/vertical edges `hEdges`, `vEdges`), with completed-square counting, move
  application `playH`/`playV`, and canonical translation `toAffineForm` into $\mathbb{Im}^\infty$
  using entailing carry-on checks $\{\infty \mid G^{\mathcal{R}}\}$ / $\{G^{\mathcal{L}} \mid
  \overline{\infty}\}$ whenever a move completes a square.
- `Papers.«arxiv-2101.11699».Nimstring.Board.toAffineForm_isAffineImpartial`,
  `Board.not_isLeftCheck_toAffineForm`, `Board.toAffineForm_eq_zeroForm_of_empty`,
  `Board.toAffineForm_eq_mk_of_spec`, and `Board.mem_leftOptions_toAffineForm_iff`: impartiality
  and option characterization for `Board.toAffineForm`.
- `Papers.«arxiv-2101.11699».Nimstring.Board.vflip`, `Board.vflip_toAffineForm`,
  `Board.HasFullTopBox`, `Board.dropTopBox`, and `Board.dropTopBox_toAffineForm`: vertical
  reflection invariance and completed-top-box reduction for `Board.toAffineForm`.
- `Papers.«arxiv-2101.11699».Nimstring.checkPair_posInf_add_nimber_outcome_left_iff`,
  `impartialEquiv_moon_of_check_moon`, `impartialEquiv_moon_of_zero_and_check_zero`,
  `impartialEquiv_zero_of_all_check_zero`, `impartialEquiv_zero_of_all_moon`,
  `impartialEquiv_star_of_check_star`, `impartialEquiv_star_of_quiet_zero_and_moon`, and
  `impartialEquiv_two_of_quiet_zero_one`: structural mex criteria for Nimstring positions.

## Source correspondence

- Section 1.1 ("The ruleset Nimstring") and Section 4 (`sec:nimstring`, Nimstring grid rules
  and carry-on checks) of `arXiv:2101.11699v1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_11699

namespace Nimstring

open AffineForm

/-! ### Finite grid Nimstring boards and canonical embedding into $\mathbb{Im}^\infty$ -/

/-- Finite $r \times c$ grid of $1 \times 1$ unit squares for Nimstring: `hEdges` stores pairs
`(i, j)` ($i \le r$, $j < c$) of horizontal segments, and `vEdges` stores pairs `(i, j)`
($i < r$, $j \le c$) of vertical segments. -/
@[ext]
structure Board (rows cols : ℕ) where
  /-- Drawn horizontal segments `(i, j)` with `i ≤ rows` and `j < cols`. -/
  hEdges : Finset (ℕ × ℕ)
  /-- Drawn vertical segments `(i, j)` with `i < rows` and `j ≤ cols`. -/
  vEdges : Finset (ℕ × ℕ)
  /-- All horizontal edges lie within valid grid coordinates. -/
  h_valid : ∀ p ∈ hEdges, p.1 ≤ rows ∧ p.2 < cols
  /-- All vertical edges lie within valid grid coordinates. -/
  v_valid : ∀ p ∈ vEdges, p.1 < rows ∧ p.2 ≤ cols
  deriving DecidableEq

/-- All valid horizontal edge coordinates `(i, j)` on an `rows × cols` grid. -/
@[expose] def allHEdges (rows cols : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range (rows + 1) ×ˢ Finset.range cols

/-- All valid vertical edge coordinates `(i, j)` on an `rows × cols` grid. -/
@[expose] def allVEdges (rows cols : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range rows ×ˢ Finset.range (cols + 1)

/-- Available horizontal moves (undrawn horizontal segments). -/
@[expose] def Board.availHEdges {rows cols : ℕ} (B : Board rows cols) : Finset (ℕ × ℕ) :=
  allHEdges rows cols \ B.hEdges

/-- Available vertical moves (undrawn vertical segments). -/
@[expose] def Board.availVEdges {rows cols : ℕ} (B : Board rows cols) : Finset (ℕ × ℕ) :=
  allVEdges rows cols \ B.vEdges

/-- Number of remaining undrawn edges on the board (strictly decreases on every legal move). -/
@[expose] def Board.remEdges {rows cols : ℕ} (B : Board rows cols) : ℕ :=
  B.availHEdges.card + B.availVEdges.card

/-- Whether the $1 \times 1$ cell `(i, j)` ($i < \mathrm{rows}$, $j < \mathrm{cols}$) is
completed (has all four bounding edges drawn). -/
@[expose] def Board.isBoxCompleted {rows cols : ℕ} (B : Board rows cols) (i j : ℕ) : Bool :=
  (i, j) ∈ B.hEdges && (i + 1, j) ∈ B.hEdges &&
    (i, j) ∈ B.vEdges && (i, j + 1) ∈ B.vEdges

/-- Number of completed $1 \times 1$ squares on `B`. -/
@[expose] def Board.completedBoxes {rows cols : ℕ} (B : Board rows cols) : ℕ :=
  ((Finset.range rows ×ˢ Finset.range cols).filter fun p => B.isBoxCompleted p.1 p.2).card

/-- Play horizontal segment `e` on `B`. -/
@[expose] def Board.playH {rows cols : ℕ} (B : Board rows cols) (e : ℕ × ℕ)
    (he : e ∈ allHEdges rows cols) : Board rows cols where
  hEdges := insert e B.hEdges
  vEdges := B.vEdges
  h_valid p hp := by
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp he).1),
        Finset.mem_range.mp (Finset.mem_product.mp he).2⟩
    · exact B.h_valid p hp'
  v_valid := B.v_valid

/-- Play vertical segment `e` on `B`. -/
@[expose] def Board.playV {rows cols : ℕ} (B : Board rows cols) (e : ℕ × ℕ)
    (he : e ∈ allVEdges rows cols) : Board rows cols where
  hEdges := B.hEdges
  vEdges := insert e B.vEdges
  h_valid := B.h_valid
  v_valid p hp := by
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact ⟨Finset.mem_range.mp (Finset.mem_product.mp he).1,
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp he).2)⟩
    · exact B.v_valid p hp'

private lemma remEdges_playH_lt {rows cols : ℕ} (B : Board rows cols) {e : ℕ × ℕ}
    (he : e ∈ B.availHEdges) :
    (B.playH e (Finset.mem_sdiff.mp he).1).remEdges < B.remEdges := by
  have he_all := (Finset.mem_sdiff.mp he).1
  have hsub : (B.playH e he_all).availHEdges ⊂ B.availHEdges := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨e, he, fun hm => (Finset.mem_sdiff.mp hm).2 (Finset.mem_insert_self e B.hEdges)⟩
    · intro x hx
      rw [Board.availHEdges, Finset.mem_sdiff] at hx ⊢
      exact ⟨hx.1, fun hm => hx.2 (by dsimp [Board.playH]; exact Finset.mem_insert_of_mem hm)⟩
  have hcard : (B.playH e he_all).availHEdges.card < B.availHEdges.card :=
    Finset.card_lt_card hsub
  have hv : (B.playH e he_all).availVEdges = B.availVEdges := rfl
  simp only [Board.remEdges, hv]; omega

private lemma remEdges_playV_lt {rows cols : ℕ} (B : Board rows cols) {e : ℕ × ℕ}
    (he : e ∈ B.availVEdges) :
    (B.playV e (Finset.mem_sdiff.mp he).1).remEdges < B.remEdges := by
  have he_all := (Finset.mem_sdiff.mp he).1
  have hsub : (B.playV e he_all).availVEdges ⊂ B.availVEdges := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨e, he, fun hm => (Finset.mem_sdiff.mp hm).2 (Finset.mem_insert_self e B.vEdges)⟩
    · intro x hx
      rw [Board.availVEdges, Finset.mem_sdiff] at hx ⊢
      exact ⟨hx.1, fun hm => hx.2 (by dsimp [Board.playV]; exact Finset.mem_insert_of_mem hm)⟩
  have hcard : (B.playV e he_all).availVEdges.card < B.availVEdges.card :=
    Finset.card_lt_card hsub
  have hh : (B.playV e he_all).availHEdges = B.availHEdges := rfl
  simp only [Board.remEdges, hh]; omega

/-- Whether moving to `B'` from `B` completes at least one new $1 \times 1$ square (triggering
an entailing carry-on move in Nimstring). -/
@[expose] def isCarryOn {rows cols : ℕ} (B B' : Board rows cols) : Bool :=
  B.completedBoxes < B'.completedBoxes

/-- Left entailing move option in Nimstring: if `carryOn` is true (completing a $1 \times 1$
square), Left must play again on `G'`, encoded by $\{\infty \mid G'\}$; otherwise returns `G'`. -/
@[expose] def nimstringMoveLeft (carryOn : Bool) (G' : AffineForm) : AffineForm :=
  if carryOn then mkPair posInf G' else G'

/-- Right entailing move option (symmetric conjugate of `nimstringMoveLeft`): $\{G' \mid
\overline{\infty}\}$ when `carryOn` is true, and `G'` otherwise. -/
@[expose] def nimstringMoveRight (carryOn : Bool) (G' : AffineForm) : AffineForm :=
  if carryOn then mkPair G' negInf else G'

@[simp] theorem nimstringMoveLeft_false (G' : AffineForm) :
    nimstringMoveLeft false G' = G' := rfl

@[simp] theorem nimstringMoveLeft_true (G' : AffineForm) :
    nimstringMoveLeft true G' = mkPair posInf G' := rfl

@[simp] theorem nimstringMoveRight_false (G' : AffineForm) :
    nimstringMoveRight false G' = G' := rfl

@[simp] theorem nimstringMoveRight_true (G' : AffineForm) :
    nimstringMoveRight true G' = mkPair G' negInf := rfl

private lemma isFiniteForm_nimstringMoveLeft (c : Bool) {G : AffineForm} (hG : G.IsFiniteForm) :
    (nimstringMoveLeft c G).IsFiniteForm := by
  cases c <;> simp [hG]

private lemma isFiniteForm_nimstringMoveRight (c : Bool) {G : AffineForm} (hG : G.IsFiniteForm) :
    (nimstringMoveRight c G).IsFiniteForm := by
  cases c <;> simp [hG]

private lemma conj_nimstringMoveLeft (c : Bool) {G : AffineForm} (hGsym : G.IsSymmetric) :
    conj (nimstringMoveLeft c G) = nimstringMoveRight c G := by
  cases c
  · simpa using hGsym.conj_eq
  · simp [conj_mkPair, conj_posInf, hGsym.conj_eq]

private def toAffineFormAux {rows cols : ℕ} (B : Board rows cols) :
    { G : AffineForm // G.IsFiniteForm } :=
  let hMoves := B.availHEdges.attach.image fun ⟨e, he⟩ =>
    let B' := B.playH e (Finset.mem_sdiff.mp he).1
    have : B'.remEdges < B.remEdges := remEdges_playH_lt B he
    (isCarryOn B B', (toAffineFormAux B').1)
  let vMoves := B.availVEdges.attach.image fun ⟨e, he⟩ =>
    let B' := B.playV e (Finset.mem_sdiff.mp he).1
    have : B'.remEdges < B.remEdges := remEdges_playV_lt B he
    (isCarryOn B B', (toAffineFormAux B').1)
  let allMoves := hMoves ∪ vMoves
  if hne : allMoves.Nonempty then
    let L := allMoves.image fun m => nimstringMoveLeft m.1 m.2
    let R := allMoves.image fun m => nimstringMoveRight m.1 m.2
    ⟨mk L R (hne.image _) (hne.image _), isFiniteForm_mk _ _ _ _⟩
  else ⟨zeroForm, isFiniteForm_zeroForm⟩
termination_by B.remEdges

/-- Canonical embedding of a Nimstring board into $\mathbb{Im}^\infty$ (`AffineForm`):
if no undrawn edge remains, returns $0 = \{\overline{\infty} \mid \infty\}$; otherwise each
legal move `(i, j)` to `B'` yields $G_{B'}$ if no square is completed, and the carry-on checks
$\{\infty \mid G_{B'}\}$ (for Left) and $\{G_{B'} \mid \overline{\infty}\}$ (for Right) if
moving to `B'` completes at least one $1 \times 1$ square. -/
def Board.toAffineForm {rows cols : ℕ} (B : Board rows cols) : AffineForm :=
  (toAffineFormAux B).1

theorem Board.toAffineForm_isFiniteForm {rows cols : ℕ} (B : Board rows cols) :
    B.toAffineForm.IsFiniteForm :=
  (toAffineFormAux B).2

theorem Board.toAffineForm_isAffineImpartial {rows cols : ℕ} (B : Board rows cols) :
    B.toAffineForm.IsAffineImpartial := by
  induction hn : B.remEdges using Nat.strong_induction_on generalizing B with
  | ind n ih =>
    let hMoves := B.availHEdges.attach.image fun ⟨e, he⟩ =>
      let B' := B.playH e (Finset.mem_sdiff.mp he).1
      have : B'.remEdges < B.remEdges := remEdges_playH_lt B he
      (isCarryOn B B', (toAffineFormAux B').1)
    let vMoves := B.availVEdges.attach.image fun ⟨e, he⟩ =>
      let B' := B.playV e (Finset.mem_sdiff.mp he).1
      have : B'.remEdges < B.remEdges := remEdges_playV_lt B he
      (isCarryOn B B', (toAffineFormAux B').1)
    let allMoves := hMoves ∪ vMoves
    have hm_imp : ∀ m ∈ allMoves, m.2.IsAffineImpartial := by
      intro m hm
      simp only [allMoves, hMoves, vMoves, Finset.mem_union, Finset.mem_image, Finset.mem_attach,
        true_and, Subtype.exists] at hm
      rcases hm with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
      · exact ih _ (hn ▸ remEdges_playH_lt B he) _ rfl
      · exact ih _ (hn ▸ remEdges_playV_lt B he) _ rfl
    change (toAffineFormAux B).1.IsAffineImpartial
    rw [toAffineFormAux]
    dsimp only
    split_ifs with hne
    · set L : Finset AffineForm := allMoves.image fun m => nimstringMoveLeft m.1 m.2
      set R : Finset AffineForm := allMoves.image fun m => nimstringMoveRight m.1 m.2
      have hsym : (AffineForm.mk L R (hne.image _) (hne.image _)).IsSymmetric := by
        refine ⟨isFiniteForm_mk _ _ _ _, ?_⟩
        rw [leftOptions_mk, rightOptions_mk, Finset.image_image]
        ext z; simp only [R, Finset.mem_image, Function.comp_apply]
        constructor
        · rintro ⟨m, hm, rfl⟩
          exact ⟨m, hm, conj_nimstringMoveLeft m.1 (hm_imp m hm).isSymmetric⟩
        · rintro ⟨m, hm, rfl⟩
          exact ⟨m, hm, (conj_nimstringMoveLeft m.1 (hm_imp m hm).isSymmetric).symm⟩
      refine ⟨hsym, fun F hF hFq => ?_⟩
      have hF' : F.Follower (AffineForm.mk L R (hne.image _) (hne.image _)) := hF
      rw [follower_mk_iff] at hF'
      rcases hF' with rfl | ⟨y, hy, hFy⟩ | ⟨y, hy, hFy⟩
      · exact hsym
      · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hy
        have himp := hm_imp m hm
        cases hc : m.1
        · simp only [nimstringMoveLeft, hc, Bool.false_eq_true, ↓reduceIte] at hFy
          exact himp.2 F hFy hFq
        · simp only [nimstringMoveLeft, hc, ↓reduceIte, mkPair_def, follower_mk_iff,
            Finset.mem_singleton] at hFy
          rcases hFy with rfl | ⟨_, rfl, hFu⟩ | ⟨_, rfl, hFu⟩
          · exact absurd (by simp [isLeftCheck_def]) hFq.1.2
          · rw [follower_posInf_iff] at hFu; exact absurd hFu hFq.1.1
          · exact himp.2 F hFu hFq
      · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hy
        have himp := hm_imp m hm
        cases hc : m.1
        · simp only [nimstringMoveRight, hc, Bool.false_eq_true, ↓reduceIte] at hFy
          exact himp.2 F hFy hFq
        · simp only [nimstringMoveRight, hc, ↓reduceIte, mkPair_def, follower_mk_iff,
            Finset.mem_singleton] at hFy
          rcases hFy with rfl | ⟨_, rfl, hFu⟩ | ⟨_, rfl, hFu⟩
          · exact absurd (by simp [isRightCheck_def]) hFq.2.2
          · exact himp.2 F hFu hFq
          · rw [follower_negInf_iff] at hFu; exact absurd hFu hFq.2.1
    · exact isAffineImpartial_zeroForm

/-! ### General `Board` evaluation, symmetry, and Nimstring mex helpers -/

/-- When a Nimstring board has no available horizontal or vertical edges, `B.toAffineForm` is
`zeroForm`. -/
theorem Board.toAffineForm_eq_zeroForm_of_empty {rows cols : ℕ} (B : Board rows cols)
    (hh : B.availHEdges = ∅) (hv : B.availVEdges = ∅) :
    B.toAffineForm = zeroForm := by
  change (toAffineFormAux B).1 = zeroForm
  rw [toAffineFormAux]
  dsimp only
  have hne : ¬ (Finset.image (fun x : {x // x ∈ B.availHEdges} =>
      let B' := B.playH x.1 (Finset.mem_sdiff.mp x.2).1
      (isCarryOn B B', (toAffineFormAux B').1)) B.availHEdges.attach ∪
      Finset.image (fun x : {x // x ∈ B.availVEdges} =>
      let B' := B.playV x.1 (Finset.mem_sdiff.mp x.2).1
      (isCarryOn B B', (toAffineFormAux B').1)) B.availVEdges.attach).Nonempty := by
    simp [hh, hv]
  rw [dite_eq_right_iff.mpr fun h => (hne h).elim]

/-- Unfold `B.toAffineForm` via any explicit finite set `S` matching all available horizontal
and vertical move outcomes `(carryOn, B'.toAffineForm)`. -/
theorem Board.toAffineForm_eq_mk_of_spec {rows cols : ℕ} (B : Board rows cols)
    (S : Finset (Bool × AffineForm)) (hne : S.Nonempty)
    (hS : ∀ m, m ∈ S ↔
      (∃ (e : ℕ × ℕ) (he : e ∈ allHEdges rows cols), e ∈ B.availHEdges ∧
        m = (isCarryOn B (B.playH e he), (B.playH e he).toAffineForm)) ∨
      (∃ (e : ℕ × ℕ) (he : e ∈ allVEdges rows cols), e ∈ B.availVEdges ∧
        m = (isCarryOn B (B.playV e he), (B.playV e he).toAffineForm))) :
    B.toAffineForm =
      AffineForm.mk (S.image fun m => nimstringMoveLeft m.1 m.2)
         (S.image fun m => nimstringMoveRight m.1 m.2)
         (hne.image _) (hne.image _) := by
  change (toAffineFormAux B).1 = _
  rw [toAffineFormAux]
  dsimp only
  have hall : (Finset.image (fun x : {x // x ∈ B.availHEdges} =>
      let B' := B.playH x.1 (Finset.mem_sdiff.mp x.2).1
      (isCarryOn B B', (toAffineFormAux B').1)) B.availHEdges.attach ∪
      Finset.image (fun x : {x // x ∈ B.availVEdges} =>
      let B' := B.playV x.1 (Finset.mem_sdiff.mp x.2).1
      (isCarryOn B B', (toAffineFormAux B').1)) B.availVEdges.attach) = S := by
    ext m
    rw [hS m, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    simp only [Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
      · exact .inl ⟨e, (Finset.mem_sdiff.mp he).1, he, rfl⟩
      · exact .inr ⟨e, (Finset.mem_sdiff.mp he).1, he, rfl⟩
    · rintro (⟨e, _, he, rfl⟩ | ⟨e, _, he, rfl⟩)
      · exact .inl ⟨e, he, rfl⟩
      · exact .inr ⟨e, he, rfl⟩
  split_ifs with hne'
  · change AffineForm.mk _ _ _ _ = AffineForm.mk _ _ _ _
    rw [mk_eq_mk]
    exact ⟨congrArg (fun T : Finset (Bool × AffineForm) =>
        T.image fun m => nimstringMoveLeft m.1 m.2) hall,
      congrArg (fun T : Finset (Bool × AffineForm) =>
        T.image fun m => nimstringMoveRight m.1 m.2) hall⟩
  · exact absurd (hall ▸ hne) hne'

private def boardMoveOutcomes {rows cols : ℕ} (B : Board rows cols) :
    Finset (Bool × AffineForm) :=
  (B.availHEdges.attach.image fun ⟨e, he⟩ =>
    let B' := B.playH e (Finset.mem_sdiff.mp he).1
    (isCarryOn B B', B'.toAffineForm)) ∪
  (B.availVEdges.attach.image fun ⟨e, he⟩ =>
    let B' := B.playV e (Finset.mem_sdiff.mp he).1
    (isCarryOn B B', B'.toAffineForm))

private lemma boardMoveOutcomes_nonempty {rows cols : ℕ} {B : Board rows cols}
    (hne : B.availHEdges.Nonempty ∨ B.availVEdges.Nonempty) :
    (boardMoveOutcomes B).Nonempty := by
  rcases hne with ⟨e, he⟩ | ⟨e, he⟩
  · exact ⟨_, Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨e, he⟩))⟩
  · exact ⟨_, Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨e, he⟩))⟩

private lemma mem_boardMoveOutcomes_iff {rows cols : ℕ} (B : Board rows cols)
    (m : Bool × AffineForm) :
    m ∈ boardMoveOutcomes B ↔
      (∃ (e : ℕ × ℕ) (he : e ∈ allHEdges rows cols), e ∈ B.availHEdges ∧
        m = (isCarryOn B (B.playH e he), (B.playH e he).toAffineForm)) ∨
      (∃ (e : ℕ × ℕ) (he : e ∈ allVEdges rows cols), e ∈ B.availVEdges ∧
        m = (isCarryOn B (B.playV e he), (B.playV e he).toAffineForm)) := by
  simp only [boardMoveOutcomes, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
    Subtype.exists]
  exact ⟨fun h => h.elim
    (fun ⟨e, he, hm⟩ => .inl ⟨e, (Finset.mem_sdiff.mp he).1, he, hm.symm⟩)
    (fun ⟨e, he, hm⟩ => .inr ⟨e, (Finset.mem_sdiff.mp he).1, he, hm.symm⟩),
    fun h => h.elim
    (fun ⟨e, _, he, hm⟩ => .inl ⟨e, he, hm.symm⟩)
    (fun ⟨e, _, he, hm⟩ => .inr ⟨e, he, hm.symm⟩)⟩

private lemma toAffineForm_eq_mk_boardMoveOutcomes {rows cols : ℕ} (B : Board rows cols)
    (hne : B.availHEdges.Nonempty ∨ B.availVEdges.Nonempty) :
    B.toAffineForm =
      AffineForm.mk ((boardMoveOutcomes B).image fun m => nimstringMoveLeft m.1 m.2)
         ((boardMoveOutcomes B).image fun m => nimstringMoveRight m.1 m.2)
         ((boardMoveOutcomes_nonempty hne).image _)
         ((boardMoveOutcomes_nonempty hne).image _) :=
  Board.toAffineForm_eq_mk_of_spec B (boardMoveOutcomes B) (boardMoveOutcomes_nonempty hne)
    (mem_boardMoveOutcomes_iff B)

/-- Vertical reflection of a finite Nimstring board (`i ↦ rows - i` on horizontal edges and
`i ↦ rows - 1 - i` on vertical edges). -/
@[expose] def Board.vflip {rows cols : ℕ} (B : Board rows cols) : Board rows cols where
  hEdges := B.hEdges.image fun p => (rows - p.1, p.2)
  vEdges := B.vEdges.image fun p => (rows - 1 - p.1, p.2)
  h_valid p hp := by
    rw [Finset.mem_image] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    have hv := B.h_valid q hq
    exact ⟨Nat.sub_le _ _, hv.2⟩
  v_valid p hp := by
    rw [Finset.mem_image] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    have hv := B.v_valid q hq
    exact ⟨by omega, hv.2⟩

private lemma vflip_availHEdges {rows cols : ℕ} (B : Board rows cols) :
    B.vflip.availHEdges = B.availHEdges.image fun p => (rows - p.1, p.2) := by
  ext e
  simp only [Board.availHEdges, Board.vflip, allHEdges, Finset.mem_sdiff, Finset.mem_product,
    Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨⟨he1, he2⟩, hnot⟩
    refine ⟨(rows - e.1, e.2), ⟨⟨by omega, he2⟩, fun hm =>
      hnot ⟨(rows - e.1, e.2), hm, Prod.ext (by dsimp; omega) rfl⟩⟩,
      Prod.ext (by dsimp; omega) rfl⟩
  · rintro ⟨p, ⟨⟨hp1, hp2⟩, hpnot⟩, rfl⟩
    refine ⟨⟨by omega, hp2⟩, ?_⟩
    rintro ⟨q, hq, hqp⟩
    have hqv := B.h_valid q hq
    have hq1 : rows - q.1 = rows - p.1 := (Prod.mk.inj hqp).1
    have hq2 : q.2 = p.2 := (Prod.mk.inj hqp).2
    have : q = p := Prod.ext (by omega) hq2
    subst this; exact hpnot hq

private lemma vflip_availVEdges {rows cols : ℕ} (B : Board rows cols) :
    B.vflip.availVEdges = B.availVEdges.image fun p => (rows - 1 - p.1, p.2) := by
  ext e
  simp only [Board.availVEdges, Board.vflip, allVEdges, Finset.mem_sdiff, Finset.mem_product,
    Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨⟨he1, he2⟩, hnot⟩
    refine ⟨(rows - 1 - e.1, e.2), ⟨⟨by omega, he2⟩, fun hm =>
      hnot ⟨(rows - 1 - e.1, e.2), hm, Prod.ext (by dsimp; omega) rfl⟩⟩,
      Prod.ext (by dsimp; omega) rfl⟩
  · rintro ⟨p, ⟨⟨hp1, hp2⟩, hpnot⟩, rfl⟩
    refine ⟨⟨by omega, hp2⟩, ?_⟩
    rintro ⟨q, hq, hqp⟩
    have hqv := B.v_valid q hq
    have hq1 : rows - 1 - q.1 = rows - 1 - p.1 := (Prod.mk.inj hqp).1
    have hq2 : q.2 = p.2 := (Prod.mk.inj hqp).2
    have : q = p := Prod.ext (by omega) hq2
    subst this; exact hpnot hq

private lemma vflip_remEdges {rows cols : ℕ} (B : Board rows cols) :
    B.vflip.remEdges = B.remEdges := by
  rw [Board.remEdges, Board.remEdges, vflip_availHEdges, vflip_availVEdges]
  have hH : (B.availHEdges.image fun p => (rows - p.1, p.2)).card = B.availHEdges.card := by
    refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
    simp only [Finset.mem_coe, Board.availHEdges, allHEdges, Finset.mem_sdiff,
      Finset.mem_product, Finset.mem_range] at ha hb
    have ha1 : a.1 < rows + 1 := ha.1.1
    have hb1 : b.1 < rows + 1 := hb.1.1
    have h1 := congrArg Prod.fst hab; dsimp at h1
    have h2 := congrArg Prod.snd hab; dsimp at h2
    exact Prod.ext (by omega) h2
  have hV : (B.availVEdges.image fun p => (rows - 1 - p.1, p.2)).card = B.availVEdges.card := by
    refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
    simp only [Finset.mem_coe, Board.availVEdges, allVEdges, Finset.mem_sdiff,
      Finset.mem_product, Finset.mem_range] at ha hb
    have ha1 : a.1 < rows := ha.1.1
    have hb1 : b.1 < rows := hb.1.1
    have h1 := congrArg Prod.fst hab; dsimp at h1
    have h2 := congrArg Prod.snd hab; dsimp at h2
    exact Prod.ext (by omega) h2
  rw [hH, hV]

private lemma vflip_isBoxCompleted {rows cols : ℕ} (B : Board rows cols)
    {i j : ℕ} (hi : i < rows) :
    B.vflip.isBoxCompleted (rows - 1 - i) j = B.isBoxCompleted i j := by
  have hmemH : ∀ x, (x, j) ∈ B.vflip.hEdges ↔ x ≤ rows ∧ (rows - x, j) ∈ B.hEdges := fun x => by
    simp only [Board.vflip, Finset.mem_image]
    constructor
    · rintro ⟨q, hq, hqe⟩
      have hv := B.h_valid q hq
      have hq1 : rows - q.1 = x := (Prod.mk.inj hqe).1
      have hq2 : q.2 = j := (Prod.mk.inj hqe).2
      have hqr : q = (rows - x, j) := Prod.ext (by omega) hq2
      rw [← hqr]; exact ⟨by omega, hq⟩
    · rintro ⟨hx, hm⟩
      refine ⟨(rows - x, j), hm, Prod.ext ?_ rfl⟩
      dsimp; omega
  have hmemV : ∀ x y, (x, y) ∈ B.vflip.vEdges ↔ x < rows ∧ (rows - 1 - x, y) ∈ B.vEdges :=
    fun x y => by
    simp only [Board.vflip, Finset.mem_image]
    constructor
    · rintro ⟨q, hq, hqe⟩
      have hv := B.v_valid q hq
      have hq1 : rows - 1 - q.1 = x := (Prod.mk.inj hqe).1
      have hq2 : q.2 = y := (Prod.mk.inj hqe).2
      have hqr : q = (rows - 1 - x, y) := Prod.ext (by omega) hq2
      rw [← hqr]; exact ⟨by omega, hq⟩
    · rintro ⟨hx, hm⟩
      refine ⟨(rows - 1 - x, y), hm, Prod.ext ?_ rfl⟩
      dsimp; omega
  have hrow1 : rows - (rows - 1 - i) = i + 1 := by omega
  have hrow2 : rows - (rows - 1 - i + 1) = i := by omega
  have hrow3 : rows - 1 - (rows - 1 - i) = i := by omega
  apply Bool.eq_iff_iff.mpr
  simp only [Board.isBoxCompleted, Bool.and_eq_true, decide_eq_true_eq, hmemH, hmemV]
  rw [hrow1, hrow2, hrow3]
  have ha : rows - 1 - i ≤ rows := by omega
  have hb : rows - 1 - i + 1 ≤ rows := by omega
  have hc : rows - 1 - i < rows := by omega
  tauto

private lemma vflip_completedBoxes {rows cols : ℕ} (B : Board rows cols) :
    B.vflip.completedBoxes = B.completedBoxes := by
  rw [Board.completedBoxes, Board.completedBoxes]
  refine Finset.card_bij (fun p _ => (rows - 1 - p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    refine ⟨⟨by omega, hp.1.2⟩, ?_⟩
    have hv := vflip_isBoxCompleted B (j := p.2) (show rows - 1 - p.1 < rows by omega)
    have hsub : rows - 1 - (rows - 1 - p.1) = p.1 := by omega
    rw [hsub] at hv; exact hv ▸ hp.2
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ha hb
    have h1 := congrArg Prod.fst hab; dsimp at h1
    have h2 := congrArg Prod.snd hab; dsimp at h2
    exact Prod.ext (by omega) h2
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hb
    refine ⟨(rows - 1 - b.1, b.2), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr hb.1.2⟩,
        ?_⟩, ?_⟩
    · dsimp only
      rw [vflip_isBoxCompleted B hb.1.1]
      exact hb.2
    · exact Prod.ext (by dsimp; omega) rfl

private lemma vflip_playH {rows cols : ℕ} (B : Board rows cols) (e : ℕ × ℕ)
    (he : e ∈ allHEdges rows cols) (he' : (rows - e.1, e.2) ∈ allHEdges rows cols) :
    (B.playH e he).vflip = B.vflip.playH (rows - e.1, e.2) he' := by
  cases B; simp [Board.vflip, Board.playH, Finset.image_insert]

private lemma vflip_playV {rows cols : ℕ} (B : Board rows cols) (e : ℕ × ℕ)
    (he : e ∈ allVEdges rows cols) (he' : (rows - 1 - e.1, e.2) ∈ allVEdges rows cols) :
    (B.playV e he).vflip = B.vflip.playV (rows - 1 - e.1, e.2) he' := by
  cases B; simp [Board.vflip, Board.playV, Finset.image_insert]

/-- Vertical reflection preserves `Board.toAffineForm` identically. -/
theorem Board.vflip_toAffineForm {rows cols : ℕ} (B : Board rows cols) :
    B.vflip.toAffineForm = B.toAffineForm := by
  induction hn : B.remEdges using Nat.strong_induction_on generalizing B with
  | ind n ih =>
    by_cases hne : B.availHEdges.Nonempty ∨ B.availVEdges.Nonempty
    · have hB := toAffineForm_eq_mk_boardMoveOutcomes B hne
      have hBf : B.vflip.toAffineForm =
          AffineForm.mk ((boardMoveOutcomes B).image fun m => nimstringMoveLeft m.1 m.2)
             ((boardMoveOutcomes B).image fun m => nimstringMoveRight m.1 m.2)
             ((boardMoveOutcomes_nonempty hne).image _)
             ((boardMoveOutcomes_nonempty hne).image _) := by
        refine Board.toAffineForm_eq_mk_of_spec B.vflip (boardMoveOutcomes B)
          (boardMoveOutcomes_nonempty hne) fun m => ?_
        rw [mem_boardMoveOutcomes_iff]
        constructor
        · rintro (⟨e, he_all, he, hm⟩ | ⟨e, he_all, he, hm⟩)
          · have he' := Finset.mem_product.mp he_all
            have hinv : (rows - e.1, e.2) ∈ allHEdges rows cols :=
              Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by
                have := Finset.mem_range.mp he'.1; omega), he'.2⟩
            refine .inl ⟨(rows - e.1, e.2), hinv, ?_, ?_⟩
            · rw [vflip_availHEdges, Finset.mem_image]
              refine ⟨e, he, rfl⟩
            · have hc : isCarryOn B.vflip (B.vflip.playH (rows - e.1, e.2) hinv) =
                  isCarryOn B (B.playH e he_all) := by
                simp only [isCarryOn, ← vflip_playH B e he_all hinv, vflip_completedBoxes]
              have hto := ih _ (hn ▸ remEdges_playH_lt B he) (B.playH e he_all) rfl
              rw [vflip_playH B e he_all hinv] at hto
              rw [hm, hc, hto]
          · have he' := Finset.mem_product.mp he_all
            have hinv : (rows - 1 - e.1, e.2) ∈ allVEdges rows cols :=
              Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by
                have := Finset.mem_range.mp he'.1; omega), he'.2⟩
            refine .inr ⟨(rows - 1 - e.1, e.2), hinv, ?_, ?_⟩
            · rw [vflip_availVEdges, Finset.mem_image]
              refine ⟨e, he, rfl⟩
            · have hc : isCarryOn B.vflip (B.vflip.playV (rows - 1 - e.1, e.2) hinv) =
                  isCarryOn B (B.playV e he_all) := by
                simp only [isCarryOn, ← vflip_playV B e he_all hinv, vflip_completedBoxes]
              have hto := ih _ (hn ▸ remEdges_playV_lt B he) (B.playV e he_all) rfl
              rw [vflip_playV B e he_all hinv] at hto
              rw [hm, hc, hto]
        · rintro (⟨e', he'_all, he', hm⟩ | ⟨e', he'_all, he', hm⟩)
          · rw [vflip_availHEdges, Finset.mem_image] at he'
            obtain ⟨e, he, rfl⟩ := he'
            have he_all := (Finset.mem_sdiff.mp he).1
            have hc : isCarryOn B.vflip (B.vflip.playH (rows - e.1, e.2) he'_all) =
                isCarryOn B (B.playH e he_all) := by
              simp only [isCarryOn, ← vflip_playH B e he_all he'_all, vflip_completedBoxes]
            have hto := ih _ (hn ▸ remEdges_playH_lt B he) (B.playH e he_all) rfl
            rw [vflip_playH B e he_all he'_all] at hto
            exact .inl ⟨e, he_all, he, by rw [hm, hc, hto]⟩
          · rw [vflip_availVEdges, Finset.mem_image] at he'
            obtain ⟨e, he, rfl⟩ := he'
            have he_all := (Finset.mem_sdiff.mp he).1
            have hc : isCarryOn B.vflip (B.vflip.playV (rows - 1 - e.1, e.2) he'_all) =
                isCarryOn B (B.playV e he_all) := by
              simp only [isCarryOn, ← vflip_playV B e he_all he'_all, vflip_completedBoxes]
            have hto := ih _ (hn ▸ remEdges_playV_lt B he) (B.playV e he_all) rfl
            rw [vflip_playV B e he_all he'_all] at hto
            exact .inr ⟨e, he_all, he, by rw [hm, hc, hto]⟩
      exact hBf.trans hB.symm
    · rw [not_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty] at hne
      rw [Board.toAffineForm_eq_zeroForm_of_empty B hne.1 hne.2,
        Board.toAffineForm_eq_zeroForm_of_empty B.vflip
          (by rw [vflip_availHEdges, hne.1, Finset.image_empty])
          (by rw [vflip_availVEdges, hne.2, Finset.image_empty])]

/-- Whether the top $1 \times 1$ box of a `(r + 1) × 1` board has all four bounding edges
drawn. -/
@[expose] def Board.HasFullTopBox {r : ℕ} (B : Board (r + 1) 1) : Prop :=
  (0, 0) ∈ B.hEdges ∧ (1, 0) ∈ B.hEdges ∧ (0, 0) ∈ B.vEdges ∧ (0, 1) ∈ B.vEdges

instance {r : ℕ} (B : Board (r + 1) 1) : Decidable B.HasFullTopBox :=
  inferInstanceAs (Decidable ((0, 0) ∈ B.hEdges ∧ (1, 0) ∈ B.hEdges ∧
    (0, 0) ∈ B.vEdges ∧ (0, 1) ∈ B.vEdges))

/-- Remove the completed top $1 \times 1$ box from a `(r + 1) × 1` board, shifting rows down
by `1`. -/
@[expose] def Board.dropTopBox {r : ℕ} (B : Board (r + 1) 1) : Board r 1 where
  hEdges := (B.hEdges.filter fun p => 1 ≤ p.1).image fun p => (p.1 - 1, p.2)
  vEdges := (B.vEdges.filter fun p => 1 ≤ p.1).image fun p => (p.1 - 1, p.2)
  h_valid p hp := by
    rw [Finset.mem_image] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    rw [Finset.mem_filter] at hq
    have hv := B.h_valid q hq.1
    exact ⟨by omega, hv.2⟩
  v_valid p hp := by
    rw [Finset.mem_image] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    rw [Finset.mem_filter] at hq
    have hv := B.v_valid q hq.1
    exact ⟨by omega, hv.2⟩

private lemma dropTopBox_availHEdges {r : ℕ} {B : Board (r + 1) 1} (hfull : B.HasFullTopBox) :
    B.dropTopBox.availHEdges = B.availHEdges.image fun p => (p.1 - 1, p.2) := by
  ext e
  simp only [Board.availHEdges, Board.dropTopBox, allHEdges, Finset.mem_sdiff, Finset.mem_product,
    Finset.mem_range, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨he1, he2⟩, hnot⟩
    refine ⟨(e.1 + 1, e.2), ⟨⟨by omega, he2⟩, fun hm => hnot ⟨(e.1 + 1, e.2),
      ⟨hm, by omega⟩, by ext <;> simp⟩⟩, by ext <;> simp⟩
  · rintro ⟨p, ⟨⟨hp1, hp2⟩, hpnot⟩, rfl⟩
    have hp20 : p.2 = 0 := by omega
    have hp0 : p ≠ (0, 0) := fun h => hpnot (h ▸ hfull.1)
    have hp1' : p ≠ (1, 0) := fun h => hpnot (h ▸ hfull.2.1)
    have hp_ge : 2 ≤ p.1 := by
      rcases p with ⟨p1, p2⟩; dsimp at hp20; subst hp20
      have h0 : p1 ≠ 0 := fun h => hp0 (by rw [h])
      have h1 : p1 ≠ 1 := fun h => hp1' (by rw [h])
      omega
    refine ⟨⟨by omega, hp2⟩, ?_⟩
    rintro ⟨q, ⟨hq, hq_ge⟩, hqp⟩
    have hq1 : q.1 - 1 = p.1 - 1 := (Prod.mk.inj hqp).1
    have hq2 : q.2 = p.2 := (Prod.mk.inj hqp).2
    have : q = p := Prod.ext (by omega) hq2
    subst this; exact hpnot hq

private lemma dropTopBox_availVEdges {r : ℕ} {B : Board (r + 1) 1} (hfull : B.HasFullTopBox) :
    B.dropTopBox.availVEdges = B.availVEdges.image fun p => (p.1 - 1, p.2) := by
  ext e
  simp only [Board.availVEdges, Board.dropTopBox, allVEdges, Finset.mem_sdiff, Finset.mem_product,
    Finset.mem_range, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨he1, he2⟩, hnot⟩
    refine ⟨(e.1 + 1, e.2), ⟨⟨by omega, he2⟩, fun hm => hnot ⟨(e.1 + 1, e.2),
      ⟨hm, by omega⟩, by ext <;> simp⟩⟩, by ext <;> simp⟩
  · rintro ⟨p, ⟨⟨hp1, hp2⟩, hpnot⟩, rfl⟩
    have hp00 : p ≠ (0, 0) := fun h => hpnot (h ▸ hfull.2.2.1)
    have hp01 : p ≠ (0, 1) := fun h => hpnot (h ▸ hfull.2.2.2)
    have hp_ge : 1 ≤ p.1 := by
      rcases p with ⟨p1, p2⟩; dsimp at hp2
      have h0 : p1 ≠ 0 := fun h => by
        subst h
        rcases (by omega : p2 = 0 ∨ p2 = 1) with rfl | rfl
        · exact hp00 rfl
        · exact hp01 rfl
      omega
    refine ⟨⟨by omega, hp2⟩, ?_⟩
    rintro ⟨q, ⟨hq, hq1⟩, hqp⟩
    have hqeq1 : q.1 - 1 = p.1 - 1 := (Prod.mk.inj hqp).1
    have hqeq2 : q.2 = p.2 := (Prod.mk.inj hqp).2
    have : q = p := Prod.ext (by omega) hqeq2
    subst this; exact hpnot hq

private lemma dropTopBox_isBoxCompleted {r : ℕ} {B : Board (r + 1) 1} {i : ℕ} :
    B.dropTopBox.isBoxCompleted i 0 = B.isBoxCompleted (i + 1) 0 := by
  have hmemH : ∀ x, (x, 0) ∈ B.dropTopBox.hEdges ↔ (x + 1, 0) ∈ B.hEdges := fun x => by
    simp only [Board.dropTopBox, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨q, ⟨hq, hq1⟩, hqe⟩
      have h1 : q.1 - 1 = x := (Prod.mk.inj hqe).1
      have h2 : q.2 = 0 := (Prod.mk.inj hqe).2
      have : q = (x + 1, 0) := Prod.ext (by omega) h2
      rwa [← this]
    · intro hm; exact ⟨(x + 1, 0), ⟨hm, by omega⟩, by ext <;> simp⟩
  have hmemV : ∀ y, (i, y) ∈ B.dropTopBox.vEdges ↔ (i + 1, y) ∈ B.vEdges := fun y => by
    simp only [Board.dropTopBox, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨q, ⟨hq, hq1⟩, hqe⟩
      have h1 : q.1 - 1 = i := (Prod.mk.inj hqe).1
      have h2 : q.2 = y := (Prod.mk.inj hqe).2
      have : q = (i + 1, y) := Prod.ext (by omega) h2
      rwa [← this]
    · intro hm; exact ⟨(i + 1, y), ⟨hm, by omega⟩, by ext <;> simp⟩
  simp only [Board.isBoxCompleted, hmemH, hmemV]

private lemma dropTopBox_completedBoxes {r : ℕ} {B : Board (r + 1) 1} (hfull : B.HasFullTopBox) :
    B.completedBoxes = B.dropTopBox.completedBoxes + 1 := by
  rw [Board.completedBoxes, Board.completedBoxes]
  have heq : (Finset.range (r + 1) ×ˢ Finset.range 1).filter (fun p => B.isBoxCompleted p.1 p.2) =
      insert (0, 0) (((Finset.range r ×ˢ Finset.range 1).filter
        fun p => B.dropTopBox.isBoxCompleted p.1 p.2).image fun p => (p.1 + 1, p.2)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range]
    constructor
    · rintro ⟨⟨hi, hj⟩, hc⟩
      have hj0 : j = 0 := by omega
      subst hj0
      cases i with
      | zero => exact .inl rfl
      | succ k =>
        exact .inr ⟨(k, 0), ⟨⟨by omega, by omega⟩,
          by rwa [dropTopBox_isBoxCompleted]⟩, rfl⟩
    · rintro (h | ⟨⟨k, j'⟩, ⟨⟨hk, hj'⟩, hc⟩, he⟩)
      · cases h; exact ⟨⟨by omega, by omega⟩,
          by simp [Board.isBoxCompleted, hfull.1, hfull.2.1, hfull.2.2.1, hfull.2.2.2]⟩
      · cases he; have hj0 : j' = 0 := by omega
        subst hj0
        exact ⟨⟨by omega, by omega⟩, by rwa [← dropTopBox_isBoxCompleted]⟩
  have hnotin : (0, 0) ∉ ((Finset.range r ×ˢ Finset.range 1).filter
      fun p => B.dropTopBox.isBoxCompleted p.1 p.2).image fun p => (p.1 + 1, p.2) := by
    simp
  rw [heq, Finset.card_insert_of_notMem hnotin, Finset.card_image_of_injective]
  intro a b hab
  have h1 := congrArg Prod.fst hab; dsimp at h1
  have h2 := congrArg Prod.snd hab; dsimp at h2
  exact Prod.ext (by omega) h2

private lemma dropTopBox_playH {r : ℕ} {B : Board (r + 1) 1} {e : ℕ × ℕ} (he1 : 1 ≤ e.1)
    (he : e ∈ allHEdges (r + 1) 1) (he' : (e.1 - 1, e.2) ∈ allHEdges r 1) :
    (B.playH e he).dropTopBox = B.dropTopBox.playH (e.1 - 1, e.2) he' := by
  ext p
  · simp only [Board.dropTopBox, Board.playH, Finset.mem_image, Finset.mem_filter,
      Finset.mem_insert]
    constructor
    · rintro ⟨q, ⟨rfl | hq, hq1⟩, rfl⟩
      · left; rfl
      · right; exact ⟨q, ⟨hq, hq1⟩, rfl⟩
    · rintro (rfl | ⟨q, ⟨hq, hq1⟩, rfl⟩)
      · exact ⟨e, ⟨.inl rfl, he1⟩, rfl⟩
      · exact ⟨q, ⟨.inr hq, hq1⟩, rfl⟩
  · rfl

private lemma dropTopBox_playV {r : ℕ} {B : Board (r + 1) 1} {e : ℕ × ℕ} (he1 : 1 ≤ e.1)
    (he : e ∈ allVEdges (r + 1) 1) (he' : (e.1 - 1, e.2) ∈ allVEdges r 1) :
    (B.playV e he).dropTopBox = B.dropTopBox.playV (e.1 - 1, e.2) he' := by
  ext p
  · rfl
  · simp only [Board.dropTopBox, Board.playV, Finset.mem_image, Finset.mem_filter,
      Finset.mem_insert]
    constructor
    · rintro ⟨q, ⟨rfl | hq, hq1⟩, rfl⟩
      · left; rfl
      · right; exact ⟨q, ⟨hq, hq1⟩, rfl⟩
    · rintro (rfl | ⟨q, ⟨hq, hq1⟩, rfl⟩)
      · exact ⟨e, ⟨.inl rfl, he1⟩, rfl⟩
      · exact ⟨q, ⟨.inr hq, hq1⟩, rfl⟩

/-- Dropping a completed top $1 \times 1$ box from a `(r + 1) × 1` board preserves
`Board.toAffineForm` identically. -/
theorem Board.dropTopBox_toAffineForm {r : ℕ} (B : Board (r + 1) 1) (hfull : B.HasFullTopBox) :
    B.dropTopBox.toAffineForm = B.toAffineForm := by
  induction hn : B.remEdges using Nat.strong_induction_on generalizing B with
  | ind n ih =>
    have hfull_playH : ∀ e he, (B.playH e he).HasFullTopBox := fun _ _ =>
      ⟨Finset.mem_insert_of_mem hfull.1, Finset.mem_insert_of_mem hfull.2.1,
        hfull.2.2.1, hfull.2.2.2⟩
    have hfull_playV : ∀ e he, (B.playV e he).HasFullTopBox := fun _ _ =>
      ⟨hfull.1, hfull.2.1, Finset.mem_insert_of_mem hfull.2.2.1,
        Finset.mem_insert_of_mem hfull.2.2.2⟩
    by_cases hne : B.availHEdges.Nonempty ∨ B.availVEdges.Nonempty
    · have hB := toAffineForm_eq_mk_boardMoveOutcomes B hne
      have hBd : B.dropTopBox.toAffineForm =
          AffineForm.mk ((boardMoveOutcomes B).image fun m => nimstringMoveLeft m.1 m.2)
             ((boardMoveOutcomes B).image fun m => nimstringMoveRight m.1 m.2)
             ((boardMoveOutcomes_nonempty hne).image _)
             ((boardMoveOutcomes_nonempty hne).image _) := by
        refine Board.toAffineForm_eq_mk_of_spec B.dropTopBox (boardMoveOutcomes B)
          (boardMoveOutcomes_nonempty hne) fun m => ?_
        rw [mem_boardMoveOutcomes_iff]
        constructor
        · rintro (⟨e, he_all, he, hm⟩ | ⟨e, he_all, he, hm⟩)
          · have he_not := (Finset.mem_sdiff.mp he).2
            have he' := Finset.mem_product.mp he_all
            have hlt1 : e.1 ≤ r + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp he'.1)
            have hlt2 : e.2 < 1 := Finset.mem_range.mp he'.2
            have he20 : e.2 = 0 := by omega
            have he0 : e ≠ (0, 0) := fun h => he_not (h ▸ hfull.1)
            have he1 : e ≠ (1, 0) := fun h => he_not (h ▸ hfull.2.1)
            have he_ge : 2 ≤ e.1 := by
              rcases e with ⟨e1, e2⟩; dsimp at he20; subst he20
              have h0 : e1 ≠ 0 := fun h => he0 (by rw [h])
              have h1 : e1 ≠ 1 := fun h => he1 (by rw [h])
              omega
            have hinv : (e.1 - 1, e.2) ∈ allHEdges r 1 :=
              Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), he'.2⟩
            refine .inl ⟨(e.1 - 1, e.2), hinv, ?_, ?_⟩
            · rw [dropTopBox_availHEdges hfull, Finset.mem_image]; exact ⟨e, he, rfl⟩
            · have hc : isCarryOn B.dropTopBox (B.dropTopBox.playH (e.1 - 1, e.2) hinv) =
                  isCarryOn B (B.playH e he_all) := by
                simp only [isCarryOn, ← dropTopBox_playH (by omega) he_all hinv,
                  dropTopBox_completedBoxes hfull,
                  dropTopBox_completedBoxes (hfull_playH e he_all), Nat.add_lt_add_iff_right]
              have hto := ih _ (hn ▸ remEdges_playH_lt B he) (B.playH e he_all)
                (hfull_playH e he_all) rfl
              rw [dropTopBox_playH (by omega) he_all hinv] at hto
              rw [hm, hc, hto]
          · have he_not := (Finset.mem_sdiff.mp he).2
            have he' := Finset.mem_product.mp he_all
            have hlt1 : e.1 < r + 1 := Finset.mem_range.mp he'.1
            have hlt2 : e.2 ≤ 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp he'.2)
            have he00 : e ≠ (0, 0) := fun h => he_not (h ▸ hfull.2.2.1)
            have he01 : e ≠ (0, 1) := fun h => he_not (h ▸ hfull.2.2.2)
            have he_ge : 1 ≤ e.1 := by
              rcases e with ⟨e1, e2⟩; dsimp at hlt2
              have h0 : e1 ≠ 0 := fun h => by
                subst h
                rcases (by omega : e2 = 0 ∨ e2 = 1) with rfl | rfl
                · exact he00 rfl
                · exact he01 rfl
              omega
            have hinv : (e.1 - 1, e.2) ∈ allVEdges r 1 :=
              Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), he'.2⟩
            refine .inr ⟨(e.1 - 1, e.2), hinv, ?_, ?_⟩
            · rw [dropTopBox_availVEdges hfull, Finset.mem_image]; exact ⟨e, he, rfl⟩
            · have hc : isCarryOn B.dropTopBox (B.dropTopBox.playV (e.1 - 1, e.2) hinv) =
                  isCarryOn B (B.playV e he_all) := by
                simp only [isCarryOn, ← dropTopBox_playV he_ge he_all hinv,
                  dropTopBox_completedBoxes hfull,
                  dropTopBox_completedBoxes (hfull_playV e he_all), Nat.add_lt_add_iff_right]
              have hto := ih _ (hn ▸ remEdges_playV_lt B he) (B.playV e he_all)
                (hfull_playV e he_all) rfl
              rw [dropTopBox_playV he_ge he_all hinv] at hto
              rw [hm, hc, hto]
        · rintro (⟨e', he'_all, he', hm⟩ | ⟨e', he'_all, he', hm⟩)
          · rw [dropTopBox_availHEdges hfull, Finset.mem_image] at he'
            obtain ⟨e, he, rfl⟩ := he'
            have he_all := (Finset.mem_sdiff.mp he).1
            have he_not := (Finset.mem_sdiff.mp he).2
            have he' := Finset.mem_product.mp he_all
            have hlt2 : e.2 < 1 := Finset.mem_range.mp he'.2
            have he0 : e ≠ (0, 0) := fun h => he_not (h ▸ hfull.1)
            have he_ge : 1 ≤ e.1 := by
              rcases e with ⟨e1, e2⟩; dsimp at hlt2
              have he20 : e2 = 0 := by omega
              subst he20
              have h0 : e1 ≠ 0 := fun h => he0 (by rw [h])
              omega
            have hc : isCarryOn B.dropTopBox (B.dropTopBox.playH (e.1 - 1, e.2) he'_all) =
                isCarryOn B (B.playH e he_all) := by
              simp only [isCarryOn, ← dropTopBox_playH he_ge he_all he'_all,
                dropTopBox_completedBoxes hfull,
                dropTopBox_completedBoxes (hfull_playH e he_all), Nat.add_lt_add_iff_right]
            have hto := ih _ (hn ▸ remEdges_playH_lt B he) (B.playH e he_all)
              (hfull_playH e he_all) rfl
            rw [dropTopBox_playH he_ge he_all he'_all] at hto
            exact .inl ⟨e, he_all, he, by rw [hm, hc, hto]⟩
          · rw [dropTopBox_availVEdges hfull, Finset.mem_image] at he'
            obtain ⟨e, he, rfl⟩ := he'
            have he_all := (Finset.mem_sdiff.mp he).1
            have he_not := (Finset.mem_sdiff.mp he).2
            have he' := Finset.mem_product.mp he_all
            have hlt2 : e.2 ≤ 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp he'.2)
            have he00 : e ≠ (0, 0) := fun h => he_not (h ▸ hfull.2.2.1)
            have he01 : e ≠ (0, 1) := fun h => he_not (h ▸ hfull.2.2.2)
            have he_ge : 1 ≤ e.1 := by
              rcases e with ⟨e1, e2⟩; dsimp at hlt2
              have h0 : e1 ≠ 0 := fun h => by
                subst h
                rcases (by omega : e2 = 0 ∨ e2 = 1) with rfl | rfl
                · exact he00 rfl
                · exact he01 rfl
              omega
            have hc : isCarryOn B.dropTopBox (B.dropTopBox.playV (e.1 - 1, e.2) he'_all) =
                isCarryOn B (B.playV e he_all) := by
              simp only [isCarryOn, ← dropTopBox_playV he_ge he_all he'_all,
                dropTopBox_completedBoxes hfull,
                dropTopBox_completedBoxes (hfull_playV e he_all), Nat.add_lt_add_iff_right]
            have hto := ih _ (hn ▸ remEdges_playV_lt B he) (B.playV e he_all)
              (hfull_playV e he_all) rfl
            rw [dropTopBox_playV he_ge he_all he'_all] at hto
            exact .inr ⟨e, he_all, he, by rw [hm, hc, hto]⟩
      exact hBd.trans hB.symm
    · rw [not_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty] at hne
      rw [Board.toAffineForm_eq_zeroForm_of_empty B hne.1 hne.2,
        Board.toAffineForm_eq_zeroForm_of_empty B.dropTopBox
          (by rw [dropTopBox_availHEdges hfull, hne.1, Finset.image_empty])
          (by rw [dropTopBox_availVEdges hfull, hne.2, Finset.image_empty])]

/-- Outcome criterion for a single-option Left-check $\{\infty \mid y\}$ added to a nimber $*k$
when $y \in \mathbb{Im}^\infty$: $(\{\infty \mid y\} + *k) \in \mathscr{L}$ iff
$(y + *k) \neq \mathscr{P}$. -/
theorem checkPair_posInf_add_nimber_outcome_left_iff {y : AffineForm} (hy : y.IsAffineImpartial)
    (k : ℕ) : (mkPair posInf y + nimber k).outcome = .left ↔
      (y + nimber k).outcome ≠ .previous := by
  have hL : (mkPair posInf y).IsFiniteForm := isFiniteForm_mkPair posInf y
  have hN : (nimber k).IsFiniteForm := isFiniteForm_nimber k
  have hlf : (mkPair posInf y + nimber k).leftWinsFirst = true :=
    (leftWinsFirst_eq_true_iff_of_isFiniteForm (hL.add hN)).mpr ⟨posInf + nimber k, by
      rw [leftOptions_add_of_isFiniteForm hL hN, leftOptions_mkPair]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _)),
      by rw [posInf_add ((isFiniteForm_def _).mp hN).2]; simp⟩
  have hls_iff : (mkPair posInf y + nimber k).leftWinsSecond = true ↔
      (y + nimber k).leftWinsFirst = true := by
    rw [leftWinsSecond_eq_true_iff_of_isFiniteForm (hL.add hN)]
    constructor
    · intro hall
      exact hall (y + nimber k) (by
        rw [rightOptions_add_of_isFiniteForm hL hN, rightOptions_mkPair]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _)))
    · intro hyf w hw
      rw [rightOptions_add_of_isFiniteForm hL hN, rightOptions_mkPair] at hw
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
      rcases hw with ⟨_, rfl, rfl⟩ | ⟨kR, hkR, rfl⟩
      · exact hyf
      · rcases eq_or_ne k 0 with rfl | hne
        · rw [nimber_zero, rightOptions_zeroForm, Finset.mem_singleton] at hkR; subst hkR
          rw [add_posInf ((isFiniteForm_def _).mp hL).2]; simp
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
          rw [rightOptions_nimber_succ, Finset.mem_image] at hkR
          obtain ⟨i, _, rfl⟩ := hkR
          refine (leftWinsFirst_eq_true_iff_of_isFiniteForm
            (hL.add (isFiniteForm_nimber i))).mpr ⟨posInf + nimber i, ?_, ?_⟩
          · rw [leftOptions_add_of_isFiniteForm hL (isFiniteForm_nimber i), leftOptions_mkPair]
            exact Finset.mem_union_left _
              (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _))
          · rw [posInf_add ((isFiniteForm_def _).mp (isFiniteForm_nimber i)).2]; simp
  have hsym := (hy.isSymmetric.add (isSymmetric_nimber k)).outcome_next_or_previous
  rw [outcome_eq_iff, Outcome.leftWinsFirst_left, Outcome.leftWinsSecond_left, hls_iff]
  rcases hsym with hnext | hprev
  · have hwf : (y + nimber k).leftWinsFirst = true := by
      rw [outcome_eq_iff] at hnext; exact hnext.1
    simp [hlf, hnext, hwf]
  · have hwf : (y + nimber k).leftWinsFirst = false := by
      rw [outcome_eq_iff] at hprev; exact hprev.1
    simp [hlf, hprev, hwf]

/-- Any non-Left-check $G \in \mathbb{Im}^\infty$ with a carry-on check option
$\{\infty \mid y\}$ where $y =_{\mathbb{Im}^\infty} \moon$ has $P_G = \mathbb{N}$ and hence
$G =_{\mathbb{Im}^\infty} \moon$. -/
theorem impartialEquiv_moon_of_check_moon {G y : AffineForm}
    (hG : G.IsAffineImpartial) (hnlc : ¬ G.IsLeftCheck)
    (hmem : mkPair posInf y ∈ G.leftOptions)
    (hy : y.IsAffineImpartial) (hym : y.ImpartialEquiv moonForm) :
    G.ImpartialEquiv moonForm := by
  refine (mexRule_moon hG ?_).1
  ext k
  simp only [Set.mem_univ, iff_true, nimberExclIndices_def, Set.mem_union,
    mem_protectedNimberIndices_iff_of_not_isLeftCheck hnlc]
  right
  refine ⟨mkPair posInf y, hmem, by simp [isLeftCheck_def], ?_⟩
  rw [checkPair_posInf_add_nimber_outcome_left_iff hy k]
  have hout := hym (nimber k) (isAffineImpartial_nimber k)
  have hmn := isLoony_moonForm (nimber k) (isConwayForm_nimber k).isQuiet
    (isSymmetric_nimber k).outcome_next_or_previous
  rw [hout, hmn]
  decide

/-- Any non-Left-check $G \in \mathbb{Im}^\infty$ with an immediate $0$-equivalent option
and a carry-on check $\{\infty \mid z\}$ with $z =_{\mathbb{Im}^\infty} 0$ satisfies
$G =_{\mathbb{Im}^\infty} \moon$. -/
theorem impartialEquiv_moon_of_zero_and_check_zero {G z₀ z₁ : AffineForm}
    (hG : G.IsAffineImpartial) (hnlc : ¬ G.IsLeftCheck)
    (hmem₀ : z₀ ∈ G.leftOptions) (hmem₁ : mkPair posInf z₁ ∈ G.leftOptions)
    (hz₀ : z₀.IsAffineImpartial) (hz₁ : z₁.IsAffineImpartial)
    (heq₀ : z₀.ImpartialEquiv zeroForm) (heq₁ : z₁.ImpartialEquiv zeroForm) :
    G.ImpartialEquiv moonForm := by
  refine (mexRule_moon hG ?_).1
  ext k
  simp only [Set.mem_univ, iff_true, nimberExclIndices_def, Set.mem_union, Finset.mem_coe,
    mem_immediateNimberIndices, mem_protectedNimberIndices_iff_of_not_isLeftCheck hnlc]
  rcases eq_or_ne k 0 with rfl | hne
  · left
    exact ⟨z₀, hmem₀, hz₀, (nimber_impartialEquiv_iff hz₀ 0).mp (by rwa [nimber_zero])⟩
  · right
    refine ⟨mkPair posInf z₁, hmem₁, by simp [isLeftCheck_def], ?_⟩
    rw [checkPair_posInf_add_nimber_outcome_left_iff hz₁ k]
    have ho := heq₁ (nimber k) (isAffineImpartial_nimber k)
    rw [outcome_zeroForm_add] at ho
    have h0k := outcome_nimber_add_nimber_of_ne hne
    rw [nimber_zero, outcome_add_zeroForm] at h0k
    rw [ho, h0k]; decide

/-- Any non-Left-check $G \in \mathbb{Im}^\infty$ whose Left options are all carry-on checks
$\{\infty \mid z\}$ with $z =_{\mathbb{Im}^\infty} 0$ satisfies $S_G = \varnothing$ and
$P_G = \mathbb{N} \setminus \{0\}$, hence $G =_{\mathbb{Im}^\infty} 0$. -/
theorem impartialEquiv_zero_of_all_check_zero {G : AffineForm}
    (hG : G.IsAffineImpartial) (hnlc : ¬ G.IsLeftCheck)
    (hall : ∀ x ∈ G.leftOptions, ∃ z, x = mkPair posInf z ∧ z.IsAffineImpartial ∧
      z.ImpartialEquiv zeroForm) :
    G.ImpartialEquiv zeroForm := by
  have hexcl : G.nimberExclIndices = {k : ℕ | k ≠ 0} := by
    ext k
    simp only [nimberExclIndices_def, Set.mem_union, Finset.mem_coe, Set.mem_ofPred_eq,
      mem_immediateNimberIndices, mem_protectedNimberIndices_iff_of_not_isLeftCheck hnlc]
    constructor
    · rintro (⟨x, hx, hximp, _⟩ | ⟨gL, hgL, _, hleft⟩)
      · obtain ⟨z, rfl, hz, _⟩ := hall x hx
        exfalso
        have hsym := hximp.isSymmetric.rightOptions_eq
        have hmem : conj posInf ∈ (mkPair posInf z).rightOptions := by
          rw [hsym]; exact Finset.mem_image_of_mem _ (by simp)
        rw [conj_posInf, rightOptions_mkPair, Finset.mem_singleton] at hmem
        exact ((isFiniteForm_def z).mp hz.isFiniteForm).2 hmem.symm
      · obtain ⟨z, rfl, hz, heq⟩ := hall gL hgL
        rw [checkPair_posInf_add_nimber_outcome_left_iff hz k] at hleft
        rintro rfl
        have ho := heq zeroForm isAffineImpartial_zeroForm
        rw [outcome_zeroForm_add, outcome_zeroForm] at ho
        rw [nimber_zero] at hleft
        exact hleft ho
    · intro hne
      obtain ⟨x, hx⟩ := leftOptions_nonempty_iff.mpr hG.isFiniteForm
      obtain ⟨z, rfl, hz, heq⟩ := hall x hx
      right
      refine ⟨mkPair posInf z, hx, by simp [isLeftCheck_def], ?_⟩
      rw [checkPair_posInf_add_nimber_outcome_left_iff hz k]
      have ho := heq (nimber k) (isAffineImpartial_nimber k)
      rw [outcome_zeroForm_add] at ho
      have h0k := outcome_nimber_add_nimber_of_ne hne
      rw [nimber_zero, outcome_add_zeroForm] at h0k
      rw [ho, h0k]; decide
  have hne : G.nimberExclIndices ≠ Set.univ := fun huniv => by
    have h0 : 0 ∈ G.nimberExclIndices := huniv ▸ Set.mem_univ 0
    rw [hexcl] at h0
    exact h0 rfl
  have hmex := (mexRule_nimber hG hne).1
  have hm0 : mexSet G.nimberExclIndices = 0 := by
    rw [hexcl]
    have hnot : (mexSet {k : ℕ | k ≠ 0}) ∉ ({k : ℕ | k ≠ 0} : Set ℕ) :=
      mexSet_not_mem_of_exists ⟨0, by simp⟩
    exact Classical.byContradiction fun h => hnot h
  rwa [hm0, nimber_zero] at hmex

/-- Any $G \in \mathbb{Im}^\infty$ whose Left options all equal $\moon$ modulo
$=_{\mathbb{Im}^\infty}$ satisfies $S_G = P_G = \varnothing$, hence
$G =_{\mathbb{Im}^\infty} 0$. -/
theorem impartialEquiv_zero_of_all_moon {G : AffineForm} (hG : G.IsAffineImpartial)
    (hall : ∀ x ∈ G.leftOptions, x.IsAffineImpartial ∧ x.ImpartialEquiv moonForm) :
    G.ImpartialEquiv zeroForm := by
  have hnlc : ¬ G.IsLeftCheck := fun hlc =>
    ((isFiniteForm_def posInf).mp (hall posInf ((isLeftCheck_def G).mp hlc)).1.isFiniteForm).1 rfl
  have hexcl : G.nimberExclIndices = ∅ := by
    ext k
    simp only [nimberExclIndices_def, Set.mem_union, Finset.mem_coe, Set.mem_empty_iff_false,
      iff_false, not_or, mem_immediateNimberIndices,
      mem_protectedNimberIndices_iff_of_not_isLeftCheck hnlc]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, _, hxp⟩
      have ho := (hall x hx).2 (nimber k) (isAffineImpartial_nimber k)
      have hmn := isLoony_moonForm (nimber k) (isConwayForm_nimber k).isQuiet
        (isSymmetric_nimber k).outcome_next_or_previous
      rw [hxp, hmn] at ho; cases ho
    · rintro ⟨gL, hgL, _, hleft⟩
      have ho := (hall gL hgL).2 (nimber k) (isAffineImpartial_nimber k)
      have hmn := isLoony_moonForm (nimber k) (isConwayForm_nimber k).isQuiet
        (isSymmetric_nimber k).outcome_next_or_previous
      rw [hleft, hmn] at ho; cases ho
  have hne : G.nimberExclIndices ≠ Set.univ := fun huniv => by
    have : 0 ∈ G.nimberExclIndices := huniv ▸ Set.mem_univ 0
    rw [hexcl] at this; exact this
  have hmex := (mexRule_nimber hG hne).1
  have hm0 : mexSet G.nimberExclIndices = 0 := by
    have hex : ∃ x, x ∉ G.nimberExclIndices := ⟨0, by rw [hexcl]; exact Set.notMem_empty 0⟩
    have hlt := fun j hj => lt_mexSet_mem_of_exists hex (k := j) hj
    by_contra hpos
    have := hlt 0 (Nat.pos_of_ne_zero hpos)
    rw [hexcl] at this; exact this
  rwa [hm0, nimber_zero] at hmex

/-- No Nimstring board `B` produces a Left-check literal form (`posInf ∉
B.toAffineForm.leftOptions`). -/
theorem Board.not_isLeftCheck_toAffineForm {rows cols : ℕ} (B : Board rows cols) :
    ¬ B.toAffineForm.IsLeftCheck := by
  change ¬ (toAffineFormAux B).1.IsLeftCheck
  rw [toAffineFormAux]
  dsimp only
  split_ifs with hne
  · rw [isLeftCheck_def, leftOptions_mk, Finset.mem_image]
    rintro ⟨m, hm, hm_eq⟩
    have hm_fin : m.2.IsFiniteForm := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists] at hm
      rcases hm with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
      · exact (toAffineFormAux _).2
      · exact (toAffineFormAux _).2
    have hfin := isFiniteForm_nimstringMoveLeft m.1 hm_fin
    exact ((isFiniteForm_def _).mp hfin).1 hm_eq
  · simp [isLeftCheck_def]

/-- Left options of `B.toAffineForm` on any Nimstring board with at least one legal move
consist precisely of `nimstringMoveLeft (isCarryOn B B') B'.toAffineForm` over all legal
horizontal and vertical moves `B'`. -/
theorem Board.mem_leftOptions_toAffineForm_iff {rows cols : ℕ} (B : Board rows cols)
    (hne : B.availHEdges.Nonempty ∨ B.availVEdges.Nonempty) (x : AffineForm) :
    x ∈ B.toAffineForm.leftOptions ↔
      (∃ (e : ℕ × ℕ) (he : e ∈ allHEdges rows cols), e ∈ B.availHEdges ∧
        x = nimstringMoveLeft (isCarryOn B (B.playH e he)) (B.playH e he).toAffineForm) ∨
      (∃ (e : ℕ × ℕ) (he : e ∈ allVEdges rows cols), e ∈ B.availVEdges ∧
        x = nimstringMoveLeft (isCarryOn B (B.playV e he)) (B.playV e he).toAffineForm) := by
  rw [toAffineForm_eq_mk_boardMoveOutcomes B hne, leftOptions_mk, Finset.mem_image]
  constructor
  · rintro ⟨m, hm, rfl⟩
    rw [mem_boardMoveOutcomes_iff] at hm
    rcases hm with ⟨e, he_all, he_av, rfl⟩ | ⟨e, he_all, he_av, rfl⟩
    · exact .inl ⟨e, he_all, he_av, rfl⟩
    · exact .inr ⟨e, he_all, he_av, rfl⟩
  · rintro (⟨e, he_all, he_av, rfl⟩ | ⟨e, he_all, he_av, rfl⟩)
    · refine ⟨(isCarryOn B (B.playH e he_all), (B.playH e he_all).toAffineForm), ?_, rfl⟩
      exact (mem_boardMoveOutcomes_iff B _).mpr (.inl ⟨e, he_all, he_av, rfl⟩)
    · refine ⟨(isCarryOn B (B.playV e he_all), (B.playV e he_all).toAffineForm), ?_, rfl⟩
      exact (mem_boardMoveOutcomes_iff B _).mpr (.inr ⟨e, he_all, he_av, rfl⟩)

/-- Any non-Left-check $G \in \mathbb{Im}^\infty$ that has a carry-on check $\{\infty \mid y\}$
with $y =_{\mathbb{Im}^\infty} *$, and whose every Left option is either a non-Left-check form
equivalent to $0$ or $\moon$, or a carry-on check $\{\infty \mid z\}$ with
$z =_{\mathbb{Im}^\infty} *$, satisfies $G.protectedNimberIndices = \{k \mid k \neq 1\}$ and
$G =_{\mathbb{Im}^\infty} *$. -/
theorem impartialEquiv_star_of_check_star {G y : AffineForm}
    (hG : G.IsAffineImpartial) (hnlc : ¬ G.IsLeftCheck)
    (hmem : mkPair posInf y ∈ G.leftOptions)
    (hy : y.IsAffineImpartial) (hys : y.ImpartialEquiv (nimber 1))
    (hall : ∀ x ∈ G.leftOptions,
      (¬ x.IsLeftCheck ∧ x.IsAffineImpartial ∧
        (x.ImpartialEquiv zeroForm ∨ x.ImpartialEquiv moonForm)) ∨
      (∃ z, x = mkPair posInf z ∧ z.IsAffineImpartial ∧ z.ImpartialEquiv (nimber 1))) :
    G.protectedNimberIndices = {k : ℕ | k ≠ 1} ∧ G.ImpartialEquiv (nimber 1) := by
  have hprot : G.protectedNimberIndices = {k : ℕ | k ≠ 1} := by
    ext k
    rw [mem_protectedNimberIndices_iff_of_not_isLeftCheck hnlc, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨gL, hgL, hgLc, hleft⟩
      rcases hall gL hgL with ⟨hxnlc, _, _⟩ | ⟨z, rfl, hz, hzs⟩
      · exact absurd hgLc hxnlc
      · rw [checkPair_posInf_add_nimber_outcome_left_iff hz k] at hleft
        rintro rfl
        have ho := hzs (nimber 1) (isAffineImpartial_nimber 1)
        rw [outcome_nimber_add_nimber] at ho
        exact hleft ho
    · intro hne
      refine ⟨mkPair posInf y, hmem, by simp [isLeftCheck_def], ?_⟩
      rw [checkPair_posInf_add_nimber_outcome_left_iff hy k]
      have ho := hys (nimber k) (isAffineImpartial_nimber k)
      have h1k := outcome_nimber_add_nimber_of_ne (Ne.symm hne)
      rw [← ho] at h1k
      rw [h1k]; decide
  have hexcl : G.nimberExclIndices = {k : ℕ | k ≠ 1} := by
    ext k
    simp only [nimberExclIndices_def, Set.mem_union, Finset.mem_coe, Set.mem_ofPred_eq,
      mem_immediateNimberIndices, hprot]
    constructor
    · rintro (⟨x, hx, hximp, hxp⟩ | hne)
      · rcases hall x hx with ⟨_, _, heq0 | heqm⟩ | ⟨z, rfl, hz, _⟩
        · rintro rfl
          have ho := heq0 (nimber 1) (isAffineImpartial_nimber 1)
          rw [← nimber_zero, outcome_nimber_add_nimber_of_ne (by omega)] at ho
          rw [hxp] at ho; cases ho
        · exfalso
          have ho := heqm (nimber k) (isAffineImpartial_nimber k)
          have hmn := isLoony_moonForm (nimber k) (isConwayForm_nimber k).isQuiet
            (isSymmetric_nimber k).outcome_next_or_previous
          rw [hxp, hmn] at ho; cases ho
        · exfalso
          have hsym := hximp.isSymmetric.rightOptions_eq
          have hm : conj posInf ∈ (mkPair posInf z).rightOptions := by
            rw [hsym]; exact Finset.mem_image_of_mem _ (by simp)
          rw [conj_posInf, rightOptions_mkPair, Finset.mem_singleton] at hm
          exact ((isFiniteForm_def z).mp hz.isFiniteForm).2 hm.symm
      · exact hne
    · intro hne; exact .inr hne
  have hne : G.nimberExclIndices ≠ Set.univ := fun huniv => by
    have h1 : 1 ∈ G.nimberExclIndices := huniv ▸ Set.mem_univ 1
    rw [hexcl] at h1
    exact h1 rfl
  have hmex := (mexRule_nimber hG hne).1
  have hm1 : mexSet G.nimberExclIndices = 1 := by
    rw [hexcl]
    have hnot : (mexSet {k : ℕ | k ≠ 1}) ∉ ({k : ℕ | k ≠ 1} : Set ℕ) :=
      mexSet_not_mem_of_exists ⟨1, by simp⟩
    exact Classical.byContradiction fun h => hnot h
  rw [hm1] at hmex
  exact ⟨hprot, hmex⟩

/-- Any $G \in \mathbb{Im}^\infty$ whose Left options are all quiet, includes at least one
option equivalent to $0$, and has every Left option equivalent to $0$ or $\moon$ satisfies
$S_G = \{0\}$, $P_G = \varnothing$, and $G =_{\mathbb{Im}^\infty} *$. -/
theorem impartialEquiv_star_of_quiet_zero_and_moon {G z₀ : AffineForm}
    (hG : G.IsAffineImpartial) (hq : ∀ x ∈ G.leftOptions, x.IsQuiet)
    (hmem₀ : z₀ ∈ G.leftOptions) (hz₀ : z₀.IsAffineImpartial)
    (heq₀ : z₀.ImpartialEquiv zeroForm)
    (hall : ∀ x ∈ G.leftOptions, x.IsAffineImpartial ∧
      (x.ImpartialEquiv zeroForm ∨ x.ImpartialEquiv moonForm)) :
    G.immediateNimberIndices = {0} ∧ G.protectedNimberIndices = ∅ ∧
      G.ImpartialEquiv (nimber 1) := by
  have himm : G.immediateNimberIndices = {0} := by
    ext k
    simp only [mem_immediateNimberIndices, Finset.mem_singleton]
    constructor
    · rintro ⟨x, hx, _, hxp⟩
      rcases (hall x hx).2 with h0 | hm
      · have ho := h0 (nimber k) (isAffineImpartial_nimber k)
        rw [hxp, ← nimber_zero] at ho
        by_contra hne
        rw [outcome_nimber_add_nimber_of_ne (Ne.symm hne)] at ho; cases ho
      · exfalso
        have ho := hm (nimber k) (isAffineImpartial_nimber k)
        have hmn := isLoony_moonForm (nimber k) (isConwayForm_nimber k).isQuiet
          (isSymmetric_nimber k).outcome_next_or_previous
        rw [hxp, hmn] at ho; cases ho
    · rintro rfl
      refine ⟨z₀, hmem₀, hz₀, ?_⟩
      have ho := heq₀ (nimber 0) (isAffineImpartial_nimber 0)
      rw [← nimber_zero, outcome_nimber_add_nimber] at ho
      exact ho
  have hres := impartialEquiv_nimber_of_quiet_options hG hq
  rw [himm] at hres
  have hmex : mexSet (({0} : Finset ℕ) : Set ℕ) = 1 := by
    have hex : ∃ n, n ∉ (({0} : Finset ℕ) : Set ℕ) := ⟨1, by simp⟩
    have hnot := mexSet_not_mem_of_exists hex
    have hlt := fun j hj => lt_mexSet_mem_of_exists hex (k := j) hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with h0 | h1
    · have : mexSet (({0} : Finset ℕ) : Set ℕ) = 0 := by omega
      rw [this] at hnot; exact hnot (by simp)
    · have := hlt 1 h1; simp at this
  rw [hmex] at hres
  exact ⟨himm, hres.1, hres.2⟩

/-- Any $G \in \mathbb{Im}^\infty$ whose Left options are all quiet, includes options equivalent
to $0$ and $*$, and has every Left option equivalent to $0$ or $*$ satisfies
$S_G = \{0, 1\}$, $P_G = \varnothing$, and $G =_{\mathbb{Im}^\infty} *2$. -/
theorem impartialEquiv_two_of_quiet_zero_one {G z₀ z₁ : AffineForm}
    (hG : G.IsAffineImpartial) (hq : ∀ x ∈ G.leftOptions, x.IsQuiet)
    (hmem₀ : z₀ ∈ G.leftOptions) (hz₀ : z₀.IsAffineImpartial)
    (heq₀ : z₀.ImpartialEquiv zeroForm)
    (hmem₁ : z₁ ∈ G.leftOptions) (hz₁ : z₁.IsAffineImpartial)
    (heq₁ : z₁.ImpartialEquiv (nimber 1))
    (hall : ∀ x ∈ G.leftOptions, x.IsAffineImpartial ∧
      (x.ImpartialEquiv zeroForm ∨ x.ImpartialEquiv (nimber 1))) :
    G.immediateNimberIndices = {0, 1} ∧ G.protectedNimberIndices = ∅ ∧
      G.ImpartialEquiv (nimber 2) := by
  have himm : G.immediateNimberIndices = {0, 1} := by
    ext k
    simp only [mem_immediateNimberIndices, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨x, hx, _, hxp⟩
      rcases (hall x hx).2 with h0 | h1
      · have ho := h0 (nimber k) (isAffineImpartial_nimber k)
        rw [hxp, ← nimber_zero] at ho
        by_contra hne
        have h0k : 0 ≠ k := fun h => hne (.inl h.symm)
        rw [outcome_nimber_add_nimber_of_ne h0k] at ho; cases ho
      · have ho := h1 (nimber k) (isAffineImpartial_nimber k)
        rw [hxp] at ho
        by_contra hne
        have h1k : 1 ≠ k := fun h => hne (.inr h.symm)
        rw [outcome_nimber_add_nimber_of_ne h1k] at ho; cases ho
    · rintro (rfl | rfl)
      · refine ⟨z₀, hmem₀, hz₀, ?_⟩
        have ho := heq₀ (nimber 0) (isAffineImpartial_nimber 0)
        rwa [← nimber_zero, outcome_nimber_add_nimber] at ho
      · refine ⟨z₁, hmem₁, hz₁, ?_⟩
        have ho := heq₁ (nimber 1) (isAffineImpartial_nimber 1)
        rwa [outcome_nimber_add_nimber] at ho
  have hres := impartialEquiv_nimber_of_quiet_options hG hq
  rw [himm] at hres
  have hmex : mexSet (({0, 1} : Finset ℕ) : Set ℕ) = 2 := by
    have hex : ∃ n, n ∉ (({0, 1} : Finset ℕ) : Set ℕ) := ⟨2, by simp⟩
    have hnot := mexSet_not_mem_of_exists hex
    have hlt := fun j hj => lt_mexSet_mem_of_exists hex (k := j) hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with h01 | h2
    · have : mexSet (({0, 1} : Finset ℕ) : Set ℕ) = 0 ∨
          mexSet (({0, 1} : Finset ℕ) : Set ℕ) = 1 := by omega
      rcases this with h0 | h1 <;> [rw [h0] at hnot; rw [h1] at hnot] <;> simp at hnot
    · have := hlt 2 h2; simp at this
  rw [hmex] at hres
  exact ⟨himm, hres.1, hres.2⟩

end Nimstring

end Papers.arxiv_2101_11699
