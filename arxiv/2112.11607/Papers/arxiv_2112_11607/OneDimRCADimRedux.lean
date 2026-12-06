module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "The Complexity of Iterated
   Reversible Computation", arXiv:2112.11607, https://arxiv.org/abs/2112.11607, DOI:
   https://doi.org/10.46298/theoretics.23.10. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11607.StrobeAutomaton

/-!
# Section 5.3: 1D Simulation of 2D Helical/Toroidal Margolus Automata (Theorem 19)

This module formalizes **Theorem 19 (`thm:dim-redux`)** of David Eppstein,
*The Complexity of Iterated Reversible Computation* (`arXiv:2112.11607`):

* `OneDimRCA.comp`: general radius-additive composition of any two 1D reversible cellular automata.
* `helicalMargolusStep` / `helicalMargolusRun`: 2D Margolus-neighborhood reversible cellular
  automaton with helical boundary conditions of even circumference `c = 2 * h` (and toroidal
  boundary conditions when spatially repeating with even period `p > c`).
* `dimReduxRCA`: unconditionally reversible 1D cellular automaton over `S × S × Bool × StrobeCell`
  (`O(|S|^2)` states, radius 4, independent of `c` and `p`), built by composing five unconditional
  local bijections:
  1. `margolusLayerRCA B` (disjoint matched-pair Margolus block update + top/bot swap on top-lit
     cells),
  2. `slideInv1RCA` + `slideInv2RCA` (two unconditional involutions that slide `top` right by `+1`
     and `bot` left by `-1` on uniform non-top-lit steps, and act as the identity on top-lit steps),
  3. `flipParRCA` (unconditional parity bit flip),
  4. `strobeLiftRCA` (`strobeRCA.step` on the strobe track).
* `thm_dim_redux` (**Theorem 19**): simulates every 2D helical/toroidal Margolus step in
  `t = c / 2 + 1` steps of `dimReduxRCA B`, restoring exact zero-drift alignment every 2 steps and
  preserving spatial periodicity of any even period `p` with `1 < c / 2 + 1 ≤ 3 * p`.
-/

public section

namespace Papers.arxiv_2112_11607

/-! ### Part 1: Composition of 1D Reversible Cellular Automata -/

/-- Radius-additive composition `A.comp B` applying `A.step` followed by `B.step`. -/
@[expose] def OneDimRCA.comp {Q : Type} (A B : OneDimRCA Q) : OneDimRCA Q where
  radius := A.radius + B.radius
  loc nb := B.loc fun j => A.loc fun k => nb ⟨j.val + k.val, by omega⟩
  invLoc nb := A.invLoc fun j => B.invLoc fun k => nb ⟨j.val + k.val, by omega⟩
  left_inv c i := by
    have h1 : ∀ m : ℤ,
        B.loc (fun j => A.loc fun k => c (m + (j.val + k.val : ℕ) - (A.radius + B.radius : ℕ))) =
          B.step (A.step c) m := by
      intro m
      simp only [OneDimRCA.step_def]
      congr 1; funext j; congr 1; funext k; congr 1; omega
    have h2 : (fun j : Fin (2 * A.radius + 1) =>
        B.invLoc fun k : Fin (2 * B.radius + 1) =>
          B.loc fun j' => A.loc fun k' =>
            c (i + ((j.val + k.val : ℕ) : ℤ) - (A.radius + B.radius : ℕ) +
                ((j'.val + k'.val : ℕ) : ℤ) - (A.radius + B.radius : ℕ))) =
        fun j : Fin (2 * A.radius + 1) =>
          B.invStep (B.step (A.step c)) (i + j.val - A.radius) := by
      funext j
      simp only [OneDimRCA.invStep_def]
      congr 1; funext k
      have harg : (fun j' : Fin (2 * B.radius + 1) => A.loc fun k' : Fin (2 * A.radius + 1) =>
          c (i + ((j.val + k.val : ℕ) : ℤ) - (A.radius + B.radius : ℕ) +
              ((j'.val + k'.val : ℕ) : ℤ) - (A.radius + B.radius : ℕ))) =
          fun j' : Fin (2 * B.radius + 1) => A.loc fun k' : Fin (2 * A.radius + 1) =>
            c ((i + j.val - A.radius + k.val - B.radius) +
                ((j'.val + k'.val : ℕ) : ℤ) - (A.radius + B.radius : ℕ)) := by
        funext j'; congr 1; funext k'; congr 1; omega
      rw [harg, h1]
    rw [h2, B.invStep_step]
    exact A.left_inv c i
  right_inv c i := by
    have h1 : ∀ m : ℤ,
        A.invLoc (fun j => B.invLoc fun k =>
            c (m + (j.val + k.val : ℕ) - (A.radius + B.radius : ℕ))) =
          A.invStep (B.invStep c) m := by
      intro m
      simp only [OneDimRCA.invStep_def]
      congr 1; funext j; congr 1; funext k; congr 1; omega
    have h2 : (fun j : Fin (2 * B.radius + 1) =>
        A.loc fun k : Fin (2 * A.radius + 1) =>
          A.invLoc fun j' => B.invLoc fun k' =>
            c (i + ((j.val + k.val : ℕ) : ℤ) - (A.radius + B.radius : ℕ) +
                ((j'.val + k'.val : ℕ) : ℤ) - (A.radius + B.radius : ℕ))) =
        fun j : Fin (2 * B.radius + 1) =>
          A.step (A.invStep (B.invStep c)) (i + j.val - B.radius) := by
      funext j
      simp only [OneDimRCA.step_def]
      congr 1; funext k
      have harg : (fun j' : Fin (2 * A.radius + 1) => B.invLoc fun k' : Fin (2 * B.radius + 1) =>
          c (i + ((j.val + k.val : ℕ) : ℤ) - (A.radius + B.radius : ℕ) +
              ((j'.val + k'.val : ℕ) : ℤ) - (A.radius + B.radius : ℕ))) =
          fun j' : Fin (2 * A.radius + 1) => B.invLoc fun k' : Fin (2 * B.radius + 1) =>
            c ((i + j.val - B.radius + k.val - A.radius) +
                ((j'.val + k'.val : ℕ) : ℤ) - (A.radius + B.radius : ℕ)) := by
        funext j'; congr 1; funext k'; congr 1; omega
      rw [harg, h1]
    rw [h2, A.step_invStep]
    exact B.right_inv c i

theorem OneDimRCA.comp_step {Q : Type} (A B : OneDimRCA Q) (c : ℤ → Q) :
    (A.comp B).step c = B.step (A.step c) := by
  funext i
  unfold OneDimRCA.comp; simp only [OneDimRCA.step_def]
  congr 1; funext j; congr 1; funext k; congr 1; omega

/-! ### Part 2: 2D Helical and Toroidal Margolus-Neighborhood Automata -/

/-- One step of a 2D Margolus-neighborhood reversible cellular automaton with block bijection
`B : Equiv.Perm (S × S × S × S)` (`(TL, TR, BL, BR) ↦ (TL', TR', BL', BR')`) on a helical strip of
even circumference `c`.
The 2-track 1D state `g i = (top i, bot i)` represents two adjacent rows of the helical strip:
- Phase `false`: `2 × 2` blocks `(top (2k), top (2k+1), bot (2k), bot (2k+1))`.
- Phase `true`: `2 × 2` blocks `(bot (2k+1), bot (2k+2), top (2k+1+c), top (2k+2+c))`. -/
@[expose] def helicalMargolusStep {S : Type} (B : Equiv.Perm (S × S × S × S)) (c : ℕ)
    (ph : Bool) (g : ℤ → S × S) : ℤ → S × S :=
  fun i =>
    if !ph then
      if i % 2 = 0 then
        let q := B ((g i).1, (g (i + 1)).1, (g i).2, (g (i + 1)).2)
        (q.1, q.2.2.1)
      else
        let q := B ((g (i - 1)).1, (g i).1, (g (i - 1)).2, (g i).2)
        (q.2.1, q.2.2.2)
    else
      if i % 2 = 1 then
        let qTop := B ((g (i - c)).2, (g (i - c + 1)).2, (g i).1, (g (i + 1)).1)
        let qBot := B ((g i).2, (g (i + 1)).2, (g (i + c)).1, (g (i + 1 + c)).1)
        (qTop.2.2.1, qBot.1)
      else
        let qTop := B ((g (i - c - 1)).2, (g (i - c)).2, (g (i - 1)).1, (g i).1)
        let qBot := B ((g (i - 1)).2, (g i).2, (g (i - 1 + c)).1, (g (i + c)).1)
        (qTop.2.2.2, qBot.2.1)

/-- Multi-step evolution of a 2D helical Margolus automaton, alternating phases `ph, !ph, ...`. -/
@[expose] def helicalMargolusRun {S : Type} (B : Equiv.Perm (S × S × S × S)) (c : ℕ) :
    Bool → ℕ → (ℤ → S × S) → (ℤ → S × S)
  | _, 0, g => g
  | ph, n + 1, g => helicalMargolusRun B c (!ph) n (helicalMargolusStep B c ph g)

theorem helicalMargolusStep_def {S : Type} (B : Equiv.Perm (S × S × S × S)) (c : ℕ)
    (ph : Bool) (g : ℤ → S × S) :
    helicalMargolusStep B c ph g = fun i =>
      if !ph then
        if i % 2 = 0 then
          let q := B ((g i).1, (g (i + 1)).1, (g i).2, (g (i + 1)).2)
          (q.1, q.2.2.1)
        else
          let q := B ((g (i - 1)).1, (g i).1, (g (i - 1)).2, (g i).2)
          (q.2.1, q.2.2.2)
      else
        if i % 2 = 1 then
          let qTop := B ((g (i - c)).2, (g (i - c + 1)).2, (g i).1, (g (i + 1)).1)
          let qBot := B ((g i).2, (g (i + 1)).2, (g (i + c)).1, (g (i + 1 + c)).1)
          (qTop.2.2.1, qBot.1)
        else
          let qTop := B ((g (i - c - 1)).2, (g (i - c)).2, (g (i - 1)).1, (g i).1)
          let qBot := B ((g (i - 1)).2, (g i).2, (g (i - 1 + c)).1, (g (i + c)).1)
          (qTop.2.2.2, qBot.2.1) := rfl

theorem helicalMargolusRun_zero {S : Type} (B : Equiv.Perm (S × S × S × S)) (c : ℕ)
    (ph : Bool) (g : ℤ → S × S) :
    helicalMargolusRun B c ph 0 g = g := rfl

theorem helicalMargolusRun_succ {S : Type} (B : Equiv.Perm (S × S × S × S)) (c : ℕ)
    (ph : Bool) (n : ℕ) (g : ℤ → S × S) :
    helicalMargolusRun B c ph (n + 1) g =
      helicalMargolusRun B c (!ph) n (helicalMargolusStep B c ph g) := rfl

theorem helicalMargolusRun_succ_right {S : Type} (B : Equiv.Perm (S × S × S × S)) (c : ℕ)
    (ph : Bool) (n : ℕ) (g : ℤ → S × S) :
    helicalMargolusRun B c ph (n + 1) g =
      helicalMargolusStep B c (xor ph (decide (n % 2 = 1))) (helicalMargolusRun B c ph n g) := by
  induction n generalizing ph g with
  | zero => simp [helicalMargolusRun]
  | succ n ih =>
    conv_lhs => unfold helicalMargolusRun
    rw [ih (!ph) (helicalMargolusStep B c ph g)]
    congr 1
    cases ph <;> by_cases h : n % 2 = 0 <;>
      simp [h, show (n + 1) % 2 = 1 ↔ n % 2 = 0 by omega, show n % 2 = 1 ↔ ¬n % 2 = 0 by omega]

theorem helicalMargolusStep_spatiallyRepeating {S : Type} (B : Equiv.Perm (S × S × S × S))
    {c p : ℕ} (hp : p % 2 = 0) (ph : Bool) {g : ℤ → S × S} (hg : SpatiallyRepeating p g) :
    SpatiallyRepeating p (helicalMargolusStep B c ph g) := by
  intro i
  unfold helicalMargolusStep
  have hmod : (i + (p : ℤ)) % 2 = i % 2 := by omega
  simp only [hmod]
  split_ifs with hph hpar
  · rw [show i + (p : ℤ) + 1 = i + 1 + p by omega, hg (i + 1), hg i]
  · rw [show i + (p : ℤ) - 1 = i - 1 + p by omega, hg (i - 1), hg i]
  · rw [show i + (p : ℤ) - c + 1 = (i - c + 1) + p by omega, hg (i - c + 1),
        show i + (p : ℤ) - c = (i - c) + p by omega, hg (i - c),
        show i + (p : ℤ) + 1 + c = (i + 1 + c) + p by omega, hg (i + 1 + c),
        show i + (p : ℤ) + 1 = (i + 1) + p by omega, hg (i + 1),
        show i + (p : ℤ) + c = (i + c) + p by omega, hg (i + c),
        hg i]
  · rw [show i + (p : ℤ) - c - 1 = (i - c - 1) + p by omega, hg (i - c - 1),
        show i + (p : ℤ) - c = (i - c) + p by omega, hg (i - c),
        show i + (p : ℤ) - 1 + c = (i - 1 + c) + p by omega, hg (i - 1 + c),
        show i + (p : ℤ) - 1 = (i - 1) + p by omega, hg (i - 1),
        show i + (p : ℤ) + c = (i + c) + p by omega, hg (i + c),
        hg i]

/-! ### Part 3: Unconditionally Reversible 1D Dimension-Reduction Automaton (`thm:dim-redux`) -/

/-- State type of the 1D dimension-reduction automaton: `(top, bot, par, st)`, of cardinality
`O(|S|^2)` (independent of circumference `c` and period `p`). -/
abbrev DimReduxCell (S : Type) := S × S × Bool × StrobeCell

/-- Modified Margolus block bijection that swaps the top and bottom output rows:
`(TL, TR, BL, BR) ↦ (BL', BR', TL', TR')`. -/
@[expose] def swapBlock {S : Type} (B : Equiv.Perm (S × S × S × S)) :
    Equiv.Perm (S × S × S × S) where
  toFun x := let q := B x; (q.2.2.1, q.2.2.2, q.1, q.2.1)
  invFun y := B.symm (y.2.2.1, y.2.2.2, y.1, y.2.1)
  left_inv x := by simp
  right_inv y := by rcases y with ⟨a, b, c, d⟩; simp

/-- Layer 1 local rule (radius 1): applies a `2 × 2` block bijection `P` to every matched adjacent
pair `(i, i + 1)` where `par i = true, par (i + 1) = false` and both strobe cells are top-lit.
Matched pairs are globally disjoint on ALL configurations (regardless of uniformity). -/
@[expose] def matchedBlockLoc {S : Type} (P : Equiv.Perm (S × S × S × S))
    (nb : Fin 3 → DimReduxCell S) : DimReduxCell S :=
  let L := nb 0; let C := nb 1; let R := nb 2
  if C.2.2.1 = true ∧ R.2.2.1 = false ∧ C.2.2.2.isTopLit = true ∧ R.2.2.2.isTopLit = true then
    let q := P (C.1, R.1, C.2.1, R.2.1)
    (q.1, q.2.2.1, C.2.2.1, C.2.2.2)
  else if L.2.2.1 = true ∧ C.2.2.1 = false ∧ L.2.2.2.isTopLit = true ∧ C.2.2.2.isTopLit = true then
    let q := P (L.1, C.1, L.2.1, C.2.1)
    (q.2.1, q.2.2.2, C.2.2.1, C.2.2.2)
  else
    C

private theorem matchedBlockLoc_par_st {S : Type} (P : Equiv.Perm (S × S × S × S))
    (nb : Fin 3 → DimReduxCell S) :
    (matchedBlockLoc P nb).2.2 = (nb 1).2.2 := by
  unfold matchedBlockLoc; dsimp only
  split_ifs <;> rfl

theorem matchedBlockLoc_left_inv {S : Type} (P : Equiv.Perm (S × S × S × S))
    (c : ℤ → DimReduxCell S) (i : ℤ) :
    matchedBlockLoc P.symm
      (fun j : Fin 3 =>
        matchedBlockLoc P (fun k : Fin 3 => c (i + j.val - (1 : ℕ) + k.val - (1 : ℕ)))) =
        c i := by
  simp only [Nat.cast_one]
  let g (m : ℤ) : DimReduxCell S := matchedBlockLoc P (fun k : Fin 3 => c (m + k.val - 1))
  have hg_eq : (fun j : Fin 3 =>
      matchedBlockLoc P (fun k : Fin 3 => c (i + j.val - 1 + k.val - 1))) =
      fun j : Fin 3 => g (i + j.val - 1) := rfl
  have hg_ps : ∀ m : ℤ, (g m).2.2 = (c m).2.2 := fun m => by
    simpa [g] using matchedBlockLoc_par_st P (fun k : Fin 3 => c (m + k.val - 1))
  have h0 : i + ((0 : Fin 3).val : ℤ) - 1 = i - 1 := by change i + (0 : ℕ) - 1 = i - 1; omega
  have h1 : i + ((1 : Fin 3).val : ℤ) - 1 = i := by change i + (1 : ℕ) - 1 = i; omega
  have h2 : i + ((2 : Fin 3).val : ℤ) - 1 = i + 1 := by change i + (2 : ℕ) - 1 = i + 1; omega
  rw [hg_eq]
  unfold matchedBlockLoc
  dsimp only
  simp only [h0, h1, h2]
  have hpsL := hg_ps (i - 1)
  have hpsC := hg_ps i
  have hpsR := hg_ps (i + 1)
  have hpL : (g (i - 1)).2.2.1 = (c (i - 1)).2.2.1 := congrArg Prod.fst hpsL
  have hsL : (g (i - 1)).2.2.2 = (c (i - 1)).2.2.2 := congrArg Prod.snd hpsL
  have hpC : (g i).2.2.1 = (c i).2.2.1 := congrArg Prod.fst hpsC
  have hsC : (g i).2.2.2 = (c i).2.2.2 := congrArg Prod.snd hpsC
  have hpR : (g (i + 1)).2.2.1 = (c (i + 1)).2.2.1 := congrArg Prod.fst hpsR
  have hsR : (g (i + 1)).2.2.2 = (c (i + 1)).2.2.2 := congrArg Prod.snd hpsR
  simp only [hpL, hsL, hpC, hsC, hpR, hsR]
  by_cases hR : (c i).2.2.1 = true ∧ (c (i + 1)).2.2.1 = false ∧
      (c i).2.2.2.isTopLit = true ∧ (c (i + 1)).2.2.2.isTopLit = true
  · simp only [hR, and_self, ↓reduceIte]
    have hgC : g i =
        let q := P ((c i).1, (c (i + 1)).1, (c i).2.1, (c (i + 1)).2.1)
        (q.1, q.2.2.1, (c i).2.2.1, (c i).2.2.2) := by
      unfold g matchedBlockLoc
      dsimp only
      simp only [h1, h2, hR, and_self, ↓reduceIte]
    have hgR : g (i + 1) =
        let q := P ((c i).1, (c (i + 1)).1, (c i).2.1, (c (i + 1)).2.1)
        (q.2.1, q.2.2.2, (c (i + 1)).2.2.1, (c (i + 1)).2.2.2) := by
      unfold g matchedBlockLoc
      dsimp only
      have ha : i + 1 + ((0 : Fin 3).val : ℤ) - 1 = i := by
        change i + 1 + (0 : ℕ) - 1 = i; omega
      have hb : i + 1 + ((1 : Fin 3).val : ℤ) - 1 = i + 1 := by
        change i + 1 + (1 : ℕ) - 1 = i + 1; omega
      have hc : i + 1 + ((2 : Fin 3).val : ℤ) - 1 = i + 2 := by
        change i + 1 + (2 : ℕ) - 1 = i + 2; omega
      simp only [ha, hb, hc]
      have hnot : ¬((c (i + 1)).2.2.1 = true ∧ (c (i + 2)).2.2.1 = false ∧
          (c (i + 1)).2.2.2.isTopLit = true ∧ (c (i + 2)).2.2.2.isTopLit = true) := by
        intro h; rw [hR.2.1] at h; cases h.1
      split_ifs
      rfl
    rw [hgC, hgR]
    dsimp only
    rw [P.symm_apply_apply]
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext hR.1.symm rfl))
  · by_cases hL : (c (i - 1)).2.2.1 = true ∧ (c i).2.2.1 = false ∧
        (c (i - 1)).2.2.2.isTopLit = true ∧ (c i).2.2.2.isTopLit = true
    · simp only [hL, Bool.false_eq_true, false_and, and_self, ↓reduceIte]
      have hgL : g (i - 1) =
          let q := P ((c (i - 1)).1, (c i).1, (c (i - 1)).2.1, (c i).2.1)
          (q.1, q.2.2.1, (c (i - 1)).2.2.1, (c (i - 1)).2.2.2) := by
        unfold g matchedBlockLoc
        dsimp only
        have hb : i - 1 + ((1 : Fin 3).val : ℤ) - 1 = i - 1 := by
          change i - 1 + (1 : ℕ) - 1 = i - 1; omega
        have hc : i - 1 + ((2 : Fin 3).val : ℤ) - 1 = i := by
          change i - 1 + (2 : ℕ) - 1 = i; omega
        simp only [hb, hc, hL, and_self, ↓reduceIte]
      have hgC : g i =
          let q := P ((c (i - 1)).1, (c i).1, (c (i - 1)).2.1, (c i).2.1)
          (q.2.1, q.2.2.2, (c i).2.2.1, (c i).2.2.2) := by
        unfold g matchedBlockLoc
        dsimp only
        simp only [h0, h1, h2, hL, Bool.false_eq_true, false_and, and_self, ↓reduceIte]
      rw [hgL, hgC]
      dsimp only
      rw [P.symm_apply_apply]
      exact Prod.ext rfl (Prod.ext rfl (Prod.ext hL.2.1.symm rfl))
    · simp only [hR, hL, ↓reduceIte]
      unfold g matchedBlockLoc
      dsimp only
      simp only [h0, h1, h2, hR, hL, ↓reduceIte]

/-- Layer 1 (`OneDimRCA`, radius 1): Margolus block update + top/bot swap on matched pairs. -/
@[expose] def margolusLayerRCA {S : Type} (B : Equiv.Perm (S × S × S × S)) :
    OneDimRCA (DimReduxCell S) where
  radius := 1
  loc := matchedBlockLoc (swapBlock B)
  invLoc := matchedBlockLoc (swapBlock B).symm
  left_inv c i := matchedBlockLoc_left_inv (swapBlock B) c i
  right_inv c i := by
    simpa using matchedBlockLoc_left_inv (swapBlock B).symm c i

/-- Layer 2a (`OneDimRCA`, radius 0): cellwise involution swapping `top ↔ bot` on dark cells. -/
@[expose] def slideInv1RCA {S : Type} : OneDimRCA (DimReduxCell S) where
  radius := 0
  loc nb := let x := nb 0; if !x.2.2.2.isTopLit then (x.2.1, x.1, x.2.2) else x
  invLoc nb := let x := nb 0; if !x.2.2.2.isTopLit then (x.2.1, x.1, x.2.2) else x
  left_inv c i := by
    simp only [Fin.isValue, Fin.val_zero, Nat.cast_zero, add_zero, sub_zero]
    cases h : (c i).2.2.2.isTopLit <;> simp [h]
  right_inv c i := by
    simp only [Fin.isValue, Fin.val_zero, Nat.cast_zero, add_zero, sub_zero]
    cases h : (c i).2.2.2.isTopLit <;> simp [h]

/-- Layer 2b (`OneDimRCA`, radius 1): edgewise involution swapping `bot[i] ↔ top[i + 1]` on every
edge `(i, i + 1)` where both endpoints are non-top-lit. -/
@[expose] def slideInv2Loc {S : Type} (nb : Fin 3 → DimReduxCell S) : DimReduxCell S :=
  let L := nb 0; let C := nb 1; let R := nb 2
  let t' := if !L.2.2.2.isTopLit ∧ !C.2.2.2.isTopLit then L.2.1 else C.1
  let b' := if !C.2.2.2.isTopLit ∧ !R.2.2.2.isTopLit then R.1 else C.2.1
  (t', b', C.2.2)

theorem slideInv2Loc_inv {S : Type} (c : ℤ → DimReduxCell S) (i : ℤ) :
    slideInv2Loc (fun j : Fin 3 =>
      slideInv2Loc (fun k : Fin 3 => c (i + j.val - (1 : ℕ) + k.val - (1 : ℕ)))) = c i := by
  simp only [Nat.cast_one]
  unfold slideInv2Loc
  dsimp only [Fin.isValue]
  have ha : i + ((0 : Fin 3).val : ℤ) - 1 + ((1 : Fin 3).val : ℤ) - 1 = i - 1 := by
    change i + (0 : ℕ) - 1 + (1 : ℕ) - 1 = i - 1; omega
  have hb : i + ((0 : Fin 3).val : ℤ) - 1 + ((2 : Fin 3).val : ℤ) - 1 = i := by
    change i + (0 : ℕ) - 1 + (2 : ℕ) - 1 = i; omega
  have hc : i + ((1 : Fin 3).val : ℤ) - 1 + ((0 : Fin 3).val : ℤ) - 1 = i - 1 := by
    change i + (1 : ℕ) - 1 + (0 : ℕ) - 1 = i - 1; omega
  have hd : i + ((1 : Fin 3).val : ℤ) - 1 + ((1 : Fin 3).val : ℤ) - 1 = i := by
    change i + (1 : ℕ) - 1 + (1 : ℕ) - 1 = i; omega
  have he : i + ((1 : Fin 3).val : ℤ) - 1 + ((2 : Fin 3).val : ℤ) - 1 = i + 1 := by
    change i + (1 : ℕ) - 1 + (2 : ℕ) - 1 = i + 1; omega
  have hf : i + ((2 : Fin 3).val : ℤ) - 1 + ((0 : Fin 3).val : ℤ) - 1 = i := by
    change i + (2 : ℕ) - 1 + (0 : ℕ) - 1 = i; omega
  have hg : i + ((2 : Fin 3).val : ℤ) - 1 + ((1 : Fin 3).val : ℤ) - 1 = i + 1 := by
    change i + (2 : ℕ) - 1 + (1 : ℕ) - 1 = i + 1; omega
  simp only [ha, hb, hc, hd, he, hf, hg]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · split_ifs <;> rfl
  · split_ifs <;> rfl

/-- Second half-step of the dark-step conditional counter-slide as a radius-1 1D RCA. -/
@[expose] def slideInv2RCA {S : Type} : OneDimRCA (DimReduxCell S) where
  radius := 1
  loc := slideInv2Loc
  invLoc := slideInv2Loc
  left_inv := slideInv2Loc_inv
  right_inv := slideInv2Loc_inv

/-- Layer 3 (`OneDimRCA`, radius 0): unconditional parity bit flip. -/
@[expose] def flipParRCA {S : Type} : OneDimRCA (DimReduxCell S) where
  radius := 0
  loc nb := let x := nb 0; (x.1, x.2.1, !x.2.2.1, x.2.2.2)
  invLoc nb := let x := nb 0; (x.1, x.2.1, !x.2.2.1, x.2.2.2)
  left_inv c i := by
    simp only [Fin.isValue, Fin.val_zero, Nat.cast_zero, add_zero, sub_zero, Bool.not_not]
  right_inv c i := by
    simp only [Fin.isValue, Fin.val_zero, Nat.cast_zero, add_zero, sub_zero, Bool.not_not]

/-- Layer 4 (`OneDimRCA`, radius = `strobeRCA.radius`): advances the 6-track strobe automaton
independently. -/
noncomputable def strobeLiftRCA {S : Type} : OneDimRCA (DimReduxCell S) where
  radius := strobeRCA.radius
  loc nb :=
    let mid := nb ⟨strobeRCA.radius, by omega⟩
    (mid.1, mid.2.1, mid.2.2.1, strobeRCA.loc (fun j => (nb j).2.2.2))
  invLoc nb :=
    let mid := nb ⟨strobeRCA.radius, by omega⟩
    (mid.1, mid.2.1, mid.2.2.1, strobeRCA.invLoc (fun j => (nb j).2.2.2))
  left_inv c i := by
    dsimp only
    have hmid : i + (strobeRCA.radius : ℤ) - strobeRCA.radius + (strobeRCA.radius : ℤ) -
        strobeRCA.radius = i := by omega
    rw [hmid]
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (strobeRCA.left_inv (fun j => (c j).2.2.2) i)))
  right_inv c i := by
    dsimp only
    have hmid : i + (strobeRCA.radius : ℤ) - strobeRCA.radius + (strobeRCA.radius : ℤ) -
        strobeRCA.radius = i := by omega
    rw [hmid]
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (strobeRCA.right_inv (fun j => (c j).2.2.2) i)))

private theorem strobeLiftRCA_step {S : Type} (c : ℤ → DimReduxCell S) (i : ℤ) :
    strobeLiftRCA.step c i =
      ((c i).1, (c i).2.1, (c i).2.2.1, strobeRCA.step (fun j => (c j).2.2.2) i) := by
  unfold strobeLiftRCA; simp only [OneDimRCA.step_def]
  rw [show i + (strobeRCA.radius : ℤ) - strobeRCA.radius = i by omega]

/-- Unconditionally reversible 1D cellular automaton (`radius = 4`) simulating any 2D helical or
toroidal Margolus-neighborhood reversible cellular automaton with block rule `B`. -/
noncomputable def dimReduxRCA {S : Type} (B : Equiv.Perm (S × S × S × S)) :
    OneDimRCA (DimReduxCell S) :=
  (((margolusLayerRCA B).comp slideInv1RCA).comp slideInv2RCA).comp
    (flipParRCA.comp strobeLiftRCA)

/-- Action of a single `dimReduxRCA B` step on a uniform TOP-LIT configuration with alternating
parity `par i = decide (i % 2 = r)`. -/
private theorem dimReduxRCA_step_lit {S : Type} (B : Equiv.Perm (S × S × S × S))
    (c : ℤ → DimReduxCell S) (hlit : ∀ i : ℤ, (c i).2.2.2.isTopLit = true)
    (b : Bool) (hpar : ∀ i : ℤ, (c i).2.2.1 = xor (decide (i % 2 = 0)) b) :
    ∀ i : ℤ,
      (dimReduxRCA B).step c i =
        let (t', b') :=
          if xor (decide (i % 2 = 0)) b then
            let q := B ((c i).1, (c (i + 1)).1, (c i).2.1, (c (i + 1)).2.1)
            (q.2.2.1, q.1)
          else
            let q := B ((c (i - 1)).1, (c i).1, (c (i - 1)).2.1, (c i).2.1)
            (q.2.2.2, q.2.1)
        (t', b', !(c i).2.2.1, strobeRCA.step (fun j => (c j).2.2.2) i) := by
  intro i
  unfold dimReduxRCA
  rw [OneDimRCA.comp_step, OneDimRCA.comp_step, OneDimRCA.comp_step, OneDimRCA.comp_step]
  have h1 : ∀ m : ℤ, (margolusLayerRCA B).step c m =
      let (t', b') :=
        if xor (decide (m % 2 = 0)) b then
          let q := B ((c m).1, (c (m + 1)).1, (c m).2.1, (c (m + 1)).2.1)
          (q.2.2.1, q.1)
        else
          let q := B ((c (m - 1)).1, (c m).1, (c (m - 1)).2.1, (c m).2.1)
          (q.2.2.2, q.2.1)
      (t', b', (c m).2.2.1, (c m).2.2.2) := by
    intro m
    unfold margolusLayerRCA matchedBlockLoc swapBlock; simp only [OneDimRCA.step_def]
    have ha : m + ((0 : Fin 3).val : ℤ) - (1 : ℕ) = m - 1 := by
      change m + (0 : ℕ) - 1 = m - 1; omega
    have hb : m + ((1 : Fin 3).val : ℤ) - (1 : ℕ) = m := by
      change m + (1 : ℕ) - 1 = m; omega
    have hc : m + ((2 : Fin 3).val : ℤ) - (1 : ℕ) = m + 1 := by
      change m + (2 : ℕ) - 1 = m + 1; omega
    simp only [ha, hb, hc, hlit (m - 1), hlit m, hlit (m + 1), hpar (m - 1), hpar m, hpar (m + 1)]
    have hm1 : decide ((m + 1) % 2 = 0) = !decide (m % 2 = 0) := by
      by_cases h : m % 2 = 0 <;> simp [h, show (m + 1) % 2 = 0 ↔ ¬m % 2 = 0 by omega]
    have hm2 : decide ((m - 1) % 2 = 0) = !decide (m % 2 = 0) := by
      by_cases h : m % 2 = 0 <;> simp [h, show (m - 1) % 2 = 0 ↔ ¬m % 2 = 0 by omega]
    rw [hm1, hm2]
    cases decide (m % 2 = 0) <;> cases b <;> simp
  set c₁ := (margolusLayerRCA B).step c
  have h2 : slideInv1RCA.step c₁ = c₁ := by
    funext m
    unfold slideInv1RCA; simp only [OneDimRCA.step_def]
    simp only [Fin.isValue, Fin.val_zero, Nat.cast_zero, add_zero, sub_zero]
    rw [h1 m]; dsimp only; rw [hlit m]; rfl
  have h3 : slideInv2RCA.step (slideInv1RCA.step c₁) = c₁ := by
    rw [h2]
    funext m
    unfold slideInv2RCA slideInv2Loc; simp only [OneDimRCA.step_def]
    have ha : m + ((0 : Fin 3).val : ℤ) - (1 : ℕ) = m - 1 := by
      change m + (0 : ℕ) - 1 = m - 1; omega
    have hb : m + ((1 : Fin 3).val : ℤ) - (1 : ℕ) = m := by
      change m + (1 : ℕ) - 1 = m; omega
    have hc : m + ((2 : Fin 3).val : ℤ) - (1 : ℕ) = m + 1 := by
      change m + (2 : ℕ) - 1 = m + 1; omega
    simp only [ha, hb, hc, h1 (m - 1), h1 m, h1 (m + 1)]
    rw [hlit (m - 1), hlit m, hlit (m + 1)]
    simp
  rw [h3]
  have h4 : ∀ m : ℤ, flipParRCA.step c₁ m =
      let x := c₁ m
      (x.1, x.2.1, !x.2.2.1, x.2.2.2) := fun m => by
    unfold flipParRCA; simp only [OneDimRCA.step_def]
    simp only [Fin.isValue, Fin.val_zero, Nat.cast_zero, add_zero, sub_zero]
  rw [strobeLiftRCA_step, h4 i, h1 i]
  dsimp only
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  dsimp only
  exact congrArg (fun f => strobeRCA.step f i) (funext fun j => by rw [h4 j, h1 j])

/-- Action of a single `dimReduxRCA B` step on a uniform NON-TOP-LIT configuration:
slides `top` right (`i ↦ top (i - 1)`), slides `bot` left (`i ↦ bot (i + 1)`), flips `par`, and
advances `st`. -/
private theorem dimReduxRCA_step_dark {S : Type} (B : Equiv.Perm (S × S × S × S))
    (c : ℤ → DimReduxCell S) (hdark : ∀ i : ℤ, (c i).2.2.2.isTopLit = false) :
    ∀ i : ℤ,
      (dimReduxRCA B).step c i =
        ((c (i - 1)).1, (c (i +
          1)).2.1, !(c i).2.2.1, strobeRCA.step (fun j => (c j).2.2.2) i) := by
  intro i
  unfold dimReduxRCA
  rw [OneDimRCA.comp_step, OneDimRCA.comp_step, OneDimRCA.comp_step, OneDimRCA.comp_step]
  have h1 : (margolusLayerRCA B).step c = c := by
    funext m
    unfold margolusLayerRCA matchedBlockLoc; simp only [OneDimRCA.step_def]
    have ha : m + ((0 : Fin 3).val : ℤ) - (1 : ℕ) = m - 1 := by
      change m + (0 : ℕ) - 1 = m - 1; omega
    have hb : m + ((1 : Fin 3).val : ℤ) - (1 : ℕ) = m := by
      change m + (1 : ℕ) - 1 = m; omega
    have hc : m + ((2 : Fin 3).val : ℤ) - (1 : ℕ) = m + 1 := by
      change m + (2 : ℕ) - 1 = m + 1; omega
    simp only [ha, hb, hc, hdark m, Bool.false_eq_true, and_false, false_and, ↓reduceIte]
  rw [h1]
  have h2 : ∀ m : ℤ, slideInv1RCA.step c m = ((c m).2.1, (c m).1, (c m).2.2) := fun m => by
    unfold slideInv1RCA; simp only [OneDimRCA.step_def]
    simp only [Fin.isValue, Fin.val_zero, Nat.cast_zero, add_zero, sub_zero]
    rw [hdark m]; rfl
  set c₂ := slideInv1RCA.step c
  have h3 : ∀ m : ℤ, slideInv2RCA.step c₂ m =
      ((c (m - 1)).1, (c (m + 1)).2.1, (c m).2.2) := fun m => by
    unfold slideInv2RCA slideInv2Loc; simp only [OneDimRCA.step_def]
    have ha : m + ((0 : Fin 3).val : ℤ) - (1 : ℕ) = m - 1 := by
      change m + (0 : ℕ) - 1 = m - 1; omega
    have hb : m + ((1 : Fin 3).val : ℤ) - (1 : ℕ) = m := by
      change m + (1 : ℕ) - 1 = m; omega
    have hc : m + ((2 : Fin 3).val : ℤ) - (1 : ℕ) = m + 1 := by
      change m + (2 : ℕ) - 1 = m + 1; omega
    simp only [ha, hb, hc, h2 (m - 1), h2 m, h2 (m + 1), hdark (m - 1), hdark m, hdark (m + 1),
      Bool.not_false, and_self, ↓reduceIte]
  set c₃ := slideInv2RCA.step c₂
  have h4 : ∀ m : ℤ, flipParRCA.step c₃ m =
      ((c (m - 1)).1, (c (m + 1)).2.1, !(c m).2.2.1, (c m).2.2.2) := fun m => by
    unfold flipParRCA; simp only [OneDimRCA.step_def]
    simp only [Fin.isValue, Fin.val_zero, Nat.cast_zero, add_zero, sub_zero]
    rw [h3 m]
  rw [strobeLiftRCA_step, h4 i]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  dsimp only
  exact congrArg (fun f => strobeRCA.step f i) (funext fun j => by rw [h4 j])

/-- Multi-step dark sliding lemma: `r` consecutive non-top-lit steps shift `top` by `-r`, `bot` by
`+r`, flip `par` by `r % 2`, and advance `st` by `r` steps. -/
private theorem dimReduxRCA_dark_run {S : Type} (B : Equiv.Perm (S × S × S × S))
    (c : ℤ → DimReduxCell S) (r : ℕ)
    (hdark : ∀ s < r, ∀ i : ℤ, (strobeRCA.step^[s] (fun j => (c j).2.2.2) i).isTopLit = false) :
    ∀ i : ℤ,
      (dimReduxRCA B).step^[r] c i =
        ((c (i - r)).1, (c (i + r)).2.1,
         xor (c i).2.2.1 (decide (r % 2 = 1)),
         strobeRCA.step^[r] (fun j => (c j).2.2.2) i) := by
  induction r with
  | zero => intro i; simp
  | succ r ih =>
    have hprev := ih (fun s hs => hdark s (by omega))
    intro i
    rw [Function.iterate_succ_apply']
    have hst : ∀ j : ℤ, ((dimReduxRCA B).step^[r] c j).2.2.2.isTopLit = false := fun j => by
      rw [hprev j]; exact hdark r (by omega) j
    rw [dimReduxRCA_step_dark B _ hst i, hprev (i - 1), hprev (i + 1), hprev i]
    have hst_fn : (fun j => ((dimReduxRCA B).step^[r] c j).2.2.2) =
        strobeRCA.step^[r] (fun j => (c j).2.2.2) := funext fun j => by rw [hprev j]
    rw [hst_fn, ← Function.iterate_succ_apply' strobeRCA.step r]
    refine Prod.ext (congrArg (fun k => (c k).1) (by omega))
      (Prod.ext (congrArg (fun k => (c k).2.1) (by omega)) (Prod.ext ?_ rfl))
    cases (c i).2.2.1 <;> by_cases h : r % 2 = 0 <;>
      simp [h, show (r + 1) % 2 = 1 ↔ r % 2 = 0 by omega, show r % 2 = 1 ↔ ¬r % 2 = 0 by omega]

/-- **Theorem 19 (`thm:dim-redux`)**: Every 2D Margolus-neighborhood reversible cellular automaton
with block bijection `B` over `S` and helical boundary conditions of even circumference `c = 2 * h`
(`h ≥ 1`) is simulated by the fixed unconditionally reversible 1D cellular automaton
`dimReduxRCA B` over `S × S × Bool × StrobeCell` (`O(|S|^2)` states, independent of `c` and `p`),
with `t = h + 1 = c / 2 + 1` steps of the 1D automaton per simulated 2D step.
Moreover, if the initial 2D configuration is spatially repeating with any even period `p` such that
`h + 1 ≤ 3 * p` (in particular any even toroidal period `p > 2 * h`), the 1D automaton preserves
periodic boundary conditions of the same period `p`. -/
public theorem thm_dim_redux {S : Type} (B : Equiv.Perm (S × S × S × S))
    {h p : ℕ} (hh : 1 ≤ h) (hp1 : 1 ≤ p) (hpt : h + 1 ≤ 3 * p)
    (g₀ : ℤ → S × S) :
    let t := h + 1
    let s₀ := repeatPat (strobePattern p t) strobeDefault
    let c₀ : ℤ → DimReduxCell S := fun i => ((g₀ i).1, (g₀ i).2, decide (i % 2 = 0), s₀ i)
    (∀ m : ℕ, ∀ i : ℤ,
      let g := helicalMargolusRun B (2 * h) false m g₀
      if m % 2 = 0 then
        ((dimReduxRCA B).step^[m * t] c₀ i).1 = (g i).1 ∧
        ((dimReduxRCA B).step^[m * t] c₀ i).2.1 = (g i).2
      else
        ((dimReduxRCA B).step^[m * t] c₀ i).1 = (g (i - h)).2 ∧
        ((dimReduxRCA B).step^[m * t] c₀ i).2.1 = (g (i + h)).1) ∧
    (p % 2 = 0 → SpatiallyRepeating p g₀ →
      ∀ n : ℕ, SpatiallyRepeating p ((dimReduxRCA B).step^[n] c₀)) := by
  intro t s₀ c₀
  have ht1 : 1 < t := by omega
  have hst := lem_strobe_automaton hp1 ht1 hpt
  have hdark_tail : ∀ s < h, ∀ i : ℤ,
      (strobeRCA.step^[s] (strobeRCA.step s₀) i).isTopLit = false := by
    intro s hs i
    rw [← Function.iterate_succ_apply strobeRCA.step s s₀, hst.2.2 (s + 1) i]
    have hne : (s + 1) % t ≠ 0 := by
      rw [Nat.mod_eq_of_lt (by omega : s + 1 < t)]; omega
    simp [hne]
  have hst_cycle : strobeRCA.step^[h] (strobeRCA.step s₀) = s₀ := by
    rw [← Function.iterate_succ_apply strobeRCA.step h s₀]
    simpa [t] using hst.2.1 0
  have hinv : ∀ m : ℕ, ∀ i : ℤ,
      let g := helicalMargolusRun B (2 * h) false m g₀
      (dimReduxRCA B).step^[m * t] c₀ i =
        if m % 2 = 0 then
          ((g i).1, (g i).2, decide (i % 2 = 0), s₀ i)
        else
          ((g (i - h)).2, (g (i + h)).1, xor (decide (i % 2 = 0)) (decide (t % 2 = 1)), s₀ i) := by
    intro m
    induction m with
    | zero => intro i; simp [c₀, helicalMargolusRun]
    | succ m ih =>
      intro i
      rw [show (m + 1) * t = t + m * t by ring, Function.iterate_add_apply,
          show t = h + 1 by rfl, Function.iterate_add_apply, Function.iterate_one]
      set cm := (dimReduxRCA B).step^[m * t] c₀
      set gm := helicalMargolusRun B (2 * h) false m g₀
      have hgm_succ : helicalMargolusRun B (2 * h) false (m + 1) g₀ =
          helicalMargolusStep B (2 * h) (decide (m % 2 = 1)) gm := by
        simpa using helicalMargolusRun_succ_right B (2 * h) false m g₀
      have hcm_lit : ∀ j : ℤ, (cm j).2.2.2.isTopLit = true := fun j => by
        have h0 := ih j; dsimp only at h0
        have hstj : (cm j).2.2.2 = s₀ j := by rw [h0]; split_ifs <;> rfl
        rw [hstj]
        simpa using hst.2.2 0 j
      have hcm_st : (fun j => (cm j).2.2.2) = s₀ := funext fun j => by
        have h0 := ih j; dsimp only at h0; rw [h0]; split_ifs <;> rfl
      by_cases hm : m % 2 = 0
      · -- Even `m` → odd `m + 1`: simulate Phase `false`!
        have hm1 : (m + 1) % 2 = 1 := by omega
        have hcm_eq : ∀ j : ℤ, cm j = ((gm j).1, (gm j).2, decide (j % 2 = 0), s₀ j) := fun j => by
          simpa [cm, gm, hm] using ih j
        have hstep1 : ∀ j : ℤ, (dimReduxRCA B).step cm j =
            ((helicalMargolusStep B (2 * h) false gm j).2,
             (helicalMargolusStep B (2 * h) false gm j).1,
             !decide (j % 2 = 0),
             strobeRCA.step s₀ j) := by
          intro j
          rw [dimReduxRCA_step_lit B cm hcm_lit false (fun k => by rw [hcm_eq k]; simp) j]
          rw [hcm_st, hcm_eq (j - 1), hcm_eq j, hcm_eq (j + 1)]
          unfold helicalMargolusStep
          by_cases hj : j % 2 = 0 <;> simp [hj]
        have hstep1_st : (fun j => ((dimReduxRCA B).step cm j).2.2.2) = strobeRCA.step s₀ :=
          funext fun j => by rw [hstep1 j]
        have hrun := dimReduxRCA_dark_run B ((dimReduxRCA B).step cm) h
          (fun s hs j => by rw [hstep1_st]; exact hdark_tail s hs j) i
        rw [hrun, hstep1 (i - h), hstep1 (i + h), hstep1 i, hstep1_st, hst_cycle]
        simp only [hm1, Nat.one_ne_zero, ↓reduceIte, hgm_succ, show m % 2 ≠
          1 by omega, decide_false]
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
        have ht_mod : decide (t % 2 = 1) = decide (h % 2 = 0) := by
          dsimp only [t]; simp only [decide_eq_decide]; omega
        have hh_mod : decide (h % 2 = 1) = !decide (h % 2 = 0) := by
          by_cases hh2 : h % 2 = 0 <;> simp [hh2, show h % 2 = 1 ↔ ¬h % 2 = 0 by omega]
        rw [ht_mod, hh_mod]
        cases decide (i % 2 = 0) <;> cases decide (h % 2 = 0) <;> rfl
      · -- Odd `m` → even `m + 1`: simulate Phase `true`!
        have hm_odd : m % 2 = 1 := by omega
        have hm1 : (m + 1) % 2 = 0 := by omega
        have hcm_eq : ∀ j : ℤ, cm j =
            ((gm (j - h)).2, (gm (j + h)).1, xor (decide (j % 2 = 0)) (decide (t % 2 = 1)), s₀ j) :=
          fun j => by simpa [cm, gm, hm] using ih j
        have hstep1 : ∀ j : ℤ, (dimReduxRCA B).step cm j =
            ((helicalMargolusStep B (2 * h) true gm (j + h)).1,
             (helicalMargolusStep B (2 * h) true gm (j - h)).2,
             !(xor (decide (j % 2 = 0)) (decide (t % 2 = 1))),
             strobeRCA.step s₀ j) := by
          intro j
          rw [dimReduxRCA_step_lit B cm hcm_lit (decide (t % 2 = 1))
            (fun k => by rw [hcm_eq k]) j]
          rw [hcm_st, hcm_eq (j - 1), hcm_eq j, hcm_eq (j + 1)]
          unfold helicalMargolusStep
          have hpar_eq : xor (decide (j % 2 = 0)) (decide (t % 2 = 1)) =
              decide ((j - h) % 2 = 1) := by
            have ht_mod : decide (t % 2 = 1) = decide (h % 2 = 0) := by
              dsimp only [t]; simp only [decide_eq_decide]; omega
            rw [ht_mod]
            by_cases hj : j % 2 = 0 <;> by_cases hh2 : h % 2 = 0 <;>
              simp [hj, hh2, show (j - (h : ℤ)) % 2 = 1 ↔ ¬(j % 2 = 0 ↔ h % 2 = 0) by omega]
          have hpar_eq2 : ((j + (h : ℤ)) % 2 = 1) ↔ ((j - (h : ℤ)) % 2 = 1) := by omega
          rw [hpar_eq]
          by_cases hodd : (j - (h : ℤ)) % 2 = 1
          · have hodd2 : (j + (h : ℤ)) % 2 = 1 := hpar_eq2.mpr hodd
            simp only [hodd, hodd2, decide_true, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
            have ha : j + (h : ℤ) - ((2 * h : ℕ) : ℤ) = j - h := by omega
            have hc : j + (h : ℤ) + 1 = j + 1 + h := by omega
            have hd : j - (h : ℤ) + 1 = j + 1 - h := by omega
            have he : j - (h : ℤ) + ((2 * h : ℕ) : ℤ) = j + h := by omega
            have hf : j + 1 - (h : ℤ) + ((2 * h : ℕ) : ℤ) = j + 1 + h := by omega
            simp only [ha, hc, hd, he, hf]
          · have hev2 : ¬((j + (h : ℤ)) % 2 = 1) := fun h => hodd (hpar_eq2.mp h)
            simp only [hodd, hev2, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
            have hb : j + (h : ℤ) - ((2 * h : ℕ) : ℤ) = j - h := by omega
            have hc : j + (h : ℤ) - 1 = j - 1 + h := by omega
            have hd : j - (h : ℤ) - 1 = j - 1 - h := by omega
            have he : j - 1 - (h : ℤ) + ((2 * h : ℕ) : ℤ) = j - 1 + h := by omega
            have hf : j - (h : ℤ) + ((2 * h : ℕ) : ℤ) = j + h := by omega
            simp only [hb, hc, hd, he, hf]
        have hstep1_st : (fun j => ((dimReduxRCA B).step cm j).2.2.2) = strobeRCA.step s₀ :=
          funext fun j => by rw [hstep1 j]
        have hrun := dimReduxRCA_dark_run B ((dimReduxRCA B).step cm) h
          (fun s hs j => by rw [hstep1_st]; exact hdark_tail s hs j) i
        rw [hrun, hstep1 (i - h), hstep1 (i + h), hstep1 i, hstep1_st, hst_cycle]
        simp only [hm1, ↓reduceIte, hgm_succ, hm_odd, decide_true]
        have ha : i - (h : ℤ) + h = i := by omega
        have hb : i + (h : ℤ) - h = i := by omega
        rw [ha, hb]
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
        have ht_mod : decide (t % 2 = 1) = decide (h % 2 = 0) := by
          dsimp only [t]; simp only [decide_eq_decide]; omega
        have hh_mod : decide (h % 2 = 1) = !decide (h % 2 = 0) := by
          by_cases hh2 : h % 2 = 0 <;> simp [hh2, show h % 2 = 1 ↔ ¬h % 2 = 0 by omega]
        rw [ht_mod, hh_mod]
        cases decide (i % 2 = 0) <;> cases decide (h % 2 = 0) <;> rfl
  refine ⟨fun m i => ?_, fun hpeven hg0 n => ?_⟩
  · have hm := hinv m i
    dsimp only at hm
    by_cases h : m % 2 = 0 <;> simp [h, hm]
  · apply (dimReduxRCA B).iterate_spatiallyRepeating
    intro i
    have hs_per : SpatiallyRepeating p s₀ := by
      simpa [length_strobePattern] using
        repeatPat_spatiallyRepeating (strobePattern p t) strobeDefault
    have hpar_per : decide ((i + (p : ℤ)) % 2 = 0) = decide (i % 2 = 0) := by
      rw [show (i + (p : ℤ)) % 2 = i % 2 by omega]
    dsimp only [c₀]
    rw [hg0 i, hpar_per, hs_per i]

end Papers.arxiv_2112_11607
