module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pranav Avadhanam, Siddhartha G. Jena,
   "Restricted Positional Games", arXiv:2108.12839 (v1), https://arxiv.org/abs/2108.12839.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PositionalGame.GeometricLine
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2108_12839.RestrictedGame

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod

/-!
# Multidimensional Connect-Tac-Toe, Play Enumeration, and Terminal Positions

Formalization of $n^d$ Connect-Tac-Toe (`C2T`) and its comparison with $n^d$ Tic-Tac-Toe (`3T`) on
the hypercube board $[n]^d$ (`arXiv:2108.12839v1`, Sections 2 and 3), including generalized
columns and layers, the gravity-restricted move availability set, the $3^3$ worked partial play,
the exact multinomial play-count identity $|\mathrm{Pl}_{\mathrm{C2T}}(n, d)| =
(n^d)! / (n!)^{n^{d-1}}$, and strict inclusion of terminal positions for $n, d > 1$.

## Main declarations

- `Papers.arxiv_2108_12839.colProj`, `Papers.arxiv_2108_12839.vertCoord`,
  `Papers.arxiv_2108_12839.colVertEquiv`
- `Papers.arxiv_2108_12839.gridColumn`, `Papers.arxiv_2108_12839.card_gridColumn`,
  `Papers.arxiv_2108_12839.disjoint_gridColumn`, `Papers.arxiv_2108_12839.biUnion_gridColumn`
- `Papers.arxiv_2108_12839.gridLayer`, `Papers.arxiv_2108_12839.card_gridLayer`,
  `Papers.arxiv_2108_12839.disjoint_gridLayer`, `Papers.arxiv_2108_12839.biUnion_gridLayer`,
  `Papers.arxiv_2108_12839.gridColumn_inter_gridLayer`
- `Papers.arxiv_2108_12839.connectTacToeAvailableSet`,
  `Papers.arxiv_2108_12839.mem_connectTacToeAvailableSet_iff`,
  `Papers.arxiv_2108_12839.connectTacToeAvailableSet_empty`,
  `Papers.arxiv_2108_12839.card_gridColumn_inter_connectTacToeAvailableSet_le_one`,
  `Papers.arxiv_2108_12839.gridColumn_inter_connectTacToeAvailableSet_eq_empty_iff_subset`
- `Papers.arxiv_2108_12839.ticTacToeGame`, `Papers.arxiv_2108_12839.connectTacToeGame`
- `Papers.arxiv_2108_12839.p33`,
  `Papers.arxiv_2108_12839.isValidPartialPlay_connectTacToeGame_p33`,
  `Papers.arxiv_2108_12839.gridColumn_zero_inter_available_p33`,
  `Papers.arxiv_2108_12839.card_available_connectTacToeGame_p33`
- `Papers.arxiv_2108_12839.plays_connectTacToeGame_subset`,
  `Papers.arxiv_2108_12839.card_plays_ticTacToeGame`,
  `Papers.arxiv_2108_12839.isValidPartialPlay_connectTacToeGame_iff`,
  `Papers.arxiv_2108_12839.isValidPlay_connectTacToeGame_iff`,
  `Papers.arxiv_2108_12839.card_plays_connectTacToeGame_mul`,
  `Papers.arxiv_2108_12839.card_plays_connectTacToeGame`,
  `Papers.arxiv_2108_12839.card_plays_connectTacToeGame_eq_div_factorial`,
  `Papers.arxiv_2108_12839.card_plays_connectTacToeGame_eq_multinomial`
- `Papers.arxiv_2108_12839.mem_terminalPositions_ticTacToeGame_iff`,
  `Papers.arxiv_2108_12839.card_terminalPositions_ticTacToeGame`,
  `Papers.arxiv_2108_12839.terminalPositions_connectTacToeGame_subset`,
  `Papers.arxiv_2108_12839.notMem_terminalPositions_connectTacToeGame_of_bottom_false`,
  `Papers.arxiv_2108_12839.exists_isHalvingColoring_bottom_false`,
  `Papers.arxiv_2108_12839.card_terminalPositions_connectTacToeGame_lt`

## Source correspondence

- `arXiv:2108.12839v1`, Section 2 (`main.tex`, lines 42–55): Connect-Tac-Toe definition, columns,
  available-move set $\mathcal{A}$, and $3^3$ worked partial play (Figure 2).
- `arXiv:2108.12839v1`, Section 3 (`main.tex`, lines 56–69): restricted vs. unrestricted play sets,
  play-count lemma $|\mathrm{Pl}_{\mathrm{C2T}}(n, d)| = |\mathrm{Pl}_{\mathrm{3T}}(n, d)| /
  (n!)^{n^{d-1}}$, layers $L_i$, and strict terminal-position inequality
  $|\mathrm{TP}_{\mathrm{C2T}}(n, d)| < |\mathrm{TP}_{\mathrm{3T}}(n, d)|$ for $n, d > 1$.
-/

@[expose] public section

namespace Papers.arxiv_2108_12839

open Combinatorics

/-! ### Columns, Layers, and Coordinate Decomposition -/

section Coordinates

/-- Horizontal projection $[n]^d \to [n]^{d-1}$ onto the first $d - 1$ coordinates. -/
def colProj {n d : ℕ} (x : Fin d → Fin n) (j : Fin (d - 1)) : Fin n := x ⟨j.1, by omega⟩
/-- Definitional unfolding of `Papers.arxiv_2108_12839.colProj`. -/
lemma colProj_def {n d : ℕ} (x : Fin d → Fin n) :
    colProj x = fun j : Fin (d - 1) ↦ x ⟨j.1, by omega⟩ := rfl
@[simp, grind =] lemma colProj_apply {n d : ℕ} (x : Fin d → Fin n) (j : Fin (d - 1)) :
    colProj x j = x ⟨j.1, by omega⟩ := rfl

/-- Vertical ($d$-th) coordinate $x_d \in [n]$ of a vertex $x \in [n]^d$ for $d \ge 1$. -/
def vertCoord {n d : ℕ} (hd : 1 ≤ d) (x : Fin d → Fin n) : Fin n := x ⟨d - 1, by omega⟩
/-- Definitional unfolding of `Papers.arxiv_2108_12839.vertCoord`. -/
lemma vertCoord_def {n d : ℕ} (hd : 1 ≤ d) (x : Fin d → Fin n) :
    vertCoord hd x = x ⟨d - 1, by omega⟩ := rfl

/-- Coordinate decomposition equivalence $[n]^{d-1} \times [n] \simeq [n]^d$ splitting a vertex into
its horizontal column base and vertical coordinate for $d \ge 1$. -/
def colVertEquiv {n d : ℕ} (hd : 1 ≤ d) : ((Fin (d - 1) → Fin n) × Fin n) ≃ (Fin d → Fin n) where
  toFun uk j := if h : j.1 < d - 1 then uk.1 ⟨j.1, h⟩ else uk.2
  invFun x := (colProj x, vertCoord hd x)
  left_inv := fun ⟨u, k⟩ ↦ Prod.ext
    (funext fun j ↦ by simp [colProj_apply, j.2]) (by simp [vertCoord_def])
  right_inv x := by
    funext j; simp only [colProj_apply, vertCoord_def]
    split_ifs with h
    · rfl
    · congr 1; ext; dsimp; omega
/-- Coordinate evaluation of `Papers.arxiv_2108_12839.colVertEquiv`. -/
lemma colVertEquiv_apply {n d : ℕ} (hd : 1 ≤ d) (uk : (Fin (d - 1) → Fin n) × Fin n) (j : Fin d) :
    colVertEquiv hd uk j = if h : j.1 < d - 1 then uk.1 ⟨j.1, h⟩ else uk.2 := rfl
@[simp, grind =] lemma colVertEquiv_symm_apply {n d : ℕ} (hd : 1 ≤ d) (x : Fin d → Fin n) :
    (colVertEquiv hd).symm x = (colProj x, vertCoord hd x) := rfl
@[simp, grind =] lemma colProj_colVertEquiv {n d : ℕ} (hd : 1 ≤ d) (u : Fin (d - 1) → Fin n)
    (k : Fin n) : colProj (colVertEquiv hd (u, k)) = u :=
  congr_arg Prod.fst ((colVertEquiv hd).symm_apply_apply (u, k))
@[simp, grind =] lemma vertCoord_colVertEquiv {n d : ℕ} (hd : 1 ≤ d) (u : Fin (d - 1) → Fin n)
    (k : Fin n) : vertCoord hd (colVertEquiv hd (u, k)) = k :=
  congr_arg Prod.snd ((colVertEquiv hd).symm_apply_apply (u, k))
@[simp] lemma colVertEquiv_colProj_vertCoord {n d : ℕ} (hd : 1 ≤ d) (x : Fin d → Fin n) :
    colVertEquiv hd (colProj x, vertCoord hd x) = x :=
  (colVertEquiv hd).apply_symm_apply x

/-- Generalized vertical column $\mathbf{c}_u = \{(u_1, \dots, u_{d-1}, k) : k \in [n]\}$ in
$[n]^d$ over horizontal base $u \in [n]^{d-1}$. -/
def gridColumn {n d : ℕ} (u : Fin (d - 1) → Fin n) : Finset (Fin d → Fin n) :=
  Finset.univ.filter (fun x ↦ colProj x = u)
/-- Definitional unfolding of `Papers.arxiv_2108_12839.gridColumn`. -/
lemma gridColumn_def {n d : ℕ} (u : Fin (d - 1) → Fin n) :
    gridColumn u = Finset.univ.filter (fun x ↦ colProj x = u) := rfl
@[simp, grind =] lemma mem_gridColumn {n d : ℕ} {u : Fin (d - 1) → Fin n} {x : Fin d → Fin n} :
    x ∈ gridColumn u ↔ colProj x = u := by simp [gridColumn]

/-- For $d \ge 1$, every generalized column in $[n]^d$ has cardinality $n$. -/
theorem card_gridColumn {n d : ℕ} (hd : 1 ≤ d) (u : Fin (d - 1) → Fin n) :
    (gridColumn (n := n) (d := d) u).card = n := by
  have hImg : gridColumn (d := d) u =
      Finset.univ.image (fun k : Fin n ↦ colVertEquiv hd (u, k)) := by
    ext x
    simp only [mem_gridColumn, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun hx ↦ ⟨vertCoord hd x, ?_⟩, fun ⟨k, hk⟩ ↦ hk ▸ colProj_colVertEquiv hd u k⟩
    rw [← hx, colVertEquiv_colProj_vertCoord]
  rw [hImg, Finset.card_image_of_injective, Finset.card_fin]
  intro k₁ k₂ hEq
  simpa using congr_arg (vertCoord hd) hEq

/-- Distinct horizontal bases determine disjoint vertical columns in $[n]^d$. -/
theorem disjoint_gridColumn {n d : ℕ} {u v : Fin (d - 1) → Fin n} (huv : u ≠ v) :
    Disjoint (gridColumn (d := d) u) (gridColumn (d := d) v) :=
  Finset.disjoint_left.mpr fun _ hxu hxv ↦
    huv ((mem_gridColumn.mp hxu).symm.trans (mem_gridColumn.mp hxv))

/-- The $n^{d-1}$ generalized columns partition the board $[n]^d$. -/
theorem biUnion_gridColumn (n d : ℕ) :
    (Finset.univ : Finset (Fin (d - 1) → Fin n)).biUnion (gridColumn (d := d)) = Finset.univ := by
  ext x; simp

/-- Horizontal layer $L_i = \{x \in [n]^d : x_d = i\}$ at vertical height $i \in [n]$ for
$d \ge 1$. -/
def gridLayer {n d : ℕ} (hd : 1 ≤ d) (i : Fin n) : Finset (Fin d → Fin n) :=
  Finset.univ.filter (fun x ↦ vertCoord hd x = i)
/-- Definitional unfolding of `Papers.arxiv_2108_12839.gridLayer`. -/
lemma gridLayer_def {n d : ℕ} (hd : 1 ≤ d) (i : Fin n) :
    gridLayer hd i = Finset.univ.filter (fun x ↦ vertCoord hd x = i) := rfl
@[simp, grind =] lemma mem_gridLayer {n d : ℕ} (hd : 1 ≤ d) {i : Fin n} {x : Fin d → Fin n} :
    x ∈ gridLayer hd i ↔ vertCoord hd x = i := by simp [gridLayer]

/-- For $d \ge 1$, every horizontal layer $L_i$ in $[n]^d$ has cardinality $n^{d-1}$. -/
theorem card_gridLayer {n d : ℕ} (hd : 1 ≤ d) (i : Fin n) :
    (gridLayer hd i).card = n ^ (d - 1) := by
  have hImg : gridLayer hd i =
      Finset.univ.image (fun u : Fin (d - 1) → Fin n ↦ colVertEquiv hd (u, i)) := by
    ext x
    simp only [mem_gridLayer, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun hx ↦ ⟨colProj x, ?_⟩, fun ⟨u, hu⟩ ↦ hu ▸ vertCoord_colVertEquiv hd u i⟩
    rw [← hx, colVertEquiv_colProj_vertCoord]
  rw [hImg, Finset.card_image_of_injective]
  · simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  · intro u₁ u₂ hEq
    simpa using congr_arg colProj hEq

/-- Distinct vertical heights determine disjoint horizontal layers in $[n]^d$. -/
theorem disjoint_gridLayer {n d : ℕ} (hd : 1 ≤ d) {i j : Fin n} (hij : i ≠ j) :
    Disjoint (gridLayer hd i) (gridLayer hd j) :=
  Finset.disjoint_left.mpr fun _ hxi hxj ↦
    hij (((mem_gridLayer hd).mp hxi).symm.trans ((mem_gridLayer hd).mp hxj))

/-- For $d \ge 1$, the $n$ horizontal layers partition the board $[n]^d$. -/
theorem biUnion_gridLayer {n d : ℕ} (hd : 1 ≤ d) :
    (Finset.univ : Finset (Fin n)).biUnion (gridLayer hd) = Finset.univ := by
  ext x; simp

/-- Every column $\mathbf{c}_u$ and layer $L_i$ intersect in the unique vertex
`colVertEquiv hd (u, i)`. -/
theorem gridColumn_inter_gridLayer {n d : ℕ} (hd : 1 ≤ d) (u : Fin (d - 1) → Fin n) (i : Fin n) :
    gridColumn u ∩ gridLayer hd i = {colVertEquiv hd (u, i)} := by
  ext x
  simp only [Finset.mem_inter, mem_gridColumn, mem_gridLayer, Finset.mem_singleton]
  refine ⟨fun ⟨hcol, hvert⟩ ↦ ?_, fun hEq ↦ ?_⟩
  · rw [← hcol, ← hvert, colVertEquiv_colProj_vertCoord]
  · rw [hEq]
    exact ⟨colProj_colVertEquiv hd u i, vertCoord_colVertEquiv hd u i⟩

end Coordinates

/-! ### Connect-Tac-Toe Available Moves and Game Instances -/

section AvailableMovesAndGames

/-- Gravity-restricted set $\mathcal{A}(P)$ of available next moves in $[n]^d$ given previously
claimed vertices $P$: for $d \ge 1$, the unclaimed vertices attaining the minimum vertical
coordinate among unclaimed vertices in their column (and `[n]^0 \ P` for $d = 0$). -/
def connectTacToeAvailableSet {n d : ℕ} (P : Finset (Fin d → Fin n)) : Finset (Fin d → Fin n) :=
  if h : 1 ≤ d then
    (Finset.univ \ P).filter fun a ↦
      ∃ u : Fin (d - 1) → Fin n, a ∈ gridColumn u ∧
        ∀ c ∈ gridColumn u ∩ (Finset.univ \ P), vertCoord h a ≤ vertCoord h c
  else Finset.univ \ P

/-- Definitional unfolding of `Papers.arxiv_2108_12839.connectTacToeAvailableSet`. -/
lemma connectTacToeAvailableSet_def {n d : ℕ} (P : Finset (Fin d → Fin n)) :
    connectTacToeAvailableSet P =
      if h : 1 ≤ d then
        (Finset.univ \ P).filter fun a ↦
          ∃ u : Fin (d - 1) → Fin n, a ∈ gridColumn u ∧
            ∀ c ∈ gridColumn u ∩ (Finset.univ \ P), vertCoord h a ≤ vertCoord h c
      else Finset.univ \ P := rfl
@[simp] lemma connectTacToeAvailableSet_zero {n : ℕ} (P : Finset (Fin 0 → Fin n)) :
    connectTacToeAvailableSet P = Finset.univ \ P := rfl
/-- Every vertex in `connectTacToeAvailableSet P` belongs to `Finset.univ \ P`. -/
lemma connectTacToeAvailableSet_subset_sdiff {n d : ℕ} (P : Finset (Fin d → Fin n)) :
    connectTacToeAvailableSet P ⊆ Finset.univ \ P := by
  rw [connectTacToeAvailableSet_def]; split_ifs
  · exact Finset.filter_subset _ _
  · exact Finset.Subset.refl _

/-- For $d \ge 1$, a vertex $a \in [n]^d$ is available in Connect-Tac-Toe after claimed set $P$ if
and only if $a \notin P$ and every strictly lower vertex in $a$'s column already lies in $P$. -/
theorem mem_connectTacToeAvailableSet_iff {n d : ℕ} (hd : 1 ≤ d)
    {P : Finset (Fin d → Fin n)} {a : Fin d → Fin n} :
    a ∈ connectTacToeAvailableSet P ↔
      a ∉ P ∧ ∀ k : Fin n, k < vertCoord hd a → colVertEquiv hd (colProj a, k) ∈ P := by
  rw [connectTacToeAvailableSet_def]
  simp only [hd, ↓reduceDIte, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
    mem_gridColumn, exists_eq_left', Finset.mem_inter]
  refine and_congr_right fun _ ↦ ⟨fun hMin k hk ↦ ?_, fun hLow c ⟨hcCol, hcNotP⟩ ↦ ?_⟩
  · by_contra hkNotP
    have hLe := hMin (colVertEquiv hd (colProj a, k))
      ⟨colProj_colVertEquiv hd (colProj a) k, hkNotP⟩
    rw [vertCoord_colVertEquiv] at hLe
    exact hk.not_ge hLe
  · by_contra hNotLe
    have hLt : vertCoord hd c < vertCoord hd a := lt_of_not_ge hNotLe
    have hcMem := hLow (vertCoord hd c) hLt
    rw [← hcCol, colVertEquiv_colProj_vertCoord] at hcMem
    exact hcNotP hcMem

/-- At the start of play ($P = \emptyset$) for $n, d \ge 1$, the Connect-Tac-Toe available set is
the bottom horizontal layer $L_1$ (`gridLayer hd ⟨0, hn⟩`). -/
theorem connectTacToeAvailableSet_empty {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    connectTacToeAvailableSet (n := n) (d := d) ∅ = gridLayer hd ⟨0, hn⟩ := by
  ext a
  rw [mem_connectTacToeAvailableSet_iff hd, mem_gridLayer]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun hEq ↦ ⟨Finset.notMem_empty a, fun k hk ↦ ?_⟩⟩
  · by_contra hNe
    have hPos : (⟨0, hn⟩ : Fin n) < vertCoord hd a :=
      Fin.lt_def.mpr (Nat.pos_of_ne_zero fun hVal ↦ hNe (Fin.ext hVal))
    exact Finset.notMem_empty _ (h ⟨0, hn⟩ hPos)
  · rw [hEq] at hk
    exact absurd (Fin.lt_def.mp hk) (Nat.not_lt_zero _)

/-- For $d \ge 1$, every column contains at most one available vertex of Connect-Tac-Toe. -/
theorem card_gridColumn_inter_connectTacToeAvailableSet_le_one {n d : ℕ} (hd : 1 ≤ d)
    (u : Fin (d - 1) → Fin n) (P : Finset (Fin d → Fin n)) :
    (gridColumn u ∩ connectTacToeAvailableSet P).card ≤ 1 := by
  refine Finset.card_le_one_iff.mpr fun {a b} ha hb ↦ ?_
  obtain ⟨haCol, haAv⟩ := Finset.mem_inter.mp ha
  obtain ⟨hbCol, hbAv⟩ := Finset.mem_inter.mp hb
  rw [mem_gridColumn] at haCol hbCol
  obtain ⟨haNotP, haLow⟩ := (mem_connectTacToeAvailableSet_iff hd).mp haAv
  obtain ⟨hbNotP, hbLow⟩ := (mem_connectTacToeAvailableSet_iff hd).mp hbAv
  rcases lt_trichotomy (vertCoord hd a) (vertCoord hd b) with hlt | hEq | hgt
  · exfalso
    have haInP := hbLow (vertCoord hd a) hlt
    rw [hbCol, ← haCol, colVertEquiv_colProj_vertCoord] at haInP
    exact haNotP haInP
  · rw [← colVertEquiv_colProj_vertCoord hd a, ← colVertEquiv_colProj_vertCoord hd b,
      haCol, hbCol, hEq]
  · exfalso
    have hbInP := haLow (vertCoord hd b) hgt
    rw [haCol, ← hbCol, colVertEquiv_colProj_vertCoord] at hbInP
    exact hbNotP hbInP

/-- For $d \ge 1$, a column contains no available vertex of Connect-Tac-Toe if and only if all of
its vertices have already been claimed. -/
theorem gridColumn_inter_connectTacToeAvailableSet_eq_empty_iff_subset {n d : ℕ} (hd : 1 ≤ d)
    (u : Fin (d - 1) → Fin n) (P : Finset (Fin d → Fin n)) :
    gridColumn u ∩ connectTacToeAvailableSet P = ∅ ↔ gridColumn u ⊆ P := by
  refine ⟨fun hEmpty x hxCol ↦ ?_, fun hSub ↦ Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
  · by_contra hxNotP
    let S : Finset (Fin n) := (gridColumn u \ P).image (vertCoord hd)
    have hxDiff : x ∈ gridColumn u \ P := Finset.mem_sdiff.mpr ⟨hxCol, hxNotP⟩
    have hS : S.Nonempty := ⟨vertCoord hd x, Finset.mem_image_of_mem _ hxDiff⟩
    let k₀ : Fin n := S.min' hS
    obtain ⟨a, haDiff, haVert⟩ := Finset.mem_image.mp (S.min'_mem hS)
    obtain ⟨haCol, haNotP⟩ := Finset.mem_sdiff.mp haDiff
    have haColEq : colProj a = u := mem_gridColumn.mp haCol
    have haAv : a ∈ connectTacToeAvailableSet P := by
      rw [mem_connectTacToeAvailableSet_iff hd]
      refine ⟨haNotP, fun k hk ↦ ?_⟩
      by_contra hkNotP
      have hkCol : colVertEquiv hd (colProj a, k) ∈ gridColumn u := by
        rw [mem_gridColumn, colProj_colVertEquiv, haColEq]
      have hkMemS : k ∈ S := by
        rw [← vertCoord_colVertEquiv hd (colProj a) k]
        exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hkCol, hkNotP⟩)
      have hMinLe : k₀ ≤ k := S.min'_le k hkMemS
      rw [haVert] at hk
      exact hk.not_ge hMinLe
    exact Finset.eq_empty_iff_forall_notMem.mp hEmpty a (Finset.mem_inter.mpr ⟨haCol, haAv⟩)
  · obtain ⟨hxCol, hxAv⟩ := Finset.mem_inter.mp hx
    exact ((mem_connectTacToeAvailableSet_iff hd).mp hxAv).1 (hSub hxCol)

/-- The unrestricted $n^d$ Tic-Tac-Toe (`3T`) positional game on $[n]^d$ with geometric lines as
winning sets. -/
noncomputable def ticTacToeGame (n d : ℕ) : RestrictedPositionalGame (Fin d → Fin n) :=
  unrestrictedPositionalGame (Fin d → Fin n) (↑(geometricLines n d))
/-- Definitional unfolding of `Papers.arxiv_2108_12839.ticTacToeGame`. -/
lemma ticTacToeGame_def (n d : ℕ) :
    ticTacToeGame n d = unrestrictedPositionalGame (Fin d → Fin n) (↑(geometricLines n d)) := rfl
@[simp, grind =] lemma winningSets_ticTacToeGame (n d : ℕ) :
    (ticTacToeGame n d).winningSets = ↑(geometricLines n d) := rfl
@[simp, grind =] lemma available_ticTacToeGame (n d : ℕ) (p : List (Fin d → Fin n)) :
    (ticTacToeGame n d).available p = Finset.univ \ p.toFinset := rfl

/-- The gravity-restricted $n^d$ Connect-Tac-Toe (`C2T`) positional game on $[n]^d$ with geometric
lines as winning sets and `connectTacToeAvailableSet` as move availability. -/
noncomputable def connectTacToeGame (n d : ℕ) : RestrictedPositionalGame (Fin d → Fin n) where
  winningSets := ↑(geometricLines n d)
  available p := connectTacToeAvailableSet p.toFinset
  available_notMem p _ hx :=
    List.mem_toFinset.not.mp
      (Finset.mem_sdiff.mp (connectTacToeAvailableSet_subset_sdiff p.toFinset hx)).2
/-- Definitional unfolding of `Papers.arxiv_2108_12839.connectTacToeGame`. -/
lemma connectTacToeGame_def (n d : ℕ) :
    connectTacToeGame n d =
      { winningSets := ↑(geometricLines n d)
        available := fun p ↦ connectTacToeAvailableSet p.toFinset
        available_notMem := fun p _ hx ↦ List.mem_toFinset.not.mp
          (Finset.mem_sdiff.mp (connectTacToeAvailableSet_subset_sdiff p.toFinset hx)).2 } := rfl
@[simp, grind =] lemma winningSets_connectTacToeGame (n d : ℕ) :
    (connectTacToeGame n d).winningSets = ↑(geometricLines n d) := rfl
@[simp, grind =] lemma available_connectTacToeGame (n d : ℕ) (p : List (Fin d → Fin n)) :
    (connectTacToeGame n d).available p = connectTacToeAvailableSet p.toFinset := rfl
/-- At the start of play (`[]`) for $n, d \ge 1$, the available moves in Connect-Tac-Toe form the
bottom layer `gridLayer hd ⟨0, hn⟩`. -/
lemma available_connectTacToeGame_nil {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    (connectTacToeGame n d).available [] = gridLayer hd ⟨0, hn⟩ := by
  simp [connectTacToeAvailableSet_empty hn hd]

end AvailableMovesAndGames

/-! ### Worked $3^3$ Partial Play Example -/

section WorkedExample

/-- The five-move worked partial play `((1,1,1), (1,1,2), (2,2,1), (3,3,1), (1,1,3))` (in $0$-based
coordinates) of the $3^3$ Connect-Tac-Toe game. -/
def p33 : List (Fin 3 → Fin 3) :=
  [![0, 0, 0], ![0, 0, 1], ![1, 1, 0], ![2, 2, 0], ![0, 0, 2]]

/-- Definitional unfolding of `Papers.arxiv_2108_12839.p33`. -/
lemma p33_def : p33 = [![0, 0, 0], ![0, 0, 1], ![1, 1, 0], ![2, 2, 0], ![0, 0, 2]] := rfl

/-- The five-move sequence `p33` is a valid partial play of $3^3$ Connect-Tac-Toe. -/
theorem isValidPartialPlay_connectTacToeGame_p33 :
    (connectTacToeGame 3 3).IsValidPartialPlay p33 := by
  have hStep : ∀ (q : List (Fin 3 → Fin 3)) (m : Fin 3 → Fin 3),
      (connectTacToeGame 3 3).IsValidPartialPlay q →
      (m ∉ q.toFinset ∧ ∀ k : Fin 3, k < vertCoord (by decide : 1 ≤ 3) m →
        colVertEquiv (by decide : 1 ≤ 3) (colProj m, k) ∈ q.toFinset) →
      (connectTacToeGame 3 3).IsValidPartialPlay (q ++ [m]) := fun q m hq hm ↦
    .snoc hq ((available_connectTacToeGame 3 3 q).symm ▸
      (mem_connectTacToeAvailableSet_iff (by decide : 1 ≤ 3)).mpr hm)
  have h1 : (connectTacToeGame 3 3).IsValidPartialPlay [![0, 0, 0]] :=
    hStep [] ![0, 0, 0] .nil (by decide)
  have h2 : (connectTacToeGame 3 3).IsValidPartialPlay [![0, 0, 0], ![0, 0, 1]] :=
    hStep [![0, 0, 0]] ![0, 0, 1] h1 (by decide)
  have h3 : (connectTacToeGame 3 3).IsValidPartialPlay [![0, 0, 0], ![0, 0, 1], ![1, 1, 0]] :=
    hStep [![0, 0, 0], ![0, 0, 1]] ![1, 1, 0] h2 (by decide)
  have h4 : (connectTacToeGame 3 3).IsValidPartialPlay
      [![0, 0, 0], ![0, 0, 1], ![1, 1, 0], ![2, 2, 0]] :=
    hStep [![0, 0, 0], ![0, 0, 1], ![1, 1, 0]] ![2, 2, 0] h3 (by decide)
  exact hStep [![0, 0, 0], ![0, 0, 1], ![1, 1, 0], ![2, 2, 0]] ![0, 0, 2] h4 (by decide)

/-- After `p33`, column $\mathbf{c}_{(1,1)}$ (`gridColumn ![0, 0]`) is completely filled and has no
available move. -/
theorem gridColumn_zero_inter_available_p33 :
    gridColumn ![0, 0] ∩ (connectTacToeGame 3 3).available p33 = ∅ := by
  rw [available_connectTacToeGame,
    gridColumn_inter_connectTacToeAvailableSet_eq_empty_iff_subset (by decide : 1 ≤ 3)]
  decide

/-- After `p33`, exactly $8$ vertices of $[3]^3$ are available (one in each of the $8$ non-full
columns). -/
theorem card_available_connectTacToeGame_p33 :
    ((connectTacToeGame 3 3).available p33).card = 8 := by
  rw [available_connectTacToeGame]
  have hEq : connectTacToeAvailableSet p33.toFinset =
      Finset.univ.filter (fun a : Fin 3 → Fin 3 ↦ a ∉ p33.toFinset ∧
        ∀ k : Fin 3, k < vertCoord (by decide : 1 ≤ 3) a →
          colVertEquiv (by decide : 1 ≤ 3) (colProj a, k) ∈ p33.toFinset) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      mem_connectTacToeAvailableSet_iff (by decide : 1 ≤ 3)]
  rw [hEq]
  decide

end WorkedExample

/-! ### Play Characterizations and Exact Enumeration -/

section PlayCounts

/-- Every valid full play of $n^d$ Connect-Tac-Toe is a valid full play of $n^d$ Tic-Tac-Toe
($\mathrm{Pl}_{\mathrm{C2T}}(n, d) \subseteq \mathrm{Pl}_{\mathrm{3T}}(n, d)$). -/
theorem plays_connectTacToeGame_subset (n d : ℕ) :
    (connectTacToeGame n d).plays ⊆ (ticTacToeGame n d).plays := by
  simpa only [ticTacToeGame_def, winningSets_connectTacToeGame] using
    (connectTacToeGame n d).plays_subset_unrestricted

/-- The number of full plays in $n^d$ Tic-Tac-Toe is $(n^d)!$. -/
theorem card_plays_ticTacToeGame (n d : ℕ) :
    (ticTacToeGame n d).plays.card = (n ^ d).factorial := by
  rw [ticTacToeGame_def, card_plays_unrestrictedPositionalGame, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

private lemma isValidPartialPlay_iff_forall_take {X : Type*} [Fintype X]
    (G : RestrictedPositionalGame X) (p : List X) :
    G.IsValidPartialPlay p ↔ ∀ j : Fin p.length, p[j.1] ∈ G.available (p.take j.1) := by
  induction p using List.reverseRecOn with
  | nil => simp
  | append_singleton q m ih =>
    rw [G.isValidPartialPlay_snoc_iff, ih]
    refine ⟨fun ⟨hq, hm⟩ j ↦ ?_, fun hall ↦ ⟨fun i ↦ ?_, ?_⟩⟩
    · have hjLen : j.1 < q.length + 1 := by simpa using j.2
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjLen with hlt | hEq
      · simpa only [List.getElem_append_left hlt,
          List.take_append_of_le_length (Nat.le_of_lt hlt)] using hq ⟨j.1, hlt⟩
      · simpa only [hEq, List.getElem_append_right (le_refl q.length), Nat.sub_self,
          List.getElem_singleton, List.take_left] using hm
    · have hi : i.1 < (q ++ [m]).length := by simp [Nat.lt_succ_of_lt i.2]
      simpa only [List.getElem_append_left i.2,
        List.take_append_of_le_length (Nat.le_of_lt i.2)] using hall ⟨i.1, hi⟩
    · have hmIdx : q.length < (q ++ [m]).length := by simp
      simpa only [List.getElem_append_right (le_refl q.length), Nat.sub_self,
        List.getElem_singleton, List.take_left] using hall ⟨q.length, hmIdx⟩

/-- For $d \ge 1$, a move sequence $p$ is a valid partial play of $n^d$ Connect-Tac-Toe if and only
if $p$ is duplicate-free and every strictly lower vertex in the column of $p[j]$ appears at some
earlier index $i < j$. -/
theorem isValidPartialPlay_connectTacToeGame_iff {n d : ℕ} (hd : 1 ≤ d)
    {p : List (Fin d → Fin n)} :
    (connectTacToeGame n d).IsValidPartialPlay p ↔
      p.Nodup ∧ ∀ (j : Fin p.length) (k : Fin n), k < vertCoord hd p[j.1] →
        ∃ i : Fin p.length, i < j ∧ p[i.1] = colVertEquiv hd (colProj p[j.1], k) := by
  refine ⟨fun hp ↦ ⟨hp.nodup, fun j k hk ↦ ?_⟩, fun ⟨hnd, hLow⟩ ↦ ?_⟩
  · have hj := (isValidPartialPlay_iff_forall_take (connectTacToeGame n d) p).mp hp j
    rw [available_connectTacToeGame, mem_connectTacToeAvailableSet_iff hd] at hj
    have hMemTake : colVertEquiv hd (colProj p[j.1], k) ∈ p.take j.1 :=
      List.mem_toFinset.mp (hj.2 k hk)
    obtain ⟨i, hiLen, hiEq⟩ := List.mem_iff_getElem.mp hMemTake
    rw [List.length_take] at hiLen
    have hiLtJ : i < j.1 := Nat.lt_of_lt_of_le hiLen (Nat.min_le_left _ _)
    have hiLtP : i < p.length := Nat.lt_of_lt_of_le hiLen (Nat.min_le_right _ _)
    rw [List.getElem_take] at hiEq
    exact ⟨⟨i, hiLtP⟩, Fin.lt_def.mpr hiLtJ, hiEq⟩
  · rw [isValidPartialPlay_iff_forall_take]; intro j
    rw [available_connectTacToeGame, mem_connectTacToeAvailableSet_iff hd]
    refine ⟨?_, fun k hk ↦ ?_⟩
    · rw [List.mem_toFinset]; intro hMem
      obtain ⟨i, hiLen, hiEq⟩ := List.mem_iff_getElem.mp hMem
      rw [List.length_take] at hiLen; rw [List.getElem_take] at hiEq
      have hiLtJ : i < j.1 := Nat.lt_of_lt_of_le hiLen (Nat.min_le_left _ _)
      have hInj := (List.Nodup.getElem_inj_iff hnd).mp hiEq; omega
    · obtain ⟨i, hij, hiEq⟩ := hLow j k hk
      rw [List.mem_toFinset, ← hiEq, List.mem_iff_getElem]
      refine ⟨i.1, ?_, by rw [List.getElem_take]⟩
      rw [List.length_take]; exact lt_min (Fin.lt_def.mp hij) i.2

/-- Monotone-column characterization of full plays in $n^d$ Connect-Tac-Toe for $d \ge 1$: a move
sequence $p$ is a valid full play if and only if $p$ is a permutation of $[n]^d$ in which vertices
sharing a column appear in strictly increasing vertical order. -/
theorem isValidPlay_connectTacToeGame_iff {n d : ℕ} (hd : 1 ≤ d) {p : List (Fin d → Fin n)} :
    (connectTacToeGame n d).IsValidPlay p ↔
      p.Nodup ∧ p.length = n ^ d ∧
        ∀ (i j : Fin p.length), i < j → colProj p[i.1] = colProj p[j.1] →
          vertCoord hd p[i.1] < vertCoord hd p[j.1] := by
  have hCard : Fintype.card (Fin d → Fin n) = n ^ d := by
    simp only [Fintype.card_fun, Fintype.card_fin]
  rw [RestrictedPositionalGame.isValidPlay_def, isValidPartialPlay_connectTacToeGame_iff hd, hCard]
  refine ⟨fun ⟨⟨hnd, hLow⟩, hlen⟩ ↦ ⟨hnd, hlen, fun i j hij hcol ↦ ?_⟩,
    fun ⟨hnd, hlen, hmono⟩ ↦ ⟨⟨hnd, fun j k hk ↦ ?_⟩, hlen⟩⟩
  · rcases lt_trichotomy (vertCoord hd p[i.1]) (vertCoord hd p[j.1]) with hlt | hEq | hgt
    · exact hlt
    · exfalso
      have hSame : p[i.1] = p[j.1] := by
        rw [← colVertEquiv_colProj_vertCoord hd p[i.1],
          ← colVertEquiv_colProj_vertCoord hd p[j.1], hcol, hEq]
      exact hij.ne (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hSame))
    · exfalso
      obtain ⟨m, hmi, hmEq⟩ := hLow i (vertCoord hd p[j.1]) hgt
      rw [hcol, colVertEquiv_colProj_vertCoord] at hmEq
      have hmj : m = j := Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hmEq)
      exact (hmj ▸ hmi).not_gt hij
  · have hUniv : p.toFinset = Finset.univ :=
      Finset.eq_univ_of_card p.toFinset (by rw [List.toFinset_card_of_nodup hnd, hlen, hCard])
    have hxMem : colVertEquiv hd (colProj p[j.1], k) ∈ p :=
      List.mem_toFinset.mp (hUniv ▸ Finset.mem_univ _)
    obtain ⟨i, hiLen, hiEq⟩ := List.mem_iff_getElem.mp hxMem
    let iFin : Fin p.length := ⟨i, hiLen⟩
    have hiCol : colProj p[iFin.1] = colProj p[j.1] := by
      simpa only [iFin, colProj_colVertEquiv] using congr_arg colProj hiEq
    have hiVert : vertCoord hd p[iFin.1] = k := by
      simpa only [iFin, vertCoord_colVertEquiv] using congr_arg (vertCoord hd) hiEq
    refine ⟨iFin, ?_, hiEq⟩
    rcases lt_trichotomy iFin j with hlt | rfl | hgt
    · exact hlt
    · exfalso; rw [hiVert] at hk; exact hk.false
    · exfalso
      have hMonoJI := hmono j iFin hgt hiCol.symm
      rw [hiVert] at hMonoJI
      exact hk.not_gt hMonoJI

private def permVert {n d : ℕ} (hd : 1 ≤ d)
    (σ : (Fin (d - 1) → Fin n) → Equiv.Perm (Fin n)) :
    (Fin d → Fin n) ≃ (Fin d → Fin n) where
  toFun x := colVertEquiv hd (colProj x, σ (colProj x) (vertCoord hd x))
  invFun y := colVertEquiv hd (colProj y, (σ (colProj y)).symm (vertCoord hd y))
  left_inv x := by simp
  right_inv y := by simp
@[simp] private lemma colProj_permVert {n d : ℕ} (hd : 1 ≤ d)
    (σ : (Fin (d - 1) → Fin n) → Equiv.Perm (Fin n)) (x : Fin d → Fin n) :
    colProj (permVert hd σ x) = colProj x := by simp [permVert]
@[simp] private lemma vertCoord_permVert {n d : ℕ} (hd : 1 ≤ d)
    (σ : (Fin (d - 1) → Fin n) → Equiv.Perm (Fin n)) (x : Fin d → Fin n) :
    vertCoord hd (permVert hd σ x) = σ (colProj x) (vertCoord hd x) := by simp [permVert]

private lemma eq_of_connectTacToe_plays_colProj_eq {n d : ℕ} (hd : 1 ≤ d)
    {q₁ q₂ : List (Fin d → Fin n)} (hq₁ : (connectTacToeGame n d).IsValidPlay q₁)
    (hq₂ : (connectTacToeGame n d).IsValidPlay q₂)
    (hcol : ∀ (t : ℕ) (ht₁ : t < q₁.length) (ht₂ : t < q₂.length), colProj q₁[t] = colProj q₂[t]) :
    q₁ = q₂ := by
  have hlen : q₁.length = q₂.length := hq₁.2.trans hq₂.2.symm
  suffices hTake : ∀ k ≤ q₁.length, q₁.take k = q₂.take k by
    have hFull := hTake q₁.length le_rfl
    rw [List.take_length] at hFull; rw [hlen, List.take_length] at hFull; exact hFull
  intro k; induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hk₁ : k < q₁.length := hk
    have hk₂ : k < q₂.length := hlen ▸ hk
    have hPref : q₁.take k = q₂.take k := ih (Nat.le_of_lt hk₁)
    have hAv₁ := (isValidPartialPlay_iff_forall_take (connectTacToeGame n d) q₁).mp hq₁.1 ⟨k, hk₁⟩
    have hAv₂ := (isValidPartialPlay_iff_forall_take (connectTacToeGame n d) q₂).mp hq₂.1 ⟨k, hk₂⟩
    rw [available_connectTacToeGame] at hAv₁ hAv₂; rw [← hPref] at hAv₂
    let u := colProj q₁[k]
    have hm₁ : q₁[k] ∈ gridColumn u ∩ connectTacToeAvailableSet (q₁.take k).toFinset :=
      Finset.mem_inter.mpr ⟨mem_gridColumn.mpr rfl, hAv₁⟩
    have hm₂ : q₂[k] ∈ gridColumn u ∩ connectTacToeAvailableSet (q₁.take k).toFinset :=
      Finset.mem_inter.mpr ⟨mem_gridColumn.mpr (hcol k hk₁ hk₂).symm, hAv₂⟩
    have hLe1 := card_gridColumn_inter_connectTacToeAvailableSet_le_one hd u (q₁.take k).toFinset
    have hElemEq : q₁[k] = q₂[k] := Finset.card_le_one_iff.mp hLe1 hm₁ hm₂
    rw [List.take_add_one, List.take_add_one, hPref,
      List.getElem?_eq_getElem hk₁, List.getElem?_eq_getElem hk₂, hElemEq]

private lemma exists_connectTacToe_play_perm_of_ticTacToe_play {n d : ℕ} (hd : 1 ≤ d)
    {p : List (Fin d → Fin n)} (hp : p ∈ (ticTacToeGame n d).plays) :
    ∃ (q : {q // q ∈ (connectTacToeGame n d).plays})
      (σ : (Fin (d - 1) → Fin n) → Equiv.Perm (Fin n)),
      q.1.map (permVert hd σ) = p := by
  have hCard : Fintype.card (Fin d → Fin n) = n ^ d := by
    simp only [Fintype.card_fun, Fintype.card_fin]
  rw [RestrictedPositionalGame.mem_plays, ticTacToeGame_def,
    isValidPlay_unrestrictedPositionalGame_iff] at hp
  obtain ⟨hndP, hlenP⟩ := hp
  rcases Nat.eq_zero_or_pos n with rfl | hnPos
  · have hZero : p.length = 0 := by rw [hlenP, hCard, zero_pow (by omega : d ≠ 0)]
    have hpNil : p = [] := List.eq_nil_of_length_eq_zero hZero
    refine ⟨⟨[], ?_⟩, fun _ ↦ Equiv.refl (Fin 0), by simp [hpNil]⟩
    rw [RestrictedPositionalGame.mem_plays, RestrictedPositionalGame.isValidPlay_def]
    exact ⟨.nil, by rw [List.length_nil, hCard, zero_pow (by omega : d ≠ 0)]⟩
  · let beforeSet (t : Fin p.length) : Finset (Fin p.length) :=
      Finset.univ.filter (fun i ↦ i < t ∧ colProj p[i.1] = colProj p[t.1])
    have hBeforeLt (t : Fin p.length) : (beforeSet t).card < n := by
      have hSub : (beforeSet t).image (fun i : Fin p.length ↦ p[i.1]) ⊆
          gridColumn (colProj p[t.1]) \ {p[t.1]} := by
        intro x hx; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hiLt, hiCol⟩ := (Finset.mem_filter.mp hi).2
        refine Finset.mem_sdiff.mpr ⟨mem_gridColumn.mpr hiCol, Finset.mem_singleton.not.mpr ?_⟩
        exact fun hEq ↦ hiLt.ne (Fin.ext ((List.Nodup.getElem_inj_iff hndP).mp hEq))
      have hInjOn : Set.InjOn (fun i : Fin p.length ↦ p[i.1]) (beforeSet t) :=
        fun i _ j _ hij ↦ Fin.ext ((List.Nodup.getElem_inj_iff hndP).mp hij)
      have hCardImg := (Finset.card_image_of_injOn hInjOn).symm ▸ Finset.card_le_card hSub
      have htMem : p[t.1] ∈ gridColumn (colProj p[t.1]) := mem_gridColumn.mpr rfl
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr htMem),
        Finset.card_singleton, card_gridColumn hd] at hCardImg; omega
    let rk (t : Fin p.length) : Fin n := ⟨(beforeSet t).card, hBeforeLt t⟩
    have hrkMono : ∀ (i j : Fin p.length), i < j → colProj p[i.1] = colProj p[j.1] →
        rk i < rk j := by
      intro i j hij hcol; rw [Fin.lt_def]; change (beforeSet i).card < (beforeSet j).card
      refine Finset.card_lt_card ⟨fun m hm ↦ ?_, fun hSub ↦ ?_⟩
      · obtain ⟨hmLt, hmCol⟩ := (Finset.mem_filter.mp hm).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmLt.trans hij, hmCol.trans hcol⟩
      · have hiInJ : i ∈ beforeSet j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hcol⟩
        exact (Finset.mem_filter.mp (hSub hiInJ)).2.1.false
    let qFn (t : Fin p.length) : Fin d → Fin n := colVertEquiv hd (colProj p[t.1], rk t)
    have hqInj : Function.Injective qFn := by
      intro i j hij
      have hcol : colProj p[i.1] = colProj p[j.1] := by
        simpa only [qFn, colProj_colVertEquiv] using congr_arg colProj hij
      have hrkEq : rk i = rk j := by
        simpa only [qFn, vertCoord_colVertEquiv] using congr_arg (vertCoord hd) hij
      rcases lt_trichotomy i j with hlt | hEq | hgt
      · exact absurd hrkEq (hrkMono i j hlt hcol).ne
      · exact hEq
      · exact absurd hrkEq.symm (hrkMono j i hgt hcol.symm).ne
    let q : List (Fin d → Fin n) := List.ofFn qFn
    have hqMem : q ∈ (connectTacToeGame n d).plays := by
      rw [RestrictedPositionalGame.mem_plays, isValidPlay_connectTacToeGame_iff hd]
      refine ⟨List.nodup_ofFn.mpr hqInj, by rw [List.length_ofFn, hlenP, hCard],
        fun i j hij hcol ↦ ?_⟩
      let i' : Fin p.length := ⟨i.1, by simpa [q] using i.2⟩
      let j' : Fin p.length := ⟨j.1, by simpa [q] using j.2⟩
      have hcol' : colProj p[i'.1] = colProj p[j'.1] := by simpa [q, qFn, i', j'] using hcol
      simpa [q, qFn, i', j'] using hrkMono i' j' (Fin.lt_def.mpr (Fin.lt_def.mp hij)) hcol'
    let eQ : Fin p.length ≃ (Fin d → Fin n) :=
      Equiv.ofBijective qFn ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨hqInj, by rw [Fintype.card_fin, hlenP]⟩)
    let eP : Fin p.length ≃ (Fin d → Fin n) :=
      Equiv.ofBijective (fun t : Fin p.length ↦ p[t.1])
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun i j hEq ↦ Fin.ext ((List.Nodup.getElem_inj_iff hndP).mp hEq),
            by rw [Fintype.card_fin, hlenP]⟩)
    let π : (Fin d → Fin n) ≃ (Fin d → Fin n) := eQ.symm.trans eP
    have hπCol (x : Fin d → Fin n) : colProj (π x) = colProj x := by
      let t := eQ.symm x
      have hCol : colProj (qFn t) = colProj x := congr_arg colProj (eQ.apply_symm_apply x)
      rwa [show colProj (qFn t) = colProj p[t.1] from colProj_colVertEquiv hd _ _] at hCol
    have hπSymmCol (y : Fin d → Fin n) : colProj (π.symm y) = colProj y := by
      simpa using (hπCol (π.symm y)).symm
    let σ (u : Fin (d - 1) → Fin n) : Equiv.Perm (Fin n) :=
      { toFun := fun k ↦ vertCoord hd (π (colVertEquiv hd (u, k)))
        invFun := fun k ↦ vertCoord hd (π.symm (colVertEquiv hd (u, k)))
        left_inv := fun k ↦ by
          dsimp only
          have hy : π (colVertEquiv hd (u, k)) =
              colVertEquiv hd (u, vertCoord hd (π (colVertEquiv hd (u, k)))) := by
            conv_lhs => rw [← colVertEquiv_colProj_vertCoord hd (π (colVertEquiv hd (u, k)))]
            rw [hπCol, colProj_colVertEquiv]
          rw [← hy, π.symm_apply_apply, vertCoord_colVertEquiv]
        right_inv := fun k ↦ by
          dsimp only
          have hy : π.symm (colVertEquiv hd (u, k)) =
              colVertEquiv hd (u, vertCoord hd (π.symm (colVertEquiv hd (u, k)))) := by
            conv_lhs => rw [← colVertEquiv_colProj_vertCoord hd (π.symm (colVertEquiv hd (u, k)))]
            rw [hπSymmCol, colProj_colVertEquiv]
          rw [← hy, π.apply_symm_apply, vertCoord_colVertEquiv] }
    have hPermEq (x : Fin d → Fin n) : permVert hd σ x = π x := by
      dsimp only [permVert, σ, Equiv.coe_fn_mk]
      rw [colVertEquiv_colProj_vertCoord, ← hπCol x, colVertEquiv_colProj_vertCoord]
    refine ⟨⟨q, hqMem⟩, σ, List.ext_getElem (by simp [q]) fun t ht₁ ht₂ ↦ ?_⟩
    simp only [q, List.getElem_map, List.getElem_ofFn, hPermEq]
    change eP (eQ.symm (eQ ⟨t, ht₂⟩)) = p[t]; rw [eQ.symm_apply_apply]; rfl

/-- Multiplicative play-count relation between $n^d$ Connect-Tac-Toe and $n^d$ Tic-Tac-Toe for
$d \ge 1$: $|\mathrm{Pl}_{\mathrm{C2T}}(n, d)| \cdot (n!)^{n^{d-1}} =
|\mathrm{Pl}_{\mathrm{3T}}(n, d)|$. -/
theorem card_plays_connectTacToeGame_mul (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (connectTacToeGame n d).plays.card * (n.factorial ^ (n ^ (d - 1))) =
      (ticTacToeGame n d).plays.card := by
  let Dom := {q // q ∈ (connectTacToeGame n d).plays} × ((Fin (d - 1) → Fin n) → Equiv.Perm (Fin n))
  let Cod := {p // p ∈ (ticTacToeGame n d).plays}
  let Φ : Dom → Cod := fun ⟨q, σ⟩ ↦ ⟨q.1.map (permVert hd σ), by
    have hq := RestrictedPositionalGame.mem_plays _ _ |>.mp q.2
    rw [RestrictedPositionalGame.mem_plays, ticTacToeGame_def,
      isValidPlay_unrestrictedPositionalGame_iff]
    exact ⟨hq.1.nodup.map (permVert hd σ).injective, by rw [List.length_map, hq.2]⟩⟩
  have hBij : Function.Bijective Φ := by
    refine ⟨fun ⟨q₁, σ₁⟩ ⟨q₂, σ₂⟩ hEq ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
    · have hMap : q₁.1.map (permVert hd σ₁) = q₂.1.map (permVert hd σ₂) := Subtype.mk.inj hEq
      have hq₁ := (RestrictedPositionalGame.mem_plays _ _).mp q₁.2
      have hq₂ := (RestrictedPositionalGame.mem_plays _ _).mp q₂.2
      have hqEq : q₁.1 = q₂.1 :=
        eq_of_connectTacToe_plays_colProj_eq hd hq₁ hq₂ fun t ht₁ ht₂ ↦ by
          have ht := List.getElem_of_eq hMap (by simpa using ht₁)
          simp only [List.getElem_map] at ht
          simpa only [colProj_permVert] using congr_arg colProj ht
      have hσEq : σ₁ = σ₂ := by
        funext u
        refine Equiv.ext fun k ↦ ?_
        have hUniv : q₁.1.toFinset = Finset.univ :=
          Finset.eq_univ_of_card q₁.1.toFinset
            (by rw [List.toFinset_card_of_nodup hq₁.1.nodup, hq₁.2])
        obtain ⟨t, htLen, htEq⟩ := List.mem_iff_getElem.mp
          (List.mem_toFinset.mp (hUniv ▸ Finset.mem_univ (colVertEquiv hd (u, k))))
        have htMap := List.getElem_of_eq hMap (by simpa using htLen)
        simp only [List.getElem_map] at htMap
        have ht₂ : t < q₂.1.length := hqEq ▸ htLen
        have hq₂Elem : q₂.1[t] = colVertEquiv hd (u, k) := by simpa [hqEq] using htEq
        rw [htEq, hq₂Elem] at htMap
        simpa [permVert] using congr_arg (vertCoord hd) htMap
      exact Prod.ext (Subtype.ext hqEq) hσEq
    · obtain ⟨q, σ, hMap⟩ := exists_connectTacToe_play_perm_of_ticTacToe_play hd hp
      exact ⟨(q, σ), Subtype.ext hMap⟩
  have hCardEq := Fintype.card_of_bijective hBij
  simp only [Dom, Cod, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_perm,
    Fintype.card_fin] at hCardEq
  exact hCardEq

/-- Exact play-count quotient formula for $n^d$ Connect-Tac-Toe ($d \ge 1$):
$|\mathrm{Pl}_{\mathrm{C2T}}(n, d)| = |\mathrm{Pl}_{\mathrm{3T}}(n, d)| / (n!)^{n^{d-1}}$. -/
theorem card_plays_connectTacToeGame (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (connectTacToeGame n d).plays.card =
      (ticTacToeGame n d).plays.card / (n.factorial ^ (n ^ (d - 1))) := by
  rw [← card_plays_connectTacToeGame_mul n hd,
    Nat.mul_div_cancel _ (Nat.pow_pos (Nat.factorial_pos n))]

/-- Exact factorial play-count formula for $n^d$ Connect-Tac-Toe ($d \ge 1$):
$|\mathrm{Pl}_{\mathrm{C2T}}(n, d)| = (n^d)! / (n!)^{n^{d-1}}$. -/
theorem card_plays_connectTacToeGame_eq_div_factorial (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (connectTacToeGame n d).plays.card = (n ^ d).factorial / (n.factorial ^ (n ^ (d - 1))) := by
  rw [card_plays_connectTacToeGame n hd, card_plays_ticTacToeGame]

/-- Multinomial formula for the number of full plays in $n^d$ Connect-Tac-Toe ($d \ge 1$), counting
permutations of the multiset assigning multiplicity $n$ to each of the $n^{d-1}$ columns. -/
theorem card_plays_connectTacToeGame_eq_multinomial (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (connectTacToeGame n d).plays.card =
      Nat.multinomial Finset.univ (fun _ : Fin (d - 1) → Fin n ↦ n) := by
  have hSpec := Nat.multinomial_spec (Finset.univ : Finset (Fin (d - 1) → Fin n)) (fun _ ↦ n)
  have hProd : (∏ _ ∈ (Finset.univ : Finset (Fin (d - 1) → Fin n)), n.factorial) =
      n.factorial ^ (n ^ (d - 1)) := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have hSum : (∑ _ ∈ (Finset.univ : Finset (Fin (d - 1) → Fin n)), n) = n ^ d := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul]
    rw [← pow_succ, Nat.sub_add_cancel hd]
  rw [hProd, hSum] at hSpec
  have hMul := card_plays_connectTacToeGame_mul n hd
  rw [card_plays_ticTacToeGame, mul_comm] at hMul
  exact Nat.mul_left_cancel (Nat.pow_pos (Nat.factorial_pos n)) (hMul.trans hSpec.symm)

end PlayCounts

/-! ### Terminal Positions and Strict Inclusion -/

section TerminalPositions

/-- The terminal positions of $n^d$ Tic-Tac-Toe are precisely the halving $2$-colorings of
$[n]^d$. -/
theorem mem_terminalPositions_ticTacToeGame_iff (n d : ℕ) (c : (Fin d → Fin n) → Bool) :
    c ∈ (ticTacToeGame n d).terminalPositions ↔ IsHalvingColoring c := by
  rw [ticTacToeGame_def, mem_terminalPositions_unrestrictedPositionalGame_iff,
    isHalvingColoring_iff]

/-- The number of terminal positions in $n^d$ Tic-Tac-Toe is
$\binom{n^d}{\lfloor n^d / 2 \rfloor}$. -/
theorem card_terminalPositions_ticTacToeGame (n d : ℕ) :
    (ticTacToeGame n d).terminalPositions.card = (n ^ d).choose (n ^ d / 2) := by
  rw [ticTacToeGame_def, card_terminalPositions_unrestrictedPositionalGame, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

/-- Every terminal position of $n^d$ Connect-Tac-Toe is a terminal position of $n^d$ Tic-Tac-Toe
($\mathrm{TP}_{\mathrm{C2T}}(n, d) \subseteq \mathrm{TP}_{\mathrm{3T}}(n, d)$). -/
theorem terminalPositions_connectTacToeGame_subset (n d : ℕ) :
    (connectTacToeGame n d).terminalPositions ⊆ (ticTacToeGame n d).terminalPositions :=
  Finset.image_subset_image (plays_connectTacToeGame_subset n d)

/-- Any coloring assigning `false` (`"O"`) to the entire bottom layer $L_1$ cannot be a terminal
position of $n^d$ Connect-Tac-Toe ($n, d \ge 1$), since the opening move is marked `true` (`"X"`)
and must lie in $L_1$. -/
theorem notMem_terminalPositions_connectTacToeGame_of_bottom_false {n d : ℕ} (hn : 1 ≤ n)
    (hd : 1 ≤ d) {c : (Fin d → Fin n) → Bool} (hL : ∀ x ∈ gridLayer hd ⟨0, hn⟩, c x = false) :
    c ∉ (connectTacToeGame n d).terminalPositions := by
  rw [RestrictedPositionalGame.mem_terminalPositions]; rintro ⟨p, hp, rfl⟩
  rw [RestrictedPositionalGame.mem_plays, RestrictedPositionalGame.isValidPlay_def] at hp
  obtain ⟨hpValid, hpLen⟩ := hp
  have hPosLen : 0 < p.length := by
    rw [hpLen, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; exact Nat.one_le_pow d n hn
  have hFirstMem : p[0] ∈ gridLayer hd ⟨0, hn⟩ := by
    have h0 := (isValidPartialPlay_iff_forall_take (connectTacToeGame n d) p).mp hpValid
      ⟨0, hPosLen⟩
    simpa only [List.take_zero, available_connectTacToeGame_nil hn hd] using h0
  have hFirstTrue : terminalPosition p p[0] = true :=
    (terminalPosition_eq_true_iff p p[0]).mpr
      (mem_firstPlayerStones.mpr ⟨0, hPosLen, Even.zero, rfl⟩)
  exact Bool.noConfusion ((hL p[0] hFirstMem).symm.trans hFirstTrue)

/-- For $n > 1$ and $d > 1$, there exists a halving $2$-coloring of $[n]^d$ that assigns `false`
(`"O"`) to every vertex in the bottom layer $L_1$. -/
theorem exists_isHalvingColoring_bottom_false {n d : ℕ} (hn : 1 < n) (hd : 1 < d) :
    ∃ c : (Fin d → Fin n) → Bool,
      IsHalvingColoring c ∧ ∀ x ∈ gridLayer (by omega : 1 ≤ d) ⟨0, by omega⟩, c x = false := by
  let L0 : Finset (Fin d → Fin n) := gridLayer (by omega : 1 ≤ d) ⟨0, by omega⟩
  have hL0Card : L0.card = n ^ (d - 1) := card_gridLayer (by omega : 1 ≤ d) ⟨0, by omega⟩
  have hTwoMul : 2 * n ^ (d - 1) ≤ n ^ d := by
    have hPow : n ^ d = n * n ^ (d - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), pow_succ']
    rw [hPow]; exact Nat.mul_le_mul_right (n ^ (d - 1)) hn
  have hHalfGe : n ^ (d - 1) ≤ n ^ d / 2 := by omega
  have hRestCard : (Finset.univ \ L0).card = n ^ d - n ^ (d - 1) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ L0), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hL0Card]
  have hNeedLe : n ^ d / 2 - n ^ (d - 1) ≤ (Finset.univ \ L0).card := by rw [hRestCard]; omega
  obtain ⟨R, hRSub, hRCard⟩ := Finset.exists_subset_card_eq hNeedLe
  let S : Finset (Fin d → Fin n) := L0 ∪ R
  have hDisj : Disjoint L0 R :=
    Finset.disjoint_left.mpr fun x hxL hxR ↦ (Finset.mem_sdiff.mp (hRSub hxR)).2 hxL
  have hSCard : S.card = n ^ d / 2 := by
    rw [Finset.card_union_of_disjoint hDisj, hL0Card, hRCard]; omega
  let c : (Fin d → Fin n) → Bool := fun x ↦ decide (x ∉ S)
  have hFilter : Finset.univ.filter (fun x ↦ c x = false) = S := by ext x; simp [c]
  refine ⟨c, ?_, fun x hx ↦ decide_eq_false_iff_not.mpr (not_not.mpr (Finset.mem_union_left R hx))⟩
  rw [isHalvingColoring_iff, hFilter, hSCard, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Strict terminal-position inequality for $n > 1$ and $d > 1$:
$|\mathrm{TP}_{\mathrm{C2T}}(n, d)| < |\mathrm{TP}_{\mathrm{3T}}(n, d)|$. -/
theorem card_terminalPositions_connectTacToeGame_lt {n d : ℕ} (hn : 1 < n) (hd : 1 < d) :
    (connectTacToeGame n d).terminalPositions.card <
      (ticTacToeGame n d).terminalPositions.card := by
  obtain ⟨c, hcHalv, hcBot⟩ := exists_isHalvingColoring_bottom_false hn hd
  have hcIn3T : c ∈ (ticTacToeGame n d).terminalPositions :=
    (mem_terminalPositions_ticTacToeGame_iff n d c).mpr hcHalv
  have hcNotInC2T : c ∉ (connectTacToeGame n d).terminalPositions :=
    notMem_terminalPositions_connectTacToeGame_of_bottom_false (by omega) (by omega) hcBot
  exact Finset.card_lt_card ⟨terminalPositions_connectTacToeGame_subset n d,
    fun hSub ↦ hcNotInC2T (hSub hcIn3T)⟩

end TerminalPositions

end Papers.arxiv_2108_12839
