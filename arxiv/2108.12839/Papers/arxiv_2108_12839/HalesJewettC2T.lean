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

public import PaperLib.Combinatorics.PositionalGame.BeckPegdenVijay
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2108_12839.LayerColoring

/-!
# The Connect-Tac-Toe Hales–Jewett Number and Logarithmic Lower Bound

Formalization of Section 4 of `arXiv:2108.12839v1`: win numbers $w(n)$ and $w_{\mathrm{C2T}}(n)$,
strategy-stealing and soft existential first-player-win criteria for $n^d$ Tic-Tac-Toe, the
Connect-Tac-Toe Hales–Jewett number $\mathrm{HJ}_{\mathrm{C2T}}(n)$ and its comparison
$\mathrm{HJ}_{\mathrm{C2T}}(n) \le \mathrm{HJ}_{1/2}(n) \le \mathrm{HJ}(n)$ alongside the
Beck–Pegden–Vijay exponential lower bound, the decomposition of geometric lines across layers,
greedy layer-by-layer monochromatic line elimination, and the main logarithmic lower bound
$$\mathrm{HJ}_{\mathrm{C2T}}(n) > \frac{n - 6}{4 \log_2 n}.$$

## Main declarations

- `Papers.arxiv_2108_12839.winNumber3T`, `Papers.arxiv_2108_12839.winNumber3T_def`,
  `Papers.arxiv_2108_12839.winNumberC2T`, `Papers.arxiv_2108_12839.winNumberC2T_def`,
  `Papers.arxiv_2108_12839.firstPlayerDrawsOrWins_ticTacToeGame`,
  `Papers.arxiv_2108_12839.firstPlayerWins_ticTacToeGame_halvingHalesJewett`,
  `Papers.arxiv_2108_12839.firstPlayerWins_ticTacToeGame_of_geometricHalesJewett_le`,
  `Papers.arxiv_2108_12839.one_le_winNumber3T`,
  `Papers.arxiv_2108_12839.firstPlayerWins_ticTacToeGame_of_winNumber3T_le`,
  `Papers.arxiv_2108_12839.winNumber3T_le_geometricHalesJewett`
- `Papers.arxiv_2108_12839.c2tHalesJewett`, `Papers.arxiv_2108_12839.c2tHalesJewett_def`,
  `Papers.arxiv_2108_12839.one_le_c2tHalesJewett`,
  `Papers.arxiv_2108_12839.not_isProperGeometricColoring_of_mem_terminalPositions_c2tHalesJewett`,
  `Papers.arxiv_2108_12839.exists_mem_terminalPositions_isProper_of_lt_c2tHalesJewett`,
  `Papers.arxiv_2108_12839.c2tHalesJewett_le_halvingHalesJewett`,
  `Papers.arxiv_2108_12839.c2tHalesJewett_le_halvingHalesJewett_le_geometricHalesJewett`,
  `Papers.arxiv_2108_12839.c2tHalesJewett_and_beck_pegden_vijay_bounds`,
  `Papers.arxiv_2108_12839.two_le_c2tHalesJewett`, `Papers.arxiv_2108_12839.c2tHalesJewett_one`,
  `Papers.arxiv_2108_12839.c2tHalesJewett_two`
- `Papers.arxiv_2108_12839.crossLayerLine`, `Papers.arxiv_2108_12839.nonConstGeometricWords`,
  `Papers.arxiv_2108_12839.card_nonConstGeometricWords`,
  `Papers.arxiv_2108_12839.geometricLines_trichotomy`,
  `Papers.arxiv_2108_12839.exists_layer_prefix_no_monochromatic`,
  `Papers.arxiv_2108_12839.exists_mem_terminalPositions_isProper_of_log_add_two_le`
- `Papers.arxiv_2108_12839.div_two_lt_log_add_two_c2tHalesJewett`,
  `Papers.arxiv_2108_12839.cast_div_two_lt_logb_add_two_c2tHalesJewett`,
  `Papers.arxiv_2108_12839.c2tHalesJewett_gt_sub_six_div_four_mul_logb`,
  `Papers.arxiv_2108_12839.sub_six_div_four_mul_logb_pos`,
  `Papers.arxiv_2108_12839.sub_six_div_four_mul_logb_pos_seven`,
  `Papers.arxiv_2108_12839.three_le_c2tHalesJewett_sixty_four`

## Source correspondence

- `arXiv:2108.12839v1`, Section 4 (`main.tex`, lines 70–109): win numbers $w(n)$ and
  $w_{\mathrm{C2T}}(n)$, Strategy-Stealing Theorem, Hales–Jewett threshold and soft existential
  win criteria, $\mathrm{HJ}_{\mathrm{C2T}}(n) \le \mathrm{HJ}_{1/2}(n) \le \mathrm{HJ}(n)$,
  Beck–Pegden–Vijay exponential bound (`Combinatorics.beck_pegden_vijay`), folklore geometric line
  count $((n + 2)^d - n^d) / 2$ ($n \ge 2$, `Combinatorics.card_geometricLines`), and the main
  theorem $\mathrm{HJ}_{\mathrm{C2T}}(n) > (n - 6) / (4 \log_2 n)$ (invoking the $d \ge 2$ layer
  halving lemma at $d = \mathrm{HJ}_{\mathrm{C2T}}(n) \ge 2$ for $n \ge 2$).
-/

@[expose] public section

namespace Papers.arxiv_2108_12839

open Combinatorics

/-! ### Win Numbers, Strategy-Stealing, and the Connect-Tac-Toe Hales–Jewett Number -/

section WinNumbersAndC2THalesJewett

/-- The multidimensional Tic-Tac-Toe win number $w(n)$, defined as the least positive dimension
$d_0 \ge 1$ such that the first player has a forced win on $n^d$ Tic-Tac-Toe for all $d \ge d_0$. -/
noncomputable def winNumber3T (n : ℕ) : ℕ :=
  sInf {d₀ : ℕ | 1 ≤ d₀ ∧ ∀ d ≥ d₀, (ticTacToeGame n d).FirstPlayerWins}

/-- Definitional unfolding of `Papers.arxiv_2108_12839.winNumber3T`. -/
lemma winNumber3T_def (n : ℕ) :
    winNumber3T n = sInf {d₀ : ℕ | 1 ≤ d₀ ∧ ∀ d ≥ d₀, (ticTacToeGame n d).FirstPlayerWins} := rfl

/-- The Connect-Tac-Toe win number $w_{\mathrm{C2T}}(n)$, defined as the least positive dimension
$d_0 \ge 1$ such that the first player has a forced win on $n^d$ Connect-Tac-Toe for all
$d \ge d_0$. -/
noncomputable def winNumberC2T (n : ℕ) : ℕ :=
  sInf {d₀ : ℕ | 1 ≤ d₀ ∧ ∀ d ≥ d₀, (connectTacToeGame n d).FirstPlayerWins}

/-- Definitional unfolding of `Papers.arxiv_2108_12839.winNumberC2T`. -/
lemma winNumberC2T_def (n : ℕ) :
    winNumberC2T n =
      sInf {d₀ : ℕ | 1 ≤ d₀ ∧ ∀ d ≥ d₀, (connectTacToeGame n d).FirstPlayerWins} := rfl

@[simp]
lemma winningUpperSet_ticTacToeGame (n d : ℕ) :
    (ticTacToeGame n d).winningUpperSet = ticTacToeUpperFamily n d := by
  ext S; simp [RestrictedPositionalGame.mem_winningUpperSet]

/-- Equivalence between `FirstPlayerWins` on `ticTacToeGame n d` and `MoverWins` on the board
$[n]^d$ with `ticTacToeUpperFamily n d`. -/
theorem firstPlayerWins_ticTacToeGame_iff (n d : ℕ) :
    (ticTacToeGame n d).FirstPlayerWins ↔
      MoverWins Finset.univ (ticTacToeUpperFamily n d) ∅ ∅ := by
  rw [RestrictedPositionalGame.firstPlayerWins_def, ticTacToeGame_def,
    moverWinsRestricted_unrestrictedPositionalGame_iff, ← ticTacToeGame_def,
    winningUpperSet_ticTacToeGame, moverStones_nil, opponentStones_nil]

/-- **Strategy-Stealing Theorem** for $n^d$ Tic-Tac-Toe: for all $n, d \in \mathbb{N}$, the first
player has a drawing or winning strategy from the empty board. -/
theorem firstPlayerDrawsOrWins_ticTacToeGame (n d : ℕ) :
    (ticTacToeGame n d).FirstPlayerDrawsOrWins := by
  rw [ticTacToeGame_def]
  exact firstPlayerDrawsOrWins_unrestrictedPositionalGame _

/-- Soft existential first-player-win criterion on `ticTacToeGame n d` ($n \ge 1$): if no terminal
position of $n^d$ Tic-Tac-Toe is a proper geometric coloring, the first player has a winning
strategy. -/
theorem firstPlayerWins_ticTacToeGame_of_forall_terminalPositions {n d : ℕ} (hn : 1 ≤ n)
    (h : ∀ c ∈ (ticTacToeGame n d).terminalPositions, ¬ IsProperGeometricColoring c) :
    (ticTacToeGame n d).FirstPlayerWins := by
  rw [firstPlayerWins_ticTacToeGame_iff]
  exact moverWins_ticTacToe_of_forall_isHalvingColoring hn fun c hc ↦
    h c ((mem_terminalPositions_ticTacToeGame_iff n d c).mpr hc)

/-- For $n \ge 1$, the first player has a winning strategy on $n^{\mathrm{HJ}_{1/2}(n)}$
Tic-Tac-Toe. -/
theorem firstPlayerWins_ticTacToeGame_halvingHalesJewett {n : ℕ} (hn : 1 ≤ n) :
    (ticTacToeGame n (halvingHalesJewett n)).FirstPlayerWins :=
  (firstPlayerWins_ticTacToeGame_iff n _).mpr (moverWins_ticTacToe_halvingHalesJewett hn)

/-- **Hales–Jewett Soft Existential Win Criterion** on `ticTacToeGame`: for $n \ge 1$ and every
dimension $d \ge \mathrm{HJ}(n)$, the first player has a winning strategy on $n^d$ Tic-Tac-Toe. -/
theorem firstPlayerWins_ticTacToeGame_of_geometricHalesJewett_le {n d : ℕ} (hn : 1 ≤ n)
    (hd : geometricHalesJewett n ≤ d) : (ticTacToeGame n d).FirstPlayerWins :=
  (firstPlayerWins_ticTacToeGame_iff n d).mpr (moverWins_ticTacToe_of_geometricHalesJewett_le hn hd)

private lemma winNumber3T_mem {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ winNumber3T n ∧ ∀ d ≥ winNumber3T n, (ticTacToeGame n d).FirstPlayerWins :=
  Nat.sInf_mem (s := {d₀ : ℕ | 1 ≤ d₀ ∧ ∀ d ≥ d₀, (ticTacToeGame n d).FirstPlayerWins})
    ⟨geometricHalesJewett n, one_le_geometricHalesJewett n,
      fun _ hd ↦ firstPlayerWins_ticTacToeGame_of_geometricHalesJewett_le hn hd⟩

/-- For $n \ge 1$, the Tic-Tac-Toe win number satisfies $w(n) \ge 1$. -/
theorem one_le_winNumber3T {n : ℕ} (hn : 1 ≤ n) : 1 ≤ winNumber3T n := (winNumber3T_mem hn).1

/-- Attainment of the Tic-Tac-Toe win number: for $n \ge 1$ and every $d \ge w(n)$, the first
player wins $n^d$ Tic-Tac-Toe. -/
theorem firstPlayerWins_ticTacToeGame_of_winNumber3T_le {n d : ℕ} (hn : 1 ≤ n)
    (hd : winNumber3T n ≤ d) : (ticTacToeGame n d).FirstPlayerWins :=
  (winNumber3T_mem hn).2 d hd

/-- For $n \ge 1$, the Tic-Tac-Toe win number is bounded above by the Hales–Jewett number:
$w(n) \le \mathrm{HJ}(n)$. -/
theorem winNumber3T_le_geometricHalesJewett {n : ℕ} (hn : 1 ≤ n) :
    winNumber3T n ≤ geometricHalesJewett n :=
  Nat.sInf_le ⟨one_le_geometricHalesJewett n,
    fun _ hd ↦ firstPlayerWins_ticTacToeGame_of_geometricHalesJewett_le hn hd⟩

/-- The Connect-Tac-Toe Hales–Jewett number $\mathrm{HJ}_{\mathrm{C2T}}(n)$, defined as the least
positive dimension $d \ge 1$ such that every terminal position in $\mathrm{TP}_{\mathrm{C2T}}(n, d)$
contains a monochromatic geometric line. -/
noncomputable def c2tHalesJewett (n : ℕ) : ℕ :=
  sInf {d : ℕ | 1 ≤ d ∧
    ∀ c ∈ (connectTacToeGame n d).terminalPositions, ¬ IsProperGeometricColoring c}

/-- Definitional unfolding of `Papers.arxiv_2108_12839.c2tHalesJewett`. -/
lemma c2tHalesJewett_def (n : ℕ) :
    c2tHalesJewett n = sInf {d : ℕ | 1 ≤ d ∧
      ∀ c ∈ (connectTacToeGame n d).terminalPositions, ¬ IsProperGeometricColoring c} := rfl

private lemma c2tHalesJewett_mem (n : ℕ) :
    1 ≤ c2tHalesJewett n ∧
      ∀ c ∈ (connectTacToeGame n (c2tHalesJewett n)).terminalPositions,
        ¬ IsProperGeometricColoring c :=
  Nat.sInf_mem (s := {d : ℕ | 1 ≤ d ∧
      ∀ c ∈ (connectTacToeGame n d).terminalPositions, ¬ IsProperGeometricColoring c})
    ⟨halvingHalesJewett n, one_le_halvingHalesJewett n, fun c hc ↦
      not_isProperGeometricColoring_halvingHalesJewett
        ((mem_terminalPositions_ticTacToeGame_iff n _ c).mp
          (terminalPositions_connectTacToeGame_subset n _ hc))⟩

/-- For every $n \in \mathbb{N}$, $\mathrm{HJ}_{\mathrm{C2T}}(n) \ge 1$. -/
theorem one_le_c2tHalesJewett (n : ℕ) : 1 ≤ c2tHalesJewett n :=
  (c2tHalesJewett_mem n).1

/-- Attainment of $\mathrm{HJ}_{\mathrm{C2T}}(n)$: for every $n \in \mathbb{N}$, every terminal
position of $n^{\mathrm{HJ}_{\mathrm{C2T}}(n)}$ Connect-Tac-Toe contains a monochromatic geometric
line. -/
theorem not_isProperGeometricColoring_of_mem_terminalPositions_c2tHalesJewett {n : ℕ}
    {c : (Fin (c2tHalesJewett n) → Fin n) → Bool}
    (hc : c ∈ (connectTacToeGame n (c2tHalesJewett n)).terminalPositions) :
    ¬ IsProperGeometricColoring c :=
  (c2tHalesJewett_mem n).2 c hc

/-- Minimality of $\mathrm{HJ}_{\mathrm{C2T}}(n)$: whenever
$1 \le d < \mathrm{HJ}_{\mathrm{C2T}}(n)$, there exists a proper geometric coloring in
$\mathrm{TP}_{\mathrm{C2T}}(n, d)$. -/
theorem exists_mem_terminalPositions_isProper_of_lt_c2tHalesJewett {n d : ℕ} (hd1 : 1 ≤ d)
    (hd : d < c2tHalesJewett n) :
    ∃ c ∈ (connectTacToeGame n d).terminalPositions, IsProperGeometricColoring c := by
  by_contra hNo; push Not at hNo; exact hd.not_ge (Nat.sInf_le ⟨hd1, hNo⟩)

/-- For every $n \in \mathbb{N}$, $\mathrm{HJ}_{\mathrm{C2T}}(n) \le \mathrm{HJ}_{1/2}(n)$. -/
theorem c2tHalesJewett_le_halvingHalesJewett (n : ℕ) :
    c2tHalesJewett n ≤ halvingHalesJewett n :=
  Nat.sInf_le ⟨one_le_halvingHalesJewett n, fun c hc ↦
    not_isProperGeometricColoring_halvingHalesJewett
      ((mem_terminalPositions_ticTacToeGame_iff n _ c).mp
        (terminalPositions_connectTacToeGame_subset n _ hc))⟩

/-- Chain of inequalities
$\mathrm{HJ}_{\mathrm{C2T}}(n) \le \mathrm{HJ}_{1/2}(n) \le \mathrm{HJ}(n)$ for every
$n \in \mathbb{N}$, induced by
$\mathrm{TP}_{\mathrm{C2T}}(n, d) \subseteq \mathrm{TP}_{\mathrm{3T}}(n, d)$. -/
theorem c2tHalesJewett_le_halvingHalesJewett_le_geometricHalesJewett (n : ℕ) :
    c2tHalesJewett n ≤ halvingHalesJewett n ∧ halvingHalesJewett n ≤ geometricHalesJewett n :=
  ⟨c2tHalesJewett_le_halvingHalesJewett n, halvingHalesJewett_le_geometricHalesJewett n⟩

/-- For $n \ge 2$, $\mathrm{HJ}_{\mathrm{C2T}}(n) \ge 2$: in dimension $d = 1$, the unique
Connect-Tac-Toe play claims $0, 1, \dots, n - 1$ in order and produces an alternating proper
coloring of $[n]^1$. -/
theorem two_le_c2tHalesJewett {n : ℕ} (hn : 2 ≤ n) : 2 ≤ c2tHalesJewett n := by
  have hGe1 := one_le_c2tHalesJewett n
  suffices hNe1 : c2tHalesJewett n ≠ 1 by omega
  intro hEq1
  let p : List (Fin 1 → Fin n) := List.ofFn (fun k : Fin n ↦ fun _ : Fin 1 ↦ k)
  have hpInj : Function.Injective (fun k : Fin n ↦ fun _ : Fin 1 ↦ k) :=
    fun k₁ k₂ hEq ↦ congr_fun hEq 0
  have hpMem : p ∈ (connectTacToeGame n 1).plays := by
    rw [RestrictedPositionalGame.mem_plays, isValidPlay_connectTacToeGame_iff (le_refl 1)]
    refine ⟨List.nodup_ofFn.mpr hpInj, by simp [p], fun i j hij _ ↦ ?_⟩
    simpa [p, vertCoord_def] using Fin.lt_def.mp hij
  have hcTerm : terminalPosition p ∈ (connectTacToeGame n 1).terminalPositions :=
    (RestrictedPositionalGame.mem_terminalPositions _ _).mpr ⟨p, hpMem, rfl⟩
  have hcProper : IsProperGeometricColoring (terminalPosition p) := by
    rw [isProperGeometricColoring_iff]; rintro g hg ⟨b, hb⟩
    have hgUniv : g = Finset.univ := Finset.eq_univ_of_card g (by
      rw [(mem_geometricLines.mp hg).card_eq]; simp [Fintype.card_fin])
    have h0 := hb (fun _ ↦ ⟨0, by omega⟩) (hgUniv ▸ Finset.mem_univ _)
    have h1 := hb (fun _ ↦ ⟨1, by omega⟩) (hgUniv ▸ Finset.mem_univ _)
    have hc0 : terminalPosition p (fun _ ↦ ⟨0, by omega⟩) = true :=
      (terminalPosition_eq_true_iff _ _).mpr
        (mem_firstPlayerStones.mpr ⟨0, by simp [p]; omega, Even.zero, by simp [p]⟩)
    have hc1 : terminalPosition p (fun _ ↦ ⟨1, by omega⟩) = false := by
      rw [terminalPosition_eq_false_iff, mem_firstPlayerStones]; rintro ⟨i, hi, hiEv, hpi⟩
      have hiLt : i < n := by simpa [p] using hi
      have hFin : (⟨i, hiLt⟩ : Fin n) = ⟨1, by omega⟩ := hpInj (by simpa [p] using hpi)
      have hiEq : i = 1 := Fin.mk.inj hFin
      subst hiEq; exact absurd hiEv (by decide)
    exact Bool.noConfusion ((hc0.symm.trans h0).trans (h1.symm.trans hc1))
  have hImp := c2tHalesJewett_mem n
  rw [hEq1] at hImp; exact hImp.2 (terminalPosition p) hcTerm hcProper

/-- Exact base value $\mathrm{HJ}_{\mathrm{C2T}}(1) = 1$. -/
@[simp]
theorem c2tHalesJewett_one : c2tHalesJewett 1 = 1 := by
  have hLe := c2tHalesJewett_le_halvingHalesJewett 1
  have hGe := one_le_c2tHalesJewett 1
  rw [halvingHalesJewett_one] at hLe; omega

/-- Exact base value $\mathrm{HJ}_{\mathrm{C2T}}(2) = 2$. -/
@[simp]
theorem c2tHalesJewett_two : c2tHalesJewett 2 = 2 := by
  have hLe := c2tHalesJewett_le_halvingHalesJewett 2
  have hGe := two_le_c2tHalesJewett le_rfl
  rw [halvingHalesJewett_two] at hLe; omega

end WinNumbersAndC2THalesJewett

/-! ### Cross-Layer Geometric Line Decomposition and Greedy Halving -/

section CrossLayerDecompositionAndGreedy

/-- Canonical upward cross-layer parameterization $[n] \to [n]^d$ ($d \ge 1$) associated with a
horizontal direction word `w : Fin (d - 1) → Bool ⊕ Fin n`, sending height `k : Fin n` to
`colVertEquiv hd (geometricLineOfWord w k, k)`. -/
def crossLayerLine {n d : ℕ} (hd : 1 ≤ d) (w : Fin (d - 1) → Bool ⊕ Fin n) (k : Fin n) :
    Fin d → Fin n :=
  colVertEquiv hd (geometricLineOfWord w k, k)

/-- Definitional unfolding of `Papers.arxiv_2108_12839.crossLayerLine`. -/
lemma crossLayerLine_def {n d : ℕ} (hd : 1 ≤ d) (w : Fin (d - 1) → Bool ⊕ Fin n) (k : Fin n) :
    crossLayerLine hd w k = colVertEquiv hd (geometricLineOfWord w k, k) := rfl

@[simp, grind =]
lemma colProj_crossLayerLine {n d : ℕ} (hd : 1 ≤ d) (w : Fin (d - 1) → Bool ⊕ Fin n) (k : Fin n) :
    colProj (crossLayerLine hd w k) = geometricLineOfWord w k :=
  colProj_colVertEquiv hd _ k

@[simp, grind =]
lemma vertCoord_crossLayerLine {n d : ℕ} (hd : 1 ≤ d) (w : Fin (d - 1) → Bool ⊕ Fin n)
    (k : Fin n) : vertCoord hd (crossLayerLine hd w k) = k :=
  vertCoord_colVertEquiv hd _ k

@[simp]
lemma layerCompositeColoring_crossLayerLine {n d : ℕ} (hd : 1 ≤ d) (sel : Fin n → Bool)
    (C : (Fin (d - 1) → Fin n) → Bool) (w : Fin (d - 1) → Bool ⊕ Fin n) (k : Fin n) :
    layerCompositeColoring hd sel C (crossLayerLine hd w k) =
      if sel k then C (geometricLineOfWord w k) else colorFlip C (geometricLineOfWord w k) :=
  layerCompositeColoring_colVertEquiv hd sel C _ k

/-- The finite family of non-constant direction words `w : Fin m → Bool ⊕ Fin n` (those having at
least one moving coordinate `Sum.inl`). -/
def nonConstGeometricWords (n m : ℕ) : Finset (Fin m → Bool ⊕ Fin n) :=
  Finset.univ.filter (fun w ↦ ∃ j, (w j).isLeft)

/-- Definitional unfolding of `Papers.arxiv_2108_12839.nonConstGeometricWords`. -/
lemma nonConstGeometricWords_def (n m : ℕ) :
    nonConstGeometricWords n m = Finset.univ.filter (fun w ↦ ∃ j, (w j).isLeft) := rfl

@[simp, grind =]
lemma mem_nonConstGeometricWords {n m : ℕ} {w : Fin m → Bool ⊕ Fin n} :
    w ∈ nonConstGeometricWords n m ↔ ∃ j, (w j).isLeft := by simp [nonConstGeometricWords]

/-- Exact cardinality of non-constant direction words in dimension $m$:
$|\mathrm{nonConstGeometricWords}(n, m)| = (n + 2)^m - n^m$. -/
theorem card_nonConstGeometricWords (n m : ℕ) :
    (nonConstGeometricWords n m).card = (n + 2) ^ m - n ^ m := by
  let WRight : Finset (Fin m → Bool ⊕ Fin n) := Finset.univ.filter (fun w ↦ ¬ ∃ j, (w j).isLeft)
  have hSplit : (nonConstGeometricWords n m).card + WRight.card = (n + 2) ^ m := by
    rw [nonConstGeometricWords_def, Finset.card_filter_add_card_filter_not, Finset.card_univ,
      Fintype.card_fun, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin,
      Nat.add_comm 2 n]
  have hRight : WRight.card = n ^ m := by
    have hBij : WRight = Finset.univ.image
        (fun (u : Fin m → Fin n) (j : Fin m) ↦ (Sum.inr (u j) : Bool ⊕ Fin n)) := by
      ext w; simp only [WRight, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun hNo ↦ ?_, ?_⟩
      · push Not at hNo
        have hInr : ∀ j, ∃ c : Fin n, w j = Sum.inr c := fun j ↦ by
          rcases h : w j with b | c
          · exact absurd (h ▸ rfl : (w j).isLeft = true) (by simp [hNo j])
          · exact ⟨c, rfl⟩
        choose u hu using hInr; exact ⟨u, funext fun j ↦ (hu j).symm⟩
      · rintro ⟨u, rfl⟩ ⟨j, hj⟩; simp at hj
    rw [hBij, Finset.card_image_of_injective]
    · simp [Fintype.card_fin]
    · exact fun u₁ u₂ hEq ↦ funext fun j ↦ Sum.inr.inj (congr_fun hEq j)
  omega

/-- **Three-Way Decomposition of Geometric Lines Across Layers**: for $n \ge 2$ and $d \ge 2$, every
geometric line $g \in \mathcal{L}(n, d)$ is either contained in a horizontal layer $L_i$, equal to a
vertical column $\mathbf{c}_u$, or the image of `crossLayerLine _ w` for a non-constant horizontal
direction word $w \in \mathrm{nonConstGeometricWords}(n, d - 1)$. -/
theorem geometricLines_trichotomy {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    {g : Finset (Fin d → Fin n)} (hg : g ∈ geometricLines n d) :
    (∃ i : Fin n, g ⊆ gridLayer (by omega : 1 ≤ d) i) ∨
      (∃ u : Fin (d - 1) → Fin n, g = gridColumn u) ∨
      (∃ w ∈ nonConstGeometricWords n (d - 1),
        g = Finset.univ.image (crossLayerLine (by omega : 1 ≤ d) w)) := by
  let hd1 : 1 ≤ d := by omega
  obtain ⟨W, _, rfl⟩ := (isGeometricLine_iff_exists_word hn).mp (mem_geometricLines.mp hg)
  let w : Fin (d - 1) → Bool ⊕ Fin n := fun j ↦ W ⟨j.1, by omega⟩
  have hColW : ∀ k : Fin n, colProj (geometricLineOfWord W k) = geometricLineOfWord w k :=
    fun k ↦ funext fun j ↦ rfl
  rcases hLast : W ⟨d - 1, by omega⟩ with (_ | _) | i
  · -- `W (d - 1) = Sum.inl false` (descending across layers: reverse via `revGeometricWord w`)
    by_cases hwLeft : ∃ j, (w j).isLeft
    · refine Or.inr (Or.inr ⟨revGeometricWord w, mem_nonConstGeometricWords.mpr ?_, ?_⟩)
      · obtain ⟨j, hj⟩ := hwLeft; exact ⟨j, by rwa [isLeft_revGeometricWord]⟩
      · ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, crossLayerLine_def,
          geometricLineOfWord_revGeometricWord]
        refine ⟨fun ⟨k, hk⟩ ↦ ⟨k.rev, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k.rev, ?_⟩⟩
        · have hv : vertCoord hd1 (geometricLineOfWord W k) = k.rev := by
            rw [vertCoord_def, geometricLineOfWord_eq_of_inl_false hLast]
          rw [← hk, Fin.rev_rev, ← hColW k, ← hv, colVertEquiv_colProj_vertCoord]
        · have hv : vertCoord hd1 (geometricLineOfWord W k.rev) = k := by
            rw [vertCoord_def, geometricLineOfWord_eq_of_inl_false hLast, Fin.rev_rev]
          exact (colVertEquiv_colProj_vertCoord hd1 (geometricLineOfWord W k.rev)).symm.trans
            (by rw [hColW, hv, hk])
    · push Not at hwLeft
      have hInr : ∀ j, ∃ c : Fin n, w j = Sum.inr c := fun j ↦ by
        rcases h : w j with b | c
        · exact absurd (h ▸ rfl : (w j).isLeft = true) (by simp [hwLeft j])
        · exact ⟨c, rfl⟩
      choose u hu using hInr; refine Or.inr (Or.inl ⟨u, Finset.eq_of_subset_of_card_le ?_ ?_⟩)
      · intro x hx; obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
        rw [mem_gridColumn, hColW]; funext j; exact geometricLineOfWord_eq_of_inr (hu j) k
      · rw [card_gridColumn hd1 u, (mem_geometricLines.mp hg).card_eq]
  · -- `W (d - 1) = Sum.inl true` (ascending across layers)
    by_cases hwLeft : ∃ j, (w j).isLeft
    · refine Or.inr (Or.inr ⟨w, mem_nonConstGeometricWords.mpr hwLeft, ?_⟩)
      congr 1; funext k; rw [crossLayerLine_def]
      have hv : vertCoord hd1 (geometricLineOfWord W k) = k := by
        rw [vertCoord_def, geometricLineOfWord_eq_of_inl_true hLast]
      exact (colVertEquiv_colProj_vertCoord hd1 (geometricLineOfWord W k)).symm.trans
        (by rw [hColW, hv])
    · push Not at hwLeft
      have hInr : ∀ j, ∃ c : Fin n, w j = Sum.inr c := fun j ↦ by
        rcases h : w j with b | c
        · exact absurd (h ▸ rfl : (w j).isLeft = true) (by simp [hwLeft j])
        · exact ⟨c, rfl⟩
      choose u hu using hInr; refine Or.inr (Or.inl ⟨u, Finset.eq_of_subset_of_card_le ?_ ?_⟩)
      · intro x hx; obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
        rw [mem_gridColumn, hColW]; funext j; exact geometricLineOfWord_eq_of_inr (hu j) k
      · rw [card_gridColumn hd1 u, (mem_geometricLines.mp hg).card_eq]
  · refine Or.inl ⟨i, fun x hx ↦ ?_⟩
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
    rw [mem_gridLayer, vertCoord_def, geometricLineOfWord_eq_of_inr hLast]

private lemma exists_layer_prefix_card_mono_le {n m d : ℕ} (hm : m + 1 ≤ n)
    (C : (Fin (d - 1) → Fin n) → Bool) (W : Finset (Fin (d - 1) → Bool ⊕ Fin n)) :
    ∃ f : Fin (m + 1) → Bool, f ⟨0, by omega⟩ = true ∧
      (W.filter (fun w ↦ ∀ k : Fin (m + 1),
        (if f k then C (geometricLineOfWord w ⟨k.1, by omega⟩)
         else colorFlip C (geometricLineOfWord w ⟨k.1, by omega⟩)) =
          C (geometricLineOfWord w ⟨0, by omega⟩))).card ≤ W.card / 2 ^ m := by
  induction m with
  | zero =>
    refine ⟨fun _ ↦ true, rfl, ?_⟩
    simp only [pow_zero, Nat.div_one]; exact Finset.card_filter_le _ _
  | succ m ih =>
    obtain ⟨f₀, hf₀0, hCard₀⟩ := ih (by omega)
    let S := W.filter (fun w ↦ ∀ k : Fin (m + 1),
      (if f₀ k then C (geometricLineOfWord w ⟨k.1, by omega⟩)
       else colorFlip C (geometricLineOfWord w ⟨k.1, by omega⟩)) =
        C (geometricLineOfWord w ⟨0, by omega⟩))
    let kNext : Fin n := ⟨m + 1, by omega⟩
    let STrue := S.filter (fun w ↦
      C (geometricLineOfWord w kNext) = C (geometricLineOfWord w ⟨0, by omega⟩))
    let SFalse := S.filter (fun w ↦
      colorFlip C (geometricLineOfWord w kNext) = C (geometricLineOfWord w ⟨0, by omega⟩))
    have hSFalseEq : SFalse = S.filter (fun w ↦
        ¬ C (geometricLineOfWord w kNext) = C (geometricLineOfWord w ⟨0, by omega⟩)) :=
      Finset.filter_congr fun w _ ↦ by
        rw [colorFlip_apply]
        cases C (geometricLineOfWord w kNext) <;> cases C (geometricLineOfWord w ⟨0, by omega⟩) <;>
          decide
    have hSum : STrue.card + SFalse.card = S.card := by
      rw [hSFalseEq]; exact Finset.card_filter_add_card_filter_not _
    let bNext : Bool := decide (STrue.card ≤ SFalse.card)
    let f : Fin (m + 2) → Bool := fun k ↦ if hk : k.1 < m + 1 then f₀ ⟨k.1, hk⟩ else bNext
    refine ⟨f, by simpa [f] using hf₀0, ?_⟩
    let SNext := W.filter (fun w ↦ ∀ k : Fin (m + 2),
      (if f k then C (geometricLineOfWord w ⟨k.1, by omega⟩)
       else colorFlip C (geometricLineOfWord w ⟨k.1, by omega⟩)) =
        C (geometricLineOfWord w ⟨0, by omega⟩))
    have hSub : SNext ⊆ if bNext then STrue else SFalse := fun w hw ↦ by
      obtain ⟨hwW, hwAll⟩ := Finset.mem_filter.mp hw
      have hwS : w ∈ S := Finset.mem_filter.mpr ⟨hwW, fun k ↦ by
        have hfk : f ⟨k.1, by omega⟩ = f₀ k := by
          dsimp [f]; split_ifs with hk
          · rfl
          · exact absurd k.2 hk
        simpa only [hfk] using hwAll ⟨k.1, by omega⟩⟩
      have hwLast := hwAll ⟨m + 1, by omega⟩
      simp only [f, lt_irrefl (m + 1), ↓reduceDIte] at hwLast
      cases hb : bNext
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hwLast ⊢
        exact Finset.mem_filter.mpr ⟨hwS, hwLast⟩
      · simp only [hb, ↓reduceIte] at hwLast ⊢
        exact Finset.mem_filter.mpr ⟨hwS, hwLast⟩
    have hStepLe : SNext.card ≤ S.card / 2 := by
      have hLe := Finset.card_le_card hSub
      by_cases hCmp : STrue.card ≤ SFalse.card
      · simp only [bNext, hCmp, decide_true, ↓reduceIte] at hLe; omega
      · simp only [bNext, hCmp, decide_false, Bool.false_eq_true, ↓reduceIte] at hLe; omega
    calc SNext.card ≤ S.card / 2 := hStepLe
      _ ≤ (W.card / 2 ^ m) / 2 := Nat.div_le_div_right hCard₀
      _ = W.card / 2 ^ (m + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]

/-- **Greedy Layer-by-Layer Halving Lemma**: for any coloring `C : (Fin (d - 1) → Fin n) → Bool`
and finite family `W` of horizontal direction words, if $1 \le q \le n$ and $|W| < 2^{q - 1}$, then
there exist layer choices `f : Fin q → Bool` starting with `f 0 = true` such that no word $w \in W$
is monochromatic across the first $q$ layers. -/
theorem exists_layer_prefix_no_monochromatic {n q d : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (C : (Fin (d - 1) → Fin n) → Bool) {W : Finset (Fin (d - 1) → Bool ⊕ Fin n)}
    (hCard : W.card < 2 ^ (q - 1)) :
    ∃ f : Fin q → Bool, f ⟨0, hq1⟩ = true ∧ ∀ w ∈ W,
      ¬ ∃ b : Bool, ∀ k : Fin q,
        (if f k then C (geometricLineOfWord w ⟨k.1, by omega⟩)
         else colorFlip C (geometricLineOfWord w ⟨k.1, by omega⟩)) = b := by
  obtain ⟨f₀, hf₀0, hFilterLe⟩ :=
    exists_layer_prefix_card_mono_le (m := q - 1) (by omega : (q - 1) + 1 ≤ n) C W
  rw [Nat.div_eq_of_lt hCard] at hFilterLe
  have hFilterEmpty := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hFilterLe)
  let f : Fin q → Bool := fun k ↦ f₀ ⟨k.1, by omega⟩
  refine ⟨f, hf₀0, fun w hw ⟨b, hb⟩ ↦ ?_⟩
  have hb0 : b = C (geometricLineOfWord w ⟨0, by omega⟩) := by
    have h0 := hb ⟨0, hq1⟩; simp only [f, hf₀0, ↓reduceIte] at h0; exact h0.symm
  have hwMem : w ∈ W.filter (fun w ↦ ∀ k : Fin (q - 1 + 1),
      (if f₀ k then C (geometricLineOfWord w ⟨k.1, by omega⟩)
       else colorFlip C (geometricLineOfWord w ⟨k.1, by omega⟩)) =
        C (geometricLineOfWord w ⟨0, by omega⟩)) :=
    Finset.mem_filter.mpr ⟨hw, fun k ↦ (hb ⟨k.1, by omega⟩).trans hb0⟩
  rw [hFilterEmpty] at hwMem; exact Finset.notMem_empty w hwMem

/-- If $n \ge 2$, $d \ge 2$, $[n]^{d-1}$ admits a proper halving $2$-coloring, and
$\lfloor \log_2 ((n + 2)^{d-1} - n^{d-1}) \rfloor + 2 \le \lfloor n / 2 \rfloor$, then
$\mathrm{TP}_{\mathrm{C2T}}(n, d)$ contains a proper geometric $2$-coloring of $[n]^d$. -/
theorem exists_mem_terminalPositions_isProper_of_log_add_two_le {n d : ℕ} (hn : 2 ≤ n)
    (hd : 2 ≤ d)
    (hCEx : ∃ C : (Fin (d - 1) → Fin n) → Bool, IsHalvingColoring C ∧ IsProperGeometricColoring C)
    (hLog : Nat.log 2 ((n + 2) ^ (d - 1) - n ^ (d - 1)) + 2 ≤ n / 2) :
    ∃ c ∈ (connectTacToeGame n d).terminalPositions, IsProperGeometricColoring c := by
  let hd1 : 1 ≤ d := by omega
  obtain ⟨C, hCHalv, hCProp⟩ := hCEx
  let K := (n + 2) ^ (d - 1) - n ^ (d - 1)
  let q := Nat.log 2 K + 2
  have hqLeHalf : q ≤ n / 2 := hLog
  have hq1 : 1 ≤ q := by omega
  have hqn : q ≤ n := by omega
  have hWCard : (nonConstGeometricWords n (d - 1)).card < 2 ^ (q - 1) := by
    rw [card_nonConstGeometricWords]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) K
  obtain ⟨f, hf0, hNoMono⟩ := exists_layer_prefix_no_monochromatic hq1 hqn C hWCard
  let a := (Finset.univ.filter (fun k : Fin q ↦ f k = true)).card
  have haPos : 1 ≤ a := Finset.card_pos.mpr
    ⟨⟨0, hq1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf0⟩⟩
  have haLe : a ≤ q := by
    simpa [a] using Finset.card_le_univ (Finset.univ.filter (fun k : Fin q ↦ f k = true))
  let sel : Fin n → Bool := fun i ↦
    if hi : i.1 < q then f ⟨i.1, hi⟩ else decide (i.1 < q + ((n + 1) / 2 - a))
  have hSelTrue : (Finset.univ.filter (fun i : Fin n ↦ sel i = true)).card = (n + 1) / 2 := by
    let A₁ := Finset.univ.filter (fun i : Fin n ↦ i.1 < q ∧ sel i = true)
    let A₂ := Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < q ∧ sel i = true)
    have hDisj : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
    have hUnion : A₁ ∪ A₂ = Finset.univ.filter (fun i : Fin n ↦ sel i = true) := by
      ext i; simp only [A₁, A₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.elim And.right And.right,
        fun hs ↦ (em (i.1 < q)).elim (fun h ↦ Or.inl ⟨h, hs⟩) (fun h ↦ Or.inr ⟨h, hs⟩)⟩
    have hCard₁ : A₁.card = a := Finset.card_bij
      (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2.1⟩ : Fin q))
      (fun i hi ↦ by
        obtain ⟨_, hiq, his⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [sel, hiq] using his⟩)
      (fun _ _ _ _ hEq ↦ Fin.ext (Fin.mk.inj hEq))
      (fun k hk ↦ ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2,
        by simpa [sel, k.2] using (Finset.mem_filter.mp hk).2⟩, rfl⟩)
    have hCard₂ : A₂.card = (n + 1) / 2 - a := by
      have hBij : A₂.card = (Finset.Ico q (q + ((n + 1) / 2 - a))).card := Finset.card_bij
        (fun i _ ↦ i.1)
        (fun i hi ↦ by
          obtain ⟨_, hNotLt, his⟩ := Finset.mem_filter.mp hi
          simp only [sel, hNotLt, ↓reduceDIte, decide_eq_true_iff] at his
          exact Finset.mem_Ico.mpr ⟨Nat.le_of_not_lt hNotLt, his⟩)
        (fun _ _ _ _ hEq ↦ Fin.ext hEq)
        (fun m hm ↦ by
          obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm
          have hmLtN : m < n := by omega
          have hNotLt : ¬ m < q := by omega
          exact ⟨⟨m, hmLtN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNotLt,
            by simp [sel, hNotLt, hm2]⟩, rfl⟩)
      rw [hBij, Nat.card_Ico]; omega
    rw [← hUnion, Finset.card_union_of_disjoint hDisj, hCard₁, hCard₂]; omega
  have hSelFalseCard : (Finset.univ.filter (fun i : Fin n ↦ sel i = false)).card = n / 2 := by
    have hEq : Finset.univ.filter (fun i : Fin n ↦ sel i = false) =
        Finset.univ.filter (fun i : Fin n ↦ ¬ sel i = true) := by ext i; cases sel i <;> simp
    have hSum : (Finset.univ.filter (fun i : Fin n ↦ sel i = true)).card +
        (Finset.univ.filter (fun i : Fin n ↦ sel i = false)).card = n := by
      rw [hEq, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    omega
  have hExTrue : ∃ i, sel i = true := by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega :
      0 < (Finset.univ.filter (fun i : Fin n ↦ sel i = true)).card)
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  have hExFalse : ∃ j, sel j = false := by
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega :
      0 < (Finset.univ.filter (fun i : Fin n ↦ sel i = false)).card)
    exact ⟨j, (Finset.mem_filter.mp hj).2⟩
  refine ⟨layerCompositeColoring hd1 sel C,
    layerCompositeColoring_mem_terminalPositions_connectTacToeGame hd hCHalv hSelTrue, ?_⟩
  rw [isProperGeometricColoring_iff]; intro g hg
  rcases geometricLines_trichotomy hn hd hg with ⟨i, hSub⟩ | ⟨u, rfl⟩ | ⟨w, hw, rfl⟩
  · exact not_monochromatic_layerCompositeColoring_of_subset_gridLayer hd1 sel hCProp hg hSub
  · exact not_monochromatic_layerCompositeColoring_gridColumn hd1 hExTrue hExFalse C u
  · rintro ⟨b, hb⟩
    refine hNoMono w hw ⟨b, fun k ↦ ?_⟩
    have hk := hb (crossLayerLine hd1 w ⟨k.1, by omega⟩)
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    simpa [layerCompositeColoring_crossLayerLine, sel, k.2] using hk

end CrossLayerDecompositionAndGreedy

/-! ### Logarithmic Lower Bounds on $\mathrm{HJ}_{\mathrm{C2T}}(n)$ -/

section LogarithmicLowerBound

/-- Discrete logarithmic inequality for $\mathrm{HJ}_{\mathrm{C2T}}(n)$ ($n \ge 2$):
$\lfloor n / 2 \rfloor < \lfloor \log_2 ((n + 2)^{\mathrm{HJ}_{\mathrm{C2T}}(n) - 1} -
n^{\mathrm{HJ}_{\mathrm{C2T}}(n) - 1}) \rfloor + 2$. -/
theorem div_two_lt_log_add_two_c2tHalesJewett {n : ℕ} (hn : 2 ≤ n) :
    n / 2 <
      Nat.log 2 ((n + 2) ^ (c2tHalesJewett n - 1) - n ^ (c2tHalesJewett n - 1)) + 2 := by
  let d := c2tHalesJewett n
  have hd : 2 ≤ d := two_le_c2tHalesJewett hn
  by_contra hNotLt
  have hLe : Nat.log 2 ((n + 2) ^ (d - 1) - n ^ (d - 1)) + 2 ≤ n / 2 := Nat.le_of_not_gt hNotLt
  obtain ⟨C, hCTerm, hCProp⟩ :=
    exists_mem_terminalPositions_isProper_of_lt_c2tHalesJewett (by omega : 1 ≤ d - 1)
      (by omega : d - 1 < c2tHalesJewett n)
  have hCHalv : IsHalvingColoring C :=
    (mem_terminalPositions_ticTacToeGame_iff n (d - 1) C).mp
      (terminalPositions_connectTacToeGame_subset n (d - 1) hCTerm)
  obtain ⟨c, hcTerm, hcProp⟩ :=
    exists_mem_terminalPositions_isProper_of_log_add_two_le hn hd ⟨C, hCHalv, hCProp⟩ hLe
  exact not_isProperGeometricColoring_of_mem_terminalPositions_c2tHalesJewett hcTerm hcProp

/-- Real base-$2$ logarithmic inequality for $\mathrm{HJ}_{\mathrm{C2T}}(n)$ ($n \ge 2$):
$\lfloor n / 2 \rfloor < \log_2 ((n + 2)^{\mathrm{HJ}_{\mathrm{C2T}}(n) - 1} -
n^{\mathrm{HJ}_{\mathrm{C2T}}(n) - 1}) + 2$. -/
theorem cast_div_two_lt_logb_add_two_c2tHalesJewett {n : ℕ} (hn : 2 ≤ n) :
    ((n / 2 : ℕ) : ℝ) < Real.logb 2
      (((n + 2) ^ (c2tHalesJewett n - 1) - n ^ (c2tHalesJewett n - 1) : ℕ) : ℝ) + 2 := by
  let d := c2tHalesJewett n
  have hd : 2 ≤ d := two_le_c2tHalesJewett hn
  let K : ℕ := (n + 2) ^ (d - 1) - n ^ (d - 1)
  have hPowLt : n ^ (d - 1) < (n + 2) ^ (d - 1) :=
    Nat.pow_lt_pow_left (by omega : n < n + 2) (by omega : d - 1 ≠ 0)
  have hKPos : 0 < K := Nat.sub_pos_of_lt hPowLt
  have hDisc : n / 2 < Nat.log 2 K + 2 := div_two_lt_log_add_two_c2tHalesJewett hn
  have hLeSucc : n / 2 ≤ Nat.log 2 K + 1 := by omega
  have hCastLe : ((n / 2 : ℕ) : ℝ) ≤ (Nat.log 2 K : ℝ) + 1 := by exact_mod_cast hLeSucc
  have hPowLe : (2 : ℝ) ^ Nat.log 2 K ≤ (K : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : K ≠ 0)
  have hLogLe : (Nat.log 2 K : ℝ) ≤ Real.logb 2 (K : ℝ) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hPowLe
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
  linarith

/-- **Logarithmic Lower Bound on the Connect-Tac-Toe Hales–Jewett Number**: for every $n \ge 2$,
$$\mathrm{HJ}_{\mathrm{C2T}}(n) > \frac{n - 6}{4 \log_2 n}.$$ -/
theorem c2tHalesJewett_gt_sub_six_div_four_mul_logb {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℝ) - 6) / (4 * Real.logb 2 (n : ℝ)) < (c2tHalesJewett n : ℝ) := by
  have hLogPos : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
  have hDenomPos : 0 < 4 * Real.logb 2 (n : ℝ) := by positivity
  let d := c2tHalesJewett n
  have hd : 2 ≤ d := two_le_c2tHalesJewett hn
  by_cases hn6 : n ≤ 6
  · have hNumNonpos : (n : ℝ) - 6 ≤ 0 := by
      have : (n : ℝ) ≤ 6 := by exact_mod_cast hn6
      linarith
    have hDivNonpos := div_nonpos_of_nonpos_of_nonneg hNumNonpos hDenomPos.le
    have hdPos : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  · have hn7 : 7 ≤ n := by omega
    let K : ℕ := (n + 2) ^ (d - 1) - n ^ (d - 1)
    have hPowLt : n ^ (d - 1) < (n + 2) ^ (d - 1) :=
      Nat.pow_lt_pow_left (by omega : n < n + 2) (by omega : d - 1 ≠ 0)
    have hKNe : K ≠ 0 := by omega
    have hDisc : n / 2 < Nat.log 2 K + 2 := div_two_lt_log_add_two_c2tHalesJewett hn
    have hExpLe : n / 2 - 1 ≤ Nat.log 2 K := by omega
    have hNatChain : 2 ^ (n / 2 - 1) < n ^ (2 * d) := calc
      2 ^ (n / 2 - 1) ≤ 2 ^ Nat.log 2 K := Nat.pow_le_pow_right (by decide) hExpLe
      _ ≤ K := Nat.pow_log_le_self 2 hKNe
      _ < (n + 2) ^ (d - 1) :=
        Nat.sub_lt (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega : 0 < n))
      _ ≤ (n ^ 2) ^ (d - 1) := Nat.pow_le_pow_left (by nlinarith) (d - 1)
      _ = n ^ (2 * (d - 1)) := (pow_mul n 2 (d - 1)).symm
      _ < n ^ (2 * d) := Nat.pow_lt_pow_right (by omega : 1 < n) (by omega)
    have hRealChain : ((2 : ℝ) ^ (n / 2 - 1)) < (n : ℝ) ^ (2 * d) := by exact_mod_cast hNatChain
    have hLogIneq := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hRealChain
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Real.logb_pow,
      Nat.cast_mul, Nat.cast_ofNat] at hLogIneq
    let m : ℕ := n / 2 - 1
    have hmBound : n ≤ 2 * m + 3 := by omega
    have hmReal : (n : ℝ) ≤ 2 * (m : ℝ) + 3 := by exact_mod_cast hmBound
    rw [div_lt_iff₀ hDenomPos]; linarith

/-- Non-vacuity of the main lower bound: for every $n \ge 7$, the lower bound
$(n - 6) / (4 \log_2 n)$ is strictly positive. -/
theorem sub_six_div_four_mul_logb_pos {n : ℕ} (hn : 7 ≤ n) :
    0 < ((n : ℝ) - 6) / (4 * Real.logb 2 (n : ℝ)) := by
  have hCast : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hNum : 0 < (n : ℝ) - 6 := by linarith
  have hLog : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
  positivity

/-- Concrete positivity witness at $n = 7$: $((7 : \mathbb{R}) - 6) / (4 \log_2 7) > 0$. -/
theorem sub_six_div_four_mul_logb_pos_seven :
    0 < ((7 : ℝ) - 6) / (4 * Real.logb 2 (7 : ℝ)) := sub_six_div_four_mul_logb_pos le_rfl

/-- Concrete dimension separation at $n = 64$: the logarithmic lower bound forces
$\mathrm{HJ}_{\mathrm{C2T}}(64) \ge 3$ since $(64 - 6) / (4 \log_2 64) = 58 / 24 > 2$. -/
theorem three_le_c2tHalesJewett_sixty_four : 3 ≤ c2tHalesJewett 64 := by
  have hBound := c2tHalesJewett_gt_sub_six_div_four_mul_logb (n := 64) (by decide)
  have hLog64 : Real.logb 2 (64 : ℝ) = 6 := by
    rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
  norm_num at hBound; rw [hLog64] at hBound
  have hGt2 : (2 : ℝ) < (c2tHalesJewett 64 : ℝ) := by linarith
  have hNat : 2 < c2tHalesJewett 64 := by exact_mod_cast hGt2
  omega

/-- Combined comparison of the Connect-Tac-Toe, halving, and geometric Hales–Jewett numbers
together with the logarithmic lower bound on $\mathrm{HJ}_{\mathrm{C2T}}(n)$ and the
Beck–Pegden–Vijay exponential lower bound on $\mathrm{HJ}_{1/2}(n)$ for $n \ge 3$. -/
theorem c2tHalesJewett_and_beck_pegden_vijay_bounds {n : ℕ} (hn : 3 ≤ n) :
    ((n : ℝ) - 6) / (4 * Real.logb 2 (n : ℝ)) < (c2tHalesJewett n : ℝ) ∧
    c2tHalesJewett n ≤ halvingHalesJewett n ∧
    (2 : ℝ) ^ (((n : ℝ) - 2) / 4) / (3 * ((n : ℝ) - 2) ^ 4) ≤ (halvingHalesJewett n : ℝ) ∧
    halvingHalesJewett n ≤ geometricHalesJewett n :=
  ⟨c2tHalesJewett_gt_sub_six_div_four_mul_logb (by omega),
   c2tHalesJewett_le_halvingHalesJewett n,
   beck_pegden_vijay_halvingHalesJewett hn,
   halvingHalesJewett_le_geometricHalesJewett n⟩

end LogarithmicLowerBound

end Papers.arxiv_2108_12839
