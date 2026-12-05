module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zur Luria, Michael Simkin, "A lower bound
   for the $n$-queens problem", arXiv:2105.11431 (v2), https://arxiv.org/abs/2105.11431.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_11431.BoardAndQueens

import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balanced Positions, Row and Column Intersections, and Candidate Abundance

Formalization of the balanced-position geometry from Section 4 of Luria and Simkin
(`arXiv:2105.11431v2`, `torus.tex:462-509` and Figure 2 `flag2.png`):

- **Band sets**: `balancedBandSet` (literal set $S$ from `torus.tex:466-470`) and
  `repairedBalancedSet` (centered set matching Figure 2 `flag2.png` and `IsBalanced`).
- **Balance characterizations**: `mem_repairedBalancedSet_iff_isBalanced`,
  `isBalanced_of_mem_repairedBalancedSet`, `farDiag_card_of_mem_balancedBandSet`, and
  `isBalanced_of_mem_balancedBandSet_of_dvd_ten`.
- **Symmetries and row/column intersections**: `swap_mem_repairedBalancedSet_iff`,
  `reflectRow_mem_repairedBalancedSet_iff`, `reflectCol_mem_repairedBalancedSet_iff`,
  `two_mul_card_row_inter_repairedBalancedSet_ge`, `card_row_inter_repairedBalancedSet_ge`,
  and `card_col_inter_repairedBalancedSet_ge` (Claim ``).
- **Candidate abundance**: `balancedCandidates` and `card_balancedCandidates_ge`
  (Claim ``: at least $n^2 / 5$ positions for $n \ge 60$).
- **Figure 2 verification**: `fig_balanced_grid20_example` checks the $20 \times 20$ array in
  `flag2.png`.

## Source correspondence

* `torus.tex`:
  - Lines 462–487: balanced positions, set $S$, Figure `` (`flag2.png`),
    and the claim that positions in $S$ are balanced.
  - Lines 489–497: Claim `` (row and column intersections).
  - Lines 499–509: Claim `` ($\ge n^2/5$ balanced
    non-line-sharing positions).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2105_11431

/-! ### Real-Valued Far-Diagonal Cardinalities -/

private theorem card_farDiag1_real {n : ℕ} (p : Board n) :
    ((farDiag1 p).card : ℝ) = |(p.1 : ℝ) + p.2 - ((n : ℝ) - 1)| := by
  have h := congrArg (Int.cast : ℤ → ℝ) (card_farDiag1 p)
  simpa [Int.cast_abs] using h

private theorem card_farDiag2_real {n : ℕ} (p : Board n) :
    ((farDiag2 p).card : ℝ) = |(p.1 : ℝ) - p.2| := by
  have h := congrArg (Int.cast : ℤ → ℝ) (card_farDiag2 p)
  simpa [Int.cast_abs] using h

/-! ### The Balanced Band Set `S` and Repaired Set `S_rep` -/

/-- The literal set $S \subseteq [n]^2$ from `torus.tex:466-470` (in 1-indexed coordinates
$x = p_1 + 1$, $y = p_2 + 1$): squares satisfying neither
$x - n/10 \le y \le x + n/10$ nor $\frac{9}{10}n - x \le y \le \frac{11}{10}n - x$. -/
noncomputable def balancedBandSet (n : ℕ) : Finset (Board n) :=
  @Finset.filter (Board n)
    (fun p : Board n =>
      ¬(((p.1 : ℝ) + 1) - (n : ℝ) / 10 ≤ (p.2 : ℝ) + 1 ∧
          (p.2 : ℝ) + 1 ≤ ((p.1 : ℝ) + 1) + (n : ℝ) / 10) ∧
        ¬(9 / 10 * (n : ℝ) - ((p.1 : ℝ) + 1) ≤ (p.2 : ℝ) + 1 ∧
          (p.2 : ℝ) + 1 ≤ 11 / 10 * (n : ℝ) - ((p.1 : ℝ) + 1)))
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `balancedBandSet`. -/
theorem balancedBandSet_def (n : ℕ) :
    balancedBandSet n =
      @Finset.filter (Board n)
        (fun p : Board n =>
          ¬(((p.1 : ℝ) + 1) - (n : ℝ) / 10 ≤ (p.2 : ℝ) + 1 ∧
              (p.2 : ℝ) + 1 ≤ ((p.1 : ℝ) + 1) + (n : ℝ) / 10) ∧
            ¬(9 / 10 * (n : ℝ) - ((p.1 : ℝ) + 1) ≤ (p.2 : ℝ) + 1 ∧
              (p.2 : ℝ) + 1 ≤ 11 / 10 * (n : ℝ) - ((p.1 : ℝ) + 1)))
        (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
theorem mem_balancedBandSet_iff {n : ℕ} {p : Board n} :
    p ∈ balancedBandSet n ↔
      ¬(((p.1 : ℝ) + 1) - (n : ℝ) / 10 ≤ (p.2 : ℝ) + 1 ∧
          (p.2 : ℝ) + 1 ≤ ((p.1 : ℝ) + 1) + (n : ℝ) / 10) ∧
        ¬(9 / 10 * (n : ℝ) - ((p.1 : ℝ) + 1) ≤ (p.2 : ℝ) + 1 ∧
          (p.2 : ℝ) + 1 ≤ 11 / 10 * (n : ℝ) - ((p.1 : ℝ) + 1)) := by
  simp [balancedBandSet]

/-- The repaired balanced set $S_{\mathrm{rep}} \subseteq [n]^2$ centered on both main
diagonals (matching `` / `flag2.png` and exact balance): squares with
$|p_1 - p_2| \ge n / 10$ and $|p_1 + p_2 - (n - 1)| \ge n / 10$. -/
noncomputable def repairedBalancedSet (n : ℕ) : Finset (Board n) :=
  @Finset.filter (Board n)
    (fun p : Board n =>
      (n : ℝ) / 10 ≤ |(p.1 : ℝ) - p.2| ∧
        (n : ℝ) / 10 ≤ |(p.1 : ℝ) + p.2 - ((n : ℝ) - 1)|)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `repairedBalancedSet`. -/
theorem repairedBalancedSet_def (n : ℕ) :
    repairedBalancedSet n =
      @Finset.filter (Board n)
        (fun p : Board n =>
          (n : ℝ) / 10 ≤ |(p.1 : ℝ) - p.2| ∧
            (n : ℝ) / 10 ≤ |(p.1 : ℝ) + p.2 - ((n : ℝ) - 1)|)
        (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
theorem mem_repairedBalancedSet_iff {n : ℕ} {p : Board n} :
    p ∈ repairedBalancedSet n ↔
      (n : ℝ) / 10 ≤ |(p.1 : ℝ) - p.2| ∧
        (n : ℝ) / 10 ≤ |(p.1 : ℝ) + p.2 - ((n : ℝ) - 1)| := by
  simp [repairedBalancedSet]

/-! ### Balance of `repairedBalancedSet` and `balancedBandSet` -/

/-- A square lies in `repairedBalancedSet n` if and only if it is balanced. -/
theorem mem_repairedBalancedSet_iff_isBalanced {n : ℕ} {p : Board n} :
    p ∈ repairedBalancedSet n ↔ IsBalanced n p := by
  rw [mem_repairedBalancedSet_iff, isBalanced_iff, card_farDiag1_real, card_farDiag2_real]
  exact and_comm

/-- Every square in `repairedBalancedSet n` is balanced. -/
theorem isBalanced_of_mem_repairedBalancedSet {n : ℕ} {p : Board n}
    (hp : p ∈ repairedBalancedSet n) : IsBalanced n p :=
  mem_repairedBalancedSet_iff_isBalanced.mp hp

/-- Far-diagonal lower bounds for squares in the literal set `balancedBandSet n`:
$|\ell^{\mathrm{far}}_2(p)| > n / 10$ and $|\ell^{\mathrm{far}}_1(p)| > n / 10 - 1$. -/
theorem farDiag_card_of_mem_balancedBandSet {n : ℕ} {p : Board n}
    (hp : p ∈ balancedBandSet n) :
    (n : ℝ) / 10 < ((farDiag2 p).card : ℝ) ∧ (n : ℝ) / 10 - 1 < ((farDiag1 p).card : ℝ) := by
  rw [mem_balancedBandSet_iff] at hp
  rcases hp with ⟨h1, h2⟩
  rw [card_farDiag2_real, card_farDiag1_real]
  constructor
  · rw [not_and_or, not_le, not_le] at h1
    rcases h1 with hlt | hlt
    · have hpos : (n : ℝ) / 10 < (p.1 : ℝ) - p.2 := by linarith
      exact hpos.trans_le (le_abs_self _)
    · have hneg : (n : ℝ) / 10 < -((p.1 : ℝ) - p.2) := by linarith
      exact hneg.trans_le (neg_le_abs _)
  · rw [not_and_or, not_le, not_le] at h2
    rcases h2 with hlt | hlt
    · have hneg : (n : ℝ) / 10 - 1 < -((p.1 : ℝ) + p.2 - ((n : ℝ) - 1)) := by linarith
      exact hneg.trans_le (neg_le_abs _)
    · have hpos : (n : ℝ) / 10 - 1 < (p.1 : ℝ) + p.2 - ((n : ℝ) - 1) := by linarith
      exact hpos.trans_le (le_abs_self _)

/-- When $10 \mid n$, every square in the literal set `balancedBandSet n` is balanced. -/
theorem isBalanced_of_mem_balancedBandSet_of_dvd_ten {n : ℕ} (hdvd : 10 ∣ n) {p : Board n}
    (hp : p ∈ balancedBandSet n) : IsBalanced n p := by
  obtain ⟨k, rfl⟩ := hdvd
  obtain ⟨h2, h1⟩ := farDiag_card_of_mem_balancedBandSet hp
  rw [isBalanced_iff]
  have hcast : ((10 * k : ℕ) : ℝ) / 10 = (k : ℝ) := by push_cast; ring
  rw [hcast] at h1 h2 ⊢
  refine ⟨?_, h2.le⟩
  have hlt : ((k : ℤ) - 1 : ℝ) < (((farDiag1 p).card : ℤ) : ℝ) := by
    simpa using h1
  have hint : (k : ℤ) - 1 < ((farDiag1 p).card : ℤ) := by exact_mod_cast hlt
  have hle : (k : ℤ) ≤ ((farDiag1 p).card : ℤ) := by omega
  exact_mod_cast hle

/-! ### Symmetries of `repairedBalancedSet` -/

/-- Reflection across the main diagonal $y = x$ preserves `repairedBalancedSet n`. -/
theorem swap_mem_repairedBalancedSet_iff {n : ℕ} (p : Board n) :
    (p.2, p.1) ∈ repairedBalancedSet n ↔ p ∈ repairedBalancedSet n := by
  simp only [mem_repairedBalancedSet_iff]
  rw [abs_sub_comm (p.2 : ℝ) (p.1 : ℝ), add_comm (p.2 : ℝ) (p.1 : ℝ)]

/-- Reflection across the horizontal midline $(r, c) \mapsto (n - 1 - r, c)$ preserves
`repairedBalancedSet n`. -/
theorem reflectRow_mem_repairedBalancedSet_iff {n : ℕ} (p : Board n) :
    ((⟨n - 1 - p.1.val, by have := p.1.isLt; omega⟩ : Fin n), p.2) ∈ repairedBalancedSet n ↔
      p ∈ repairedBalancedSet n := by
  have hp1 : p.1.val < n := p.1.isLt
  have hcast : ((n - 1 - p.1.val : ℕ) : ℝ) = (n : ℝ) - 1 - (p.1 : ℝ) := by
    have h1 : p.1.val ≤ n - 1 := by omega
    have h2 : 1 ≤ n := by omega
    rw [Nat.cast_sub h1, Nat.cast_sub h2]
    simp
  simp only [mem_repairedBalancedSet_iff, hcast]
  have hsub : |(n : ℝ) - 1 - (p.1 : ℝ) - (p.2 : ℝ)| =
      |(p.1 : ℝ) + (p.2 : ℝ) - ((n : ℝ) - 1)| := by
    rw [← abs_neg]
    congr 1
    ring
  have hadd : |(n : ℝ) - 1 - (p.1 : ℝ) + (p.2 : ℝ) - ((n : ℝ) - 1)| =
      |(p.1 : ℝ) - (p.2 : ℝ)| := by
    rw [← abs_neg]
    congr 1
    ring
  rw [hsub, hadd, and_comm]

/-- Reflection across the vertical midline $(r, c) \mapsto (r, n - 1 - c)$ preserves
`repairedBalancedSet n`. -/
theorem reflectCol_mem_repairedBalancedSet_iff {n : ℕ} (p : Board n) :
    (p.1, (⟨n - 1 - p.2.val, by have := p.2.isLt; omega⟩ : Fin n)) ∈ repairedBalancedSet n ↔
      p ∈ repairedBalancedSet n := by
  rw [← swap_mem_repairedBalancedSet_iff]
  dsimp only
  rw [reflectRow_mem_repairedBalancedSet_iff (p.2, p.1), swap_mem_repairedBalancedSet_iff]

/-! ### Row and Column Intersections (Claim `clm:S intersection large`) -/

private theorem mem_repairedBalancedSet_iff_int {n : ℕ} {p : Board n} :
    p ∈ repairedBalancedSet n ↔
      (n : ℤ) ≤ 10 * |(p.1 : ℤ) - p.2| ∧
        (n : ℤ) ≤ 10 * |(p.1 : ℤ) + p.2 - ((n : ℤ) - 1)| := by
  rw [mem_repairedBalancedSet_iff]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have h1' : ((n : ℤ) : ℝ) ≤ ((10 * |(p.1 : ℤ) - p.2| : ℤ) : ℝ) := by
        push_cast [Int.cast_abs]
        linarith
      exact_mod_cast h1'
    · have h2' : ((n : ℤ) : ℝ) ≤ ((10 * |(p.1 : ℤ) + p.2 - ((n : ℤ) - 1)| : ℤ) : ℝ) := by
        push_cast [Int.cast_abs]
        linarith
      exact_mod_cast h2'
  · rintro ⟨h1, h2⟩
    constructor
    · have h1' : ((n : ℤ) : ℝ) ≤ ((10 * |(p.1 : ℤ) - p.2| : ℤ) : ℝ) := by exact_mod_cast h1
      push_cast [Int.cast_abs] at h1'
      linarith
    · have h2' : ((n : ℤ) : ℝ) ≤ ((10 * |(p.1 : ℤ) + p.2 - ((n : ℤ) - 1)| : ℤ) : ℝ) := by
        exact_mod_cast h2
      push_cast [Int.cast_abs] at h2'
      linarith

private theorem card_close_fin_le {n : ℕ} (hn : 1 ≤ n) (a : ℤ) :
    (Finset.univ.filter fun c : Fin n => 10 * |(c.val : ℤ) - a| < (n : ℤ)).card ≤
      2 * ((n - 1) / 10) + 1 := by
  set k : ℕ := (n - 1) / 10
  have hsub :
      (Finset.univ.filter fun c : Fin n => 10 * |(c.val : ℤ) - a| < (n : ℤ)).card ≤
        (Finset.Icc (a - (k : ℤ)) (a + (k : ℤ))).card := by
    refine Finset.card_le_card_of_injOn (fun c : Fin n => (c.val : ℤ)) ?_ ?_
    · intro c hc
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      rw [Finset.mem_coe, Finset.mem_Icc]
      dsimp only
      have habs : |(c.val : ℤ) - a| ≤ (k : ℤ) := by
        have hk : (k : ℤ) = ((n : ℤ) - 1) / 10 := by
          dsimp [k]
          omega
        omega
      rw [abs_le] at habs
      omega
    · intro c₁ _ c₂ _ heq
      dsimp only at heq
      exact Fin.ext (by exact_mod_cast heq)
  have hIcc : (Finset.Icc (a - (k : ℤ)) (a + (k : ℤ))).card = 2 * k + 1 := by
    rw [Int.card_Icc]
    omega
  exact hsub.trans_eq hIcc

private theorem card_row_repairedBalancedSet_eq_int {n : ℕ} (r : Fin n) :
    ((repairedBalancedSet n).filter fun p : Board n => p.1 = r).card =
      (Finset.univ.filter fun c : Fin n =>
        (n : ℤ) ≤ 10 * |(r.val : ℤ) - c.val| ∧
          (n : ℤ) ≤ 10 * |(r.val : ℤ) + c.val - ((n : ℤ) - 1)|).card := by
  symm
  refine Finset.card_bij (fun c _ => (r, c)) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hc ⊢
    exact mem_repairedBalancedSet_iff_int.mpr hc
  · intro _ _ _ _ h
    exact (Prod.ext_iff.mp h).2
  · intro p hp
    simp only [Finset.mem_filter] at hp
    refine ⟨p.2, ?_, Prod.ext hp.2.symm rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hmem := mem_repairedBalancedSet_iff_int.mp hp.1
    rwa [hp.2] at hmem

/-- Integer form of Claim `clm:S intersection large` for rows: for $n \ge 16$, every row
intersects `repairedBalancedSet n` in at least $n / 2$ squares. -/
theorem two_mul_card_row_inter_repairedBalancedSet_ge {n : ℕ} (hn : 16 ≤ n) (r : Fin n) :
    n ≤ 2 * ((repairedBalancedSet n).filter fun p : Board n => p.1 = r).card := by
  rw [card_row_repairedBalancedSet_eq_int]
  set G : Finset (Fin n) := Finset.univ.filter fun c : Fin n =>
    (n : ℤ) ≤ 10 * |(r.val : ℤ) - c.val| ∧
      (n : ℤ) ≤ 10 * |(r.val : ℤ) + c.val - ((n : ℤ) - 1)|
  set B₁ : Finset (Fin n) :=
    Finset.univ.filter fun c : Fin n => 10 * |(c.val : ℤ) - (r.val : ℤ)| < (n : ℤ)
  set B₂ : Finset (Fin n) :=
    Finset.univ.filter fun c : Fin n =>
      10 * |(c.val : ℤ) - ((n : ℤ) - 1 - (r.val : ℤ))| < (n : ℤ)
  have hcov : (Finset.univ : Finset (Fin n)) ⊆ G ∪ (B₁ ∪ B₂) := by
    intro c _
    by_cases h1 : (n : ℤ) ≤ 10 * |(r.val : ℤ) - c.val|
    · by_cases h2 : (n : ℤ) ≤ 10 * |(r.val : ℤ) + c.val - ((n : ℤ) - 1)|
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
      · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have heq : (c.val : ℤ) - ((n : ℤ) - 1 - (r.val : ℤ)) =
            (r.val : ℤ) + c.val - ((n : ℤ) - 1) := by ring
        rw [heq]
        omega
    · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [abs_sub_comm (c.val : ℤ) (r.val : ℤ)]
      omega
  have huniv : n ≤ G.card + (B₁.card + B₂.card) := by
    calc n = (Finset.univ : Finset (Fin n)).card := by simp
      _ ≤ (G ∪ (B₁ ∪ B₂)).card := Finset.card_le_card hcov
      _ ≤ G.card + (B₁ ∪ B₂).card := Finset.card_union_le _ _
      _ ≤ G.card + (B₁.card + B₂.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
  have hB₁ : B₁.card ≤ 2 * ((n - 1) / 10) + 1 := card_close_fin_le (by omega) (r.val : ℤ)
  have hB₂ : B₂.card ≤ 2 * ((n - 1) / 10) + 1 :=
    card_close_fin_le (by omega) ((n : ℤ) - 1 - (r.val : ℤ))
  omega

/-- Claim `clm:S intersection large` (rows): for $n \ge 16$, every row of $[n]^2$ intersects
`repairedBalancedSet n` in at least $n / 2$ positions. -/
theorem card_row_inter_repairedBalancedSet_ge {n : ℕ} (hn : 16 ≤ n) (r : Fin n) :
    (n : ℝ) / 2 ≤ (((repairedBalancedSet n).filter fun p : Board n => p.1 = r).card : ℝ) := by
  have hnat : n ≤ 2 * ((repairedBalancedSet n).filter fun p : Board n => p.1 = r).card :=
    two_mul_card_row_inter_repairedBalancedSet_ge hn r
  have hreal : (n : ℝ) ≤
      2 * (((repairedBalancedSet n).filter fun p : Board n => p.1 = r).card : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- Claim `clm:S intersection large` (columns): for $n \ge 16$, every column of $[n]^2$
intersects `repairedBalancedSet n` in at least $n / 2$ positions. -/
theorem card_col_inter_repairedBalancedSet_ge {n : ℕ} (hn : 16 ≤ n) (c : Fin n) :
    (n : ℝ) / 2 ≤ (((repairedBalancedSet n).filter fun p : Board n => p.2 = c).card : ℝ) := by
  have heq :
      ((repairedBalancedSet n).filter fun p : Board n => p.2 = c).card =
        ((repairedBalancedSet n).filter fun p : Board n => p.1 = c).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter] at hp ⊢
      exact ⟨(swap_mem_repairedBalancedSet_iff p).mpr hp.1, hp.2⟩
    · intro p₁ _ p₂ _ h
      have h' := Prod.ext_iff.mp h
      exact Prod.ext h'.2 h'.1
    · intro p hp
      simp only [Finset.mem_filter] at hp
      refine ⟨(p.2, p.1), ?_, Prod.ext rfl rfl⟩
      simp only [Finset.mem_filter]
      exact ⟨(swap_mem_repairedBalancedSet_iff p).mpr hp.1, hp.2⟩
  rw [heq]
  exact card_row_inter_repairedBalancedSet_ge hn c

/-! ### Balanced Non-Line-Sharing Candidates (Claim `clm:many balanced positions`) -/

/-- The set of candidate squares $(x, y) \in [n]^2$ for a target square $(r, c)$ such that
$(r, y)$ and $(x, c)$ are both balanced and $(r, c)$ and $(x, y)$ do not share a toroidal line. -/
noncomputable def balancedCandidates {n : ℕ} (rc : Board n) : Finset (Board n) :=
  @Finset.filter (Board n)
    (fun xy : Board n =>
      IsBalanced n (rc.1, xy.2) ∧ IsBalanced n (xy.1, rc.2) ∧ ¬ShareLine rc xy)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `balancedCandidates`. -/
theorem balancedCandidates_def {n : ℕ} (rc : Board n) :
    balancedCandidates rc =
      @Finset.filter (Board n)
        (fun xy : Board n =>
          IsBalanced n (rc.1, xy.2) ∧ IsBalanced n (xy.1, rc.2) ∧ ¬ShareLine rc xy)
        (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
theorem mem_balancedCandidates_iff {n : ℕ} {rc xy : Board n} :
    xy ∈ balancedCandidates rc ↔
      IsBalanced n (rc.1, xy.2) ∧ IsBalanced n (xy.1, rc.2) ∧ ¬ShareLine rc xy := by
  simp [balancedCandidates]

/-- Claim `clm:many balanced positions`: for $n \ge 60$ and every $(r, c) \in [n]^2$, there are
at least $n^2 / 5$ squares $(x, y) \in [n]^2$ such that $(r, y)$ and $(x, c)$ are balanced and
$(r, c)$ does not share a toroidal line with $(x, y)$. -/
theorem card_balancedCandidates_ge {n : ℕ} (hn : 60 ≤ n) (rc : Board n) :
    (n : ℝ) ^ 2 / 5 ≤ ((balancedCandidates rc).card : ℝ) := by
  classical
  let rowCols : Finset (Fin n) :=
    Finset.univ.filter fun y : Fin n => (rc.1, y) ∈ repairedBalancedSet n
  let colRows : Finset (Fin n) :=
    Finset.univ.filter fun x : Fin n => (x, rc.2) ∈ repairedBalancedSet n
  let Sr : Finset (Fin n) := rowCols.erase rc.2
  let Sc : Finset (Fin n) := colRows.erase rc.1
  have hrow_eq : rowCols.card =
      ((repairedBalancedSet n).filter fun p : Board n => p.1 = rc.1).card := by
    refine Finset.card_bij (fun y _ => (rc.1, y)) ?_ ?_ ?_
    · intro y hy
      simp only [rowCols, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hy ⊢
      exact hy
    · intro _ _ _ _ h
      exact (Prod.ext_iff.mp h).2
    · intro p hp
      simp only [Finset.mem_filter] at hp
      refine ⟨p.2, ?_, Prod.ext hp.2.symm rfl⟩
      simp only [rowCols, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [← hp.2] using hp.1
  have hcol_eq : colRows.card =
      ((repairedBalancedSet n).filter fun p : Board n => p.2 = rc.2).card := by
    refine Finset.card_bij (fun x _ => (x, rc.2)) ?_ ?_ ?_
    · intro x hx
      simp only [colRows, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hx ⊢
      exact hx
    · intro _ _ _ _ h
      exact (Prod.ext_iff.mp h).1
    · intro p hp
      simp only [Finset.mem_filter] at hp
      refine ⟨p.1, ?_, Prod.ext rfl hp.2.symm⟩
      simp only [colRows, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [← hp.2] using hp.1
  have hSr_real : (n : ℝ) / 2 - 1 ≤ (Sr.card : ℝ) := by
    have hrow : (n : ℝ) / 2 ≤ (rowCols.card : ℝ) := by
      rw [hrow_eq]
      exact card_row_inter_repairedBalancedSet_ge (by omega) rc.1
    have herase : rowCols.card ≤ Sr.card + 1 := by
      by_cases hmem : rc.2 ∈ rowCols
      · rw [show Sr.card + 1 = rowCols.card from Finset.card_erase_add_one hmem]
      · rw [show Sr = rowCols from Finset.erase_eq_of_notMem hmem]; omega
    have herase_real : (rowCols.card : ℝ) ≤ (Sr.card : ℝ) + 1 := by exact_mod_cast herase
    linarith
  have hSc_real : (n : ℝ) / 2 - 1 ≤ (Sc.card : ℝ) := by
    have hcol : (n : ℝ) / 2 ≤ (colRows.card : ℝ) := by
      rw [hcol_eq]
      exact card_col_inter_repairedBalancedSet_ge (by omega) rc.2
    have herase : colRows.card ≤ Sc.card + 1 := by
      by_cases hmem : rc.1 ∈ colRows
      · rw [show Sc.card + 1 = colRows.card from Finset.card_erase_add_one hmem]
      · rw [show Sc = colRows from Finset.erase_eq_of_notMem hmem]; omega
    have herase_real : (colRows.card : ℝ) ≤ (Sc.card : ℝ) + 1 := by exact_mod_cast herase
    linarith
  have hsub : (Sc ×ˢ Sr) \ (torDiag1 rc ∪ torDiag2 rc) ⊆ balancedCandidates rc := by
    intro xy hxy
    rw [Finset.mem_sdiff, Finset.mem_product, Finset.mem_union,
      mem_torDiag1_iff, mem_torDiag2_iff, not_or] at hxy
    rcases hxy with ⟨⟨hx, hy⟩, hdiag1, hdiag2⟩
    simp only [Sc, Sr, colRows, rowCols, Finset.mem_erase, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx hy
    rw [mem_balancedCandidates_iff]
    refine ⟨isBalanced_of_mem_repairedBalancedSet hy.2,
      isBalanced_of_mem_repairedBalancedSet hx.2, ?_⟩
    rw [shareLine_iff]
    rintro (hr | hc | ha | hs)
    · exact hx.1 hr.symm
    · exact hy.1 hc.symm
    · exact hdiag1 ha.symm
    · exact hdiag2 hs.symm
  have hcard_cand : ((Sc ×ˢ Sr) \ (torDiag1 rc ∪ torDiag2 rc)).card ≤
      (balancedCandidates rc).card := Finset.card_le_card hsub
  have hsdiff : (Sc ×ˢ Sr).card ≤
      ((Sc ×ˢ Sr) \ (torDiag1 rc ∪ torDiag2 rc)).card + (torDiag1 rc ∪ torDiag2 rc).card := by
    calc (Sc ×ˢ Sr).card
        = ((Sc ×ˢ Sr) \ (torDiag1 rc ∪ torDiag2 rc)).card +
            ((Sc ×ˢ Sr) ∩ (torDiag1 rc ∪ torDiag2 rc)).card :=
          (Finset.card_sdiff_add_card_inter _ _).symm
      _ ≤ ((Sc ×ˢ Sr) \ (torDiag1 rc ∪ torDiag2 rc)).card + (torDiag1 rc ∪ torDiag2 rc).card :=
          Nat.add_le_add_left (Finset.card_le_card Finset.inter_subset_right) _
  have hdiag_union : (torDiag1 rc ∪ torDiag2 rc).card ≤ 2 * n := by
    calc (torDiag1 rc ∪ torDiag2 rc).card
        ≤ (torDiag1 rc).card + (torDiag2 rc).card := Finset.card_union_le _ _
      _ = n + n := by rw [card_torDiag1, card_torDiag2]
      _ = 2 * n := by omega
  have hprod_le : Sc.card * Sr.card ≤ (balancedCandidates rc).card + 2 * n := by
    rw [← Finset.card_product]
    omega
  have hprod_real : (Sc.card : ℝ) * (Sr.card : ℝ) ≤
      ((balancedCandidates rc).card : ℝ) + 2 * (n : ℝ) := by
    exact_mod_cast hprod_le
  have hn_real : (60 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmul : ((n : ℝ) / 2 - 1) * ((n : ℝ) / 2 - 1) ≤ (Sc.card : ℝ) * (Sr.card : ℝ) :=
    mul_le_mul hSc_real hSr_real (by linarith) (by linarith)
  nlinarith

/-! ### Verification of `` (`flag2.png`) -/

/-- Balanced-grid witness on the $20 \times 20$ board (``, `flag2.png`,
`torus.tex:472-477`): row 0 of `repairedBalancedSet 20` has 16 balanced cells, row 1 has 14, and
row 9 has 16. -/
theorem fig_balanced_grid20_example :
    ((repairedBalancedSet 20).filter fun p : Board 20 => p.1 = 0).card = 16 ∧
      ((repairedBalancedSet 20).filter fun p : Board 20 => p.1 = 1).card = 14 ∧
      ((repairedBalancedSet 20).filter fun p : Board 20 => p.1 = 9).card = 16 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [card_row_repairedBalancedSet_eq_int]; decide
  · rw [card_row_repairedBalancedSet_eq_int]; decide
  · rw [card_row_repairedBalancedSet_eq_int]; decide

end Papers.arxiv_2105_11431
