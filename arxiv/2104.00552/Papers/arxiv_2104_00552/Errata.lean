module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Hertz, Anaelle Hertz, Hadrien Mélot,
   "Using Graph Theory to Derive Inequalities for the Bell Numbers", arXiv:2104.00552,
   https://arxiv.org/abs/2104.00552. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Defs
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2104_00552.Tadpole

import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Families
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2104_00552.Basic
import Papers.arxiv_2104_00552.CycleInequalities
import Papers.arxiv_2104_00552.PathTailInequalities

/-!
# Counterexamples for Compiled Source Discrepancies in `arXiv:2104.00552`

This module formalizes concrete counterexamples on genuine carriers for the four compiled-source
discrepancies identified in `ArticleBellSubmissionRevised.tex` of Hertz–Hertz–Mélot (*Using
Graph Theory to Derive Inequalities for the Bell Numbers*, `arXiv:2104.00552`), alongside links
to the corresponding repaired statements.

## Main declarations

* `Papers.arxiv_2104_00552.erratum_tree_stirling_index`: disproves $S(T, k) =
  \genfrac{\{}{\}}{0pt}{}{n - 1}{k}$ (`L191`) on `SimpleGraph.pathGraph 3` at $k = 3$ (cf.
  `duncan_tree_colorPartitionCount`).
* `Papers.arxiv_2104_00552.erratum_cor_nine_p_one_values`,
  `Papers.arxiv_2104_00552.erratum_cor_nine_p_one_sequence`: shows `cor:9` at $p = 1$ retains
  factor $2 = \binom{2}{1}$ on middle terms (`L337`–`L341`, cf. `cor_nine_p_one`,
  `bell_mul_bell_add_lt`).
* `Papers.arxiv_2104_00552.erratum_lem_sixteen_odd`,
  `Papers.arxiv_2104_00552.erratum_lem_sixteen_even`,
  `Papers.arxiv_2104_00552.erratum_cycle_shift_proof_odd`,
  `Papers.arxiv_2104_00552.erratum_cycle_shift_proof_even`: disproves the binomial
  coefficients in `lem:16` (`L435`–`L446`) on `tadpoleGraph 7 0 ⊕g ⊥` and
  `tadpoleGraph 8 0 ⊕g ⊥` and the corresponding proof identities at `n = 9` and `n = 10`
  (`L611`–`L617`, `L646`–`L652`; cf. `lem_sixteen_repaired`, `thm_cycle_shift_lt`).
* `Papers.arxiv_2104_00552.erratum_thm_eighteen_at_three`,
  `Papers.arxiv_2104_00552.erratum_cor_eighteen_at_three`,
  `Papers.arxiv_2104_00552.erratum_example_eighteen_at_three`: disproves strict `<` at $n = 3$
  in `thm:18` (`L476`), its Corollary (`L497`), the $p = 0$ Example (`L514`–`L518`), and Section 4
  bullet 4 (`L695`–`L697`; cf. `thm_eighteen_eq_three`, `thm_eighteen_repaired`,
  `conclusion_four_repaired`).

## Source correspondence

* Section 2 (`L191`): `erratum_tree_stirling_index`.
* Section 3 (`Examples` after `cor:9`, `L337`–`L341`): `erratum_cor_nine_p_one_values`,
  `erratum_cor_nine_p_one_sequence`.
* `lem:16` (`L435`–`L446`) and Theorem `L586` proof (`L601`–`L617`, `L636`–`L654`):
  `erratum_lem_sixteen_odd`, `erratum_lem_sixteen_even`, `erratum_cycle_shift_proof_odd`,
  `erratum_cycle_shift_proof_even`.
* `thm:18` (`L476`), Corollary (`L497`), Example (`L514`–`L518`), Section 4 bullet 4
  (`L695`–`L697`): `erratum_thm_eighteen_at_three`, `erratum_cor_eighteen_at_three`,
  `erratum_example_eighteen_at_three`.

## Formalization Notes

All four items correspond to `README.md#formalization-notes`.
-/

@[expose] public section

open scoped Nat Finset

namespace Papers.arxiv_2104_00552

section SmallBellHelpers

private lemma bell_seven_eight_nine :
    Nat.bell 7 = 877 ∧ Nat.bell 8 = 4140 ∧ Nat.bell 9 = 21147 := by
  have ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6⟩ := bell_values
  have hb7 : Nat.bell 7 = 877 := by
    rw [Nat.bell_succ, show Finset.Iic 6 = {0, 1, 2, 3, 4, 5, 6} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, hb0, hb1, hb2, hb3, hb4, hb5, hb6]
    decide
  have hb8 : Nat.bell 8 = 4140 := by
    rw [Nat.bell_succ, show Finset.Iic 7 = {0, 1, 2, 3, 4, 5, 6, 7} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
    decide
  have hb9 : Nat.bell 9 = 21147 := by
    rw [Nat.bell_succ, show Finset.Iic 8 = {0, 1, 2, 3, 4, 5, 6, 7, 8} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8]
    decide
  exact ⟨hb7, hb8, hb9⟩

private lemma tadpole_three_bot_zero_graphicalBell (r : ℕ) :
    (tadpoleGraph 3 r ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalBell =
      (r + 2).bell - (r + 1).bell := by
  have hB3 := graphicalBell_tadpoleGraph_three_sum r (⊥ : SimpleGraph (Fin 0))
  have hp2 := SimpleGraph.graphicalBell_pathGraph_sum_bot (W := Fin 0) (by omega : 1 ≤ 2 + r)
  have hp3 := SimpleGraph.graphicalBell_pathGraph_sum_bot (W := Fin 0) (by omega : 1 ≤ 3 + r)
  simp only [Nat.card_fin, Nat.zero_add, Finset.sum_range_one, Nat.choose_zero_right,
    one_mul, Nat.add_zero] at hp2 hp3
  rw [show 2 + r - 1 = r + 1 by omega] at hp2
  rw [show 3 + r - 1 = r + 2 by omega] at hp3
  rw [← hp2, ← hp3]
  omega

private lemma tadpole_three_bot_zero_graphicalTwoBell (r : ℕ) :
    (tadpoleGraph 3 r ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalTwoBell =
      (r + 3).bell - (r + 2).bell := by
  have hT3 := graphicalTwoBell_tadpoleGraph_three_sum r (⊥ : SimpleGraph (Fin 0))
  have hp2 := SimpleGraph.graphicalTwoBell_pathGraph_sum_bot (W := Fin 0) (by omega : 1 ≤ 2 + r)
  have hp3 := SimpleGraph.graphicalTwoBell_pathGraph_sum_bot (W := Fin 0) (by omega : 1 ≤ 3 + r)
  simp only [Nat.card_fin, Nat.zero_add, Finset.sum_range_one, Nat.choose_zero_right,
    one_mul, Nat.add_zero] at hp2 hp3
  rw [show (r + 3).bell = (3 + r).bell by rw [Nat.add_comm],
    show (r + 2).bell = (2 + r).bell by rw [Nat.add_comm], ← hp2, ← hp3]
  omega

private lemma path_bot_zero_graphicalBell {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.pathGraph n ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalBell = (n - 1).bell := by
  have h := SimpleGraph.graphicalBell_pathGraph_sum_bot (W := Fin 0) hn
  simp only [Nat.card_fin, Nat.zero_add, Finset.sum_range_one, Nat.choose_zero_right,
    one_mul, Nat.add_zero] at h
  exact h

private lemma path_bot_zero_graphicalTwoBell {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.pathGraph n ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalTwoBell = n.bell := by
  have h := SimpleGraph.graphicalTwoBell_pathGraph_sum_bot (W := Fin 0) hn
  simp only [Nat.card_fin, Nat.zero_add, Finset.sum_range_one, Nat.choose_zero_right,
    one_mul, Nat.add_zero] at h
  exact h

private def isoSumCycleBotZero (n : ℕ) :
    (tadpoleGraph n 0 ⊕g (⊥ : SimpleGraph (Fin 0))) ≃g
      (SimpleGraph.cycleGraph n ⊕g (⊥ : SimpleGraph (Fin 0))) where
  toEquiv := Equiv.sumCongr (isoTadpoleZero n).toEquiv (Equiv.refl (Fin 0))
  map_rel_iff' {x y} := by
    rcases x with a | i <;> rcases y with b | j
    · exact (isoTadpoleZero n).map_rel_iff
    · exact Fin.elim0 j
    · exact Fin.elim0 i
    · exact Fin.elim0 i

end SmallBellHelpers

section Erratum1

/-- Counterexample to `L191` (`arXiv:2104.00552`): on the tree $P_3$ of order $3$ and $k = 3$,
$S(P_3, 3) = 1 \neq 0 = \genfrac{\{}{\}}{0pt}{}{3 - 1}{3}$; the valid formula is
$\genfrac{\{}{\}}{0pt}{}{n - 1}{k - 1}$ (`duncan_tree_colorPartitionCount`). -/
theorem erratum_tree_stirling_index :
    (SimpleGraph.pathGraph 3).IsTree ∧ 1 ≤ 3 ∧ 3 ≤ Nat.card (Fin 3) ∧
      (SimpleGraph.pathGraph 3).colorPartitionCount 3 = 1 ∧
      (Nat.card (Fin 3) - 1).stirlingSecond 3 = 0 ∧
      (SimpleGraph.pathGraph 3).colorPartitionCount 3 ≠
        (Nat.card (Fin 3) - 1).stirlingSecond 3 ∧
      (SimpleGraph.pathGraph 3).colorPartitionCount 3 =
        (Nat.card (Fin 3) - 1).stirlingSecond (3 - 1) := by
  have hT : (SimpleGraph.pathGraph 3).IsTree := SimpleGraph.isTree_pathGraph.2 (by omega)
  have hS := duncan_tree_colorPartitionCount hT (k := 3) (by omega)
  have hcard : Nat.card (Fin 3) = 3 := Nat.card_fin 3
  have h1 : (SimpleGraph.pathGraph 3).colorPartitionCount 3 = 1 := by
    rw [hS, hcard]
    decide
  have h0 : (Nat.card (Fin 3) - 1).stirlingSecond 3 = 0 := by
    rw [hcard]
    decide
  refine ⟨hT, by omega, by rw [hcard], h1, h0, ?_, hS⟩
  omega

end Erratum1

section Erratum2

/-- Counterexample showing `cor:9` at $p = 1$ (`L337`–`L341`, `arXiv:2104.00552`) does not yield
the displayed factor $(B_n + B_{n+1} + B_{n+2})(B_n + B_{n+1})$ without coefficient $2 =
\binom{2}{1}$ on the middle terms (`cor_nine_p_one`): at $n = 1, p = 1$, the `cor:9` LHS and RHS
evaluate to `30` and `35` rather than `24` and `28`. -/
theorem erratum_cor_nine_p_one_values :
    (∑ i ∈ Finset.range 3, (1 + 1).choose i * (1 + i).bell) *
        (∑ i ∈ Finset.range 2, (1 : ℕ).choose i * (1 + i).bell) = 30 ∧
      ((1 : ℕ).bell + 2 * (2 : ℕ).bell + (3 : ℕ).bell) * ((1 : ℕ).bell + (2 : ℕ).bell) = 30 ∧
      ((1 : ℕ).bell + (2 : ℕ).bell + (3 : ℕ).bell) * ((1 : ℕ).bell + (2 : ℕ).bell) = 24 ∧
      (∑ i ∈ Finset.range 3, (1 + 1).choose i * (1 + i - 1).bell) *
        (∑ i ∈ Finset.range 2, (1 : ℕ).choose i * (1 + i + 1).bell) = 35 ∧
      ((0 : ℕ).bell + 2 * (1 : ℕ).bell + (2 : ℕ).bell) * ((2 : ℕ).bell + (3 : ℕ).bell) = 35 ∧
      ((0 : ℕ).bell + (1 : ℕ).bell + (2 : ℕ).bell) * ((2 : ℕ).bell + (3 : ℕ).bell) = 28 ∧
      (30 : ℕ) ≠ 24 ∧ (35 : ℕ) ≠ 28 := by
  have ⟨hb0, hb1, hb2, hb3, _⟩ := bell_values
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose_zero_right, Nat.choose_self, hb0, hb1, hb2, hb3]

/-- Sequence witness showing the $p = 1$ `cor:9` binomial inequality does not algebraically imply
the displayed $p = 1$ inequality (`L337`–`L341`, `arXiv:2104.00552`): for
$(b_0, b_1, b_2, b_3) = (2, 5, 4, 10)$, the binomial form holds ($207 < 224$) while the displayed
inequality fails ($171 < 154$ is false). For Bell numbers, the displayed inequality holds by
strict log-convexity (`bell_mul_bell_add_lt`). -/
theorem erratum_cor_nine_p_one_sequence :
    ∃ b₀ b₁ b₂ b₃ : ℕ, 0 < b₀ ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < b₃ ∧
      (b₁ + 2 * b₂ + b₃) * (b₁ + b₂) < (b₀ + 2 * b₁ + b₂) * (b₂ + b₃) ∧
      ¬ ((b₁ + b₂ + b₃) * (b₁ + b₂) < (b₀ + b₁ + b₂) * (b₂ + b₃)) :=
  ⟨2, 5, 4, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end Erratum2

section Erratum3

/-- Odd-$n$ counterexample to the binomial coefficients in `lem:16` (`L438`, `L443`,
`arXiv:2104.00552`): at $n = 7, r = 0, p = 0$, $\mathcal{B}(H_{7, 0}) = 162 \neq 172$ and
$\mathcal{T}(H_{7, 0}) = 714 \neq 751$ (repaired with unit coefficients in `lem_sixteen_repaired`).
-/
theorem erratum_lem_sixteen_odd :
    3 ≤ 7 ∧ Odd 7 ∧
      (tadpoleGraph 7 0 ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalBell = 162 ∧
      (∑ i ∈ Finset.range ((7 - 3) / 2 + 1), ((7 - 3) / 2).choose i *
        (tadpoleGraph 3 (2 * i + 0) ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalBell) = 172 ∧
      (tadpoleGraph 7 0 ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalBell ≠
        (∑ i ∈ Finset.range ((7 - 3) / 2 + 1), ((7 - 3) / 2).choose i *
          (tadpoleGraph 3 (2 * i + 0) ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalBell) ∧
      (tadpoleGraph 7 0 ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalTwoBell = 714 ∧
      (∑ i ∈ Finset.range ((7 - 3) / 2 + 1), ((7 - 3) / 2).choose i *
        (tadpoleGraph 3 (2 * i + 0) ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalTwoBell) = 751 ∧
      (tadpoleGraph 7 0 ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalTwoBell ≠
        (∑ i ∈ Finset.range ((7 - 3) / 2 + 1), ((7 - 3) / 2).choose i *
          (tadpoleGraph 3 (2 * i + 0) ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalTwoBell) := by
  have ⟨_, hb1, hb2, hb3, hb4, hb5, hb6⟩ := bell_values
  have ⟨hb7, _, _⟩ := bell_seven_eight_nine
  have h16 := lem_sixteen_repaired (W := Fin 0) (n := 7) (by omega) 0
  have hno : ¬ Even 7 := by decide
  simp only [hno, ↓reduceIte, show (7 - 3) / 2 = 2 by omega] at h16
  have hBtrue : (tadpoleGraph 7 0 ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalBell = 162 := by
    rw [h16.1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [tadpole_three_bot_zero_graphicalBell, Nat.add_zero]
    norm_num [hb1, hb2, hb3, hb4, hb5, hb6]
  have hBbin :
      (∑ i ∈ Finset.range ((7 - 3) / 2 + 1), ((7 - 3) / 2).choose i *
          (tadpoleGraph 3 (2 * i + 0) ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalBell) = 172 := by
    rw [show (7 - 3) / 2 = 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [tadpole_three_bot_zero_graphicalBell, Nat.add_zero]
    norm_num [hb1, hb2, hb3, hb4, hb5, hb6]
  have hTtrue : (tadpoleGraph 7 0 ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalTwoBell = 714 := by
    rw [h16.2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [tadpole_three_bot_zero_graphicalTwoBell, Nat.add_zero]
    norm_num [hb2, hb3, hb4, hb5, hb6, hb7]
  have hTbin :
      (∑ i ∈ Finset.range ((7 - 3) / 2 + 1), ((7 - 3) / 2).choose i *
          (tadpoleGraph 3 (2 * i + 0) ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalTwoBell) = 751 := by
    rw [show (7 - 3) / 2 = 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [tadpole_three_bot_zero_graphicalTwoBell, Nat.add_zero]
    norm_num [hb2, hb3, hb4, hb5, hb6, hb7]
  exact ⟨by omega, by decide, hBtrue, hBbin, by omega, hTtrue, hTbin, by omega⟩

/-- Even-$n$ counterexample to the binomial coefficients in `lem:16` (`L439`, `L444`,
`arXiv:2104.00552`): at $n = 8, r = 0, p = 0$, $\mathcal{B}(H_{8, 0}) = 715 \neq 752$ and
$\mathcal{T}(H_{8, 0}) = 3426 \neq 3577$ (repaired with unit coefficients in
`lem_sixteen_repaired`). -/
theorem erratum_lem_sixteen_even :
    3 ≤ 8 ∧ Even 8 ∧
      (tadpoleGraph 8 0 ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalBell = 715 ∧
      ((∑ i ∈ Finset.range ((8 - 4) / 2 + 1), ((8 - 4) / 2).choose i *
        (tadpoleGraph 3 (2 * i + 0 + 1) ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalBell) +
        (SimpleGraph.pathGraph (2 + 0) ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalBell) = 752 ∧
      (tadpoleGraph 8 0 ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalBell ≠
        ((∑ i ∈ Finset.range ((8 - 4) / 2 + 1), ((8 - 4) / 2).choose i *
          (tadpoleGraph 3 (2 * i + 0 + 1) ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalBell) +
          (SimpleGraph.pathGraph (2 + 0) ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalBell) ∧
      (tadpoleGraph 8 0 ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalTwoBell = 3426 ∧
      ((∑ i ∈ Finset.range ((8 - 4) / 2 + 1), ((8 - 4) / 2).choose i *
        (tadpoleGraph 3 (2 * i + 0 + 1) ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalTwoBell) +
        (SimpleGraph.pathGraph (2 + 0) ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalTwoBell) = 3577 ∧
      (tadpoleGraph 8 0 ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalTwoBell ≠
        ((∑ i ∈ Finset.range ((8 - 4) / 2 + 1), ((8 - 4) / 2).choose i *
          (tadpoleGraph 3 (2 * i + 0 + 1) ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalTwoBell) +
          (SimpleGraph.pathGraph (2 + 0) ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalTwoBell) := by
  have ⟨_, hb1, hb2, hb3, hb4, hb5, hb6⟩ := bell_values
  have ⟨hb7, hb8, _⟩ := bell_seven_eight_nine
  have h16 := lem_sixteen_repaired (W := Fin 0) (n := 8) (by omega) 0
  have hev : Even 8 := by decide
  simp only [hev, ↓reduceIte, show (8 - 4) / 2 = 2 by omega] at h16
  have hBtrue : (tadpoleGraph 8 0 ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalBell = 715 := by
    rw [h16.1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [tadpole_three_bot_zero_graphicalBell, path_bot_zero_graphicalBell (by omega : 1 ≤ 2),
      Nat.add_zero]
    norm_num [hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  have hBbin :
      ((∑ i ∈ Finset.range ((8 - 4) / 2 + 1), ((8 - 4) / 2).choose i *
          (tadpoleGraph 3 (2 * i + 0 + 1) ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalBell) +
          (SimpleGraph.pathGraph (2 + 0) ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalBell) = 752 := by
    rw [show (8 - 4) / 2 = 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [tadpole_three_bot_zero_graphicalBell, path_bot_zero_graphicalBell (by omega : 1 ≤ 2),
      Nat.add_zero]
    norm_num [hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  have hTtrue : (tadpoleGraph 8 0 ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalTwoBell = 3426 := by
    rw [h16.2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [tadpole_three_bot_zero_graphicalTwoBell,
      path_bot_zero_graphicalTwoBell (by omega : 1 ≤ 2), Nat.add_zero]
    norm_num [hb2, hb3, hb4, hb5, hb6, hb7, hb8]
  have hTbin :
      ((∑ i ∈ Finset.range ((8 - 4) / 2 + 1), ((8 - 4) / 2).choose i *
          (tadpoleGraph 3 (2 * i + 0 + 1) ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalTwoBell) +
          (SimpleGraph.pathGraph (2 + 0) ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalTwoBell) =
        3577 := by
    rw [show (8 - 4) / 2 = 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [tadpole_three_bot_zero_graphicalTwoBell,
      path_bot_zero_graphicalTwoBell (by omega : 1 ≤ 2), Nat.add_zero]
    norm_num [hb2, hb3, hb4, hb5, hb6, hb7, hb8]
  exact ⟨by omega, hev, hBtrue, hBbin, by omega, hTtrue, hTbin, by omega⟩

private lemma cycle_bot_zero_graphicalBell_nine :
    (SimpleGraph.cycleGraph 9 ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalBell = 3425 := by
  have ⟨_, hb1, hb2, hb3, hb4, hb5, hb6⟩ := bell_values
  have ⟨hb7, hb8, _⟩ := bell_seven_eight_nine
  have h16 := lem_sixteen_repaired (W := Fin 0) (n := 9) (by omega) 0
  have hno : ¬ Even 9 := by decide
  simp only [hno, ↓reduceIte, show (9 - 3) / 2 = 3 by omega] at h16
  rw [← (isoSumCycleBotZero 9).graphicalBell_eq, h16.1, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [tadpole_three_bot_zero_graphicalBell, Nat.add_zero]
  norm_num [hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8]

private lemma cycle_bot_zero_graphicalBell_ten :
    (SimpleGraph.cycleGraph 10 ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalBell = 17722 := by
  have ⟨_, hb1, hb2, hb3, hb4, hb5, hb6⟩ := bell_values
  have ⟨hb7, hb8, hb9⟩ := bell_seven_eight_nine
  have h16 := lem_sixteen_repaired (W := Fin 0) (n := 10) (by omega) 0
  have hev : Even 10 := by decide
  simp only [hev, ↓reduceIte, show (10 - 4) / 2 = 3 by omega] at h16
  rw [← (isoSumCycleBotZero 10).graphicalBell_eq, h16.1, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [tadpole_three_bot_zero_graphicalBell, path_bot_zero_graphicalBell (by omega : 1 ≤ 2),
    Nat.add_zero]
  norm_num [hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9]

/-- Counterexample to the Case 1 binomial expansion (`L611`–`L617`, `arXiv:2104.00552`) in the
proof of the cycle-shift theorem: at $n = 9, p = 0$, $\mathcal{B}(C_7 \oplus_g 2 K_1) = 5014$,
whereas the paper's formula yields $5249$ (the theorem statement itself holds by
`thm_cycle_shift_lt`). -/
theorem erratum_cycle_shift_proof_odd :
    let α : ℕ → ℕ := fun i ↦
      if Even i then ((9 - 3) / 2).choose (i / 2) - 1
      else 2 * ((9 - 5) / 2).choose ((i - 1) / 2)
    (SimpleGraph.cycleGraph 7 ⊕g (⊥ : SimpleGraph (Fin 2))).graphicalBell = 5014 ∧
      ((SimpleGraph.cycleGraph 9 ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalBell +
        ∑ i ∈ Finset.Icc 1 5,
          α i * (tadpoleGraph 3 i ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalBell) = 5249 ∧
      (SimpleGraph.cycleGraph 7 ⊕g (⊥ : SimpleGraph (Fin 2))).graphicalBell ≠
        (SimpleGraph.cycleGraph 9 ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalBell +
          ∑ i ∈ Finset.Icc 1 5,
            α i * (tadpoleGraph 3 i ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalBell := by
  have ⟨_, hb1, hb2, hb3, hb4, hb5, hb6⟩ := bell_values
  have ⟨hb7, hb8, _⟩ := bell_seven_eight_nine
  have h15 := lem_fifteen (by omega : 3 ≤ 7) 0
  have h16_2 := lem_sixteen_repaired (W := Fin 0) (n := 7) (by omega) 2
  have h16_1 := lem_sixteen_repaired (W := Fin 0) (n := 7) (by omega) 1
  have h16_0 := lem_sixteen_repaired (W := Fin 0) (n := 7) (by omega) 0
  have hno : ¬ Even 7 := by decide
  simp only [hno, ↓reduceIte, show (7 - 3) / 2 = 2 by omega] at h16_2 h16_1 h16_0
  have hL : (SimpleGraph.cycleGraph 7 ⊕g (⊥ : SimpleGraph (Fin 2))).graphicalBell = 5014 := by
    rw [h15.1, h16_2.1, h16_1.1, h16_0.1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      tadpole_three_bot_zero_graphicalBell, Nat.add_zero]
    norm_num [hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8]
  have hR :
      (SimpleGraph.cycleGraph 9 ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalBell +
        ∑ i ∈ Finset.Icc 1 5,
          (if Even i then ((9 - 3) / 2).choose (i / 2) - 1
            else 2 * ((9 - 5) / 2).choose ((i - 1) / 2)) *
            (tadpoleGraph 3 i ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalBell = 5249 := by
    rw [cycle_bot_zero_graphicalBell_nine,
      show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [tadpole_three_bot_zero_graphicalBell]
    rw [hb2, hb3, hb4, hb5, hb6, hb7]
    decide
  refine ⟨hL, hR, ?_⟩
  dsimp only
  rw [hL, hR]
  decide

/-- Counterexample to the Case 2 binomial expansion (`L646`–`L652`, `arXiv:2104.00552`) in the
proof of the cycle-shift theorem: at $n = 10, p = 0$, $\mathcal{B}(C_8 \oplus_g 2 K_1) = 25290$,
whereas the paper's formula yields $26303$ (the theorem statement itself holds by
`thm_cycle_shift_lt`). -/
theorem erratum_cycle_shift_proof_even :
    let α : ℕ → ℕ := fun i ↦
      if Odd i then ((10 - 4) / 2).choose ((i - 1) / 2) - 1
      else 2 * ((10 - 6) / 2).choose ((i - 2) / 2)
    (SimpleGraph.cycleGraph 8 ⊕g (⊥ : SimpleGraph (Fin 2))).graphicalBell = 25290 ∧
      ((SimpleGraph.cycleGraph 10 ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalBell +
        (∑ i ∈ Finset.Icc 2 6,
          α i * (tadpoleGraph 3 i ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalBell) +
        (SimpleGraph.pathGraph 4 ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalBell +
        2 * (SimpleGraph.pathGraph 3 ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalBell) = 26303 ∧
      (SimpleGraph.cycleGraph 8 ⊕g (⊥ : SimpleGraph (Fin 2))).graphicalBell ≠
        (SimpleGraph.cycleGraph 10 ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalBell +
          (∑ i ∈ Finset.Icc 2 6,
            α i * (tadpoleGraph 3 i ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalBell) +
          (SimpleGraph.pathGraph 4 ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalBell +
          2 * (SimpleGraph.pathGraph 3 ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalBell := by
  have ⟨_, _, hb2, hb3, hb4, hb5, hb6⟩ := bell_values
  have ⟨hb7, hb8, hb9⟩ := bell_seven_eight_nine
  have h15 := lem_fifteen (by omega : 3 ≤ 8) 0
  have h16_2 := lem_sixteen_repaired (W := Fin 0) (n := 8) (by omega) 2
  have h16_1 := lem_sixteen_repaired (W := Fin 0) (n := 8) (by omega) 1
  have h16_0 := lem_sixteen_repaired (W := Fin 0) (n := 8) (by omega) 0
  have hev : Even 8 := by decide
  simp only [hev, ↓reduceIte, show (8 - 4) / 2 = 2 by omega] at h16_2 h16_1 h16_0
  have hL : (SimpleGraph.cycleGraph 8 ⊕g (⊥ : SimpleGraph (Fin 2))).graphicalBell = 25290 := by
    rw [h15.1, h16_2.1, h16_1.1, h16_0.1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      tadpole_three_bot_zero_graphicalBell,
      path_bot_zero_graphicalBell (by omega : 1 ≤ 2),
      path_bot_zero_graphicalBell (by omega : 1 ≤ 3),
      path_bot_zero_graphicalBell (by omega : 1 ≤ 4), Nat.add_zero]
    norm_num [hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9]
  have hR :
      (SimpleGraph.cycleGraph 10 ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalBell +
        (∑ i ∈ Finset.Icc 2 6,
          (if Odd i then ((10 - 4) / 2).choose ((i - 1) / 2) - 1
            else 2 * ((10 - 6) / 2).choose ((i - 2) / 2)) *
            (tadpoleGraph 3 i ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalBell) +
        (SimpleGraph.pathGraph 4 ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalBell +
        2 * (SimpleGraph.pathGraph 3 ⊕g (⊥ : SimpleGraph (Fin 0))).graphicalBell = 26303 := by
    rw [cycle_bot_zero_graphicalBell_ten,
      show Finset.Icc 2 6 = {2, 3, 4, 5, 6} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [tadpole_three_bot_zero_graphicalBell,
      path_bot_zero_graphicalBell (by omega : 1 ≤ 3),
      path_bot_zero_graphicalBell (by omega : 1 ≤ 4)]
    rw [hb2, hb3, hb4, hb5, hb6, hb7, hb8]
    decide
  refine ⟨hL, hR, ?_⟩
  dsimp only
  rw [hL, hR]
  decide

end Erratum3

section Erratum4

/-- Counterexample to strict inequality at $n = 3$ in `thm:18` (`L476`, `arXiv:2104.00552`):
since $H_{3, 0} \simeq_g C_3$, both $\mathcal{A}(C_3 \oplus_g p K_1)$ and
$\mathcal{A}(H_{3, 0} \oplus_g p K_1)$ are equal (`thm_eighteen_eq_three`), evaluating to $3$ when
$p = 0$. Repaired for $n \ge 4$ in `thm_eighteen_repaired` and weakly in `thm_eighteen_le`. -/
theorem erratum_thm_eighteen_at_three :
    (SimpleGraph.cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 0))).avgColorCount = 3 ∧
      (tadpoleGraph 3 (3 - 3) ⊕g (⊥ : SimpleGraph (Fin 0))).avgColorCount = 3 ∧
      ¬ ((SimpleGraph.cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 0))).avgColorCount <
        (tadpoleGraph 3 (3 - 3) ⊕g (⊥ : SimpleGraph (Fin 0))).avgColorCount) := by
  have ⟨_, hb1, hb2, hb3, _⟩ := bell_values
  have heq : (SimpleGraph.cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 0))).avgColorCount =
      (tadpoleGraph 3 0 ⊕g (⊥ : SimpleGraph (Fin 0))).avgColorCount := thm_eighteen_eq_three
  have hB3 := tadpole_three_bot_zero_graphicalBell 0
  have hT3 := tadpole_three_bot_zero_graphicalTwoBell 0
  simp only [Nat.zero_add] at hB3 hT3
  have hval : (tadpoleGraph 3 0 ⊕g (⊥ : SimpleGraph (Fin 0))).avgColorCount = 3 := by
    rw [SimpleGraph.avgColorCount_def, hB3, hT3, hb1, hb2, hb3]
    norm_num
  have h1 : (SimpleGraph.cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 0))).avgColorCount = 3 :=
    heq.trans hval
  have h2 : (tadpoleGraph 3 (3 - 3) ⊕g (⊥ : SimpleGraph (Fin 0))).avgColorCount = 3 := hval
  exact ⟨h1, h2, by rw [h1, h2]; exact lt_irrefl 3⟩

/-- Counterexample to strict inequality at $n = 3$ in the Corollary after `thm:18` (`L497`,
`arXiv:2104.00552`): at $n = 3, p = 0$, both sides equal $3$. Repaired in `cor_eighteen_eq_three`,
`cor_eighteen_repaired`, and `cor_eighteen_le`. -/
theorem erratum_cor_eighteen_at_three :
    let p := 0
    (∑ j ∈ Finset.Icc 1 (3 - 1), (-1 : ℤ) ^ (j + 1) *
          ∑ i ∈ Finset.range (p + 1), (p.choose i : ℤ) * ((3 + i - j + 1).bell : ℤ)) *
        (∑ i ∈ Finset.range (p + 1),
          (p.choose i : ℤ) * (((3 + i - 1).bell : ℤ) - ((3 + i - 2).bell : ℤ))) = 3 ∧
      (∑ j ∈ Finset.Icc 1 (3 - 1), (-1 : ℤ) ^ (j + 1) *
          ∑ i ∈ Finset.range (p + 1), (p.choose i : ℤ) * ((3 + i - j).bell : ℤ)) *
        (∑ i ∈ Finset.range (p + 1),
          (p.choose i : ℤ) * (((3 + i).bell : ℤ) - ((3 + i - 1).bell : ℤ))) = 3 ∧
      ¬ ((∑ j ∈ Finset.Icc 1 (3 - 1), (-1 : ℤ) ^ (j + 1) *
            ∑ i ∈ Finset.range (p + 1), (p.choose i : ℤ) * ((3 + i - j + 1).bell : ℤ)) *
          (∑ i ∈ Finset.range (p + 1),
            (p.choose i : ℤ) * (((3 + i - 1).bell : ℤ) - ((3 + i - 2).bell : ℤ))) <
        (∑ j ∈ Finset.Icc 1 (3 - 1), (-1 : ℤ) ^ (j + 1) *
            ∑ i ∈ Finset.range (p + 1), (p.choose i : ℤ) * ((3 + i - j).bell : ℤ)) *
          (∑ i ∈ Finset.range (p + 1),
            (p.choose i : ℤ) * (((3 + i).bell : ℤ) - ((3 + i - 1).bell : ℤ)))) := by
  have ⟨_, hb1, hb2, hb3, _⟩ := bell_values
  dsimp only
  have hIcc : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
  rw [hIcc]
  simp only [Nat.zero_add, Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one, one_mul,
    Nat.add_zero, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  norm_num [hb1, hb2, hb3]

/-- Counterexample to strict inequality at $n = 3$ in the $p = 0$ Example after `thm:18`
(`L514`–`L518`) and Section 4 bullet 4 (`L695`–`L697`, `arXiv:2104.00552`): both sides equal $3$.
Repaired in `cor_eighteen_p_zero_repaired`, `conclusion_four_repaired`, and weak
`conclusion_four_le`. -/
theorem erratum_example_eighteen_at_three :
    (((3 - 1).bell : ℤ) - ((3 - 2).bell : ℤ)) *
        (∑ j ∈ Finset.Icc 1 (3 - 1), (-1 : ℤ) ^ (j + 1) * ((3 - j + 1).bell : ℤ)) = 3 ∧
      (((3).bell : ℤ) - ((3 - 1).bell : ℤ)) *
        (∑ j ∈ Finset.Icc 1 (3 - 1), (-1 : ℤ) ^ (j + 1) * ((3 - j).bell : ℤ)) = 3 ∧
      ¬ ((((3 - 1).bell : ℤ) - ((3 - 2).bell : ℤ)) *
          (∑ j ∈ Finset.Icc 1 (3 - 1), (-1 : ℤ) ^ (j + 1) * ((3 - j + 1).bell : ℤ)) <
        (((3).bell : ℤ) - ((3 - 1).bell : ℤ)) *
          (∑ j ∈ Finset.Icc 1 (3 - 1), (-1 : ℤ) ^ (j + 1) * ((3 - j).bell : ℤ))) := by
  have ⟨_, hb1, hb2, hb3, _⟩ := bell_values
  have hIcc : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  norm_num [hb1, hb2, hb3]

end Erratum4

end Papers.arxiv_2104_00552
