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
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2104_00552.Tadpole

import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Cycles
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.DisjointUnion
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Families
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Inequalities
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2104_00552.Basic
import Papers.arxiv_2104_00552.PathTailInequalities

/-!
# Cycle Inequalities and Section 4 Conclusions for `arXiv:2104.00552`

This module formalizes the second half of Section 3 (`thm:18` through `cor:cycle_shift` and its
telescoped $p = 0$ example) and all six Bell-number inequalities listed in Section 4 (`Conclusion`)
of Hertz–Hertz–Mélot (*Using Graph Theory to Derive Inequalities for the Bell Numbers*,
`arXiv:2104.00552`).

## Main declarations

* `Papers.arxiv_2104_00552.thm_eighteen_eq_three`,
  `Papers.arxiv_2104_00552.thm_eighteen_repaired`,
  `Papers.arxiv_2104_00552.thm_eighteen_le`: repaired comparison between
  $\mathcal{A}(C_n \oplus_g p K_1)$ and $\mathcal{A}(H_{3, n - 3} \oplus_g p K_1)$ (`4 ≤ n`
  strict, equality at `n = 3`, weak for `3 ≤ n`), together with its Bell corollaries
  `cor_eighteen_*` and $p = 0$ example `cor_eighteen_p_zero_*`.
* `Papers.arxiv_2104_00552.thm_twelve`, `Papers.arxiv_2104_00552.cor_twelve`,
  `Papers.arxiv_2104_00552.cor_twelve_p_zero`: Theorem `thm:12` comparing
  $\mathcal{A}(P_n \oplus_g p K_1) < \mathcal{A}(C_n \oplus_g p K_1)$ ($n \ge 5$) and its
  Bell-number consequences.
* `Papers.arxiv_2104_00552.thm_cycle_shift_lt`,
  `Papers.arxiv_2104_00552.cor_cycle_shift`,
  `Papers.arxiv_2104_00552.cor_cycle_shift_p_zero`: comparison
  $\mathcal{A}(C_{n - 2} \oplus_g (p + 2) K_1) < \mathcal{A}(C_n \oplus_g p K_1)$ ($n \ge 5$)
  proved via the repaired Lemma `lem:16` and Lemma `lem:15`, its binomial Bell corollary, and
  the telescoped $p = 0$ inequality for $n \ge 4$.
* `Papers.arxiv_2104_00552.conclusion_one`..`Papers.arxiv_2104_00552.conclusion_six`: the six
  summary Bell-number inequalities in Section 4.

## Source correspondence

* `thm:18` (`L476`): `thm_eighteen_eq_three`, `thm_eighteen_repaired`, `thm_eighteen_le`.
* Section 3 (Corollary after `thm:18` and Example `L497`–`L518`): `cor_eighteen_eq_three`,
  `cor_eighteen_repaired`, `cor_eighteen_le`, `cor_eighteen_p_zero_eq_three`,
  `cor_eighteen_p_zero_repaired`, `cor_eighteen_p_zero_le`.
* `thm:12` (`L521`), Corollary (`L550`), and Example (`L559`): `thm_twelve`, `cor_twelve`,
  `cor_twelve_p_zero`.
* Section 3 (Theorem `L586`, Corollary `L663`, Example `L670`–`L687`): `thm_cycle_shift_lt`,
  `cor_cycle_shift`, `cor_cycle_shift_p_zero`.
* Section 4 (`Conclusion`, `L691`–`L701`): `conclusion_one`, `conclusion_two`, `conclusion_three`,
  `conclusion_four_eq_three`, `conclusion_four_repaired`, `conclusion_four_le`, `conclusion_five`,
  `conclusion_six`.

## Formalization Notes

* `thm:18` (`L476`), its Corollary (`L497`), the $p = 0$ Example (`L514`–`L518`), and Section 4
  bullet 4 (`L695`–`L697`) assert strict inequality at $n = 3$, whereas $H_{3, 0} \simeq_g C_3$
  forces equality (`thm_eighteen_eq_three`, `cor_eighteen_eq_three`,
  `cor_eighteen_p_zero_eq_three`).
* The proof of Theorem `L586` (`L597`–`L654`) uses the erroneous binomial coefficients from
  `lem:16`; `thm_cycle_shift_lt` proves the true statement via `lem_sixteen_repaired` and
  `lem_fifteen` (see `Errata`).
-/

@[expose] public section

open scoped Nat Finset

namespace Papers.arxiv_2104_00552

section SharedHelpers

private def isoSumCongr {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e₁ : G₁ ≃g G₂) (e₂ : H₁ ≃g H₂) :
    (G₁ ⊕g H₁) ≃g (G₂ ⊕g H₂) where
  toEquiv := Equiv.sumCongr e₁.toEquiv e₂.toEquiv
  map_rel_iff' {x y} := by
    rcases x with a | i <;> rcases y with b | j
    · exact e₁.map_rel_iff
    · simp
    · simp
    · exact e₂.map_rel_iff

private lemma cycle_sum_bot_graphicalBell {n : ℕ} (hn : 3 ≤ n) (p : ℕ) :
    ((SimpleGraph.cycleGraph n ⊕g (⊥ : SimpleGraph (Fin p))).graphicalBell : ℤ) =
      ∑ j ∈ Finset.Icc 1 (n - 1),
        (-1 : ℤ) ^ (j + 1) *
          ∑ i ∈ Finset.range (p + 1), (p.choose i : ℤ) * ((n + i - j).bell : ℤ) := by
  have h := (prop_five (W := Fin p) hn).1
  rw [Nat.card_fin] at h
  exact h

private lemma cycle_sum_bot_graphicalTwoBell {n : ℕ} (hn : 3 ≤ n) (p : ℕ) :
    ((SimpleGraph.cycleGraph n ⊕g (⊥ : SimpleGraph (Fin p))).graphicalTwoBell : ℤ) =
      ∑ j ∈ Finset.Icc 1 (n - 1),
        (-1 : ℤ) ^ (j + 1) *
          ∑ i ∈ Finset.range (p + 1), (p.choose i : ℤ) * ((n + i - j + 1).bell : ℤ) := by
  have h := (prop_five (W := Fin p) hn).2
  rw [Nat.card_fin] at h
  exact h

private lemma tadpole_three_sum_bot_graphicalBell {n : ℕ} (hn : 3 ≤ n) (p : ℕ) :
    ((tadpoleGraph 3 (n - 3) ⊕g (⊥ : SimpleGraph (Fin p))).graphicalBell : ℤ) =
      ∑ i ∈ Finset.range (p + 1),
        (p.choose i : ℤ) * (((n + i - 1).bell : ℕ) : ℤ) -
      ∑ i ∈ Finset.range (p + 1),
        (p.choose i : ℤ) * (((n + i - 2).bell : ℕ) : ℤ) := by
  have hB3 := graphicalBell_tadpoleGraph_three_sum (n - 3) (⊥ : SimpleGraph (Fin p))
  rw [show 2 + (n - 3) = n - 1 by omega, show 3 + (n - 3) = n by omega] at hB3
  have hBn := SimpleGraph.graphicalBell_pathGraph_sum_bot (W := Fin p) (by omega : 1 ≤ n)
  have hBn1 := SimpleGraph.graphicalBell_pathGraph_sum_bot (W := Fin p) (by omega : 1 ≤ n - 1)
  rw [Nat.card_fin] at hBn hBn1
  have hdiff : ((tadpoleGraph 3 (n - 3) ⊕g (⊥ : SimpleGraph (Fin p))).graphicalBell : ℤ) =
      ((SimpleGraph.pathGraph n ⊕g (⊥ : SimpleGraph (Fin p))).graphicalBell : ℤ) -
        ((SimpleGraph.pathGraph (n - 1) ⊕g (⊥ : SimpleGraph (Fin p))).graphicalBell : ℤ) := by
    omega
  rw [hdiff, hBn, hBn1]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show n - 1 + i - 1 = n + i - 2 by omega]

private lemma tadpole_three_sum_bot_graphicalTwoBell {n : ℕ} (hn : 3 ≤ n) (p : ℕ) :
    ((tadpoleGraph 3 (n - 3) ⊕g (⊥ : SimpleGraph (Fin p))).graphicalTwoBell : ℤ) =
      ∑ i ∈ Finset.range (p + 1), (p.choose i : ℤ) * (((n + i).bell : ℕ) : ℤ) -
      ∑ i ∈ Finset.range (p + 1), (p.choose i : ℤ) * (((n + i - 1).bell : ℕ) : ℤ) := by
  have hT3 := graphicalTwoBell_tadpoleGraph_three_sum (n - 3) (⊥ : SimpleGraph (Fin p))
  rw [show 2 + (n - 3) = n - 1 by omega, show 3 + (n - 3) = n by omega] at hT3
  have hTn := SimpleGraph.graphicalTwoBell_pathGraph_sum_bot (W := Fin p) (by omega : 1 ≤ n)
  have hTn1 := SimpleGraph.graphicalTwoBell_pathGraph_sum_bot (W := Fin p) (by omega : 1 ≤ n - 1)
  rw [Nat.card_fin] at hTn hTn1
  have hdiff : ((tadpoleGraph 3 (n - 3) ⊕g (⊥ : SimpleGraph (Fin p))).graphicalTwoBell : ℤ) =
      ((SimpleGraph.pathGraph n ⊕g (⊥ : SimpleGraph (Fin p))).graphicalTwoBell : ℤ) -
        ((SimpleGraph.pathGraph (n - 1) ⊕g (⊥ : SimpleGraph (Fin p))).graphicalTwoBell : ℤ) := by
    omega
  rw [hdiff, hTn, hTn1]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show n - 1 + i = n + i - 1 by omega]

private lemma path_sum_bot_graphicalBell {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    ((SimpleGraph.pathGraph n ⊕g (⊥ : SimpleGraph (Fin p))).graphicalBell : ℤ) =
      ∑ i ∈ Finset.range (p + 1), (p.choose i : ℤ) * ((n + i - 1).bell : ℤ) := by
  have h := SimpleGraph.graphicalBell_pathGraph_sum_bot (W := Fin p) hn
  rw [Nat.card_fin] at h
  exact_mod_cast h

private lemma path_sum_bot_graphicalTwoBell {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    ((SimpleGraph.pathGraph n ⊕g (⊥ : SimpleGraph (Fin p))).graphicalTwoBell : ℤ) =
      ∑ i ∈ Finset.range (p + 1), (p.choose i : ℤ) * ((n + i).bell : ℤ) := by
  have h := SimpleGraph.graphicalTwoBell_pathGraph_sum_bot (W := Fin p) hn
  rw [Nat.card_fin] at h
  exact_mod_cast h

private lemma tadpole_three_sub_eq_sum_diff (n p : ℕ) :
    (∑ i ∈ Finset.range (p + 1), (p.choose i : ℤ) * ((n + i - 1).bell : ℤ)) -
      (∑ i ∈ Finset.range (p + 1), (p.choose i : ℤ) * ((n + i - 2).bell : ℤ)) =
      ∑ i ∈ Finset.range (p + 1),
        (p.choose i : ℤ) * (((n + i - 1).bell : ℤ) - ((n + i - 2).bell : ℤ)) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma tadpole_three_twoBell_sub_eq_sum_diff (n p : ℕ) :
    (∑ i ∈ Finset.range (p + 1), (p.choose i : ℤ) * ((n + i).bell : ℤ)) -
      (∑ i ∈ Finset.range (p + 1), (p.choose i : ℤ) * ((n + i - 1).bell : ℤ)) =
      ∑ i ∈ Finset.range (p + 1),
        (p.choose i : ℤ) * (((n + i).bell : ℤ) - ((n + i - 1).bell : ℤ)) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma sum_range_shift_two_add_zero (u : ℕ → ℕ) (m : ℕ) :
    (∑ i ∈ Finset.range (m + 1), u (i + 1)) + ∑ i ∈ Finset.range (m + 1), u i =
      (∑ i ∈ Finset.range (m + 2), u i) + ∑ i ∈ Finset.range m, u (i + 1) := by
  rw [Finset.sum_range_succ' u (m + 1), Finset.sum_range_succ' u m]
  ring

end SharedHelpers

section TheoremEighteen

/-- Equality case ($n = 3$) of `thm:18` (`arXiv:2104.00552`):
$\mathcal{A}(C_3 \oplus_g p K_1) = \mathcal{A}(H_{3, 0} \oplus_g p K_1)$. -/
theorem thm_eighteen_eq_three {W : Type*} [Finite W] :
    (SimpleGraph.cycleGraph 3 ⊕g (⊥ : SimpleGraph W)).avgColorCount =
      (tadpoleGraph 3 0 ⊕g (⊥ : SimpleGraph W)).avgColorCount := by
  have he : (SimpleGraph.cycleGraph 3 ⊕g (⊥ : SimpleGraph W)) ≃g
      (tadpoleGraph 3 0 ⊕g (⊥ : SimpleGraph W)) :=
    isoSumCongr (isoTadpoleZero 3).symm SimpleGraph.Iso.refl
  exact he.avgColorCount_eq

/-- Repaired Theorem `thm:18` (`arXiv:2104.00552`, `4 ≤ n`): for all $n \ge 4$ and finite $W$,
$\mathcal{A}(C_n \oplus_g p K_1) < \mathcal{A}(H_{3, n - 3} \oplus_g p K_1)$. -/
theorem thm_eighteen_repaired {W : Type*} [Finite W] {n : ℕ} (hn : 4 ≤ n) :
    (SimpleGraph.cycleGraph n ⊕g (⊥ : SimpleGraph W)).avgColorCount <
      (tadpoleGraph 3 (n - 3) ⊕g (⊥ : SimpleGraph W)).avgColorCount := by
  have he : (SimpleGraph.cycleGraph n ⊕g (⊥ : SimpleGraph W)) ≃g
      (tadpoleGraph n 0 ⊕g (⊥ : SimpleGraph W)) :=
    isoSumCongr (isoTadpoleZero n).symm SimpleGraph.Iso.refl
  rw [he.avgColorCount_eq]
  have h16 := lem_sixteen_repaired (W := W) (by omega : 3 ≤ n) 0
  by_cases heven : Even n
  · obtain ⟨k, rfl⟩ := heven
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hn_eq : m + 2 + (m + 2) = 2 * m + 4 := by omega
    rw [hn_eq] at h16 ⊢
    have hev : Even (2 * m + 4) := ⟨m + 2, by omega⟩
    have hdiv : (2 * m + 4 - 4) / 2 = m := by omega
    simp only [hev, ↓reduceIte, hdiv, Nat.add_zero] at h16
    have hB :
        ((tadpoleGraph (2 * m + 4) 0 ⊕g (⊥ : SimpleGraph W)).graphicalBell : ℚ) =
          ((tadpoleGraph 3 (2 * m + 4 - 3) ⊕g (⊥ : SimpleGraph W)).graphicalBell : ℚ) +
            ((∑ i ∈ Finset.range m,
                ((tadpoleGraph 3 (2 * i + 1) ⊕g (⊥ : SimpleGraph W)).graphicalBell : ℚ)) +
              ((SimpleGraph.pathGraph 2 ⊕g (⊥ : SimpleGraph W)).graphicalBell : ℚ)) := by
      have hBnat := h16.1
      rw [Finset.sum_range_succ, show 2 * m + 1 = 2 * m + 4 - 3 by omega] at hBnat
      exact_mod_cast (by omega :
        (tadpoleGraph (2 * m + 4) 0 ⊕g (⊥ : SimpleGraph W)).graphicalBell =
          (tadpoleGraph 3 (2 * m + 4 - 3) ⊕g (⊥ : SimpleGraph W)).graphicalBell +
            ((∑ i ∈ Finset.range m,
                (tadpoleGraph 3 (2 * i + 1) ⊕g (⊥ : SimpleGraph W)).graphicalBell) +
              (SimpleGraph.pathGraph 2 ⊕g (⊥ : SimpleGraph W)).graphicalBell))
    have hT :
        ((tadpoleGraph (2 * m + 4) 0 ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell : ℚ) =
          ((tadpoleGraph 3 (2 * m + 4 - 3) ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell : ℚ) +
            ((∑ i ∈ Finset.range m,
                ((tadpoleGraph 3 (2 * i + 1) ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell : ℚ)) +
              ((SimpleGraph.pathGraph 2 ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell : ℚ)) := by
      have hTnat := h16.2
      rw [Finset.sum_range_succ, show 2 * m + 1 = 2 * m + 4 - 3 by omega] at hTnat
      exact_mod_cast (by omega :
        (tadpoleGraph (2 * m + 4) 0 ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell =
          (tadpoleGraph 3 (2 * m + 4 - 3) ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell +
            ((∑ i ∈ Finset.range m,
                (tadpoleGraph 3 (2 * i + 1) ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell) +
              (SimpleGraph.pathGraph 2 ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell))
    let U : ℕ ⊕ ℕ → Type _ := Sum.elim (fun r ↦ (Fin 3 ⊕ Fin r) ⊕ W) (fun m ↦ Fin m ⊕ W)
    let F : ∀ x : ℕ ⊕ ℕ, SimpleGraph (U x) := fun
      | .inl r => tadpoleGraph 3 r ⊕g (⊥ : SimpleGraph W)
      | .inr m => SimpleGraph.pathGraph m ⊕g (⊥ : SimpleGraph W)
    have hfin : ∀ x : ℕ ⊕ ℕ, Finite (U x) := by
      rintro (r | m) <;> dsimp [U] <;> infer_instance
    let s : Finset (ℕ ⊕ ℕ) :=
      ((Finset.range m).image (fun i ↦ Sum.inl (2 * i + 1))) ∪ {Sum.inr 2}
    have hdisj : Disjoint ((Finset.range m).image (fun i ↦ Sum.inl (2 * i + 1)))
        ({Sum.inr 2} : Finset (ℕ ⊕ ℕ)) := by
      rw [Finset.disjoint_left]
      intro x hx hmem
      simp only [Finset.mem_image] at hx
      obtain ⟨i, _, rfl⟩ := hx
      simp at hmem
    have hinj : ∀ a ∈ Finset.range m, ∀ b ∈ Finset.range m,
        Sum.inl (2 * a + 1) = (Sum.inl (2 * b + 1) : ℕ ⊕ ℕ) → a = b := fun a _ b _ hab ↦ by
      have h' := Sum.inl.inj hab
      omega
    have hsumB :
        ∑ x ∈ s, (1 : ℚ) * ((F x).graphicalBell : ℚ) =
          (∑ i ∈ Finset.range m,
              ((tadpoleGraph 3 (2 * i + 1) ⊕g (⊥ : SimpleGraph W)).graphicalBell : ℚ)) +
            ((SimpleGraph.pathGraph 2 ⊕g (⊥ : SimpleGraph W)).graphicalBell : ℚ) := by
      dsimp only [s]
      rw [Finset.sum_union hdisj, Finset.sum_image (fun a ha b hb hab ↦ hinj a ha b hb hab),
        Finset.sum_singleton]
      simp only [U, F, one_mul]
      rfl
    have hsumT :
        ∑ x ∈ s, (1 : ℚ) * ((F x).graphicalTwoBell : ℚ) =
          (∑ i ∈ Finset.range m,
              ((tadpoleGraph 3 (2 * i + 1) ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell : ℚ)) +
            ((SimpleGraph.pathGraph 2 ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell : ℚ) := by
      dsimp only [s]
      rw [Finset.sum_union hdisj, Finset.sum_image (fun a ha b hb hab ↦ hinj a ha b hb hab),
        Finset.sum_singleton]
      simp only [U, F, one_mul]
      rfl
    refine SimpleGraph.avgColorCount_lt_of_eq_add_sum (𝕜 := ℚ) (s := s) (α := fun _ ↦ 1)
      (fun _ _ ↦ by norm_num) ⟨Sum.inr 2, by simp [s]⟩ (by linarith) (by linarith) ?_
    intro x hx
    simp only [s, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_singleton] at hx
    rcases hx with ⟨i, hi, rfl⟩ | rfl
    · exact Rat.cast_lt.2
        (avgColorCount_tadpoleGraph_three_sum_bot_lt (by omega : 2 * i + 1 < 2 * m + 4 - 3))
    · have hp2 : (SimpleGraph.pathGraph 2 ⊕g (⊥ : SimpleGraph W)).avgColorCount <
          (SimpleGraph.cycleGraph 3 ⊕g (⊥ : SimpleGraph W)).avgColorCount :=
        avgColorCount_pathGraph_two_sum_lt_cycleGraph_three (⊥ : SimpleGraph W)
      have hc3 : (SimpleGraph.cycleGraph 3 ⊕g (⊥ : SimpleGraph W)).avgColorCount =
          (tadpoleGraph 3 0 ⊕g (⊥ : SimpleGraph W)).avgColorCount := thm_eighteen_eq_three
      have hle : (tadpoleGraph 3 0 ⊕g (⊥ : SimpleGraph W)).avgColorCount ≤
          (tadpoleGraph 3 (2 * m + 4 - 3) ⊕g (⊥ : SimpleGraph W)).avgColorCount :=
        avgColorCount_tadpoleGraph_three_sum_bot_le (by omega)
      exact Rat.cast_lt.2 (lt_of_lt_of_le (hp2.trans_eq hc3) hle)
  · have hodd : Odd n := Nat.not_even_iff_odd.1 heven
    obtain ⟨k, rfl⟩ := hodd
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hn_eq : 2 * (m + 2) + 1 = 2 * m + 5 := by omega
    rw [hn_eq] at h16 ⊢
    have hne : ¬ Even (2 * m + 5) := by
      rintro ⟨t, ht⟩
      omega
    have hdiv : (2 * m + 5 - 3) / 2 = m + 1 := by omega
    simp only [hne, ↓reduceIte, hdiv, Nat.add_zero] at h16
    have hB :
        ((tadpoleGraph (2 * m + 5) 0 ⊕g (⊥ : SimpleGraph W)).graphicalBell : ℚ) =
          ((tadpoleGraph 3 (2 * m + 5 - 3) ⊕g (⊥ : SimpleGraph W)).graphicalBell : ℚ) +
            ∑ i : Fin (m + 1), (1 : ℚ) *
              ((tadpoleGraph 3 (2 * i.val) ⊕g (⊥ : SimpleGraph W)).graphicalBell : ℚ) := by
      have hBnat := h16.1
      rw [Finset.sum_range_succ, show 2 * (m + 1) = 2 * m + 5 - 3 by omega,
        ← Fin.sum_univ_eq_sum_range] at hBnat
      simp only [one_mul]
      exact_mod_cast (by omega :
        (tadpoleGraph (2 * m + 5) 0 ⊕g (⊥ : SimpleGraph W)).graphicalBell =
          (tadpoleGraph 3 (2 * m + 5 - 3) ⊕g (⊥ : SimpleGraph W)).graphicalBell +
            ∑ i : Fin (m + 1),
              (tadpoleGraph 3 (2 * i.val) ⊕g (⊥ : SimpleGraph W)).graphicalBell)
    have hT :
        ((tadpoleGraph (2 * m + 5) 0 ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell : ℚ) =
          ((tadpoleGraph 3 (2 * m + 5 - 3) ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell : ℚ) +
            ∑ i : Fin (m + 1), (1 : ℚ) *
              ((tadpoleGraph 3 (2 * i.val) ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell : ℚ) := by
      have hTnat := h16.2
      rw [Finset.sum_range_succ, show 2 * (m + 1) = 2 * m + 5 - 3 by omega,
        ← Fin.sum_univ_eq_sum_range] at hTnat
      simp only [one_mul]
      exact_mod_cast (by omega :
        (tadpoleGraph (2 * m + 5) 0 ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell =
          (tadpoleGraph 3 (2 * m + 5 - 3) ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell +
            ∑ i : Fin (m + 1),
              (tadpoleGraph 3 (2 * i.val) ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell)
    refine prop_seven (𝕜 := ℚ) (r := m + 1) (by omega)
      (F := fun i : Fin (m + 1) ↦ tadpoleGraph 3 (2 * i.val) ⊕g (⊥ : SimpleGraph W))
      (α := fun _ ↦ 1) (fun _ ↦ by norm_num) hB hT fun i ↦ ?_
    exact avgColorCount_tadpoleGraph_three_sum_bot_lt (by omega : 2 * i.val < 2 * m + 5 - 3)

/-- Weak form of `thm:18` (`arXiv:2104.00552`) valid for all $n \ge 3$:
$\mathcal{A}(C_n \oplus_g p K_1) \le \mathcal{A}(H_{3, n - 3} \oplus_g p K_1)$. -/
theorem thm_eighteen_le {W : Type*} [Finite W] {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.cycleGraph n ⊕g (⊥ : SimpleGraph W)).avgColorCount ≤
      (tadpoleGraph 3 (n - 3) ⊕g (⊥ : SimpleGraph W)).avgColorCount := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · rw [show 3 - 3 = 0 by omega]
    exact thm_eighteen_eq_three.le
  · exact (thm_eighteen_repaired (by omega : 4 ≤ n)).le

private lemma cor_eighteen_rel (n p : ℕ) (hn : 3 ≤ n) :
    let lhs : ℤ :=
      (∑ j ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ (j + 1) *
          ∑ i ∈ Finset.range (p + 1), (p.choose i : ℤ) * ((n + i - j + 1).bell : ℤ)) *
        ∑ i ∈ Finset.range (p + 1),
          (p.choose i : ℤ) * (((n + i - 1).bell : ℤ) - ((n + i - 2).bell : ℤ))
    let rhs : ℤ :=
      (∑ j ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ (j + 1) *
          ∑ i ∈ Finset.range (p + 1), (p.choose i : ℤ) * ((n + i - j).bell : ℤ)) *
        ∑ i ∈ Finset.range (p + 1),
          (p.choose i : ℤ) * (((n + i).bell : ℤ) - ((n + i - 1).bell : ℤ))
    lhs = ((SimpleGraph.cycleGraph n ⊕g (⊥ : SimpleGraph (Fin p))).graphicalTwoBell : ℤ) *
        ((tadpoleGraph 3 (n - 3) ⊕g (⊥ : SimpleGraph (Fin p))).graphicalBell : ℤ) ∧
      rhs = ((tadpoleGraph 3 (n - 3) ⊕g (⊥ : SimpleGraph (Fin p))).graphicalTwoBell : ℤ) *
        ((SimpleGraph.cycleGraph n ⊕g (⊥ : SimpleGraph (Fin p))).graphicalBell : ℤ) := by
  dsimp only
  rw [cycle_sum_bot_graphicalBell hn p, cycle_sum_bot_graphicalTwoBell hn p,
    tadpole_three_sum_bot_graphicalBell hn p, tadpole_three_sum_bot_graphicalTwoBell hn p,
    tadpole_three_sub_eq_sum_diff n p, tadpole_three_twoBell_sub_eq_sum_diff n p]
  exact ⟨rfl, mul_comm _ _⟩

/-- Equality case ($n = 3$) of the Corollary after `thm:18` (`arXiv:2104.00552`, `L497`). -/
theorem cor_eighteen_eq_three (p : ℕ) :
    (∑ j ∈ Finset.Icc 1 2, (-1 : ℤ) ^ (j + 1) *
          ∑ i ∈ Finset.range (p + 1), (p.choose i : ℤ) * ((3 + i - j + 1).bell : ℤ)) *
        (∑ i ∈ Finset.range (p + 1),
          (p.choose i : ℤ) * (((3 + i - 1).bell : ℤ) - ((3 + i - 2).bell : ℤ))) =
      (∑ j ∈ Finset.Icc 1 2, (-1 : ℤ) ^ (j + 1) *
          ∑ i ∈ Finset.range (p + 1), (p.choose i : ℤ) * ((3 + i - j).bell : ℤ)) *
        (∑ i ∈ Finset.range (p + 1),
          (p.choose i : ℤ) * (((3 + i).bell : ℤ) - ((3 + i - 1).bell : ℤ))) := by
  have heq := thm_eighteen_eq_three (W := Fin p)
  rw [SimpleGraph.avgColorCount_eq_avgColorCount_iff] at heq
  have heqZ :
      ((SimpleGraph.cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin p))).graphicalTwoBell : ℤ) *
          ((tadpoleGraph 3 0 ⊕g (⊥ : SimpleGraph (Fin p))).graphicalBell : ℤ) =
        ((tadpoleGraph 3 0 ⊕g (⊥ : SimpleGraph (Fin p))).graphicalTwoBell : ℤ) *
          ((SimpleGraph.cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin p))).graphicalBell : ℤ) := by
    exact_mod_cast heq
  obtain ⟨h1, h2⟩ := cor_eighteen_rel 3 p (by omega)
  rw [show 3 - 1 = 2 by omega, show 3 - 3 = 0 by omega] at h1 h2
  rw [h1, h2]
  exact heqZ

/-- Repaired Corollary after `thm:18` (`arXiv:2104.00552`, `L497`) for $n \ge 4$ and $p \ge 0$. -/
theorem cor_eighteen_repaired {n : ℕ} (hn : 4 ≤ n) (p : ℕ) :
    (∑ j ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ (j + 1) *
          ∑ i ∈ Finset.range (p + 1), (p.choose i : ℤ) * ((n + i - j + 1).bell : ℤ)) *
        (∑ i ∈ Finset.range (p + 1),
          (p.choose i : ℤ) * (((n + i - 1).bell : ℤ) - ((n + i - 2).bell : ℤ))) <
      (∑ j ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ (j + 1) *
          ∑ i ∈ Finset.range (p + 1), (p.choose i : ℤ) * ((n + i - j).bell : ℤ)) *
        (∑ i ∈ Finset.range (p + 1),
          (p.choose i : ℤ) * (((n + i).bell : ℤ) - ((n + i - 1).bell : ℤ))) := by
  have hlt := thm_eighteen_repaired (W := Fin p) hn
  rw [SimpleGraph.avgColorCount_lt_avgColorCount_iff] at hlt
  have hltZ :
      ((SimpleGraph.cycleGraph n ⊕g (⊥ : SimpleGraph (Fin p))).graphicalTwoBell : ℤ) *
          ((tadpoleGraph 3 (n - 3) ⊕g (⊥ : SimpleGraph (Fin p))).graphicalBell : ℤ) <
        ((tadpoleGraph 3 (n - 3) ⊕g (⊥ : SimpleGraph (Fin p))).graphicalTwoBell : ℤ) *
          ((SimpleGraph.cycleGraph n ⊕g (⊥ : SimpleGraph (Fin p))).graphicalBell : ℤ) := by
    exact_mod_cast hlt
  obtain ⟨h1, h2⟩ := cor_eighteen_rel n p (by omega)
  rw [h1, h2]
  exact hltZ

/-- Weak form of the Corollary after `thm:18` (`arXiv:2104.00552`, `L497`) valid for all $n \ge 3$.
-/
theorem cor_eighteen_le {n : ℕ} (hn : 3 ≤ n) (p : ℕ) :
    (∑ j ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ (j + 1) *
          ∑ i ∈ Finset.range (p + 1), (p.choose i : ℤ) * ((n + i - j + 1).bell : ℤ)) *
        (∑ i ∈ Finset.range (p + 1),
          (p.choose i : ℤ) * (((n + i - 1).bell : ℤ) - ((n + i - 2).bell : ℤ))) ≤
      (∑ j ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ (j + 1) *
          ∑ i ∈ Finset.range (p + 1), (p.choose i : ℤ) * ((n + i - j).bell : ℤ)) *
        (∑ i ∈ Finset.range (p + 1),
          (p.choose i : ℤ) * (((n + i).bell : ℤ) - ((n + i - 1).bell : ℤ))) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simpa using (cor_eighteen_eq_three p).le
  · exact (cor_eighteen_repaired (by omega : 4 ≤ n) p).le

/-- Equality case ($n = 3$) of the $p = 0$ Example after `thm:18` (`arXiv:2104.00552`,
`L514`–`L518`). -/
theorem cor_eighteen_p_zero_eq_three :
    (((3 - 1).bell : ℤ) - ((3 - 2).bell : ℤ)) *
        (∑ j ∈ Finset.Icc 1 (3 - 1), (-1 : ℤ) ^ (j + 1) * ((3 - j + 1).bell : ℤ)) =
      (((3).bell : ℤ) - ((3 - 1).bell : ℤ)) *
        (∑ j ∈ Finset.Icc 1 (3 - 1), (-1 : ℤ) ^ (j + 1) * ((3 - j).bell : ℤ)) := by
  have h := cor_eighteen_eq_three 0
  simp only [Nat.zero_add, Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one, one_mul,
    Nat.add_zero] at h
  linarith

/-- Repaired $p = 0$ Example after `thm:18` (`arXiv:2104.00552`, `L514`–`L518`): strict
inequality holds for all $n \ge 2$ with $n \neq 3$. -/
theorem cor_eighteen_p_zero_repaired {n : ℕ} (hn : 2 ≤ n) (hne : n ≠ 3) :
    (((n - 1).bell : ℤ) - ((n - 2).bell : ℤ)) *
        (∑ j ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ (j + 1) * ((n - j + 1).bell : ℤ)) <
      ((n.bell : ℤ) - ((n - 1).bell : ℤ)) *
        (∑ j ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ (j + 1) * ((n - j).bell : ℤ)) := by
  rcases lt_trichotomy n 3 with hn2 | h3 | hn4
  · obtain rfl : n = 2 := by omega
    have ⟨hb0, hb1, hb2, _⟩ := bell_values
    norm_num [hb0, hb1, hb2]
  · exact absurd h3 hne
  · have h := cor_eighteen_repaired (by omega : 4 ≤ n) 0
    simp only [Nat.zero_add, Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one, one_mul,
      Nat.add_zero] at h
    linarith

/-- Weak form of the $p = 0$ Example after `thm:18` (`arXiv:2104.00552`, `L514`–`L518`) valid
for all $n \ge 2$. -/
theorem cor_eighteen_p_zero_le {n : ℕ} (hn : 2 ≤ n) :
    (((n - 1).bell : ℤ) - ((n - 2).bell : ℤ)) *
        (∑ j ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ (j + 1) * ((n - j + 1).bell : ℤ)) ≤
      ((n.bell : ℤ) - ((n - 1).bell : ℤ)) *
        (∑ j ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ (j + 1) * ((n - j).bell : ℤ)) := by
  rcases eq_or_ne n 3 with rfl | hne
  · exact cor_eighteen_p_zero_eq_three.le
  · exact (cor_eighteen_p_zero_repaired hn hne).le

end TheoremEighteen

section TheoremTwelve

/-- Theorem `thm:12` (`arXiv:2104.00552`, `L521`): for all $n \ge 5$ and finite $W$
(representing $p K_1$), $\mathcal{A}(C_n \oplus_g p K_1) > \mathcal{A}(P_n \oplus_g p K_1)$. -/
theorem thm_twelve {W : Type*} [Finite W] {n : ℕ} (hn : 5 ≤ n) :
    (SimpleGraph.pathGraph n ⊕g (⊥ : SimpleGraph W)).avgColorCount <
      (SimpleGraph.cycleGraph n ⊕g (⊥ : SimpleGraph W)).avgColorCount := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  have h1 : (SimpleGraph.cycleGraph (m + 4) ⊕g (⊥ : SimpleGraph W)).avgColorCount <
      (tadpoleGraph 3 (m + 1) ⊕g (⊥ : SimpleGraph W)).avgColorCount :=
    thm_eighteen_repaired (W := W) (n := m + 4) (by omega)
  have h2 : (tadpoleGraph 3 (m + 1) ⊕g (⊥ : SimpleGraph W)).avgColorCount <
      (SimpleGraph.pathGraph (m + 5) ⊕g (⊥ : SimpleGraph W)).avgColorCount :=
    thm_ten (W := W) (n := m + 4) (by omega)
  have hlt := h1.trans h2
  rw [SimpleGraph.avgColorCount_lt_avgColorCount_iff] at hlt ⊢
  have hltZ :
      ((SimpleGraph.cycleGraph (m + 4) ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell : ℤ) *
          ((SimpleGraph.pathGraph (m + 5) ⊕g (⊥ : SimpleGraph W)).graphicalBell : ℤ) <
        ((SimpleGraph.pathGraph (m + 5) ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell : ℤ) *
          ((SimpleGraph.cycleGraph (m + 4) ⊕g (⊥ : SimpleGraph W)).graphicalBell : ℤ) := by
    exact_mod_cast hlt
  have hBZ : ((SimpleGraph.cycleGraph (m + 5) ⊕g (⊥ : SimpleGraph W)).graphicalBell : ℤ) =
      ((SimpleGraph.pathGraph (m + 5) ⊕g (⊥ : SimpleGraph W)).graphicalBell : ℤ) -
        ((SimpleGraph.cycleGraph (m + 4) ⊕g (⊥ : SimpleGraph W)).graphicalBell : ℤ) := by
    rw [show m + 5 = (m + 1) + 4 by omega, show m + 4 = (m + 1) + 3 by omega]
    have hB' := SimpleGraph.graphicalBell_cycleGraph_add_four_sum (m + 1) (⊥ : SimpleGraph W)
    omega
  have hTZ : ((SimpleGraph.cycleGraph (m + 5) ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell : ℤ) =
      ((SimpleGraph.pathGraph (m + 5) ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell : ℤ) -
        ((SimpleGraph.cycleGraph (m + 4) ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell : ℤ) := by
    rw [show m + 5 = (m + 1) + 4 by omega, show m + 4 = (m + 1) + 3 by omega]
    have hT' := SimpleGraph.graphicalTwoBell_cycleGraph_add_four_sum (m + 1) (⊥ : SimpleGraph W)
    omega
  have hgoalZ :
      ((SimpleGraph.pathGraph (m + 5) ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell : ℤ) *
          ((SimpleGraph.cycleGraph (m + 5) ⊕g (⊥ : SimpleGraph W)).graphicalBell : ℤ) <
        ((SimpleGraph.cycleGraph (m + 5) ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell : ℤ) *
          ((SimpleGraph.pathGraph (m + 5) ⊕g (⊥ : SimpleGraph W)).graphicalBell : ℤ) := by
    rw [hBZ, hTZ]
    linarith
  exact_mod_cast hgoalZ

/-- Corollary after `thm:12` (`arXiv:2104.00552`, `L550`): for $n \ge 5$ and $p \ge 0$,
$\left(\sum_{i=0}^p \binom{p}{i} B_{n+i-1}\right)
\left(\sum_{j=1}^{n-1} (-1)^{j+1} \sum_{i=0}^p \binom{p}{i} B_{n+i-j+1}\right) >
\left(\sum_{i=0}^p \binom{p}{i} B_{n+i}\right)
\left(\sum_{j=1}^{n-1} (-1)^{j+1} \sum_{i=0}^p \binom{p}{i} B_{n+i-j}\right)$. -/
theorem cor_twelve {n : ℕ} (hn : 5 ≤ n) (p : ℕ) :
    (∑ i ∈ Finset.range (p + 1), (p.choose i : ℤ) * ((n + i).bell : ℤ)) *
        (∑ j ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ (j + 1) *
          ∑ i ∈ Finset.range (p + 1), (p.choose i : ℤ) * ((n + i - j).bell : ℤ)) <
      (∑ i ∈ Finset.range (p + 1), (p.choose i : ℤ) * ((n + i - 1).bell : ℤ)) *
        (∑ j ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ (j + 1) *
          ∑ i ∈ Finset.range (p + 1), (p.choose i : ℤ) * ((n + i - j + 1).bell : ℤ)) := by
  have hlt := thm_twelve (W := Fin p) hn
  rw [SimpleGraph.avgColorCount_lt_avgColorCount_iff] at hlt
  have hltZ :
      ((SimpleGraph.pathGraph n ⊕g (⊥ : SimpleGraph (Fin p))).graphicalTwoBell : ℤ) *
          ((SimpleGraph.cycleGraph n ⊕g (⊥ : SimpleGraph (Fin p))).graphicalBell : ℤ) <
        ((SimpleGraph.cycleGraph n ⊕g (⊥ : SimpleGraph (Fin p))).graphicalTwoBell : ℤ) *
          ((SimpleGraph.pathGraph n ⊕g (⊥ : SimpleGraph (Fin p))).graphicalBell : ℤ) := by
    exact_mod_cast hlt
  rw [path_sum_bot_graphicalTwoBell (by omega) p,
    cycle_sum_bot_graphicalBell (by omega) p,
    cycle_sum_bot_graphicalTwoBell (by omega) p,
    path_sum_bot_graphicalBell (by omega) p] at hltZ
  linarith

/-- Example after `thm:12` (`p = 0`, `arXiv:2104.00552`, `L559`): for all $n \ge 5$,
$B_n \sum_{j=1}^{n-1} (-1)^{j+1} B_{n-j} < B_{n-1} \sum_{j=1}^{n-1} (-1)^{j+1} B_{n-j+1}$. -/
theorem cor_twelve_p_zero {n : ℕ} (hn : 5 ≤ n) :
    (n.bell : ℤ) *
        (∑ j ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ (j + 1) * ((n - j).bell : ℤ)) <
      ((n - 1).bell : ℤ) *
        (∑ j ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ (j + 1) * ((n - j + 1).bell : ℤ)) := by
  have h := cor_twelve hn 0
  simp only [Nat.zero_add, Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one, one_mul,
    Nat.add_zero] at h
  exact h

end TheoremTwelve

section CycleShift

private lemma sum_range_odd_split (A : ℕ → ℕ) (m : ℕ) :
    (∑ i ∈ Finset.range (m + 1), A (2 * i + 2)) + (∑ i ∈ Finset.range (m + 1), A (2 * i)) =
      (∑ i ∈ Finset.range (m + 2), A (2 * i)) + ∑ i ∈ Finset.range m, A (2 * (i + 1)) := by
  have heq : ∑ i ∈ Finset.range (m + 1), A (2 * i + 2) =
      ∑ i ∈ Finset.range (m + 1), A (2 * (i + 1)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [show 2 * i + 2 = 2 * (i + 1) by omega]
  rw [heq]
  simpa only [mul_add, mul_one] using sum_range_shift_two_add_zero (fun k ↦ A (2 * k)) m

private lemma tadpole_three_lt_cycle_of_le {n k : ℕ} (hn : 5 ≤ n) (hk : k ≤ n - 4) (p : ℕ) :
    (tadpoleGraph 3 k ⊕g (⊥ : SimpleGraph (Fin p))).avgColorCount <
      (SimpleGraph.cycleGraph n ⊕g (⊥ : SimpleGraph (Fin p))).avgColorCount := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  have h1 := avgColorCount_tadpoleGraph_three_sum_bot_le (W := Fin p) (by omega : k ≤ m + 1)
  have h2 : (tadpoleGraph 3 (m + 1) ⊕g (⊥ : SimpleGraph (Fin p))).avgColorCount <
      (SimpleGraph.pathGraph (m + 5) ⊕g (⊥ : SimpleGraph (Fin p))).avgColorCount :=
    thm_ten (W := Fin p) (n := m + 4) (by omega)
  have h3 := thm_twelve (W := Fin p) (by omega : 5 ≤ m + 5)
  exact lt_of_le_of_lt h1 (h2.trans h3)

/-- Theorem comparing cycles with shifted isolated vertices (`arXiv:2104.00552`, `L586`): for all
$n \ge 5$ and $p \ge 0$,
$\mathcal{A}(C_{n - 2} \oplus_g (p + 2) K_1) < \mathcal{A}(C_n \oplus_g p K_1)$. -/
theorem thm_cycle_shift_lt {n : ℕ} (hn : 5 ≤ n) (p : ℕ) :
    (SimpleGraph.cycleGraph (n - 2) ⊕g (⊥ : SimpleGraph (Fin (p + 2)))).avgColorCount <
      (SimpleGraph.cycleGraph n ⊕g (⊥ : SimpleGraph (Fin p))).avgColorCount := by
  let U : ℕ ⊕ ℕ → Type := Sum.elim (fun r ↦ (Fin 3 ⊕ Fin r) ⊕ Fin p) (fun m ↦ Fin m ⊕ Fin p)
  let F : ∀ x : ℕ ⊕ ℕ, SimpleGraph (U x) := fun
    | .inl r => tadpoleGraph 3 r ⊕g (⊥ : SimpleGraph (Fin p))
    | .inr m => SimpleGraph.pathGraph m ⊕g (⊥ : SimpleGraph (Fin p))
  have hfin : ∀ x : ℕ ⊕ ℕ, Finite (U x) := by
    rintro (r | m) <;> dsimp [U] <;> infer_instance
  by_cases heven : Even n
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 6 := by
      rcases heven with ⟨k, rfl⟩
      exact ⟨k - 3, by omega⟩
    let H := SimpleGraph.cycleGraph (2 * m + 6) ⊕g (⊥ : SimpleGraph (Fin p))
    have heH : H ≃g (tadpoleGraph (2 * m + 6) 0 ⊕g (⊥ : SimpleGraph (Fin p))) :=
      isoSumCongr (isoTadpoleZero (2 * m + 6)).symm SimpleGraph.Iso.refl
    have hH_B : H.graphicalBell =
        (tadpoleGraph (2 * m + 6) 0 ⊕g (⊥ : SimpleGraph (Fin p))).graphicalBell :=
      heH.graphicalBell_eq
    have hH_T : H.graphicalTwoBell =
        (tadpoleGraph (2 * m + 6) 0 ⊕g (⊥ : SimpleGraph (Fin p))).graphicalTwoBell :=
      heH.graphicalTwoBell_eq
    have hev6 : Even (2 * m + 6) := ⟨m + 3, by omega⟩
    have hev4 : Even (2 * m + 4) := ⟨m + 2, by omega⟩
    have h15 := lem_fifteen (by omega : 3 ≤ 2 * m + 4) p
    have h16n := lem_sixteen_repaired (W := Fin p) (by omega : 3 ≤ 2 * m + 6) 0
    have h16_2 := lem_sixteen_repaired (W := Fin p) (by omega : 3 ≤ 2 * m + 4) 2
    have h16_1 := lem_sixteen_repaired (W := Fin p) (by omega : 3 ≤ 2 * m + 4) 1
    have h16_0 := lem_sixteen_repaired (W := Fin p) (by omega : 3 ≤ 2 * m + 4) 0
    simp only [hev6, hev4, ↓reduceIte, show (2 * m + 6 - 4) / 2 = m + 1 by omega,
      show (2 * m + 4 - 4) / 2 = m by omega, Nat.add_zero] at h16n h16_2 h16_1 h16_0
    let A (r : ℕ) := (tadpoleGraph 3 r ⊕g (⊥ : SimpleGraph (Fin p))).graphicalBell
    let A₂ (r : ℕ) := (tadpoleGraph 3 r ⊕g (⊥ : SimpleGraph (Fin p))).graphicalTwoBell
    let P (k : ℕ) := (SimpleGraph.pathGraph k ⊕g (⊥ : SimpleGraph (Fin p))).graphicalBell
    let P₂ (k : ℕ) := (SimpleGraph.pathGraph k ⊕g (⊥ : SimpleGraph (Fin p))).graphicalTwoBell
    have hsplitB :
        (∑ i ∈ Finset.range (m + 1), A (2 * i + 2 + 1)) +
            (∑ i ∈ Finset.range (m + 1), A (2 * i + 0 + 1)) =
          (∑ i ∈ Finset.range (m + 2), A (2 * i + 1)) +
            ∑ i ∈ Finset.range m, A (2 * (i + 1) + 1) := by
      simpa only [mul_add, mul_one] using sum_range_shift_two_add_zero (fun k ↦ A (2 * k + 1)) m
    have hsplitT :
        (∑ i ∈ Finset.range (m + 1), A₂ (2 * i + 2 + 1)) +
            (∑ i ∈ Finset.range (m + 1), A₂ (2 * i + 0 + 1)) =
          (∑ i ∈ Finset.range (m + 2), A₂ (2 * i + 1)) +
            ∑ i ∈ Finset.range m, A₂ (2 * (i + 1) + 1) := by
      simpa only [mul_add, mul_one] using sum_range_shift_two_add_zero (fun k ↦ A₂ (2 * k + 1)) m
    have hsumB_nat :
        (SimpleGraph.cycleGraph (2 * m + 4) ⊕g (⊥ : SimpleGraph (Fin (p + 2)))).graphicalBell =
          H.graphicalBell +
            ((∑ i ∈ Finset.range m, A (2 * (i + 1) + 1)) +
              2 * (∑ i ∈ Finset.range (m + 1), A (2 * i + 2)) + P 4 + 2 * P 3) := by
      have hhB : H.graphicalBell = (∑ i ∈ Finset.range (m + 2), A (2 * i + 1)) + P 2 := by
        rw [hH_B, h16n.1]
      rw [h15.1, h16_2.1, h16_1.1, h16_0.1]
      change (∑ i ∈ Finset.range (m + 1), A (2 * i + 2 + 1)) + P 4 +
            2 * ((∑ i ∈ Finset.range (m + 1), A (2 * i + 1 + 1)) + P 3) +
            ((∑ i ∈ Finset.range (m + 1), A (2 * i + 0 + 1)) + P 2) = _
      have heq1 : ∑ i ∈ Finset.range (m + 1), A (2 * i + 1 + 1) =
          ∑ i ∈ Finset.range (m + 1), A (2 * i + 2) :=
        Finset.sum_congr rfl fun i _ ↦ by ring_nf
      rw [heq1, hhB]
      omega
    have hsumT_nat :
        (SimpleGraph.cycleGraph (2 * m + 4) ⊕g
            (⊥ : SimpleGraph (Fin (p + 2)))).graphicalTwoBell =
          H.graphicalTwoBell +
            ((∑ i ∈ Finset.range m, A₂ (2 * (i + 1) + 1)) +
              2 * (∑ i ∈ Finset.range (m + 1), A₂ (2 * i + 2)) + P₂ 4 + 2 * P₂ 3) := by
      have hhT : H.graphicalTwoBell = (∑ i ∈ Finset.range (m + 2), A₂ (2 * i + 1)) + P₂ 2 := by
        rw [hH_T, h16n.2]
      rw [h15.2, h16_2.2, h16_1.2, h16_0.2]
      change (∑ i ∈ Finset.range (m + 1), A₂ (2 * i + 2 + 1)) + P₂ 4 +
            2 * ((∑ i ∈ Finset.range (m + 1), A₂ (2 * i + 1 + 1)) + P₂ 3) +
            ((∑ i ∈ Finset.range (m + 1), A₂ (2 * i + 0 + 1)) + P₂ 2) = _
      have heq1 : ∑ i ∈ Finset.range (m + 1), A₂ (2 * i + 1 + 1) =
          ∑ i ∈ Finset.range (m + 1), A₂ (2 * i + 2) :=
        Finset.sum_congr rfl fun i _ ↦ by ring_nf
      rw [heq1, hhT]
      omega
    let s1 : Finset (ℕ ⊕ ℕ) := (Finset.range m).image fun i ↦ Sum.inl (2 * (i + 1) + 1)
    let s2 : Finset (ℕ ⊕ ℕ) := (Finset.range (m + 1)).image fun i ↦ Sum.inl (2 * i + 2)
    let s3 : Finset (ℕ ⊕ ℕ) := {Sum.inr 4, Sum.inr 3}
    let s : Finset (ℕ ⊕ ℕ) := s1 ∪ s2 ∪ s3
    let α : ℕ ⊕ ℕ → ℚ := Sum.elim (fun k ↦ if Even k then 2 else 1) (fun k ↦ if k = 3 then 2 else 1)
    have hd12 : Disjoint s1 s2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [s1, Finset.mem_image] at hx1
      simp only [s2, Finset.mem_image] at hx2
      obtain ⟨i, _, rfl⟩ := hx1
      obtain ⟨j, _, hj⟩ := hx2
      have := Sum.inl.inj hj
      omega
    have hd123 : Disjoint (s1 ∪ s2) s3 := by
      rw [Finset.disjoint_left]
      intro x hx12 hx3
      simp only [s1, s2, Finset.mem_union, Finset.mem_image] at hx12
      simp only [s3, Finset.mem_insert, Finset.mem_singleton] at hx3
      rcases hx12 with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ <;>
        rcases hx3 with h | h <;> exact Sum.inl_ne_inr h
    have hi1 : ∀ a ∈ Finset.range m, ∀ b ∈ Finset.range m,
        Sum.inl (2 * (a + 1) + 1) = (Sum.inl (2 * (b + 1) + 1) : ℕ ⊕ ℕ) → a = b :=
      fun a _ b _ h ↦ by have := Sum.inl.inj h; omega
    have hi2 : ∀ a ∈ Finset.range (m + 1), ∀ b ∈ Finset.range (m + 1),
        Sum.inl (2 * a + 2) = (Sum.inl (2 * b + 2) : ℕ ⊕ ℕ) → a = b :=
      fun a _ b _ h ↦ by have := Sum.inl.inj h; omega
    have hsum_eval : ∀ (g : ∀ x, ℕ),
        (∑ x ∈ s, α x * (g x : ℚ)) =
          (∑ i ∈ Finset.range m, (g (Sum.inl (2 * (i + 1) + 1)) : ℚ)) +
            2 * (∑ i ∈ Finset.range (m + 1), (g (Sum.inl (2 * i + 2)) : ℚ)) +
            (g (Sum.inr 4) : ℚ) + 2 * (g (Sum.inr 3) : ℚ) := fun g ↦ by
      dsimp only [s]
      rw [Finset.sum_union hd123, Finset.sum_union hd12]
      dsimp only [s1, s2, s3]
      rw [Finset.sum_image (fun a ha b hb h ↦ hi1 a ha b hb h),
        Finset.sum_image (fun a ha b hb h ↦ hi2 a ha b hb h),
        Finset.sum_pair (by decide : (Sum.inr 4 : ℕ ⊕ ℕ) ≠ Sum.inr 3)]
      have ht1 : ∀ i ∈ Finset.range m,
          α (Sum.inl (2 * (i + 1) + 1)) * (g (Sum.inl (2 * (i + 1) + 1)) : ℚ) =
            (g (Sum.inl (2 * (i + 1) + 1)) : ℚ) := fun i _ ↦ by
        have hne_ev : ¬ Even (2 * (i + 1) + 1) := by rintro ⟨t, ht⟩; omega
        simp [α, hne_ev]
      have ht2 : ∀ i ∈ Finset.range (m + 1),
          α (Sum.inl (2 * i + 2)) * (g (Sum.inl (2 * i + 2)) : ℚ) =
            2 * (g (Sum.inl (2 * i + 2)) : ℚ) := fun i _ ↦ by
        have hev : Even (2 * i + 2) := ⟨i + 1, by omega⟩
        simp [α, hev]
      rw [Finset.sum_congr rfl ht1, Finset.sum_congr rfl ht2, ← Finset.mul_sum]
      simp only [α, Sum.elim_inr, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte, one_mul]
      ring
    have hB_eq :
        ((SimpleGraph.cycleGraph (2 * m + 4) ⊕g (⊥ : SimpleGraph (Fin (p + 2)))).graphicalBell :
            ℚ) =
          (H.graphicalBell : ℚ) + ∑ x ∈ s, α x * ((F x).graphicalBell : ℚ) := by
      rw [hsum_eval (fun x ↦ (F x).graphicalBell)]
      exact_mod_cast hsumB_nat
    have hT_eq :
        ((SimpleGraph.cycleGraph (2 * m + 4) ⊕g
            (⊥ : SimpleGraph (Fin (p + 2)))).graphicalTwoBell : ℚ) =
          (H.graphicalTwoBell : ℚ) + ∑ x ∈ s, α x * ((F x).graphicalTwoBell : ℚ) := by
      rw [hsum_eval (fun x ↦ (F x).graphicalTwoBell)]
      exact_mod_cast hsumT_nat
    rw [show 2 * m + 6 - 2 = 2 * m + 4 by omega]
    refine SimpleGraph.avgColorCount_lt_of_eq_add_sum (𝕜 := ℚ) (s := s) (α := α)
      (fun x _ ↦ by rcases x with r | k <;> simp only [α, Sum.elim_inl, Sum.elim_inr] <;>
        split_ifs <;> norm_num)
      ⟨Sum.inr 4, by simp [s, s3]⟩ hB_eq hT_eq fun x hx ↦ ?_
    simp only [s, s1, s2, s3, Finset.mem_union, Finset.mem_image, Finset.mem_range,
      Finset.mem_insert, Finset.mem_singleton] at hx
    have hpath : ∀ {k : ℕ}, k < 2 * m + 6 →
        (SimpleGraph.pathGraph k ⊕g (⊥ : SimpleGraph (Fin p))).avgColorCount < H.avgColorCount :=
      fun {k} hk ↦ (avgColorCount_pathGraph_sum_lt hk (⊥ : SimpleGraph (Fin p))).trans
        (thm_twelve (by omega))
    rcases hx with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | (rfl | rfl)
    · exact Rat.cast_lt.2 (tadpole_three_lt_cycle_of_le (by omega) (by omega) p)
    · exact Rat.cast_lt.2 (tadpole_three_lt_cycle_of_le (by omega) (by omega) p)
    · exact Rat.cast_lt.2 (hpath (by omega))
    · exact Rat.cast_lt.2 (hpath (by omega))
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 5 := by
      rcases Nat.not_even_iff_odd.1 heven with ⟨k, rfl⟩
      exact ⟨k - 2, by omega⟩
    let H := SimpleGraph.cycleGraph (2 * m + 5) ⊕g (⊥ : SimpleGraph (Fin p))
    have heH : H ≃g (tadpoleGraph (2 * m + 5) 0 ⊕g (⊥ : SimpleGraph (Fin p))) :=
      isoSumCongr (isoTadpoleZero (2 * m + 5)).symm SimpleGraph.Iso.refl
    have hH_B : H.graphicalBell =
        (tadpoleGraph (2 * m + 5) 0 ⊕g (⊥ : SimpleGraph (Fin p))).graphicalBell :=
      heH.graphicalBell_eq
    have hH_T : H.graphicalTwoBell =
        (tadpoleGraph (2 * m + 5) 0 ⊕g (⊥ : SimpleGraph (Fin p))).graphicalTwoBell :=
      heH.graphicalTwoBell_eq
    have hno5 : ¬ Even (2 * m + 5) := by rintro ⟨t, ht⟩; omega
    have hno3 : ¬ Even (2 * m + 3) := by rintro ⟨t, ht⟩; omega
    have h15 := lem_fifteen (by omega : 3 ≤ 2 * m + 3) p
    have h16n := lem_sixteen_repaired (W := Fin p) (by omega : 3 ≤ 2 * m + 5) 0
    have h16_2 := lem_sixteen_repaired (W := Fin p) (by omega : 3 ≤ 2 * m + 3) 2
    have h16_1 := lem_sixteen_repaired (W := Fin p) (by omega : 3 ≤ 2 * m + 3) 1
    have h16_0 := lem_sixteen_repaired (W := Fin p) (by omega : 3 ≤ 2 * m + 3) 0
    simp only [hno5, hno3, ↓reduceIte, show (2 * m + 5 - 3) / 2 = m + 1 by omega,
      show (2 * m + 3 - 3) / 2 = m by omega, Nat.add_zero] at h16n h16_2 h16_1 h16_0
    let A (r : ℕ) := (tadpoleGraph 3 r ⊕g (⊥ : SimpleGraph (Fin p))).graphicalBell
    let A₂ (r : ℕ) := (tadpoleGraph 3 r ⊕g (⊥ : SimpleGraph (Fin p))).graphicalTwoBell
    have hsumB_nat :
        (SimpleGraph.cycleGraph (2 * m + 3) ⊕g (⊥ : SimpleGraph (Fin (p + 2)))).graphicalBell =
          H.graphicalBell +
            ((∑ i ∈ Finset.range m, A (2 * (i + 1))) +
              2 * ∑ i ∈ Finset.range (m + 1), A (2 * i + 1)) := by
      have hh := h15.1
      have hnB : H.graphicalBell = ∑ i ∈ Finset.range (m + 2), A (2 * i) := hH_B.trans h16n.1
      have hs := sum_range_odd_split A m
      have hB2 : (tadpoleGraph (2 * m + 3) 2 ⊕g (⊥ : SimpleGraph (Fin p))).graphicalBell =
          ∑ i ∈ Finset.range (m + 1), A (2 * i + 2) := h16_2.1
      have hB1 : (tadpoleGraph (2 * m + 3) 1 ⊕g (⊥ : SimpleGraph (Fin p))).graphicalBell =
          ∑ i ∈ Finset.range (m + 1), A (2 * i + 1) := h16_1.1
      have hB0 : (tadpoleGraph (2 * m + 3) 0 ⊕g (⊥ : SimpleGraph (Fin p))).graphicalBell =
          ∑ i ∈ Finset.range (m + 1), A (2 * i) := h16_0.1
      rw [hB2, hB1, hB0] at hh
      omega
    have hsumT_nat :
        (SimpleGraph.cycleGraph (2 * m + 3) ⊕g
            (⊥ : SimpleGraph (Fin (p + 2)))).graphicalTwoBell =
          H.graphicalTwoBell +
            ((∑ i ∈ Finset.range m, A₂ (2 * (i + 1))) +
              2 * ∑ i ∈ Finset.range (m + 1), A₂ (2 * i + 1)) := by
      have hh := h15.2
      have hnT : H.graphicalTwoBell = ∑ i ∈ Finset.range (m + 2), A₂ (2 * i) :=
        hH_T.trans h16n.2
      have hs := sum_range_odd_split A₂ m
      have hT2 : (tadpoleGraph (2 * m + 3) 2 ⊕g (⊥ : SimpleGraph (Fin p))).graphicalTwoBell =
          ∑ i ∈ Finset.range (m + 1), A₂ (2 * i + 2) := h16_2.2
      have hT1 : (tadpoleGraph (2 * m + 3) 1 ⊕g (⊥ : SimpleGraph (Fin p))).graphicalTwoBell =
          ∑ i ∈ Finset.range (m + 1), A₂ (2 * i + 1) := h16_1.2
      have hT0 : (tadpoleGraph (2 * m + 3) 0 ⊕g (⊥ : SimpleGraph (Fin p))).graphicalTwoBell =
          ∑ i ∈ Finset.range (m + 1), A₂ (2 * i) := h16_0.2
      rw [hT2, hT1, hT0] at hh
      omega
    let s1 : Finset (ℕ ⊕ ℕ) := (Finset.range m).image fun i ↦ Sum.inl (2 * (i + 1))
    let s2 : Finset (ℕ ⊕ ℕ) := (Finset.range (m + 1)).image fun i ↦ Sum.inl (2 * i + 1)
    let s : Finset (ℕ ⊕ ℕ) := s1 ∪ s2
    let α : ℕ ⊕ ℕ → ℚ := Sum.elim (fun k ↦ if Even k then 1 else 2) (fun _ ↦ 1)
    have hd12 : Disjoint s1 s2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [s1, Finset.mem_image] at hx1
      simp only [s2, Finset.mem_image] at hx2
      obtain ⟨i, _, rfl⟩ := hx1
      obtain ⟨j, _, hj⟩ := hx2
      have := Sum.inl.inj hj
      omega
    have hi1 : ∀ a ∈ Finset.range m, ∀ b ∈ Finset.range m,
        Sum.inl (2 * (a + 1)) = (Sum.inl (2 * (b + 1)) : ℕ ⊕ ℕ) → a = b :=
      fun a _ b _ h ↦ by have := Sum.inl.inj h; omega
    have hi2 : ∀ a ∈ Finset.range (m + 1), ∀ b ∈ Finset.range (m + 1),
        Sum.inl (2 * a + 1) = (Sum.inl (2 * b + 1) : ℕ ⊕ ℕ) → a = b :=
      fun a _ b _ h ↦ by have := Sum.inl.inj h; omega
    have hsum_eval : ∀ (g : ∀ x, ℕ),
        (∑ x ∈ s, α x * (g x : ℚ)) =
          (∑ i ∈ Finset.range m, (g (Sum.inl (2 * (i + 1))) : ℚ)) +
            2 * ∑ i ∈ Finset.range (m + 1), (g (Sum.inl (2 * i + 1)) : ℚ) := fun g ↦ by
      dsimp only [s]
      rw [Finset.sum_union hd12]
      dsimp only [s1, s2]
      rw [Finset.sum_image (fun a ha b hb h ↦ hi1 a ha b hb h),
        Finset.sum_image (fun a ha b hb h ↦ hi2 a ha b hb h)]
      have ht1 : ∀ i ∈ Finset.range m,
          α (Sum.inl (2 * (i + 1))) * (g (Sum.inl (2 * (i + 1))) : ℚ) =
            (g (Sum.inl (2 * (i + 1))) : ℚ) := fun i _ ↦ by
        have hev : Even (2 * (i + 1)) := ⟨i + 1, by omega⟩
        simp [α, hev]
      have ht2 : ∀ i ∈ Finset.range (m + 1),
          α (Sum.inl (2 * i + 1)) * (g (Sum.inl (2 * i + 1)) : ℚ) =
            2 * (g (Sum.inl (2 * i + 1)) : ℚ) := fun i _ ↦ by
        have hno : ¬ Even (2 * i + 1) := by rintro ⟨t, ht⟩; omega
        simp [α, hno]
      rw [Finset.sum_congr rfl ht1, Finset.sum_congr rfl ht2, ← Finset.mul_sum]
    have hB_eq :
        ((SimpleGraph.cycleGraph (2 * m + 3) ⊕g (⊥ : SimpleGraph (Fin (p + 2)))).graphicalBell :
            ℚ) =
          (H.graphicalBell : ℚ) + ∑ x ∈ s, α x * ((F x).graphicalBell : ℚ) := by
      rw [hsum_eval (fun x ↦ (F x).graphicalBell)]
      exact_mod_cast hsumB_nat
    have hT_eq :
        ((SimpleGraph.cycleGraph (2 * m + 3) ⊕g
            (⊥ : SimpleGraph (Fin (p + 2)))).graphicalTwoBell : ℚ) =
          (H.graphicalTwoBell : ℚ) + ∑ x ∈ s, α x * ((F x).graphicalTwoBell : ℚ) := by
      rw [hsum_eval (fun x ↦ (F x).graphicalTwoBell)]
      exact_mod_cast hsumT_nat
    rw [show 2 * m + 5 - 2 = 2 * m + 3 by omega]
    refine SimpleGraph.avgColorCount_lt_of_eq_add_sum (𝕜 := ℚ) (s := s) (α := α)
      (fun x _ ↦ by
        rcases x with r | k <;> simp only [α, Sum.elim_inl, Sum.elim_inr]
        · split_ifs <;> norm_num
        · norm_num)
      ⟨Sum.inl 1, by simp [s, s2]⟩ hB_eq hT_eq fun x hx ↦ ?_
    simp only [s, s1, s2, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hx
    rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact Rat.cast_lt.2 (tadpole_three_lt_cycle_of_le (by omega) (by omega) p)
    · exact Rat.cast_lt.2 (tadpole_three_lt_cycle_of_le (by omega) (by omega) p)

/-- Corollary after the cycle-shift theorem (`arXiv:2104.00552`, `L663`): for $n \ge 5$ and
$p \ge 0$,
$\left(\sum_{j=1}^{n-3}(-1)^{j+1}\sum_{i=0}^{p+2}\binom{p+2}{i}B_{n+i-j-1}\right)
\left(\sum_{j=1}^{n-1}(-1)^{j+1}\sum_{i=0}^{p}\binom{p}{i}B_{n+i-j}\right) <
\left(\sum_{j=1}^{n-3}(-1)^{j+1}\sum_{i=0}^{p+2}\binom{p+2}{i}B_{n+i-j-2}\right)
\left(\sum_{j=1}^{n-1}(-1)^{j+1}\sum_{i=0}^{p}\binom{p}{i}B_{n+i-j+1}\right)$. -/
theorem cor_cycle_shift {n : ℕ} (hn : 5 ≤ n) (p : ℕ) :
    (∑ j ∈ Finset.Icc 1 (n - 3), (-1 : ℤ) ^ (j + 1) *
          ∑ i ∈ Finset.range (p + 3), ((p + 2).choose i : ℤ) * ((n + i - j - 1).bell : ℤ)) *
        (∑ j ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ (j + 1) *
          ∑ i ∈ Finset.range (p + 1), (p.choose i : ℤ) * ((n + i - j).bell : ℤ)) <
      (∑ j ∈ Finset.Icc 1 (n - 3), (-1 : ℤ) ^ (j + 1) *
          ∑ i ∈ Finset.range (p + 3), ((p + 2).choose i : ℤ) * ((n + i - j - 2).bell : ℤ)) *
        (∑ j ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ (j + 1) *
          ∑ i ∈ Finset.range (p + 1), (p.choose i : ℤ) * ((n + i - j + 1).bell : ℤ)) := by
  have hlt := thm_cycle_shift_lt hn p
  rw [SimpleGraph.avgColorCount_lt_avgColorCount_iff] at hlt
  have hltZ :
      ((SimpleGraph.cycleGraph (n - 2) ⊕g
          (⊥ : SimpleGraph (Fin (p + 2)))).graphicalTwoBell : ℤ) *
          ((SimpleGraph.cycleGraph n ⊕g (⊥ : SimpleGraph (Fin p))).graphicalBell : ℤ) <
        ((SimpleGraph.cycleGraph n ⊕g (⊥ : SimpleGraph (Fin p))).graphicalTwoBell : ℤ) *
          ((SimpleGraph.cycleGraph (n - 2) ⊕g
            (⊥ : SimpleGraph (Fin (p + 2)))).graphicalBell : ℤ) := by
    exact_mod_cast hlt
  rw [cycle_sum_bot_graphicalBell (by omega : 3 ≤ n - 2) (p + 2),
    cycle_sum_bot_graphicalTwoBell (by omega : 3 ≤ n - 2) (p + 2),
    cycle_sum_bot_graphicalBell (by omega : 3 ≤ n) p,
    cycle_sum_bot_graphicalTwoBell (by omega : 3 ≤ n) p] at hltZ
  have h1 :
      ∑ j ∈ Finset.Icc 1 (n - 2 - 1), (-1 : ℤ) ^ (j + 1) *
          ∑ i ∈ Finset.range (p + 2 + 1),
            ((p + 2).choose i : ℤ) * ((n - 2 + i - j + 1).bell : ℤ) =
        ∑ j ∈ Finset.Icc 1 (n - 3), (-1 : ℤ) ^ (j + 1) *
          ∑ i ∈ Finset.range (p + 3), ((p + 2).choose i : ℤ) * ((n + i - j - 1).bell : ℤ) := by
    rw [show n - 2 - 1 = n - 3 by omega, show p + 2 + 1 = p + 3 by omega]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_Icc.1 hj
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show n - 2 + i - j + 1 = n + i - j - 1 by omega]
  have h2 :
      ∑ j ∈ Finset.Icc 1 (n - 2 - 1), (-1 : ℤ) ^ (j + 1) *
          ∑ i ∈ Finset.range (p + 2 + 1),
            ((p + 2).choose i : ℤ) * ((n - 2 + i - j).bell : ℤ) =
        ∑ j ∈ Finset.Icc 1 (n - 3), (-1 : ℤ) ^ (j + 1) *
          ∑ i ∈ Finset.range (p + 3), ((p + 2).choose i : ℤ) * ((n + i - j - 2).bell : ℤ) := by
    rw [show n - 2 - 1 = n - 3 by omega, show p + 2 + 1 = p + 3 by omega]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_Icc.1 hj
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show n - 2 + i - j = n + i - j - 2 by omega]
  rw [h1, h2] at hltZ
  linarith

private lemma sum_Icc_alt_add_succ (h : ℕ → ℤ) :
    ∀ {n : ℕ}, 5 ≤ n →
      ∑ j ∈ Finset.Icc 1 (n - 3), (-1 : ℤ) ^ (j + 1) * (h (n - j - 1) + h (n - j)) =
        h (n - 1) + (-1 : ℤ) ^ n * h 2 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  induction m with
  | zero =>
    have hIcc : Finset.Icc 1 (5 - 3) = {1, 2} := by decide
    rw [zero_add, hIcc, Finset.sum_pair (by decide)]
    norm_num
    ring
  | succ m ih =>
    have hprev := ih (by omega)
    rw [show m + 1 + 5 = m + 6 by omega]
    have hIcc : Finset.Icc 1 (m + 6 - 3) = Finset.Ico 1 (m + 4) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc, Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < m + 4)]
    have hshift :
        ∑ j ∈ Finset.Ico 2 (m + 4),
            (-1 : ℤ) ^ (j + 1) * (h (m + 6 - j - 1) + h (m + 6 - j)) =
          -∑ j ∈ Finset.Icc 1 (m + 5 - 3),
            (-1 : ℤ) ^ (j + 1) * (h (m + 5 - j - 1) + h (m + 5 - j)) := by
      have hbij : Finset.Ico 2 (m + 4) = (Finset.Icc 1 (m + 5 - 3)).image (· + 1) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_Icc, Finset.mem_image]
        exact ⟨fun ⟨h2, hx⟩ ↦ ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩,
          fun ⟨y, ⟨h1, hy⟩, hyx⟩ ↦ hyx ▸ ⟨by omega, by omega⟩⟩
      rw [hbij, Finset.sum_image (fun a _ b _ hab ↦ Nat.succ_injective hab),
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show m + 6 - (j + 1) = m + 5 - j by omega, pow_succ]
      ring
    rw [hshift, hprev, show (-1 : ℤ) ^ (1 + 1) = 1 by decide, one_mul,
      show m + 6 - 1 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega,
      show m + 5 - 1 = m + 4 by omega, pow_succ]
    ring

/-- Example after the cycle-shift theorem (`p = 0`, `arXiv:2104.00552`, `L670`–`L687`): for all
$n \ge 4$,
$(B_n + B_{n - 1} + 7 (-1)^n) \sum_{j = 1}^{n - 1} (-1)^{j + 1} B_{n - j} <
(B_{n - 1} + B_{n - 2} + 3 (-1)^n) \sum_{j = 1}^{n - 1} (-1)^{j + 1} B_{n - j + 1}$. -/
theorem cor_cycle_shift_p_zero {n : ℕ} (hn : 4 ≤ n) :
    ((n.bell : ℤ) + ((n - 1).bell : ℤ) + 7 * (-1 : ℤ) ^ n) *
        (∑ j ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ (j + 1) * ((n - j).bell : ℤ)) <
      (((n - 1).bell : ℤ) + ((n - 2).bell : ℤ) + 3 * (-1 : ℤ) ^ n) *
        (∑ j ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ (j + 1) * ((n - j + 1).bell : ℤ)) := by
  rcases eq_or_lt_of_le hn with rfl | hn5
  · have ⟨_, hb1, hb2, hb3, hb4, hb5, _⟩ := bell_values
    have hIcc : Finset.Icc 1 (4 - 1) = {1, 2, 3} := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [hb1, hb2, hb3, hb4, hb5]
  · have h := cor_cycle_shift hn5 0
    simp only [Nat.zero_add, Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one, one_mul,
      Nat.add_zero] at h
    have ⟨_, hb1, hb2, hb3, _⟩ := bell_values
    have hL :
        ∑ j ∈ Finset.Icc 1 (n - 3), (-1 : ℤ) ^ (j + 1) *
            ∑ i ∈ Finset.range 3, ((2 : ℕ).choose i : ℤ) * ((n + i - j - 1).bell : ℤ) =
          (n.bell : ℤ) + ((n - 1).bell : ℤ) + 7 * (-1 : ℤ) ^ n := by
      have hsub : ∀ j ∈ Finset.Icc 1 (n - 3),
          ∑ i ∈ Finset.range 3, ((2 : ℕ).choose i : ℤ) * ((n + i - j - 1).bell : ℤ) =
            (((n - j - 1).bell : ℤ) + ((n - j - 1 + 1).bell : ℤ)) +
              (((n - j).bell : ℤ) + ((n - j + 1).bell : ℤ)) := fun j hj ↦ by
        have hj' := Finset.mem_Icc.1 hj
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        norm_num [Nat.choose_zero_right, Nat.choose_self]
        rw [show n - j - 1 + 1 = n - j by omega,
          show n + 1 - j - 1 = n - j by omega, show n + 2 - j - 1 = n - j + 1 by omega]
        ring
      rw [Finset.sum_congr rfl (fun j hj ↦ by rw [hsub j hj])]
      rw [sum_Icc_alt_add_succ (fun k ↦ (k.bell : ℤ) + ((k + 1).bell : ℤ)) hn5]
      rw [show n - 1 + 1 = n by omega, hb2, hb3]
      ring
    have hR :
        ∑ j ∈ Finset.Icc 1 (n - 3), (-1 : ℤ) ^ (j + 1) *
            ∑ i ∈ Finset.range 3, ((2 : ℕ).choose i : ℤ) * ((n + i - j - 2).bell : ℤ) =
          ((n - 1).bell : ℤ) + ((n - 2).bell : ℤ) + 3 * (-1 : ℤ) ^ n := by
      have hsub : ∀ j ∈ Finset.Icc 1 (n - 3),
          ∑ i ∈ Finset.range 3, ((2 : ℕ).choose i : ℤ) * ((n + i - j - 2).bell : ℤ) =
            (((n - j - 1 - 1).bell : ℤ) + ((n - j - 1).bell : ℤ)) +
              (((n - j - 1).bell : ℤ) + ((n - j).bell : ℤ)) := fun j hj ↦ by
        have hj' := Finset.mem_Icc.1 hj
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        norm_num [Nat.choose_zero_right, Nat.choose_self]
        rw [show n + 1 - j - 2 = n - j - 1 by omega, show n + 2 - j - 2 = n - j by omega,
          show n - j - 1 - 1 = n - j - 2 by omega]
        ring
      rw [Finset.sum_congr rfl (fun j hj ↦ by rw [hsub j hj])]
      rw [sum_Icc_alt_add_succ (fun k ↦ ((k - 1).bell : ℤ) + (k.bell : ℤ)) hn5]
      rw [show n - 1 - 1 = n - 2 by omega, show 2 - 1 = 1 by omega, hb1, hb2]
      ring
    rwa [hL, hR] at h

end CycleShift

section ConclusionBullets

/-- Section 4 bullet 1 (`arXiv:2104.00552`, `L692`): $B_n^2 < B_{n - 1} B_{n + 1}$ ($n \ge 1$). -/
theorem conclusion_one {n : ℕ} (hn : 1 ≤ n) :
    n.bell ^ 2 < (n - 1).bell * (n + 1).bell :=
  bell_sq_lt_bell_mul_bell hn

/-- Section 4 bullet 2 (`arXiv:2104.00552`, `L693`):
$B_n (B_n + B_{n + 1}) < B_{n - 1} (B_{n + 1} + B_{n + 2})$ ($n \ge 1$). -/
theorem conclusion_two {n : ℕ} (hn : 1 ≤ n) :
    n.bell * (n.bell + (n + 1).bell) < (n - 1).bell * ((n + 1).bell + (n + 2).bell) :=
  (bell_mul_bell_add_lt hn).2

/-- Section 4 bullet 3 (`arXiv:2104.00552`, `L694`):
$B_n (B_n - B_{n - 1}) < B_{n + 1} (B_{n - 1} - B_{n - 2})$ ($n \ge 4$). -/
theorem conclusion_three {n : ℕ} (hn : 4 ≤ n) :
    n.bell * (n.bell - (n - 1).bell) < (n + 1).bell * ((n - 1).bell - (n - 2).bell) :=
  (cor_ten_p_zero hn).2

/-- Section 4 bullet 4 equality case at $n = 3$ (`arXiv:2104.00552`, `L695`–`L697`). -/
theorem conclusion_four_eq_three :
    (((3 - 1).bell : ℤ) - ((3 - 2).bell : ℤ)) *
        (∑ j ∈ Finset.Icc 1 (3 - 1), (-1 : ℤ) ^ (j + 1) * ((3 - j + 1).bell : ℤ)) =
      (((3).bell : ℤ) - ((3 - 1).bell : ℤ)) *
        (∑ j ∈ Finset.Icc 1 (3 - 1), (-1 : ℤ) ^ (j + 1) * ((3 - j).bell : ℤ)) :=
  cor_eighteen_p_zero_eq_three

/-- Repaired Section 4 bullet 4 (`arXiv:2104.00552`, `L695`–`L697`): strict inequality for
$n \ge 2$ with $n \neq 3$. -/
theorem conclusion_four_repaired {n : ℕ} (hn : 2 ≤ n) (hne : n ≠ 3) :
    (((n - 1).bell : ℤ) - ((n - 2).bell : ℤ)) *
        (∑ j ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ (j + 1) * ((n - j + 1).bell : ℤ)) <
      ((n.bell : ℤ) - ((n - 1).bell : ℤ)) *
        (∑ j ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ (j + 1) * ((n - j).bell : ℤ)) :=
  cor_eighteen_p_zero_repaired hn hne

/-- Weak form of Section 4 bullet 4 (`arXiv:2104.00552`, `L695`–`L697`) valid for all $n \ge 2$.
-/
theorem conclusion_four_le {n : ℕ} (hn : 2 ≤ n) :
    (((n - 1).bell : ℤ) - ((n - 2).bell : ℤ)) *
        (∑ j ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ (j + 1) * ((n - j + 1).bell : ℤ)) ≤
      ((n.bell : ℤ) - ((n - 1).bell : ℤ)) *
        (∑ j ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ (j + 1) * ((n - j).bell : ℤ)) :=
  cor_eighteen_p_zero_le hn

/-- Section 4 bullet 5 (`arXiv:2104.00552`, `L698`):
$B_n \sum_{j = 1}^{n - 1} (-1)^{j + 1} B_{n - j} <
B_{n - 1} \sum_{j = 1}^{n - 1} (-1)^{j + 1} B_{n - j + 1}$ ($n \ge 5$). -/
theorem conclusion_five {n : ℕ} (hn : 5 ≤ n) :
    (n.bell : ℤ) *
        (∑ j ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ (j + 1) * ((n - j).bell : ℤ)) <
      ((n - 1).bell : ℤ) *
        (∑ j ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ (j + 1) * ((n - j + 1).bell : ℤ)) :=
  cor_twelve_p_zero hn

/-- Section 4 bullet 6 (`arXiv:2104.00552`, `L699`–`L700`):
$(B_n + B_{n - 1} + 7 (-1)^n) \sum_{j = 1}^{n - 1} (-1)^{j + 1} B_{n - j} <
(B_{n - 1} + B_{n - 2} + 3 (-1)^n) \sum_{j = 1}^{n - 1} (-1)^{j + 1} B_{n - j + 1}$ ($n \ge 4$). -/
theorem conclusion_six {n : ℕ} (hn : 4 ≤ n) :
    ((n.bell : ℤ) + ((n - 1).bell : ℤ) + 7 * (-1 : ℤ) ^ n) *
        (∑ j ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ (j + 1) * ((n - j).bell : ℤ)) <
      (((n - 1).bell : ℤ) + ((n - 2).bell : ℤ) + 3 * (-1 : ℤ) ^ n) *
        (∑ j ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ (j + 1) * ((n - j + 1).bell : ℤ)) :=
  cor_cycle_shift_p_zero hn

end ConclusionBullets

end Papers.arxiv_2104_00552
