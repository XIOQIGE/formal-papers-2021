module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grahame Erskine, Terry Griggs, Jozef Širáň,
   "Fragments in symmetric configurations with block size 3", arXiv:2108.06795,
   https://arxiv.org/abs/2108.06795. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06795.Cyclic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Extensions to Non-Symmetric $(v_r, b_3)$ Configurations and Four-Block Fragments

Formalization in Lean under standard Lean axioms of the two-block fragment counting extensions to
non-symmetric tactical configurations $(v_r, b_3)$ and the structural results on four-block
fragments $C_7$ (`4`-star) and $C_{10}$ (`4`-block square) in symmetric configurations $v_3$ from
Section 5 (``) of Erskine, Griggs, and Širáň, *"Fragments in symmetric
configurations with block size 3"* (`arXiv:2108.06795v1`, `arXiv:2108.06795`).

## Main declarations

- `Papers.arxiv_2108_06795.three_mul_card_lines_eq`,
  `Papers.arxiv_2108_06795.card_lines_eq_rat`,
  `Papers.arxiv_2108_06795.card_intersectingPairFinset_general`,
  `Papers.arxiv_2108_06795.two_mul_card_intersectingPairFinset_general`,
  `Papers.arxiv_2108_06795.card_intersectingPairFinset_general_rat`:
  block count $3b = rv$ ($b = rv / 3$) and intersecting two-block fragment count
  $2a_2 = r(r - 1)v$ ($a_2 = r(r - 1)v / 2$) for $(v_r, b_3)$ configurations.
- `Papers.arxiv_2108_06795.eighteen_mul_card_disjointPairFinset_add`,
  `Papers.arxiv_2108_06795.eighteen_mul_card_disjointPairFinset_eq_int`,
  `Papers.arxiv_2108_06795.card_disjointPairFinset_general_rat`,
  `Papers.arxiv_2108_06795.two_mul_card_disjointPairFinset_of_general`,
  `Papers.arxiv_2108_06795.disjointPairFinset_counterexample_unscaled`:
  corrected disjoint two-block fragment count $18a_1 = rv(rv - 9r + 6)$
  ($a_1 = rv(rv - 9r + 6) / 18$), recovery of $2a_1 = v(v - 7)$ at $r = 3$, and concrete
  evaluation on the Möbius–Kantor configuration $8_3$.
- `Papers.arxiv_2108_06795.IsFragC7`, `Papers.arxiv_2108_06795.fragCountC7`,
  `Papers.arxiv_2108_06795.not_isFragC7`, `Papers.arxiv_2108_06795.fragCountC7_eq_zero`:
  the `4`-star fragment $C_7$ (`abc, ade, afg, ahi`) and its non-occurrence in any configuration
  of replication number $3$.
- `Papers.arxiv_2108_06795.eight_le_egirth_leviGraph_iff`,
  `Papers.arxiv_2108_06795.IsFragC10`, `Papers.arxiv_2108_06795.isFragC10_iff_eight_points`,
  `Papers.arxiv_2108_06795.fragCountC10`, `Papers.arxiv_2108_06795.IsLeviEightCycleEdges`,
  `Papers.arxiv_2108_06795.LeviEightCycle`,
  `Papers.arxiv_2108_06795.fragC10EquivLeviEightCycle`,
  `Papers.arxiv_2108_06795.card_leviEightCycleFinset`,
  `Papers.arxiv_2108_06795.ten_le_egirth_leviGraph_iff`,
  `Papers.arxiv_2108_06795.triangleCount_and_fragCountC10_eq_zero_of_ten_le_egirth`,
  `Papers.arxiv_2108_06795.symplecticTwo_exists_fragC10`:
  girth-at-least-`8` characterization of triangle-free partial linear configurations, the
  `4`-block square fragment $C_{10}$ (`abx, bcy, cdz, daw`), canonical bijection between $C_{10}$
  fragments and `8`-cycles in the Levi graph when triangle-free, avoidance of triangles and
  $C_{10}$ at Levi girth $\ge 10$, and concrete attainment on the Cremona–Richmond configuration
  $15_3$.

## Source correspondence

- `Fragments.tex`:
  - Section `` (line 220): non-symmetric $(v_r, b_3)$ parameters $b = rv / 3$,
    $a_2 = r(r - 1)v / 2$, and $a_1 = rv(rv - 9r + 6) / 18$.
  - Section `` (line 222): four-block fragments in $v_3$, impossibility of the
    `4`-star $C_7$, Levi girth $\ge 8$ for triangle-free configurations, correspondence between
    `8`-cycles in the Levi graph and squares $C_{10}$ (`abx, bcy, cdz, daw`), and avoidance of
    triangles and $C_{10}$ when the Levi graph has girth $\ge 10$.

## Formalization Notes

- In `Fragments.tex` line 220 (`arXiv:2108.06795v1`), the formula for the number $a_1$ of disjoint
  two-block fragments in a $(v_r, b_3)$ configuration is printed as $a_1 = rv(rv - 9r + 6)$,
  omitting the denominator $18$ from
  $\binom{b}{2} - a_2 = \frac{(rv / 3)(rv / 3 - 1)}{2} - \frac{r(r - 1)v}{2}
  = \frac{rv(rv - 9r + 6)}{18}$.
  For instance, on the connected symmetric Möbius–Kantor configuration $8_3$ ($r = 3$, $v = 8$),
  $a_1 = 8(8 - 7) / 2 = 4$, whereas $rv(rv - 9r + 6) = 72 = 18 \cdot 4$
  (`disjointPairFinset_counterexample_unscaled`). We formalize the exact identity
  $18a_1 = rv(rv - 9r + 6)$ (`eighteen_mul_card_disjointPairFinset_eq_int`) and its rational form
  $a_1 = rv(rv - 9r + 6) / 18$ (`card_disjointPairFinset_general_rat`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2108_06795

section NonSymmetricCounting

/-- Double-counting incidence flags in any finite `(v_r, b_3)` configuration yields
`3 * Fintype.card L = r * Fintype.card P`. -/
theorem three_mul_card_lines_eq (P L : Type*) [Membership P L] [Fintype P] [Fintype L]
    (r : ℕ) [Configuration.IsPointRegular P L r] [Configuration.IsLineRegular P L 3] :
    3 * Fintype.card L = r * Fintype.card P := by
  have _ : Configuration.IsTactical P L r 3 := {}
  have h := Configuration.IsTactical.fintypeCard_points_mul_eq_fintypeCard_lines_mul
    (P := P) (L := L) (r := r) (k := 3)
  linarith

/-- Rational form `b = r * v / 3` of the line count in a finite `(v_r, b_3)` configuration. -/
theorem card_lines_eq_rat (P L : Type*) [Membership P L] [Fintype P] [Fintype L]
    (r : ℕ) [Configuration.IsPointRegular P L r] [Configuration.IsLineRegular P L 3] :
    (Fintype.card L : ℚ) = (r : ℚ) * (Fintype.card P : ℚ) / 3 := by
  have h : (3 : ℚ) * Fintype.card L = (r : ℚ) * Fintype.card P := by
    exact_mod_cast three_mul_card_lines_eq P L r
  linarith

/-- In any finite partial linear configuration `(P, L)` that is point-regular of degree `r`,
the number of intersecting line pairs equals `Nat.choose r 2 * Fintype.card P`. -/
theorem card_intersectingPairFinset_general (P L : Type*) [Membership P L]
    [Fintype P] [Fintype L] [DecidableEq L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    (r : ℕ) [Configuration.PartialLinear P L] [Configuration.IsPointRegular P L r] :
    (intersectingPairFinset P L).card = Nat.choose r 2 * Fintype.card P := by
  have hbi : intersectingPairFinset P L =
      (Finset.univ : Finset P).biUnion
        (fun p ↦ (Finset.univ.filter fun l : L ↦ p ∈ l).powersetCard 2) := by
    ext S
    simp only [mem_intersectingPairFinset, Finset.mem_biUnion, Finset.mem_univ,
      Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_filter, true_and]
    tauto
  rw [hbi, Finset.card_biUnion]
  · have hfib : ∀ p ∈ (Finset.univ : Finset P),
        ((Finset.univ.filter fun l : L ↦ p ∈ l).powersetCard 2).card = Nat.choose r 2 := by
      intro p _
      rw [Finset.card_powersetCard]
      have hr : (Finset.univ.filter fun l : L ↦ p ∈ l).card = r := by
        simpa [Configuration.lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using
          Configuration.IsPointRegular.lineCount_eq (L := L) (r := r) p
      rw [hr]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  · intro p₁ _ p₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro S hS₁ hS₂
    rw [Finset.mem_powersetCard] at hS₁ hS₂
    obtain ⟨l₁, l₂, hl₁₂, rfl⟩ := Finset.card_eq_two.mp hS₁.2
    have hp₁₁ : p₁ ∈ l₁ := (Finset.mem_filter.mp (hS₁.1 (Finset.mem_insert_self _ _))).2
    have hp₁₂ : p₁ ∈ l₂ :=
      (Finset.mem_filter.mp (hS₁.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).2
    have hp₂₁ : p₂ ∈ l₁ := (Finset.mem_filter.mp (hS₂.1 (Finset.mem_insert_self _ _))).2
    have hp₂₂ : p₂ ∈ l₂ :=
      (Finset.mem_filter.mp (hS₂.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).2
    exact hne (Configuration.PartialLinear.eq_of_ne_line hl₁₂ hp₁₁ hp₂₁ hp₁₂ hp₂₂)

/-- Twice the number of intersecting two-block fragments in a point-regular partial linear
configuration of replication number `r`: `2 * a₂ = r * (r - 1) * v`. -/
theorem two_mul_card_intersectingPairFinset_general (P L : Type*) [Membership P L]
    [Fintype P] [Fintype L] [DecidableEq L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    (r : ℕ) [Configuration.PartialLinear P L] [Configuration.IsPointRegular P L r] :
    2 * (intersectingPairFinset P L).card = r * (r - 1) * Fintype.card P := by
  rw [card_intersectingPairFinset_general P L r, ← mul_assoc]
  have hch : 2 * Nat.choose r 2 = r * (r - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd]
  rw [hch]

/-- Rational form `a₂ = r * (r - 1) * v / 2` of the intersecting two-block fragment count. -/
theorem card_intersectingPairFinset_general_rat (P L : Type*) [Membership P L]
    [Fintype P] [Fintype L] [DecidableEq L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    (r : ℕ) [Configuration.PartialLinear P L] [Configuration.IsPointRegular P L r] :
    ((intersectingPairFinset P L).card : ℚ) =
      (r : ℚ) * ((r : ℚ) - 1) * (Fintype.card P : ℚ) / 2 := by
  have h2 := two_mul_card_intersectingPairFinset_general P L r
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have h0 : (intersectingPairFinset P L).card = 0 := by omega
    rw [h0]
    simp
  · have hq : (2 : ℚ) * (intersectingPairFinset P L).card =
        (r : ℚ) * ((r : ℚ) - 1) * Fintype.card P := by
      have hr1 : 1 ≤ r := hr
      have hcast : ((r * (r - 1) * Fintype.card P : ℕ) : ℚ) =
          (r : ℚ) * ((r : ℚ) - 1) * Fintype.card P := by
        push_cast [Nat.cast_sub hr1]
        ring
      rw [← hcast]
      exact_mod_cast h2
    linarith

/-- Partition of all unordered pairs of distinct blocks into disjoint and intersecting pairs:
`a₁ + a₂ = b.choose 2`. -/
theorem card_disjointPairFinset_add_intersectingPairFinset_general (P L : Type*)
    [Membership P L] [Fintype P] [Fintype L] [DecidableEq L]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] :
    (disjointPairFinset P L).card + (intersectingPairFinset P L).card =
      Nat.choose (Fintype.card L) 2 := by
  rw [disjointPairFinset_def, intersectingPairFinset_def, add_comm,
    Finset.card_filter_add_card_filter_not, card_twoBlockPairFinset]

/-- Integer formula for the number `a₁` of disjoint two-block fragments in a finite partial linear
`(v_r, b_3)` configuration: `18 * a₁ = r * v * (r * v - 9 * r + 6)`. -/
theorem eighteen_mul_card_disjointPairFinset_eq_int (P L : Type*) [Membership P L]
    [Fintype P] [Fintype L] [DecidableEq L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    (r : ℕ) [Configuration.PartialLinear P L]
    [Configuration.IsPointRegular P L r] [Configuration.IsLineRegular P L 3] :
    18 * ((disjointPairFinset P L).card : ℤ) =
      (r : ℤ) * (Fintype.card P : ℤ) *
        ((r : ℤ) * (Fintype.card P : ℤ) - 9 * (r : ℤ) + 6) := by
  have hb := three_mul_card_lines_eq P L r
  have ha₂ := two_mul_card_intersectingPairFinset_general P L r
  have hsum := card_disjointPairFinset_add_intersectingPairFinset_general P L
  set b := Fintype.card L
  set v := Fintype.card P
  have hch : 2 * Nat.choose b 2 = b * (b - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self b).two_dvd]
  rcases Nat.eq_zero_or_pos b with hb0 | hb_pos
  · rw [hb0] at hb hsum
    simp only [Nat.choose_zero_succ] at hsum
    have ha₁0 : (disjointPairFinset P L).card = 0 := by omega
    have hrv0 : (r : ℤ) * (v : ℤ) = 0 := by exact_mod_cast hb.symm
    rw [ha₁0, hrv0]
    ring
  · have hrv_pos : 0 < r * v := by omega
    have hr1 : 1 ≤ r := Nat.pos_of_mul_pos_right hrv_pos
    have hb1 : 1 ≤ b := hb_pos
    have hb_int : 3 * (b : ℤ) = (r : ℤ) * (v : ℤ) := by exact_mod_cast hb
    have hch_int : 2 * (Nat.choose b 2 : ℤ) = (b : ℤ) * ((b : ℤ) - 1) := by
      zify [hb1] at hch
      exact hch
    have ha₂_int : 2 * ((intersectingPairFinset P L).card : ℤ) =
        (r : ℤ) * ((r : ℤ) - 1) * (v : ℤ) := by
      zify [hr1] at ha₂
      exact ha₂
    have hsum_int : ((disjointPairFinset P L).card : ℤ) +
        ((intersectingPairFinset P L).card : ℤ) = (Nat.choose b 2 : ℤ) := by
      exact_mod_cast hsum
    linear_combination
      18 * hsum_int + 9 * hch_int - 9 * ha₂_int +
        (3 * (b : ℤ) + (r : ℤ) * (v : ℤ) - 3) * hb_int

/-- Subtraction-free natural-number form of the disjoint two-block fragment formula in a finite
partial linear `(v_r, b_3)` configuration:
`18 * a₁ + 9 * r ^ 2 * v = r * v * (r * v + 6)`. -/
theorem eighteen_mul_card_disjointPairFinset_add (P L : Type*) [Membership P L]
    [Fintype P] [Fintype L] [DecidableEq L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    (r : ℕ) [Configuration.PartialLinear P L]
    [Configuration.IsPointRegular P L r] [Configuration.IsLineRegular P L 3] :
    18 * (disjointPairFinset P L).card + 9 * r ^ 2 * Fintype.card P =
      r * Fintype.card P * (r * Fintype.card P + 6) := by
  have hint := eighteen_mul_card_disjointPairFinset_eq_int P L r
  zify
  linear_combination hint

/-- Rational form `a₁ = r * v * (r * v - 9 * r + 6) / 18` of the disjoint two-block fragment count
in a finite partial linear `(v_r, b_3)` configuration. -/
theorem card_disjointPairFinset_general_rat (P L : Type*) [Membership P L]
    [Fintype P] [Fintype L] [DecidableEq L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    (r : ℕ) [Configuration.PartialLinear P L]
    [Configuration.IsPointRegular P L r] [Configuration.IsLineRegular P L 3] :
    ((disjointPairFinset P L).card : ℚ) =
      (r : ℚ) * (Fintype.card P : ℚ) *
        ((r : ℚ) * (Fintype.card P : ℚ) - 9 * (r : ℚ) + 6) / 18 := by
  have hq : (18 : ℚ) * (disjointPairFinset P L).card =
      (r : ℚ) * (Fintype.card P : ℚ) *
        ((r : ℚ) * (Fintype.card P : ℚ) - 9 * (r : ℚ) + 6) := by
    exact_mod_cast eighteen_mul_card_disjointPairFinset_eq_int P L r
  linarith

/-- Specializing `eighteen_mul_card_disjointPairFinset_eq_int` to `r = 3` (`3`-symmetric
configurations) recovers `2 * a₁ = v * (v - 7)`. -/
theorem two_mul_card_disjointPairFinset_of_general (P L : Type*) [Membership P L]
    [Fintype P] [Fintype L] [DecidableEq L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    [Configuration.PartialLinear P L] [Configuration.IsSymmetricConfig P L 3] :
    2 * ((disjointPairFinset P L).card : ℤ) =
      (Fintype.card P : ℤ) * ((Fintype.card P : ℤ) - 7) := by
  have h18 := eighteen_mul_card_disjointPairFinset_eq_int P L 3
  have h9 : 9 * (2 * ((disjointPairFinset P L).card : ℤ)) =
      9 * ((Fintype.card P : ℤ) * ((Fintype.card P : ℤ) - 7)) := by
    push_cast at h18
    linear_combination h18
  linarith

/-- Genuine-carrier counterexample to the unscaled expression `rv(rv - 9r + 6)` on the connected
symmetric Möbius–Kantor configuration `8_3` (`(ZMod 8, Configuration.CyclicLine 8 {0, 1, 3})`,
`r = 3`, `v = 8`): the number of disjoint line pairs is `4`, whereas `3 * 8 * (24 - 27 + 6) = 72`
differs by the factor `18`. -/
theorem disjointPairFinset_counterexample_unscaled :
    IsConnectedSymmetricConfig (ZMod 8) (Configuration.CyclicLine 8 {0, 1, 3}) ∧
    Configuration.IsPointRegular (ZMod 8) (Configuration.CyclicLine 8 {0, 1, 3}) 3 ∧
    Configuration.IsLineRegular (ZMod 8) (Configuration.CyclicLine 8 {0, 1, 3}) 3 ∧
    Fintype.card (ZMod 8) = 8 ∧
    (disjointPairFinset (ZMod 8) (Configuration.CyclicLine 8 {0, 1, 3})).card = 4 ∧
    ((disjointPairFinset (ZMod 8) (Configuration.CyclicLine 8 {0, 1, 3})).card : ℤ) ≠
      (3 : ℤ) * 8 * (3 * 8 - 9 * 3 + 6) ∧
    18 * ((disjointPairFinset (ZMod 8) (Configuration.CyclicLine 8 {0, 1, 3})).card : ℤ) =
      (3 : ℤ) * 8 * (3 * 8 - 9 * 3 + 6) := by
  obtain ⟨hcyc, hcard, _⟩ := cyclic_witness_v8
  have hconn := hcyc.isConnectedSymmetricConfig
  have _ := hconn.partialLinear
  have _ := hconn.isSymmetricConfig
  have h2 := two_mul_card_disjointPairFinset (P := ZMod 8)
    (L := Configuration.CyclicLine 8 {0, 1, 3})
  rw [hcard] at h2
  have ha₁ : (disjointPairFinset (ZMod 8) (Configuration.CyclicLine 8 {0, 1, 3})).card = 4 := by
    omega
  refine ⟨hconn, inferInstance, inferInstance, hcard, ha₁, ?_, ?_⟩
  · rw [ha₁]; decide
  · rw [ha₁]; decide

end NonSymmetricCounting

section FourBlockFragments

/-- Four-block fragment `C₇` (`4`-star, `abc, ade, afg, ahi`): four distinct blocks sharing a
common point. -/
def IsFragC7 (P L : Type*) [Membership P L] (S : Finset L) : Prop :=
  S.card = 4 ∧ ∃ p : P, ∀ l ∈ S, p ∈ l

/-- Definitional unfolding of `IsFragC7`. -/
lemma isFragC7_def (P L : Type*) [Membership P L] (S : Finset L) :
    IsFragC7 P L S = (S.card = 4 ∧ ∃ p : P, ∀ l ∈ S, p ∈ l) := by rfl

/-- Explicit characterization of `IsFragC7`. -/
@[simp, grind =] lemma isFragC7_iff {P L : Type*} [Membership P L] {S : Finset L} :
    IsFragC7 P L S ↔ S.card = 4 ∧ ∃ p : P, ∀ l ∈ S, p ∈ l := by rfl

instance instDecidablePredIsFragC7 (P L : Type*) [Membership P L] [Fintype P]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] : DecidablePred (IsFragC7 P L) :=
  fun S ↦ decidable_of_iff (S.card = 4 ∧ ∃ p : P, ∀ l ∈ S, p ∈ l) isFragC7_iff.symm

/-- Number of occurrences of the `4`-star fragment `C₇` in a finite configuration `(P, L)`. -/
def fragCountC7 (P L : Type*) [Membership P L] [Fintype P] [Fintype L]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] : ℕ :=
  ((Finset.univ.powersetCard 4).filter (IsFragC7 P L)).card

/-- Definitional unfolding of `fragCountC7`. -/
lemma fragCountC7_def (P L : Type*) [Membership P L] [Fintype P] [Fintype L]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] :
    fragCountC7 P L = ((Finset.univ.powersetCard 4).filter (IsFragC7 P L)).card := by rfl

/-- In any configuration `(P, L)` that is point-regular of degree `3`, the `4`-star fragment `C₇`
cannot occur. -/
theorem not_isFragC7 {P L : Type*} [Membership P L] [hReg : Configuration.IsPointRegular P L 3]
    (S : Finset L) : ¬ IsFragC7 P L S := by
  rintro ⟨hcard, p, hp⟩
  let _ : Finite {l : L // p ∈ l} := hReg.finite_linesThrough p
  let _ : Fintype {l : L // p ∈ l} := Fintype.ofFinite {l : L // p ∈ l}
  let f : S → {l : L // p ∈ l} := fun x ↦ ⟨x.1, hp x.1 x.2⟩
  have hf : Function.Injective f := fun x y h ↦ Subtype.ext (Subtype.mk.inj h)
  have hle := Fintype.card_le_of_injective f hf
  have hS : Fintype.card S = 4 := (Fintype.card_coe S).trans hcard
  have hL : Fintype.card {l : L // p ∈ l} = 3 := by
    rw [← Nat.card_eq_fintype_card, ← Configuration.lineCount, hReg.lineCount_eq p]
  omega

/-- The count of `4`-star fragments `C₇` in any finite point-regular configuration of degree `3`
is zero. -/
theorem fragCountC7_eq_zero (P L : Type*) [Membership P L] [Fintype P] [Fintype L]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] [Configuration.IsPointRegular P L 3] :
    fragCountC7 P L = 0 := by
  rw [fragCountC7_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S _
  exact not_isFragC7 S

/-- For any configuration `(P, L)`, the Levi incidence graph has extended girth at least `8` if
and only if `(P, L)` is partial linear and has no triangles. -/
theorem eight_le_egirth_leviGraph_iff (P L : Type*) [Membership P L] :
    8 ≤ (Configuration.leviGraph P L).egirth ↔
      Configuration.PartialLinear P L ∧ Configuration.HasNoTriangles P L := by
  constructor
  · intro hg
    have hPL : Configuration.PartialLinear P L :=
      Configuration.six_le_egirth_leviGraph_iff_partialLinear.mp (le_trans (by decide) hg)
    refine ⟨hPL, ?_⟩
    rw [Configuration.hasNoTriangles_iff]
    intro p₁ p₂ p₃ l₁ l₂ l₃ hp₁₂ hp₁₃ hp₂₃ hl₁₂ hl₁₃ hl₂₃ h₁₁ h₂₁ h₂₂ h₃₂ h₃₃ h₁₃
    let w : (Configuration.leviGraph P L).Walk (Sum.inl p₁) (Sum.inl p₁) :=
      .cons (Configuration.leviGraph_adj_inl_inr.mpr h₁₁)
        (.cons (Configuration.leviGraph_adj_inr_inl.mpr h₂₁)
          (.cons (Configuration.leviGraph_adj_inl_inr.mpr h₂₂)
            (.cons (Configuration.leviGraph_adj_inr_inl.mpr h₃₂)
              (.cons (Configuration.leviGraph_adj_inl_inr.mpr h₃₃)
                (.cons (Configuration.leviGraph_adj_inr_inl.mpr h₁₃) .nil)))))
    have hw : w.IsCycle := SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨by simp [w, SimpleGraph.Walk.isPath_def, hl₁₂, hl₁₃, hl₂₃, hp₂₃, hp₁₂.symm, hp₁₃.symm],
       by simp [w]⟩
    have hle := hg.trans hw.egirth_le_length
    change ((8 : ℕ) : ℕ∞) ≤ (6 : ℕ) at hle
    exact absurd (Nat.cast_le.mp hle) (by decide)
  · rintro ⟨hPL, hNT⟩
    classical
    rw [Configuration.hasNoTriangles_iff] at hNT
    rw [SimpleGraph.le_egirth]
    intro u w hw
    have h6 : ((6 : ℕ) : ℕ∞) ≤ (w.length : ℕ∞) :=
      SimpleGraph.le_egirth.mp
        (Configuration.six_le_egirth_leviGraph_iff_partialLinear.mpr hPL) u w hw
    have h6' : 6 ≤ w.length := Nat.cast_le.mp h6
    obtain ⟨m, hm⟩ := Configuration.even_length_walk_leviGraph_self w
    have hne6 : w.length ≠ 6 := by
      intro hlen
      let C : LeviSixCycle P L :=
        ⟨w.edges.toFinset, u, w, hw, hlen, fun e ↦ List.mem_toFinset⟩
      have hB5 := ((triangleEquivLeviSixCycle P L).symm C).2
      obtain ⟨p₁, p₂, p₃, l₁, l₂, l₃, hp₁₂, hp₁₃, hp₂₃, hl₁₂, hl₁₃, hl₂₃,
        h₁₁, h₂₁, h₂₂, h₃₂, h₃₃, h₁₃, _⟩ := isFragB5_iff_exists_triangle.mp hB5
      exact hNT p₁ p₂ p₃ l₁ l₂ l₃
        hp₁₂ hp₁₃ hp₂₃ hl₁₂ hl₁₃ hl₂₃ h₁₁ h₂₁ h₂₂ h₃₂ h₃₃ h₁₃
    change ((8 : ℕ) : ℕ∞) ≤ (w.length : ℕ∞)
    exact Nat.cast_le.mpr (by omega)

/-- Four-block fragment `C₁₀` (square, `abx, bcy, cdz, daw`): four pairwise distinct blocks
forming a `4`-cycle of pairwise distinct intersection points with disjoint opposite block pairs. -/
def IsFragC10 (P L : Type*) [Membership P L] (S : Finset L) : Prop :=
  ∃ (p₁ p₂ p₃ p₄ : P) (l₁ l₂ l₃ l₄ : L),
    p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₁ ≠ p₄ ∧ p₂ ≠ p₃ ∧ p₂ ≠ p₄ ∧ p₃ ≠ p₄ ∧
    l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₁ ≠ l₄ ∧ l₂ ≠ l₃ ∧ l₂ ≠ l₄ ∧ l₃ ≠ l₄ ∧
    p₁ ∈ l₁ ∧ p₂ ∈ l₁ ∧ p₂ ∈ l₂ ∧ p₃ ∈ l₂ ∧ p₃ ∈ l₃ ∧ p₄ ∈ l₃ ∧ p₄ ∈ l₄ ∧ p₁ ∈ l₄ ∧
    (¬ ∃ p : P, p ∈ l₁ ∧ p ∈ l₃) ∧ (¬ ∃ p : P, p ∈ l₂ ∧ p ∈ l₄) ∧
    (∀ l : L, l ∈ S ↔ l = l₁ ∨ l = l₂ ∨ l = l₃ ∨ l = l₄)

/-- Definitional unfolding of `IsFragC10`. -/
lemma isFragC10_def (P L : Type*) [Membership P L] (S : Finset L) :
    IsFragC10 P L S =
      ∃ (p₁ p₂ p₃ p₄ : P) (l₁ l₂ l₃ l₄ : L),
        p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₁ ≠ p₄ ∧ p₂ ≠ p₃ ∧ p₂ ≠ p₄ ∧ p₃ ≠ p₄ ∧
        l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₁ ≠ l₄ ∧ l₂ ≠ l₃ ∧ l₂ ≠ l₄ ∧ l₃ ≠ l₄ ∧
        p₁ ∈ l₁ ∧ p₂ ∈ l₁ ∧ p₂ ∈ l₂ ∧ p₃ ∈ l₂ ∧ p₃ ∈ l₃ ∧ p₄ ∈ l₃ ∧ p₄ ∈ l₄ ∧ p₁ ∈ l₄ ∧
        (¬ ∃ p : P, p ∈ l₁ ∧ p ∈ l₃) ∧ (¬ ∃ p : P, p ∈ l₂ ∧ p ∈ l₄) ∧
        (∀ l : L, l ∈ S ↔ l = l₁ ∨ l = l₂ ∨ l = l₃ ∨ l = l₄) := by rfl

/-- Explicit characterization of `IsFragC10`. -/
@[simp, grind =] lemma isFragC10_iff {P L : Type*} [Membership P L] {S : Finset L} :
    IsFragC10 P L S ↔
      ∃ (p₁ p₂ p₃ p₄ : P) (l₁ l₂ l₃ l₄ : L),
        p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₁ ≠ p₄ ∧ p₂ ≠ p₃ ∧ p₂ ≠ p₄ ∧ p₃ ≠ p₄ ∧
        l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₁ ≠ l₄ ∧ l₂ ≠ l₃ ∧ l₂ ≠ l₄ ∧ l₃ ≠ l₄ ∧
        p₁ ∈ l₁ ∧ p₂ ∈ l₁ ∧ p₂ ∈ l₂ ∧ p₃ ∈ l₂ ∧ p₃ ∈ l₃ ∧ p₄ ∈ l₃ ∧ p₄ ∈ l₄ ∧ p₁ ∈ l₄ ∧
        (¬ ∃ p : P, p ∈ l₁ ∧ p ∈ l₃) ∧ (¬ ∃ p : P, p ∈ l₂ ∧ p ∈ l₄) ∧
        (∀ l : L, l ∈ S ↔ l = l₁ ∨ l = l₂ ∨ l = l₃ ∨ l = l₄) := by rfl

/-- Every square fragment `IsFragC10 P L S` consists of `4` blocks. -/
lemma IsFragC10.card_eq {P L : Type*} [Membership P L] {S : Finset L} (hS : IsFragC10 P L S) :
    S.card = 4 := by
  classical
  obtain ⟨_, _, _, _, l₁, l₂, l₃, l₄, _, _, _, _, _, _,
    hl₁₂, hl₁₃, hl₁₄, hl₂₃, hl₂₄, hl₃₄, _, _, _, _, _, _, _, _, _, _, hmem⟩ := hS
  have hSeq : S = {l₁, l₂, l₃, l₄} := by
    ext l
    simp only [hmem, Finset.mem_insert, Finset.mem_singleton]
  rw [hSeq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_pair hl₃₄] <;> simp [hl₁₂, hl₁₃, hl₁₄, hl₂₃, hl₂₄]

private lemma exists_third_point_on_line {P L : Type*} [Membership P L]
    [hLine : Configuration.IsLineRegular P L 3] {l : L} {p₁ p₂ : P}
    (hne : p₁ ≠ p₂) (h₁ : p₁ ∈ l) (h₂ : p₂ ∈ l) :
    ∃ x : P, x ≠ p₁ ∧ x ≠ p₂ ∧ ∀ p : P, p ∈ l ↔ p = p₁ ∨ p = p₂ ∨ p = x := by
  classical
  let _ : Finite {p : P // p ∈ l} := hLine.finite_pointsOn l
  let _ : Fintype {p : P // p ∈ l} := Fintype.ofFinite {p : P // p ∈ l}
  have hcard : Fintype.card {p : P // p ∈ l} = 3 := by
    rw [← Nat.card_eq_fintype_card, ← Configuration.pointCount, hLine.pointCount_eq l]
  let u₁ : {p : P // p ∈ l} := ⟨p₁, h₁⟩
  let u₂ : {p : P // p ∈ l} := ⟨p₂, h₂⟩
  have hu₁₂ : u₂ ≠ u₁ := fun h ↦ hne (Subtype.mk.inj h).symm
  let R : Finset {p : P // p ∈ l} := (Finset.univ.erase u₁).erase u₂
  have hRcard : R.card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu₁₂, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
  obtain ⟨⟨x, hxl⟩, hxR⟩ := Finset.card_eq_one.mp hRcard
  have hxmem : (⟨x, hxl⟩ : {p : P // p ∈ l}) ∈ R := hxR ▸ Finset.mem_singleton_self _
  have hx₂ : x ≠ p₂ := fun h ↦ (Finset.mem_erase.mp hxmem).1 (Subtype.ext h)
  have hx₁ : x ≠ p₁ := fun h ↦
    (Finset.mem_erase.mp (Finset.mem_of_mem_erase hxmem)).1 (Subtype.ext h)
  refine ⟨x, hx₁, hx₂, fun p ↦ ⟨fun hpl ↦ ?_, ?_⟩⟩
  · by_cases hp₁ : p = p₁
    · exact Or.inl hp₁
    · by_cases hp₂ : p = p₂
      · exact Or.inr (Or.inl hp₂)
      · have hpR : (⟨p, hpl⟩ : {p : P // p ∈ l}) ∈ R :=
          Finset.mem_erase.mpr ⟨fun h ↦ hp₂ (Subtype.mk.inj h),
            Finset.mem_erase.mpr ⟨fun h ↦ hp₁ (Subtype.mk.inj h), Finset.mem_univ _⟩⟩
        rw [hxR, Finset.mem_singleton] at hpR
        exact Or.inr (Or.inr (Subtype.mk.inj hpR))
  · rintro (rfl | rfl | rfl) <;> assumption

/-- In any partial linear configuration with block size `3`, `IsFragC10 P L S` is equivalent to the
`8`-point presentation `abx, bcy, cdz, daw` (`8` pairwise distinct points and `4` pairwise distinct
blocks). -/
theorem isFragC10_iff_eight_points {P L : Type*} [Membership P L]
    [Configuration.PartialLinear P L] [Configuration.IsLineRegular P L 3] {S : Finset L} :
    IsFragC10 P L S ↔
      ∃ (a b c d x y z w : P) (l₁ l₂ l₃ l₄ : L),
        ([a, b, c, d, x, y, z, w] : List P).Nodup ∧
        ([l₁, l₂, l₃, l₄] : List L).Nodup ∧
        (∀ p : P, p ∈ l₁ ↔ p = a ∨ p = b ∨ p = x) ∧
        (∀ p : P, p ∈ l₂ ↔ p = b ∨ p = c ∨ p = y) ∧
        (∀ p : P, p ∈ l₃ ↔ p = c ∨ p = d ∨ p = z) ∧
        (∀ p : P, p ∈ l₄ ↔ p = d ∨ p = a ∨ p = w) ∧
        (∀ l : L, l ∈ S ↔ l = l₁ ∨ l = l₂ ∨ l = l₃ ∨ l = l₄) := by
  constructor
  · rintro ⟨a, b, c, d, l₁, l₂, l₃, l₄,
      hab, hac, had, hbc, hbd, hcd, hl₁₂, hl₁₃, hl₁₄, hl₂₃, hl₂₄, hl₃₄,
      ha₁, hb₁, hb₂, hc₂, hc₃, hd₃, hd₄, ha₄, hdisj₁₃, hdisj₂₄, hmem⟩
    obtain ⟨x, hxa, hxb, hl₁_iff⟩ := exists_third_point_on_line hab ha₁ hb₁
    obtain ⟨y, hyb, hyc, hl₂_iff⟩ := exists_third_point_on_line hbc hb₂ hc₂
    obtain ⟨z, hzc, hzd, hl₃_iff⟩ := exists_third_point_on_line hcd hc₃ hd₃
    obtain ⟨w, hwd, hwa, hl₄_iff⟩ := exists_third_point_on_line had.symm hd₄ ha₄
    have hx₁ : x ∈ l₁ := (hl₁_iff x).mpr (Or.inr (Or.inr rfl))
    have hy₂ : y ∈ l₂ := (hl₂_iff y).mpr (Or.inr (Or.inr rfl))
    have hz₃ : z ∈ l₃ := (hl₃_iff z).mpr (Or.inr (Or.inr rfl))
    have hw₄ : w ∈ l₄ := (hl₄_iff w).mpr (Or.inr (Or.inr rfl))
    have hxc : x ≠ c := fun h ↦ hdisj₁₃ ⟨c, h ▸ hx₁, hc₃⟩
    have hxd : x ≠ d := fun h ↦ hl₁₄ (Configuration.PartialLinear.eq_of_ne_point had ha₁
      (h ▸ hx₁) ha₄ hd₄)
    have hya : y ≠ a := fun h ↦ hl₁₂ (Configuration.PartialLinear.eq_of_ne_point hab ha₁ hb₁
      (h ▸ hy₂) hb₂)
    have hyd : y ≠ d := fun h ↦ hdisj₂₄ ⟨d, h ▸ hy₂, hd₄⟩
    have hza : z ≠ a := fun h ↦ hdisj₁₃ ⟨a, ha₁, h ▸ hz₃⟩
    have hzb : z ≠ b := fun h ↦ hl₂₃ (Configuration.PartialLinear.eq_of_ne_point hbc hb₂ hc₂
      (h ▸ hz₃) hc₃)
    have hwb : w ≠ b := fun h ↦ hdisj₂₄ ⟨b, hb₂, h ▸ hw₄⟩
    have hwc : w ≠ c := fun h ↦ hl₃₄ (Configuration.PartialLinear.eq_of_ne_point hcd hc₃ hd₃
      (h ▸ hw₄) hd₄)
    have hxy : x ≠ y := fun h ↦ hxb (Configuration.PartialLinear.eq_of_ne_line hl₁₂ hx₁ hb₁
      (h ▸ hy₂) hb₂)
    have hxz : x ≠ z := fun h ↦ hdisj₁₃ ⟨x, hx₁, h ▸ hz₃⟩
    have hxw : x ≠ w := fun h ↦ hxa (Configuration.PartialLinear.eq_of_ne_line hl₁₄ hx₁ ha₁
      (h ▸ hw₄) ha₄)
    have hyz : y ≠ z := fun h ↦ hyc (Configuration.PartialLinear.eq_of_ne_line hl₂₃ hy₂ hc₂
      (h ▸ hz₃) hc₃)
    have hyw : y ≠ w := fun h ↦ hdisj₂₄ ⟨y, hy₂, h ▸ hw₄⟩
    have hzw : z ≠ w := fun h ↦ hzd (Configuration.PartialLinear.eq_of_ne_line hl₃₄ hz₃ hd₃
      (h ▸ hw₄) hd₄)
    refine ⟨a, b, c, d, x, y, z, w, l₁, l₂, l₃, l₄, ?_, ?_,
      hl₁_iff, hl₂_iff, hl₃_iff, hl₄_iff, hmem⟩
    · simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true, ← ne_eq]
      exact ⟨⟨hab, hac, had, hxa.symm, hya.symm, hza.symm, hwa.symm⟩,
        ⟨hbc, hbd, hxb.symm, hyb.symm, hzb.symm, hwb.symm⟩,
        ⟨hcd, hxc.symm, hyc.symm, hzc.symm, hwc.symm⟩,
        ⟨hxd.symm, hyd.symm, hzd.symm, hwd.symm⟩,
        ⟨hxy, hxz, hxw⟩, ⟨hyz, hyw⟩, hzw⟩
    · simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true, ← ne_eq]
      exact ⟨⟨hl₁₂, hl₁₃, hl₁₄⟩, ⟨hl₂₃, hl₂₄⟩, hl₃₄⟩
  · rintro ⟨a, b, c, d, x, y, z, w, l₁, l₂, l₃, l₄,
      hndP, hndL, hl₁_iff, hl₂_iff, hl₃_iff, hl₄_iff, hmem⟩
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true, ← ne_eq] at hndP hndL
    obtain ⟨⟨hab, hac, had, _, hay, haz, _⟩,
      ⟨hbc, hbd, _, _, hbz, hbw⟩,
      ⟨hcd, hcx, _, _, hcw⟩,
      ⟨hdx, hdy, _, _⟩,
      ⟨_, hxz, _⟩, ⟨_, hyw⟩, _⟩ := hndP
    obtain ⟨⟨hl₁₂, hl₁₃, hl₁₄⟩, ⟨hl₂₃, hl₂₄⟩, hl₃₄⟩ := hndL
    refine ⟨a, b, c, d, l₁, l₂, l₃, l₄,
      hab, hac, had, hbc, hbd, hcd, hl₁₂, hl₁₃, hl₁₄, hl₂₃, hl₂₄, hl₃₄,
      (hl₁_iff a).mpr (Or.inl rfl), (hl₁_iff b).mpr (Or.inr (Or.inl rfl)),
      (hl₂_iff b).mpr (Or.inl rfl), (hl₂_iff c).mpr (Or.inr (Or.inl rfl)),
      (hl₃_iff c).mpr (Or.inl rfl), (hl₃_iff d).mpr (Or.inr (Or.inl rfl)),
      (hl₄_iff d).mpr (Or.inl rfl), (hl₄_iff a).mpr (Or.inr (Or.inl rfl)),
      ?_, ?_, hmem⟩
    · rintro ⟨p, hp₁, hp₃⟩
      rw [hl₁_iff] at hp₁; rw [hl₃_iff] at hp₃
      rcases hp₁ with h₁ | h₁ | h₁ <;> subst h₁ <;> rcases hp₃ with h | h | h
      · exact hac h
      · exact had h
      · exact haz h
      · exact hbc h
      · exact hbd h
      · exact hbz h
      · exact hcx h.symm
      · exact hdx h.symm
      · exact hxz h
    · rintro ⟨p, hp₂, hp₄⟩
      rw [hl₂_iff] at hp₂; rw [hl₄_iff] at hp₄
      rcases hp₂ with h₁ | h₁ | h₁ <;> subst h₁ <;> rcases hp₄ with h | h | h
      · exact hbd h
      · exact hab h.symm
      · exact hbw h
      · exact hcd h
      · exact hac h.symm
      · exact hcw h
      · exact hdy h.symm
      · exact hay h.symm
      · exact hyw h

private lemma disjoint_opposite_of_hasNoTriangles {P L : Type*} [Membership P L]
    [Configuration.PartialLinear P L] (hNT : Configuration.HasNoTriangles P L)
    {p₂ p₃ : P} {l₁ l₂ l₃ : L}
    (hp₂₃ : p₂ ≠ p₃) (hl₁₂ : l₁ ≠ l₂) (hl₁₃ : l₁ ≠ l₃) (hl₂₃ : l₂ ≠ l₃)
    (h₂₁ : p₂ ∈ l₁) (h₂₂ : p₂ ∈ l₂) (h₃₂ : p₃ ∈ l₂) (h₃₃ : p₃ ∈ l₃) :
    ¬ ∃ q : P, q ∈ l₁ ∧ q ∈ l₃ := by
  rintro ⟨q, hq₁, hq₃⟩
  have hqp₂ : q ≠ p₂ := fun h ↦
    hl₂₃ (Configuration.PartialLinear.eq_of_ne_point hp₂₃ h₂₂ h₃₂ (h ▸ hq₃) h₃₃)
  have hqp₃ : q ≠ p₃ := fun h ↦
    hl₁₂ (Configuration.PartialLinear.eq_of_ne_point hp₂₃ h₂₁ (h ▸ hq₁) h₂₂ h₃₂)
  rw [Configuration.hasNoTriangles_iff] at hNT
  exact hNT q p₂ p₃ l₁ l₂ l₃
    hqp₂ hqp₃ hp₂₃ hl₁₂ hl₁₃ hl₂₃ hq₁ h₂₁ h₂₂ h₃₂ h₃₃ hq₃

/-- In a triangle-free partial linear configuration, opposite lines in any `4`-cycle of lines are
automatically disjoint. -/
theorem isFragC10_iff_of_hasNoTriangles {P L : Type*} [Membership P L]
    [Configuration.PartialLinear P L] (hNT : Configuration.HasNoTriangles P L) {S : Finset L} :
    IsFragC10 P L S ↔
      ∃ (p₁ p₂ p₃ p₄ : P) (l₁ l₂ l₃ l₄ : L),
        p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₁ ≠ p₄ ∧ p₂ ≠ p₃ ∧ p₂ ≠ p₄ ∧ p₃ ≠ p₄ ∧
        l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₁ ≠ l₄ ∧ l₂ ≠ l₃ ∧ l₂ ≠ l₄ ∧ l₃ ≠ l₄ ∧
        p₁ ∈ l₁ ∧ p₂ ∈ l₁ ∧ p₂ ∈ l₂ ∧ p₃ ∈ l₂ ∧ p₃ ∈ l₃ ∧ p₄ ∈ l₃ ∧ p₄ ∈ l₄ ∧ p₁ ∈ l₄ ∧
        (∀ l : L, l ∈ S ↔ l = l₁ ∨ l = l₂ ∨ l = l₃ ∨ l = l₄) := by
  rw [isFragC10_iff]
  constructor
  · rintro ⟨p₁, p₂, p₃, p₄, l₁, l₂, l₃, l₄,
      hp₁₂, hp₁₃, hp₁₄, hp₂₃, hp₂₄, hp₃₄, hl₁₂, hl₁₃, hl₁₄, hl₂₃, hl₂₄, hl₃₄,
      h₁₁, h₂₁, h₂₂, h₃₂, h₃₃, h₄₃, h₄₄, h₁₄, _, _, hmem⟩
    exact ⟨p₁, p₂, p₃, p₄, l₁, l₂, l₃, l₄,
      hp₁₂, hp₁₃, hp₁₄, hp₂₃, hp₂₄, hp₃₄, hl₁₂, hl₁₃, hl₁₄, hl₂₃, hl₂₄, hl₃₄,
      h₁₁, h₂₁, h₂₂, h₃₂, h₃₃, h₄₃, h₄₄, h₁₄, hmem⟩
  · rintro ⟨p₁, p₂, p₃, p₄, l₁, l₂, l₃, l₄,
      hp₁₂, hp₁₃, hp₁₄, hp₂₃, hp₂₄, hp₃₄, hl₁₂, hl₁₃, hl₁₄, hl₂₃, hl₂₄, hl₃₄,
      h₁₁, h₂₁, h₂₂, h₃₂, h₃₃, h₄₃, h₄₄, h₁₄, hmem⟩
    refine ⟨p₁, p₂, p₃, p₄, l₁, l₂, l₃, l₄,
      hp₁₂, hp₁₃, hp₁₄, hp₂₃, hp₂₄, hp₃₄, hl₁₂, hl₁₃, hl₁₄, hl₂₃, hl₂₄, hl₃₄,
      h₁₁, h₂₁, h₂₂, h₃₂, h₃₃, h₄₃, h₄₄, h₁₄, ?_, ?_, hmem⟩
    · exact disjoint_opposite_of_hasNoTriangles hNT hp₂₃ hl₁₂ hl₁₃ hl₂₃ h₂₁ h₂₂ h₃₂ h₃₃
    · exact disjoint_opposite_of_hasNoTriangles hNT hp₃₄ hl₂₃ hl₂₄ hl₃₄ h₃₂ h₃₃ h₄₃ h₄₄

/-- Number of occurrences of the `4`-block square fragment `C₁₀` in a finite configuration. -/
noncomputable def fragCountC10 (P L : Type*) [Membership P L] [Fintype L] : ℕ :=
  (@Finset.filter (Finset L) (IsFragC10 P L) (Classical.decPred _)
    (Finset.univ.powersetCard 4)).card

/-- Definitional unfolding of `fragCountC10`. -/
lemma fragCountC10_def (P L : Type*) [Membership P L] [Fintype L] :
    fragCountC10 P L =
      (@Finset.filter (Finset L) (IsFragC10 P L) (Classical.decPred _)
        (Finset.univ.powersetCard 4)).card := by rfl

/-- A finset `E` of edges in `Configuration.leviGraph P L` is the edge set of an `8`-cycle if
there exists a closed cycle walk `w` of length `8` whose edge set is `E`. -/
def IsLeviEightCycleEdges (P L : Type*) [Membership P L]
    (E : Finset (Sym2 (P ⊕ L))) : Prop :=
  ∃ (u : P ⊕ L) (w : (Configuration.leviGraph P L).Walk u u),
    w.IsCycle ∧ w.length = 8 ∧ ∀ e : Sym2 (P ⊕ L), e ∈ E ↔ e ∈ w.edges

/-- Definitional unfolding of `IsLeviEightCycleEdges`. -/
lemma isLeviEightCycleEdges_def (P L : Type*) [Membership P L]
    (E : Finset (Sym2 (P ⊕ L))) :
    IsLeviEightCycleEdges P L E =
      ∃ (u : P ⊕ L) (w : (Configuration.leviGraph P L).Walk u u),
        w.IsCycle ∧ w.length = 8 ∧ ∀ e : Sym2 (P ⊕ L), e ∈ E ↔ e ∈ w.edges := by rfl

/-- Explicit characterization of `IsLeviEightCycleEdges`. -/
@[simp, grind =] lemma isLeviEightCycleEdges_iff (P L : Type*) [Membership P L]
    {E : Finset (Sym2 (P ⊕ L))} :
    IsLeviEightCycleEdges P L E ↔
      ∃ (u : P ⊕ L) (w : (Configuration.leviGraph P L).Walk u u),
        w.IsCycle ∧ w.length = 8 ∧ ∀ e : Sym2 (P ⊕ L), e ∈ E ↔ e ∈ w.edges := by rfl

/-- Unordered `8`-cycles in `Configuration.leviGraph P L`, represented by their `8`-element edge
finsets. -/
abbrev LeviEightCycle (P L : Type*) [Membership P L] : Type _ :=
  {E : Finset (Sym2 (P ⊕ L)) // IsLeviEightCycleEdges P L E}

@[ext] lemma LeviEightCycle.ext {P L : Type*} [Membership P L]
    {C₁ C₂ : LeviEightCycle P L} (h : C₁.1 = C₂.1) : C₁ = C₂ :=
  Subtype.ext h

/-- Set of edge finsets of `8`-cycles in `Configuration.leviGraph P L`. -/
def leviEightCycleSet (P L : Type*) [Membership P L] : Set (Finset (Sym2 (P ⊕ L))) :=
  {E | IsLeviEightCycleEdges P L E}

/-- Definitional unfolding of `leviEightCycleSet`. -/
lemma leviEightCycleSet_def (P L : Type*) [Membership P L] :
    leviEightCycleSet P L = {E | IsLeviEightCycleEdges P L E} := by rfl

private def eightCycleEdges {P L : Type*} [DecidableEq P] [DecidableEq L]
    (p₁ p₂ p₃ p₄ : P) (l₁ l₂ l₃ l₄ : L) : Finset (Sym2 (P ⊕ L)) :=
  {s(Sum.inl p₁, Sum.inr l₁), s(Sum.inr l₁, Sum.inl p₂),
   s(Sum.inl p₂, Sum.inr l₂), s(Sum.inr l₂, Sum.inl p₃),
   s(Sum.inl p₃, Sum.inr l₃), s(Sum.inr l₃, Sum.inl p₄),
   s(Sum.inl p₄, Sum.inr l₄), s(Sum.inr l₄, Sum.inl p₁)}

private lemma eightCycleEdges_isLeviEightCycleEdges {P L : Type*} [Membership P L]
    [DecidableEq P] [DecidableEq L] {p₁ p₂ p₃ p₄ : P} {l₁ l₂ l₃ l₄ : L}
    (hp₁₂ : p₁ ≠ p₂) (hp₁₃ : p₁ ≠ p₃) (hp₁₄ : p₁ ≠ p₄)
    (hp₂₃ : p₂ ≠ p₃) (hp₂₄ : p₂ ≠ p₄) (hp₃₄ : p₃ ≠ p₄)
    (hl₁₂ : l₁ ≠ l₂) (hl₁₃ : l₁ ≠ l₃) (hl₁₄ : l₁ ≠ l₄)
    (hl₂₃ : l₂ ≠ l₃) (hl₂₄ : l₂ ≠ l₄) (hl₃₄ : l₃ ≠ l₄)
    (h₁₁ : p₁ ∈ l₁) (h₂₁ : p₂ ∈ l₁) (h₂₂ : p₂ ∈ l₂) (h₃₂ : p₃ ∈ l₂)
    (h₃₃ : p₃ ∈ l₃) (h₄₃ : p₄ ∈ l₃) (h₄₄ : p₄ ∈ l₄) (h₁₄ : p₁ ∈ l₄) :
    IsLeviEightCycleEdges P L (eightCycleEdges p₁ p₂ p₃ p₄ l₁ l₂ l₃ l₄) := by
  let G := Configuration.leviGraph P L
  let w : G.Walk (Sum.inl p₁) (Sum.inl p₁) :=
    .cons (Configuration.leviGraph_adj_inl_inr.mpr h₁₁)
      (.cons (Configuration.leviGraph_adj_inr_inl.mpr h₂₁)
        (.cons (Configuration.leviGraph_adj_inl_inr.mpr h₂₂)
          (.cons (Configuration.leviGraph_adj_inr_inl.mpr h₃₂)
            (.cons (Configuration.leviGraph_adj_inl_inr.mpr h₃₃)
              (.cons (Configuration.leviGraph_adj_inr_inl.mpr h₄₃)
                (.cons (Configuration.leviGraph_adj_inl_inr.mpr h₄₄)
                  (.cons (Configuration.leviGraph_adj_inr_inl.mpr h₁₄) .nil)))))))
  have hw : w.IsCycle := SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simp [w, SimpleGraph.Walk.isPath_def,
          hl₁₂, hl₁₃, hl₁₄, hl₂₃, hl₂₄, hl₃₄,
          hp₂₃, hp₂₄, hp₁₂.symm, hp₃₄, hp₁₃.symm, hp₁₄.symm],
     by simp [w]⟩
  refine ⟨Sum.inl p₁, w, hw, rfl, fun e ↦ ?_⟩
  simp only [w, eightCycleEdges, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
    List.mem_cons, List.mem_nil_iff, or_false, Finset.mem_insert, Finset.mem_singleton]

private lemma levi_adj_inl_eq' {P L : Type*} [Membership P L] {p : P} {v : P ⊕ L}
    (h : (Configuration.leviGraph P L).Adj (Sum.inl p) v) : ∃ l : L, v = Sum.inr l := by
  rcases v with _ | l
  · exact False.elim h
  · exact ⟨l, rfl⟩

private lemma levi_adj_inr_eq' {P L : Type*} [Membership P L] {l : L} {v : P ⊕ L}
    (h : (Configuration.leviGraph P L).Adj (Sum.inr l) v) : ∃ p : P, v = Sum.inl p := by
  rcases v with p | _
  · exact ⟨p, rfl⟩
  · exact False.elim h

private lemma exists_square_of_leviEightCycleWalk {P L : Type*} [Membership P L]
    [DecidableEq P] [DecidableEq L]
    {u : P ⊕ L} {w : (Configuration.leviGraph P L).Walk u u}
    (hw : w.IsCycle) (hlen : w.length = 8) :
    ∃ (p₁ p₂ p₃ p₄ : P) (l₁ l₂ l₃ l₄ : L),
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₁ ≠ p₄ ∧ p₂ ≠ p₃ ∧ p₂ ≠ p₄ ∧ p₃ ≠ p₄ ∧
      l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₁ ≠ l₄ ∧ l₂ ≠ l₃ ∧ l₂ ≠ l₄ ∧ l₃ ≠ l₄ ∧
      p₁ ∈ l₁ ∧ p₂ ∈ l₁ ∧ p₂ ∈ l₂ ∧ p₃ ∈ l₂ ∧ p₃ ∈ l₃ ∧ p₄ ∈ l₃ ∧ p₄ ∈ l₄ ∧ p₁ ∈ l₄ ∧
      ∀ e : Sym2 (P ⊕ L), e ∈ w.edges ↔ e ∈ eightCycleEdges p₁ p₂ p₃ p₄ l₁ l₂ l₃ l₄ := by
  have hsup := hw.support_nodup
  rcases u with p₁ | l₁
  · rcases w with _ | ⟨h₁, _ | ⟨h₂, _ | ⟨h₃, _ | ⟨h₄, _ |
      ⟨h₅, _ | ⟨h₆, _ | ⟨h₇, _ | ⟨h₈, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
    obtain ⟨l₁, rfl⟩ := levi_adj_inl_eq' h₁
    obtain ⟨p₂, rfl⟩ := levi_adj_inr_eq' h₂
    obtain ⟨l₂, rfl⟩ := levi_adj_inl_eq' h₃
    obtain ⟨p₃, rfl⟩ := levi_adj_inr_eq' h₄
    obtain ⟨l₃, rfl⟩ := levi_adj_inl_eq' h₅
    obtain ⟨p₄, rfl⟩ := levi_adj_inr_eq' h₆
    obtain ⟨l₄, rfl⟩ := levi_adj_inl_eq' h₇
    have hnd : ([Sum.inr l₁, Sum.inl p₂, Sum.inr l₂, Sum.inl p₃,
        Sum.inr l₃, Sum.inl p₄, Sum.inr l₄, Sum.inl p₁] : List (P ⊕ L)).Nodup := hsup
    rw [List.nodup_cons] at hnd; obtain ⟨hl1, hnd⟩ := hnd
    rw [List.nodup_cons] at hnd; obtain ⟨hp2, hnd⟩ := hnd
    rw [List.nodup_cons] at hnd; obtain ⟨hl2, hnd⟩ := hnd
    rw [List.nodup_cons] at hnd; obtain ⟨hp3, hnd⟩ := hnd
    rw [List.nodup_cons] at hnd; obtain ⟨hl3, hnd⟩ := hnd
    rw [List.nodup_cons] at hnd; obtain ⟨hp4, _⟩ := hnd
    refine ⟨p₁, p₂, p₃, p₄, l₁, l₂, l₃, l₄,
      fun h ↦ hp2 (by simp [h]), fun h ↦ hp3 (by simp [h]), fun h ↦ hp4 (by simp [h]),
      fun h ↦ hp2 (by simp [h]), fun h ↦ hp2 (by simp [h]), fun h ↦ hp3 (by simp [h]),
      fun h ↦ hl1 (by simp [h]), fun h ↦ hl1 (by simp [h]), fun h ↦ hl1 (by simp [h]),
      fun h ↦ hl2 (by simp [h]), fun h ↦ hl2 (by simp [h]), fun h ↦ hl3 (by simp [h]),
      h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, fun e ↦ ?_⟩
    simp only [eightCycleEdges, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
      List.mem_cons, List.mem_nil_iff, or_false, Finset.mem_insert, Finset.mem_singleton]
  · rcases w with _ | ⟨h₁, _ | ⟨h₂, _ | ⟨h₃, _ | ⟨h₄, _ |
      ⟨h₅, _ | ⟨h₆, _ | ⟨h₇, _ | ⟨h₈, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
    obtain ⟨p₂, rfl⟩ := levi_adj_inr_eq' h₁
    obtain ⟨l₂, rfl⟩ := levi_adj_inl_eq' h₂
    obtain ⟨p₃, rfl⟩ := levi_adj_inr_eq' h₃
    obtain ⟨l₃, rfl⟩ := levi_adj_inl_eq' h₄
    obtain ⟨p₄, rfl⟩ := levi_adj_inr_eq' h₅
    obtain ⟨l₄, rfl⟩ := levi_adj_inl_eq' h₆
    obtain ⟨p₁, rfl⟩ := levi_adj_inr_eq' h₇
    have hnd : ([Sum.inl p₂, Sum.inr l₂, Sum.inl p₃, Sum.inr l₃,
        Sum.inl p₄, Sum.inr l₄, Sum.inl p₁, Sum.inr l₁] : List (P ⊕ L)).Nodup := hsup
    rw [List.nodup_cons] at hnd; obtain ⟨hp2, hnd⟩ := hnd
    rw [List.nodup_cons] at hnd; obtain ⟨hl2, hnd⟩ := hnd
    rw [List.nodup_cons] at hnd; obtain ⟨hp3, hnd⟩ := hnd
    rw [List.nodup_cons] at hnd; obtain ⟨hl3, hnd⟩ := hnd
    rw [List.nodup_cons] at hnd; obtain ⟨hp4, hnd⟩ := hnd
    rw [List.nodup_cons] at hnd; obtain ⟨hl4, _⟩ := hnd
    refine ⟨p₁, p₂, p₃, p₄, l₁, l₂, l₃, l₄,
      fun h ↦ hp2 (by simp [h]), fun h ↦ hp3 (by simp [h]), fun h ↦ hp4 (by simp [h]),
      fun h ↦ hp2 (by simp [h]), fun h ↦ hp2 (by simp [h]), fun h ↦ hp3 (by simp [h]),
      fun h ↦ hl2 (by simp [h]), fun h ↦ hl3 (by simp [h]), fun h ↦ hl4 (by simp [h]),
      fun h ↦ hl2 (by simp [h]), fun h ↦ hl2 (by simp [h]), fun h ↦ hl3 (by simp [h]),
      h₈, h₁, h₂, h₃, h₄, h₅, h₆, h₇, fun e ↦ ?_⟩
    simp only [eightCycleEdges, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
      List.mem_cons, List.mem_nil_iff, or_false, Finset.mem_insert, Finset.mem_singleton]
    tauto

private lemma mem_eightCycleEdges_of_square {P L : Type*} [Membership P L]
    [DecidableEq P] [DecidableEq L] [Configuration.PartialLinear P L]
    {q₁ q₂ q₃ q₄ : P} {m₁ m₂ m₃ m₄ : L}
    (hm₁₂ : m₁ ≠ m₂) (hm₁₄ : m₁ ≠ m₄) (hm₂₃ : m₂ ≠ m₃) (hm₃₄ : m₃ ≠ m₄)
    (k₁₁ : q₁ ∈ m₁) (k₂₁ : q₂ ∈ m₁) (k₂₂ : q₂ ∈ m₂) (k₃₂ : q₃ ∈ m₂)
    (k₃₃ : q₃ ∈ m₃) (k₄₃ : q₄ ∈ m₃) (k₄₄ : q₄ ∈ m₄) (k₁₄ : q₁ ∈ m₄)
    (hdisj₁₃ : ¬ ∃ p : P, p ∈ m₁ ∧ p ∈ m₃)
    (hdisj₂₄ : ¬ ∃ p : P, p ∈ m₂ ∧ p ∈ m₄)
    {p : P} {l l' : L}
    (hl : l = m₁ ∨ l = m₂ ∨ l = m₃ ∨ l = m₄)
    (hl' : l' = m₁ ∨ l' = m₂ ∨ l' = m₃ ∨ l' = m₄)
    (hne : l ≠ l') (hpl : p ∈ l) (hpl' : p ∈ l') :
    s(Sum.inl p, Sum.inr l) ∈ eightCycleEdges q₁ q₂ q₃ q₄ m₁ m₂ m₃ m₄ := by
  rcases hl with rfl | rfl | rfl | rfl <;> rcases hl' with rfl | rfl | rfl | rfl
  · exact absurd rfl hne
  · obtain rfl := Configuration.PartialLinear.eq_of_ne_line hm₁₂ hpl k₂₁ hpl' k₂₂
    simp [eightCycleEdges]
  · exact False.elim (hdisj₁₃ ⟨p, hpl, hpl'⟩)
  · obtain rfl := Configuration.PartialLinear.eq_of_ne_line hm₁₄ hpl k₁₁ hpl' k₁₄
    simp [eightCycleEdges]
  · obtain rfl := Configuration.PartialLinear.eq_of_ne_line hm₁₂ hpl' k₂₁ hpl k₂₂
    simp [eightCycleEdges]
  · exact absurd rfl hne
  · obtain rfl := Configuration.PartialLinear.eq_of_ne_line hm₂₃ hpl k₃₂ hpl' k₃₃
    simp [eightCycleEdges]
  · exact False.elim (hdisj₂₄ ⟨p, hpl, hpl'⟩)
  · exact False.elim (hdisj₁₃ ⟨p, hpl', hpl⟩)
  · obtain rfl := Configuration.PartialLinear.eq_of_ne_line hm₂₃ hpl' k₃₂ hpl k₃₃
    simp [eightCycleEdges]
  · exact absurd rfl hne
  · obtain rfl := Configuration.PartialLinear.eq_of_ne_line hm₃₄ hpl k₄₃ hpl' k₄₄
    simp [eightCycleEdges]
  · obtain rfl := Configuration.PartialLinear.eq_of_ne_line hm₁₄ hpl' k₁₁ hpl k₁₄
    simp [eightCycleEdges]
  · exact False.elim (hdisj₂₄ ⟨p, hpl', hpl⟩)
  · obtain rfl := Configuration.PartialLinear.eq_of_ne_line hm₃₄ hpl' k₄₃ hpl k₄₄
    simp [eightCycleEdges]
  · exact absurd rfl hne

private lemma eightCycleEdges_sub_of_iff {P L : Type*} [Membership P L]
    [DecidableEq P] [DecidableEq L] [Configuration.PartialLinear P L]
    {p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : P} {l₁ l₂ l₃ l₄ m₁ m₂ m₃ m₄ : L}
    (hl₁₂ : l₁ ≠ l₂) (hl₁₄ : l₁ ≠ l₄) (hl₂₃ : l₂ ≠ l₃) (hl₃₄ : l₃ ≠ l₄)
    (h₁₁ : p₁ ∈ l₁) (h₂₁ : p₂ ∈ l₁) (h₂₂ : p₂ ∈ l₂) (h₃₂ : p₃ ∈ l₂)
    (h₃₃ : p₃ ∈ l₃) (h₄₃ : p₄ ∈ l₃) (h₄₄ : p₄ ∈ l₄) (h₁₄ : p₁ ∈ l₄)
    (hm₁₂ : m₁ ≠ m₂) (hm₁₄ : m₁ ≠ m₄) (hm₂₃ : m₂ ≠ m₃) (hm₃₄ : m₃ ≠ m₄)
    (k₁₁ : q₁ ∈ m₁) (k₂₁ : q₂ ∈ m₁) (k₂₂ : q₂ ∈ m₂) (k₃₂ : q₃ ∈ m₂)
    (k₃₃ : q₃ ∈ m₃) (k₄₃ : q₄ ∈ m₃) (k₄₄ : q₄ ∈ m₄) (k₁₄ : q₁ ∈ m₄)
    (hdisj₁₃ : ¬ ∃ p : P, p ∈ m₁ ∧ p ∈ m₃)
    (hdisj₂₄ : ¬ ∃ p : P, p ∈ m₂ ∧ p ∈ m₄)
    (hset : ∀ l : L,
      (l = l₁ ∨ l = l₂ ∨ l = l₃ ∨ l = l₄) ↔ (l = m₁ ∨ l = m₂ ∨ l = m₃ ∨ l = m₄)) :
    eightCycleEdges p₁ p₂ p₃ p₄ l₁ l₂ l₃ l₄ ⊆ eightCycleEdges q₁ q₂ q₃ q₄ m₁ m₂ m₃ m₄ := by
  have hl1 : l₁ = m₁ ∨ l₁ = m₂ ∨ l₁ = m₃ ∨ l₁ = m₄ := (hset l₁).mp (Or.inl rfl)
  have hl2 : l₂ = m₁ ∨ l₂ = m₂ ∨ l₂ = m₃ ∨ l₂ = m₄ := (hset l₂).mp (Or.inr (Or.inl rfl))
  have hl3 : l₃ = m₁ ∨ l₃ = m₂ ∨ l₃ = m₃ ∨ l₃ = m₄ :=
    (hset l₃).mp (Or.inr (Or.inr (Or.inl rfl)))
  have hl4 : l₄ = m₁ ∨ l₄ = m₂ ∨ l₄ = m₃ ∨ l₄ = m₄ :=
    (hset l₄).mp (Or.inr (Or.inr (Or.inr rfl)))
  simp only [eightCycleEdges, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  refine ⟨mem_eightCycleEdges_of_square hm₁₂ hm₁₄ hm₂₃ hm₃₄ k₁₁ k₂₁ k₂₂ k₃₂ k₃₃ k₄₃ k₄₄ k₁₄
      hdisj₁₃ hdisj₂₄ hl1 hl4 hl₁₄ h₁₁ h₁₄, ?_,
    mem_eightCycleEdges_of_square hm₁₂ hm₁₄ hm₂₃ hm₃₄ k₁₁ k₂₁ k₂₂ k₃₂ k₃₃ k₄₃ k₄₄ k₁₄
      hdisj₁₃ hdisj₂₄ hl2 hl1 hl₁₂.symm h₂₂ h₂₁, ?_,
    mem_eightCycleEdges_of_square hm₁₂ hm₁₄ hm₂₃ hm₃₄ k₁₁ k₂₁ k₂₂ k₃₂ k₃₃ k₄₃ k₄₄ k₁₄
      hdisj₁₃ hdisj₂₄ hl3 hl2 hl₂₃.symm h₃₃ h₃₂, ?_,
    mem_eightCycleEdges_of_square hm₁₂ hm₁₄ hm₂₃ hm₃₄ k₁₁ k₂₁ k₂₂ k₃₂ k₃₃ k₄₃ k₄₄ k₁₄
      hdisj₁₃ hdisj₂₄ hl4 hl3 hl₃₄.symm h₄₄ h₄₃, ?_⟩
  · rw [Sym2.eq_swap (a := Sum.inr l₁) (b := Sum.inl p₂)]
    exact mem_eightCycleEdges_of_square hm₁₂ hm₁₄ hm₂₃ hm₃₄ k₁₁ k₂₁ k₂₂ k₃₂ k₃₃ k₄₃ k₄₄ k₁₄
      hdisj₁₃ hdisj₂₄ hl1 hl2 hl₁₂ h₂₁ h₂₂
  · rw [Sym2.eq_swap (a := Sum.inr l₂) (b := Sum.inl p₃)]
    exact mem_eightCycleEdges_of_square hm₁₂ hm₁₄ hm₂₃ hm₃₄ k₁₁ k₂₁ k₂₂ k₃₂ k₃₃ k₄₃ k₄₄ k₁₄
      hdisj₁₃ hdisj₂₄ hl2 hl3 hl₂₃ h₃₂ h₃₃
  · rw [Sym2.eq_swap (a := Sum.inr l₃) (b := Sum.inl p₄)]
    exact mem_eightCycleEdges_of_square hm₁₂ hm₁₄ hm₂₃ hm₃₄ k₁₁ k₂₁ k₂₂ k₃₂ k₃₃ k₄₃ k₄₄ k₁₄
      hdisj₁₃ hdisj₂₄ hl3 hl4 hl₃₄ h₄₃ h₄₄
  · rw [Sym2.eq_swap (a := Sum.inr l₄) (b := Sum.inl p₁)]
    exact mem_eightCycleEdges_of_square hm₁₂ hm₁₄ hm₂₃ hm₃₄ k₁₁ k₂₁ k₂₂ k₃₂ k₃₃ k₄₃ k₄₄ k₁₄
      hdisj₁₃ hdisj₂₄ hl4 hl1 hl₁₄.symm h₁₄ h₁₁

private def leviEdgeLines' {P L : Type*} (e : Sym2 (P ⊕ L)) : Finset L :=
  Sym2.lift ⟨fun x y ↦ match x, y with
    | Sum.inl _, Sum.inr l => {l}
    | Sum.inr l, Sum.inl _ => {l}
    | _, _ => ∅,
    fun x y ↦ by cases x <;> cases y <;> rfl⟩ e

private lemma biUnion_leviEdgeLines_eightCycleEdges {P L : Type*} [DecidableEq P] [DecidableEq L]
    (p₁ p₂ p₃ p₄ : P) (l₁ l₂ l₃ l₄ : L) :
    (eightCycleEdges p₁ p₂ p₃ p₄ l₁ l₂ l₃ l₄).biUnion leviEdgeLines' = {l₁, l₂, l₃, l₄} := by
  ext l
  simp only [eightCycleEdges, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨e, he, hl⟩
    rcases he with h | h | h | h | h | h | h | h <;> rw [h] at hl <;>
      simp [leviEdgeLines'] at hl <;> simp [hl]
  · rintro (hl | hl | hl | hl) <;> subst hl
    · exact ⟨s(Sum.inl p₁, Sum.inr l), Or.inl rfl, by simp [leviEdgeLines']⟩
    · exact ⟨s(Sum.inl p₂, Sum.inr l), Or.inr (Or.inr (Or.inl rfl)),
        by simp [leviEdgeLines']⟩
    · exact ⟨s(Sum.inl p₃, Sum.inr l),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by simp [leviEdgeLines']⟩
    · exact ⟨s(Sum.inl p₄, Sum.inr l),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
        by simp [leviEdgeLines']⟩

private lemma exists_squareTuple {P L : Type*} [Membership P L] {S : Finset L}
    (hS : IsFragC10 P L S) :
    ∃ t : (P × P × P × P) × (L × L × L × L),
      t.1.1 ≠ t.1.2.1 ∧ t.1.1 ≠ t.1.2.2.1 ∧ t.1.1 ≠ t.1.2.2.2 ∧
      t.1.2.1 ≠ t.1.2.2.1 ∧ t.1.2.1 ≠ t.1.2.2.2 ∧ t.1.2.2.1 ≠ t.1.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2.1 ∧ t.2.1 ≠ t.2.2.2.2 ∧
      t.2.2.1 ≠ t.2.2.2.1 ∧ t.2.2.1 ≠ t.2.2.2.2 ∧ t.2.2.2.1 ≠ t.2.2.2.2 ∧
      t.1.1 ∈ t.2.1 ∧ t.1.2.1 ∈ t.2.1 ∧ t.1.2.1 ∈ t.2.2.1 ∧ t.1.2.2.1 ∈ t.2.2.1 ∧
      t.1.2.2.1 ∈ t.2.2.2.1 ∧ t.1.2.2.2 ∈ t.2.2.2.1 ∧
      t.1.2.2.2 ∈ t.2.2.2.2 ∧ t.1.1 ∈ t.2.2.2.2 ∧
      (¬ ∃ p : P, p ∈ t.2.1 ∧ p ∈ t.2.2.2.1) ∧
      (¬ ∃ p : P, p ∈ t.2.2.1 ∧ p ∈ t.2.2.2.2) ∧
      (∀ l : L, l ∈ S ↔
        l = t.2.1 ∨ l = t.2.2.1 ∨ l = t.2.2.2.1 ∨ l = t.2.2.2.2) := by
  obtain ⟨p₁, p₂, p₃, p₄, l₁, l₂, l₃, l₄, h⟩ := isFragC10_iff.mp hS
  exact ⟨⟨(p₁, p₂, p₃, p₄), (l₁, l₂, l₃, l₄)⟩, h⟩

private noncomputable def squareEightCycleEdges {P L : Type*} [Membership P L]
    [DecidableEq P] [DecidableEq L] (S : Finset L) (hS : IsFragC10 P L S) :
    Finset (Sym2 (P ⊕ L)) :=
  let t := (exists_squareTuple hS).choose
  eightCycleEdges t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2

private lemma squareEightCycleEdges_spec {P L : Type*} [Membership P L]
    [DecidableEq P] [DecidableEq L]
    (S : Finset L) (hS : IsFragC10 P L S) :
    IsLeviEightCycleEdges P L (squareEightCycleEdges S hS) ∧
    (squareEightCycleEdges S hS).biUnion leviEdgeLines' = S := by
  dsimp only [squareEightCycleEdges]
  obtain ⟨hp₁₂, hp₁₃, hp₁₄, hp₂₃, hp₂₄, hp₃₄, hl₁₂, hl₁₃, hl₁₄, hl₂₃, hl₂₄, hl₃₄,
    h₁₁, h₂₁, h₂₂, h₃₂, h₃₃, h₄₃, h₄₄, h₁₄, _, _, hmem⟩ := (exists_squareTuple hS).choose_spec
  refine ⟨eightCycleEdges_isLeviEightCycleEdges
    hp₁₂ hp₁₃ hp₁₄ hp₂₃ hp₂₄ hp₃₄ hl₁₂ hl₁₃ hl₁₄ hl₂₃ hl₂₄ hl₃₄
    h₁₁ h₂₁ h₂₂ h₃₂ h₃₃ h₄₃ h₄₄ h₁₄, ?_⟩
  rw [biUnion_leviEdgeLines_eightCycleEdges]
  ext l
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, hmem]

private lemma squareEightCycleEdges_eq_of_witness {P L : Type*} [Membership P L]
    [DecidableEq P] [DecidableEq L] [Configuration.PartialLinear P L]
    {S : Finset L} (hS : IsFragC10 P L S)
    {p₁ p₂ p₃ p₄ : P} {l₁ l₂ l₃ l₄ : L}
    (hl₁₂ : l₁ ≠ l₂) (hl₁₄ : l₁ ≠ l₄) (hl₂₃ : l₂ ≠ l₃) (hl₃₄ : l₃ ≠ l₄)
    (h₁₁ : p₁ ∈ l₁) (h₂₁ : p₂ ∈ l₁) (h₂₂ : p₂ ∈ l₂) (h₃₂ : p₃ ∈ l₂)
    (h₃₃ : p₃ ∈ l₃) (h₄₃ : p₄ ∈ l₃) (h₄₄ : p₄ ∈ l₄) (h₁₄ : p₁ ∈ l₄)
    (hdisj₁₃ : ¬ ∃ p : P, p ∈ l₁ ∧ p ∈ l₃)
    (hdisj₂₄ : ¬ ∃ p : P, p ∈ l₂ ∧ p ∈ l₄)
    (hSeq : ∀ l : L, l ∈ S ↔ l = l₁ ∨ l = l₂ ∨ l = l₃ ∨ l = l₄) :
    squareEightCycleEdges S hS = eightCycleEdges p₁ p₂ p₃ p₄ l₁ l₂ l₃ l₄ := by
  dsimp only [squareEightCycleEdges]
  obtain ⟨_, _, _, _, _, _, km₁₂, _, km₁₄, km₂₃, _, km₃₄,
    k₁₁, k₂₁, k₂₂, k₃₂, k₃₃, k₄₃, k₄₄, k₁₄, kdisj₁₃, kdisj₂₄, kmem⟩ :=
    (exists_squareTuple hS).choose_spec
  have hiff : ∀ l : L,
      (l = _ ∨ l = _ ∨ l = _ ∨ l = _) ↔ (l = l₁ ∨ l = l₂ ∨ l = l₃ ∨ l = l₄) :=
    fun l ↦ (kmem l).symm.trans (hSeq l)
  exact Finset.Subset.antisymm
    (eightCycleEdges_sub_of_iff km₁₂ km₁₄ km₂₃ km₃₄ k₁₁ k₂₁ k₂₂ k₃₂ k₃₃ k₄₃ k₄₄ k₁₄
      hl₁₂ hl₁₄ hl₂₃ hl₃₄ h₁₁ h₂₁ h₂₂ h₃₂ h₃₃ h₄₃ h₄₄ h₁₄ hdisj₁₃ hdisj₂₄ hiff)
    (eightCycleEdges_sub_of_iff hl₁₂ hl₁₄ hl₂₃ hl₃₄ h₁₁ h₂₁ h₂₂ h₃₂ h₃₃ h₄₃ h₄₄ h₁₄
      km₁₂ km₁₄ km₂₃ km₃₄ k₁₁ k₂₁ k₂₂ k₃₂ k₃₃ k₄₃ k₄₄ k₁₄ kdisj₁₃ kdisj₂₄
      fun l ↦ (hiff l).symm)

/-- In any triangle-free partial linear configuration `(P, L)`, `4`-block square fragments
(`IsFragC10 P L`) correspond bijectively to unordered `8`-cycles in `Configuration.leviGraph P L`.
-/
noncomputable def fragC10EquivLeviEightCycle (P L : Type*) [Membership P L]
    [Configuration.PartialLinear P L] (hNT : Configuration.HasNoTriangles P L) :
    {S : Finset L // IsFragC10 P L S} ≃ LeviEightCycle P L where
  toFun S := by
    classical
    exact ⟨squareEightCycleEdges S.1 S.2, (squareEightCycleEdges_spec S.1 S.2).1⟩
  invFun C := by
    classical
    refine ⟨C.1.biUnion leviEdgeLines', ?_⟩
    obtain ⟨u, w, hw, hlen, hE⟩ := (isLeviEightCycleEdges_iff P L).mp C.2
    obtain ⟨p₁, p₂, p₃, p₄, l₁, l₂, l₃, l₄,
      hp₁₂, hp₁₃, hp₁₄, hp₂₃, hp₂₄, hp₃₄, hl₁₂, hl₁₃, hl₁₄, hl₂₃, hl₂₄, hl₃₄,
      h₁₁, h₂₁, h₂₂, h₃₂, h₃₃, h₄₃, h₄₄, h₁₄, hwE⟩ :=
      exists_square_of_leviEightCycleWalk hw hlen
    have hCeq : C.1 = eightCycleEdges p₁ p₂ p₃ p₄ l₁ l₂ l₃ l₄ := by
      ext e; rw [hE, hwE]
    rw [hCeq, biUnion_leviEdgeLines_eightCycleEdges, isFragC10_iff_of_hasNoTriangles hNT]
    refine ⟨p₁, p₂, p₃, p₄, l₁, l₂, l₃, l₄,
      hp₁₂, hp₁₃, hp₁₄, hp₂₃, hp₂₄, hp₃₄, hl₁₂, hl₁₃, hl₁₄, hl₂₃, hl₂₄, hl₃₄,
      h₁₁, h₂₁, h₂₂, h₃₂, h₃₃, h₄₃, h₄₄, h₁₄, fun l ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
  left_inv S := by
    classical
    exact Subtype.ext (squareEightCycleEdges_spec S.1 S.2).2
  right_inv C := by
    classical
    apply LeviEightCycle.ext
    obtain ⟨u, w, hw, hlen, hE⟩ := (isLeviEightCycleEdges_iff P L).mp C.2
    obtain ⟨p₁, p₂, p₃, p₄, l₁, l₂, l₃, l₄,
      hp₁₂, hp₁₃, hp₁₄, hp₂₃, hp₂₄, hp₃₄, hl₁₂, hl₁₃, hl₁₄, hl₂₃, hl₂₄, hl₃₄,
      h₁₁, h₂₁, h₂₂, h₃₂, h₃₃, h₄₃, h₄₄, h₁₄, hwE⟩ :=
      exists_square_of_leviEightCycleWalk hw hlen
    have hCeq : C.1 = eightCycleEdges p₁ p₂ p₃ p₄ l₁ l₂ l₃ l₄ := by
      ext e; rw [hE, hwE]
    have hSeq : C.1.biUnion leviEdgeLines' = {l₁, l₂, l₃, l₄} := by
      rw [hCeq, biUnion_leviEdgeLines_eightCycleEdges]
    have hmem : ∀ l : L, l ∈ C.1.biUnion leviEdgeLines' ↔
        l = l₁ ∨ l = l₂ ∨ l = l₃ ∨ l = l₄ := by
      intro l; rw [hSeq]; simp only [Finset.mem_insert, Finset.mem_singleton]
    have hdisj₁₃ := disjoint_opposite_of_hasNoTriangles hNT hp₂₃ hl₁₂ hl₁₃ hl₂₃ h₂₁ h₂₂ h₃₂ h₃₃
    have hdisj₂₄ := disjoint_opposite_of_hasNoTriangles hNT hp₃₄ hl₂₃ hl₂₄ hl₃₄ h₃₂ h₃₃ h₄₃ h₄₄
    have hS10 : IsFragC10 P L (C.1.biUnion leviEdgeLines') :=
      isFragC10_iff.mpr ⟨p₁, p₂, p₃, p₄, l₁, l₂, l₃, l₄,
        hp₁₂, hp₁₃, hp₁₄, hp₂₃, hp₂₄, hp₃₄, hl₁₂, hl₁₃, hl₁₄, hl₂₃, hl₂₄, hl₃₄,
        h₁₁, h₂₁, h₂₂, h₃₂, h₃₃, h₄₃, h₄₄, h₁₄, hdisj₁₃, hdisj₂₄, hmem⟩
    exact (squareEightCycleEdges_eq_of_witness hS10 hl₁₂ hl₁₄ hl₂₃ hl₃₄
      h₁₁ h₂₁ h₂₂ h₃₂ h₃₃ h₄₃ h₄₄ h₁₄ hdisj₁₃ hdisj₂₄ hmem).trans hCeq.symm

noncomputable instance instFintypeLeviEightCycle (P L : Type*) [Membership P L]
    [Fintype P] [Fintype L] : Fintype (LeviEightCycle P L) := by
  classical
  refine Fintype.ofInjective (fun C : LeviEightCycle P L ↦
    (⟨C.1, Finset.mem_powerset.mpr fun e he ↦ ?_⟩ :
      (Configuration.leviGraph P L).edgeFinset.powerset)) ?_
  · obtain ⟨_, w, _, _, hE⟩ := (isLeviEightCycleEdges_iff P L).mp C.2
    rw [SimpleGraph.mem_edgeFinset]
    exact w.edges_subset_edgeSet ((hE e).mp he)
  · intro C₁ C₂ h
    exact LeviEightCycle.ext (Subtype.mk.inj h)

/-- Finset of all unordered `8`-cycles in `Configuration.leviGraph P L`. -/
noncomputable def leviEightCycleFinset (P L : Type*) [Membership P L]
    [Fintype P] [Fintype L] : Finset (LeviEightCycle P L) :=
  Finset.univ

/-- Definitional unfolding of `leviEightCycleFinset`. -/
lemma leviEightCycleFinset_def (P L : Type*) [Membership P L]
    [Fintype P] [Fintype L] :
    leviEightCycleFinset P L = Finset.univ := by rfl

/-- Every unordered `8`-cycle belongs to `leviEightCycleFinset P L`. -/
@[simp] lemma mem_leviEightCycleFinset (P L : Type*) [Membership P L]
    [Fintype P] [Fintype L] (C : LeviEightCycle P L) : C ∈ leviEightCycleFinset P L :=
  Finset.mem_univ C

/-- In any finite triangle-free partial linear configuration, the number of `8`-cycles in
`Configuration.leviGraph P L` equals `fragCountC10 P L`. -/
theorem card_leviEightCycleFinset (P L : Type*) [Membership P L] [Fintype P] [Fintype L]
    [Configuration.PartialLinear P L] (hNT : Configuration.HasNoTriangles P L) :
    (leviEightCycleFinset P L).card = fragCountC10 P L := by
  classical
  rw [leviEightCycleFinset_def, Finset.card_univ,
    ← Fintype.card_congr (fragC10EquivLeviEightCycle P L hNT), fragCountC10_def]
  have hfilt : @Finset.filter (Finset L) (IsFragC10 P L) (Classical.decPred _)
      (Finset.univ.powersetCard 4) =
      @Finset.filter (Finset L) (IsFragC10 P L) (Classical.decPred _) Finset.univ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_univ,
      Finset.subset_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.card_eq, h⟩⟩
  rw [hfilt]
  exact Fintype.card_subtype (IsFragC10 P L)

/-- For any configuration `(P, L)`, the Levi incidence graph has extended girth at least `10` if
and only if `(P, L)` is partial linear, has no triangles, and avoids the square fragment `C₁₀`. -/
theorem ten_le_egirth_leviGraph_iff (P L : Type*) [Membership P L] :
    10 ≤ (Configuration.leviGraph P L).egirth ↔
      Configuration.PartialLinear P L ∧
        Configuration.HasNoTriangles P L ∧
        ∀ S : Finset L, ¬ IsFragC10 P L S := by
  constructor
  · intro hg
    obtain ⟨hPL, hNT⟩ := (eight_le_egirth_leviGraph_iff P L).mp (le_trans (by decide) hg)
    refine ⟨hPL, hNT, fun S hS ↦ ?_⟩
    obtain ⟨u, w, hw, hlen, _⟩ :=
      (isLeviEightCycleEdges_iff P L).mp (fragC10EquivLeviEightCycle P L hNT ⟨S, hS⟩).2
    have hle := hg.trans hw.egirth_le_length
    rw [hlen] at hle
    change ((10 : ℕ) : ℕ∞) ≤ (8 : ℕ) at hle
    exact absurd (Nat.cast_le.mp hle) (by decide)
  · rintro ⟨hPL, hNT, hnoC10⟩
    classical
    rw [SimpleGraph.le_egirth]
    intro u w hw
    have h8 : ((8 : ℕ) : ℕ∞) ≤ (w.length : ℕ∞) :=
      SimpleGraph.le_egirth.mp
        ((eight_le_egirth_leviGraph_iff P L).mpr ⟨hPL, hNT⟩) u w hw
    have h8' : 8 ≤ w.length := Nat.cast_le.mp h8
    obtain ⟨m, hm⟩ := Configuration.even_length_walk_leviGraph_self w
    have hne8 : w.length ≠ 8 := by
      intro hlen
      let C : LeviEightCycle P L :=
        ⟨w.edges.toFinset, (isLeviEightCycleEdges_iff P L).mpr
          ⟨u, w, hw, hlen, fun _ ↦ List.mem_toFinset⟩⟩
      exact hnoC10 _ ((fragC10EquivLeviEightCycle P L hNT).symm C).2
    change ((10 : ℕ) : ℕ∞) ≤ (w.length : ℕ∞)
    exact Nat.cast_le.mpr (by omega)

/-- Any finite configuration whose Levi graph has extended girth at least `10` avoids all
triangles (`triangleCount P L = 0`) and all `4`-block squares (`fragCountC10 P L = 0`). -/
theorem triangleCount_and_fragCountC10_eq_zero_of_ten_le_egirth (P L : Type*) [Membership P L]
    [Fintype P] [Fintype L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    (hg : 10 ≤ (Configuration.leviGraph P L).egirth) :
    Configuration.PartialLinear P L ∧ triangleCount P L = 0 ∧ fragCountC10 P L = 0 := by
  classical
  obtain ⟨hPL, hNT, hnoC10⟩ := (ten_le_egirth_leviGraph_iff P L).mp hg
  refine ⟨hPL, triangleCount_eq_zero_iff_hasNoTriangles.mpr hNT, ?_⟩
  rw [fragCountC10_def]
  have hconv : @Finset.filter (Finset L) (IsFragC10 P L) (Classical.decPred _)
      (Finset.univ.powersetCard 4) =
      (Finset.univ.powersetCard 4).filter (IsFragC10 P L) :=
    Finset.filter_congr_decidable _ _ _
  rw [hconv, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S _
  exact hnoC10 S

/-- Concrete attainment witness on the Cremona–Richmond configuration `15_3`
(`(Configuration.SymplecticTwoPoint, Configuration.SymplecticTwoLine)`): it is partial linear and
triangle-free (`8 ≤ egirth`), and contains `4`-block square fragments `C₁₀` as well as `8`-cycles
in its Levi graph. -/
theorem symplecticTwo_exists_fragC10 :
    Configuration.PartialLinear
      Configuration.SymplecticTwoPoint Configuration.SymplecticTwoLine ∧
    Configuration.HasNoTriangles
      Configuration.SymplecticTwoPoint Configuration.SymplecticTwoLine ∧
    8 ≤ (Configuration.leviGraph
      Configuration.SymplecticTwoPoint Configuration.SymplecticTwoLine).egirth ∧
    (∃ S : Finset Configuration.SymplecticTwoLine,
      IsFragC10 Configuration.SymplecticTwoPoint Configuration.SymplecticTwoLine S) ∧
    Nonempty (LeviEightCycle
      Configuration.SymplecticTwoPoint Configuration.SymplecticTwoLine) := by
  have hPL : Configuration.PartialLinear
      Configuration.SymplecticTwoPoint Configuration.SymplecticTwoLine := inferInstance
  have hNT : Configuration.HasNoTriangles
      Configuration.SymplecticTwoPoint Configuration.SymplecticTwoLine :=
    Configuration.IsGeneralizedQuadrangle.hasNoTriangles
  have hg8 : 8 ≤ (Configuration.leviGraph
      Configuration.SymplecticTwoPoint Configuration.SymplecticTwoLine).egirth :=
    (eight_le_egirth_leviGraph_iff _ _).mpr ⟨hPL, hNT⟩
  have hapt := Configuration.IsGeneralizedQuadrangle.existsApartmentContaining
    (P := Configuration.SymplecticTwoPoint) (L := Configuration.SymplecticTwoLine)
    (Sum.inl 0) (Sum.inl 0)
  obtain ⟨p₁, p₂, p₃, p₄, l₁, l₂, l₃, l₄,
    hp₁₂, hp₁₃, hp₁₄, hp₂₃, hp₂₄, hp₃₄, hl₁₂, hl₁₃, hl₁₄, hl₂₃, hl₂₄, hl₃₄,
    h₁₁, h₂₁, h₂₂, h₃₂, h₃₃, h₄₃, h₄₄, h₁₄, _, _⟩ := hapt
  have hC10 : IsFragC10 Configuration.SymplecticTwoPoint Configuration.SymplecticTwoLine
      {l₁, l₂, l₃, l₄} := by
    rw [isFragC10_iff_of_hasNoTriangles hNT]
    refine ⟨p₁, p₂, p₃, p₄, l₁, l₂, l₃, l₄,
      hp₁₂, hp₁₃, hp₁₄, hp₂₃, hp₂₄, hp₃₄, hl₁₂, hl₁₃, hl₁₄, hl₂₃, hl₂₄, hl₃₄,
      h₁₁, h₂₁, h₂₂, h₃₂, h₃₃, h₄₃, h₄₄, h₁₄, fun l ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨hPL, hNT, hg8, ⟨{l₁, l₂, l₃, l₄}, hC10⟩,
    ⟨fragC10EquivLeviEightCycle _ _ hNT ⟨{l₁, l₂, l₃, l₄}, hC10⟩⟩⟩

end FourBlockFragments

end Papers.arxiv_2108_06795

end
