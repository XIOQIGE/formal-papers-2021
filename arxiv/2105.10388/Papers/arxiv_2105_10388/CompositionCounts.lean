module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Domagalski, Jinting Liang, Quinn
   Minnich, Bruce E. Sagan, Jamie Schmidt, Alexander Sietsema, "Pinnacle set properties",
   arXiv:2105.10388, https://arxiv.org/abs/2105.10388, DOI:
   https://doi.org/10.1016/j.disc.2022.112882. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10388.AdmissibleOrderings
public import Papers.arxiv_2105_10388.DaleCompositions
public import Papers.arxiv_2105_10388.FixedPinnacleCount

import Papers.arxiv_2105_10388.AdmissibleCount
import Papers.arxiv_2105_10388.BallotNumbers

/-!
# Weak Composition Summation Formulas for Pinnacle Counts and Admissible Orderings

Weak-composition summation formulas under standard Lean axioms for `pinnaclePermCount S n`
(`p_S(n)`) over `daleWeakCompositions S.card` (`C(d)`) and for `(admissibleOrderings S).card`
(`#\mathcal{O}(S)`) over `daleOrderCompositions S.card` (`C'(d)`), grouping the dale-subset sums by
their `2 ^ compOnes α` fibers, together with joint intended-domain non-vacuity benchmarks on
3-pinnacle sets at `n = 7` and `n = 9`.

## Main declarations

- `Papers.arxiv_2105_10388.pinnaclePermCount_eq_comp_sum_int`,
  `Papers.arxiv_2105_10388.pinnaclePermCount_eq_comp_sum`: signed weak-composition formula for
  `p_S(n)` over `C(d)` in `ℤ` and `ℚ`.
- `Papers.arxiv_2105_10388.compAdmIndicator`,
  `Papers.arxiv_2105_10388.compAdmIndicator_eq_one_iff`,
  `Papers.arxiv_2105_10388.compAdmIndicator_eq_zero_iff`,
  `Papers.arxiv_2105_10388.compAdmIndicator_eq_one_iff_of_le`,
  `Papers.arxiv_2105_10388.daleAdmIndicator_union_eq_compAdmIndicator_prependTwo`: composition
  admissibility indicator `δ_α` and exact agreement with `δ_{B ∪ {1_l, 1_r}}` along `2 ⊕ α`.
- `Papers.arxiv_2105_10388.card_admissibleOrderings_eq_comp_sum_int`,
  `Papers.arxiv_2105_10388.card_admissibleOrderings_eq_comp_sum`,
  `Papers.arxiv_2105_10388.card_admissibleOrderings_eq_comp_sum_shifted_int`,
  `Papers.arxiv_2105_10388.card_admissibleOrderings_eq_comp_sum_shifted`: weak-composition
  formulas for `#\mathcal{O}(S)` over `C'(d)` in `ℤ` and `ℕ` under both
  `compRank (prependTwo α) (S.card + 1 - i)` and `compRank α (S.card - 1 - i) + 1`.
- `Papers.arxiv_2105_10388.pinnaclePermCount_benchmark_357`,
  `Papers.arxiv_2105_10388.pinnaclePermCount_benchmark_479`,
  `Papers.arxiv_2105_10388.joint_domain_benchmark_three_pinnacles`: joint non-vacuity benchmarks
  on `S = {3, 5, 7}` (`n = 7`) and `S = {4, 7, 9}` (`n = 9`).
- `Papers.arxiv_2105_10388.pinnaclePermCount_ne_dale_sum_of_not_subset`,
  `Papers.arxiv_2105_10388.card_admissibleOrderings_ne_unshifted_comp_sum_35`: boundary and
  rank-indexing counterexample witnesses.

## Source correspondence

Source file: `main.tex` (Section 4, ``):
- `` (lines 1341–1347): `pinnaclePermCount_eq_comp_sum_int`,
  `pinnaclePermCount_eq_comp_sum`.
- Composition admissibility indicator `\delta_\alpha` (lines 1495–1501): `compAdmIndicator`,
  `daleAdmIndicator_union_eq_compAdmIndicator_prependTwo`.
- Composition count of `#\mathcal{O}(S)` over `C'(d)` (Corollary 4.13, lines 1507–1515):
  `card_admissibleOrderings_eq_comp_sum_int`, `card_admissibleOrderings_eq_comp_sum`,
  `card_admissibleOrderings_eq_comp_sum_shifted_int`,
  `card_admissibleOrderings_eq_comp_sum_shifted`.

## Formalization Notes

1. Section 4 fixes the standing setup that `S` is an admissible pinnacle set for permutations in
   `\mathfrak{S}_n` (`S ∈ admissiblePinnacleSets n`, `main.tex` line 1014); if an admissible `S`
   exceeds `n` (for example `n = 1` and `S = {3}`), `p_{3}(1) = 0` whereas the dale and composition
   summations evaluate to `1 / 2 ≠ 0` (`pinnaclePermCount_ne_dale_sum_of_not_subset`).
2. In Corollary 4.13 (`main.tex` lines 1507–1515), the factor `d + 1 - i - r_{d - 1 - i}` inherits
   the dale-subset rank `r_j ∈ {2, …, d}` of `B ⊆ D'` from `` (lines 1470–1476); when
   `α = [α_1, …, α_{d-1}] ∈ C'(d)` is indexed from `1` to `d - 1` (lines 1492–1493), this dale
   rank equals `r_{d + 1 - i}(2 ⊕ α) = r_{d - 1 - i}(α) + 1`, whereas using the unshifted
   composition rank `r_{d - 1 - i}(α)` at `S = {3, 5}` yields `4 ≠ 2 = #\mathcal{O}(\{3, 5\})`
   (`card_admissibleOrderings_ne_unshifted_comp_sum_35`).
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2105_10388

/-! ### Weak-composition formula for `p_S(n)` -/

section FixedPinnacleCompositionSum

/-- Integer weak-composition summation formula for `pinnaclePermCount S n`: for `1 ≤ n` and
`S ∈ admissiblePinnacleSets n`, `p_S(n)` equals `2 ^ (n - 2d - 1)` (`d = S.card`) times the signed
`2 ^ compOnes α`-weighted sum over `α ∈ daleWeakCompositions d`. -/
theorem pinnaclePermCount_eq_comp_sum_int {n : ℕ} {S : Finset ℕ}
    (hn : 1 ≤ n) (hS : S ∈ admissiblePinnacleSets n) :
    (pinnaclePermCount S n : ℤ) =
      (2 : ℤ) ^ (n - 2 * S.card - 1) *
        ∑ α ∈ daleWeakCompositions S.card,
          (-1 : ℤ) ^ (∑ j, α j) * (2 : ℤ) ^ compOnes α *
            ((S.card - ∑ j, α j).factorial : ℤ) *
            (∏ i ∈ Finset.range (∑ j, α j),
              ((S.card : ℤ) + 1 - (i : ℤ) - (compRank α ((∑ j, α j) - i) : ℤ))) *
            (∏ i ∈ Finset.range (S.card + 1),
              ((S.card : ℤ) + 1 - (i : ℤ) - (compCountGe α (i + 1) : ℤ)) ^
                pinnacleGap S n i) := by
  rw [pinnaclePermCount_eq_dale_sum_int hn hS]
  congr 1
  let g : (Fin S.card → ℕ) → ℤ := fun α ↦
    (-1 : ℤ) ^ (∑ j, α j) * ((S.card - ∑ j, α j).factorial : ℤ) *
      (∏ i ∈ Finset.range (∑ j, α j),
        ((S.card : ℤ) + 1 - (i : ℤ) - (compRank α ((∑ j, α j) - i) : ℤ))) *
      (∏ i ∈ Finset.range (S.card + 1),
        ((S.card : ℤ) + 1 - (i : ℤ) - (compCountGe α (i + 1) : ℤ)) ^ pinnacleGap S n i)
  have hdom :
      Finset.univ.filter (fun B : Finset (DaleElem S.card) ↦ B.card ≤ S.card) =
        (Finset.univ : Finset (DaleElem S.card)).powerset.filter (fun B ↦ B.card ≤ S.card) := by
    ext B; simp
  have hterm : ∀ B : Finset (DaleElem S.card),
      (-1 : ℤ) ^ B.card * ((S.card - B.card).factorial : ℤ) *
        (∏ i ∈ Finset.range B.card,
          ((S.card : ℤ) + 1 - (i : ℤ) - (daleSubRank B (B.card - i) : ℤ))) *
        (∏ i ∈ Finset.range (S.card + 1),
          ((S.card : ℤ) + 1 - (i : ℤ) - (daleCountGe B (i + 1) : ℤ)) ^
            pinnacleGap S n i) = g (daleToComp B) := fun B ↦ by
    simp only [g, sum_daleToComp, compRank_daleToComp, compCountGe_daleToComp]
  rw [hdom, Finset.sum_congr rfl (fun B _ ↦ hterm B), sum_daleWeakCompositions_fiber g]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]; dsimp only [g]; ring

/-- Rational weak-composition summation formula for `pinnaclePermCount S n`: for `1 ≤ n` and
`S ∈ admissiblePinnacleSets n`, `p_S(n)` in `ℚ` equals `2 ^ (n - 2|S| - 1)` (with signed `ℤ`
exponent) times the weak-composition sum over `α ∈ daleWeakCompositions S.card`. -/
theorem pinnaclePermCount_eq_comp_sum {n : ℕ} {S : Finset ℕ}
    (hn : 1 ≤ n) (hS : S ∈ admissiblePinnacleSets n) :
    (pinnaclePermCount S n : ℚ) =
      (2 : ℚ) ^ ((n : ℤ) - 2 * (S.card : ℤ) - 1) *
        ∑ α ∈ daleWeakCompositions S.card,
          (-1 : ℚ) ^ (∑ j, α j) * (2 : ℚ) ^ compOnes α *
            ((S.card - ∑ j, α j).factorial : ℚ) *
            (∏ i ∈ Finset.range (∑ j, α j),
              ((S.card : ℚ) + 1 - (i : ℚ) - (compRank α ((∑ j, α j) - i) : ℚ))) *
            (∏ i ∈ Finset.range (S.card + 1),
              ((S.card : ℚ) + 1 - (i : ℚ) - (compCountGe α (i + 1) : ℚ)) ^
                pinnacleGap S n i) := by
  have h2d : 2 * S.card + 1 ≤ n :=
    two_mul_card_add_one_le_of_mem_admissiblePinnacleSets hn hS
  have hexp : ((n : ℤ) - 2 * (S.card : ℤ) - 1) = ((n - 2 * S.card - 1 : ℕ) : ℤ) := by omega
  have hint := congrArg (Int.cast : ℤ → ℚ) (pinnaclePermCount_eq_comp_sum_int hn hS)
  rw [hexp, zpow_natCast]
  simpa only [Int.cast_natCast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_sum,
    Int.cast_neg, Int.cast_one, Int.cast_prod, Int.cast_sub, Int.cast_add] using hint

end FixedPinnacleCompositionSum

/-! ### Composition admissibility indicator `δ_α` and counting `#\mathcal{O}(S)` over `C'(d)` -/

section AdmissibleOrderingCompositionSum

/-- The admissibility indicator `δ_α ∈ {0, 1}` of a weak composition `α : Fin k → ℕ` with respect
to `S : Finset ℕ`, equal to `1` if `j ≤ ∑_{i < compRank α j} pinnacleGap S (S.sup id) i` holds for
all `1 ≤ j ≤ ∑ m, α m`, and `0` otherwise. -/
def compAdmIndicator (S : Finset ℕ) {k : ℕ} (α : Fin k → ℕ) : ℕ :=
  if ∀ j : ℕ, 1 ≤ j → j ≤ ∑ m, α m →
      j ≤ ∑ i ∈ Finset.range (compRank α j), pinnacleGap S (S.sup id) i
  then 1 else 0

/-- Unfolding identity for `compAdmIndicator`. -/
theorem compAdmIndicator_def (S : Finset ℕ) {k : ℕ} (α : Fin k → ℕ) :
    compAdmIndicator S α =
      if ∀ j : ℕ, 1 ≤ j → j ≤ ∑ m, α m →
          j ≤ ∑ i ∈ Finset.range (compRank α j), pinnacleGap S (S.sup id) i
      then 1 else 0 := rfl

/-- Characterization of when `compAdmIndicator S α = 1`. -/
@[simp, grind =] theorem compAdmIndicator_eq_one_iff (S : Finset ℕ) {k : ℕ} (α : Fin k → ℕ) :
    compAdmIndicator S α = 1 ↔
      ∀ j : ℕ, 1 ≤ j → j ≤ ∑ m, α m →
        j ≤ ∑ i ∈ Finset.range (compRank α j), pinnacleGap S (S.sup id) i := by
  rw [compAdmIndicator_def]
  simp only [ite_eq_left_iff, zero_ne_one, imp_false, Decidable.not_not]

/-- Characterization of when `compAdmIndicator S α = 0`. -/
@[simp, grind =] theorem compAdmIndicator_eq_zero_iff (S : Finset ℕ) {k : ℕ} (α : Fin k → ℕ) :
    compAdmIndicator S α = 0 ↔
      ¬ ∀ j : ℕ, 1 ≤ j → j ≤ ∑ m, α m →
        j ≤ ∑ i ∈ Finset.range (compRank α j), pinnacleGap S (S.sup id) i := by
  rw [compAdmIndicator_def]
  simp only [ite_eq_right_iff, one_ne_zero, imp_false]

/-- Whenever `k ≤ S.card`, `compAdmIndicator S α = 1` may be evaluated with any ambient size `n : ℕ`
in place of `S.sup id`. -/
theorem compAdmIndicator_eq_one_iff_of_le {S : Finset ℕ} {k : ℕ} (hk : k ≤ S.card)
    (α : Fin k → ℕ) (n : ℕ) :
    compAdmIndicator S α = 1 ↔
      ∀ j : ℕ, 1 ≤ j → j ≤ ∑ m, α m →
        j ≤ ∑ i ∈ Finset.range (compRank α j), pinnacleGap S n i := by
  rw [compAdmIndicator_eq_one_iff]
  refine forall_congr' fun j ↦ imp_congr_right fun hj₁ ↦ imp_congr_right fun hj₂ ↦ ?_
  rw [sum_pinnacleGap_range_eq (S.sup id) n ((compRank_bounds α hj₁ hj₂).2.trans hk)]

/-- For `1 ≤ d` and `B ∈ (daleHigherSet d).powersetCard (d - 1)`, the dale-subset indicator
`daleAdmIndicator S (B ∪ {1_l, 1_r})` coincides with the composition indicator
`compAdmIndicator S (prependTwo (daleHigherToComp B))`. -/
theorem daleAdmIndicator_union_eq_compAdmIndicator_prependTwo (S : Finset ℕ) {d : ℕ} (hd : 1 ≤ d)
    {B : Finset (DaleElem d)} (hB : B ∈ (daleHigherSet d).powersetCard (d - 1)) :
    daleAdmIndicator S (B ∪ {⟨⟨0, hd⟩, .left⟩, ⟨⟨0, hd⟩, .right⟩}) =
      compAdmIndicator S (prependTwo (daleHigherToComp B)) := by
  obtain ⟨hB_sub, hB_card⟩ := Finset.mem_powersetCard.mp hB
  let S₀ : Finset (DaleElem d) := {⟨⟨0, hd⟩, .left⟩, ⟨⟨0, hd⟩, .right⟩}
  have hS₀_card : S₀.card = 2 :=
    Finset.card_pair fun h ↦ absurd (congrArg DaleElem.side h) (by simp)
  have hdisj : Disjoint B S₀ := Finset.disjoint_left.mpr fun x hxB hxS₀ ↦ by
    have hpos := mem_daleHigherSet_iff.mp (hB_sub hxB)
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hxS₀
    rcases hxS₀ with rfl | rfl <;> exact Nat.lt_irrefl 0 hpos
  have hunion_card : (B ∪ S₀).card = ∑ m, prependTwo (daleHigherToComp B) m := by
    rw [Finset.card_union_of_disjoint hdisj, sum_prependTwo, sum_daleHigherToComp_of_subset hB_sub,
      hB_card, hS₀_card, add_comm]
  have hiff :
      (∀ j : ℕ, 1 ≤ j → j ≤ (B ∪ S₀).card →
        j ≤ ∑ i ∈ Finset.range (daleSubRank (B ∪ S₀) j), pinnacleGap S (S.sup id) i) ↔
      (∀ j : ℕ, 1 ≤ j → j ≤ ∑ m, prependTwo (daleHigherToComp B) m →
        j ≤ ∑ i ∈ Finset.range (compRank (prependTwo (daleHigherToComp B)) j),
          pinnacleGap S (S.sup id) i) := by
    rw [hunion_card]
    refine forall_congr' fun j ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
    rw [daleSubRank_union_eq_compRank_prependTwo hd B j]
  by_cases h1 : compAdmIndicator S (prependTwo (daleHigherToComp B)) = 1
  · rw [h1, daleAdmIndicator_eq_one_iff]
    exact hiff.mpr ((compAdmIndicator_eq_one_iff _ _).mp h1)
  · have hnot : ¬ ∀ j : ℕ, 1 ≤ j → j ≤ ∑ m, prependTwo (daleHigherToComp B) m →
        j ≤ ∑ i ∈ Finset.range (compRank (prependTwo (daleHigherToComp B)) j),
          pinnacleGap S (S.sup id) i := fun hall ↦ h1 ((compAdmIndicator_eq_one_iff _ _).mpr hall)
    rw [(compAdmIndicator_eq_zero_iff _ _).mpr hnot, daleAdmIndicator_eq_zero_iff]
    exact mt hiff.mp hnot

/-- Exact weak-composition formula over `ℤ` for `#\mathcal{O}(S)` on any nonempty admissible
pinnacle set `S`, expressed via `compRank (prependTwo α)`. -/
theorem card_admissibleOrderings_eq_comp_sum_int {S : Finset ℕ}
    (hd : 1 ≤ S.card) (hS : IsAdmissiblePinnacleSet S) :
    ((admissibleOrderings S).card : ℤ) =
      ∑ α ∈ daleOrderCompositions S.card,
        (compAdmIndicator S (prependTwo α) : ℤ) * (2 : ℤ) ^ compOnes α *
          ∏ i ∈ Finset.range (S.card - 1),
            ((S.card : ℤ) + 1 - (i : ℤ) -
              (compRank (prependTwo α) (S.card + 1 - i) : ℤ)) := by
  rw [card_admissibleOrderings_int hd hS, ← daleHigherSet_def S.card]
  let g : (Fin (S.card - 1) → ℕ) → ℤ := fun α ↦
    (compAdmIndicator S (prependTwo α) : ℤ) *
      ∏ i ∈ Finset.range (S.card - 1),
        ((S.card : ℤ) + 1 - (i : ℤ) - (compRank (prependTwo α) (S.card + 1 - i) : ℤ))
  have hterm : ∀ B ∈ (daleHigherSet S.card).powersetCard (S.card - 1),
      (daleAdmIndicator S (B ∪ {⟨⟨0, hd⟩, .left⟩, ⟨⟨0, hd⟩, .right⟩}) : ℤ) *
        (∏ i ∈ Finset.range (S.card - 1),
          ((S.card : ℤ) + 1 - (i : ℤ) - (daleSubRank B (S.card - 1 - i) : ℤ))) =
        g (daleHigherToComp B) := fun B hB ↦ by
    rw [daleAdmIndicator_union_eq_compAdmIndicator_prependTwo S hd hB]; dsimp only [g]; congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi_lt : i < S.card - 1 := Finset.mem_range.mp hi
    rw [daleSubRank_eq_compRank_prependTwo_add_two (Finset.mem_powersetCard.mp hB).1 (by omega),
      show S.card - 1 - i + 2 = S.card + 1 - i by omega]
  rw [Finset.sum_congr rfl hterm, sum_daleOrderCompositions_fiber hd g]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]; dsimp only [g]; ring

/-- Exact weak-composition formula over `ℕ` for `#\mathcal{O}(S)` on any nonempty admissible
pinnacle set `S`, expressed via `compRank (prependTwo α)`. -/
theorem card_admissibleOrderings_eq_comp_sum {S : Finset ℕ}
    (hd : 1 ≤ S.card) (hS : IsAdmissiblePinnacleSet S) :
    (admissibleOrderings S).card =
      ∑ α ∈ daleOrderCompositions S.card,
        compAdmIndicator S (prependTwo α) * 2 ^ compOnes α *
          ∏ i ∈ Finset.range (S.card - 1),
            (S.card + 1 - i - compRank (prependTwo α) (S.card + 1 - i)) := by
  rw [card_admissibleOrderings hd hS, ← daleHigherSet_def S.card]
  let g : (Fin (S.card - 1) → ℕ) → ℕ := fun α ↦
    compAdmIndicator S (prependTwo α) *
      ∏ i ∈ Finset.range (S.card - 1),
        (S.card + 1 - i - compRank (prependTwo α) (S.card + 1 - i))
  have hterm : ∀ B ∈ (daleHigherSet S.card).powersetCard (S.card - 1),
      daleAdmIndicator S (B ∪ {⟨⟨0, hd⟩, .left⟩, ⟨⟨0, hd⟩, .right⟩}) *
        (∏ i ∈ Finset.range (S.card - 1),
          (S.card + 1 - i - daleSubRank B (S.card - 1 - i))) =
        g (daleHigherToComp B) := fun B hB ↦ by
    rw [daleAdmIndicator_union_eq_compAdmIndicator_prependTwo S hd hB]; dsimp only [g]; congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi_lt : i < S.card - 1 := Finset.mem_range.mp hi
    rw [daleSubRank_eq_compRank_prependTwo_add_two (Finset.mem_powersetCard.mp hB).1 (by omega),
      show S.card - 1 - i + 2 = S.card + 1 - i by omega]
  rw [Finset.sum_congr rfl hterm, sum_daleOrderCompositions_fiber hd g]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [smul_eq_mul]; dsimp only [g]; ring

/-- Companion weak-composition formula over `ℤ` for `#\mathcal{O}(S)` on any nonempty admissible
pinnacle set `S`, expressed via the shifted higher-composition rank `compRank α (S.card - 1 - i) +
1`. -/
theorem card_admissibleOrderings_eq_comp_sum_shifted_int {S : Finset ℕ}
    (hd : 1 ≤ S.card) (hS : IsAdmissiblePinnacleSet S) :
    ((admissibleOrderings S).card : ℤ) =
      ∑ α ∈ daleOrderCompositions S.card,
        (compAdmIndicator S (prependTwo α) : ℤ) * (2 : ℤ) ^ compOnes α *
          ∏ i ∈ Finset.range (S.card - 1),
            ((S.card : ℤ) + 1 - (i : ℤ) -
              ((compRank α (S.card - 1 - i) + 1 : ℕ) : ℤ)) := by
  rw [card_admissibleOrderings_eq_comp_sum_int hd hS]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hsum : ∑ m, α m = S.card - 1 := (mem_daleOrderCompositions_iff.mp hα).2
  congr 1; refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hi_lt : i < S.card - 1 := Finset.mem_range.mp hi
  rw [show S.card + 1 - i = (S.card - 1 - i) + 2 by omega,
    compRank_prependTwo_add_two_of_le α (by omega) (by omega)]

/-- Companion weak-composition formula over `ℕ` for `#\mathcal{O}(S)` on any nonempty admissible
pinnacle set `S`, expressed via the shifted higher-composition rank `compRank α (S.card - 1 - i) +
1`. -/
theorem card_admissibleOrderings_eq_comp_sum_shifted {S : Finset ℕ}
    (hd : 1 ≤ S.card) (hS : IsAdmissiblePinnacleSet S) :
    (admissibleOrderings S).card =
      ∑ α ∈ daleOrderCompositions S.card,
        compAdmIndicator S (prependTwo α) * 2 ^ compOnes α *
          ∏ i ∈ Finset.range (S.card - 1),
            (S.card + 1 - i - (compRank α (S.card - 1 - i) + 1)) := by
  rw [card_admissibleOrderings_eq_comp_sum hd hS]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hsum : ∑ m, α m = S.card - 1 := (mem_daleOrderCompositions_iff.mp hα).2
  congr 1; refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hi_lt : i < S.card - 1 := Finset.mem_range.mp hi
  rw [show S.card + 1 - i = (S.card - 1 - i) + 2 by omega,
    compRank_prependTwo_add_two_of_le α (by omega) (by omega)]

end AdmissibleOrderingCompositionSum

/-! ### Joint intended-domain non-vacuity benchmarks -/

section JointDomainBenchmarks

private def compRankCompute {k : ℕ} (α : Fin k → ℕ) (j : ℕ) : ℕ :=
  if 1 ≤ j ∧ j ≤ ∑ i, α i then
    #{m : Fin k | ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < m.val), α i < j}
  else 0

private lemma compRank_eq_compRankCompute {k : ℕ} (α : Fin k → ℕ) (j : ℕ) :
    compRank α j = compRankCompute α j := by
  by_cases hj : 1 ≤ j ∧ j ≤ ∑ i, α i
  · obtain ⟨hj₁, hj₂⟩ := hj
    simp only [compRankCompute, hj₁, hj₂, and_self, ↓reduceIte]
    set r := compRank α j
    have hr_le : r ≤ k := (compRank_bounds α hj₁ hj₂).2
    have hfilt :
        Finset.univ.filter
            (fun m : Fin k ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < m.val), α i < j) =
          Finset.univ.filter (fun m : Fin k ↦ m.val < r) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← not_le, ← not_le, compRank_le_iff α hj₁ hj₂ m.val]
    have himg :
        (Finset.univ.filter (fun m : Fin k ↦ m.val < r)).image Fin.val = Finset.range r := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      exact ⟨fun ⟨m, hm, hx⟩ ↦ hx ▸ hm, fun hx ↦ ⟨⟨x, lt_of_lt_of_le hx hr_le⟩, hx, rfl⟩⟩
    rw [hfilt, ← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
  · simp [compRank_def, compRankCompute, hj]

private def tripleGapVal (a b c n i : ℕ) : ℕ :=
  match i with
  | 0 => a - 1
  | 1 => b - a - 1
  | 2 => c - b - 1
  | _ => n - c

private def compSumTripleVal (a b c n : ℕ) : ℤ :=
  (2 : ℤ) ^ (n - 2 * 3 - 1) *
    ∑ α ∈ daleWeakCompositions 3,
      (-1 : ℤ) ^ (∑ j, α j) * (2 : ℤ) ^ compOnes α * ((3 - ∑ j, α j).factorial : ℤ) *
        (∏ i ∈ Finset.range (∑ j, α j),
          (4 - (i : ℤ) - (compRankCompute α ((∑ j, α j) - i) : ℤ))) *
        (∏ i ∈ Finset.range 4,
          (4 - (i : ℤ) - (compCountGe α (i + 1) : ℤ)) ^ tripleGapVal a b c n i)

private lemma pinnacleGap_triple {a b c n : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hcn : c ≤ n) :
    ({a, b, c} : Finset ℕ).card = 3 ∧
      ∀ i ∈ Finset.range 4, pinnacleGap {a, b, c} n i = tripleGapVal a b c n i := by
  have hab_not : a ∉ ({b, c} : Finset ℕ) := by simp; omega
  have hcard : ({a, b, c} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem hab_not, Finset.card_pair hbc.ne]
  have hord := Finset.orderEmbOfFin_unique hcard (f := ![a, b, c])
    (fun i ↦ by fin_cases i <;> simp)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega)
  have hbnd : ∀ k : Fin 3, pinnacleBoundary {a, b, c} n (k.val + 1) = ![a, b, c] k := fun k ↦ by
    have hlt : k.val + 1 - 1 < ({a, b, c} : Finset ℕ).card := by rw [hcard]; simp
    rw [pinnacleBoundary_of_lt {a, b, c} n (Nat.succ_pos k.val) hlt]
    have heq : ({a, b, c} : Finset ℕ).orderEmbOfFin rfl ⟨k.val + 1 - 1, hlt⟩ =
        ({a, b, c} : Finset ℕ).orderEmbOfFin hcard k :=
      Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr (by simp)
    rw [heq, ← congrFun hord k]
  have hb0 : pinnacleBoundary {a, b, c} n 0 = 0 := pinnacleBoundary_zero _ _
  have hb1 : pinnacleBoundary {a, b, c} n 1 = a := by simpa using hbnd 0
  have hb2 : pinnacleBoundary {a, b, c} n 2 = b := by simpa using hbnd 1
  have hb3 : pinnacleBoundary {a, b, c} n 3 = c := by simpa using hbnd 2
  have hb4 : pinnacleBoundary {a, b, c} n 4 = n + 1 := by
    simpa [hcard] using pinnacleBoundary_card_add_one ({a, b, c} : Finset ℕ) n
  refine ⟨hcard, fun i hi ↦ ?_⟩
  have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by have := Finset.mem_range.mp hi; omega
  rcases hi_cases with rfl | rfl | rfl | rfl <;>
    simp only [pinnacleGap_def, tripleGapVal, hb0, hb1, hb2, hb3, hb4] <;> omega

private def compSumRaw (d : ℕ) (g : ℕ → ℕ) : ℤ :=
  ∑ α ∈ daleWeakCompositions d,
    (-1 : ℤ) ^ (∑ j, α j) * (2 : ℤ) ^ compOnes α * ((d - ∑ j, α j).factorial : ℤ) *
      (∏ i ∈ Finset.range (∑ j, α j),
        ((d : ℤ) + 1 - (i : ℤ) - (compRank α ((∑ j, α j) - i) : ℤ))) *
      (∏ i ∈ Finset.range (d + 1),
        ((d : ℤ) + 1 - (i : ℤ) - (compCountGe α (i + 1) : ℤ)) ^ g i)

private lemma compSum_triple_eq {a b c n : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hcn : c ≤ n) (hS : ({a, b, c} : Finset ℕ) ∈ admissiblePinnacleSets n) :
    (pinnaclePermCount {a, b, c} n : ℤ) = compSumTripleVal a b c n := by
  obtain ⟨hcard, hgap⟩ := pinnacleGap_triple ha hab hbc hcn
  have h : (pinnaclePermCount {a, b, c} n : ℤ) =
      (2 : ℤ) ^ (n - 2 * ({a, b, c} : Finset ℕ).card - 1) *
        compSumRaw ({a, b, c} : Finset ℕ).card (pinnacleGap {a, b, c} n) :=
    pinnaclePermCount_eq_comp_sum_int (by omega) hS
  rw [hcard] at h
  rw [h, compSumRaw, compSumTripleVal]; congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  congr 1
  · congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [compRank_eq_compRankCompute]; norm_num
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [hgap i hi]; norm_num

/-- Evaluating the weak-composition summation over the `19`-element set `daleWeakCompositions 3`
certifies `pinnaclePermCount {3, 5, 7} 7 = 8`. -/
theorem pinnaclePermCount_benchmark_357 : pinnaclePermCount {3, 5, 7} 7 = 8 := by
  have hS : ({3, 5, 7} : Finset ℕ) ∈ admissiblePinnacleSets 7 :=
    (mem_admissiblePinnacleSets_iff_admissible (by decide)).mpr ⟨by decide, by decide⟩
  have h := compSum_triple_eq (by decide) (by decide) (by decide) (by decide) hS
  exact Nat.cast_inj.mp (h.trans (by decide : compSumTripleVal 3 5 7 7 = 8))

/-- Evaluating the weak-composition summation over `daleWeakCompositions 3` with active `2 ^ 2`
prefactor certifies `pinnaclePermCount {4, 7, 9} 9 = 4128`. -/
theorem pinnaclePermCount_benchmark_479 : pinnaclePermCount {4, 7, 9} 9 = 4128 := by
  have hS : ({4, 7, 9} : Finset ℕ) ∈ admissiblePinnacleSets 9 :=
    (mem_admissiblePinnacleSets_iff_admissible (by decide)).mpr ⟨by decide, by decide⟩
  have h := compSum_triple_eq (by decide) (by decide) (by decide) (by decide) hS
  exact Nat.cast_inj.mp (h.trans (by decide : compSumTripleVal 4 7 9 9 = 4128))

/-- Joint intended-domain non-vacuity witness on non-degenerate 3-pinnacle sets `S = {3, 5, 7}` at
`n = 7` and `S = {4, 7, 9}` at `n = 9`, simultaneously certifying hypothesis satisfaction and
positive concrete counts across the pinnacle enumeration formulas. -/
theorem joint_domain_benchmark_three_pinnacles :
    ({3, 5, 7} : Finset ℕ) ∈ admissiblePinnacleSets 7 ∧ 1 ≤ ({3, 5, 7} : Finset ℕ).card ∧
      IsAdmissiblePinnacleSet {3, 5, 7} ∧ pinnaclePermCount {3, 5, 7} 7 = 8 ∧
      (admissibleOrderings {3, 5, 7}).card = 4 ∧
      ({4, 7, 9} : Finset ℕ) ∈ admissiblePinnacleSets 9 ∧ 1 ≤ ({4, 7, 9} : Finset ℕ).card ∧
      IsAdmissiblePinnacleSet {4, 7, 9} ∧ pinnaclePermCount {4, 7, 9} 9 = 4128 ∧
      (admissiblePinnacleSets 9).card = 70 ∧ pinnacleMaxCardCount 9 3 = 14 := by
  have hS7 : ({3, 5, 7} : Finset ℕ) ∈ admissiblePinnacleSets 7 :=
    (mem_admissiblePinnacleSets_iff_admissible (by decide)).mpr ⟨by decide, by decide⟩
  have hS9 : ({4, 7, 9} : Finset ℕ) ∈ admissiblePinnacleSets 9 :=
    (mem_admissiblePinnacleSets_iff_admissible (by decide)).mpr ⟨by decide, by decide⟩
  refine ⟨hS7, by decide, by decide, pinnaclePermCount_benchmark_357,
    card_admissibleOrderings_357.2.2.2, hS9, by decide, by decide, pinnaclePermCount_benchmark_479,
    ?_, ballotToPinnacleMaxCardEquiv_benchmark_nine_three.2⟩
  rw [card_admissiblePinnacleSets]; decide

/-- Necessity of `S ∈ admissiblePinnacleSets n`: for `n = 1` and `S = {3}`, `1 ≤ n` and
`IsAdmissiblePinnacleSet {3}` hold while `p_{3}(1) = 0`, yet the composition summation over
`daleWeakCompositions 1` evaluates to `1 / 2 ≠ 0` in `ℚ`. -/
theorem pinnaclePermCount_ne_dale_sum_of_not_subset :
    1 ≤ (1 : ℕ) ∧ IsAdmissiblePinnacleSet {3} ∧ ({3} : Finset ℕ) ∉ admissiblePinnacleSets 1 ∧
      (pinnaclePermCount {3} 1 : ℚ) ≠
        (2 : ℚ) ^ ((1 : ℤ) - 2 * (({3} : Finset ℕ).card : ℤ) - 1) *
          ∑ α ∈ daleWeakCompositions ({3} : Finset ℕ).card,
            (-1 : ℚ) ^ (∑ j, α j) * (2 : ℚ) ^ compOnes α *
              ((({3} : Finset ℕ).card - ∑ j, α j).factorial : ℚ) *
              (∏ i ∈ Finset.range (∑ j, α j),
                ((({3} : Finset ℕ).card : ℚ) + 1 - (i : ℚ) -
                  (compRank α ((∑ j, α j) - i) : ℚ))) *
              (∏ i ∈ Finset.range (({3} : Finset ℕ).card + 1),
                ((({3} : Finset ℕ).card : ℚ) + 1 - (i : ℚ) -
                  (compCountGe α (i + 1) : ℚ)) ^ pinnacleGap {3} 1 i) := by
  have hp0 : pinnaclePermCount {3} 1 = 0 := by decide
  have hcard : ({3} : Finset ℕ).card = 1 := rfl
  have hemb : ∀ h : 0 < ({3} : Finset ℕ).card, ({3} : Finset ℕ).orderEmbOfFin rfl ⟨0, h⟩ = 3 :=
    fun h ↦ Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem {3} rfl ⟨0, h⟩)
  have hg0 : pinnacleGap {3} 1 0 = 2 := by
    rw [pinnacleGap_def, pinnacleBoundary_zero, pinnacleBoundary_of_lt {3} 1 Nat.one_pos (by simp),
      hemb]
  have hg1 : pinnacleGap {3} 1 1 = 0 := by
    rw [pinnacleGap_def, show (1 + 1 : ℕ) = ({3} : Finset ℕ).card + 1 from rfl,
      pinnacleBoundary_card_add_one, pinnacleBoundary_of_lt {3} 1 Nat.one_pos (by simp), hemb]
  have hC1 : daleWeakCompositions 1 = {![0], ![1]} := by
    ext α; simp only [mem_daleWeakCompositions_iff, Fin.sum_univ_one, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨_, hle⟩ ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · left; ext i; fin_cases i; exact h0
    · right; ext i; fin_cases i; exact h1
  refine ⟨le_rfl, by decide, by decide, ?_⟩
  rw [hp0, hcard, hC1, Finset.sum_pair (fun h ↦ by simpa using congrFun h 0)]
  have hr1 : compRank (![1] : Fin 1 → ℕ) 1 = 1 := by
    have hb := compRank_bounds (![1] : Fin 1 → ℕ) (j := 1) le_rfl (by simp)
    omega
  have ho0 : compOnes (![0] : Fin 1 → ℕ) = 0 := by decide
  have ho1 : compOnes (![1] : Fin 1 → ℕ) = 1 := by decide
  have hc0 : compCountGe (![0] : Fin 1 → ℕ) 1 = 0 := by decide
  have hc02 : compCountGe (![0] : Fin 1 → ℕ) 2 = 0 := by decide
  have hc1 : compCountGe (![1] : Fin 1 → ℕ) 1 = 1 := by decide
  have hc12 : compCountGe (![1] : Fin 1 → ℕ) 2 = 0 := by decide
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Finset.range_zero, Finset.prod_empty,
    Finset.range_one, Finset.prod_singleton, Finset.prod_range_succ, hg0, hg1, hr1, ho0, ho1,
    hc0, hc02, hc1, hc12]
  norm_num

/-- Counterexample showing necessity of shifting the `(d - 1)`-part composition rank by `+ 1`
(equivalently evaluating `compRank (prependTwo α) (S.card + 1 - i)`): at `S = {3, 5}`,
`(admissibleOrderings {3, 5}).card = 2`, whereas substituting the unshifted composition rank
`compRank α (S.card - 1 - i)` into the sum over `daleOrderCompositions 2` yields `4 ≠ 2`. -/
theorem card_admissibleOrderings_ne_unshifted_comp_sum_35 :
    1 ≤ ({3, 5} : Finset ℕ).card ∧ IsAdmissiblePinnacleSet {3, 5} ∧
      (admissibleOrderings {3, 5}).card = 2 ∧
      (admissibleOrderings {3, 5}).card ≠
        ∑ α ∈ daleOrderCompositions ({3, 5} : Finset ℕ).card,
          compAdmIndicator {3, 5} (prependTwo α) * 2 ^ compOnes α *
            ∏ i ∈ Finset.range (({3, 5} : Finset ℕ).card - 1),
              (({3, 5} : Finset ℕ).card + 1 - i -
                compRank α (({3, 5} : Finset ℕ).card - 1 - i)) := by
  have hd : 1 ≤ ({3, 5} : Finset ℕ).card := by decide
  have hS : IsAdmissiblePinnacleSet {3, 5} := by decide
  have hcardS : ({3, 5} : Finset ℕ).card = 2 := by decide
  have hC : daleOrderCompositions 2 = {![1]} := by
    ext α
    simp only [mem_daleOrderCompositions_iff, Finset.mem_singleton]
    refine ⟨fun ⟨_, hsum⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
    ext i; fin_cases i; simpa using hsum
  have hsup : ({3, 5} : Finset ℕ).sup id = 5 := by decide
  have hord := Finset.orderEmbOfFin_unique hcardS (f := ![3, 5])
    (fun i ↦ by fin_cases i <;> simp)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢)
  have hb1 : pinnacleBoundary {3, 5} 5 1 = 3 := by
    have hlt : 0 < ({3, 5} : Finset ℕ).card := by rw [hcardS]; decide
    rw [pinnacleBoundary_of_lt {3, 5} 5 Nat.one_pos hlt]
    have heq : ({3, 5} : Finset ℕ).orderEmbOfFin rfl ⟨0, hlt⟩ =
        ({3, 5} : Finset ℕ).orderEmbOfFin hcardS 0 :=
      Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
    rw [heq, ← congrFun hord 0]; rfl
  have hb2 : pinnacleBoundary {3, 5} 5 2 = 5 := by
    have hlt : 1 < ({3, 5} : Finset ℕ).card := by rw [hcardS]; decide
    rw [pinnacleBoundary_of_lt {3, 5} 5 (by decide) hlt]
    have heq : ({3, 5} : Finset ℕ).orderEmbOfFin rfl ⟨1, hlt⟩ =
        ({3, 5} : Finset ℕ).orderEmbOfFin hcardS 1 :=
      Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
    rw [heq, ← congrFun hord 1]; rfl
  have hg0 : pinnacleGap {3, 5} 5 0 = 2 := by
    rw [pinnacleGap_def, pinnacleBoundary_zero, hb1]
  have hg1 : pinnacleGap {3, 5} 5 1 = 1 := by
    rw [pinnacleGap_def, hb1, hb2]
  have hr1 : compRank (![1] : Fin 1 → ℕ) 1 = 1 := by
    have hb := compRank_bounds (![1] : Fin 1 → ℕ) (j := 1) le_rfl (by simp)
    omega
  have hp_sum : ∑ m, prependTwo (![1] : Fin 1 → ℕ) m = 3 := by
    rw [sum_prependTwo, Fin.sum_univ_one]; rfl
  have hp_r1 : compRank (prependTwo (![1] : Fin 1 → ℕ)) 1 = 1 := by
    rw [compRank_eq_compRankCompute]; decide
  have hp_r2 : compRank (prependTwo (![1] : Fin 1 → ℕ)) 2 = 1 := by
    rw [compRank_eq_compRankCompute]; decide
  have hp_r3 : compRank (prependTwo (![1] : Fin 1 → ℕ)) 3 = 2 := by
    rw [compRank_eq_compRankCompute]; decide
  have hind : compAdmIndicator {3, 5} (prependTwo (![1] : Fin 1 → ℕ)) = 1 := by
    rw [compAdmIndicator_eq_one_iff, hsup, hp_sum]
    intro j hj1 hj3
    have hj_cases : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj_cases with rfl | rfl | rfl
    · simp [hp_r1, hg0]
    · simp [hp_r2, hg0]
    · simp [hp_r3, Finset.sum_range_succ, hg0, hg1]
  have ho : compOnes (![1] : Fin 1 → ℕ) = 1 := by decide
  have hO : (admissibleOrderings {3, 5}).card = 2 := by
    rw [card_admissibleOrderings_eq_comp_sum_shifted hd hS, hcardS, hC, Finset.sum_singleton,
      hind, ho, Finset.range_one, Finset.prod_singleton, hr1]
    rfl
  refine ⟨hd, hS, hO, ?_⟩
  rw [hO, hcardS, hC, Finset.sum_singleton, hind, ho, Finset.range_one, Finset.prod_singleton, hr1]
  decide

end JointDomainBenchmarks

end Papers.arxiv_2105_10388
