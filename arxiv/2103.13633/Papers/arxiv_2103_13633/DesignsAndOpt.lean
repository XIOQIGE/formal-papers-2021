module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziling Heng, Dexiang Li, Jiao Du, Fuling
   Chen, "A family of projective two-weight linear codes", arXiv:2103.13633 (v1),
   https://arxiv.org/abs/2103.13633. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.AssmusMattsonExt
public import PaperLib.InformationTheory.Coding.ResidualGriesmer
public import PaperLib.InformationTheory.Coding.TwoWeightGraph
public import PaperLib.InformationTheory.Cryptography.SecretSharing.AccessStructure
public import Papers.arxiv_2103_13633.Defs

import Mathlib.LinearAlgebra.Projectivization.Cardinality
import PaperLib.InformationTheory.Coding.PlotkinGriesmer
import PaperLib.InformationTheory.Coding.SubspaceComplement
import Papers.arxiv_2103_13633.CharacterSums
import Papers.arxiv_2103_13633.CodeWeights
import Papers.arxiv_2103_13633.WeightDistribution
import Papers.arxiv_2103_13633.DualParameters
import Papers.arxiv_2103_13633.Applications

/-!
# Combinatorial `1`-Designs, Secret-Sharing Access Structures, and Table 1 Optimality

Completes the applications in Section 5 (`main.tex`, line 608) and the distance-optimality /
almost-optimality column of Table 1 (`main.tex:536-552`) for Heng, Li, Du, and Chen
(`arXiv:2103.13633v1`):

1. **Assmus–Mattson `1`-designs from even-characteristic projective two-weight codes (Section 5)**:
   for `ringChar K = 2`, `0 < s`, `Module.finrank K E = 2 * s`, and `c ≠ 0`, `traceCode K E s c`
   has dual minimum distance `3` and nonzero weights `w₁ = q^{2s-2}(q - 1)` and
   `w₂ = q^{2s-2}(q - 1) + q^{s-1}`. Both `(q - 2) * w₁ < (q - 1) * w₁` and
   `(q - 2) * w₂ < (q - 1) * w₁` hold unconditionally, so
   `TauCeti.LinearCode.assmusMattson_isOneDesign_of_subset_pair` yields:
   * `isOneDesign_supportDesign_traceCode_w₂`: `supportDesign (traceCode K E s c) w₂` is a
     `1`-design for every `0 < s` (with `w₂ = q` when `s = 1`);
   * `isOneDesign_supportDesign_traceCode_w₁`: `supportDesign (traceCode K E s c) w₁` is a
     `1`-design for every `1 < s`.
2. **Massey secret-sharing minimal access structures for `s ≥ 3` (Section 5, Yuan–Ding 2006)**:
   for `3 ≤ s`, `traceCode K E s c` is minimal (`IsMinimalCode C 1`) and full-length, so
   `TauCeti.LinearCode.IsMinimalCode.card_minimalDualAccessSets`,
   `TauCeti.LinearCode.IsMinimalCode.card_minimalDualAccessSets_containing_of_not_col_multiple`,
   and
   `TauCeti.LinearCode.IsMinimalCode
     .card_minimalDualAccessSets_containing_subset_of_three_le_dual_minDist`
   determine the exact number `q^{2s - 1}` of minimal access sets of
   `(traceCode K E s c).euclideanDual` as well as the dictator-coalition counts in both the
   non-projective (`d^⊥ = 2`) and projective (`d^⊥ = 3`) regimes.
3. **Table 1 Optimality and Almost-Optimality Bounds (`main.tex:536-552`)**:
   establishes nonexistence of higher-distance codes via the Griesmer bound
   (`CodingTheory.not_hasLinearCodeParams_of_lt_griesmerBound`) and constructive existence via
   Solomon–Stiffler subspace-complement codes (`TauCeti.solomonStifflerMultiset`) and puncturing
   (`CodingTheory.hasLinearCodeParams_puncture_of_lt`) for the distance-optimal entries
   `[5, 4, 2]_2`, `[27, 6, 12]_2`, `[5, 2, 4]_4`, `[9, 2, 8]_8`, the almost-optimal entries
   `[10, 2, 8]_9` (`[10, 2, 9]_9` exists, `[10, 2, 10]_9` does not) and `[30, 4, 18]_3`
   (`[30, 4, 19]_3` exists, `[30, 4, 20]_3` does not), and Row 5 (`[64, 4, 49]_4` does not exist
   for the misprinted length `64`, while `[68, 4, 50]_4` exists for the realized length `68`),
   together with a joint-hypothesis non-vacuity witness for Section 4–5 applications.

## Main declarations

* `Papers.arxiv_2103_13633.isOneDesign_supportDesign_traceCode_w₂`,
  `Papers.arxiv_2103_13633.isOneDesign_supportDesign_traceCode_w₁`.
* `Papers.arxiv_2103_13633.card_minimalDualAccessSets_traceCode`,
  `Papers.arxiv_2103_13633.card_minimalDualAccessSets_containing_traceCode_of_not_col_multiple`,
  `Papers.arxiv_2103_13633.mem_every_minimalDualAccessSet_traceCode_of_col_multiple`,
  `Papers.arxiv_2103_13633.card_minimalDualAccessSets_containing_subset_traceCode`.
* `Papers.arxiv_2103_13633.not_hasLinearCodeParams_table1_row1_succ`,
  `Papers.arxiv_2103_13633.not_hasLinearCodeParams_table1_row2_succ`,
  `Papers.arxiv_2103_13633.not_hasLinearCodeParams_table1_row4_succ`,
  `Papers.arxiv_2103_13633.not_hasLinearCodeParams_table1_row5_printed_succ`,
  `Papers.arxiv_2103_13633.hasLinearCodeParams_table1_row5_50`,
  `Papers.arxiv_2103_13633.not_hasLinearCodeParams_table1_row6_succ`,
  `Papers.arxiv_2103_13633.hasLinearCodeParams_table1_row7_succ`,
  `Papers.arxiv_2103_13633.not_hasLinearCodeParams_table1_row7_succ_succ`,
  `Papers.arxiv_2103_13633.hasLinearCodeParams_table1_row8_succ`,
  `Papers.arxiv_2103_13633.not_hasLinearCodeParams_table1_row8_succ_succ`.
* `Papers.arxiv_2103_13633.exists_witness_applications`.
-/

public section

namespace Papers.arxiv_2103_13633

open Finset Matrix PaperLib.InformationTheory.Cryptography TauCeti TauCeti.LinearCode CodingTheory
open scoped BigOperators

/-! ### 1. Combinatorial `1`-Designs via the Assmus–Mattson Theorem (Section 5) -/

section Designs

private lemma mem_traceCode_weights_charTwo {K E : Type*} [Field K]
    [Fintype K] [DecidableEq K] [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 0 < s) (hchar2 : ringChar K = 2)
    {c : K} (hc : c ≠ 0) [Fintype (DefiningCoord K E s c)]
    {x : DefiningCoord K E s c → K} (hx : x ∈ traceCode K E s c) (hx0 : x ≠ 0) :
    hammingNorm x = Fintype.card K ^ (2 * s - 2) * (Fintype.card K - 1) ∨
      hammingNorm x =
        Fintype.card K ^ (2 * s - 2) * (Fintype.card K - 1) + Fintype.card K ^ (s - 1) := by
  have := Fintype.ofFinite E
  rw [mem_traceCode_iff] at hx
  obtain ⟨b, rfl⟩ := hx
  have hb0 : b ≠ 0 := fun h ↦ hx0 (by simp [h])
  have hwt := hammingNorm_traceCodeMap_of_ne_zero_of_charTwo hm hs hchar2 hc hb0
  split_ifs at hwt
  · exact Or.inl hwt
  · exact Or.inr hwt

private lemma three_le_dual_hammingNorm_of_ne_zero_of_charTwo {K E : Type*} [Field K]
    [Finite K] [DecidableEq K] [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 0 < s) (hchar2 : ringChar K = 2)
    {c : K} (hc : c ≠ 0) [Fintype (DefiningCoord K E s c)]
    {y : DefiningCoord K E s c → K}
    (hy : y ∈ (traceCode K E s c).euclideanDual) (hy0 : y ≠ 0) :
    3 ≤ hammingNorm y := by
  have := Fintype.ofFinite K
  have hd := hammingMinDist_euclideanDual_traceCode_of_ne_zero_of_charTwo hm hs hchar2 hc
  have hle := Set.hammingMinDist_le_hammingNorm
    (traceCode K E s c).euclideanDual.zero_mem hy hy0
  omega

/-- **Section 5 (Assmus–Mattson `1`-design for weight `w₂`)**: for `ringChar K = 2`, `0 < s`,
`Module.finrank K E = 2 * s`, and `c ≠ 0`, the supports of codewords of weight
`w₂ = q^{2s-2}(q - 1) + q^{s-1}` in `traceCode K E s c` form a combinatorial `1`-design on
`n = q^{s-1}(q^s + 1)` points. -/
theorem isOneDesign_supportDesign_traceCode_w₂ {K E : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 0 < s) (hchar2 : ringChar K = 2)
    {c : K} (hc : c ≠ 0)
    [Fintype (DefiningCoord K E s c)] [DecidableEq (DefiningCoord K E s c)] :
    let q := Fintype.card K
    let n := Fintype.card (DefiningCoord K E s c)
    let w₂ := q ^ (2 * s - 2) * (q - 1) + q ^ (s - 1)
    (supportDesign (traceCode K E s c) w₂).IsTDesign 1 n w₂
      ((supportDesign (traceCode K E s c) w₂).card * w₂ / n) := by
  classical
  have := Fintype.ofFinite E
  dsimp only
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  let w₁ := q ^ (2 * s - 2) * (q - 1)
  let w₂ := q ^ (2 * s - 2) * (q - 1) + q ^ (s - 1)
  have hw₁_pos : 0 < w₁ := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  have hw₂_pos : 0 < w₂ := by positivity
  have hn_eq : Fintype.card (DefiningCoord K E s c) = q ^ (s - 1) * (q ^ s + 1) :=
    card_definingCoord_of_ne_zero hm hs hc
  have hwd := weightDistribution_traceCode_of_ne_zero_of_charTwo hm hs hchar2 hc
  dsimp only at hwd
  have hw₂_ne : ((traceCode K E s c : Set (DefiningCoord K E s c →
    K)).weightDistribution w₂) ≠ 0 := by
    rw [hwd.2.2.1]
    have hlt : Fintype.card K ^ (s - 1) < Fintype.card K ^ s :=
      pow_lt_pow_right₀ hq (by omega)
    exact Nat.mul_ne_zero (by positivity) (Nat.sub_ne_zero_of_lt hlt)
  have hw₂_hi : w₂ ≤ Fintype.card (DefiningCoord K E s c) - 1 := by
    rw [hn_eq]
    have hpos_card : 1 ≤ q ^ (s - 1) * (q ^ s + 1) := Nat.one_le_of_lt (by positivity)
    zify [hq.le, hpos_card]
    dsimp only [w₂]
    push_cast [hq.le]
    have h2s2 : (q : ℤ) ^ (2 * s - 2) * ((q : ℤ) - 1) =
        (q : ℤ) ^ (2 * s - 1) - (q : ℤ) ^ (2 * s - 2) := by
      have : (q : ℤ) ^ (2 * s - 2) * (q : ℤ) = (q : ℤ) ^ (2 * s - 1) := by
        rw [← pow_succ]; congr 1; omega
      linarith
    have hqs : (q : ℤ) ^ (s - 1) * ((q : ℤ) ^ s + 1) =
        (q : ℤ) ^ (2 * s - 1) + (q : ℤ) ^ (s - 1) := by
      have : (q : ℤ) ^ (s - 1) * (q : ℤ) ^ s = (q : ℤ) ^ (2 * s - 1) := by
        rw [← pow_add]; congr 1; omega
      linarith
    have hpos2s2 : (1 : ℤ) ≤ (q : ℤ) ^ (2 * s - 2) := one_le_pow₀ (by omega)
    linarith
  have hd_le : ∀ x ∈ traceCode K E s c, x ≠ 0 → w₁ ≤ hammingNorm x := by
    intro x hx hx0
    rcases mem_traceCode_weights_charTwo hm hs hchar2 hc hx hx0 with h1 | h2
    · exact h1.ge
    · rw [h2]; exact Nat.le_add_right _ _
  have hw_bound : (q - 2) * w₂ < (q - 1) * w₁ := by
    zify [(by omega : 2 ≤ q), (by omega : 1 ≤ q)]
    dsimp only [w₁, w₂]
    push_cast [hq.le]
    have hpow : (q : ℤ) ^ (s - 1) ≤ (q : ℤ) ^ (2 * s - 2) :=
      pow_le_pow_right₀ (by omega) (by omega)
    have hq2 : (0 : ℤ) ≤ (q : ℤ) - 2 := by omega
    have hpos2s2 : (0 : ℤ) < (q : ℤ) ^ (2 * s - 2) := by positivity
    nlinarith
  convert assmusMattson_isOneDesign_of_subset_pair (traceCode K E s c)
    hw₁_pos hw₂_pos hd_le
    (fun _ hy hy0 ↦ three_le_dual_hammingNorm_of_ne_zero_of_charTwo hm hs hchar2 hc hy hy0)
    (fun _ hx hx0 _ ↦ mem_traceCode_weights_charTwo hm hs hchar2 hc hx hx0)
    hw₂_pos hw₂_hi hw_bound hw₂_ne

/-- **Section 5 (Assmus–Mattson `1`-design for weight `w₁`)**: for `ringChar K = 2`, `1 < s`,
`Module.finrank K E = 2 * s`, and `c ≠ 0`, the supports of minimum-weight codewords of weight
`w₁ = q^{2s-2}(q - 1)` in `traceCode K E s c` also form a combinatorial `1`-design on
`n = q^{s-1}(q^s + 1)` points. -/
theorem isOneDesign_supportDesign_traceCode_w₁ {K E : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 1 < s) (hchar2 : ringChar K = 2)
    {c : K} (hc : c ≠ 0)
    [Fintype (DefiningCoord K E s c)] [DecidableEq (DefiningCoord K E s c)] :
    let q := Fintype.card K
    let n := Fintype.card (DefiningCoord K E s c)
    let w₁ := q ^ (2 * s - 2) * (q - 1)
    (supportDesign (traceCode K E s c) w₁).IsTDesign 1 n w₁
      ((supportDesign (traceCode K E s c) w₁).card * w₁ / n) := by
  classical
  have := Fintype.ofFinite E
  dsimp only
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  let w₁ := q ^ (2 * s - 2) * (q - 1)
  let w₂ := q ^ (2 * s - 2) * (q - 1) + q ^ (s - 1)
  have hw₁_pos : 0 < w₁ := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  have hw₂_pos : 0 < w₂ := by positivity
  have hn_eq : Fintype.card (DefiningCoord K E s c) = q ^ (s - 1) * (q ^ s + 1) :=
    card_definingCoord_of_ne_zero hm (by omega) hc
  have hwd := weightDistribution_traceCode_of_ne_zero_of_charTwo hm (by omega) hchar2 hc
  dsimp only at hwd
  have hw₁_ne : ((traceCode K E s c : Set (DefiningCoord K E s c →
    K)).weightDistribution w₁) ≠ 0 := by
    rw [hwd.2.1]
    have hlt : 1 < Fintype.card K ^ (s - 1) := one_lt_pow₀ hq (by omega)
    exact Nat.mul_ne_zero (by positivity) (Nat.sub_ne_zero_of_lt hlt)
  have hw₁_hi : w₁ ≤ Fintype.card (DefiningCoord K E s c) - 1 := by
    rw [hn_eq]
    have hpos_card : 1 ≤ q ^ (s - 1) * (q ^ s + 1) := Nat.one_le_of_lt (by positivity)
    zify [hq.le, hpos_card]
    dsimp only [w₁]
    push_cast [hq.le]
    have h2s2 : (q : ℤ) ^ (2 * s - 2) * ((q : ℤ) - 1) =
        (q : ℤ) ^ (2 * s - 1) - (q : ℤ) ^ (2 * s - 2) := by
      have : (q : ℤ) ^ (2 * s - 2) * (q : ℤ) = (q : ℤ) ^ (2 * s - 1) := by
        rw [← pow_succ]; congr 1; omega
      linarith
    have hqs : (q : ℤ) ^ (s - 1) * ((q : ℤ) ^ s + 1) =
        (q : ℤ) ^ (2 * s - 1) + (q : ℤ) ^ (s - 1) := by
      have : (q : ℤ) ^ (s - 1) * (q : ℤ) ^ s = (q : ℤ) ^ (2 * s - 1) := by
        rw [← pow_add]; congr 1; omega
      linarith
    have h1 : (1 : ℤ) ≤ (q : ℤ) ^ (s - 1) := one_le_pow₀ (by omega)
    have h2 : (0 : ℤ) ≤ (q : ℤ) ^ (2 * s - 2) := by positivity
    linarith
  have hd_le : ∀ x ∈ traceCode K E s c, x ≠ 0 → w₁ ≤ hammingNorm x := by
    intro x hx hx0
    rcases mem_traceCode_weights_charTwo hm (by omega) hchar2 hc hx hx0 with h1 | h2
    · exact h1.ge
    · rw [h2]; exact Nat.le_add_right _ _
  have hw_bound : (q - 2) * w₁ < (q - 1) * w₁ := by
    zify [(by omega : 2 ≤ q), (by omega : 1 ≤ q)]
    exact mul_lt_mul_of_pos_right (by omega) (by exact_mod_cast hw₁_pos)
  convert assmusMattson_isOneDesign_of_subset_pair (traceCode K E s c)
    hw₁_pos hw₂_pos hd_le
    (fun _ hy hy0 ↦ three_le_dual_hammingNorm_of_ne_zero_of_charTwo hm (by omega) hchar2 hc hy hy0)
    (fun _ hx hx0 _ ↦ mem_traceCode_weights_charTwo hm (by omega) hchar2 hc hx hx0)
    hw₁_pos hw₁_hi hw_bound hw₁_ne

end Designs

/-! ### 2. Massey Secret-Sharing Minimal Access Structures for `s ≥ 3` (Section 5) -/

section SecretSharing

private lemma exists_mem_traceCode_eval_ne_zero {K E : Type*} [Field K] [Finite K]
    [Field E] [Finite E] [Algebra K E] {s : ℕ} {c : K} (i₀ : DefiningCoord K E s c) :
    ∃ x ∈ traceCode K E s c, x i₀ ≠ 0 := by
  have hfull := isFullLength_traceCode (K := K) (E := E) s c
  exact isFullLength_iff.mp hfull i₀

/-- **Section 5 (Secret-sharing access-set count, Yuan–Ding 2006)**: for `3 ≤ s`,
`Module.finrank K E = 2 * s`, and any `c : K`, every participant `i₀ : DefiningCoord K E s c`
is active and the Massey secret-sharing scheme on `(traceCode K E s c).euclideanDual` has
`q^{2s - 1}` minimal access sets. -/
theorem card_minimalDualAccessSets_traceCode {K E : Type*} [Field K] [Fintype K]
    [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 3 ≤ s) (c : K)
    [Fintype (DefiningCoord K E s c)] [DecidableEq (DefiningCoord K E s c)]
    (i₀ : DefiningCoord K E s c)
    [DecidablePred (IsMinimalDualAccessSet (traceCode K E s c) i₀)] :
    ((univ : Finset (Finset {i : DefiningCoord K E s c // i ≠ i₀})).filter
      (IsMinimalDualAccessSet (traceCode K E s c) i₀)).card =
      Fintype.card K ^ (2 * s - 1) := by
  have hmin := isMinimalCode_traceCode hm hs c
  have hex := exists_mem_traceCode_eval_ne_zero (K := K) (E := E) (s := s) (c := c) i₀
  have hdim : Module.finrank K (traceCode K E s c) = 2 * s := by
    by_cases hc : c = 0
    · subst hc; exact finrank_traceCode_of_zero hm (by omega)
    · exact finrank_traceCode_of_ne_zero hm (by omega) hc
  rw [LinearCode.IsMinimalCode.card_minimalDualAccessSets hmin hex, hdim]

/-- **Section 5 (Secret-sharing non-multiple participant count, Yuan–Ding 2006)**: for `3 ≤ s`,
`Module.finrank K E = 2 * s`, and any `c : K`, every participant `p ≠ i₀` whose coordinate
functional is not a scalar multiple of `i₀` belongs to `(q - 1) * q^{2s - 2}` minimal access
sets of `(traceCode K E s c).euclideanDual`. -/
theorem card_minimalDualAccessSets_containing_traceCode_of_not_col_multiple
    {K E : Type*} [Field K] [Fintype K]
    [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 3 ≤ s) (c : K)
    [Fintype (DefiningCoord K E s c)] [DecidableEq (DefiningCoord K E s c)]
    {i₀ : DefiningCoord K E s c} {p : {i : DefiningCoord K E s c // i ≠ i₀}}
    (hnot_mult : ¬ ∃ a : K, ∀ x ∈ traceCode K E s c, x p.1 = a * x i₀)
    [DecidablePred (IsMinimalDualAccessSet (traceCode K E s c) i₀)] :
    (((univ : Finset (Finset {i : DefiningCoord K E s c // i ≠ i₀})).filter
      (IsMinimalDualAccessSet (traceCode K E s c) i₀)).filter (fun P ↦ p ∈ P)).card =
      (Fintype.card K - 1) * Fintype.card K ^ (2 * s - 2) := by
  classical
  have hmin := isMinimalCode_traceCode hm hs c
  have hdim : Module.finrank K (traceCode K E s c) = 2 * s := by
    by_cases hc : c = 0
    · subst hc; exact finrank_traceCode_of_zero hm (by omega)
    · exact finrank_traceCode_of_ne_zero hm (by omega) hc
  have hd2 : 2 ≤ ((traceCode K E s c).euclideanDual : Set (DefiningCoord K E s c →
    K)).hammingMinDist := by
    by_cases hc : c = 0
    · subst hc
      by_cases hq2 : Fintype.card K = 2
      · rw [hammingMinDist_euclideanDual_traceCode_of_zero_of_card_eq_two hm hs hq2]
        omega
      · have hq1 : 1 < Fintype.card K := Fintype.one_lt_card
        rw [hammingMinDist_euclideanDual_traceCode_of_zero_of_two_lt_card hm (by omega) (by omega)]
    · by_cases hchar2 : ringChar K = 2
      · rw [hammingMinDist_euclideanDual_traceCode_of_ne_zero_of_charTwo hm (by omega) hchar2 hc]
        omega
      · rw [hammingMinDist_euclideanDual_traceCode_of_ne_zero_of_odd hm (by omega) hchar2 hc]
  rw [LinearCode.IsMinimalCode.card_minimalDualAccessSets_containing_of_not_col_multiple
    hmin hd2 hnot_mult, hdim]

/-- **Section 5 (Secret-sharing dictator participant property, Yuan–Ding 2006)**: for `3 ≤ s`,
`Module.finrank K E = 2 * s`, and any `c : K`, every participant `p ≠ i₀` whose coordinate
functional is a scalar multiple of `i₀` on `traceCode K E s c` belongs to every minimal access set
of `(traceCode K E s c).euclideanDual`. -/
theorem mem_every_minimalDualAccessSet_traceCode_of_col_multiple
    {K E : Type*} [Field K] [Finite K]
    [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 3 ≤ s) (c : K)
    [Fintype (DefiningCoord K E s c)]
    {i₀ : DefiningCoord K E s c} {p : {i : DefiningCoord K E s c // i ≠ i₀}}
    (hmult : ∃ a : K, ∀ x ∈ traceCode K E s c, x p.1 = a * x i₀)
    {P : Finset {i : DefiningCoord K E s c // i ≠ i₀}}
    (hP : IsMinimalDualAccessSet (traceCode K E s c) i₀ P) :
    p ∈ P := by
  classical
  have := Fintype.ofFinite K
  have hd2 : 2 ≤ ((traceCode K E s c).euclideanDual : Set (DefiningCoord K E s c →
      K)).hammingMinDist := by
    by_cases hc : c = 0
    · subst hc
      by_cases hq2 : Fintype.card K = 2
      · rw [hammingMinDist_euclideanDual_traceCode_of_zero_of_card_eq_two hm hs hq2]
        omega
      · have hq1 : 1 < Fintype.card K := Fintype.one_lt_card
        rw [hammingMinDist_euclideanDual_traceCode_of_zero_of_two_lt_card hm (by omega) (by omega)]
    · by_cases hchar2 : ringChar K = 2
      · rw [hammingMinDist_euclideanDual_traceCode_of_ne_zero_of_charTwo hm (by omega) hchar2 hc]
        omega
      · rw [hammingMinDist_euclideanDual_traceCode_of_ne_zero_of_odd hm (by omega) hchar2 hc]
  exact mem_every_minimalDualAccessSet_of_col_multiple hd2 hmult hP

/-- **Section 5 (Secret-sharing democratic property for projective cases, Yuan–Ding 2006)**: when
`3 ≤ s` and `d((traceCode K E s c)^⊥) = 3` (which holds both for `c ≠ 0` with even `q` and for
`c = 0` with `q = 2`), every single participant (`t = 1 ≤ min(2s - 1, 3 - 2)`) belongs to
`(q - 1) * q^{2s - 2}` minimal access sets of `(traceCode K E s c).euclideanDual`. -/
theorem card_minimalDualAccessSets_containing_subset_traceCode
    {K E : Type*} [Field K] [Fintype K]
    [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 3 ≤ s) {c : K}
    (hproj : (c ≠ 0 ∧ ringChar K = 2) ∨ (c = 0 ∧ Fintype.card K = 2))
    [Fintype (DefiningCoord K E s c)] [DecidableEq (DefiningCoord K E s c)]
    {i₀ : DefiningCoord K E s c} {t : ℕ} (ht : t ≤ 1)
    {T : Finset {i : DefiningCoord K E s c // i ≠ i₀}} (hT : T.card = t)
    [DecidablePred (IsMinimalDualAccessSet (traceCode K E s c) i₀)] :
    (((univ : Finset (Finset {i : DefiningCoord K E s c // i ≠ i₀})).filter
      (IsMinimalDualAccessSet (traceCode K E s c) i₀)).filter (fun P ↦ T ⊆ P)).card =
      (Fintype.card K - 1) ^ t * Fintype.card K ^ (2 * s - (t + 1)) := by
  classical
  have hmin := isMinimalCode_traceCode hm hs c
  have hdim : Module.finrank K (traceCode K E s c) = 2 * s := by
    rcases hproj with ⟨hc, _⟩ | ⟨rfl, _⟩
    · exact finrank_traceCode_of_ne_zero hm (by omega) hc
    · exact finrank_traceCode_of_zero hm (by omega)
  have hd3 : ((traceCode K E s c).euclideanDual :
      Set (DefiningCoord K E s c → K)).hammingMinDist = 3 := by
    rcases hproj with ⟨hc, hchar2⟩ | ⟨rfl, hq2⟩
    · exact hammingMinDist_euclideanDual_traceCode_of_ne_zero_of_charTwo hm (by omega) hchar2 hc
    · exact hammingMinDist_euclideanDual_traceCode_of_zero_of_card_eq_two hm hs hq2
  have ht_le : t ≤ min (Module.finrank K (traceCode K E s c) - 1)
      (((traceCode K E s c).euclideanDual : Set (DefiningCoord K E s c →
        K)).hammingMinDist - 2) := by
    rw [hdim, hd3]; omega
  rw [LinearCode.IsMinimalCode.card_minimalDualAccessSets_containing_subset_of_three_le_dual_minDist
    hmin (by omega) ht_le hT, hdim]

end SecretSharing

/-! ### 3. Table 1 Distance-Optimality and Almost-Optimality Bounds (`main.tex:536-552`) -/

section TableOneOptimality

private lemma griesmerBound_le_five : 5 < griesmerBound 2 4 3 := by rw [griesmerBound_def]; decide
private lemma griesmerBound_row2 : 27 < griesmerBound 2 6 13 := by rw [griesmerBound_def]; decide
private lemma griesmerBound_row4 : 5 < griesmerBound 4 2 5 := by rw [griesmerBound_def]; decide
private lemma griesmerBound_row5_printed : 64 < griesmerBound 4 4 49 := by
  rw [griesmerBound_def]; decide
private lemma griesmerBound_row6 : 9 < griesmerBound 8 2 9 := by rw [griesmerBound_def]; decide
private lemma griesmerBound_row7 : 10 < griesmerBound 9 2 10 := by rw [griesmerBound_def]; decide
private lemma griesmerBound_row8 : 30 < griesmerBound 3 4 20 := by rw [griesmerBound_def]; decide

private lemma filter_proj_card_le_one {K : Type*} [Field K] {k h : ℕ}
    {S : Fin h → Submodule K (Fin k → K)}
    (hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (P : Projectivization K (Fin k → K)) :
    (by classical exact (Finset.univ.filter fun j : Fin h ↦ P.submodule ≤ S j).card) ≤ 1 := by
  classical
  refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
  by_contra hne
  have hle : P.submodule ≤ S j₁ ⊓ S j₂ := le_inf hj₁ hj₂
  rw [(hdisj hne).eq_bot, le_bot_iff] at hle
  have hfin := P.finrank_submodule
  rw [hle, finrank_bot] at hfin
  omega

private lemma hasLinearCodeParams_solomonStifflerOne {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] {k h n d : ℕ} (hk : 1 ≤ k) {S : Fin h → Submodule K (Fin k → K)}
    (hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (hdim : ∀ i : Fin h, 1 ≤ Module.finrank K (S i))
    (hn : n + ∑ i : Fin h, qarySimplexLength (Fintype.card K) (Module.finrank K (S i)) =
      qarySimplexLength (Fintype.card K) k)
    (hd : d + ∑ j : Fin h, Fintype.card K ^ (Module.finrank K (S j) - 1) ≤
      Fintype.card K ^ (k - 1))
    (hd_pos : 0 < d) :
    HasLinearCodeParams K n k d := by
  classical
  let _ : Fintype (Projectivization K (Fin k → K)) := Fintype.ofFinite _
  let M := solomonStifflerMultiset 1 S
  have hcover := filter_proj_card_le_one hdisj
  have hcard_add := card_solomonStifflerOne_add hdisj
  have hcard : Fintype.card M.Coord = n := by
    rw [PointMultiset.card_coord]
    change (solomonStifflerMultiset 1 S).card = n
    omega
  have hpos_sum : ∑ j : Fin h, Fintype.card K ^ (Module.finrank K (S j) - 1) <
      1 * Fintype.card K ^ (k - 1) := by
    omega
  have hspan : M.IsSpanning := isSpanning_solomonStifflerMultiset hk hcover hdim hpos_sum
  have hfin : Module.finrank K M.toLinearCode = k := PointMultiset.finrank_toLinearCode hspan
  refine hasLinearCodeParams_of_fintype hcard M.toLinearCode hfin fun c hc hc0 ↦ ?_
  obtain ⟨a, rfl⟩ := (PointMultiset.mem_toLinearCode M).mp hc
  have ha : a ≠ 0 := fun ha0 ↦ hc0 (by simp [ha0])
  have hwt := hammingNorm_solomonStifflerOne_evalLinearMap_add hk hdisj hdim ha
  have hsub_le : ∑ j ∈ orthAvoidSet S a, Fintype.card K ^ (Module.finrank K (S j) - 1) ≤
      ∑ j : Fin h, Fintype.card K ^ (Module.finrank K (S j) - 1) :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  change hammingNorm (M.evalLinearMap a) +
      ∑ j ∈ orthAvoidSet S a, Fintype.card K ^ (Module.finrank K (S j) - 1) =
    Fintype.card K ^ (k - 1) at hwt
  omega

private lemma finrank_span_pair_of_coord {K : Type*} [Field K] {n : ℕ}
    (u v : Fin n → K) (i j : Fin n)
    (hui : u i = 1) (huj : u j = 0) (hvi : v i = 0) (hvj : v j = 1) :
    Module.finrank K (Submodule.span K ({u, v} : Set (Fin n → K))) = 2 := by
  let S := Submodule.span K ({u, v} : Set (Fin n → K))
  have huS : u ∈ S := Submodule.subset_span (Set.mem_insert u {v})
  have hvS : v ∈ S := Submodule.subset_span (Set.mem_insert_of_mem u (Set.mem_singleton v))
  have hmem : ∀ x ∈ S, x = x i • u + x j • v := fun x hx ↦ by
    rw [Submodule.mem_span_pair] at hx
    obtain ⟨a, b, rfl⟩ := hx
    simp [hui, huj, hvi, hvj]
  let e : (Fin 2 → K) ≃ₗ[K] ↥S :=
    { toFun := fun c ↦ ⟨c 0 • u + c 1 • v, S.add_mem (S.smul_mem _ huS) (S.smul_mem _ hvS)⟩
      invFun := fun y ↦ ![y.1 i, y.1 j]
      map_add' := fun c d ↦ Subtype.ext <| by
        simp only [Pi.add_apply, add_smul, Submodule.coe_add]
        abel
      map_smul' := fun a c ↦ Subtype.ext <| by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, SetLike.val_smul, RingHom.id_apply,
          smul_add]
      left_inv := fun c ↦ by
        ext t
        fin_cases t <;> simp [hui, huj, hvi, hvj]
      right_inv := fun y ↦ Subtype.ext (hmem y.1 y.2).symm }
  rw [← LinearEquiv.finrank_eq e, Module.finrank_fin_fun]

/-- **Table 1, Row 1 Optimality (`[5, 4, 2]_2`)**: no binary `[5, 4, 3]_2` linear code exists
(`g_2(4, 3) = 7 > 5`), so the binary `[5, 4, 2]_2` trace code is distance-optimal. -/
theorem not_hasLinearCodeParams_table1_row1_succ {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K = 2) : ¬ HasLinearCodeParams K 5 4 3 := by
  refine not_hasLinearCodeParams_of_lt_griesmerBound (by omega) ?_
  rw [hq]
  exact griesmerBound_le_five

/-- **Table 1, Row 2 Optimality (`[27, 6, 12]_2`)**: no binary `[27, 6, 13]_2` linear code exists
(`g_2(6, 13) = 28 > 27`), so the binary `[27, 6, 12]_2` trace code is distance-optimal. -/
theorem not_hasLinearCodeParams_table1_row2_succ {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K = 2) : ¬ HasLinearCodeParams K 27 6 13 := by
  refine not_hasLinearCodeParams_of_lt_griesmerBound (by omega) ?_
  rw [hq]
  exact griesmerBound_row2

/-- **Table 1, Row 4 Optimality (`[5, 2, 4]_4`)**: no quaternary `[5, 2, 5]_4` linear code exists
(`g_4(2, 5) = 7 > 5`), so the quaternary `[5, 2, 4]_4` trace code is distance-optimal. -/
theorem not_hasLinearCodeParams_table1_row4_succ {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K = 4) : ¬ HasLinearCodeParams K 5 2 5 := by
  refine not_hasLinearCodeParams_of_lt_griesmerBound (by omega) ?_
  rw [hq]
  exact griesmerBound_row4

/-- **Table 1, Row 5 Printed Length Nonexistence (`[64, 4, 49]_4`)**: no quaternary
`[64, 4, 49]_4` linear code exists (`g_4(4, 49) = 67 > 64`), explaining Table 1 Row 5's
`"Optimal"` entry for the misprinted length `64`. -/
theorem not_hasLinearCodeParams_table1_row5_printed_succ {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] (hq : Fintype.card K = 4) : ¬ HasLinearCodeParams K 64 4 49 := by
  refine not_hasLinearCodeParams_of_lt_griesmerBound (by omega) ?_
  rw [hq]
  exact griesmerBound_row5_printed

/-- **Table 1, Row 5 Realized Length Non-Optimality (`[68, 4, 50]_4`)**: deleting three pairwise
disjoint `2`-dimensional subspaces from `PG(3, 4)` yields a `[70, 4, 52]_4` Solomon–Stiffler code,
whose `2`-coordinate puncture is a `[68, 4, 50]_4` linear code; hence the realized `[68, 4, 48]_4`
trace code in Table 1 Row 5 is not distance-optimal. -/
theorem hasLinearCodeParams_table1_row5_50 {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K = 4) : HasLinearCodeParams K 68 4 50 := by
  let e : Fin 4 → (Fin 4 → K) := fun i ↦ Pi.single i (1 : K)
  let S₀ : Submodule K (Fin 4 → K) := Submodule.span K ({e 0, e 1} : Set (Fin 4 → K))
  let S₁ : Submodule K (Fin 4 → K) := Submodule.span K ({e 2, e 3} : Set (Fin 4 → K))
  let S₂ : Submodule K (Fin 4 → K) :=
    Submodule.span K ({e 0 + e 2, e 1 + e 3} : Set (Fin 4 → K))
  let S : Fin 3 → Submodule K (Fin 4 → K) := ![S₀, S₁, S₂]
  have hS₀ : ∀ x ∈ S₀, x 2 = 0 ∧ x 3 = 0 := fun x hx ↦ by
    rw [Submodule.mem_span_pair] at hx
    obtain ⟨a, b, rfl⟩ := hx
    simp [e]
  have hS₁ : ∀ x ∈ S₁, x 0 = 0 ∧ x 1 = 0 := fun x hx ↦ by
    rw [Submodule.mem_span_pair] at hx
    obtain ⟨a, b, rfl⟩ := hx
    simp [e]
  have hS₂ : ∀ x ∈ S₂, x 0 = x 2 ∧ x 1 = x 3 := fun x hx ↦ by
    rw [Submodule.mem_span_pair] at hx
    obtain ⟨a, b, rfl⟩ := hx
    simp [e]
  have hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)) := by
    intro i j hij
    rw [Submodule.disjoint_def]
    intro x hxi hxj
    have hcoord : x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 := by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · have h0 := hS₀ x hxi; have h1 := hS₁ x hxj; exact ⟨h1.1, h1.2, h0.1, h0.2⟩
      · have h0 := hS₀ x hxi; have h2 := hS₂ x hxj; exact ⟨h2.1.trans h0.1, h2.2.trans h0.2, h0⟩
      · have h1 := hS₁ x hxi; have h0 := hS₀ x hxj; exact ⟨h1.1, h1.2, h0.1, h0.2⟩
      · exact absurd rfl hij
      · have h1 := hS₁ x hxi; have h2 := hS₂ x hxj; exact ⟨h1.1, h1.2, h2.1 ▸ h1.1, h2.2 ▸ h1.2⟩
      · have h2 := hS₂ x hxi; have h0 := hS₀ x hxj; exact ⟨h2.1.trans h0.1, h2.2.trans h0.2, h0⟩
      · have h2 := hS₂ x hxi; have h1 := hS₁ x hxj; exact ⟨h1.1, h1.2, h2.1 ▸ h1.1, h2.2 ▸ h1.2⟩
      · exact absurd rfl hij
    ext t
    fin_cases t <;> simp [hcoord]
  have hdim_eq : ∀ i : Fin 3, Module.finrank K (S i) = 2 := fun i ↦ by
    fin_cases i
    · exact finrank_span_pair_of_coord (e 0) (e 1) 0 1
        (by simp [e]) (by simp [e]) (by simp [e]) (by simp [e])
    · exact finrank_span_pair_of_coord (e 2) (e 3) 2 3
        (by simp [e]) (by simp [e]) (by simp [e]) (by simp [e])
    · exact finrank_span_pair_of_coord (e 0 + e 2) (e 1 + e 3) 0 1
        (by simp [e]) (by simp [e]) (by simp [e]) (by simp [e])
  have hdim : ∀ i : Fin 3, 1 ≤ Module.finrank K (S i) := fun i ↦ by rw [hdim_eq i]; omega
  have hn : 70 + ∑ i : Fin 3, qarySimplexLength (Fintype.card K) (Module.finrank K (S i)) =
      qarySimplexLength (Fintype.card K) 4 := by
    simp only [hdim_eq, hq, qarySimplexLength_def]
    decide
  have hd : 52 + ∑ j : Fin 3, Fintype.card K ^ (Module.finrank K (S j) - 1) ≤
      Fintype.card K ^ (4 - 1) := by
    simp only [hdim_eq, hq]
    decide
  have h70 : HasLinearCodeParams K 70 4 52 :=
    hasLinearCodeParams_solomonStifflerOne (by decide) hdisj hdim hn hd (by decide)
  exact hasLinearCodeParams_puncture_of_lt (r := 2) (by decide) (by decide) h70

/-- **Table 1, Row 6 Optimality (`[9, 2, 8]_8`)**: no octonary `[9, 2, 9]_8` linear code exists
(`g_8(2, 9) = 11 > 9`), so the octonary `[9, 2, 8]_8` trace code is distance-optimal. -/
theorem not_hasLinearCodeParams_table1_row6_succ {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K = 8) : ¬ HasLinearCodeParams K 9 2 9 := by
  refine not_hasLinearCodeParams_of_lt_griesmerBound (by omega) ?_
  rw [hq]
  exact griesmerBound_row6

/-- **Table 1, Row 7 Almost-Optimality Existence (`[10, 2, 9]_9`)**: the nonary `2`-dimensional
simplex code (`solomonStifflerMultiset 1 Fin.elim0`) has parameters `[10, 2, 9]_9`, establishing
together with `not_hasLinearCodeParams_table1_row7_succ_succ` that `[10, 2, 8]_9` is almost
distance-optimal (`main.tex`, line 226). -/
theorem hasLinearCodeParams_table1_row7_succ {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K = 9) : HasLinearCodeParams K 10 2 9 := by
  let S : Fin 0 → Submodule K (Fin 2 → K) := Fin.elim0
  have hn : 10 + ∑ i : Fin 0, qarySimplexLength (Fintype.card K) (Module.finrank K (S i)) =
      qarySimplexLength (Fintype.card K) 2 := by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, hq, qarySimplexLength_def]
    decide
  have hd : 9 + ∑ j : Fin 0, Fintype.card K ^ (Module.finrank K (S j) - 1) ≤
      Fintype.card K ^ (2 - 1) := by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, hq]
    decide
  exact hasLinearCodeParams_solomonStifflerOne (by decide) (fun i ↦ Fin.elim0 i)
    (fun i ↦ Fin.elim0 i) hn hd (by decide)

/-- **Table 1, Row 7 Almost-Optimality (`[10, 2, 8]_9`)**: no nonary `[10, 2, 10]_9` linear code
exists (`g_9(2, 10) = 12 > 10`), so `[10, 2, 8]_9` is within `1` of the MDS ceiling
`[10, 2, 9]_9`. -/
theorem not_hasLinearCodeParams_table1_row7_succ_succ {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] (hq : Fintype.card K = 9) : ¬ HasLinearCodeParams K 10 2 10 := by
  refine not_hasLinearCodeParams_of_lt_griesmerBound (by omega) ?_
  rw [hq]
  exact griesmerBound_row7

/-- **Table 1, Row 8 Almost-Optimality Existence (`[30, 4, 19]_3`)**: deleting two complementary
`2`-dimensional subspaces from `PG(3, 3)` (`exists_iSupIndep_subspaces` with `u = ![2, 2]`) gives
a `[32, 4, 21]_3` Solomon–Stiffler code, whose `2`-coordinate puncture has parameters
`[30, 4, 19]_3`; together with `not_hasLinearCodeParams_table1_row8_succ_succ`, `[30, 4, 18]_3` is
almost distance-optimal. -/
theorem hasLinearCodeParams_table1_row8_succ {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K = 3) : HasLinearCodeParams K 30 4 19 := by
  let u : Fin 2 → ℕ := ![2, 2]
  have hu : ∑ i : Fin 2, u i ≤ 4 := by decide
  obtain ⟨S, hiSup, hdim_eq⟩ := exists_iSupIndep_subspaces (F := K) hu
  have hdim : ∀ i : Fin 2, 1 ≤ Module.finrank K (S i) := fun i ↦ by
    rw [hdim_eq i]
    fin_cases i <;> decide
  have hn : 32 + ∑ i : Fin 2, qarySimplexLength (Fintype.card K) (Module.finrank K (S i)) =
      qarySimplexLength (Fintype.card K) 4 := by
    simp only [hdim_eq, hq, qarySimplexLength_def]
    decide
  have hd : 21 + ∑ j : Fin 2, Fintype.card K ^ (Module.finrank K (S j) - 1) ≤
      Fintype.card K ^ (4 - 1) := by
    simp only [hdim_eq, hq]
    decide
  have h32 : HasLinearCodeParams K 32 4 21 :=
    hasLinearCodeParams_solomonStifflerOne (by decide) hiSup.pairwiseDisjoint hdim hn hd (by decide)
  exact hasLinearCodeParams_puncture_of_lt (r := 2) (by decide) (by decide) h32

/-- **Table 1, Row 8 Almost-Optimality (`[30, 4, 18]_3`)**: no ternary `[30, 4, 20]_3` linear code
exists (`g_3(4, 20) = 31 > 30`), so `[30, 4, 18]_3` is within `1` of the optimal `[30, 4, 19]_3`
Griesmer bound. -/
theorem not_hasLinearCodeParams_table1_row8_succ_succ {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] (hq : Fintype.card K = 3) : ¬ HasLinearCodeParams K 30 4 20 := by
  refine not_hasLinearCodeParams_of_lt_griesmerBound (by omega) ?_
  rw [hq]
  exact griesmerBound_row8

/-- **Joint Non-Vacuity Witness (Sections 4 and 5)**: constructs a concrete quaternary extension
`E / K` of degree `m = 4` (`s = 2`, `c = 1`) satisfying all standing hypotheses of
`isSRGWith_codeGraph_traceCode`, `connected_codeGraph_traceCode`,
`isOneDesign_supportDesign_traceCode_w₁`, and `isOneDesign_supportDesign_traceCode_w₂`, together
with a concrete binary degree-`6` (`s = 3`, `c = 0`) witness for `isMinimalCode_traceCode`,
`card_minimalDualAccessSets_traceCode`,
`card_minimalDualAccessSets_containing_traceCode_of_not_col_multiple`, and
`card_minimalDualAccessSets_containing_subset_traceCode`. -/
theorem exists_witness_applications :
    (∃ (K E : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K)
      (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : Algebra K E)
      (_ : Fintype (DefiningCoord K E 2 (1 : K)))
      (_ : DecidableEq (DefiningCoord K E 2 (1 : K)))
      (hm : Module.finrank K E = 2 * 2)
      (_ : DecidableRel (traceCodeGenMatrix K E hm (1 : K)).codeGraph.Adj),
      ringChar K = 2 ∧
      (1 : K) ≠ 0 ∧
      (traceCodeGenMatrix K E hm (1 : K)).codeGraph.IsSRGWith 256 204 164 156 ∧
      (traceCodeGenMatrix K E hm (1 : K)).codeGraph.Connected ∧
      (supportDesign (traceCode K E 2 (1 : K)) 48).IsTDesign 1 68 48
        ((supportDesign (traceCode K E 2 (1 : K)) 48).card * 48 / 68) ∧
      (supportDesign (traceCode K E 2 (1 : K)) 52).IsTDesign 1 68 52
        ((supportDesign (traceCode K E 2 (1 : K)) 52).card * 52 / 68)) ∧
    (∃ (K E : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K)
      (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : Algebra K E)
      (_ : Fintype (DefiningCoord K E 3 0))
      (_ : DecidableEq (DefiningCoord K E 3 0)),
      (traceCode K E 3 0).IsMinimalCode 1 ∧
      ∃ (i₀ : DefiningCoord K E 3 0) (p : {i : DefiningCoord K E 3 0 // i ≠ i₀}),
        (¬ ∃ a : K, ∀ x ∈ traceCode K E 3 0, x p.1 = a * x i₀) ∧
        ∀ [DecidablePred (IsMinimalDualAccessSet (traceCode K E 3 0) i₀)],
          ((univ : Finset (Finset {i : DefiningCoord K E 3 0 // i ≠ i₀})).filter
            (IsMinimalDualAccessSet (traceCode K E 3 0) i₀)).card = 32 ∧
          (((univ : Finset (Finset {i : DefiningCoord K E 3 0 // i ≠ i₀})).filter
            (IsMinimalDualAccessSet (traceCode K E 3 0) i₀)).filter (fun P ↦ p ∈ P)).card = 16 ∧
          (((univ : Finset (Finset {i : DefiningCoord K E 3 0 // i ≠ i₀})).filter
            (IsMinimalDualAccessSet (traceCode K E 3 0) i₀)).filter
            (fun P ↦ ({p} : Finset {i : DefiningCoord K E 3 0 // i ≠ i₀}) ⊆ P)).card = 16) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨?_, ?_⟩
  · let E₁ := GaloisField 2 8
    have : NeZero 8 := ⟨by decide⟩
    let K₁ : IntermediateField (ZMod 2) E₁ := IntermediateField.frobeniusPow (ZMod 2) E₁ 2
    have : Fintype E₁ := Fintype.ofFinite E₁
    have : Fintype K₁ := Fintype.ofFinite K₁
    have hE₁ : Module.finrank (ZMod 2) E₁ = 8 := GaloisField.finrank 2 (by decide)
    have hK₁ : Module.finrank (ZMod 2) K₁ = 2 :=
      IntermediateField.finrank_frobeniusPow_of_dvd ⟨4, hE₁⟩
    have hq₁ : Fintype.card K₁ = 4 := by
      rw [Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K₁),
        Nat.card_zmod, hK₁]
      norm_num
    have hm₁ : Module.finrank K₁ E₁ = 2 * 2 := by
      have hmul := Module.finrank_mul_finrank (ZMod 2) K₁ E₁
      rw [hK₁, hE₁] at hmul
      omega
    have hchar2 : ringChar K₁ = 2 := by
      let _ : CharP K₁ (ringChar K₁) := ringChar.charP K₁
      have hdvd : ringChar K₁ ∣ 4 := (CharP.cast_eq_zero_iff K₁ (ringChar K₁) 4).mp (by
        have : (Fintype.card K₁ : K₁) = 0 := Nat.cast_card_eq_zero K₁
        rw [hq₁] at this; exact_mod_cast this)
      have hp := CharP.char_is_prime K₁ (ringChar K₁)
      have : ringChar K₁ ∣ 2 ^ 2 := hdvd
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow this)
    have instFinD₁ : Fintype (DefiningCoord K₁ E₁ 2 (1 : K₁)) := Fintype.ofFinite _
    have instDecD₁ : DecidableEq (DefiningCoord K₁ E₁ 2 (1 : K₁)) := Classical.decEq _
    have hsrg := isSRGWith_codeGraph_traceCode hm₁ (by omega) hchar2 (one_ne_zero (α := K₁))
    have hconn := connected_codeGraph_traceCode hm₁ (by omega) hchar2 (one_ne_zero (α := K₁))
    have hd1 := isOneDesign_supportDesign_traceCode_w₁ hm₁ (by omega) hchar2 (one_ne_zero (α := K₁))
    have hd2 := isOneDesign_supportDesign_traceCode_w₂ hm₁ (by omega) hchar2 (one_ne_zero (α := K₁))
    dsimp only at hsrg hd1 hd2
    rw [hq₁] at hsrg hd1 hd2
    norm_num at hsrg
    rw [card_definingCoord_of_ne_zero hm₁ (by omega) (one_ne_zero (α := K₁)), hq₁,
      (show 4 ^ (2 - 1) * (4 ^ 2 + 1) = 68 by decide),
      (show 4 ^ (2 * 2 - 2) * (4 - 1) = 48 by decide)] at hd1
    rw [card_definingCoord_of_ne_zero hm₁ (by omega) (one_ne_zero (α := K₁)), hq₁,
      (show 4 ^ (2 - 1) * (4 ^ 2 + 1) = 68 by decide),
      (show 4 ^ (2 * 2 - 2) * (4 - 1) + 4 ^ (2 - 1) = 52 by decide)] at hd2
    refine ⟨K₁, E₁, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, instFinD₁, instDecD₁,
      hm₁, inferInstance, hchar2, one_ne_zero, hsrg, hconn, ?_, ?_⟩
    · convert hd1
    · convert hd2
  · let E₂ := GaloisField 2 6
    have : NeZero 6 := ⟨by decide⟩
    let K₂ : IntermediateField (ZMod 2) E₂ := IntermediateField.frobeniusPow (ZMod 2) E₂ 1
    have : Fintype E₂ := Fintype.ofFinite E₂
    have : Fintype K₂ := Fintype.ofFinite K₂
    have hE₂ : Module.finrank (ZMod 2) E₂ = 6 := GaloisField.finrank 2 (by decide)
    have hK₂ : Module.finrank (ZMod 2) K₂ = 1 :=
      IntermediateField.finrank_frobeniusPow_of_dvd ⟨6, hE₂⟩
    have hq₂ : Fintype.card K₂ = 2 := by
      rw [Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K₂),
        Nat.card_zmod, hK₂]
      norm_num
    have hm₂ : Module.finrank K₂ E₂ = 6 := by
      have hmul := Module.finrank_mul_finrank (ZMod 2) K₂ E₂
      rw [hK₂, hE₂] at hmul
      omega
    have instFinD₂ : Fintype (DefiningCoord K₂ E₂ 3 0) := Fintype.ofFinite _
    have instDecD₂ : DecidableEq (DefiningCoord K₂ E₂ 3 0) := Classical.decEq _
    have hlt1 : 1 < Fintype.card (DefiningCoord K₂ E₂ 3 0) := by
      rw [card_definingCoord_of_zero hm₂ (by omega), hq₂]; norm_num
    obtain ⟨i₀, i₁, hne⟩ := Fintype.one_lt_card_iff.mp hlt1
    let p : {i : DefiningCoord K₂ E₂ 3 0 // i ≠ i₀} := ⟨i₁, hne.symm⟩
    have hnot_mult : ¬ ∃ a : K₂, ∀ x ∈ traceCode K₂ E₂ 3 0, x p.1 = a * x i₀ :=
      (LinearCode.isProjective_iff.mp
        (isProjective_traceCode_of_zero_of_card_eq_two hm₂ (by omega) hq₂)).2 p.1 i₀ p.2
    refine ⟨K₂, E₂, inferInstance, inferInstance, Classical.decEq K₂,
      inferInstance, inferInstance, Classical.decEq E₂, inferInstance, instFinD₂, instDecD₂,
      isMinimalCode_traceCode hm₂ (by omega) 0, i₀, p, hnot_mult, fun {_} ↦ ⟨?_, ?_, ?_⟩⟩
    · rw [card_minimalDualAccessSets_traceCode hm₂ (by omega) 0 i₀, hq₂]
      norm_num
    · rw [card_minimalDualAccessSets_containing_traceCode_of_not_col_multiple
        hm₂ (by omega) 0 hnot_mult, hq₂]
      norm_num
    · have hT : ({p} : Finset {i : DefiningCoord K₂ E₂ 3 0 // i ≠ i₀}).card = 1 :=
        Finset.card_singleton p
      have hproj : ((0 : K₂) ≠ 0 ∧ ringChar K₂ = 2) ∨ ((0 : K₂) = 0 ∧ Fintype.card K₂ = 2) :=
        Or.inr ⟨rfl, hq₂⟩
      rw [card_minimalDualAccessSets_containing_subset_traceCode
        hm₂ (by omega) hproj (t := 1) le_rfl hT, hq₂]
      norm_num

end TableOneOptimality

end Papers.arxiv_2103_13633
