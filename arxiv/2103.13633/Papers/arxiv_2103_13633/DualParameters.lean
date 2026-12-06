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

public import PaperLib.InformationTheory.Coding.ResidualGriesmer
public import Papers.arxiv_2103_13633.Defs

import PaperLib.InformationTheory.Coding.PlessMoments
import Papers.arxiv_2103_13633.CharacterSums
import Papers.arxiv_2103_13633.CodeWeights
import Papers.arxiv_2103_13633.WeightDistribution

/-!
# Parameters and Projectivity of the Dual Code `\mathcal{C}_D^{\perp}` (Theorem 8)

Formalizes Theorem 8 of Heng, Li, Du, and Chen (`arXiv:2103.13633v1`, Section 3), determining the
length, dimension, minimum Hamming distance, and projectivity of `(traceCode K E s c).euclideanDual`
in all four parameter regimes via the second and third $q$-ary Pless power moments
(`card_sq_mul_sum_sq_mul_weightDistribution` and
`card_cube_mul_sum_cube_mul_weightDistribution_of_dual_eq_zero`):

1. `q = 2`, `s ≥ 3`, `c = 0`: `[(2^s + 1)(2^{s-1} - 1), (2^s + 1)(2^{s-1} - 1) - 2s, 3]` and
   `traceCode K E s 0` is projective;
2. `q > 2`, `s > 1`, `c = 0`: `[(q^s + 1)(q^{s-1} - 1), (q^s + 1)(q^{s-1} - 1) - 2s, 2]`;
3. `q` even, `s > 0`, `c ≠ 0`: `[q^{s-1}(q^s + 1), q^{s-1}(q^s + 1) - 2s, 3]` and
   `traceCode K E s c` is projective;
4. `q` odd, `s > 0`, `c ≠ 0`: `[q^{s-1}(q^s + 1), q^{s-1}(q^s + 1) - 2s, 2]`.

## Main declarations

* `Papers.arxiv_2103_13633.finrank_euclideanDual_traceCode_of_zero`,
  `Papers.arxiv_2103_13633.finrank_euclideanDual_traceCode_of_ne_zero`.
* `Papers.arxiv_2103_13633.isProjective_traceCode_of_zero_of_card_eq_two`,
  `Papers.arxiv_2103_13633.hammingMinDist_euclideanDual_traceCode_of_zero_of_card_eq_two`,
  `Papers.arxiv_2103_13633.hammingMinDist_euclideanDual_traceCode_of_zero_of_two_lt_card`,
  `Papers.arxiv_2103_13633.isProjective_traceCode_of_ne_zero_of_charTwo`,
  `Papers.arxiv_2103_13633.hammingMinDist_euclideanDual_traceCode_of_ne_zero_of_charTwo`,
  `Papers.arxiv_2103_13633.hammingMinDist_euclideanDual_traceCode_of_ne_zero_of_odd`.

## Source correspondence

* `main.tex` (`arXiv:2103.13633v1`):
  * Pless second/third moment equations (Eqs. (5)–(7), `main.tex:562, 569, 575`) and
    Theorem 8 (`main.tex:557-559`): all declarations in this module.
-/

public section

namespace Papers.arxiv_2103_13633

open Finset TauCeti
open scoped BigOperators

section DualHelpers

/-- If `C` is full-length (`B₁ = 0`) and `0 < B₂`, then `C.euclideanDual` has minimum
distance `2`. -/
private lemma hammingMinDist_euclideanDual_eq_two_of_isFullLength {K ι : Type*}
    [Field K] [Finite K] [DecidableEq K] [Fintype ι] {C : LinearCode K ι}
    (hfull : C.IsFullLength)
    (hB2 : 0 < (C.euclideanDual : Set (ι → K)).weightDistribution 2) :
    (C.euclideanDual : Set (ι → K)).hammingMinDist = 2 := by
  have hB1 : (C.euclideanDual : Set (ι → K)).weightDistribution 1 = 0 :=
    LinearCode.weightDistribution_euclideanDual_one_eq_zero_of_isFullLength hfull
  erw [Set.hammingMinDist_eq_sInf_weightDistribution
    (E := C.euclideanDual.toAddSubgroup) (Set.toFinite _)]
  refine le_antisymm ?_ ?_
  · exact Nat.sInf_le ⟨by omega, hB2.ne'⟩
  · refine le_csInf ⟨2, by omega, hB2.ne'⟩ ?_
    rintro j ⟨hj0, hj_ne⟩
    by_contra hlt
    have hj1 : j = 1 := by omega
    subst hj1
    exact hj_ne hB1

/-- If `B₁ = 0`, `B₂ = 0`, and `0 < B₃`, then `C.euclideanDual` has minimum distance `3`. -/
private lemma hammingMinDist_euclideanDual_eq_three_of_dual_le_two_eq_zero {K ι : Type*}
    [Field K] [Finite K] [DecidableEq K] [Fintype ι] {C : LinearCode K ι}
    (hB1 : (C.euclideanDual : Set (ι → K)).weightDistribution 1 = 0)
    (hB2 : (C.euclideanDual : Set (ι → K)).weightDistribution 2 = 0)
    (hB3 : 0 < (C.euclideanDual : Set (ι → K)).weightDistribution 3) :
    (C.euclideanDual : Set (ι → K)).hammingMinDist = 3 := by
  erw [Set.hammingMinDist_eq_sInf_weightDistribution
    (E := C.euclideanDual.toAddSubgroup) (Set.toFinite _)]
  refine le_antisymm ?_ ?_
  · exact Nat.sInf_le ⟨by omega, hB3.ne'⟩
  · refine le_csInf ⟨3, by omega, hB3.ne'⟩ ?_
    rintro j ⟨hj0, hj_ne⟩
    by_contra hlt
    have hj12 : j = 1 ∨ j = 2 := by omega
    rcases hj12 with rfl | rfl
    · exact hj_ne hB1
    · exact hj_ne hB2

private lemma sum_range_pow_mul_weightDistribution_of_twoWeight {K ι : Type*} [Field K]
    [DecidableEq K] [Fintype ι] (C : LinearCode K ι) (r : ℕ) (hr : r ≠ 0) {w₁ w₂ : ℕ}
    (hw10 : 0 < w₁) (hw20 : 0 < w₂) (hw12 : w₁ ≠ w₂)
    (hw1n : w₁ ≤ Fintype.card ι) (hw2n : w₂ ≤ Fintype.card ι)
    (hAother : ∀ j : ℕ, j ≠ 0 → j ≠ w₁ → j ≠ w₂ → (C : Set (ι → K)).weightDistribution j = 0) :
    ∑ j ∈ Finset.range (Fintype.card ι + 1),
        (j : ℤ) ^ r * ((C : Set (ι → K)).weightDistribution j : ℤ) =
      (w₁ : ℤ) ^ r * ((C : Set (ι → K)).weightDistribution w₁ : ℤ) +
        (w₂ : ℤ) ^ r * ((C : Set (ι → K)).weightDistribution w₂ : ℤ) := by
  let m := Fintype.card ι
  have hmem0 : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
  have hmem1 : w₁ ∈ (Finset.range (m + 1)).erase 0 :=
    Finset.mem_erase.mpr ⟨hw10.ne', Finset.mem_range.mpr (by omega)⟩
  have hmem2 : w₂ ∈ ((Finset.range (m + 1)).erase 0).erase w₁ :=
    Finset.mem_erase.mpr ⟨hw12.symm,
      Finset.mem_erase.mpr ⟨hw20.ne', Finset.mem_range.mpr (by omega)⟩⟩
  rw [← Finset.add_sum_erase _ _ hmem0,
    ← Finset.add_sum_erase _ _ hmem1,
    ← Finset.add_sum_erase _ _ hmem2]
  have hrest : ∑ j ∈ (((Finset.range (m + 1)).erase 0).erase w₁).erase w₂,
      (j : ℤ) ^ r * ((C : Set (ι → K)).weightDistribution j : ℤ) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    simp only [Finset.mem_erase] at hj
    rw [hAother j hj.2.2.1 hj.2.1 hj.1, Nat.cast_zero, mul_zero]
  rw [hrest, add_zero, Nat.cast_zero, zero_pow hr, zero_mul, zero_add]

private lemma weight_le_card_of_weightDistribution_ne_zero {K ι : Type*} [Field K] [Finite K]
    [DecidableEq K] [Fintype ι] {C : LinearCode K ι} {w : ℕ}
    (hw : (C : Set (ι → K)).weightDistribution w ≠ 0) :
    w ≤ Fintype.card ι := by
  obtain ⟨x, _, hwt⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp hw
  calc w = hammingNorm x := hwt.symm
    _ ≤ Fintype.card ι := hammingNorm_le_card_fintype

/-- Second Pless power moment for a two-weight full-length code of dimension `2 * s` (`0 < s`):
`q^2 * (w₁^2 * A_{w₁} + w₂^2 * A_{w₂}) = q^{2s} * ((q - 1) * n * (q * n - n + 1) + 2 * B₂)`. -/
private lemma pless_second_moment_twoWeight {K ι : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Fintype ι] (C : LinearCode K ι) {s w₁ w₂ : ℕ}
    (hk : Module.finrank K C = 2 * s) (hfull : C.IsFullLength)
    (hw10 : 0 < w₁) (hw20 : 0 < w₂) (hw12 : w₁ ≠ w₂)
    (hw1n : w₁ ≤ Fintype.card ι) (hw2n : w₂ ≤ Fintype.card ι)
    (hAother : ∀ j : ℕ, j ≠ 0 → j ≠ w₁ → j ≠ w₂ → (C : Set (ι → K)).weightDistribution j = 0) :
    let q : ℤ := Fintype.card K
    let n : ℤ := Fintype.card ι
    q ^ 2 * ((w₁ : ℤ) ^ 2 * ((C : Set (ι → K)).weightDistribution w₁ : ℤ) +
        (w₂ : ℤ) ^ 2 * ((C : Set (ι → K)).weightDistribution w₂ : ℤ)) =
      q ^ (2 * s) * ((q - 1) * n * (q * n - n + 1) +
        2 * ((C.euclideanDual : Set (ι → K)).weightDistribution 2 : ℤ)) := by
  have hpl2 := LinearCode.card_sq_mul_sum_sq_mul_weightDistribution C
  have hB1 := LinearCode.weightDistribution_euclideanDual_one_eq_zero_of_isFullLength hfull
  rw [hk, Nat.card_eq_fintype_card, hB1, Nat.cast_zero, mul_zero, sub_zero] at hpl2
  have hsum := sum_range_pow_mul_weightDistribution_of_twoWeight C 2 (by decide)
    hw10 hw20 hw12 hw1n hw2n hAother
  dsimp only
  change (Fintype.card K : ℤ) ^ 2 *
      ∑ j ∈ Finset.range (Fintype.card ι + 1),
        (j : ℤ) ^ 2 * ((C : Set (ι → K)).weightDistribution j : ℤ) = _ at hpl2
  rw [hsum] at hpl2
  exact hpl2

/-- Third Pless power moment for a projective two-weight code of dimension `2 * s`:
`q^3 * (w₁^3 * A_{w₁} + w₂^3 * A_{w₂}) =
q^{2s} * ((q - 1) n (q^2 n^2 - 2 q n^2 + 3 q n - q + n^2 - 3 n + 2) - 6 B₃)`. -/
private lemma pless_third_moment_twoWeight_of_dual_eq_zero {K ι : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Fintype ι] (C : LinearCode K ι) {s w₁ w₂ : ℕ}
    (hk : Module.finrank K C = 2 * s)
    (hB1 : (C.euclideanDual : Set (ι → K)).weightDistribution 1 = 0)
    (hB2 : (C.euclideanDual : Set (ι → K)).weightDistribution 2 = 0)
    (hw10 : 0 < w₁) (hw20 : 0 < w₂) (hw12 : w₁ ≠ w₂)
    (hw1n : w₁ ≤ Fintype.card ι) (hw2n : w₂ ≤ Fintype.card ι)
    (hAother : ∀ j : ℕ, j ≠ 0 → j ≠ w₁ → j ≠ w₂ → (C : Set (ι → K)).weightDistribution j = 0) :
    let q : ℤ := Fintype.card K
    let n : ℤ := Fintype.card ι
    q ^ 3 * ((w₁ : ℤ) ^ 3 * ((C : Set (ι → K)).weightDistribution w₁ : ℤ) +
        (w₂ : ℤ) ^ 3 * ((C : Set (ι → K)).weightDistribution w₂ : ℤ)) =
      q ^ (2 * s) * ((q - 1) * n *
          (q ^ 2 * n ^ 2 - 2 * q * n ^ 2 + 3 * q * n - q + n ^ 2 - 3 * n + 2) -
        6 * ((C.euclideanDual : Set (ι → K)).weightDistribution 3 : ℤ)) := by
  have hpl3 := LinearCode.card_cube_mul_sum_cube_mul_weightDistribution_of_dual_eq_zero C hB1 hB2
  rw [hk, Nat.card_eq_fintype_card] at hpl3
  have hsum := sum_range_pow_mul_weightDistribution_of_twoWeight C 3 (by decide)
    hw10 hw20 hw12 hw1n hw2n hAother
  dsimp only
  change (Fintype.card K : ℤ) ^ 3 *
      ∑ j ∈ Finset.range (Fintype.card ι + 1),
        (j : ℤ) ^ 3 * ((C : Set (ι → K)).weightDistribution j : ℤ) = _ at hpl3
  rw [hsum] at hpl3
  exact hpl3

end DualHelpers

/-! ### Theorem 8: Dimension, Projectivity, and Dual Minimum Distance -/

section TheoremTwo

/-- Dimension of `(traceCode K E s 0).euclideanDual` is `(q^s + 1)(q^{s-1} - 1) - 2s` (`1 < s`). -/
theorem finrank_euclideanDual_traceCode_of_zero {K E : Type*} [Field K] [Fintype K]
    [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 1 < s) [Fintype (DefiningCoord K E s 0)] :
    Module.finrank K (traceCode K E s 0).euclideanDual =
      (Fintype.card K ^ s + 1) * (Fintype.card K ^ (s - 1) - 1) - 2 * s := by
  have := Fintype.ofFinite E
  have hsum := Submodule.finrank_add_finrank_euclideanDual (traceCode K E s 0)
  rw [finrank_traceCode_of_zero hm hs, card_definingCoord_of_zero hm (by omega)] at hsum
  omega

/-- Dimension of `(traceCode K E s c).euclideanDual` is `q^{s-1}(q^s + 1) - 2s`
(`c ≠ 0`, `0 < s`). -/
theorem finrank_euclideanDual_traceCode_of_ne_zero {K E : Type*} [Field K] [Fintype K]
    [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 0 < s) {c : K} (hc : c ≠ 0)
    [Fintype (DefiningCoord K E s c)] :
    Module.finrank K (traceCode K E s c).euclideanDual =
      Fintype.card K ^ (s - 1) * (Fintype.card K ^ s + 1) - 2 * s := by
  have := Fintype.ofFinite E
  have hsum := Submodule.finrank_add_finrank_euclideanDual (traceCode K E s c)
  rw [finrank_traceCode_of_ne_zero hm hs hc, card_definingCoord_of_ne_zero hm hs hc] at hsum
  omega

private lemma int_pow_splits (q s : ℕ) (hs : 0 < s) :
    (q : ℤ) ^ s = (q : ℤ) ^ (s - 1) * (q : ℤ) ∧
      (q : ℤ) ^ (2 * s - 2) = (q : ℤ) ^ (s - 1) * (q : ℤ) ^ (s - 1) ∧
      (q : ℤ) ^ (2 * s) = (q : ℤ) ^ 2 * (q : ℤ) ^ (2 * s - 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← pow_succ]; congr 1; omega
  · rw [← pow_add]; congr 1; omega
  · rw [← pow_add]; congr 1; omega

private lemma alg_case1_B2 {Q a b c d B2 : ℤ}
    (hb : b = a * Q) (hc : c = a * a) (hd : d = Q ^ 2 * c)
    (hpl : Q ^ 2 * (((c - a) * (Q - 1)) ^ 2 * ((b + 1) * (b - a)) +
        (c * (Q - 1)) ^ 2 * ((b + 1) * (a - 1))) =
      d * ((Q - 1) * ((b + 1) * (a - 1)) * (Q * ((b + 1) * (a - 1)) - (b + 1) * (a - 1) + 1) +
        2 * B2)) :
    d * (2 * B2) = d * ((Q - 1) * (Q - 2) * (b + 1) * (a - 1)) := by
  subst hd hc hb
  linear_combination -hpl

/-- **Theorem 8 (Case 1 formula for `B₂`)**: for `c = 0` and `1 < s`,
`2 * B₂ = (q - 1)(q - 2)(q^s + 1)(q^{s-1} - 1)`. -/
private lemma two_mul_dual_weightDistribution_two_of_zero {K E : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 1 < s) [Fintype (DefiningCoord K E s 0)] :
    let q := Fintype.card K
    2 * ((traceCode K E s 0).euclideanDual : Set (DefiningCoord K E s 0 → K)).weightDistribution 2 =
      (q - 1) * (q - 2) * (q ^ s + 1) * (q ^ (s - 1) - 1) := by
  have := Fintype.ofFinite E
  dsimp only
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  let w₁ := (q ^ (2 * s - 2) - q ^ (s - 1)) * (q - 1)
  let w₂ := q ^ (2 * s - 2) * (q - 1)
  have hsub_lt : q ^ (2 * s - 2) - q ^ (s - 1) < q ^ (2 * s - 2) :=
    Nat.sub_lt (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hw10 : 0 < w₁ :=
    Nat.mul_pos (Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hq (by omega))) (by omega)
  have hw20 : 0 < w₂ := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  have hw12 : w₁ ≠ w₂ := (Nat.mul_lt_mul_of_pos_right hsub_lt (by omega)).ne
  have hwd := weightDistribution_traceCode_of_zero hm hs
  dsimp only at hwd
  change (traceCode K E s 0 : Set (DefiningCoord K E s 0 → K)).weightDistribution 0 = 1 ∧
    (traceCode K E s 0 : Set (DefiningCoord K E s 0 → K)).weightDistribution w₁ =
      (q ^ s + 1) * (q ^ s - q ^ (s - 1)) ∧
    (traceCode K E s 0 : Set (DefiningCoord K E s 0 → K)).weightDistribution w₂ =
      (q ^ s + 1) * (q ^ (s - 1) - 1) ∧
    (∀ j : ℕ, j ≠ 0 → j ≠ w₁ → j ≠ w₂ →
      (traceCode K E s 0 : Set (DefiningCoord K E s 0 → K)).weightDistribution j = 0) at hwd
  have hw1n : w₁ ≤ Fintype.card (DefiningCoord K E s 0) := by
    obtain ⟨x, _, hwt⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp (by
      rw [hwd.2.1]
      exact (Nat.mul_pos (by omega) (Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hq (by omega)))).ne')
    calc w₁ = hammingNorm x := hwt.symm
      _ ≤ Fintype.card (DefiningCoord K E s 0) := hammingNorm_le_card_fintype
  have hw2n : w₂ ≤ Fintype.card (DefiningCoord K E s 0) := by
    obtain ⟨x, _, hwt⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp (by
      rw [hwd.2.2.1]
      exact (Nat.mul_pos (by omega) (Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) hq))).ne')
    calc w₂ = hammingNorm x := hwt.symm
      _ ≤ Fintype.card (DefiningCoord K E s 0) := hammingNorm_le_card_fintype
  have hpl2 := pless_second_moment_twoWeight (traceCode K E s 0)
    (finrank_traceCode_of_zero hm hs) (isFullLength_traceCode s 0)
    hw10 hw20 hw12 hw1n hw2n hwd.2.2.2
  dsimp only at hpl2
  rw [hwd.2.1, hwd.2.2.1, card_definingCoord_of_zero hm (by omega)] at hpl2
  change (q : ℤ) ^ 2 *
      ((w₁ : ℤ) ^ 2 * ((q ^ s + 1) * (q ^ s - q ^ (s - 1)) : ℕ) +
        (w₂ : ℤ) ^ 2 * ((q ^ s + 1) * (q ^ (s - 1) - 1) : ℕ)) =
    (q : ℤ) ^ (2 * s) *
      (((q : ℤ) - 1) * ((q ^ s + 1) * (q ^ (s - 1) - 1) : ℕ) *
          ((q : ℤ) * ((q ^ s + 1) * (q ^ (s - 1) - 1) : ℕ) -
            ((q ^ s + 1) * (q ^ (s - 1) - 1) : ℕ) + 1) +
        2 * (((traceCode K E s 0).euclideanDual :
          Set (DefiningCoord K E s 0 → K)).weightDistribution 2 : ℤ)) at hpl2
  have hle_w1 : q ^ (s - 1) ≤ q ^ (2 * s - 2) := Nat.pow_le_pow_right hq.le (by omega)
  have hle_aw1 : q ^ (s - 1) ≤ q ^ s := Nat.pow_le_pow_right hq.le (by omega)
  have hle_aw2 : 1 ≤ q ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
  have hint :
      ((2 * ((traceCode K E s 0).euclideanDual :
        Set (DefiningCoord K E s 0 → K)).weightDistribution 2 : ℕ) : ℤ) =
      (((q - 1) * (q - 2) * (q ^ s + 1) * (q ^ (s - 1) - 1) : ℕ) : ℤ) := by
    zify [hq.le, (by omega : 2 ≤ q), hle_w1, hle_aw1, hle_aw2] at hpl2 ⊢
    dsimp only [w₁, w₂] at hpl2
    push_cast [hq.le, hle_w1] at hpl2
    obtain ⟨hb, hc_pow, hd⟩ := int_pow_splits q s (by omega)
    have hq2s_ne : ((q : ℤ) ^ (2 * s)) ≠ 0 := pow_ne_zero _ (by omega)
    exact mul_left_cancel₀ hq2s_ne (alg_case1_B2 hb hc_pow hd hpl2)
  exact Nat.cast_injective hint

private lemma alg_case1_B3_q2 {a s1 s0 sp1 c23 c22 d20 t34 B3 : ℤ}
    (hs1 : s1 = 2 * a) (hs0 : s0 = 4 * a) (hsp1 : sp1 = 8 * a)
    (hc23 : c23 = 2 * a * a) (hc22 : c22 = 4 * a * a) (hd20 : d20 = 16 * a * a)
    (ht34 : t34 = 4 * a * a * a)
    (hpl : (2 : ℤ) ^ 3 * (((c22 - s1) * (2 - 1)) ^ 3 * ((s0 + 1) * (s0 - s1)) +
        (c22 * (2 - 1)) ^ 3 * ((s0 + 1) * (s1 - 1))) =
      d20 * ((2 - 1) * ((s0 + 1) * (s1 - 1)) *
          ((2 : ℤ) ^ 2 * ((s0 + 1) * (s1 - 1)) ^ 2 - 2 * 2 * ((s0 + 1) * (s1 - 1)) ^ 2 +
            3 * 2 * ((s0 + 1) * (s1 - 1)) - 2 + ((s0 + 1) * (s1 - 1)) ^ 2 -
            3 * ((s0 + 1) * (s1 - 1)) + 2) -
        6 * B3)) :
    c23 * (3 * B3) = c23 * (t34 * (s0 - 3) - a * (sp1 - 3) + 1) := by
  subst ht34 hd20 hc22 hc23 hsp1 hs0 hs1
  refine mul_left_cancel₀ (by norm_num : (16 : ℤ) ≠ 0) ?_
  linear_combination hpl

/-- **Theorem 8 (Case 1 projectivity, `q = 2`, `s ≥ 3`, `c = 0`)**:
`traceCode K E s 0` is projective when `Fintype.card K = 2` and `3 ≤ s`. -/
theorem isProjective_traceCode_of_zero_of_card_eq_two {K E : Type*} [Field K] [Fintype K]
    [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 3 ≤ s) (hq2 : Fintype.card K = 2) :
    (traceCode K E s 0).IsProjective := by
  classical
  have := Fintype.ofFinite (DefiningCoord K E s 0)
  rw [← LinearCode.weightDistribution_euclideanDual_le_two_eq_zero_iff_isProjective]
  refine ⟨LinearCode.weightDistribution_euclideanDual_one_eq_zero_of_isFullLength
    (isFullLength_traceCode s 0), ?_⟩
  have hB2 := two_mul_dual_weightDistribution_two_of_zero hm (by omega : 1 < s)
  dsimp only at hB2
  rw [hq2] at hB2
  omega

/-- **Theorem 8 (Case 1 dual minimum distance, `q = 2`, `s ≥ 3`, `c = 0`)**:
`(traceCode K E s 0).euclideanDual` has minimum Hamming distance `3`. -/
theorem hammingMinDist_euclideanDual_traceCode_of_zero_of_card_eq_two {K E : Type*} [Field K]
    [Fintype K] [DecidableEq K] [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 3 ≤ s) (hq2 : Fintype.card K = 2)
    [Fintype (DefiningCoord K E s 0)] :
    ((traceCode K E s 0).euclideanDual : Set (DefiningCoord K E s 0 → K)).hammingMinDist = 3 := by
  have := Fintype.ofFinite E
  let D0 : Set (DefiningCoord K E s 0 → K) := (traceCode K E s 0).euclideanDual
  have hB1 : D0.weightDistribution 1 = 0 :=
    LinearCode.weightDistribution_euclideanDual_one_eq_zero_of_isFullLength
      (isFullLength_traceCode (K := K) (E := E) s 0)
  have hB2 : D0.weightDistribution 2 = 0 := by
    have h := two_mul_dual_weightDistribution_two_of_zero hm (by omega : 1 < s)
    dsimp only at h
    rw [hq2] at h
    simp only [Nat.sub_self, mul_zero, zero_mul] at h
    change 2 * D0.weightDistribution 2 = 0 at h
    omega
  let w₁ := (2 ^ (2 * s - 2) - 2 ^ (s - 1)) * (2 - 1)
  let w₂ := 2 ^ (2 * s - 2) * (2 - 1)
  have hsub_lt : 2 ^ (2 * s - 2) - 2 ^ (s - 1) < 2 ^ (2 * s - 2) :=
    Nat.sub_lt (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hw10 : 0 < w₁ :=
    Nat.mul_pos (Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))) (by omega)
  have hw20 : 0 < w₂ := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  have hw12 : w₁ ≠ w₂ := (Nat.mul_lt_mul_of_pos_right hsub_lt (by omega)).ne
  have hwd := weightDistribution_traceCode_of_zero hm (by omega : 1 < s)
  dsimp only at hwd
  rw [hq2] at hwd
  change (traceCode K E s 0 : Set (DefiningCoord K E s 0 → K)).weightDistribution 0 = 1 ∧
    (traceCode K E s 0 : Set (DefiningCoord K E s 0 → K)).weightDistribution w₁ =
      (2 ^ s + 1) * (2 ^ s - 2 ^ (s - 1)) ∧
    (traceCode K E s 0 : Set (DefiningCoord K E s 0 → K)).weightDistribution w₂ =
      (2 ^ s + 1) * (2 ^ (s - 1) - 1) ∧
    (∀ j : ℕ, j ≠ 0 → j ≠ w₁ → j ≠ w₂ →
      (traceCode K E s 0 : Set (DefiningCoord K E s 0 → K)).weightDistribution j = 0) at hwd
  have hw1n : w₁ ≤ Fintype.card (DefiningCoord K E s 0) := by
    obtain ⟨x, _, hwt⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp (by
      rw [hwd.2.1]
      exact (Nat.mul_pos (Nat.succ_pos _)
        (Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)))).ne')
    calc w₁ = hammingNorm x := hwt.symm
      _ ≤ Fintype.card (DefiningCoord K E s 0) := hammingNorm_le_card_fintype
  have hw2n : w₂ ≤ Fintype.card (DefiningCoord K E s 0) := by
    obtain ⟨x, _, hwt⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp (by
      rw [hwd.2.2.1]
      exact (Nat.mul_pos (Nat.succ_pos _)
        (Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by decide : 1 < 2)))).ne')
    calc w₂ = hammingNorm x := hwt.symm
      _ ≤ Fintype.card (DefiningCoord K E s 0) := hammingNorm_le_card_fintype
  have hpl3 := pless_third_moment_twoWeight_of_dual_eq_zero (traceCode K E s 0)
    (finrank_traceCode_of_zero hm (by omega : 1 < s)) hB1 hB2 hw10 hw20 hw12 hw1n hw2n hwd.2.2.2
  dsimp only at hpl3
  rw [hwd.2.1, hwd.2.2.1, card_definingCoord_of_zero hm (by omega), hq2] at hpl3
  push_cast at hpl3
  have hle_w1 : 2 ^ (s - 1) ≤ 2 ^ (2 * s - 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hle_aw1 : 2 ^ (s - 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) (by omega)
  have hle_aw2 : 1 ≤ 2 ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
  zify [hle_w1, hle_aw1, hle_aw2] at hpl3
  dsimp only [w₁, w₂] at hpl3
  push_cast [hle_w1] at hpl3
  have hs1 : (2 : ℤ) ^ (s - 1) = 2 * (2 : ℤ) ^ (s - 2) := by
    have : s - 1 = 1 + (s - 2) := by omega
    rw [this, pow_add]; ring
  have hs0 : (2 : ℤ) ^ s = 4 * (2 : ℤ) ^ (s - 2) := by
    have : s = 2 + (s - 2) := by omega
    conv_lhs => rw [this, pow_add]
    ring
  have hsp1 : (2 : ℤ) ^ (s + 1) = 8 * (2 : ℤ) ^ (s - 2) := by
    have : s + 1 = 3 + (s - 2) := by omega
    conv_lhs => rw [this, pow_add]
    ring
  have hc23 : (2 : ℤ) ^ (2 * s - 3) = 2 * (2 : ℤ) ^ (s - 2) * (2 : ℤ) ^ (s - 2) := by
    have : 2 * s - 3 = 1 + (s - 2) + (s - 2) := by omega
    conv_lhs => rw [this, pow_add, pow_add]
    ring
  have hc22 : (2 : ℤ) ^ (2 * s - 2) = 4 * (2 : ℤ) ^ (s - 2) * (2 : ℤ) ^ (s - 2) := by
    have : 2 * s - 2 = 2 + (s - 2) + (s - 2) := by omega
    conv_lhs => rw [this, pow_add, pow_add]
    ring
  have hd20 : (2 : ℤ) ^ (2 * s) = 16 * (2 : ℤ) ^ (s - 2) * (2 : ℤ) ^ (s - 2) := by
    have : 2 * s = 4 + (s - 2) + (s - 2) := by omega
    conv_lhs => rw [this, pow_add, pow_add]
    ring
  have ht34 : (2 : ℤ) ^ (3 * s - 4) =
      4 * (2 : ℤ) ^ (s - 2) * (2 : ℤ) ^ (s - 2) * (2 : ℤ) ^ (s - 2) := by
    have : 3 * s - 4 = 2 + (s - 2) + (s - 2) + (s - 2) := by omega
    conv_lhs => rw [this, pow_add, pow_add, pow_add]
    ring
  have h2s3_ne : ((2 : ℤ) ^ (2 * s - 3)) ≠ 0 := pow_ne_zero _ (by omega)
  have h3B3 : 3 * (D0.weightDistribution 3 : ℤ) =
      (2 : ℤ) ^ (3 * s - 4) * ((2 : ℤ) ^ s - 3) -
        (2 : ℤ) ^ (s - 2) * ((2 : ℤ) ^ (s + 1) - 3) + 1 :=
    mul_left_cancel₀ h2s3_ne (alg_case1_B3_q2 hs1 hs0 hsp1 hc23 hc22 hd20 ht34 hpl3)
  have hB3_pos : 0 < D0.weightDistribution 3 := by
    have h1 : (8 : ℤ) ≤ (2 : ℤ) ^ s := by
      have : (2 : ℤ) ^ (3 : ℕ) ≤ (2 : ℤ) ^ s := pow_le_pow_right₀ (by omega) hs
      norm_num at this ⊢; exact this
    have h2 : (2 : ℤ) ^ (s - 2) * ((2 : ℤ) ^ (s + 1) - 3) < (2 : ℤ) ^ (2 * s - 1) := by
      have hlt : (2 : ℤ) ^ (s + 1) - 3 < (2 : ℤ) ^ (s + 1) := by omega
      have hpos : (0 : ℤ) < (2 : ℤ) ^ (s - 2) := by positivity
      calc (2 : ℤ) ^ (s - 2) * ((2 : ℤ) ^ (s + 1) - 3)
          < (2 : ℤ) ^ (s - 2) * (2 : ℤ) ^ (s + 1) := mul_lt_mul_of_pos_left hlt hpos
        _ = (2 : ℤ) ^ (2 * s - 1) := by rw [← pow_add]; congr 1; omega
    have h3 : (2 : ℤ) ^ (2 * s - 1) ≤ (2 : ℤ) ^ (3 * s - 4) :=
      pow_le_pow_right₀ (by omega) (by omega)
    have hpos3s : (0 : ℤ) < (2 : ℤ) ^ (3 * s - 4) := by positivity
    have h3B3_pos : (0 : ℤ) < 3 * (D0.weightDistribution 3 : ℤ) := by
      rw [h3B3]
      have hmul : (2 : ℤ) ^ (2 * s - 1) < (2 : ℤ) ^ (3 * s - 4) * ((2 : ℤ) ^ s - 3) := by
        have : (2 : ℤ) ^ (2 * s - 1) < ((2 : ℤ) ^ s - 3) * (2 : ℤ) ^ (3 * s - 4) :=
          calc (2 : ℤ) ^ (2 * s - 1) ≤ (2 : ℤ) ^ (3 * s - 4) := h3
            _ = 1 * (2 : ℤ) ^ (3 * s - 4) := (one_mul _).symm
            _ < ((2 : ℤ) ^ s - 3) * (2 : ℤ) ^ (3 * s - 4) :=
              mul_lt_mul_of_pos_right (by omega) hpos3s
        linarith
      linarith
    omega
  exact hammingMinDist_euclideanDual_eq_three_of_dual_le_two_eq_zero hB1 hB2 hB3_pos

/-- **Theorem 8 (Case 2 dual minimum distance, `q > 2`, `s > 1`, `c = 0`)**:
`(traceCode K E s 0).euclideanDual` has minimum Hamming distance `2`. -/
theorem hammingMinDist_euclideanDual_traceCode_of_zero_of_two_lt_card {K E : Type*} [Field K]
    [Fintype K] [DecidableEq K] [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 1 < s) (hq : 2 < Fintype.card K)
    [Fintype (DefiningCoord K E s 0)] :
    ((traceCode K E s 0).euclideanDual : Set (DefiningCoord K E s 0 → K)).hammingMinDist = 2 := by
  have hB2 := two_mul_dual_weightDistribution_two_of_zero hm hs
  dsimp only at hB2
  have hpos : 0 < (Fintype.card K - 1) * (Fintype.card K - 2) *
      (Fintype.card K ^ s + 1) * (Fintype.card K ^ (s - 1) - 1) := by
    have h1 : 0 < Fintype.card K - 1 := by omega
    have h2 : 0 < Fintype.card K - 2 := by omega
    have h3 : 0 < Fintype.card K ^ s + 1 := by positivity
    have h4 : 0 < Fintype.card K ^ (s - 1) - 1 :=
      Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by omega))
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 h2) h3) h4
  exact hammingMinDist_euclideanDual_eq_two_of_isFullLength
    (isFullLength_traceCode s 0) (by omega)

private lemma charTwo_weights_le_card_definingCoord {K E : Type*} [Field K] [Fintype K]
    [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 0 < s) (hchar2 : ringChar K = 2)
    {c : K} (hc : c ≠ 0) [Fintype (DefiningCoord K E s c)] :
    let q := Fintype.card K
    q ^ (2 * s - 2) * (q - 1) ≤ Fintype.card (DefiningCoord K E s c) ∧
      q ^ (2 * s - 2) * (q - 1) + q ^ (s - 1) ≤ Fintype.card (DefiningCoord K E s c) := by
  classical
  have := Fintype.ofFinite E
  dsimp only
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  have hwd := weightDistribution_traceCode_of_ne_zero_of_charTwo hm hs hchar2 hc
  dsimp only at hwd
  refine ⟨?_, ?_⟩
  · rw [card_definingCoord_of_ne_zero hm hs hc]
    change q ^ (2 * s - 2) * (q - 1) ≤ q ^ (s - 1) * (q ^ s + 1)
    zify [hq.le]
    have h1 : (q : ℤ) ^ (2 * s - 2) * (q : ℤ) = (q : ℤ) ^ s * (q : ℤ) ^ (s - 1) := by
      by_cases hs1 : s = 1
      · subst hs1; simp
      · rw [← pow_succ, ← pow_add]; congr 1; omega
    have h2 : (q : ℤ) ^ (s - 1) ≤ (q : ℤ) ^ (2 * s - 2) :=
      pow_le_pow_right₀ (by omega) (by omega)
    have hpos1 : (0 : ℤ) ≤ (q : ℤ) ^ (s - 1) := by positivity
    have hpos2 : (0 : ℤ) ≤ (q : ℤ) ^ (2 * s - 2) := by positivity
    nlinarith
  · exact weight_le_card_of_weightDistribution_ne_zero (C := traceCode K E s c) (by
      rw [hwd.2.2.1]
      exact (Nat.mul_pos (by omega) (Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hq (by omega)))).ne')

private lemma alg_case3_B2 {Q a b c d B2 : ℤ}
    (hb : b = a * Q) (hc : c = a * a) (hd : d = Q ^ 2 * c)
    (hpl : Q ^ 2 * ((c * (Q - 1)) ^ 2 * ((b + 1) * (a - 1)) +
        (c * (Q - 1) + a) ^ 2 * ((b + 1) * (b - a))) =
      d * ((Q - 1) * (a * (b + 1)) * (Q * (a * (b + 1)) - a * (b + 1) + 1) + 2 * B2)) :
    d * (2 * B2) = 0 := by
  subst hd hc hb
  linear_combination -hpl

private lemma alg_case3_B3 {Q a b c d B3 : ℤ}
    (hb : b = a * Q) (hc : c = a * a) (hd : d = Q ^ 2 * c)
    (hpl : Q ^ 3 * ((c * (Q - 1)) ^ 3 * ((b + 1) * (a - 1)) +
        (c * (Q - 1) + a) ^ 3 * ((b + 1) * (b - a))) =
      d * ((Q - 1) * (a * (b + 1)) *
          (Q ^ 2 * (a * (b + 1)) ^ 2 - 2 * Q * (a * (b + 1)) ^ 2 +
            3 * Q * (a * (b + 1)) - Q + (a * (b + 1)) ^ 2 - 3 * (a * (b + 1)) + 2) -
        6 * B3)) :
    d * (6 * B3) =
      d * (a * (b + 1) * (Q - 1) * (a * (2 * Q - 3) + c * (Q - 1) ^ 2 + 2 - Q)) := by
  subst hd hc hb
  linear_combination hpl

private lemma alg_case3_B3_factor_pos {Q a c : ℤ} (hQ : 2 ≤ Q) (ha : 1 ≤ a) (hc : c = a * a) :
    0 < a * (2 * Q - 3) + c * (Q - 1) ^ 2 + 2 - Q := by
  subst hc
  nlinarith

private lemma alg_case4_B2 {Q a b c d e B2 : ℤ}
    (hb : b = a * Q) (hc : c = a * a) (hd : d = Q ^ 2 * c) (he : e = Q * c)
    (hpl : Q ^ 2 * ((c * (Q - 1) + (c * (Q - 1) + 2 * a)) * (e * (Q - 1) * (a * (b + 1))) -
        (c * (Q - 1)) * (c * (Q - 1) + 2 * a) * (d - 1)) =
      d * ((Q - 1) * (a * (b + 1)) * (Q * (a * (b + 1)) - a * (b + 1) + 1) + 2 * B2)) :
    d * (2 * B2) = d * (a * (Q - 1) * (b + 1)) := by
  subst he hd hc hb
  linear_combination -hpl

/-- **Theorem 8 (Case 3 formula for `B₂`)**: for `c ≠ 0`, even `q`, and `0 < s`, `B₂ = 0`. -/
private lemma dual_weightDistribution_two_eq_zero_of_ne_zero_of_charTwo {K E : Type*} [Field K]
    [Finite K] [DecidableEq K] [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 0 < s) (hchar2 : ringChar K = 2)
    {c : K} (hc : c ≠ 0) [Fintype (DefiningCoord K E s c)] :
    ((traceCode K E s c).euclideanDual :
      Set (DefiningCoord K E s c → K)).weightDistribution 2 = 0 := by
  have := Fintype.ofFinite K
  have := Fintype.ofFinite E
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  let w₁ := q ^ (2 * s - 2) * (q - 1)
  let w₂ := q ^ (2 * s - 2) * (q - 1) + q ^ (s - 1)
  have hw10 : 0 < w₁ := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  have hw20 : 0 < w₂ := by positivity
  have hw12 : w₁ ≠ w₂ := by
    have : 0 < q ^ (s - 1) := Nat.pow_pos (by omega)
    omega
  have hwd := weightDistribution_traceCode_of_ne_zero_of_charTwo hm hs hchar2 hc
  dsimp only at hwd
  change (traceCode K E s c : Set (DefiningCoord K E s c → K)).weightDistribution 0 = 1 ∧
    (traceCode K E s c : Set (DefiningCoord K E s c → K)).weightDistribution w₁ =
      (q ^ s + 1) * (q ^ (s - 1) - 1) ∧
    (traceCode K E s c : Set (DefiningCoord K E s c → K)).weightDistribution w₂ =
      (q ^ s + 1) * (q ^ s - q ^ (s - 1)) ∧
    (∀ j : ℕ, j ≠ 0 → j ≠ w₁ → j ≠ w₂ →
      (traceCode K E s c : Set (DefiningCoord K E s c → K)).weightDistribution j = 0) at hwd
  obtain ⟨hw1n, hw2n⟩ := charTwo_weights_le_card_definingCoord hm hs hchar2 hc
  have hpl2 := pless_second_moment_twoWeight (traceCode K E s c)
    (finrank_traceCode_of_ne_zero hm hs hc) (isFullLength_traceCode s c)
    hw10 hw20 hw12 hw1n hw2n hwd.2.2.2
  dsimp only at hpl2
  rw [hwd.2.1, hwd.2.2.1, card_definingCoord_of_ne_zero hm hs hc] at hpl2
  change (q : ℤ) ^ 2 *
      ((w₁ : ℤ) ^ 2 * ((q ^ s + 1) * (q ^ (s - 1) - 1) : ℕ) +
        (w₂ : ℤ) ^ 2 * ((q ^ s + 1) * (q ^ s - q ^ (s - 1)) : ℕ)) =
    (q : ℤ) ^ (2 * s) *
      (((q : ℤ) - 1) * (q ^ (s - 1) * (q ^ s + 1) : ℕ) *
          ((q : ℤ) * (q ^ (s - 1) * (q ^ s + 1) : ℕ) - (q ^ (s - 1) * (q ^ s + 1) : ℕ) + 1) +
        2 * (((traceCode K E s c).euclideanDual :
          Set (DefiningCoord K E s c → K)).weightDistribution 2 : ℤ)) at hpl2
  have hle_aw1 : 1 ≤ q ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
  have hle_aw2 : q ^ (s - 1) ≤ q ^ s := Nat.pow_le_pow_right hq.le (by omega)
  zify [hq.le, hle_aw1, hle_aw2] at hpl2
  dsimp only [w₁, w₂] at hpl2
  push_cast [hq.le] at hpl2
  obtain ⟨hb, hc_pow, hd⟩ := int_pow_splits q s (by omega)
  have hq2s_ne : ((q : ℤ) ^ (2 * s)) ≠ 0 := pow_ne_zero _ (by omega)
  have h2B2 := alg_case3_B2 hb hc_pow hd hpl2
  have hB2z :
      (((traceCode K E s c).euclideanDual :
        Set (DefiningCoord K E s c → K)).weightDistribution 2 : ℤ) = 0 := by
    have := mul_left_cancel₀ hq2s_ne (h2B2.trans (mul_zero _).symm)
    omega
  exact Nat.cast_injective hB2z

/-- **Theorem 8 (Case 3 projectivity, `c ≠ 0`, even `q`, `0 < s`)**:
`traceCode K E s c` is projective whenever `c ≠ 0`, `ringChar K = 2`, and `0 < s`. -/
theorem isProjective_traceCode_of_ne_zero_of_charTwo {K E : Type*} [Field K] [Finite K]
    [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 0 < s) (hchar2 : ringChar K = 2)
    {c : K} (hc : c ≠ 0) :
    (traceCode K E s c).IsProjective := by
  classical
  have := Fintype.ofFinite K
  have := Fintype.ofFinite (DefiningCoord K E s c)
  rw [← LinearCode.weightDistribution_euclideanDual_le_two_eq_zero_iff_isProjective]
  exact ⟨LinearCode.weightDistribution_euclideanDual_one_eq_zero_of_isFullLength
      (isFullLength_traceCode s c),
    dual_weightDistribution_two_eq_zero_of_ne_zero_of_charTwo hm hs hchar2 hc⟩

/-- **Theorem 8 (Case 3 dual minimum distance, `c ≠ 0`, even `q`, `0 < s`)**:
`(traceCode K E s c).euclideanDual` has minimum Hamming distance `3`. -/
theorem hammingMinDist_euclideanDual_traceCode_of_ne_zero_of_charTwo {K E : Type*} [Field K]
    [Finite K] [DecidableEq K] [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 0 < s) (hchar2 : ringChar K = 2)
    {c : K} (hc : c ≠ 0) [Fintype (DefiningCoord K E s c)] :
    ((traceCode K E s c).euclideanDual : Set (DefiningCoord K E s c → K)).hammingMinDist = 3 := by
  classical
  have := Fintype.ofFinite K
  have := Fintype.ofFinite E
  let Dc : Set (DefiningCoord K E s c → K) := (traceCode K E s c).euclideanDual
  have hB1 : Dc.weightDistribution 1 = 0 :=
    LinearCode.weightDistribution_euclideanDual_one_eq_zero_of_isFullLength
      (isFullLength_traceCode (K := K) (E := E) s c)
  have hB2 : Dc.weightDistribution 2 = 0 :=
    dual_weightDistribution_two_eq_zero_of_ne_zero_of_charTwo hm hs hchar2 hc
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  let w₁ := q ^ (2 * s - 2) * (q - 1)
  let w₂ := q ^ (2 * s - 2) * (q - 1) + q ^ (s - 1)
  have hw10 : 0 < w₁ := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  have hw20 : 0 < w₂ := by positivity
  have hw12 : w₁ ≠ w₂ := by
    have : 0 < q ^ (s - 1) := Nat.pow_pos (by omega)
    omega
  have hwd := weightDistribution_traceCode_of_ne_zero_of_charTwo hm hs hchar2 hc
  dsimp only at hwd
  change (traceCode K E s c : Set (DefiningCoord K E s c → K)).weightDistribution 0 = 1 ∧
    (traceCode K E s c : Set (DefiningCoord K E s c → K)).weightDistribution w₁ =
      (q ^ s + 1) * (q ^ (s - 1) - 1) ∧
    (traceCode K E s c : Set (DefiningCoord K E s c → K)).weightDistribution w₂ =
      (q ^ s + 1) * (q ^ s - q ^ (s - 1)) ∧
    (∀ j : ℕ, j ≠ 0 → j ≠ w₁ → j ≠ w₂ →
      (traceCode K E s c : Set (DefiningCoord K E s c → K)).weightDistribution j = 0) at hwd
  obtain ⟨hw1n, hw2n⟩ := charTwo_weights_le_card_definingCoord hm hs hchar2 hc
  have hpl3 := pless_third_moment_twoWeight_of_dual_eq_zero (traceCode K E s c)
    (finrank_traceCode_of_ne_zero hm hs hc) hB1 hB2 hw10 hw20 hw12 hw1n hw2n hwd.2.2.2
  dsimp only at hpl3
  rw [hwd.2.1, hwd.2.2.1, card_definingCoord_of_ne_zero hm hs hc] at hpl3
  change (q : ℤ) ^ 3 *
      ((w₁ : ℤ) ^ 3 * ((q ^ s + 1) * (q ^ (s - 1) - 1) : ℕ) +
        (w₂ : ℤ) ^ 3 * ((q ^ s + 1) * (q ^ s - q ^ (s - 1)) : ℕ)) =
    (q : ℤ) ^ (2 * s) *
      (((q : ℤ) - 1) * (q ^ (s - 1) * (q ^ s + 1) : ℕ) *
          ((q : ℤ) ^ 2 * (q ^ (s - 1) * (q ^ s + 1) : ℕ) ^ 2 -
            2 * (q : ℤ) * (q ^ (s - 1) * (q ^ s + 1) : ℕ) ^ 2 +
            3 * (q : ℤ) * (q ^ (s - 1) * (q ^ s + 1) : ℕ) - (q : ℤ) +
            (q ^ (s - 1) * (q ^ s + 1) : ℕ) ^ 2 -
            3 * (q ^ (s - 1) * (q ^ s + 1) : ℕ) + 2) -
        6 * (Dc.weightDistribution 3 : ℤ)) at hpl3
  have hle_aw1 : 1 ≤ q ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
  have hle_aw2 : q ^ (s - 1) ≤ q ^ s := Nat.pow_le_pow_right hq.le (by omega)
  zify [hq.le, hle_aw1, hle_aw2] at hpl3
  dsimp only [w₁, w₂] at hpl3
  push_cast [hq.le] at hpl3
  obtain ⟨hb, hc_pow, hd⟩ := int_pow_splits q s (by omega)
  have hq2s_ne : ((q : ℤ) ^ (2 * s)) ≠ 0 := pow_ne_zero _ (by omega)
  have h6B3 : 6 * (Dc.weightDistribution 3 : ℤ) =
      (q : ℤ) ^ (s - 1) * ((q : ℤ) ^ s + 1) * ((q : ℤ) - 1) *
        ((q : ℤ) ^ (s - 1) * (2 * (q : ℤ) - 3) + (q : ℤ) ^ (2 * s - 2) * ((q : ℤ) - 1) ^ 2 +
          2 - (q : ℤ)) :=
    mul_left_cancel₀ hq2s_ne (alg_case3_B3 hb hc_pow hd hpl3)
  have hB3_pos : 0 < Dc.weightDistribution 3 := by
    have hlast_pos : (0 : ℤ) < (q : ℤ) ^ (s - 1) * (2 * (q : ℤ) - 3) +
        (q : ℤ) ^ (2 * s - 2) * ((q : ℤ) - 1) ^ 2 + 2 - (q : ℤ) :=
      alg_case3_B3_factor_pos (by omega) (by exact_mod_cast hle_aw1) hc_pow
    have hpos1 : (0 : ℤ) < (q : ℤ) ^ (s - 1) := by positivity
    have hpos2 : (0 : ℤ) < (q : ℤ) ^ s + 1 := by positivity
    have hpos3 : (0 : ℤ) < (q : ℤ) - 1 := by omega
    have h6pos : (0 : ℤ) < 6 * (Dc.weightDistribution 3 : ℤ) := by
      rw [h6B3]
      exact mul_pos (mul_pos (mul_pos hpos1 hpos2) hpos3) hlast_pos
    omega
  exact hammingMinDist_euclideanDual_eq_three_of_dual_le_two_eq_zero hB1 hB2 hB3_pos

/-- **Theorem 8 (Case 4 dual minimum distance, `c ≠ 0`, odd `q`, `0 < s`)**:
`(traceCode K E s c).euclideanDual` has minimum Hamming distance `2`. -/
theorem hammingMinDist_euclideanDual_traceCode_of_ne_zero_of_odd {K E : Type*} [Field K]
    [Finite K] [DecidableEq K] [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 0 < s) (hchar : ringChar K ≠ 2)
    {c : K} (hc : c ≠ 0) [Fintype (DefiningCoord K E s c)] :
    ((traceCode K E s c).euclideanDual : Set (DefiningCoord K E s c → K)).hammingMinDist = 2 := by
  classical
  have := Fintype.ofFinite K
  have := Fintype.ofFinite E
  let Cc : Set (DefiningCoord K E s c → K) := traceCode K E s c
  let Dc : Set (DefiningCoord K E s c → K) := (traceCode K E s c).euclideanDual
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  have hq3 : 3 ≤ q := by
    have hne2 : q ≠ 2 := fun h2 ↦ hchar (by
      have hdvd : ringChar K ∣ q :=
        (CharP.cast_eq_zero_iff K (ringChar K) q).mp (by simp [q])
      rw [h2] at hdvd
      have hp := CharP.char_is_prime K (ringChar K)
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
    omega
  let w₁ := q ^ (2 * s - 2) * (q - 1)
  let w₂ := q ^ (2 * s - 2) * (q - 1) + 2 * q ^ (s - 1)
  have hw10 : 0 < w₁ := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  have hw20 : 0 < w₂ := by positivity
  have hw12 : w₁ ≠ w₂ := by
    have : 0 < q ^ (s - 1) := Nat.pow_pos (by omega)
    omega
  have hwd := weightDistribution_traceCode_of_ne_zero_of_odd hm hs hchar hc
  dsimp only at hwd
  change Cc.weightDistribution 0 = 1 ∧
    Cc.weightDistribution w₁ = (q ^ s + 1) * (q ^ s + q ^ (s - 1) - 2) / 2 ∧
    Cc.weightDistribution w₂ = q ^ (s - 1) * (q - 1) * (q ^ s + 1) / 2 ∧
    (∀ j : ℕ, j ≠ 0 → j ≠ w₁ → j ≠ w₂ → Cc.weightDistribution j = 0) at hwd
  have hpos_aw1 : 0 < (q ^ s + 1) * (q ^ s + q ^ (s - 1) - 2) / 2 := by
    have h2 : 3 ≤ q ^ s := le_trans hq3 (Nat.le_self_pow hs.ne' q)
    have h1 : 1 ≤ q ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
    have hmul : 2 ≤ (q ^ s + 1) * (q ^ s + q ^ (s - 1) - 2) :=
      Nat.mul_le_mul (by omega : 2 ≤ q ^ s + 1) (by omega : 1 ≤ q ^ s + q ^ (s - 1) - 2)
    exact Nat.div_pos hmul (by omega)
  have hpos_aw2 : 0 < q ^ (s - 1) * (q - 1) * (q ^ s + 1) / 2 := by
    have h1 : 1 ≤ q ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
    have h2 : 2 ≤ q - 1 := by omega
    have h3 : 4 ≤ q ^ s + 1 := by
      have : 3 ≤ q ^ s := le_trans hq3 (Nat.le_self_pow hs.ne' q)
      omega
    have hmul : 8 ≤ q ^ (s - 1) * (q - 1) * (q ^ s + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    exact Nat.div_pos (by omega : 2 ≤ _) (by omega)
  have hw1n : w₁ ≤ Fintype.card (DefiningCoord K E s c) :=
    weight_le_card_of_weightDistribution_ne_zero (C := traceCode K E s c) (by
      change Cc.weightDistribution w₁ ≠ 0
      rw [hwd.2.1]; exact hpos_aw1.ne')
  have hw2n : w₂ ≤ Fintype.card (DefiningCoord K E s c) :=
    weight_le_card_of_weightDistribution_ne_zero (C := traceCode K E s c) (by
      change Cc.weightDistribution w₂ ≠ 0
      rw [hwd.2.2.1]; exact hpos_aw2.ne')
  have hpl2 := pless_second_moment_twoWeight (traceCode K E s c)
    (finrank_traceCode_of_ne_zero hm hs hc) (isFullLength_traceCode s c)
    hw10 hw20 hw12 hw1n hw2n hwd.2.2.2
  dsimp only at hpl2
  have hpl0 := LinearCode.sum_weightDistribution_eq_pow_finrank (traceCode K E s c)
  have hpl1 := LinearCode.sum_mul_weightDistribution_of_isFullLength
    ((finrank_traceCode_of_ne_zero hm hs hc) ▸ (by omega : 1 ≤ 2 * s))
    (isFullLength_traceCode s c)
  rw [finrank_traceCode_of_ne_zero hm hs hc, Nat.card_eq_fintype_card] at hpl0 hpl1
  let m := Fintype.card (DefiningCoord K E s c)
  have hmem0 : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
  have hmem1 : w₁ ∈ (Finset.range (m + 1)).erase 0 :=
    Finset.mem_erase.mpr ⟨hw10.ne', Finset.mem_range.mpr (by omega)⟩
  have hmem2 : w₂ ∈ ((Finset.range (m + 1)).erase 0).erase w₁ :=
    Finset.mem_erase.mpr ⟨hw12.symm,
      Finset.mem_erase.mpr ⟨hw20.ne', Finset.mem_range.mpr (by omega)⟩⟩
  have hsum0 : ∑ j ∈ Finset.range (m + 1), Cc.weightDistribution j =
      1 + Cc.weightDistribution w₁ + Cc.weightDistribution w₂ := by
    rw [← Finset.add_sum_erase _ _ hmem0,
      ← Finset.add_sum_erase _ _ hmem1,
      ← Finset.add_sum_erase _ _ hmem2]
    have hrest : ∑ j ∈ (((Finset.range (m + 1)).erase 0).erase w₁).erase w₂,
        Cc.weightDistribution j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [Finset.mem_erase] at hj
      exact hwd.2.2.2 j hj.2.2.1 hj.2.1 hj.1
    rw [hrest, add_zero, hwd.1, add_assoc]
  have hsum1 : ∑ j ∈ Finset.range (m + 1), (j : ℤ) * (Cc.weightDistribution j : ℤ) =
      (w₁ : ℤ) * (Cc.weightDistribution w₁ : ℤ) + (w₂ : ℤ) * (Cc.weightDistribution w₂ : ℤ) := by
    rw [← Finset.add_sum_erase _ _ hmem0,
      ← Finset.add_sum_erase _ _ hmem1,
      ← Finset.add_sum_erase _ _ hmem2]
    have hrest : ∑ j ∈ (((Finset.range (m + 1)).erase 0).erase w₁).erase w₂,
        (j : ℤ) * (Cc.weightDistribution j : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [Finset.mem_erase] at hj
      rw [hwd.2.2.2 j hj.2.2.1 hj.2.1 hj.1, Nat.cast_zero, mul_zero]
    rw [hrest, add_zero, Nat.cast_zero, zero_mul, zero_add]
  change ∑ j ∈ Finset.range (m + 1), Cc.weightDistribution j = q ^ (2 * s) at hpl0
  change ∑ j ∈ Finset.range (m + 1), (j : ℤ) * (Cc.weightDistribution j : ℤ) =
      (q : ℤ) ^ (2 * s - 1) * ((q : ℤ) - 1) *
        (Fintype.card (DefiningCoord K E s c) : ℤ) at hpl1
  change (q : ℤ) ^ 2 *
      ((w₁ : ℤ) ^ 2 * (Cc.weightDistribution w₁ : ℤ) +
        (w₂ : ℤ) ^ 2 * (Cc.weightDistribution w₂ : ℤ)) =
    (q : ℤ) ^ (2 * s) *
      (((q : ℤ) - 1) * (Fintype.card (DefiningCoord K E s c) : ℤ) *
          ((q : ℤ) * (Fintype.card (DefiningCoord K E s c) : ℤ) -
            (Fintype.card (DefiningCoord K E s c) : ℤ) + 1) +
        2 * (Dc.weightDistribution 2 : ℤ)) at hpl2
  rw [hsum0] at hpl0
  rw [hsum1] at hpl1
  rw [card_definingCoord_of_ne_zero hm hs hc] at hpl1 hpl2
  change (w₁ : ℤ) * (Cc.weightDistribution w₁ : ℤ) +
      (w₂ : ℤ) * (Cc.weightDistribution w₂ : ℤ) =
    (q : ℤ) ^ (2 * s - 1) * ((q : ℤ) - 1) * (q ^ (s - 1) * (q ^ s + 1) : ℕ) at hpl1
  change (q : ℤ) ^ 2 *
      ((w₁ : ℤ) ^ 2 * (Cc.weightDistribution w₁ : ℤ) +
        (w₂ : ℤ) ^ 2 * (Cc.weightDistribution w₂ : ℤ)) =
    (q : ℤ) ^ (2 * s) *
      (((q : ℤ) - 1) * (q ^ (s - 1) * (q ^ s + 1) : ℕ) *
          ((q : ℤ) * (q ^ (s - 1) * (q ^ s + 1) : ℕ) - (q ^ (s - 1) * (q ^ s + 1) : ℕ) + 1) +
        2 * (Dc.weightDistribution 2 : ℤ)) at hpl2
  zify [hq.le] at hpl0
  obtain ⟨hb, hc_pow, hd⟩ := int_pow_splits q s (by omega)
  have he : (q : ℤ) ^ (2 * s - 1) = (q : ℤ) * (q : ℤ) ^ (2 * s - 2) := by
    have : 2 * s - 1 = (2 * s - 2) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hq2s_ne : ((q : ℤ) ^ (2 * s)) ≠ 0 := pow_ne_zero _ (by omega)
  have h2B2_scaled : (q : ℤ) ^ (2 * s) * (2 * (Dc.weightDistribution 2 : ℤ)) =
      (q : ℤ) ^ (2 * s) * ((q : ℤ) ^ (s - 1) * ((q : ℤ) - 1) * ((q : ℤ) ^ s + 1)) := by
    have hquad_rel : (q : ℤ) ^ 2 *
        ((w₁ : ℤ) ^ 2 * (Cc.weightDistribution w₁ : ℤ) +
          (w₂ : ℤ) ^ 2 * (Cc.weightDistribution w₂ : ℤ)) =
        (q : ℤ) ^ 2 *
          (((w₁ : ℤ) + (w₂ : ℤ)) *
              ((w₁ : ℤ) * (Cc.weightDistribution w₁ : ℤ) +
                (w₂ : ℤ) * (Cc.weightDistribution w₂ : ℤ)) -
            (w₁ : ℤ) * (w₂ : ℤ) *
              ((Cc.weightDistribution w₁ : ℤ) + (Cc.weightDistribution w₂ : ℤ))) := by ring
    have hAw_sum : (Cc.weightDistribution w₁ : ℤ) + (Cc.weightDistribution w₂ : ℤ) =
        (q : ℤ) ^ (2 * s) - 1 := by linear_combination hpl0
    rw [hpl1, hAw_sum] at hquad_rel
    rw [hquad_rel] at hpl2
    dsimp only [w₁, w₂] at hpl2
    push_cast [hq.le] at hpl2
    exact alg_case4_B2 hb hc_pow hd he hpl2
  have h2B2 : 2 * (Dc.weightDistribution 2 : ℤ) =
      (q : ℤ) ^ (s - 1) * ((q : ℤ) - 1) * ((q : ℤ) ^ s + 1) :=
    mul_left_cancel₀ hq2s_ne h2B2_scaled
  have hB2_pos : 0 < Dc.weightDistribution 2 := by
    have hpos1 : (0 : ℤ) < (q : ℤ) ^ (s - 1) := by positivity
    have hpos2 : (0 : ℤ) < (q : ℤ) - 1 := by omega
    have hpos3 : (0 : ℤ) < (q : ℤ) ^ s + 1 := by positivity
    have : (0 : ℤ) < 2 * (Dc.weightDistribution 2 : ℤ) := by
      rw [h2B2]
      exact mul_pos (mul_pos hpos1 hpos2) hpos3
    omega
  exact hammingMinDist_euclideanDual_eq_two_of_isFullLength
    (isFullLength_traceCode s c) hB2_pos

end TheoremTwo

end Papers.arxiv_2103_13633
