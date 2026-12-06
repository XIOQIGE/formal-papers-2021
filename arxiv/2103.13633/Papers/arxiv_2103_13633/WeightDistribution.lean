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

public import PaperLib.InformationTheory.Coding.PlessMoments
public import Papers.arxiv_2103_13633.Defs

import Papers.arxiv_2103_13633.CharacterSums
import Papers.arxiv_2103_13633.CodeWeights

/-!
# Weight Distribution and Weight Enumerator of the Trace Code `\mathcal{C}_D`

Formalizes Theorem 7 of Heng, Li, Du, and Chen (`arXiv:2103.13633v1`, Section 3; Theorem 8 on
the dual code parameters is formalized in `Papers.arxiv_2103_13633.DualParameters`):

Determines the complete weight distribution, univariate weight enumerator, and minimum Hamming
distance of `traceCode K E s c` in all three parameter regimes:
1. `c = 0` with `s > 1` and arbitrary prime power `q`;
2. `c ≠ 0` with `s > 0` and even `q` (`ringChar K = 2`);
3. `c ≠ 0` with `s > 0` and odd `q` (`ringChar K ≠ 2`), using the first two Pless power moments
   (`sum_weightDistribution_eq_pow_finrank` and `sum_mul_weightDistribution_of_isFullLength`).

## Main declarations

* `Papers.arxiv_2103_13633.weightDistribution_traceCode_of_zero`,
  `Papers.arxiv_2103_13633.weightEnumerator_traceCode_of_zero`,
  `Papers.arxiv_2103_13633.hammingMinDist_traceCode_of_zero`.
* `Papers.arxiv_2103_13633.weightDistribution_traceCode_of_ne_zero_of_charTwo`,
  `Papers.arxiv_2103_13633.weightEnumerator_traceCode_of_ne_zero_of_charTwo`,
  `Papers.arxiv_2103_13633.hammingMinDist_traceCode_of_ne_zero_of_charTwo`,
  `Papers.arxiv_2103_13633.hammingMinDist_traceCode_of_ne_zero_of_charTwo_eq_one`,
  `Papers.arxiv_2103_13633.hammingMinDist_traceCode_of_ne_zero_of_charTwo_ne_at_one`,
  `Papers.arxiv_2103_13633.exists_counterexample_hammingMinDist_traceCode_at_one`.
* `Papers.arxiv_2103_13633.weightDistribution_traceCode_of_ne_zero_of_odd`,
  `Papers.arxiv_2103_13633.weightEnumerator_traceCode_of_ne_zero_of_odd`,
  `Papers.arxiv_2103_13633.hammingMinDist_traceCode_of_ne_zero_of_odd`.

## Source correspondence

* `main.tex` (`arXiv:2103.13633v1`):
  * Theorem 7 (`main.tex:465-470`): `weightDistribution_traceCode_of_zero`,
    `weightEnumerator_traceCode_of_zero`, `hammingMinDist_traceCode_of_zero`,
    `weightDistribution_traceCode_of_ne_zero_of_charTwo`,
    `weightEnumerator_traceCode_of_ne_zero_of_charTwo`,
    `hammingMinDist_traceCode_of_ne_zero_of_charTwo`,
    `hammingMinDist_traceCode_of_ne_zero_of_charTwo_eq_one` (sharp repair at `s = 1`),
    `hammingMinDist_traceCode_of_ne_zero_of_charTwo_ne_at_one` and
    `exists_counterexample_hammingMinDist_traceCode_at_one` (counterexample at `s = 1`),
    `weightDistribution_traceCode_of_ne_zero_of_odd`,
    `weightEnumerator_traceCode_of_ne_zero_of_odd`,
    `hammingMinDist_traceCode_of_ne_zero_of_odd`.
-/

public section

namespace Papers.arxiv_2103_13633

open Finset MvPolynomial TauCeti
open scoped BigOperators

section TheoremOne

private lemma weightDistribution_of_twoWeight_partition {K E ι : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Field E] [Finite E] [Algebra K E]
    [Fintype ι] {s : ℕ} (hm : Module.finrank K E = 2 * s)
    (f : E →ₗ[K] (ι → K)) (hf : Function.Injective f)
    {w₁ w₂ : ℕ} (hw10 : 0 < w₁) (hw20 : 0 < w₂) (hw12 : w₁ ≠ w₂)
    (S₁ : Set E) (hS₁_sub : S₁ ⊆ {b : E | b ≠ 0})
    (hwt₁ : ∀ b ∈ S₁, hammingNorm (f b) = w₁)
    (hwt₂ : ∀ b : E, b ≠ 0 → b ∉ S₁ → hammingNorm (f b) = w₂) :
    let C : LinearCode K ι := LinearMap.range f
    (C : Set (ι → K)).weightDistribution 0 = 1 ∧
      (C : Set (ι → K)).weightDistribution w₁ = S₁.ncard ∧
      (C : Set (ι → K)).weightDistribution w₂ = (Fintype.card K ^ (2 * s) - 1) - S₁.ncard ∧
      (∀ j : ℕ, j ≠ 0 → j ≠ w₁ → j ≠ w₂ → (C : Set (ι → K)).weightDistribution j = 0) := by
  classical
  have := Fintype.ofFinite E
  dsimp only
  let C : LinearCode K ι := LinearMap.range f
  have hcardE : Fintype.card E = Fintype.card K ^ (2 * s) := by
    rw [Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := K), hm,
      ← Fintype.card_eq_nat_card]
  have hA0 : (C : Set (ι → K)).weightDistribution 0 = 1 :=
    Set.weightDistribution_zero C.zero_mem
  have hbij : ∀ j : ℕ, 0 < j →
      (C : Set (ι → K)).weightDistribution j = {b : E | b ≠ 0 ∧ hammingNorm (f b) = j}.ncard := by
    intro j hj
    rw [Set.weightDistribution_def]
    refine @Set.ncard_congr (ι → K) E
      {x ∈ (C : Set (ι → K)) | hammingNorm x = j}
      {b : E | b ≠ 0 ∧ hammingNorm (f b) = j}
      (fun x hx ↦ Classical.choose hx.1)
      (fun x hx ↦ by
        have hspec := Classical.choose_spec hx.1
        refine ⟨fun hb0 ↦ ?_, hspec.symm ▸ hx.2⟩
        have hx0 : x = 0 := by rw [← hspec, hb0, map_zero]
        have hwt := hx.2
        rw [hx0, hammingNorm_zero] at hwt
        omega)
      (fun _ _ hx₁ hx₂ h ↦ by
        have h1 := Classical.choose_spec hx₁.1
        have h2 := Classical.choose_spec hx₂.1
        rw [← h1, ← h2, h])
      (fun b hb ↦ ⟨f b, ⟨LinearMap.mem_range_self f b, hb.2⟩,
        hf (Classical.choose_spec (LinearMap.mem_range_self f b))⟩)
  have hAw1 : (C : Set (ι → K)).weightDistribution w₁ = S₁.ncard := by
    rw [hbij w₁ hw10]
    congr 1
    ext b
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hb0, hwt⟩
      by_contra hbS
      have := hwt₂ b hb0 hbS
      omega
    · intro hbS
      exact ⟨hS₁_sub hbS, hwt₁ b hbS⟩
  have hAw2 : (C : Set (ι → K)).weightDistribution w₂ =
      (Fintype.card K ^ (2 * s) - 1) - S₁.ncard := by
    rw [hbij w₂ hw20]
    have hset : {b : E | b ≠ 0 ∧ hammingNorm (f b) = w₂} = {b : E | b ≠ 0} \ S₁ := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
      constructor
      · rintro ⟨hb0, hwt⟩
        refine ⟨hb0, fun hbS ↦ ?_⟩
        have := hwt₁ b hbS
        omega
      · rintro ⟨hb0, hbS⟩
        exact ⟨hb0, hwt₂ b hb0 hbS⟩
    rw [hset, Set.ncard_sdiff hS₁_sub (Set.toFinite _)]
    congr 1
    have hne0 : {b : E | b ≠ 0}.ncard = Fintype.card E - 1 := by
      have : {b : E | b ≠ 0} = (Set.univ : Set E) \ {0} := by ext b; simp
      rw [this, Set.ncard_sdiff (Set.singleton_subset_iff.mpr (Set.mem_univ _)) (Set.toFinite _),
        Set.ncard_univ, Nat.card_eq_fintype_card, Set.ncard_singleton]
    rw [hne0, hcardE]
  have hAother : ∀ j : ℕ, j ≠ 0 → j ≠ w₁ → j ≠ w₂ →
      (C : Set (ι → K)).weightDistribution j = 0 := by
    intro j hj0 hj1 hj2
    rw [hbij j (Nat.pos_of_ne_zero hj0), Set.ncard_eq_zero (Set.toFinite _)]
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hb0 hwt
    by_cases hbS : b ∈ S₁
    · exact hj1 (hwt ▸ hwt₁ b hbS)
    · exact hj2 (hwt ▸ hwt₂ b hb0 hbS)
  exact ⟨hA0, hAw1, hAw2, hAother⟩

private lemma weightEnumerator_of_twoWeight {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] (C : LinearCode K ι) {w₁ w₂ : ℕ}
    (hw1n : w₁ ≤ Fintype.card ι) (hw2n : w₂ ≤ Fintype.card ι)
    (hw10 : 0 < w₁) (hw20 : 0 < w₂) (hw12 : w₁ ≠ w₂)
    (hA0 : (C : Set (ι → K)).weightDistribution 0 = 1)
    (hAother : ∀ j : ℕ, j ≠ 0 → j ≠ w₁ → j ≠ w₂ → (C : Set (ι → K)).weightDistribution j = 0) :
    (C : Set (ι → K)).weightEnumerator =
      monomial (Finsupp.single 0 (Fintype.card ι)) (1 : ℤ) +
        monomial (Finsupp.single 0 (Fintype.card ι - w₁) + Finsupp.single 1 w₁)
          ((C : Set (ι → K)).weightDistribution w₁ : ℤ) +
        monomial (Finsupp.single 0 (Fintype.card ι - w₂) + Finsupp.single 1 w₂)
          ((C : Set (ι → K)).weightDistribution w₂ : ℤ) := by
  classical
  rw [Set.weightEnumerator_eq_sum_monomial]
  let n := Fintype.card ι
  let term : ℕ → MvPolynomial (Fin 2) ℤ := fun w ↦
    monomial (Finsupp.single 0 (n - w) + Finsupp.single 1 w)
      ((C : Set (ι → K)).weightDistribution w : ℤ)
  have hmem0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hmem1 : w₁ ∈ (Finset.range (n + 1)).erase 0 :=
    Finset.mem_erase.mpr ⟨hw10.ne', Finset.mem_range.mpr (by omega)⟩
  have hmem2 : w₂ ∈ ((Finset.range (n + 1)).erase 0).erase w₁ :=
    Finset.mem_erase.mpr ⟨hw12.symm,
      Finset.mem_erase.mpr ⟨hw20.ne', Finset.mem_range.mpr (by omega)⟩⟩
  rw [← Finset.add_sum_erase _ term hmem0,
    ← Finset.add_sum_erase _ term hmem1,
    ← Finset.add_sum_erase _ term hmem2]
  have hrest : ∑ w ∈ (((Finset.range (n + 1)).erase 0).erase w₁).erase w₂, term w = 0 := by
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    simp only [Finset.mem_erase] at hw
    dsimp only [term]
    rw [hAother w hw.2.2.1 hw.2.1 hw.1, Nat.cast_zero, monomial_zero]
  rw [hrest, add_zero]
  dsimp only [term]
  rw [hA0, Nat.cast_one, Nat.sub_zero, Finsupp.single_zero, add_zero, add_assoc]

private lemma zero_weight_bounds {q s : ℕ} (hq : 1 < q) (hs : 1 < s) :
    0 < (q ^ (2 * s - 2) - q ^ (s - 1)) * (q - 1) ∧
    0 < q ^ (2 * s - 2) * (q - 1) ∧
    (q ^ (2 * s - 2) - q ^ (s - 1)) * (q - 1) < q ^ (2 * s - 2) * (q - 1) := by
  have hsub_lt : q ^ (2 * s - 2) - q ^ (s - 1) < q ^ (2 * s - 2) :=
    Nat.sub_lt (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  exact ⟨Nat.mul_pos (Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hq (by omega))) (by omega),
    Nat.mul_pos (Nat.pow_pos (by omega)) (by omega),
    Nat.mul_lt_mul_of_pos_right hsub_lt (by omega)⟩

/-- **Theorem 7 (Case 1: `c = 0`, `s > 1`, arbitrary prime power `q`)**:
complete weight distribution of `traceCode K E s 0`. -/
theorem weightDistribution_traceCode_of_zero {K E : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 1 < s)
    [Fintype (DefiningCoord K E s 0)] :
    let q := Fintype.card K
    let w₁ := (q ^ (2 * s - 2) - q ^ (s - 1)) * (q - 1)
    let w₂ := q ^ (2 * s - 2) * (q - 1)
    let C := traceCode K E s 0
    (C : Set (DefiningCoord K E s 0 → K)).weightDistribution 0 = 1 ∧
      (C : Set (DefiningCoord K E s 0 → K)).weightDistribution w₁ =
        (q ^ s + 1) * (q ^ s - q ^ (s - 1)) ∧
      (C : Set (DefiningCoord K E s 0 → K)).weightDistribution w₂ =
        (q ^ s + 1) * (q ^ (s - 1) - 1) ∧
      (∀ j : ℕ, j ≠ 0 → j ≠ w₁ → j ≠ w₂ →
        (C : Set (DefiningCoord K E s 0 → K)).weightDistribution j = 0) := by
  classical
  have := Fintype.ofFinite E
  dsimp only
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  let w₁ := (q ^ (2 * s - 2) - q ^ (s - 1)) * (q - 1)
  let w₂ := q ^ (2 * s - 2) * (q - 1)
  obtain ⟨hw10, hw20, hw12_lt⟩ := zero_weight_bounds hq hs
  have hw12 : w₁ ≠ w₂ := hw12_lt.ne
  let S₁ : Set E := {b : E | b ≠ 0 ∧
    Algebra.trace K (intermediateSubfield K E s)
      (Algebra.norm (intermediateSubfield K E s) b) = 0}
  have hpart := weightDistribution_of_twoWeight_partition hm (traceCodeMap K E s 0)
    (traceCodeMap_injective_of_zero hm hs) hw20 hw10 hw12.symm S₁
    (fun _ hb ↦ hb.1)
    (fun b hb ↦ by
      have h := hammingNorm_traceCodeMap_of_zero_of_ne_zero hm hs hb.1
      split_ifs at h with htb
      · exact h
      · exact absurd hb.2 htb)
    (fun b hb0 hbS ↦ by
      have htb : Algebra.trace K (intermediateSubfield K E s)
          (Algebra.norm (intermediateSubfield K E s) b) ≠ 0 :=
        fun h0 ↦ hbS ⟨hb0, h0⟩
      have h := hammingNorm_traceCodeMap_of_zero_of_ne_zero hm hs hb0
      split_ifs at h with htb'
      · exact absurd htb' htb
      · exact h)
  dsimp only at hpart
  rw [← traceCode_def] at hpart
  have hS₁_card : S₁.ncard = (q ^ s + 1) * (q ^ (s - 1) - 1) :=
    card_erase_zero_trace_norm_eq_zero hm (by omega)
  have hcomp_card : (q ^ (2 * s) - 1) - S₁.ncard = (q ^ s + 1) * (q ^ s - q ^ (s - 1)) := by
    rw [hS₁_card]
    have hle1 : (q ^ s + 1) * (q ^ (s - 1) - 1) ≤ q ^ (2 * s) - 1 := by
      zify [Nat.one_le_pow (2 * s) q (by omega), Nat.one_le_pow (s - 1) q (by omega)]
      have h2s : (q : ℤ) ^ (2 * s) = (q : ℤ) ^ s * (q : ℤ) ^ s := by
        rw [← pow_add]; congr 1; omega
      have hle_s : (q : ℤ) ^ (s - 1) ≤ (q : ℤ) ^ s :=
        pow_le_pow_right₀ (by omega) (by omega)
      have hpos_s : (0 : ℤ) ≤ (q : ℤ) ^ s := by positivity
      nlinarith
    zify [hle1, Nat.one_le_pow (2 * s) q (by omega), Nat.one_le_pow (s - 1) q (by omega),
      Nat.pow_le_pow_right (by omega : 1 ≤ q) (by omega : s - 1 ≤ s)]
    have h2s : (q : ℤ) ^ (2 * s) = (q : ℤ) ^ s * (q : ℤ) ^ s := by
      rw [← pow_add]; congr 1; omega
    linear_combination h2s
  change (traceCode K E s 0 : Set (DefiningCoord K E s 0 → K)).weightDistribution 0 = 1 ∧
    (traceCode K E s 0 : Set (DefiningCoord K E s 0 → K)).weightDistribution w₁ =
      (q ^ s + 1) * (q ^ s - q ^ (s - 1)) ∧
    (traceCode K E s 0 : Set (DefiningCoord K E s 0 → K)).weightDistribution w₂ =
      (q ^ s + 1) * (q ^ (s - 1) - 1) ∧
    (∀ j : ℕ, j ≠ 0 → j ≠ w₁ → j ≠ w₂ →
      (traceCode K E s 0 : Set (DefiningCoord K E s 0 → K)).weightDistribution j = 0)
  refine ⟨hpart.1, ?_, ?_, fun j hj0 hj1 hj2 ↦ hpart.2.2.2 j hj0 hj2 hj1⟩
  · rw [hpart.2.2.1, hcomp_card]
  · rw [hpart.2.1, hS₁_card]

/-- **Theorem 7 (Case 1 univariate weight enumerator)**:
`MvPolynomial.eval₂ (Int.castRingHom R) ![1, z] (traceCode K E s 0).weightEnumerator` equals
`1 + (q^s + 1)(q^s - q^{s-1}) z^{w₁} + (q^s + 1)(q^{s-1} - 1) z^{w₂}`. -/
theorem weightEnumerator_traceCode_of_zero {K E R : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Field E] [Finite E] [Algebra K E] [CommRing R]
    {s : ℕ} (hm : Module.finrank K E = 2 * s) (hs : 1 < s)
    [Fintype (DefiningCoord K E s 0)] (z : R) :
    let q := Fintype.card K
    let w₁ := (q ^ (2 * s - 2) - q ^ (s - 1)) * (q - 1)
    let w₂ := q ^ (2 * s - 2) * (q - 1)
    MvPolynomial.eval₂ (Int.castRingHom R) ![1, z]
        ((traceCode K E s 0 : Set (DefiningCoord K E s 0 → K)).weightEnumerator) =
      1 + ((q ^ s + 1) * (q ^ s - q ^ (s - 1)) : ℕ) * z ^ w₁ +
        ((q ^ s + 1) * (q ^ (s - 1) - 1) : ℕ) * z ^ w₂ := by
  dsimp only
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  let w₁ := (q ^ (2 * s - 2) - q ^ (s - 1)) * (q - 1)
  let w₂ := q ^ (2 * s - 2) * (q - 1)
  obtain ⟨hw10, hw20, hw12_lt⟩ := zero_weight_bounds hq hs
  have hw12 : w₁ ≠ w₂ := hw12_lt.ne
  have hwd := weightDistribution_traceCode_of_zero hm hs
  dsimp only at hwd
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
  have hwe := weightEnumerator_of_twoWeight (traceCode K E s 0) hw1n hw2n hw10 hw20 hw12
    hwd.1 hwd.2.2.2
  rw [hwe, eval₂_add, eval₂_add, eval₂_monomial, eval₂_monomial, eval₂_monomial,
    hwd.2.1, hwd.2.2.1]
  simp [q, w₁, w₂]

/-- Minimum distance of `traceCode K E s 0` (`1 < s`) is `(q^{2s-2} - q^{s-1})(q - 1)`. -/
theorem hammingMinDist_traceCode_of_zero {K E : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 1 < s)
    [Fintype (DefiningCoord K E s 0)] :
    ((traceCode K E s 0 : Set (DefiningCoord K E s 0 → K)).hammingMinDist) =
      (Fintype.card K ^ (2 * s - 2) - Fintype.card K ^ (s - 1)) * (Fintype.card K - 1) := by
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  let w₁ := (q ^ (2 * s - 2) - q ^ (s - 1)) * (q - 1)
  let w₂ := q ^ (2 * s - 2) * (q - 1)
  obtain ⟨hw10, _, hw12⟩ := zero_weight_bounds hq hs
  have hwd := weightDistribution_traceCode_of_zero hm hs
  dsimp only at hwd
  have hw1_ne :
      (traceCode K E s 0 : Set (DefiningCoord K E s 0 → K)).weightDistribution w₁ ≠ 0 := by
    rw [hwd.2.1]
    exact (Nat.mul_pos (by omega) (Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hq (by omega)))).ne'
  erw [Set.hammingMinDist_eq_sInf_weightDistribution
    (E := (traceCode K E s 0).toAddSubgroup) (Set.toFinite _)]
  refine le_antisymm ?_ ?_
  · exact Nat.sInf_le ⟨hw10, hw1_ne⟩
  · refine le_csInf ⟨w₁, hw10, hw1_ne⟩ ?_
    rintro j ⟨hj0, hj_ne⟩
    by_contra hlt
    dsimp only [w₁, w₂, q] at hlt hw12
    exact hj_ne (hwd.2.2.2 j hj0.ne' (by omega) (by omega))

private lemma charTwo_weight_bounds {q s : ℕ} (hq : 1 < q) :
    0 < q ^ (2 * s - 2) * (q - 1) ∧
    0 < q ^ (2 * s - 2) * (q - 1) + q ^ (s - 1) ∧
    q ^ (2 * s - 2) * (q - 1) < q ^ (2 * s - 2) * (q - 1) + q ^ (s - 1) := by
  have h1 : 0 < q ^ (2 * s - 2) * (q - 1) := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  have h2 : 0 < q ^ (s - 1) := Nat.pow_pos (by omega)
  exact ⟨h1, by omega, by omega⟩

/-- **Theorem 7 (Case 2: `c ≠ 0`, even `q`, `0 < s`)**:
complete weight distribution of `traceCode K E s c`. -/
theorem weightDistribution_traceCode_of_ne_zero_of_charTwo {K E : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 0 < s) (hchar2 : ringChar K = 2)
    {c : K} (hc : c ≠ 0) [Fintype (DefiningCoord K E s c)] :
    let q := Fintype.card K
    let w₁ := q ^ (2 * s - 2) * (q - 1)
    let w₂ := q ^ (2 * s - 2) * (q - 1) + q ^ (s - 1)
    let C := traceCode K E s c
    (C : Set (DefiningCoord K E s c → K)).weightDistribution 0 = 1 ∧
      (C : Set (DefiningCoord K E s c → K)).weightDistribution w₁ =
        (q ^ s + 1) * (q ^ (s - 1) - 1) ∧
      (C : Set (DefiningCoord K E s c → K)).weightDistribution w₂ =
        (q ^ s + 1) * (q ^ s - q ^ (s - 1)) ∧
      (∀ j : ℕ, j ≠ 0 → j ≠ w₁ → j ≠ w₂ →
        (C : Set (DefiningCoord K E s c → K)).weightDistribution j = 0) := by
  classical
  have := Fintype.ofFinite E
  dsimp only
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  let w₁ := q ^ (2 * s - 2) * (q - 1)
  let w₂ := q ^ (2 * s - 2) * (q - 1) + q ^ (s - 1)
  obtain ⟨hw10, hw20, hw12_lt⟩ := charTwo_weight_bounds hq
  have hw12 : w₁ ≠ w₂ := hw12_lt.ne
  let S₁ : Set E := {b : E | b ≠ 0 ∧
    Algebra.trace K (intermediateSubfield K E s)
      (Algebra.norm (intermediateSubfield K E s) b) = 0}
  have hpart := weightDistribution_of_twoWeight_partition hm (traceCodeMap K E s c)
    (traceCodeMap_injective_of_ne_zero hm hs hc) hw10 hw20 hw12 S₁
    (fun _ hb ↦ hb.1)
    (fun b hb ↦ by
      have h := hammingNorm_traceCodeMap_of_ne_zero_of_charTwo hm hs hchar2 hc hb.1
      split_ifs at h with htb
      · exact h
      · exact absurd hb.2 htb)
    (fun b hb0 hbS ↦ by
      have htb : Algebra.trace K (intermediateSubfield K E s)
          (Algebra.norm (intermediateSubfield K E s) b) ≠ 0 :=
        fun h0 ↦ hbS ⟨hb0, h0⟩
      have h := hammingNorm_traceCodeMap_of_ne_zero_of_charTwo hm hs hchar2 hc hb0
      split_ifs at h with htb'
      · exact absurd htb' htb
      · exact h)
  dsimp only at hpart
  rw [← traceCode_def] at hpart
  have hS₁_card : S₁.ncard = (q ^ s + 1) * (q ^ (s - 1) - 1) :=
    card_erase_zero_trace_norm_eq_zero hm hs
  have hcomp_card : (q ^ (2 * s) - 1) - S₁.ncard = (q ^ s + 1) * (q ^ s - q ^ (s - 1)) := by
    rw [hS₁_card]
    have hle1 : (q ^ s + 1) * (q ^ (s - 1) - 1) ≤ q ^ (2 * s) - 1 := by
      zify [Nat.one_le_pow (2 * s) q (by omega), Nat.one_le_pow (s - 1) q (by omega)]
      have h2s : (q : ℤ) ^ (2 * s) = (q : ℤ) ^ s * (q : ℤ) ^ s := by
        rw [← pow_add]; congr 1; omega
      have hle_s : (q : ℤ) ^ (s - 1) ≤ (q : ℤ) ^ s :=
        pow_le_pow_right₀ (by omega) (by omega)
      have hpos_s : (0 : ℤ) ≤ (q : ℤ) ^ s := by positivity
      nlinarith
    zify [hle1, Nat.one_le_pow (2 * s) q (by omega), Nat.one_le_pow (s - 1) q (by omega),
      Nat.pow_le_pow_right (by omega : 1 ≤ q) (by omega : s - 1 ≤ s)]
    have h2s : (q : ℤ) ^ (2 * s) = (q : ℤ) ^ s * (q : ℤ) ^ s := by
      rw [← pow_add]; congr 1; omega
    linear_combination h2s
  change (traceCode K E s c : Set (DefiningCoord K E s c → K)).weightDistribution 0 = 1 ∧
    (traceCode K E s c : Set (DefiningCoord K E s c → K)).weightDistribution w₁ =
      (q ^ s + 1) * (q ^ (s - 1) - 1) ∧
    (traceCode K E s c : Set (DefiningCoord K E s c → K)).weightDistribution w₂ =
      (q ^ s + 1) * (q ^ s - q ^ (s - 1)) ∧
    (∀ j : ℕ, j ≠ 0 → j ≠ w₁ → j ≠ w₂ →
      (traceCode K E s c : Set (DefiningCoord K E s c → K)).weightDistribution j = 0)
  refine ⟨hpart.1, ?_, ?_, hpart.2.2.2⟩
  · rw [hpart.2.1, hS₁_card]
  · rw [hpart.2.2.1, hcomp_card]

/-- **Theorem 7 (Case 2 univariate weight enumerator)**:
`MvPolynomial.eval₂ (Int.castRingHom R) ![1, z] (traceCode K E s c).weightEnumerator`
for `c ≠ 0` and even `q`. -/
theorem weightEnumerator_traceCode_of_ne_zero_of_charTwo {K E R : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Field E] [Finite E] [Algebra K E] [CommRing R]
    {s : ℕ} (hm : Module.finrank K E = 2 * s) (hs : 0 < s) (hchar2 : ringChar K = 2)
    {c : K} (hc : c ≠ 0) [Fintype (DefiningCoord K E s c)] (z : R) :
    let q := Fintype.card K
    let w₁ := q ^ (2 * s - 2) * (q - 1)
    let w₂ := q ^ (2 * s - 2) * (q - 1) + q ^ (s - 1)
    MvPolynomial.eval₂ (Int.castRingHom R) ![1, z]
        ((traceCode K E s c : Set (DefiningCoord K E s c → K)).weightEnumerator) =
      1 + ((q ^ s + 1) * (q ^ (s - 1) - 1) : ℕ) * z ^ w₁ +
        ((q ^ s + 1) * (q ^ s - q ^ (s - 1)) : ℕ) * z ^ w₂ := by
  dsimp only
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  let w₁ := q ^ (2 * s - 2) * (q - 1)
  let w₂ := q ^ (2 * s - 2) * (q - 1) + q ^ (s - 1)
  obtain ⟨hw10, hw20, hw12_lt⟩ := charTwo_weight_bounds hq
  have hw12 : w₁ ≠ w₂ := hw12_lt.ne
  have hwd := weightDistribution_traceCode_of_ne_zero_of_charTwo hm hs hchar2 hc
  dsimp only at hwd
  have hw1n : w₁ ≤ Fintype.card (DefiningCoord K E s c) := by
    rw [card_definingCoord_of_ne_zero hm hs hc]
    dsimp only [w₁]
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
  have hw2n : w₂ ≤ Fintype.card (DefiningCoord K E s c) := by
    obtain ⟨x, _, hwt⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp (by
      rw [hwd.2.2.1]
      exact (Nat.mul_pos (by omega) (Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hq (by omega)))).ne')
    calc w₂ = hammingNorm x := hwt.symm
      _ ≤ Fintype.card (DefiningCoord K E s c) := hammingNorm_le_card_fintype
  have hwe := weightEnumerator_of_twoWeight (traceCode K E s c) hw1n hw2n hw10 hw20 hw12
    hwd.1 hwd.2.2.2
  rw [hwe, eval₂_add, eval₂_add, eval₂_monomial, eval₂_monomial, eval₂_monomial,
    hwd.2.1, hwd.2.2.1]
  simp [q, w₁, w₂]

/-- Minimum distance of `traceCode K E s c` (`c ≠ 0`, even `q`, `1 < s`) is `q^{2s-2}(q - 1)`. -/
theorem hammingMinDist_traceCode_of_ne_zero_of_charTwo {K E : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 1 < s) (hchar2 : ringChar K = 2)
    {c : K} (hc : c ≠ 0) [Fintype (DefiningCoord K E s c)] :
    ((traceCode K E s c : Set (DefiningCoord K E s c → K)).hammingMinDist) =
      Fintype.card K ^ (2 * s - 2) * (Fintype.card K - 1) := by
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  let w₁ := q ^ (2 * s - 2) * (q - 1)
  let w₂ := q ^ (2 * s - 2) * (q - 1) + q ^ (s - 1)
  obtain ⟨hw10, _, hw12⟩ := charTwo_weight_bounds hq
  have hwd := weightDistribution_traceCode_of_ne_zero_of_charTwo hm (by omega) hchar2 hc
  dsimp only at hwd
  have hw1_ne :
      (traceCode K E s c : Set (DefiningCoord K E s c → K)).weightDistribution w₁ ≠ 0 := by
    rw [hwd.2.1]
    exact (Nat.mul_pos (by omega) (Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) hq))).ne'
  erw [Set.hammingMinDist_eq_sInf_weightDistribution
    (E := (traceCode K E s c).toAddSubgroup) (Set.toFinite _)]
  refine le_antisymm ?_ ?_
  · exact Nat.sInf_le ⟨hw10, hw1_ne⟩
  · refine le_csInf ⟨w₁, hw10, hw1_ne⟩ ?_
    rintro j ⟨hj0, hj_ne⟩
    by_contra hlt
    exact hj_ne (hwd.2.2.2 j hj0.ne' (by omega) (by omega))

/-- Sharp repair of Theorem 7 (Case 2 minimum distance at `s = 1`, `c ≠ 0`, even `q`):
when `s = 1`, the weight `q - 1` has multiplicity `0` and every nonzero codeword has weight `q`,
so `traceCode K E 1 c` is a one-weight `[q + 1, 2, q]_q` MDS code with minimum distance `q`. -/
theorem hammingMinDist_traceCode_of_ne_zero_of_charTwo_eq_one {K E : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Field E] [Finite E] [Algebra K E]
    (hm : Module.finrank K E = 2 * 1) (hchar2 : ringChar K = 2)
    {c : K} (hc : c ≠ 0) [Fintype (DefiningCoord K E 1 c)] :
    ((traceCode K E 1 c : Set (DefiningCoord K E 1 c → K)).hammingMinDist) =
      Fintype.card K := by
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  have hwd := weightDistribution_traceCode_of_ne_zero_of_charTwo hm (by omega) hchar2 hc
  dsimp only at hwd
  have hw1_eq :
      (traceCode K E 1 c : Set (DefiningCoord K E 1 c → K)).weightDistribution (q - 1) = 0 := by
    simpa [q] using hwd.2.1
  have hw2_ne :
      (traceCode K E 1 c : Set (DefiningCoord K E 1 c → K)).weightDistribution q ≠ 0 := by
    have h2 := hwd.2.2.1
    change (traceCode K E 1 c : Set (DefiningCoord K E 1 c → K)).weightDistribution
        (q ^ (2 * 1 - 2) * (q - 1) + q ^ (1 - 1)) =
      (q ^ 1 + 1) * (q ^ 1 - q ^ (1 - 1)) at h2
    simp only [Nat.mul_one, Nat.sub_self, pow_zero, one_mul, pow_one] at h2
    rw [Nat.sub_add_cancel hq.le] at h2
    rw [h2]
    exact (Nat.mul_pos (by omega) (by omega)).ne'
  erw [Set.hammingMinDist_eq_sInf_weightDistribution
    (E := (traceCode K E 1 c).toAddSubgroup) (Set.toFinite _)]
  refine le_antisymm ?_ ?_
  · exact Nat.sInf_le ⟨by omega, hw2_ne⟩
  · refine le_csInf ⟨q, by omega, hw2_ne⟩ ?_
    rintro j ⟨hj0, hj_ne⟩
    by_contra hlt
    have hj_lt : j < q := by omega
    by_cases hj1 : j = q - 1
    · exact hj_ne (hj1 ▸ hw1_eq)
    · have h4 := hwd.2.2.2 j
      change j ≠ 0 → j ≠ q ^ (2 * 1 - 2) * (q - 1) →
        j ≠ q ^ (2 * 1 - 2) * (q - 1) + q ^ (1 - 1) →
        (traceCode K E 1 c : Set (DefiningCoord K E 1 c → K)).weightDistribution j = 0 at h4
      simp only [Nat.mul_one, Nat.sub_self, pow_zero, one_mul] at h4
      rw [Nat.sub_add_cancel hq.le] at h4
      exact hj_ne (h4 hj0.ne' hj1 hj_lt.ne)

/-- Counterexample identity for Theorem 7 (`main.tex:467-468`) at `s = 1`:
for `c ≠ 0` and even `q`, the minimum distance at `s = 1` is `q ≠ q^{2·1 - 2}(q - 1) = q - 1`. -/
theorem hammingMinDist_traceCode_of_ne_zero_of_charTwo_ne_at_one {K E : Type*} [Field K]
    [Fintype K] [DecidableEq K] [Field E] [Finite E] [Algebra K E]
    (hm : Module.finrank K E = 2 * 1) (hchar2 : ringChar K = 2)
    {c : K} (hc : c ≠ 0) [Fintype (DefiningCoord K E 1 c)] :
    ((traceCode K E 1 c : Set (DefiningCoord K E 1 c → K)).hammingMinDist) ≠
      Fintype.card K ^ (2 * 1 - 2) * (Fintype.card K - 1) := by
  rw [hammingMinDist_traceCode_of_ne_zero_of_charTwo_eq_one hm hchar2 hc]
  simp only [Nat.mul_one, Nat.sub_self, pow_zero, one_mul]
  have hq : 0 < Fintype.card K := Fintype.card_pos
  omega

/-- Concrete finite-field counterexample (`q = 2`, `s = 1`, `c = 1`) refuting the unrestricted
`s ≥ 1` minimum-distance formula `q^{2s-2}(q - 1)` in Theorem 7 (`main.tex:467-468`)
and witnessing the sharp repaired value `q = 2`. -/
theorem exists_counterexample_hammingMinDist_traceCode_at_one :
    ∃ (K E : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K)
      (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : Algebra K E)
      (_ : Fintype (DefiningCoord K E 1 (1 : K))),
      ringChar K = 2 ∧ Module.finrank K E = 2 * 1 ∧ (1 : K) ≠ 0 ∧
        ((traceCode K E 1 (1 : K) : Set (DefiningCoord K E 1 (1 : K) → K)).hammingMinDist) =
          Fintype.card K ∧
        ((traceCode K E 1 (1 : K) : Set (DefiningCoord K E 1 (1 : K) → K)).hammingMinDist) ≠
          Fintype.card K ^ (2 * 1 - 2) * (Fintype.card K - 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have : DecidableEq (GaloisField 2 2) := Classical.decEq (GaloisField 2 2)
  have : DecidablePred (· ∈ definingSet (ZMod 2) (GaloisField 2 2) 1 (1 : ZMod 2)) :=
    Classical.decPred _
  refine ⟨ZMod 2, GaloisField 2 2, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  have hm : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 * 1 := by
    simpa using GaloisField.finrank 2 (by decide : (2 : ℕ) ≠ 0)
  have hchar2 : ringChar (ZMod 2) = 2 := ZMod.ringChar_zmod_n 2
  have hc : (1 : ZMod 2) ≠ 0 := one_ne_zero
  exact ⟨hchar2, hm, hc,
    hammingMinDist_traceCode_of_ne_zero_of_charTwo_eq_one hm hchar2 hc,
    hammingMinDist_traceCode_of_ne_zero_of_charTwo_ne_at_one hm hchar2 hc⟩

private lemma three_le_card_of_ringChar_ne_two {K : Type*} [Field K] [Fintype K]
    (hchar : ringChar K ≠ 2) : 3 ≤ Fintype.card K := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hne2 : Fintype.card K ≠ 2 := fun h2 ↦ hchar (by
    have hdvd : ringChar K ∣ Fintype.card K :=
      (CharP.cast_eq_zero_iff K (ringChar K) (Fintype.card K)).mp (by simp)
    rw [h2] at hdvd
    exact (Nat.prime_dvd_prime_iff_eq (CharP.char_is_prime K (ringChar K))
      Nat.prime_two).mp hdvd)
  omega

/-- **Theorem 7 (Case 3: `c ≠ 0`, odd `q`, `0 < s`)**:
complete weight distribution of `traceCode K E s c`, determined from the first two Pless power
moments (`sum_weightDistribution_eq_pow_finrank` and `sum_mul_weightDistribution_of_isFullLength`).
-/
theorem weightDistribution_traceCode_of_ne_zero_of_odd {K E : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 0 < s) (hchar : ringChar K ≠ 2)
    {c : K} (hc : c ≠ 0) [Fintype (DefiningCoord K E s c)] :
    let q := Fintype.card K
    let w₁ := q ^ (2 * s - 2) * (q - 1)
    let w₂ := q ^ (2 * s - 2) * (q - 1) + 2 * q ^ (s - 1)
    let C := traceCode K E s c
    (C : Set (DefiningCoord K E s c → K)).weightDistribution 0 = 1 ∧
      (C : Set (DefiningCoord K E s c → K)).weightDistribution w₁ =
        (q ^ s + 1) * (q ^ s + q ^ (s - 1) - 2) / 2 ∧
      (C : Set (DefiningCoord K E s c → K)).weightDistribution w₂ =
        q ^ (s - 1) * (q - 1) * (q ^ s + 1) / 2 ∧
      (∀ j : ℕ, j ≠ 0 → j ≠ w₁ → j ≠ w₂ →
        (C : Set (DefiningCoord K E s c → K)).weightDistribution j = 0) := by
  classical
  have := Fintype.ofFinite E
  dsimp only
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  let w₁ := q ^ (2 * s - 2) * (q - 1)
  let w₂ := q ^ (2 * s - 2) * (q - 1) + 2 * q ^ (s - 1)
  have hw10 : 0 < w₁ := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  have hw20 : 0 < w₂ := by positivity
  have hw12 : w₁ ≠ w₂ := by
    have : 0 < q ^ (s - 1) := Nat.pow_pos (by omega)
    omega
  let S₁ : Set E := {b : E | b ≠ 0 ∧ hammingNorm (traceCodeMap K E s c b) = w₁}
  have hpart := weightDistribution_of_twoWeight_partition hm (traceCodeMap K E s c)
    (traceCodeMap_injective_of_ne_zero hm hs hc) hw10 hw20 hw12 S₁
    (fun _ hb ↦ hb.1)
    (fun _ hb ↦ hb.2)
    (fun b hb0 hbS ↦ by
      have h := hammingNorm_traceCodeMap_of_ne_zero_of_odd hm hs hchar hc hb0
      split_ifs at h with htb
      · exact False.elim (hbS ⟨hb0, h⟩)
      · rcases h with h1 | h2
        · exact False.elim (hbS ⟨hb0, h1⟩)
        · exact h2)
  dsimp only at hpart
  rw [← traceCode_def] at hpart
  let C : LinearCode K (DefiningCoord K E s c) := traceCode K E s c
  let n : ℕ := Fintype.card (DefiningCoord K E s c)
  have hlen : n = q ^ (s - 1) * (q ^ s + 1) := card_definingCoord_of_ne_zero hm hs hc
  have hk : Module.finrank K C = 2 * s := finrank_traceCode_of_ne_zero hm hs hc
  have hw1n : w₁ ≤ n := by
    rw [hlen]
    dsimp only [w₁]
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
  have hw2n : w₂ ≤ n := by
    rw [hlen]
    dsimp only [w₂]
    zify [hq.le]
    have h1 : (q : ℤ) ^ (2 * s - 2) * (q : ℤ) = (q : ℤ) ^ s * (q : ℤ) ^ (s - 1) := by
      by_cases hs1 : s = 1
      · subst hs1; simp
      · rw [← pow_succ, ← pow_add]; congr 1; omega
    have h2 : (q : ℤ) ^ (s - 1) ≤ (q : ℤ) ^ (2 * s - 2) :=
      pow_le_pow_right₀ (by omega) (by omega)
    have hpos1 : (0 : ℤ) ≤ (q : ℤ) ^ (s - 1) := by positivity
    have hpos2 : (0 : ℤ) ≤ (q : ℤ) ^ (2 * s - 2) := by positivity
    have hq3 : (3 : ℤ) ≤ (q : ℤ) := by
      have := three_le_card_of_ringChar_ne_two hchar
      omega
    nlinarith
  have hpl0 := LinearCode.sum_weightDistribution_eq_pow_finrank C
  have hpl1 := LinearCode.sum_mul_weightDistribution_of_isFullLength
    (hk ▸ (by omega : 1 ≤ 2 * s)) (isFullLength_traceCode s c)
  rw [hk, Nat.card_eq_fintype_card] at hpl0 hpl1
  have hsum0 : ∑ j ∈ Finset.range (n + 1),
      (C : Set (DefiningCoord K E s c → K)).weightDistribution j =
      1 + (C : Set (DefiningCoord K E s c → K)).weightDistribution w₁ +
        (C : Set (DefiningCoord K E s c → K)).weightDistribution w₂ := by
    have hmem0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hmem1 : w₁ ∈ (Finset.range (n + 1)).erase 0 :=
      Finset.mem_erase.mpr ⟨hw10.ne', Finset.mem_range.mpr (by omega)⟩
    have hmem2 : w₂ ∈ ((Finset.range (n + 1)).erase 0).erase w₁ :=
      Finset.mem_erase.mpr ⟨hw12.symm,
        Finset.mem_erase.mpr ⟨hw20.ne', Finset.mem_range.mpr (by omega)⟩⟩
    rw [← Finset.add_sum_erase _ _ hmem0,
      ← Finset.add_sum_erase _ _ hmem1,
      ← Finset.add_sum_erase _ _ hmem2]
    have hrest : ∑ j ∈ (((Finset.range (n + 1)).erase 0).erase w₁).erase w₂,
        (C : Set (DefiningCoord K E s c → K)).weightDistribution j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [Finset.mem_erase] at hj
      exact hpart.2.2.2 j hj.2.2.1 hj.2.1 hj.1
    dsimp only [C]
    rw [hrest, add_zero, hpart.1, add_assoc]
  have hsum1 : ∑ j ∈ Finset.range (n + 1),
      (j : ℤ) * ((C : Set (DefiningCoord K E s c → K)).weightDistribution j : ℤ) =
      (w₁ : ℤ) * ((C : Set (DefiningCoord K E s c → K)).weightDistribution w₁ : ℤ) +
        (w₂ : ℤ) * ((C : Set (DefiningCoord K E s c → K)).weightDistribution w₂ : ℤ) := by
    have hmem0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hmem1 : w₁ ∈ (Finset.range (n + 1)).erase 0 :=
      Finset.mem_erase.mpr ⟨hw10.ne', Finset.mem_range.mpr (by omega)⟩
    have hmem2 : w₂ ∈ ((Finset.range (n + 1)).erase 0).erase w₁ :=
      Finset.mem_erase.mpr ⟨hw12.symm,
        Finset.mem_erase.mpr ⟨hw20.ne', Finset.mem_range.mpr (by omega)⟩⟩
    rw [← Finset.add_sum_erase _ _ hmem0,
      ← Finset.add_sum_erase _ _ hmem1,
      ← Finset.add_sum_erase _ _ hmem2]
    have hrest : ∑ j ∈ (((Finset.range (n + 1)).erase 0).erase w₁).erase w₂,
        (j : ℤ) * ((C : Set (DefiningCoord K E s c → K)).weightDistribution j : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [Finset.mem_erase] at hj
      dsimp only [C]
      rw [hpart.2.2.2 j hj.2.2.1 hj.2.1 hj.1, Nat.cast_zero, mul_zero]
    rw [hrest, add_zero, Nat.cast_zero, zero_mul, zero_add]
  rw [hsum0] at hpl0
  rw [hsum1] at hpl1
  have htwo_Aw2 : 2 * (C : Set (DefiningCoord K E s c → K)).weightDistribution w₂ =
      q ^ (s - 1) * (q - 1) * (q ^ s + 1) := by
    zify [hq.le] at hpl0 ⊢
    dsimp only [C, n] at hpl1 hlen
    rw [hlen] at hpl1
    zify [hq.le] at hpl1
    have hw2_sub : (w₂ : ℤ) - (w₁ : ℤ) = 2 * (q : ℤ) ^ (s - 1) := by
      dsimp only [w₁, w₂]; push_cast; ring
    have hdiff : ((w₂ : ℤ) - (w₁ : ℤ)) *
        ((C : Set (DefiningCoord K E s c → K)).weightDistribution w₂ : ℤ) =
        (q : ℤ) ^ (2 * s - 1) * ((q : ℤ) - 1) * ((q : ℤ) ^ (s - 1) * ((q : ℤ) ^ s + 1)) -
          (w₁ : ℤ) * ((q : ℤ) ^ (2 * s) - 1) := by
      linear_combination hpl1 - (w₁ : ℤ) * hpl0
    rw [hw2_sub] at hdiff
    have hpow_2s : (q : ℤ) ^ (2 * s) = (q : ℤ) * ((q : ℤ) * (q : ℤ) ^ (2 * s - 2)) := by
      have : 2 * s = (2 * s - 2) + 1 + 1 := by omega
      conv_lhs => rw [this, pow_succ', pow_succ']
    have hpow_2s1 : (q : ℤ) ^ (2 * s - 1) = (q : ℤ) * (q : ℤ) ^ (2 * s - 2) := by
      have : 2 * s - 1 = (2 * s - 2) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hpow_2s2 : (q : ℤ) ^ (2 * s - 2) * (q : ℤ) = (q : ℤ) ^ s * (q : ℤ) ^ (s - 1) := by
      by_cases hs1 : s = 1
      · subst hs1; simp
      · rw [← pow_succ, ← pow_add]; congr 1; omega
    have hpow_2s3 : (q : ℤ) ^ (2 * s - 2) = (q : ℤ) ^ (s - 1) * (q : ℤ) ^ (s - 1) := by
      rw [← pow_add]; congr 1; omega
    dsimp only [w₁] at hdiff
    push_cast [hq.le] at hdiff
    have hmain_z : (q : ℤ) ^ (s - 1) *
        (2 * ((C : Set (DefiningCoord K E s c → K)).weightDistribution w₂ : ℤ)) =
        (q : ℤ) ^ (s - 1) * ((q : ℤ) ^ (s - 1) * ((q : ℤ) - 1) * ((q : ℤ) ^ s + 1)) := by
      calc (q : ℤ) ^ (s - 1) *
            (2 * ((C : Set (DefiningCoord K E s c → K)).weightDistribution w₂ : ℤ))
          = 2 * (q : ℤ) ^ (s - 1) *
              ((C : Set (DefiningCoord K E s c → K)).weightDistribution w₂ : ℤ) := by ring
        _ = (q : ℤ) ^ (2 * s - 1) * ((q : ℤ) - 1) *
              ((q : ℤ) ^ (s - 1) * ((q : ℤ) ^ s + 1)) -
            (q : ℤ) ^ (2 * s - 2) * ((q : ℤ) - 1) * ((q : ℤ) ^ (2 * s) - 1) := hdiff
        _ = ((q : ℤ) ^ (2 * s - 2) * (q : ℤ)) * ((q : ℤ) - 1) *
              ((q : ℤ) ^ (s - 1) * ((q : ℤ) ^ s + 1)) -
            ((q : ℤ) ^ (2 * s - 2) * (q : ℤ)) * ((q : ℤ) ^ (2 * s - 2) * (q : ℤ)) *
              ((q : ℤ) - 1) +
            (q : ℤ) ^ (2 * s - 2) * ((q : ℤ) - 1) := by
            rw [hpow_2s, hpow_2s1]; ring
        _ = ((q : ℤ) ^ s * (q : ℤ) ^ (s - 1)) * ((q : ℤ) - 1) *
              ((q : ℤ) ^ (s - 1) * ((q : ℤ) ^ s + 1)) -
            ((q : ℤ) ^ s * (q : ℤ) ^ (s - 1)) * ((q : ℤ) ^ s * (q : ℤ) ^ (s - 1)) *
              ((q : ℤ) - 1) +
            ((q : ℤ) ^ (s - 1) * (q : ℤ) ^ (s - 1)) * ((q : ℤ) - 1) := by
            rw [hpow_2s2, hpow_2s3]
        _ = (q : ℤ) ^ (s - 1) *
              ((q : ℤ) ^ (s - 1) * ((q : ℤ) - 1) * ((q : ℤ) ^ s + 1)) := by ring
    have hqs_ne : ((q : ℤ) ^ (s - 1)) ≠ 0 := pow_ne_zero _ (by omega)
    exact mul_left_cancel₀ hqs_ne hmain_z
  have hAw2 : (C : Set (DefiningCoord K E s c → K)).weightDistribution w₂ =
      q ^ (s - 1) * (q - 1) * (q ^ s + 1) / 2 := by
    have hdiv := congrArg (· / 2) htwo_Aw2
    simpa only [Nat.mul_div_cancel_left _ (by omega : 0 < 2)] using hdiv
  have htwo_Aw1 : 2 * (C : Set (DefiningCoord K E s c → K)).weightDistribution w₁ =
      (q ^ s + 1) * (q ^ s + q ^ (s - 1) - 2) := by
    have h2le : 2 ≤ q ^ s + q ^ (s - 1) := by
      have : 2 ≤ q ^ s := le_trans (by omega : 2 ≤ q) (Nat.le_self_pow hs.ne' q)
      omega
    have hle_aw2 : (C : Set (DefiningCoord K E s c → K)).weightDistribution w₂ ≤ q ^ (2 * s) := by
      dsimp only [q] at hpl0 ⊢
      omega
    have h2s_nat : Fintype.card K ^ (2 * s) = Fintype.card K ^ s * Fintype.card K ^ s := by
      rw [← pow_add]; congr 1; omega
    rw [h2s_nat] at hpl0
    zify [h2le, hle_aw2, hq.le] at hpl0 htwo_Aw2 ⊢
    dsimp only [q] at htwo_Aw2 ⊢
    have hqs : (Fintype.card K : ℤ) * (Fintype.card K : ℤ) ^ (s - 1) =
        (Fintype.card K : ℤ) ^ s := by
      rw [← pow_succ']; congr 1; omega
    linear_combination 2 * hpl0 - htwo_Aw2 - ((Fintype.card K : ℤ) ^ s + 1) * hqs
  have hAw1 : (C : Set (DefiningCoord K E s c → K)).weightDistribution w₁ =
      (q ^ s + 1) * (q ^ s + q ^ (s - 1) - 2) / 2 := by
    have hdiv := congrArg (· / 2) htwo_Aw1
    simpa only [Nat.mul_div_cancel_left _ (by omega : 0 < 2)] using hdiv
  change (traceCode K E s c : Set (DefiningCoord K E s c → K)).weightDistribution 0 = 1 ∧
    (traceCode K E s c : Set (DefiningCoord K E s c → K)).weightDistribution w₁ =
      (q ^ s + 1) * (q ^ s + q ^ (s - 1) - 2) / 2 ∧
    (traceCode K E s c : Set (DefiningCoord K E s c → K)).weightDistribution w₂ =
      q ^ (s - 1) * (q - 1) * (q ^ s + 1) / 2 ∧
    (∀ j : ℕ, j ≠ 0 → j ≠ w₁ → j ≠ w₂ →
      (traceCode K E s c : Set (DefiningCoord K E s c → K)).weightDistribution j = 0)
  exact ⟨hpart.1, hAw1, hAw2, hpart.2.2.2⟩

/-- **Theorem 7 (Case 3 univariate weight enumerator)**:
`MvPolynomial.eval₂ (Int.castRingHom R) ![1, z] (traceCode K E s c).weightEnumerator`
for `c ≠ 0` and odd `q`. -/
theorem weightEnumerator_traceCode_of_ne_zero_of_odd {K E R : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Field E] [Finite E] [Algebra K E] [CommRing R]
    {s : ℕ} (hm : Module.finrank K E = 2 * s) (hs : 0 < s) (hchar : ringChar K ≠ 2)
    {c : K} (hc : c ≠ 0) [Fintype (DefiningCoord K E s c)] (z : R) :
    let q := Fintype.card K
    let w₁ := q ^ (2 * s - 2) * (q - 1)
    let w₂ := q ^ (2 * s - 2) * (q - 1) + 2 * q ^ (s - 1)
    MvPolynomial.eval₂ (Int.castRingHom R) ![1, z]
        ((traceCode K E s c : Set (DefiningCoord K E s c → K)).weightEnumerator) =
      1 + ((q ^ s + 1) * (q ^ s + q ^ (s - 1) - 2) / 2 : ℕ) * z ^ w₁ +
        (q ^ (s - 1) * (q - 1) * (q ^ s + 1) / 2 : ℕ) * z ^ w₂ := by
  dsimp only
  let q := Fintype.card K
  have hq3 : 3 ≤ q := three_le_card_of_ringChar_ne_two hchar
  let w₁ := q ^ (2 * s - 2) * (q - 1)
  let w₂ := q ^ (2 * s - 2) * (q - 1) + 2 * q ^ (s - 1)
  have hw10 : 0 < w₁ := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  have hw20 : 0 < w₂ := by positivity
  have hw12 : w₁ ≠ w₂ := by
    have : 0 < q ^ (s - 1) := Nat.pow_pos (by omega)
    omega
  have hwd := weightDistribution_traceCode_of_ne_zero_of_odd hm hs hchar hc
  dsimp only at hwd
  have hpos_aw1 : 0 < (q ^ s + 1) * (q ^ s + q ^ (s - 1) - 2) / 2 := by
    have h2 : 3 ≤ q ^ s := le_trans hq3 (Nat.le_self_pow hs.ne' q)
    have h1 : 1 ≤ q ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
    exact Nat.div_pos
      (Nat.mul_le_mul (by omega : 2 ≤ q ^ s + 1) (by omega : 1 ≤ q ^ s + q ^ (s - 1) - 2))
      (by omega)
  have hpos_aw2 : 0 < q ^ (s - 1) * (q - 1) * (q ^ s + 1) / 2 := by
    have h1 : 1 ≤ q ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
    have h2 : 3 ≤ q ^ s := le_trans hq3 (Nat.le_self_pow hs.ne' q)
    exact Nat.div_pos
      (Nat.mul_le_mul (Nat.mul_le_mul h1 (by omega : 2 ≤ q - 1)) (by omega : 1 ≤ q ^ s + 1))
      (by omega)
  have hw1n : w₁ ≤ Fintype.card (DefiningCoord K E s c) := by
    obtain ⟨x, _, hwt⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp (by
      rw [hwd.2.1]; exact hpos_aw1.ne')
    calc w₁ = hammingNorm x := hwt.symm
      _ ≤ Fintype.card (DefiningCoord K E s c) := hammingNorm_le_card_fintype
  have hw2n : w₂ ≤ Fintype.card (DefiningCoord K E s c) := by
    obtain ⟨x, _, hwt⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp (by
      rw [hwd.2.2.1]; exact hpos_aw2.ne')
    calc w₂ = hammingNorm x := hwt.symm
      _ ≤ Fintype.card (DefiningCoord K E s c) := hammingNorm_le_card_fintype
  have hwe := weightEnumerator_of_twoWeight (traceCode K E s c) hw1n hw2n hw10 hw20 hw12
    hwd.1 hwd.2.2.2
  rw [hwe, eval₂_add, eval₂_add, eval₂_monomial, eval₂_monomial, eval₂_monomial,
    hwd.2.1, hwd.2.2.1]
  simp [q, w₁, w₂]
  norm_cast

/-- Minimum distance of `traceCode K E s c` (`c ≠ 0`, odd `q`, `0 < s`) is `q^{2s-2}(q - 1)`. -/
theorem hammingMinDist_traceCode_of_ne_zero_of_odd {K E : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 0 < s) (hchar : ringChar K ≠ 2)
    {c : K} (hc : c ≠ 0) [Fintype (DefiningCoord K E s c)] :
    ((traceCode K E s c : Set (DefiningCoord K E s c → K)).hammingMinDist) =
      Fintype.card K ^ (2 * s - 2) * (Fintype.card K - 1) := by
  let q := Fintype.card K
  have hq3 : 3 ≤ q := three_le_card_of_ringChar_ne_two hchar
  let w₁ := q ^ (2 * s - 2) * (q - 1)
  let w₂ := q ^ (2 * s - 2) * (q - 1) + 2 * q ^ (s - 1)
  have hw10 : 0 < w₁ := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  have hw12 : w₁ < w₂ := by
    have : 0 < 2 * q ^ (s - 1) := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    omega
  have hwd := weightDistribution_traceCode_of_ne_zero_of_odd hm hs hchar hc
  dsimp only at hwd
  have hpos_aw1 : 0 < (q ^ s + 1) * (q ^ s + q ^ (s - 1) - 2) / 2 := by
    have h2 : 3 ≤ q ^ s := le_trans hq3 (Nat.le_self_pow hs.ne' q)
    have h1 : 1 ≤ q ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
    exact Nat.div_pos
      (Nat.mul_le_mul (by omega : 2 ≤ q ^ s + 1) (by omega : 1 ≤ q ^ s + q ^ (s - 1) - 2))
      (by omega)
  have hw1_ne :
      (traceCode K E s c : Set (DefiningCoord K E s c → K)).weightDistribution w₁ ≠ 0 := by
    rw [hwd.2.1]; exact hpos_aw1.ne'
  erw [Set.hammingMinDist_eq_sInf_weightDistribution
    (E := (traceCode K E s c).toAddSubgroup) (Set.toFinite _)]
  refine le_antisymm ?_ ?_
  · exact Nat.sInf_le ⟨hw10, hw1_ne⟩
  · refine le_csInf ⟨w₁, hw10, hw1_ne⟩ ?_
    rintro j ⟨hj0, hj_ne⟩
    by_contra hlt
    exact hj_ne (hwd.2.2.2 j hj0.ne' (by omega) (by omega))

end TheoremOne

end Papers.arxiv_2103_13633
