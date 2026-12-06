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

import Papers.arxiv_2103_13633.CharacterSums

/-!
# Codeword Hamming Weights, Dimension, and Full-Length Property of `\mathcal{C}_D`

Formalizes the codeword weight formulas (`main.tex:473-520`, Eqs. (3)–(4)) and the structural
properties of the trace code `traceCode K E s c` from Heng, Li, Du, and Chen
(`arXiv:2103.13633v1`, Section 3):

1. **Exact Hamming weights of nonzero codewords (`main.tex:473-520`)**:
   evaluates `hammingNorm (traceCodeMap K E s c b)` for `b ≠ 0` by expressing the zero-trace
   fiber cardinality in `definingSet K E s c` in terms of `charTripleSum K E s c b`.
2. **Injectivity, dimension, and full-length property**:
   proves that `traceCodeMap K E s c` is injective (`c = 0, s > 1` or `c ≠ 0, s > 0`), so
   `traceCode K E s c` has dimension `2 * s` and is full-length (`IsFullLength`).

## Main declarations

* `Papers.arxiv_2103_13633.hammingNorm_traceCodeMap_of_zero_of_ne_zero`,
  `Papers.arxiv_2103_13633.hammingNorm_traceCodeMap_of_ne_zero_of_charTwo`,
  `Papers.arxiv_2103_13633.hammingNorm_traceCodeMap_of_ne_zero_of_odd`.
* `Papers.arxiv_2103_13633.traceCodeMap_injective_of_zero`,
  `Papers.arxiv_2103_13633.traceCodeMap_injective_of_ne_zero`,
  `Papers.arxiv_2103_13633.finrank_traceCode_of_zero`,
  `Papers.arxiv_2103_13633.finrank_traceCode_of_ne_zero`,
  `Papers.arxiv_2103_13633.isFullLength_traceCode`,
  `Papers.arxiv_2103_13633.card_erase_zero_trace_norm_eq_zero`.

## Source correspondence

* `main.tex` (`arXiv:2103.13633v1`):
  * Codeword weight formulas (`main.tex:473-520`):
    `hammingNorm_traceCodeMap_of_zero_of_ne_zero`,
    `hammingNorm_traceCodeMap_of_ne_zero_of_charTwo`,
    `hammingNorm_traceCodeMap_of_ne_zero_of_odd`.
  * Dimension `2s` and full-length property (Theorem 7, `main.tex:465-470`):
    `finrank_traceCode_of_zero`, `finrank_traceCode_of_ne_zero`, `isFullLength_traceCode`.
-/

public section

namespace Papers.arxiv_2103_13633

open Finset MvPolynomial TauCeti
open scoped BigOperators

/-! ### 1. Exact Hamming Weights of Nonzero Codewords (`main.tex:473-520`) -/

section CodewordWeights

/-- Character-sum identity for the Hamming weight of `traceCodeMap K E s c b` (`b ≠ 0`):
`q^2 * wt(c_b) = q(q-1) * |D| + (q - 1) - S_c(b)`. -/
private lemma card_sq_mul_hammingNorm_traceCodeMap {K E : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Field E] [Fintype E] [DecidableEq E] [Algebra K E]
    (s : ℕ) (c : K) {b : E} (hb : b ≠ 0) [Fintype (DefiningCoord K E s c)] :
    ((Fintype.card K : ℂ) ^ 2) * (hammingNorm (traceCodeMap K E s c b) : ℂ) =
      (Fintype.card K : ℂ) * ((Fintype.card K : ℂ) - 1) *
          (Fintype.card (DefiningCoord K E s c) : ℂ) +
        ((Fintype.card K : ℂ) - 1) -
        charTripleSum K E s c b := by
  let χ : AddChar K ℂ := AddChar.FiniteField.stdAddChar K
  have hχ : χ.IsPrimitive := AddChar.FiniteField.isPrimitive_stdAddChar K
  let q : ℂ := (Fintype.card K : ℂ)
  let N₀ := (Finset.univ.filter (fun d : DefiningCoord K E s c ↦
    Algebra.trace K E (b * d.1) = 0)).card
  have hN₀_wt : hammingNorm (traceCodeMap K E s c b) =
      Fintype.card (DefiningCoord K E s c) - N₀ := by
    rw [hammingNorm_traceCodeMap inferInstance]
    congr 1
    dsimp only [N₀]
    rw [← Set.ncard_coe_finset]
    refine @Set.ncard_congr E (DefiningCoord K E s c)
      {x : E | x ∈ definingSet K E s c ∧ Algebra.trace K E (b * x) = 0}
      (↑(Finset.univ.filter fun d : DefiningCoord K E s c ↦ Algebra.trace K E (b * d.1) = 0))
      (fun x hx ↦ ⟨x, hx.1⟩)
      (fun x hx ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2⟩))
      (fun _ _ _ _ h ↦ Subtype.mk.inj h)
      (fun d hd ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at hd
        exact ⟨d.1, ⟨d.2, hd.2⟩, rfl⟩)
  have hN₀_le : N₀ ≤ Fintype.card (DefiningCoord K E s c) := by
    calc N₀ ≤ (Finset.univ : Finset (DefiningCoord K E s c)).card := Finset.card_filter_le _ _
      _ = Fintype.card (DefiningCoord K E s c) := Finset.card_univ
  have hN₀_formula : q ^ 2 * (N₀ : ℂ) =
      q * (Fintype.card (DefiningCoord K E s c) : ℂ) -
        ((Fintype.card K : ℂ) - 1) +
        charTripleSum K E s c b := by
    have h1 : q * (N₀ : ℂ) =
        ∑ d : DefiningCoord K E s c, ∑ y : K,
          χ (y * Algebra.trace K E (b * d.1)) := by
      dsimp only [N₀, q]
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      by_cases htr : Algebra.trace K E (b * d.1) = 0
      · simp [htr]
      · simp only [htr, ↓reduceIte, Nat.cast_zero, mul_zero]
        have horth := AddChar.sum_mulShift (Algebra.trace K E (b * d.1)) hχ
        simpa [htr, mul_comm] using horth.symm
    have hsplit_y : (∑ d : DefiningCoord K E s c, ∑ y : K,
          χ (y * Algebra.trace K E (b * d.1))) =
        (Fintype.card (DefiningCoord K E s c) : ℂ) +
          ∑ y ∈ Finset.univ.erase (0 : K), ∑ d : DefiningCoord K E s c,
            χ (y * Algebra.trace K E (b * d.1)) := by
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
      simp
    have hinner : ∀ y ∈ Finset.univ.erase (0 : K),
        q * (∑ d : DefiningCoord K E s c, χ (y * Algebra.trace K E (b * d.1))) =
          ∑ x ∈ Finset.univ.erase (0 : E), ∑ z : K,
            χ (z * (Algebra.trace K (intermediateSubfield K E s)
                  (Algebra.norm (intermediateSubfield K E s) x) + c) +
              y * Algebra.trace K E (b * x)) := by
      intro y hy
      have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
      have hsum_d : (∑ d : DefiningCoord K E s c, χ (y * Algebra.trace K E (b * d.1))) =
          ∑ x ∈ Finset.univ.erase (0 : E),
            if Algebra.trace K (intermediateSubfield K E s)
              (Algebra.norm (intermediateSubfield K E s) x) + c = 0
            then χ (y * Algebra.trace K E (b * x)) else 0 := by
        rw [← Finset.sum_subtype ((Finset.univ.erase (0 : E)).filter
              (fun x : E ↦ Algebra.trace K (intermediateSubfield K E s)
                (Algebra.norm (intermediateSubfield K E s) x) + c = 0))
            (fun x ↦ by simp [and_comm])
            (fun x : E ↦ χ (y * Algebra.trace K E (b * x)))]
        rw [Finset.sum_filter]
      rw [hsum_d, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hfactor : (∑ z : K, χ (z * (Algebra.trace K (intermediateSubfield K E s)
              (Algebra.norm (intermediateSubfield K E s) x) + c) +
            y * Algebra.trace K E (b * x))) =
          (∑ z : K, χ (z * (Algebra.trace K (intermediateSubfield K E s)
              (Algebra.norm (intermediateSubfield K E s) x) + c))) *
            χ (y * Algebra.trace K E (b * x)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [AddChar.map_add_eq_mul]
      rw [hfactor]
      by_cases htr : Algebra.trace K (intermediateSubfield K E s)
          (Algebra.norm (intermediateSubfield K E s) x) + c = 0
      · simp [htr, q]
      · have horth := AddChar.sum_mulShift
          (Algebra.trace K (intermediateSubfield K E s)
            (Algebra.norm (intermediateSubfield K E s) x) + c) hχ
        simp only [htr, ↓reduceIte] at horth
        have horth' : (∑ z : K, χ (z * (Algebra.trace K (intermediateSubfield K E s)
              (Algebra.norm (intermediateSubfield K E s) x) + c))) = 0 := by
          simpa [mul_comm] using horth
        simp [htr, horth']
    have hmul_q : q ^ 2 * (N₀ : ℂ) = q * (q * (N₀ : ℂ)) := by ring
    rw [hmul_q, h1, hsplit_y, mul_add, Finset.mul_sum]
    have hsum_yz : (∑ y ∈ Finset.univ.erase (0 : K),
          q * ∑ d : DefiningCoord K E s c, χ (y * Algebra.trace K E (b * d.1))) =
        ∑ y ∈ Finset.univ.erase (0 : K), ∑ x ∈ Finset.univ.erase (0 : E), ∑ z : K,
          χ (z * (Algebra.trace K (intermediateSubfield K E s)
                (Algebra.norm (intermediateSubfield K E s) x) + c) +
            y * Algebra.trace K E (b * x)) :=
      Finset.sum_congr rfl hinner
    rw [hsum_yz]
    have hsplit_z : (∑ y ∈ Finset.univ.erase (0 : K), ∑ x ∈ Finset.univ.erase (0 : E), ∑ z : K,
          χ (z * (Algebra.trace K (intermediateSubfield K E s)
                (Algebra.norm (intermediateSubfield K E s) x) + c) +
            y * Algebra.trace K E (b * x))) =
        (∑ y ∈ Finset.univ.erase (0 : K), ∑ x ∈ Finset.univ.erase (0 : E),
            χ (y * Algebra.trace K E (b * x))) +
          ∑ y ∈ Finset.univ.erase (0 : K), ∑ z ∈ Finset.univ.erase (0 : K),
            ∑ x ∈ Finset.univ.erase (0 : E),
              χ (z * (Algebra.trace K (intermediateSubfield K E s)
                    (Algebra.norm (intermediateSubfield K E s) x) + c) +
                y * Algebra.trace K E (b * x)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
      simp
    rw [hsplit_z]
    have h_z0 : (∑ y ∈ Finset.univ.erase (0 : K), ∑ x ∈ Finset.univ.erase (0 : E),
          χ (y * Algebra.trace K E (b * x))) =
        -((Fintype.card K : ℂ) - 1) := by
      have hterm : ∀ y ∈ Finset.univ.erase (0 : K),
          (∑ x ∈ Finset.univ.erase (0 : E), χ (y * Algebra.trace K E (b * x))) = -1 := by
        intro y hy
        have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
        have hsum_E : (∑ x : E, χ (y * Algebra.trace K E (b * x))) = 0 := by
          have hlin : ∀ x : E, χ (y * Algebra.trace K E (b * x)) =
              AddChar.FiniteField.stdAddChar E ((algebraMap K E y * b) * x) := by
            intro x
            have htr_smul : Algebra.trace K E ((algebraMap K E y * b) * x) =
                y * Algebra.trace K E (b * x) := by
              rw [mul_assoc, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
            rw [← htr_smul]
            dsimp only [χ]
            rw [← AddChar.FiniteField.traceLift_stdAddChar (K := K) (E := E),
              AddChar.traceLift_apply]
          simp_rw [hlin]
          have horth := AddChar.sum_mulShift (algebraMap K E y * b)
            (AddChar.FiniteField.isPrimitive_stdAddChar E)
          simp only [mul_eq_zero, map_eq_zero, hy0, hb, or_self, ↓reduceIte] at horth
          simpa [mul_comm] using horth
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : E))] at hsum_E
        simp only [mul_zero, map_zero, AddChar.map_zero_eq_one] at hsum_E
        linear_combination hsum_E
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
      ring
    have h_triple : (∑ y ∈ Finset.univ.erase (0 : K), ∑ z ∈ Finset.univ.erase (0 : K),
          ∑ x ∈ Finset.univ.erase (0 : E),
            χ (z * (Algebra.trace K (intermediateSubfield K E s)
                  (Algebra.norm (intermediateSubfield K E s) x) + c) +
              y * Algebra.trace K E (b * x))) =
        charTripleSum K E s c b := by
      conv_lhs => enter [2, y]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
        Finset.sum_congr rfl fun z _ ↦ ?_
      dsimp only [χ]
      have harg : z * (Algebra.trace K (intermediateSubfield K E s)
            (Algebra.norm (intermediateSubfield K E s) x) + c) +
          y * Algebra.trace K E (b * x) =
        z * c + (y * Algebra.trace K E (b * x) +
          z * Algebra.trace K (intermediateSubfield K E s)
            (Algebra.norm (intermediateSubfield K E s) x)) := by ring
      rw [harg, AddChar.map_add_eq_mul]
    rw [h_z0, h_triple]
    ring
  rw [hN₀_wt, Nat.cast_sub hN₀_le, mul_sub]
  linear_combination -hN₀_formula

private lemma complex_card_pow_sub_one_mul (q : ℂ) {s : ℕ} (hs : 0 < s) :
    q ^ (s - 1) * q = q ^ s := by
  rw [← pow_succ]; congr 1; omega

private lemma complex_card_lhs_factor (q : ℂ) (s : ℕ) :
    q * (q - 1) * (q ^ (s - 1) * (q ^ s + 1)) =
      (q - 1) * (q ^ (s - 1) * q) * (q ^ s + 1) := by
  ring

private lemma complex_card_sq_mul_zero_weight (q : ℂ) (s : ℕ) :
    q ^ 2 * (q ^ (2 * s - 2) * (q - 1)) = (q ^ (2 * s - 2) * q ^ 2) * (q - 1) := by
  ring

/-- **Weight formula (`main.tex:496-500`, `c = 0`, `s > 1`, `b ≠ 0`)**: exact Hamming weight of
`traceCodeMap K E s 0 b` is `(q^{2s-2} - q^{s-1})(q - 1)` if `Tr_{F_s/K}(N_{E/F_s}(b)) ≠ 0`, and
`q^{2s-2}(q - 1)` if `Tr_{F_s/K}(N_{E/F_s}(b)) = 0`. -/
theorem hammingNorm_traceCodeMap_of_zero_of_ne_zero {K E : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 1 < s) {b : E} (hb : b ≠ 0)
    [Fintype (DefiningCoord K E s 0)] :
    hammingNorm (traceCodeMap K E s 0 b) =
      if Algebra.trace K (intermediateSubfield K E s)
          (Algebra.norm (intermediateSubfield K E s) b) = 0
      then Fintype.card K ^ (2 * s - 2) * (Fintype.card K - 1)
      else (Fintype.card K ^ (2 * s - 2) - Fintype.card K ^ (s - 1)) * (Fintype.card K - 1) := by
  have := Fintype.ofFinite E
  let _ : DecidableEq E := Classical.decEq E
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hwt_c := card_sq_mul_hammingNorm_traceCodeMap s (0 : K) hb
  have hcardD := card_definingCoord_of_zero hm (by omega : 0 < s)
  rw [hcardD, charTripleSum_of_zero hm (by omega) b] at hwt_c
  have hpow1 : ((Fintype.card K : ℂ) ^ (2 * s - 2)) * ((Fintype.card K : ℂ) ^ 2) =
      (Fintype.card K : ℂ) ^ s * (Fintype.card K : ℂ) ^ s := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hpow2 := complex_card_pow_sub_one_mul (Fintype.card K : ℂ) (by omega : 0 < s)
  have hlhs_factor : (Fintype.card K : ℂ) * ((Fintype.card K : ℂ) - 1) *
        (((Fintype.card K : ℂ) ^ s + 1) * ((Fintype.card K : ℂ) ^ (s - 1) - 1)) =
      ((Fintype.card K : ℂ) - 1) * ((Fintype.card K : ℂ) ^ s + 1) *
        ((Fintype.card K : ℂ) ^ (s - 1) * (Fintype.card K : ℂ) - (Fintype.card K : ℂ)) := by
    ring
  split_ifs at hwt_c ⊢ with htb
  · have hnat : Fintype.card K ^ 2 * hammingNorm (traceCodeMap K E s 0 b) =
        Fintype.card K ^ 2 * (Fintype.card K ^ (2 * s - 2) * (Fintype.card K - 1)) := by
      have hint : ((Fintype.card K ^ 2 * hammingNorm (traceCodeMap K E s 0 b) : ℕ) : ℂ) =
          ((Fintype.card K ^ 2 *
            (Fintype.card K ^ (2 * s - 2) * (Fintype.card K - 1)) : ℕ) : ℂ) := by
        push_cast [hq.le, Nat.one_le_pow (s - 1) (Fintype.card K) Fintype.card_pos] at hwt_c ⊢
        rw [hwt_c, hlhs_factor, hpow2, complex_card_sq_mul_zero_weight, hpow1]
        ring
      exact Nat.cast_injective hint
    exact Nat.mul_left_cancel (sq_pos_of_pos Fintype.card_pos) hnat
  · have hle : Fintype.card K ^ (s - 1) ≤ Fintype.card K ^ (2 * s - 2) :=
      Nat.pow_le_pow_right hq.le (by omega)
    have hnat : Fintype.card K ^ 2 * hammingNorm (traceCodeMap K E s 0 b) =
        Fintype.card K ^ 2 *
          ((Fintype.card K ^ (2 * s - 2) - Fintype.card K ^ (s - 1)) * (Fintype.card K - 1)) := by
      have hint : ((Fintype.card K ^ 2 * hammingNorm (traceCodeMap K E s 0 b) : ℕ) : ℂ) =
          ((Fintype.card K ^ 2 *
            ((Fintype.card K ^ (2 * s - 2) - Fintype.card K ^ (s - 1)) *
              (Fintype.card K - 1)) : ℕ) : ℂ) := by
        push_cast [hq.le, hle, Nat.one_le_pow (s - 1) (Fintype.card K) Fintype.card_pos] at hwt_c ⊢
        rw [hwt_c, hlhs_factor, hpow2]
        have hrhs : ((Fintype.card K : ℂ) ^ 2) *
              (((Fintype.card K : ℂ) ^ (2 * s - 2) - (Fintype.card K : ℂ) ^ (s - 1)) *
                ((Fintype.card K : ℂ) - 1)) =
            (((Fintype.card K : ℂ) ^ (2 * s - 2)) * ((Fintype.card K : ℂ) ^ 2) -
              (((Fintype.card K : ℂ) ^ (s - 1)) * (Fintype.card K : ℂ)) * (Fintype.card K : ℂ)) *
              ((Fintype.card K : ℂ) - 1) := by ring
        rw [hrhs, hpow1, hpow2]
        ring
      exact Nat.cast_injective hint
    exact Nat.mul_left_cancel (sq_pos_of_pos Fintype.card_pos) hnat

/-- **Weight formula (`main.tex:508-513`, `c ≠ 0`, even `q`, `0 < s`, `b ≠ 0`)**: exact Hamming
`traceCodeMap K E s c b` is `q^{2s-2}(q - 1)` if `Tr_{F_s/K}(N_{E/F_s}(b)) = 0`, and
`q^{2s-2}(q - 1) + q^{s-1}` otherwise. -/
theorem hammingNorm_traceCodeMap_of_ne_zero_of_charTwo {K E : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 0 < s) (hchar2 : ringChar K = 2)
    {c : K} (hc : c ≠ 0) {b : E} (hb : b ≠ 0) [Fintype (DefiningCoord K E s c)] :
    hammingNorm (traceCodeMap K E s c b) =
      if Algebra.trace K (intermediateSubfield K E s)
          (Algebra.norm (intermediateSubfield K E s) b) = 0
      then Fintype.card K ^ (2 * s - 2) * (Fintype.card K - 1)
      else Fintype.card K ^ (2 * s - 2) * (Fintype.card K - 1) + Fintype.card K ^ (s - 1) := by
  have := Fintype.ofFinite E
  let _ : DecidableEq E := Classical.decEq E
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hwt_c := card_sq_mul_hammingNorm_traceCodeMap s c hb
  have hcardD := card_definingCoord_of_ne_zero hm hs hc
  rw [hcardD, charTripleSum_of_ne_zero_of_charTwo hm hs hchar2 hc b] at hwt_c
  have hpow1 : ((Fintype.card K : ℂ) ^ (2 * s - 2)) * ((Fintype.card K : ℂ) ^ 2) =
      (((Fintype.card K : ℂ) ^ (s - 1)) * (Fintype.card K : ℂ)) * ((Fintype.card K : ℂ) ^ s) := by
    by_cases hs1 : s = 1
    · subst hs1; simp; ring
    · rw [← pow_succ, ← pow_add, ← pow_add]; congr 1; omega
  have hpow2 := complex_card_pow_sub_one_mul (Fintype.card K : ℂ) hs
  have hlhs_factor := complex_card_lhs_factor (Fintype.card K : ℂ) s
  split_ifs at hwt_c ⊢ with htb
  · have hnat : Fintype.card K ^ 2 * hammingNorm (traceCodeMap K E s c b) =
        Fintype.card K ^ 2 * (Fintype.card K ^ (2 * s - 2) * (Fintype.card K - 1)) := by
      have hint : ((Fintype.card K ^ 2 * hammingNorm (traceCodeMap K E s c b) : ℕ) : ℂ) =
          ((Fintype.card K ^ 2 *
            (Fintype.card K ^ (2 * s - 2) * (Fintype.card K - 1)) : ℕ) : ℂ) := by
        push_cast [hq.le] at hwt_c ⊢
        rw [hwt_c, hlhs_factor, hpow2]
        have hrhs : ((Fintype.card K : ℂ) ^ 2) *
              ((Fintype.card K : ℂ) ^ (2 * s - 2) * ((Fintype.card K : ℂ) - 1)) =
            (((Fintype.card K : ℂ) ^ (2 * s - 2)) * ((Fintype.card K : ℂ) ^ 2)) *
              ((Fintype.card K : ℂ) - 1) := by ring
        rw [hrhs, hpow1, hpow2]
        ring
      exact Nat.cast_injective hint
    exact Nat.mul_left_cancel (sq_pos_of_pos Fintype.card_pos) hnat
  · have hnat : Fintype.card K ^ 2 * hammingNorm (traceCodeMap K E s c b) =
        Fintype.card K ^ 2 *
          (Fintype.card K ^ (2 * s - 2) * (Fintype.card K - 1) + Fintype.card K ^ (s - 1)) := by
      have hint : ((Fintype.card K ^ 2 * hammingNorm (traceCodeMap K E s c b) : ℕ) : ℂ) =
          ((Fintype.card K ^ 2 *
            (Fintype.card K ^ (2 * s - 2) * (Fintype.card K - 1) +
              Fintype.card K ^ (s - 1)) : ℕ) : ℂ) := by
        push_cast [hq.le] at hwt_c ⊢
        rw [hwt_c, hlhs_factor, hpow2]
        have hrhs : ((Fintype.card K : ℂ) ^ 2) *
              ((Fintype.card K : ℂ) ^ (2 * s - 2) * ((Fintype.card K : ℂ) - 1) +
                (Fintype.card K : ℂ) ^ (s - 1)) =
            (((Fintype.card K : ℂ) ^ (2 * s - 2)) * ((Fintype.card K : ℂ) ^ 2)) *
              ((Fintype.card K : ℂ) - 1) +
              (((Fintype.card K : ℂ) ^ (s - 1)) * (Fintype.card K : ℂ)) * (Fintype.card K : ℂ) := by
          ring
        rw [hrhs, hpow1, hpow2]
        ring
      exact Nat.cast_injective hint
    exact Nat.mul_left_cancel (sq_pos_of_pos Fintype.card_pos) hnat

/-- **Weight formula (`main.tex:515-520`, `c ≠ 0`, odd `q`, `0 < s`, `b ≠ 0`)**: exact Hamming
`traceCodeMap K E s c b` is `q^{2s-2}(q - 1)` when `Tr_{F_s/K}(N_{E/F_s}(b)) = 0`, and lies in
`{q^{2s-2}(q - 1), q^{2s-2}(q - 1) + 2 q^{s-1}}` otherwise. -/
theorem hammingNorm_traceCodeMap_of_ne_zero_of_odd {K E : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 0 < s) (hchar2 : ringChar K ≠ 2)
    {c : K} (hc : c ≠ 0) {b : E} (hb : b ≠ 0) [Fintype (DefiningCoord K E s c)] :
    if Algebra.trace K (intermediateSubfield K E s)
        (Algebra.norm (intermediateSubfield K E s) b) = 0
    then hammingNorm (traceCodeMap K E s c b) =
      Fintype.card K ^ (2 * s - 2) * (Fintype.card K - 1)
    else hammingNorm (traceCodeMap K E s c b) =
        Fintype.card K ^ (2 * s - 2) * (Fintype.card K - 1) ∨
      hammingNorm (traceCodeMap K E s c b) =
        Fintype.card K ^ (2 * s - 2) * (Fintype.card K - 1) + 2 * Fintype.card K ^ (s - 1) := by
  have := Fintype.ofFinite E
  let _ : DecidableEq E := Classical.decEq E
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hwt_c := card_sq_mul_hammingNorm_traceCodeMap s c hb
  have hcardD := card_definingCoord_of_ne_zero hm hs hc
  rw [hcardD] at hwt_c
  have hΩ := charTripleSum_of_ne_zero_of_odd hm hs hchar2 hc b
  dsimp only at hΩ
  have hpow1 : ((Fintype.card K : ℂ) ^ (2 * s - 2)) * ((Fintype.card K : ℂ) ^ 2) =
      (((Fintype.card K : ℂ) ^ (s - 1)) * (Fintype.card K : ℂ)) * ((Fintype.card K : ℂ) ^ s) := by
    by_cases hs1 : s = 1
    · subst hs1; simp; ring
    · rw [← pow_succ, ← pow_add, ← pow_add]; congr 1; omega
  have hpow2 := complex_card_pow_sub_one_mul (Fintype.card K : ℂ) hs
  have hlhs_factor := complex_card_lhs_factor (Fintype.card K : ℂ) s
  have hcase0 :
      charTripleSum K E s c b = ((Fintype.card K : ℂ) ^ s + 1) * ((Fintype.card K : ℂ) - 1) →
      hammingNorm (traceCodeMap K E s c b) =
        Fintype.card K ^ (2 * s - 2) * (Fintype.card K - 1) := by
    intro hΩ0
    rw [hΩ0] at hwt_c
    have hnat : Fintype.card K ^ 2 * hammingNorm (traceCodeMap K E s c b) =
        Fintype.card K ^ 2 * (Fintype.card K ^ (2 * s - 2) * (Fintype.card K - 1)) := by
      have hint : ((Fintype.card K ^ 2 * hammingNorm (traceCodeMap K E s c b) : ℕ) : ℂ) =
          ((Fintype.card K ^ 2 *
            (Fintype.card K ^ (2 * s - 2) * (Fintype.card K - 1)) : ℕ) : ℂ) := by
        push_cast [hq.le] at hwt_c ⊢
        rw [hwt_c, hlhs_factor, hpow2]
        have hrhs : ((Fintype.card K : ℂ) ^ 2) *
              ((Fintype.card K : ℂ) ^ (2 * s - 2) * ((Fintype.card K : ℂ) - 1)) =
            (((Fintype.card K : ℂ) ^ (2 * s - 2)) * ((Fintype.card K : ℂ) ^ 2)) *
              ((Fintype.card K : ℂ) - 1) := by ring
        rw [hrhs, hpow1, hpow2]
        ring
      exact Nat.cast_injective hint
    exact Nat.mul_left_cancel (sq_pos_of_pos Fintype.card_pos) hnat
  have hcase2 : charTripleSum K E s c b =
      ((Fintype.card K : ℂ) - 1) - (Fintype.card K : ℂ) ^ s -
        (Fintype.card K : ℂ) ^ (s + 1) →
      hammingNorm (traceCodeMap K E s c b) =
        Fintype.card K ^ (2 * s - 2) * (Fintype.card K - 1) + 2 * Fintype.card K ^ (s - 1) := by
    intro hΩ2
    rw [hΩ2] at hwt_c
    have hpow3 : (Fintype.card K : ℂ) ^ (s + 1) =
        (((Fintype.card K : ℂ) ^ (s - 1)) * (Fintype.card K : ℂ)) * (Fintype.card K : ℂ) := by
      rw [← pow_succ, ← pow_succ]; congr 1; omega
    have hnat : Fintype.card K ^ 2 * hammingNorm (traceCodeMap K E s c b) =
        Fintype.card K ^ 2 *
          (Fintype.card K ^ (2 * s - 2) * (Fintype.card K - 1) +
            2 * Fintype.card K ^ (s - 1)) := by
      have hint : ((Fintype.card K ^ 2 * hammingNorm (traceCodeMap K E s c b) : ℕ) : ℂ) =
          ((Fintype.card K ^ 2 *
            (Fintype.card K ^ (2 * s - 2) * (Fintype.card K - 1) +
              2 * Fintype.card K ^ (s - 1)) : ℕ) : ℂ) := by
        push_cast [hq.le] at hwt_c ⊢
        rw [hwt_c, hlhs_factor, hpow3, hpow2]
        have hrhs : ((Fintype.card K : ℂ) ^ 2) *
              ((Fintype.card K : ℂ) ^ (2 * s - 2) * ((Fintype.card K : ℂ) - 1) +
                2 * (Fintype.card K : ℂ) ^ (s - 1)) =
            (((Fintype.card K : ℂ) ^ (2 * s - 2)) * ((Fintype.card K : ℂ) ^ 2)) *
              ((Fintype.card K : ℂ) - 1) +
              2 * (((Fintype.card K : ℂ) ^ (s - 1)) * (Fintype.card K : ℂ)) *
                (Fintype.card K : ℂ) := by
          ring
        rw [hrhs, hpow1, hpow2]
        ring
      exact Nat.cast_injective hint
    exact Nat.mul_left_cancel (sq_pos_of_pos Fintype.card_pos) hnat
  split_ifs at hΩ ⊢ with htb
  · exact hcase0 hΩ
  · let _ := ZMod.algebra K (ringChar K)
    have harg_ne : -c * Algebra.trace K (intermediateSubfield K E s)
        (Algebra.norm (intermediateSubfield K E s) b) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr hc) htb
    have hquad_or : quadraticChar K (-c * Algebra.trace K (intermediateSubfield K E s)
          (Algebra.norm (intermediateSubfield K E s) b)) = 1 ∨
        quadraticChar K (-c * Algebra.trace K (intermediateSubfield K E s)
          (Algebra.norm (intermediateSubfield K E s) b)) = -1 :=
      sq_eq_one_iff.mp (quadraticChar_sq_one harg_ne)
    have hsign_or : (-1 : ℂ) ^ (((ringChar K - 1) / 2) ^ 2 *
          Module.finrank (ZMod (ringChar K)) K) = 1 ∨
        (-1 : ℂ) ^ (((ringChar K - 1) / 2) ^ 2 *
          Module.finrank (ZMod (ringChar K)) K) = -1 :=
      neg_one_pow_eq_or _ _
    rcases hquad_or with hq1 | hqm1 <;> rcases hsign_or with hs1 | hsm1
    · refine Or.inr (hcase2 ?_)
      rw [hΩ, hq1, hs1]
      push_cast
      rw [pow_succ']
      ring
    · refine Or.inl (hcase0 ?_)
      rw [hΩ, hq1, hsm1]
      push_cast
      ring
    · refine Or.inl (hcase0 ?_)
      rw [hΩ, hqm1, hs1]
      push_cast
      ring
    · refine Or.inr (hcase2 ?_)
      rw [hΩ, hqm1, hsm1]
      push_cast
      rw [pow_succ']
      ring

end CodewordWeights

/-! ### 2. Injectivity, Dimension, and Full-Length Property -/

section CodeStructure

/-- `traceCodeMap K E s 0` is injective whenever `1 < s`. -/
theorem traceCodeMap_injective_of_zero {K E : Type*} [Field K] [Finite K]
    [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 1 < s) :
    Function.Injective (traceCodeMap K E s 0) := by
  classical
  have := Fintype.ofFinite K
  have := Fintype.ofFinite E
  rw [injective_iff_map_eq_zero]
  intro b hb
  by_contra hb0
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hwt := hammingNorm_traceCodeMap_of_zero_of_ne_zero hm hs hb0
  rw [hb, hammingNorm_zero] at hwt
  split_ifs at hwt with htb
  · have hpos1 : 0 < Fintype.card K ^ (2 * s - 2) := Nat.pow_pos (by omega)
    have hpos2 : 0 < Fintype.card K - 1 := by omega
    have := Nat.mul_pos hpos1 hpos2
    omega
  · have hlt : Fintype.card K ^ (s - 1) < Fintype.card K ^ (2 * s - 2) :=
      Nat.pow_lt_pow_right hq (by omega)
    have hpos1 : 0 < Fintype.card K ^ (2 * s - 2) - Fintype.card K ^ (s - 1) := by omega
    have hpos2 : 0 < Fintype.card K - 1 := by omega
    have := Nat.mul_pos hpos1 hpos2
    omega

/-- `traceCodeMap K E s c` is injective whenever `c ≠ 0` and `0 < s`. -/
theorem traceCodeMap_injective_of_ne_zero {K E : Type*} [Field K] [Finite K]
    [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 0 < s) {c : K} (hc : c ≠ 0) :
    Function.Injective (traceCodeMap K E s c) := by
  classical
  have := Fintype.ofFinite K
  have := Fintype.ofFinite E
  rw [injective_iff_map_eq_zero]
  intro b hb
  by_contra hb0
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hpos1 : 0 < Fintype.card K ^ (2 * s - 2) := Nat.pow_pos (by omega)
  have hpos2 : 0 < Fintype.card K - 1 := by omega
  have hprod : 0 < Fintype.card K ^ (2 * s - 2) * (Fintype.card K - 1) :=
    Nat.mul_pos hpos1 hpos2
  by_cases hchar2 : ringChar K = 2
  · have hwt := hammingNorm_traceCodeMap_of_ne_zero_of_charTwo hm hs hchar2 hc hb0
    rw [hb, hammingNorm_zero] at hwt
    split_ifs at hwt <;> omega
  · have hwt := hammingNorm_traceCodeMap_of_ne_zero_of_odd hm hs hchar2 hc hb0
    rw [hb, hammingNorm_zero] at hwt
    split_ifs at hwt with htb
    · omega
    · rcases hwt with h1 | h2 <;> omega

/-- Dimension of `traceCode K E s 0` is `2 * s` when `1 < s`. -/
theorem finrank_traceCode_of_zero {K E : Type*} [Field K] [Finite K]
    [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 1 < s) :
    Module.finrank K (traceCode K E s 0) = 2 * s := by
  rw [finrank_traceCode_of_injective (traceCodeMap_injective_of_zero hm hs), hm]

/-- Dimension of `traceCode K E s c` is `2 * s` when `c ≠ 0` and `0 < s`. -/
theorem finrank_traceCode_of_ne_zero {K E : Type*} [Field K] [Finite K]
    [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 0 < s) {c : K} (hc : c ≠ 0) :
    Module.finrank K (traceCode K E s c) = 2 * s := by
  rw [finrank_traceCode_of_injective (traceCodeMap_injective_of_ne_zero hm hs hc), hm]

/-- `traceCode K E s c` is full-length (no coordinate is identically zero on `traceCode K E s c`)
for every `c : K`. -/
theorem isFullLength_traceCode {K E : Type*} [Field K] [Finite K]
    [Field E] [Finite E] [Algebra K E] (s : ℕ) (c : K) :
    (traceCode K E s c).IsFullLength := by
  rw [LinearCode.isFullLength_def]
  intro d
  obtain ⟨u, hu⟩ := (FiniteField.trace_surjective (K := K) (L := E)) 1
  refine ⟨traceCodeMap K E s c (u * d.1⁻¹), LinearMap.mem_range_self _ _, ?_⟩
  rw [traceCodeMap_apply, mul_assoc, inv_mul_cancel₀ d.2.1, mul_one, hu]
  exact one_ne_zero

/-- Number of `b ∈ Eˣ` satisfying `\mathrm{Tr}_{F_s/K}(\mathrm{N}_{E/F_s}(b)) = 0` equals
`(q^s + 1)(q^{s-1} - 1)` (Lemma 5 at `c = 0`). -/
theorem card_erase_zero_trace_norm_eq_zero {K E : Type*} [Field K] [Fintype K]
    [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 0 < s) :
    {b : E | b ≠ 0 ∧
        Algebra.trace K (intermediateSubfield K E s)
          (Algebra.norm (intermediateSubfield K E s) b) = 0}.ncard =
      (Fintype.card K ^ s + 1) * (Fintype.card K ^ (s - 1) - 1) := by
  classical
  have := Fintype.ofFinite (DefiningCoord K E s 0)
  have hncard : {b : E | b ≠ 0 ∧
        Algebra.trace K (intermediateSubfield K E s)
          (Algebra.norm (intermediateSubfield K E s) b) = 0}.ncard =
      Nat.card (DefiningCoord K E s 0) := by
    rw [← Set.ncard_univ]
    refine @Set.ncard_congr E (DefiningCoord K E s 0)
      {b : E | b ≠ 0 ∧
        Algebra.trace K (intermediateSubfield K E s)
          (Algebra.norm (intermediateSubfield K E s) b) = 0}
      Set.univ
      (fun b hb ↦ ⟨b, by simpa [mem_definingSet_iff] using hb⟩)
      (fun _ _ ↦ Set.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.mk.inj h)
      (fun d _ ↦ by
        have hd := d.2
        rw [mem_definingSet_iff, add_zero] at hd
        exact ⟨d.1, hd, Subtype.ext rfl⟩)
  rw [hncard, Nat.card_eq_fintype_card, card_definingCoord_of_zero hm hs]

end CodeStructure

end Papers.arxiv_2103_13633
