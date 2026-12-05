module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger,
   "Automating John P. D'Angelo's method to study Complete Polynomial Sequences",
   arXiv:2111.02832, https://arxiv.org/abs/2111.02832. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02832.BitmaskVerification

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Largest Exceptional Values for Power Sequences (`arXiv:2111.02832`)

Formalizes the power-sequence results cited and studied in the Introduction of Shalosh B. Ekhad
and Doron Zeilberger, *Automating John P. D'Angelo's method to study Complete Polynomial Sequences*
(`main.tex`, `arXiv:2111.02832`, Introduction):

- `Papers.arxiv_2111_02832.largestExceptionalValue_monomial_zero_eq_one`: invariance
  `λ_{0, 1}(j^k) = λ_{1, 1}(j^k)` for all `k ≥ 1` (since `0^k = 0` contributes no new distinct-value
  sums at multiplicity `C = 1`).
- `Papers.arxiv_2111_02832.largestExceptionalValue_sq_one` and
  `Papers.arxiv_2111_02832.largestExceptionalValue_sq_zero`: Sprague's theorem (1948)
  `λ(j^2) = 128`.
- `Papers.arxiv_2111_02832.largestExceptionalValue_cube_one` and
  `Papers.arxiv_2111_02832.largestExceptionalValue_cube_zero`: Graham's theorem (1964)
  `λ(j^3) = 12758`.
- `Papers.arxiv_2111_02832.not_isRepresentableAtLeast_pow_four_5134240` and
  `Papers.arxiv_2111_02832.two_four_hundred_thousand_lt_largestExceptionalValue_pow_four`:
  non-representability of `5134240` as a sum of distinct fourth powers and Graham's 1964 lower
  bound `λ(j^4) > 2400000`.
- `Papers.arxiv_2111_02832.largestExceptionalValue_monomial_eq_iff`: exact characterization of
  `λ_{j₀, C}(j^k) = N₀` for arbitrary `k ≥ 1`, `j₀ ≥ 0`, and `C ≥ 1`.

## Main declarations

- `Papers.arxiv_2111_02832.largestExceptionalValue_monomial_zero_eq_one`
- `Papers.arxiv_2111_02832.largestExceptionalValue_sq_one`
- `Papers.arxiv_2111_02832.largestExceptionalValue_sq_zero`
- `Papers.arxiv_2111_02832.largestExceptionalValue_cube_one`
- `Papers.arxiv_2111_02832.largestExceptionalValue_cube_zero`
- `Papers.arxiv_2111_02832.not_isRepresentableAtLeast_pow_four_5134240`
- `Papers.arxiv_2111_02832.two_four_hundred_thousand_lt_largestExceptionalValue_pow_four`
- `Papers.arxiv_2111_02832.largestExceptionalValue_monomial_eq_iff`

## Source correspondence

- `main.tex` (Introduction):
  - Sprague's theorem `λ(j^2) = 128`: `largestExceptionalValue_sq_zero`,
    `largestExceptionalValue_sq_one`.
  - Graham's theorem `λ(j^3) = 12758`: `largestExceptionalValue_cube_zero`,
    `largestExceptionalValue_cube_one`.
  - Graham's lower bound `λ(j^4) > 2400000` and OEIS A001661 (`λ(j^4) = 5134240`, etc.):
    `not_isRepresentableAtLeast_pow_four_5134240`,
    `two_four_hundred_thousand_lt_largestExceptionalValue_pow_four`,
    `largestExceptionalValue_monomial_eq_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_02832

open Polynomial PaperLib PaperLib.Polynomial

/-! ### 1. Zero-Index Invariance and Monotonicity of `j ↦ j ^ k` -/

private lemma pos_evalInt_monomialIntValued (k : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    0 < evalInt (monomialIntValued k) (j : ℤ) := by
  rw [evalInt_monomialIntValued]
  exact pow_pos (by exact_mod_cast hj) k

private lemma strictMonoOn_evalInt_monomialIntValued {k : ℕ} (hk : 1 ≤ k) (j₀ : ℕ) :
    StrictMonoOn (evalInt (monomialIntValued k)) (Set.Ici (j₀ : ℤ)) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := (Nat.cast_nonneg j₀).trans (Set.mem_Ici.mp ha)
  have hb0 : 0 ≤ b := (Nat.cast_nonneg j₀).trans (Set.mem_Ici.mp hb)
  lift a to ℕ using ha0
  lift b to ℕ using hb0
  rw [evalInt_monomialIntValued, evalInt_monomialIntValued]
  exact_mod_cast Nat.pow_lt_pow_left (by exact_mod_cast hab) (by omega)

private lemma polyNatSeq_monomialIntValued_eq (k j₀ m : ℕ) :
    polyNatSeq (monomialIntValued k) j₀ m = (j₀ + m) ^ k := by
  rw [polyNatSeq_apply, ← Nat.cast_add, evalInt_monomialIntValued, ← Nat.cast_pow,
    Int.toNat_natCast]

/-- For every `k ≥ 1`, `λ_{0, 1}(j^k) = λ_{1, 1}(j^k)` because `0^k = 0` contributes no new
distinct-value sums at multiplicity `C = 1`. -/
theorem largestExceptionalValue_monomial_zero_eq_one {k : ℕ} (hk : 1 ≤ k) :
    largestExceptionalValue (monomialIntValued k) 0 1 =
      largestExceptionalValue (monomialIntValued k) 1 1 := by
  have hf0 : evalInt (monomialIntValued k) 0 = 0 := by
    rw [evalInt_monomialIntValued, zero_pow (by omega)]
  have hex : exceptionalSet (monomialIntValued k) 0 1 =
      exceptionalSet (monomialIntValued k) 1 1 := by
    ext n
    have hpos := distinctWaysFrom_shift_zero_pos_iff hf0 n
    simp only [mem_exceptionalSet_iff]
    omega
  rw [largestExceptionalValue_def, largestExceptionalValue_def, hex]

/-! ### 2. Sprague's Theorem (`λ(j^2) = 128`) and Graham's Theorem (`λ(j^3) = 12758`) -/

/-- **Sprague's Theorem (1948)**: `λ_{1, 1}(j^2) = 128`. -/
theorem largestExceptionalValue_sq_one :
    largestExceptionalValue (monomialIntValued 2) 1 1 = 128 := by
  refine largestExceptionalValue_one_eq_of_cert (N₁ := 23) (M := 22) (B := 529)
    (seq := fun m ↦ (1 + m) ^ 2)
    (fun m ↦ polyNatSeq_monomialIntValued_eq 2 1 m)
    (fun _ hj ↦ pos_evalInt_monomialIntValued 2 hj)
    (strictMonoOn_evalInt_monomialIntValued (by omega) 1)
    (by omega)
    (fun N hN ↦ ?_)
    (fun N hN ↦ ?_)
    (by rw [evalInt_monomialIntValued]; decide)
    (fun m hm ↦ lt_of_lt_of_le (by decide : 128 < (1 + 22) ^ 2)
      (Nat.pow_le_pow_left (by omega) 2))
    (by decide)
    (by decide)
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hN
    have hsub : 23 + t - 3 = 20 + t := by omega
    rw [evalInt_monomialIntValued, hsub, evalInt_monomialIntValued]
    push_cast
    have hdiff : (0 : ℤ) ≤
        ((23 + (t : ℤ)) ^ 2 - (20 + (t : ℤ)) ^ 2) - 128 := by
      ring_nf; positivity
    linarith
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hN
    have hsub : 23 + t - 3 = 20 + t := by omega
    rw [evalInt_monomialIntValued, hsub, evalInt_monomialIntValued]
    push_cast
    have hdiff : (0 : ℤ) < 2 * (20 + (t : ℤ)) ^ 2 - (23 + (t : ℤ) + 1) ^ 2 := by
      ring_nf; positivity
    linarith

/-- **Sprague's Theorem (1948)**: `λ_{0, 1}(j^2) = 128`. -/
theorem largestExceptionalValue_sq_zero :
    largestExceptionalValue (monomialIntValued 2) 0 1 = 128 := by
  rw [largestExceptionalValue_monomial_zero_eq_one (by omega), largestExceptionalValue_sq_one]

/-- **Graham's Theorem (1964)**: `λ_{1, 1}(j^3) = 12758`. -/
theorem largestExceptionalValue_cube_one :
    largestExceptionalValue (monomialIntValued 3) 1 1 = 12758 := by
  refine largestExceptionalValue_one_eq_of_cert (N₁ := 40) (M := 39) (B := 64000)
    (seq := fun m ↦ (1 + m) ^ 3)
    (fun m ↦ polyNatSeq_monomialIntValued_eq 3 1 m)
    (fun _ hj ↦ pos_evalInt_monomialIntValued 3 hj)
    (strictMonoOn_evalInt_monomialIntValued (by omega) 1)
    (by omega)
    (fun N hN ↦ ?_)
    (fun N hN ↦ ?_)
    (by rw [evalInt_monomialIntValued]; decide)
    (fun m hm ↦ lt_of_lt_of_le (by decide : 12758 < (1 + 39) ^ 3)
      (Nat.pow_le_pow_left (by omega) 3))
    (by decide)
    (by decide)
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hN
    have hsub : 40 + t - 3 = 37 + t := by omega
    rw [evalInt_monomialIntValued, hsub, evalInt_monomialIntValued]
    push_cast
    have hdiff : (0 : ℤ) ≤
        ((40 + (t : ℤ)) ^ 3 - (37 + (t : ℤ)) ^ 3) - 12758 := by
      ring_nf; positivity
    linarith
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hN
    have hsub : 40 + t - 3 = 37 + t := by omega
    rw [evalInt_monomialIntValued, hsub, evalInt_monomialIntValued]
    push_cast
    have hdiff : (0 : ℤ) < 2 * (37 + (t : ℤ)) ^ 3 - (40 + (t : ℤ) + 1) ^ 3 := by
      ring_nf; positivity
    linarith

/-- **Graham's Theorem (1964)**: `λ_{0, 1}(j^3) = 12758`. -/
theorem largestExceptionalValue_cube_zero :
    largestExceptionalValue (monomialIntValued 3) 0 1 = 12758 := by
  rw [largestExceptionalValue_monomial_zero_eq_one (by omega), largestExceptionalValue_cube_one]

/-! ### 3. Fourth-Power Witness (`5134240`) and General Monomial Characterization -/

/-- `5134240` is not representable as a sum of distinct positive fourth powers. -/
theorem not_isRepresentableAtLeast_pow_four_5134240 :
    ¬ IsRepresentableAtLeast (monomialIntValued 4) 1 1 5134240 := by
  have hmono := strictMonoOn_evalInt_monomialIntValued (k := 4) (by omega) 1
  have hnonneg : ∀ j : ℕ, 1 ≤ j → 0 ≤ evalInt (monomialIntValued 4) (j : ℤ) :=
    fun _ hj ↦ (pos_evalInt_monomialIntValued 4 hj).le
  have hgt : ∀ k : ℕ, 47 ≤ k → 5134240 < polyNatSeq (monomialIntValued 4) 1 k := by
    intro k hk
    rw [polyNatSeq_monomialIntValued_eq]
    exact lt_of_lt_of_le (by decide : 5134240 < (1 + 47) ^ 4)
      (Nat.pow_le_pow_left (by omega) 4)
  rw [isRepresentableAtLeast_iff, distinctWaysFrom_eq_subsetSumCount hnonneg hmono 5134240,
    Nat.subsetSumCount_eq_card_prefixSubsetSumFinset hgt, not_le, Nat.lt_one_iff,
    Finset.card_eq_zero]
  ext F
  simp only [Nat.mem_prefixSubsetSumFinset_iff, Finset.notMem_empty, iff_false, not_and]
  intro hF_sub hF_sum
  have hmem : 5134240 ∈ Nat.prefixSubsetSums (fun m ↦ (1 + m) ^ 4) 47 :=
    Nat.mem_prefixSubsetSums_iff.mpr ⟨F, hF_sub, by
      simpa only [polyNatSeq_monomialIntValued_eq] using hF_sum⟩
  rw [← testBit_prefixReachMask_iff] at hmem
  have hfalse : (prefixReachMask (fun m ↦ (1 + m) ^ 4) 47).testBit 5134240 = false := by decide
  rw [hfalse] at hmem
  exact Bool.false_ne_true hmem

/-- **Graham's Lower Bound (1964)**: `λ(j^4) > 2400000`. -/
theorem two_four_hundred_thousand_lt_largestExceptionalValue_pow_four :
    2400000 < largestExceptionalValue (monomialIntValued 4) 0 1 := by
  rw [largestExceptionalValue_monomial_zero_eq_one (by omega)]
  have hmem : 5134240 ∈ exceptionalSet (monomialIntValued 4) 1 1 :=
    not_isRepresentableAtLeast_pow_four_5134240
  have hle : 5134240 ≤ largestExceptionalValue (monomialIntValued 4) 1 1 :=
    le_csSup (bddAbove_exceptionalSet_monomialIntValued (by omega) 1 1) hmem
  omega

/-- General characterization of `λ_{j₀, C}(j^k) = N₀` for any exponent `k ≥ 1`, starting index
`j₀ : ℕ`, and multiplicity `C ≥ 1` whenever the exceptional set is nonempty (`2 ≤ k`, `2 ≤ j₀`,
`3 ≤ C`, or `1 ≤ j₀ ∧ 2 ≤ C`). -/
theorem largestExceptionalValue_monomial_eq_iff {k : ℕ} (hk : 1 ≤ k) (j₀ : ℕ) {C : ℕ}
    (hC : 1 ≤ C) (hcase : 2 ≤ k ∨ 2 ≤ j₀ ∨ 3 ≤ C ∨ (1 ≤ j₀ ∧ 2 ≤ C)) (N₀ : ℕ) :
    largestExceptionalValue (monomialIntValued k) j₀ C = N₀ ↔
      ¬ IsRepresentableAtLeast (monomialIntValued k) j₀ C N₀ ∧
        ∀ y > N₀, IsRepresentableAtLeast (monomialIntValued k) j₀ C y := by
  have hzero_count_pos : ∀ j₀', 1 ≤ j₀' →
      distinctWaysFrom (monomialIntValued k) j₀' 0 = 1 := fun j₀' hj₀' ↦
    distinctWaysFrom_zero_eq_one fun _ hj ↦ pos_evalInt_monomialIntValued k (by omega)
  have hzero_count_zero : distinctWaysFrom (monomialIntValued k) 0 0 ≤ 2 := by
    rw [distinctWaysFrom_def, Nat.distinctValueSumCount_def]
    have hsub : Nat.distinctValueSumSet (polyNatSeq (monomialIntValued k) 0) 0 ⊆
        ({∅, {0}} : Finset (Finset ℕ)) := by
      intro V hV
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      by_cases hemp : V = ∅
      · exact Or.inl hemp
      · right
        ext v
        simp only [Finset.mem_singleton]
        refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
        · have hsum := (Nat.mem_distinctValueSumSet_iff.mp hV).2
          have hle := Finset.single_le_sum (f := fun u ↦ u) (fun _ _ ↦ Nat.zero_le _) hv
          omega
        · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          have hsum := (Nat.mem_distinctValueSumSet_iff.mp hV).2
          have hle := Finset.single_le_sum (f := fun u ↦ u) (fun _ _ ↦ Nat.zero_le _) hx
          have hx0 : x = 0 := by omega
          rw [hv, ← hx0]; exact hx
    have hcard := Nat.card_le_card_of_injective
      (fun V : Nat.distinctValueSumSet (polyNatSeq (monomialIntValued k) 0) 0 ↦
        (⟨V.1, hsub V.2⟩ : ({∅, {0}} : Finset (Finset ℕ))))
      (fun V₁ V₂ hEq ↦
        Subtype.ext (congrArg (Subtype.val : ({∅, {0}} : Finset (Finset ℕ)) → Finset ℕ) hEq))
    have hfin : Nat.card ({∅, {0}} : Finset (Finset ℕ)) ≤ 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      exact Finset.card_le_two
    omega
  have hne : (exceptionalSet (monomialIntValued k) j₀ C).Nonempty := by
    rcases hcase with hk2 | hj2 | hC3 | ⟨hj1, hC2⟩
    · refine ⟨2, ?_⟩
      rw [mem_exceptionalSet_iff]
      have h2_empty : Nat.distinctValueSumSet (polyNatSeq (monomialIntValued k) j₀) 2 = ∅ := by
        ext V
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hV
        obtain ⟨hVrange, hVsum⟩ := Nat.mem_distinctValueSumSet_iff.mp hV
        have hVsub : V ⊆ {0, 1} := by
          intro v hv
          obtain ⟨m, rfl⟩ := hVrange hv
          rw [polyNatSeq_monomialIntValued_eq] at hv ⊢
          have hle2 : (j₀ + m) ^ k ≤ 2 :=
            hVsum ▸ Finset.single_le_sum (f := fun u ↦ u) (fun _ _ ↦ Nat.zero_le _) hv
          rcases eq_or_ne (j₀ + m) 0 with h0 | hne0
          · simp [h0, zero_pow (show k ≠ 0 by omega)]
          · rcases eq_or_ne (j₀ + m) 1 with h1 | hne1
            · simp [h1]
            · exfalso
              have hge2 : 2 ≤ j₀ + m := by omega
              have hpow : 2 ^ 2 ≤ (j₀ + m) ^ k :=
                le_trans (Nat.pow_le_pow_right (by omega) hk2) (Nat.pow_le_pow_left hge2 k)
              omega
        have hsum_le : ∑ v ∈ V, v ≤ ∑ v ∈ ({0, 1} : Finset ℕ), v :=
          Finset.sum_le_sum_of_subset hVsub
        simp only [Finset.mem_singleton, zero_ne_one, not_false_eq_true, Finset.sum_insert,
          Finset.sum_singleton, zero_add] at hsum_le
        omega
      have h2_zero : distinctWaysFrom (monomialIntValued k) j₀ 2 = 0 := by
        rw [distinctWaysFrom_def, Nat.distinctValueSumCount_def, h2_empty]; simp
      omega
    · refine ⟨1, ?_⟩
      rw [mem_exceptionalSet_iff]
      have h1_empty : Nat.distinctValueSumSet (polyNatSeq (monomialIntValued k) j₀) 1 = ∅ := by
        ext V
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hV
        obtain ⟨hVrange, hVsum⟩ := Nat.mem_distinctValueSumSet_iff.mp hV
        have hVne : V.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          simp [hemp] at hVsum
        obtain ⟨v, hv⟩ := hVne
        obtain ⟨m, rfl⟩ := hVrange hv
        rw [polyNatSeq_monomialIntValued_eq] at hv
        have hle1 : (j₀ + m) ^ k ≤ 1 :=
          hVsum ▸ Finset.single_le_sum (f := fun u ↦ u) (fun _ _ ↦ Nat.zero_le _) hv
        have hpow : 2 ^ 1 ≤ (j₀ + m) ^ k :=
          le_trans (Nat.pow_le_pow_right (by omega) hk) (Nat.pow_le_pow_left (by omega) k)
        omega
      have h1_zero : distinctWaysFrom (monomialIntValued k) j₀ 1 = 0 := by
        rw [distinctWaysFrom_def, Nat.distinctValueSumCount_def, h1_empty]; simp
      omega
    · refine ⟨0, ?_⟩
      rw [mem_exceptionalSet_iff]
      rcases eq_or_ne j₀ 0 with rfl | hjne0
      · omega
      · have := hzero_count_pos j₀ (by omega); omega
    · refine ⟨0, ?_⟩
      rw [mem_exceptionalSet_iff]
      have := hzero_count_pos j₀ hj1
      omega
  exact largestExceptionalValue_eq_iff hne
    (bddAbove_exceptionalSet_monomialIntValued hk j₀ C) N₀

end Papers.arxiv_2111_02832
