module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph P. S. Kung, "Inconsequential results
   on the Merino-Welsh conjecture for Tutte polynomials", arXiv:2105.01825,
   https://arxiv.org/abs/2105.01825, DOI: https://doi.org/10.1016/j.aam.2025.102866. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.MerinoWelsh
public import Papers.arxiv_2105_01825.BinomialGrowth

/-!
# Density Condition for the Merino–Welsh Inequality

Formalizes Section 2 (``) of Kung (`arXiv:2105.01825`), proving Theorem 2.1
(``) unconditionally for every finite coloopless matroid of rank `r ≥ 4` and size
`n ≥ densityThreshold r = ⌈r (log₂ r + log₂ log₂ r + log₂ log₂ log₂ r)⌉₊`.

Although Kung's intermediate Proposition 2.2 (`2^{n - r} ≥ 2 \binom{n}{r}`) fails at `(r = 4,
n ∈ {12, 13, 14, 15})` (see `Papers.arxiv_2105_01825.BinomialGrowth`), Theorem 2.1 holds in full
by passing to the simplification of `M✶`, comparing `T_M(0, 2) = T_{M✶}(2, 0)` against
`Matroid.Simple.two_pow_rank_add_mul_le_eval_two_zero_tuttePoly`, bounding `T_M(1, 1)` via
simplification parallel classes, and dispatching the two boundary configurations `(n, s) = (12, 11)`
and `(12, 12)` through cocircuit bounds. We also formalize Kung's fixed-rank finiteness remark
and provide non-vacuity and sharpness witnesses.

## Main declarations

- `Papers.arxiv_2105_01825.eval_zero_two_ge_two_mul_eval_one_one_of_density`: for any finite
  coloopless matroid `M` with `4 ≤ M.rank` and `densityThreshold M.rank ≤ M.E.ncard`,
  `2 * T_M(1, 1) ≤ T_M(0, 2)`.
- `Papers.arxiv_2105_01825.merinoWelshIneq_of_density`: `M.MerinoWelshIneq` under the same
  density hypotheses.
- `Papers.arxiv_2105_01825.merinoWelshIneq_of_large_ground`,
  `Papers.arxiv_2105_01825.finite_rank_conjecture_reduction`:
  Kung's fixed-rank finiteness reduction showing that for each rank `r`, only finitely many finite
  matroids (on `Fin k` for `k < N`) must be checked for the Merino–Welsh conjecture at rank `r`.
- `Papers.arxiv_2105_01825.unif_four_twelve_density_witness`,
  `Papers.arxiv_2105_01825.unif_five_twenty_density_witness`,
  `Papers.arxiv_2105_01825.not_merinoWelshIneq_sum_unif_three_eleven_one_one`,
  `Papers.arxiv_2105_01825.not_eval_zero_two_ge_sum_unif_two_three_one_two`,
  `Papers.arxiv_2105_01825.not_merinoWelshIneq_sum_unif_three_four_zero_one`: positive boundary
  witnesses and sharpness counterexamples for colooplessness and `4 ≤ M.rank`.

## Source correspondence

In `main.tex` (Section 2, ``):
- `` (Theorem 2.1): `eval_zero_two_ge_two_mul_eval_one_one_of_density`,
  `merinoWelshIneq_of_density`.
- Fixed-rank finiteness remark (`main.tex:176`): `merinoWelshIneq_of_large_ground`,
  `finite_rank_conjecture_reduction`.

## Formalization Notes
Theorem 2.1 (``, `main.tex:84–90`) holds unconditionally as stated; see
`Papers.arxiv_2105_01825.BinomialGrowth` for the Proposition 2.2 gap at `r = 4`,
`n ∈ {12, 13, 14, 15}` closed here by simplification and cocircuit bounds.
-/

public section

namespace Papers.arxiv_2105_01825

open Matroid Set Function

/-! ### 1. Rank-4 Small-Size Case (`12 ≤ n ≤ 15`) via Simplification and Cocircuits -/

section RankFourSmall

private lemma rank_four_simplification_arith {n s : ℕ} (hnlo : 12 ≤ n) (hnhi : n ≤ 15)
    (hslo : n - 4 ≤ s) (hshi : s ≤ n) (hne11 : ¬ (n = 12 ∧ s = 11))
    (hne12 : ¬ (n = 12 ∧ s = 12)) :
    2 * Nat.choose s (n - 4) * 2 ^ (n - s) ≤
      2 ^ (n - 4) + (s - (n - 4)) * 2 ^ (n - 5) := by
  have h12 : ∀ t ∈ Finset.Icc 8 10,
      2 * Nat.choose t 8 * 2 ^ (12 - t) ≤ 2 ^ 8 + (t - 8) * 2 ^ 7 := by decide
  have h13 : ∀ t ∈ Finset.Icc 9 13,
      2 * Nat.choose t 9 * 2 ^ (13 - t) ≤ 2 ^ 9 + (t - 9) * 2 ^ 8 := by decide
  have h14 : ∀ t ∈ Finset.Icc 10 14,
      2 * Nat.choose t 10 * 2 ^ (14 - t) ≤ 2 ^ 10 + (t - 10) * 2 ^ 9 := by decide
  have h15 : ∀ t ∈ Finset.Icc 11 15,
      2 * Nat.choose t 11 * 2 ^ (15 - t) ≤ 2 ^ 11 + (t - 11) * 2 ^ 10 := by decide
  have hcases : n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact h12 s (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · exact h13 s (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · exact h14 s (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · exact h15 s (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

private lemma two_mul_eval_one_one_le_eval_zero_two_of_rank_four {α : Type*} (M : Matroid α)
    [M.Finite] [M✶.Loopless] (hr : M.rank = 4) (hlo : 12 ≤ M.E.ncard)
    (hhi : M.E.ncard ≤ 15) :
    2 * MvPolynomial.eval ![1, 1] M.tuttePoly ≤ MvPolynomial.eval ![0, 2] M.tuttePoly := by
  set N := M✶
  set S := N.simplification
  have hcardN : N.E.ncard = M.E.ncard := congr_arg Set.ncard M.dual_ground
  have hrankN : N.rank = M.E.ncard - 4 := by
    have hsum : M.rank + N.rank = M.E.ncard := M.rank_add_dual_rank
    omega
  have hS_rank : S.rank = N.rank := N.simplification_rank_eq
  have hs_le : S.E.ncard ≤ M.E.ncard := by
    simpa only [hcardN, S, simplification_ground_eq] using
      ncard_le_ncard N.simplificationGround_subset N.ground_finite
  have hrs_le : N.rank ≤ S.E.ncard := by
    rw [← hS_rank, ← rk_ground]
    exact rk_le_ncard S.ground_finite
  have h02_eq : MvPolynomial.eval ![0, 2] M.tuttePoly = MvPolynomial.eval ![2, 0] S.tuttePoly := by
    rw [← eval_tuttePoly_dual (M := M) 2 0, ← MvPolynomial.aeval_eq_eval,
      Loopless.aeval_tuttePoly_simplification_zero_right (M := N) (R := ℤ) 2,
      MvPolynomial.aeval_eq_eval]
  have h02_lb : (2 : ℤ) ^ N.rank + ((S.E.ncard - N.rank : ℕ) : ℤ) * (2 : ℤ) ^ (N.rank - 1) ≤
      MvPolynomial.eval ![0, 2] M.tuttePoly := by
    have hsimp := Simple.two_pow_rank_add_mul_le_eval_two_zero_tuttePoly (M := S)
    rwa [hS_rank, ← h02_eq] at hsimp
  have h11_eq : MvPolynomial.eval ![1, 1] M.tuttePoly = MvPolynomial.eval ![1, 1] N.tuttePoly :=
    (eval_tuttePoly_dual (M := M) 1 1).symm
  have h11_ub : MvPolynomial.eval ![1, 1] M.tuttePoly ≤
      (Nat.choose S.E.ncard N.rank : ℤ) * (2 : ℤ) ^ (M.E.ncard - S.E.ncard) := by
    rw [h11_eq, ← hcardN]
    simpa only [S] using
      Loopless.eval_one_one_tuttePoly_le_choose_simplification_mul_two_pow (M := N)
  by_cases h12_11 : M.E.ncard = 12 ∧ S.E.ncard = 11
  · obtain ⟨hn12, hs11⟩ := h12_11
    have hnot_simple : ¬ N.Simple := fun hSimp ↦ by
      have hEq : N.E.ncard = S.E.ncard := by
        calc N.E.ncard = N.whitneySecond 1 := Simple.whitneySecond_one_eq_ncard.symm
          _ = S.whitneySecond 1 := (N.simplification_whitneySecond_eq 1).symm
          _ = S.E.ncard := Simple.whitneySecond_one_eq_ncard
      omega
    rw [simple_iff_loopless_and_forall_pair_indep, not_and_or] at hnot_simple
    have hpair_dep := hnot_simple.resolve_left (not_not.mpr ‹N.Loopless›)
    push Not at hpair_dep
    obtain ⟨a, b, ha, hb, hnot_ind⟩ := hpair_dep
    have hab : a ≠ b := fun hEq ↦ by
      subst hEq
      rw [pair_eq_singleton] at hnot_ind
      exact hnot_ind (N.isNonloop_of_loopless ha).indep
    have hdep : N.Dep {a, b} := dep_iff.mpr ⟨hnot_ind, pair_subset ha hb⟩
    obtain ⟨K, hKsub, hK⟩ := hdep.exists_isCircuit_subset
    have hKnt : K.Nontrivial := loopless_iff_forall_isCircuit.mp ‹N.Loopless› K hK
    have hKfin : K.Finite := (finite_singleton b |>.insert a).subset hKsub
    have hKenc_gt : 1 < K.encard := one_lt_encard_iff_nontrivial.mpr hKnt
    have hKenc_le : K.encard ≤ 2 := by
      calc K.encard ≤ ({a, b} : Set α).encard := encard_mono hKsub
        _ = 2 := encard_pair hab
    have hKcard : K.ncard = 2 := by
      rw [← hKfin.cast_ncard_eq] at hKenc_gt hKenc_le
      rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, Nat.cast_lt] at hKenc_gt
      rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Nat.cast_le] at hKenc_le
      omega
    have hKcoc : M.IsCocircuit K := hK
    have h11_sub := eval_one_one_tuttePoly_le_choose_sub_choose_of_isCocircuit hKcoc
    rw [hr, hn12, hKcard] at h11_sub
    have h02_val : (640 : ℤ) ≤ MvPolynomial.eval ![0, 2] M.tuttePoly := by
      rw [hrankN, hn12, hs11] at h02_lb
      norm_num at h02_lb
      exact h02_lb
    have hc12 : Nat.choose 12 4 = 495 := by decide
    have hc10 : Nat.choose (12 - 2) 4 = 210 := by decide
    rw [hc12, hc10] at h11_sub
    omega
  · by_cases h12_12 : M.E.ncard = 12 ∧ S.E.ncard = 12
    · obtain ⟨hn12, hs12⟩ := h12_12
      by_cases hsmall : ∃ K, M.IsCocircuit K ∧ K.ncard ≤ 3
      · obtain ⟨K, hK, hK3⟩ := hsmall
        have hKnt : K.Nontrivial := loopless_iff_forall_isCircuit.mp ‹M✶.Loopless› K hK
        have hKfin : K.Finite := M.set_finite K hK.subset_ground
        have hKenc : 1 < K.encard := one_lt_encard_iff_nontrivial.mpr hKnt
        have hK2 : 2 ≤ K.ncard := by
          rw [← hKfin.cast_ncard_eq, show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl,
            Nat.cast_lt] at hKenc
          omega
        have h11_sub := eval_one_one_tuttePoly_le_choose_sub_choose_of_isCocircuit hK
        have hch_mono : Nat.choose 9 4 ≤ Nat.choose (12 - K.ncard) 4 :=
          Nat.choose_le_choose 4 (by omega)
        rw [hr, hn12] at h11_sub
        have h11_369 : MvPolynomial.eval ![1, 1] M.tuttePoly ≤ 369 := by
          have hc12 : Nat.choose 12 4 = 495 := by decide
          have hc9 : Nat.choose 9 4 = 126 := by decide
          omega
        have h02_val : (768 : ℤ) ≤ MvPolynomial.eval ![0, 2] M.tuttePoly := by
          rw [hrankN, hn12, hs12] at h02_lb
          norm_num at h02_lb
          exact h02_lb
        omega
      · push Not at hsmall
        have h11_495 : MvPolynomial.eval ![1, 1] M.tuttePoly ≤ 495 := by
          have h := eval_one_one_tuttePoly_le_choose (M := M)
          rw [hr, hn12] at h
          have hc12 : Nat.choose 12 4 = 495 := by decide
          omega
        have h02_sum := aeval_sum_le_aeval_zero_left_of_forall_isCocircuit (R := ℤ) (M := M)
          (by omega : 1 ≤ M.rank) (by omega : 2 ≤ 4) hsmall (y := (2 : ℤ)) (by norm_num)
        rw [hr, hn12, MvPolynomial.aeval_eq_eval] at h02_sum
        have hsum_val :
            (∑ j ∈ Finset.range (4 - 1),
              (Nat.choose (4 + j - 1) j : ℤ) * (2 : ℤ) ^ (12 - 4 - j)) = 1408 := by
          decide
        rw [hsum_val] at h02_sum
        omega
    · have harith := rank_four_simplification_arith hlo hhi (by omega) hs_le h12_11 h12_12
      have hcast :
          (2 : ℤ) * (Nat.choose S.E.ncard (M.E.ncard - 4) : ℤ) *
              (2 : ℤ) ^ (M.E.ncard - S.E.ncard) ≤
            (2 : ℤ) ^ (M.E.ncard - 4) +
              ((S.E.ncard - (M.E.ncard - 4) : ℕ) : ℤ) * (2 : ℤ) ^ (M.E.ncard - 5) := by
        exact_mod_cast harith
      rw [hrankN, show M.E.ncard - 4 - 1 = M.E.ncard - 5 by omega] at h02_lb
      rw [hrankN] at h11_ub
      linarith

end RankFourSmall

/-! ### 2. Kung's Density Theorem and Fixed-Rank Finiteness Reduction -/

section DensityTheorem

/-- **Density Lower Bound on `T_M(0, 2)`**: for any finite coloopless matroid `M` of rank
`r ≥ 4` and ground cardinality `n ≥ ⌈r (log₂ r + log₂ log₂ r + log₂ log₂ log₂ r)⌉₊`,
`T_M(0, 2) ≥ 2 * T_M(1, 1)`. -/
theorem eval_zero_two_ge_two_mul_eval_one_one_of_density {α : Type*} (M : Matroid α) [M.Finite]
    [M✶.Loopless] (hr : 4 ≤ M.rank) (hn : densityThreshold M.rank ≤ M.E.ncard) :
    2 * MvPolynomial.eval ![1, 1] M.tuttePoly ≤ MvPolynomial.eval ![0, 2] M.tuttePoly := by
  by_cases hbig : 5 ≤ M.rank ∨ (M.rank = 4 ∧ 16 ≤ M.E.ncard)
  · have hbinom : (2 * Nat.choose M.E.ncard M.rank : ℤ) ≤ 2 ^ (M.E.ncard - M.rank) := by
      exact_mod_cast two_mul_choose_le_two_pow_sub hbig hn
    have h11 := eval_one_one_tuttePoly_le_choose (M := M)
    have h02 := pow_corank_le_aeval_zero_left M (R := ℤ) (y := 2) (by norm_num)
    rw [MvPolynomial.aeval_eq_eval] at h02
    omega
  · have hr4 : M.rank = 4 := by omega
    have hhi : M.E.ncard ≤ 15 := by omega
    have hlo : 12 ≤ M.E.ncard := by
      rw [hr4, densityThreshold_four] at hn
      exact hn
    exact two_mul_eval_one_one_le_eval_zero_two_of_rank_four M hr4 hlo hhi

/-- **Density Criterion for the Merino–Welsh Inequality**: every finite coloopless matroid `M`
with `4 ≤ M.rank` and `densityThreshold M.rank ≤ M.E.ncard` satisfies
`Matroid.MerinoWelshIneq`. -/
theorem merinoWelshIneq_of_density {α : Type*} (M : Matroid α) [M.Finite] [M✶.Loopless]
    (hr : 4 ≤ M.rank) (hn : densityThreshold M.rank ≤ M.E.ncard) : M.MerinoWelshIneq :=
  merinoWelshIneq_of_eval_zero_left (eval_zero_two_ge_two_mul_eval_one_one_of_density M hr hn)

private lemma two_mul_choose_le_two_pow_sub_rank_two_three {r n : ℕ}
    (h : (r = 2 ∧ 8 ≤ n) ∨ (r = 3 ∧ 12 ≤ n)) :
    2 * Nat.choose n r ≤ 2 ^ (n - r) := by
  rcases h with ⟨rfl, hn⟩ | ⟨rfl, hn⟩
  · exact two_mul_choose_le_two_pow_sub_of_base (by omega) (by omega)
      (sectionTwoTable_valid_except_13 (2, 8) (by simp [sectionTwoTable_def]) (by decide)) hn
  · exact two_mul_choose_le_two_pow_sub_of_base (by omega) (by omega)
      (sectionTwoTable_valid_except_13 (3, 12) (by simp [sectionTwoTable_def]) (by decide)) hn

private lemma strict_merinoWelsh_of_eval_zero_left_and_loopless {α : Type*} (M : Matroid α)
    [M.Finite] [M.Loopless] (h02 : 2 * MvPolynomial.eval ![1, 1] M.tuttePoly ≤
      MvPolynomial.eval ![0, 2] M.tuttePoly) :
    M.MerinoWelshIneq ∧ 2 * MvPolynomial.eval ![1, 1] M.tuttePoly <
      MvPolynomial.eval ![2, 0] M.tuttePoly + MvPolynomial.eval ![0, 2] M.tuttePoly := by
  have h20 := pow_rank_le_aeval_zero_right M (R := ℤ) (x := 2) (by norm_num)
  rw [MvPolynomial.aeval_eq_eval] at h20
  have h20_pos : (0 : ℤ) < MvPolynomial.eval ![2, 0] M.tuttePoly := by
    have hp : (1 : ℤ) ≤ (2 : ℤ) ^ M.rank := one_le_pow₀ (by norm_num)
    omega
  exact ⟨merinoWelshIneq_of_eval_zero_left h02, by omega⟩

/-- **Asymptotic Fixed-Rank Conjecture Theorem**: for every rank `r : ℕ`, there exists an
explicit ground-size threshold `N` (namely `0` for `r ≤ 1`, `8` for `r = 2`, `12` for `r = 3`,
and `densityThreshold r` for `4 ≤ r`) such that every finite loopless and coloopless
matroid `M` of rank `r` with `N ≤ M.E.ncard` satisfies the Merino–Welsh conjecture (both the
inequality and the equality characterization). -/
theorem merinoWelshIneq_of_large_ground.{u} (r : ℕ) :
    ∃ N : ℕ, ∀ {α : Type u} (M : Matroid α) [M.Finite] [M.Loopless] [M✶.Loopless],
      M.rank = r → N ≤ M.E.ncard →
        M.MerinoWelshIneq ∧
          ((MvPolynomial.eval ![2, 0] M.tuttePoly + MvPolynomial.eval ![0, 2] M.tuttePoly =
            2 * MvPolynomial.eval ![1, 1] M.tuttePoly) ↔ M.IsDirectSumUnifOneTwo) := by
  by_cases hr0 : r = 0
  · refine ⟨0, fun M _ _ _ hr _ ↦ ?_⟩
    rw [hr0] at hr
    refine ⟨merinoWelshIneq_of_rank_eq_zero hr, ?_⟩
    have hE : M.E = ∅ := by
      by_contra hne
      obtain ⟨e, he⟩ := nonempty_iff_ne_empty.mpr hne
      have hnl : M.IsNonloop e := M.isNonloop_of_loopless he
      have h1 : 1 ≤ M.rank := by
        rw [← rk_ground]
        calc 1 = M.rk {e} := by rw [hnl.indep.rk_eq_ncard, ncard_singleton]
          _ ≤ M.rk M.E := M.rk_mono (singleton_subset_iff.mpr he)
      omega
    have hD : M.IsDirectSumUnifOneTwo := isDirectSumUnifOneTwo_empty hE
    exact ⟨fun _ ↦ hD, fun _ ↦ hD.merinoWelsh_eq⟩
  · by_cases hr1 : r = 1
    · refine ⟨0, fun M _ _ _ hr _ ↦ ?_⟩
      rw [hr1] at hr
      exact ⟨merinoWelshIneq_of_rank_eq_one M hr,
        merinoWelsh_eq_iff_isDirectSumUnifOneTwo_of_rank_eq_one M hr⟩
    · by_cases hr2 : r = 2
      · refine ⟨8, fun M _ _ _ hr hn ↦ ?_⟩
        subst hr2
        have hbinom : (2 * Nat.choose M.E.ncard M.rank : ℤ) ≤ 2 ^ (M.E.ncard - M.rank) := by
          exact_mod_cast two_mul_choose_le_two_pow_sub_rank_two_three (Or.inl ⟨hr, hn⟩)
        have h11 := eval_one_one_tuttePoly_le_choose (M := M)
        have h02 := pow_corank_le_aeval_zero_left M (R := ℤ) (y := 2) (by norm_num)
        rw [MvPolynomial.aeval_eq_eval] at h02
        obtain ⟨hineq, hstrict⟩ := strict_merinoWelsh_of_eval_zero_left_and_loopless M (by omega)
        refine ⟨hineq, ⟨fun hEq ↦ by omega, fun hD ↦ ?_⟩⟩
        have hc := hD.ncard_ground_eq_two_mul_rank
        omega
      · by_cases hr3 : r = 3
        · refine ⟨12, fun M _ _ _ hr hn ↦ ?_⟩
          subst hr3
          have hbinom : (2 * Nat.choose M.E.ncard M.rank : ℤ) ≤ 2 ^ (M.E.ncard - M.rank) := by
            exact_mod_cast two_mul_choose_le_two_pow_sub_rank_two_three (Or.inr ⟨hr, hn⟩)
          have h11 := eval_one_one_tuttePoly_le_choose (M := M)
          have h02 := pow_corank_le_aeval_zero_left M (R := ℤ) (y := 2) (by norm_num)
          rw [MvPolynomial.aeval_eq_eval] at h02
          obtain ⟨hineq, hstrict⟩ := strict_merinoWelsh_of_eval_zero_left_and_loopless M (by omega)
          refine ⟨hineq, ⟨fun hEq ↦ by omega, fun hD ↦ ?_⟩⟩
          have hc := hD.ncard_ground_eq_two_mul_rank
          omega
        · refine ⟨densityThreshold r, fun M _ _ _ hr hn ↦ ?_⟩
          have hr4 : 4 ≤ M.rank := by omega
          have hdt : densityThreshold M.rank ≤ M.E.ncard := hr ▸ hn
          have h02 := eval_zero_two_ge_two_mul_eval_one_one_of_density M hr4 hdt
          obtain ⟨hineq, hstrict⟩ := strict_merinoWelsh_of_eval_zero_left_and_loopless M h02
          have h2r := two_mul_lt_densityThreshold hr4
          refine ⟨hineq, ⟨fun hEq ↦ by omega, fun hD ↦ ?_⟩⟩
          have hc := hD.ncard_ground_eq_two_mul_rank
          omega

private local instance instFiniteMatroidFin (k : ℕ) : Finite (Matroid (Fin k)) := by
  refine Finite.of_injective (fun M : Matroid (Fin k) ↦ (M.E, {I : Set (Fin k) | M.Indep I}))
    fun M₁ M₂ hEq ↦ ?_
  have hE : M₁.E = M₂.E := congr_arg Prod.fst hEq
  have hInd : {I : Set (Fin k) | M₁.Indep I} = {I : Set (Fin k) | M₂.Indep I} :=
    congr_arg Prod.snd hEq
  refine ext_indep hE fun I _ ↦ ?_
  have := Set.ext_iff.mp hInd I
  simpa using this

/-- **Fixed-Rank Finiteness Reduction**: for every fixed rank `r : ℕ`, there exists an explicit
bound `N` such that the Merino–Welsh conjecture holds for all finite loopless and coloopless
matroids of rank `r` if and only if it holds on the finite collection `(k : Fin N) × Matroid
(Fin k.1)`. -/
theorem finite_rank_conjecture_reduction.{u} (r : ℕ) :
    ∃ N : ℕ, Finite ((k : Fin N) × Matroid (Fin k.1)) ∧
      ((∀ (k : Fin N) (M : Matroid (Fin k.1)), M.Loopless → M✶.Loopless → M.rank = r →
          M.MerinoWelshIneq ∧
            ((MvPolynomial.eval ![2, 0] M.tuttePoly + MvPolynomial.eval ![0, 2] M.tuttePoly =
              2 * MvPolynomial.eval ![1, 1] M.tuttePoly) ↔ M.IsDirectSumUnifOneTwo)) ↔
        (∀ {α : Type u} (M : Matroid α) [M.Finite] [M.Loopless] [M✶.Loopless], M.rank = r →
          M.MerinoWelshIneq ∧
            ((MvPolynomial.eval ![2, 0] M.tuttePoly + MvPolynomial.eval ![0, 2] M.tuttePoly =
              2 * MvPolynomial.eval ![1, 1] M.tuttePoly) ↔ M.IsDirectSumUnifOneTwo))) := by
  obtain ⟨N, hN⟩ := merinoWelshIneq_of_large_ground.{u} r
  refine ⟨N, inferInstance, ⟨fun hfin α M _ _ _ hr ↦ ?_, fun hall k M hM hMd hr ↦ ?_⟩⟩
  · by_cases hbig : N ≤ M.E.ncard
    · exact hN M hr hbig
    · obtain ⟨n, M', hM'E, ⟨e⟩⟩ := exists_iso_fin_univ M
      have hn_eq : M'.E.ncard = M.E.ncard := by
        rw [← e.ncard_image Subset.rfl, e.image_ground]
      have hn_fin : n = M.E.ncard := by
        rw [← hn_eq, hM'E]
        simp
      have hk : n < N := by omega
      have hM'll : M'.Loopless := e.loopless_iff.mp ‹M.Loopless›
      have hM'dll : M'✶.Loopless := e.dual.loopless_iff.mp ‹M✶.Loopless›
      have hM'rk : M'.rank = r := e.rank_eq.symm.trans hr
      obtain ⟨hineq, heq⟩ := hfin ⟨n, hk⟩ M' hM'll hM'dll hM'rk
      refine ⟨e.merinoWelshIneq_iff.mpr hineq, ?_⟩
      rw [e.tuttePoly_eq, e.isDirectSumUnifOneTwo_iff]
      exact heq
  · let M' : Matroid (ULift.{u} (Fin k.1)) := M.mapEquiv Equiv.ulift.symm
    let e : M.Iso M' := Iso.ofEquiv rfl
    have _ : M'.Loopless := e.loopless_iff.mp hM
    have _ : M'✶.Loopless := e.dual.loopless_iff.mp hMd
    have hM'rk : M'.rank = r := e.rank_eq.symm.trans hr
    obtain ⟨hineq, heq⟩ := hall M' hM'rk
    refine ⟨e.merinoWelshIneq_iff.mpr hineq, ?_⟩
    rw [e.tuttePoly_eq, e.isDirectSumUnifOneTwo_iff]
    exact heq

end DensityTheorem

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma unif_isLoopless {r n : ℕ} (hr : 0 < r) : (unif r n).Loopless := by
  rw [unif_loopless_iff]
  exact Or.inr hr

private lemma unif_dual_isLoopless {r n : ℕ} (hrn : r < n) : (unif r n)✶.Loopless := by
  rw [unif_dual_loopless_iff hrn.le]
  exact Or.inr hrn

private lemma lt_logb_two_div {x : ℝ} {p q : ℕ} (hq : 0 < q) (hx : 0 < x)
    (hpow : (2 : ℝ) ^ p < x ^ q) : (p : ℝ) / q < Real.logb 2 x := by
  rw [Real.lt_logb_iff_rpow_lt one_lt_two hx]
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [← Real.rpow_lt_rpow_iff (Real.rpow_pos_of_pos two_pos _).le hx.le hqpos,
    ← Real.rpow_mul two_pos.le, div_mul_cancel₀ _ hqpos.ne']
  simpa only [Real.rpow_natCast] using hpow

private lemma logb_two_lt_div {x : ℝ} {p q : ℕ} (hq : 0 < q) (hx : 0 < x)
    (hpow : x ^ q < (2 : ℝ) ^ p) : Real.logb 2 x < (p : ℝ) / q := by
  rw [Real.logb_lt_iff_lt_rpow one_lt_two hx]
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [← Real.rpow_lt_rpow_iff hx.le (Real.rpow_pos_of_pos two_pos _).le hqpos,
    ← Real.rpow_mul two_pos.le, div_mul_cancel₀ _ hqpos.ne']
  simpa only [Real.rpow_natCast] using hpow

private lemma densityThreshold_three : densityThreshold 3 = 5 := by
  rw [densityThreshold_def]
  have h3_lo : (14 : ℝ) / 9 < Real.logb 2 3 := by
    simpa using lt_logb_two_div (p := 14) (q := 9) (by omega) (by norm_num) (by norm_num)
  have h3_hi : Real.logb 2 3 < 65 / 41 := by
    simpa using logb_two_lt_div (p := 65) (q := 41) (by omega) (by norm_num) (by norm_num)
  have hpos3 : 0 < Real.logb 2 3 := Real.logb_pos one_lt_two (by norm_num)
  have h3_2_lo : (3 : ℝ) / 5 < Real.logb 2 (Real.logb 2 3) := by
    have hpow : (3 : ℝ) / 5 < Real.logb 2 (14 / 9) := by
      simpa using lt_logb_two_div (x := (14 : ℝ) / 9) (p := 3) (q := 5)
        (by omega) (by norm_num) (by norm_num)
    exact hpow.trans (Real.logb_lt_logb one_lt_two (by norm_num) h3_lo)
  have h3_2_hi : Real.logb 2 (Real.logb 2 3) < 133 / 200 := by
    have hpow : Real.logb 2 (65 / 41) < 133 / 200 := by
      simpa using logb_two_lt_div (x := (65 : ℝ) / 41) (p := 133) (q := 200)
        (by omega) (by norm_num) (by norm_num)
    exact (Real.logb_lt_logb one_lt_two hpos3 h3_hi).trans hpow
  have hpos3_2 : 0 < Real.logb 2 (Real.logb 2 3) := by linarith
  have h3_3_lo : -(3 : ℝ) / 4 < Real.logb 2 (Real.logb 2 (Real.logb 2 3)) := by
    have hpow : -(3 : ℝ) / 4 < Real.logb 2 (3 / 5) := by
      rw [Real.lt_logb_iff_rpow_lt one_lt_two (by norm_num), neg_div,
        ← Real.rpow_lt_rpow_iff (Real.rpow_pos_of_pos two_pos _).le (by norm_num)
          (by norm_num : (0 : ℝ) < 4), ← Real.rpow_mul two_pos.le, neg_mul,
        div_mul_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0), Real.rpow_neg two_pos.le]
      norm_num
    exact hpow.trans (Real.logb_lt_logb one_lt_two (by norm_num) h3_2_lo)
  have h3_3_hi : Real.logb 2 (Real.logb 2 (Real.logb 2 3)) < -(10 : ℝ) / 17 := by
    have hpow : Real.logb 2 (133 / 200) < -(10 : ℝ) / 17 := by
      rw [Real.logb_lt_iff_lt_rpow one_lt_two (by norm_num), neg_div,
        ← Real.rpow_lt_rpow_iff (by norm_num) (Real.rpow_pos_of_pos two_pos _).le
          (by norm_num : (0 : ℝ) < 17), ← Real.rpow_mul two_pos.le, neg_mul,
        div_mul_cancel₀ _ (by norm_num : (17 : ℝ) ≠ 0), Real.rpow_neg two_pos.le]
      norm_num
    exact (Real.logb_lt_logb one_lt_two hpos3_2 h3_2_hi).trans hpow
  have hlo : (4 : ℝ) < (3 : ℕ) * (Real.logb 2 (3 : ℕ) + Real.logb 2 (Real.logb 2 (3 : ℕ)) +
      Real.logb 2 (Real.logb 2 (Real.logb 2 (3 : ℕ)))) := by
    push_cast
    linarith
  have hhi : (3 : ℕ) * (Real.logb 2 (3 : ℕ) + Real.logb 2 (Real.logb 2 (3 : ℕ)) +
      Real.logb 2 (Real.logb 2 (Real.logb 2 (3 : ℕ)))) ≤ 5 := by
    push_cast
    linarith
  have hc_le : Nat.ceil ((3 : ℕ) * (Real.logb 2 (3 : ℕ) + Real.logb 2 (Real.logb 2 (3 : ℕ)) +
      Real.logb 2 (Real.logb 2 (Real.logb 2 (3 : ℕ))))) ≤ 5 :=
    Nat.ceil_le.mpr (by simpa using hhi)
  have hc_lt : 4 < Nat.ceil ((3 : ℕ) * (Real.logb 2 (3 : ℕ) + Real.logb 2 (Real.logb 2 (3 : ℕ)) +
      Real.logb 2 (Real.logb 2 (Real.logb 2 (3 : ℕ))))) :=
    Nat.lt_ceil.mpr (by simpa using hlo)
  omega

/-- Positive boundary witness at the sharp `r = 4, n = 12` edge case: `unif 4 12` is finite,
loopless, coloopless, satisfies the density hypotheses (`4 ≤ 4`, `12 ≤ 12`), and satisfies both
`2 * T(1, 1) ≤ T(0, 2)` and `MerinoWelshIneq`. -/
theorem unif_four_twelve_density_witness :
    (unif 4 12).Loopless ∧ (unif 4 12)✶.Loopless ∧ (unif 4 12).rank = 4 ∧
      (unif 4 12).E.ncard = 12 ∧ densityThreshold (unif 4 12).rank ≤ (unif 4 12).E.ncard ∧
      2 * MvPolynomial.eval ![1, 1] (unif 4 12).tuttePoly ≤
        MvPolynomial.eval ![0, 2] (unif 4 12).tuttePoly ∧
      (unif 4 12).MerinoWelshIneq := by
  have _ : (unif 4 12)✶.Loopless := unif_dual_isLoopless (by omega)
  have hrk : (unif 4 12).rank = 4 := by rw [unif_rank_eq]; omega
  have hcard : (unif 4 12).E.ncard = 12 := by rw [unif_ground, ncard_univ, Nat.card_fin]
  have hdt : densityThreshold (unif 4 12).rank ≤ (unif 4 12).E.ncard := by
    rw [hrk, hcard, densityThreshold_four]
  exact ⟨unif_isLoopless (by omega), inferInstance, hrk, hcard, hdt,
    eval_zero_two_ge_two_mul_eval_one_one_of_density _ (by omega) hdt,
    merinoWelshIneq_of_density _ (by omega) hdt⟩

/-- Positive asymptotic witness at `r = 5, n = 20`: `unif 5 20` is finite, loopless, coloopless,
satisfies the density hypotheses (`5 ≥ 4`, `densityThreshold 5 = 20 ≤ 20`), and satisfies both
`2 * T(1, 1) ≤ T(0, 2)` and `MerinoWelshIneq`. -/
theorem unif_five_twenty_density_witness :
    (unif 5 20).Loopless ∧ (unif 5 20)✶.Loopless ∧ (unif 5 20).rank = 5 ∧
      (unif 5 20).E.ncard = 20 ∧ densityThreshold (unif 5 20).rank ≤ (unif 5 20).E.ncard ∧
      2 * MvPolynomial.eval ![1, 1] (unif 5 20).tuttePoly ≤
        MvPolynomial.eval ![0, 2] (unif 5 20).tuttePoly ∧
      (unif 5 20).MerinoWelshIneq := by
  have _ : (unif 5 20)✶.Loopless := unif_dual_isLoopless (by omega)
  have hrk : (unif 5 20).rank = 5 := by rw [unif_rank_eq]; omega
  have hcard : (unif 5 20).E.ncard = 20 := by rw [unif_ground, ncard_univ, Nat.card_fin]
  have hdt : densityThreshold (unif 5 20).rank ≤ (unif 5 20).E.ncard := by
    rw [hrk, hcard, densityThreshold_five]
  exact ⟨unif_isLoopless (by omega), inferInstance, hrk, hcard, hdt,
    eval_zero_two_ge_two_mul_eval_one_one_of_density _ (by omega) hdt,
    merinoWelshIneq_of_density _ (by omega) hdt⟩

/-- Sharpness witness for `[M✶.Loopless]`: `(unif 3 11).sum (unif 1 1)` is finite, loopless, of
rank `4` and size `12 = densityThreshold 4`, has an isthmus (`¬ M✶.Loopless`), and violates both
`2 * T_M(1, 1) ≤ T_M(0, 2)` and `MerinoWelshIneq` (`224 + 0 < 330`). -/
theorem not_merinoWelshIneq_sum_unif_three_eleven_one_one :
    let M := (unif 3 11).sum (unif 1 1)
    M.Loopless ∧ ¬ M✶.Loopless ∧ M.rank = 4 ∧
      densityThreshold M.rank ≤ M.E.ncard ∧
      MvPolynomial.eval ![0, 2] M.tuttePoly < 2 * MvPolynomial.eval ![1, 1] M.tuttePoly ∧
      ¬ M.MerinoWelshIneq := by
  intro M
  have hll : M.Loopless := by
    rw [sum_loopless_iff]
    exact ⟨unif_isLoopless (by omega), unif_isLoopless (by omega)⟩
  have hndll : ¬ M✶.Loopless := by
    rw [sum_dual_eq, sum_loopless_iff]
    rintro ⟨_, h1⟩
    exact unif_one_one_isColoop.2 h1
  have hrk : M.rank = 4 := by
    change ((unif 3 11).sum (unif 1 1)).rank = 4
    rw [sum_rank_eq, unif_rank_eq, unif_rank_eq]
    decide
  have hcard : M.E.ncard = 12 := by
    change ((unif 3 11).sum (unif 1 1)).E.ncard = 12
    rw [sum_ncard_ground, unif_ground, unif_ground, ncard_univ, ncard_univ,
      Nat.card_fin, Nat.card_fin]
  have hdt : densityThreshold M.rank ≤ M.E.ncard := by
    rw [hrk, hcard, densityThreshold_four]
  have h311_20 : MvPolynomial.eval ![2, 0] (unif 3 11).tuttePoly = 112 := by
    rw [← MvPolynomial.aeval_eq_eval, unif_aeval_tuttePoly_zero_right (by omega) (by omega),
      show Finset.Icc 1 3 = {1, 2, 3} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
    decide
  have h311_11 : MvPolynomial.eval ![1, 1] (unif 3 11).tuttePoly = 165 := by
    rw [unif_eval_one_one_tuttePoly (by omega)]
    decide
  have h11_20 : MvPolynomial.eval ![2, 0] (unif 1 1).tuttePoly = 2 := by
    rw [unif_self_tuttePoly]
    simp
  have h11_02 : MvPolynomial.eval ![0, 2] (unif 1 1).tuttePoly = 0 := by
    rw [unif_self_tuttePoly]
    simp
  have h11_11 : MvPolynomial.eval ![1, 1] (unif 1 1).tuttePoly = 1 := by
    rw [unif_self_tuttePoly]
    simp
  have hlt_02 : MvPolynomial.eval ![0, 2] M.tuttePoly <
      2 * MvPolynomial.eval ![1, 1] M.tuttePoly := by
    change MvPolynomial.eval ![0, 2] ((unif 3 11).sum (unif 1 1)).tuttePoly <
      2 * MvPolynomial.eval ![1, 1] ((unif 3 11).sum (unif 1 1)).tuttePoly
    rw [sum_tuttePoly, map_mul, map_mul, h311_11, h11_02, h11_11]
    omega
  have hnMW : ¬ M.MerinoWelshIneq := by
    change ¬ ((unif 3 11).sum (unif 1 1)).MerinoWelshIneq
    rw [merinoWelshIneq_iff, sum_tuttePoly, map_mul, map_mul, map_mul,
      h311_20, h311_11, h11_20, h11_02, h11_11]
    omega
  exact ⟨hll, hndll, hrk, hdt, hlt_02, hnMW⟩

/-- Sharpness witness for `4 ≤ M.rank` in the `T_M(0, 2) ≥ 2 * T_M(1, 1)` bound even when `M`
is both loopless and coloopless: `(unif 2 3).sum (unif 1 2)` has rank `3`, size
`5 = densityThreshold 3`, and satisfies `T_M(0, 2) = 4 < 12 = 2 * T_M(1, 1)`. -/
theorem not_eval_zero_two_ge_sum_unif_two_three_one_two :
    let M := (unif 2 3).sum (unif 1 2)
    M.Loopless ∧ M✶.Loopless ∧ M.rank = 3 ∧ densityThreshold M.rank ≤ M.E.ncard ∧
      MvPolynomial.eval ![0, 2] M.tuttePoly < 2 * MvPolynomial.eval ![1, 1] M.tuttePoly := by
  intro M
  have hll : M.Loopless := by
    rw [sum_loopless_iff]
    exact ⟨unif_isLoopless (by omega), unif_isLoopless (by omega)⟩
  have hdll : M✶.Loopless := by
    rw [sum_dual_eq, sum_loopless_iff, unif_dual_loopless_iff (by omega),
      unif_dual_loopless_iff (by omega)]
    omega
  have hrk : M.rank = 3 := by
    change ((unif 2 3).sum (unif 1 2)).rank = 3
    rw [sum_rank_eq, unif_rank_eq, unif_rank_eq]
    decide
  have hcard : M.E.ncard = 5 := by
    change ((unif 2 3).sum (unif 1 2)).E.ncard = 5
    rw [sum_ncard_ground, unif_ground, unif_ground, ncard_univ, ncard_univ,
      Nat.card_fin, Nat.card_fin]
  have hdt : densityThreshold M.rank ≤ M.E.ncard := by
    rw [hrk, hcard, densityThreshold_three]
  have h23_02 : MvPolynomial.eval ![0, 2] (unif 2 3).tuttePoly = 2 := by
    rw [← MvPolynomial.aeval_eq_eval, unif_aeval_tuttePoly_zero_left (by omega) (by omega),
      unif_aeval_tuttePoly_zero_right (by omega) (by omega)]
    simp
  have h23_11 : MvPolynomial.eval ![1, 1] (unif 2 3).tuttePoly = 3 := by
    rw [unif_eval_one_one_tuttePoly (by omega)]
    decide
  have h12_02 : MvPolynomial.eval ![0, 2] (unif 1 2).tuttePoly = 2 := by
    rw [← MvPolynomial.aeval_eq_eval, unif_aeval_tuttePoly_zero_left (by omega) (by omega),
      unif_aeval_tuttePoly_zero_right (by omega) (by omega)]
    simp
  have h12_11 : MvPolynomial.eval ![1, 1] (unif 1 2).tuttePoly = 2 := by
    rw [unif_eval_one_one_tuttePoly (by omega)]
    decide
  have hlt : MvPolynomial.eval ![0, 2] M.tuttePoly < 2 * MvPolynomial.eval ![1, 1] M.tuttePoly := by
    change MvPolynomial.eval ![0, 2] ((unif 2 3).sum (unif 1 2)).tuttePoly <
      2 * MvPolynomial.eval ![1, 1] ((unif 2 3).sum (unif 1 2)).tuttePoly
    rw [sum_tuttePoly, map_mul, map_mul, h23_02, h12_02, h23_11, h12_11]
    omega
  exact ⟨hll, hdll, hrk, hdt, hlt⟩

/-- Sharpness witness for `4 ≤ M.rank` in `merinoWelshIneq_of_density` under the exact
colooplessness assumption `[M✶.Loopless]`: `(unif 3 4).sum (unif 0 1)` is finite, coloopless,
of rank `3` and size `5 = densityThreshold 3`, yet violates `MerinoWelshIneq` (`0 + 4 < 8`). -/
theorem not_merinoWelshIneq_sum_unif_three_four_zero_one :
    let M := (unif 3 4).sum (unif 0 1)
    M✶.Loopless ∧ M.rank = 3 ∧ densityThreshold M.rank ≤ M.E.ncard ∧ ¬ M.MerinoWelshIneq := by
  intro M
  have hdll : M✶.Loopless := by
    rw [sum_dual_eq, sum_loopless_iff, unif_dual_loopless_iff (by omega),
      unif_dual_loopless_iff (by omega)]
    omega
  have hrk : M.rank = 3 := by
    change ((unif 3 4).sum (unif 0 1)).rank = 3
    rw [sum_rank_eq, unif_rank_eq, unif_rank_eq]
    decide
  have hcard : M.E.ncard = 5 := by
    change ((unif 3 4).sum (unif 0 1)).E.ncard = 5
    rw [sum_ncard_ground, unif_ground, unif_ground, ncard_univ, ncard_univ,
      Nat.card_fin, Nat.card_fin]
  have hdt : densityThreshold M.rank ≤ M.E.ncard := by
    rw [hrk, hcard, densityThreshold_three]
  have h34_02 : MvPolynomial.eval ![0, 2] (unif 3 4).tuttePoly = 2 := by
    rw [← MvPolynomial.aeval_eq_eval, unif_aeval_tuttePoly_zero_left (by omega) (by omega),
      unif_aeval_tuttePoly_zero_right (by omega) (by omega)]
    simp
  have h34_11 : MvPolynomial.eval ![1, 1] (unif 3 4).tuttePoly = 4 := by
    rw [unif_eval_one_one_tuttePoly (by omega)]
    decide
  have h01_20 : MvPolynomial.eval ![2, 0] (unif 0 1).tuttePoly = 0 := by
    rw [unif_zero_tuttePoly]
    simp
  have h01_02 : MvPolynomial.eval ![0, 2] (unif 0 1).tuttePoly = 2 := by
    rw [unif_zero_tuttePoly]
    simp
  have h01_11 : MvPolynomial.eval ![1, 1] (unif 0 1).tuttePoly = 1 := by
    rw [unif_zero_tuttePoly]
    simp
  have hnMW : ¬ M.MerinoWelshIneq := by
    change ¬ ((unif 3 4).sum (unif 0 1)).MerinoWelshIneq
    rw [merinoWelshIneq_iff, sum_tuttePoly, map_mul, map_mul, map_mul,
      h34_02, h34_11, h01_20, h01_02, h01_11]
    omega
  exact ⟨hdll, hrk, hdt, hnMW⟩

end Witnesses

end Papers.arxiv_2105_01825
