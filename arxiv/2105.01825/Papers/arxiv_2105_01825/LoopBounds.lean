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

public import Papers.arxiv_2105_01825.Cocircuits

/-!
# Loop Conditions for the Merino–Welsh Inequality

Formalizes Proposition 3.3 (`main.tex:225–234`) of Kung (`arXiv:2105.01825`): constructs the
rank-`2` single-loop counterexample `(unif 2 3).sum (unif 0 1)` refuting the unguarded statement
and its intermediate binomial step `2^{n - r} ≥ 2 \binom{n - r + 1}{r}`, proves the complete sharp
loop criteria covering every rank `r ≠ 2` (including ranks `3` and `4` via loop deletion and
simplification of `M.removeLoops✶`) and every matroid with at least `r` loops (hence all cases
except `(M.rank, M.loops.ncard) = (2, 1)`), and provides positive witnesses across ranks `3`, `4`,
and `5`.

## Main declarations

- `Papers.arxiv_2105_01825.not_merinoWelshIneq_loop_bound_r_eq_two`: counterexample
  `(unif 2 3).sum (unif 0 1)` refuting Proposition 3.3 (`main.tex:225–234`) and its intermediate
  binomial inequality.
- `Papers.arxiv_2105_01825.merinoWelshIneq_of_rank_le_loops`,
  `Papers.arxiv_2105_01825.merinoWelshIneq_of_five_le_rank_and_loops`,
  `Papers.arxiv_2105_01825.merinoWelshIneq_of_rank_le_one_and_coloopless`,
  `Papers.arxiv_2105_01825.merinoWelshIneq_of_two_mul_choose_sdiff_loops`,
  `Papers.arxiv_2105_01825.merinoWelshIneq_of_rank_ne_two_and_loops`,
  `Papers.arxiv_2105_01825.merinoWelshIneq_of_rank_sub_one_le_loops`: sharp repaired forms of
  Proposition 3.3 covering all cases except `(M.rank, M.loops.ncard) = (2, 1)`.
- `Papers.arxiv_2105_01825.sum_unif_three_five_zero_two_loop_witness`,
  `Papers.arxiv_2105_01825.sum_unif_four_seven_zero_three_loop_witness`,
  `Papers.arxiv_2105_01825.sum_unif_five_six_zero_four_loop_witness`: positive non-vacuity
  witnesses for the repaired loop criteria at ranks `3`, `4`, and `5`.

## Source correspondence

In `main.tex` (Section 3, ``):
- Proposition 3.3 (`main.tex:225–234`): `not_merinoWelshIneq_loop_bound_r_eq_two` and the repaired
  theorems `merinoWelshIneq_of_rank_le_loops`, `merinoWelshIneq_of_five_le_rank_and_loops`,
  `merinoWelshIneq_of_rank_le_one_and_coloopless`,
  `merinoWelshIneq_of_two_mul_choose_sdiff_loops`, `merinoWelshIneq_of_rank_ne_two_and_loops`,
  `merinoWelshIneq_of_rank_sub_one_le_loops`.

## Formalization Notes
Proposition 3.3 (`main.tex:225–234`) and its proof step `2^{n - r} ≥ 2 \binom{n - r + 1}{r}` fail
for `(unif 2 3).sum (unif 0 1)` (`r = 2, n = 4`, `1 = 2 - 1` loop, `T(2, 0) + T(0, 2) = 4 < 6`),
while Proposition 3.3 holds unconditionally for every `r ≠ 2` and whenever `r ≤ M.loops.ncard`.
-/

public section

namespace Papers.arxiv_2105_01825

open Matroid Set Function

/-! ### 1. Proposition 3.3 Counterexample and Sharp Repairs -/

section LoopCriteria

private lemma sum_loops_ncard {α β : Type*} (M : Matroid α) (N : Matroid β)
    [M.Finite] [N.Finite] : (M.sum N).loops.ncard = M.loops.ncard + N.loops.ncard := by
  have hset : (M.sum N).loops = Sum.inl '' M.loops ∪ Sum.inr '' N.loops := by
    ext x
    simp only [← isLoop_iff, mem_union, mem_image]
    cases x with
    | inl a =>
      have hinl : (M.sum N).IsLoop (Sum.inl a) ↔ M.IsLoop a := by
        rw [← singleton_dep, ← singleton_dep, dep_iff, dep_iff, sum_indep_iff, sum_ground]
        have h1 : Sum.inl ⁻¹' ({Sum.inl a} : Set (α ⊕ β)) = {a} := by ext z; simp
        have h2 : Sum.inr ⁻¹' ({Sum.inl a} : Set (α ⊕ β)) = ∅ := by ext z; simp
        rw [h1, h2, and_iff_left N.empty_indep]
        simp
      constructor
      · intro hx
        exact Or.inl ⟨a, hinl.mp hx, rfl⟩
      · rintro (⟨a', ha', hEq⟩ | ⟨b', _, hEq⟩)
        · cases Sum.inl.inj hEq
          exact hinl.mpr ha'
        · cases hEq
    | inr b =>
      have hinr : (M.sum N).IsLoop (Sum.inr b) ↔ N.IsLoop b := by
        rw [← singleton_dep, ← singleton_dep, dep_iff, dep_iff, sum_indep_iff, sum_ground]
        have h1 : Sum.inl ⁻¹' ({Sum.inr b} : Set (α ⊕ β)) = ∅ := by ext z; simp
        have h2 : Sum.inr ⁻¹' ({Sum.inr b} : Set (α ⊕ β)) = {b} := by ext z; simp
        rw [h1, h2, and_iff_right M.empty_indep]
        simp
      constructor
      · intro hx
        exact Or.inr ⟨b, hinr.mp hx, rfl⟩
      · rintro (⟨a', _, hEq⟩ | ⟨b', hb', hEq⟩)
        · cases hEq
        · cases Sum.inr.inj hEq
          exact hinr.mpr hb'
  have hdisj : Disjoint (Sum.inl '' M.loops) (Sum.inr '' N.loops) := by
    rw [disjoint_iff_forall_ne]
    rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩ hEq
    cases hEq
  have hfin1 : (Sum.inl '' M.loops : Set (α ⊕ β)).Finite :=
    (M.ground_finite.subset M.loops_subset_ground).image Sum.inl
  have hfin2 : (Sum.inr '' N.loops : Set (α ⊕ β)).Finite :=
    (N.ground_finite.subset N.loops_subset_ground).image Sum.inr
  rw [hset, ncard_union_eq hdisj hfin1 hfin2,
    ncard_image_of_injective _ Sum.inl_injective,
    ncard_image_of_injective _ Sum.inr_injective]

private lemma unif_loops_ncard_of_pos {r n : ℕ} (hr : 0 < r) : (unif r n).loops.ncard = 0 := by
  have hll : (unif r n).Loopless := by rw [unif_loopless_iff]; exact Or.inr hr
  rw [hll.loops_eq_empty, ncard_empty]

private lemma unif_zero_loops_ncard (n : ℕ) : (unif 0 n).loops.ncard = n := by
  have hl : (unif 0 n).loops = univ := by
    ext e
    simp [← isLoop_iff, unif_isLoop_iff]
  rw [hl, ncard_univ, Nat.card_fin]

private lemma rank_le_ncard_sdiff_loops {α : Type*} (M : Matroid α) [M.Finite] :
    M.rank ≤ M.E.ncard - M.loops.ncard := by
  have hcard : M.removeLoops.E.ncard = M.E.ncard - M.loops.ncard := by
    have h := M.removeLoops_ncard_add_loops_ncard
    omega
  have hrk : M.removeLoops.rank ≤ M.removeLoops.E.ncard := by
    rw [← rk_ground]
    exact rk_le_ncard M.removeLoops.ground_finite
  rw [M.removeLoops_rank] at hrk
  omega

private lemma sum_unif_zero_witness_props {r n l : ℕ} (hr : 0 < r) (hrn : r < n) (hl : 0 < l) :
    ((unif r n).sum (unif 0 l))✶.Loopless ∧
      ¬ ((unif r n).sum (unif 0 l)).Loopless ∧
      ((unif r n).sum (unif 0 l)).rank = r ∧
      ((unif r n).sum (unif 0 l)).E.ncard = n + l ∧
      ((unif r n).sum (unif 0 l)).loops.ncard = l := by
  have hdll : ((unif r n).sum (unif 0 l))✶.Loopless := by
    rw [sum_dual_eq, sum_loopless_iff, unif_dual_loopless_iff hrn.le,
      unif_dual_loopless_iff (Nat.zero_le l)]
    exact ⟨Or.inr hrn, Or.inr hl⟩
  have hnll : ¬ ((unif r n).sum (unif 0 l)).Loopless := by
    rw [sum_loopless_iff]
    rintro ⟨_, h0⟩
    rw [unif_loopless_iff] at h0
    omega
  have hrk : ((unif r n).sum (unif 0 l)).rank = r := by
    rw [sum_rank_eq, unif_rank_eq, unif_rank_eq, min_eq_right hrn.le, min_eq_right (Nat.zero_le l),
      add_zero]
  have hcard : ((unif r n).sum (unif 0 l)).E.ncard = n + l := by
    rw [sum_ncard_ground, unif_ground, unif_ground, ncard_univ, ncard_univ,
      Nat.card_fin, Nat.card_fin]
  have hloops : ((unif r n).sum (unif 0 l)).loops.ncard = l := by
    rw [sum_loops_ncard, unif_loops_ncard_of_pos hr, unif_zero_loops_ncard, zero_add]
  exact ⟨hdll, hnll, hrk, hcard, hloops⟩

/-- Counterexample showing the rank-minus-one loop criterion fails at rank `2`:
`(unif 2 3).sum (unif 0 1)` is finite and coloopless, has rank `2`, size `4`, and `1 = 2 - 1`
loop, yet `2^{4 - 2} = 4 < 6 = 2 \binom{4 - 2 + 1}{2}` and
`T_M(2, 0) + T_M(0, 2) = 0 + 4 < 6 = 2 * T_M(1, 1)`. -/
theorem not_merinoWelshIneq_loop_bound_r_eq_two :
    let M := (unif 2 3).sum (unif 0 1)
    M✶.Loopless ∧ M.rank = 2 ∧ M.E.ncard = 4 ∧ M.loops.ncard = 1 ∧
      M.rank - 1 ≤ M.loops.ncard ∧
      2 ^ (M.E.ncard - M.rank) < 2 * Nat.choose (M.E.ncard - M.rank + 1) M.rank ∧
      ¬ M.MerinoWelshIneq := by
  intro M
  obtain ⟨_, _, hrk, hcard, hloops⟩ :=
    sum_unif_zero_witness_props (r := 2) (n := 3) (l := 1) (by omega) (by omega) (by omega)
  have hbin : 2 ^ (M.E.ncard - M.rank) < 2 * Nat.choose (M.E.ncard - M.rank + 1) M.rank := by
    dsimp only [M]
    rw [hrk, hcard]
    decide
  exact ⟨not_merinoWelshIneq_sum_unif_two_three_zero_one.1, hrk, hcard, hloops,
    by dsimp only [M]; omega, hbin, not_merinoWelshIneq_sum_unif_two_three_zero_one.2.2⟩

/-- Every finite coloopless matroid `M` satisfying `M.rank ≤ M.loops.ncard` satisfies
`2 * T_M(1, 1) ≤ T_M(0, 2)` and hence `Matroid.MerinoWelshIneq`. -/
theorem merinoWelshIneq_of_rank_le_loops {α : Type*} (M : Matroid α) [M.Finite] [M✶.Loopless]
    (hl : M.rank ≤ M.loops.ncard) : M.MerinoWelshIneq := by
  by_cases hr0 : M.rank = 0
  · exact merinoWelshIneq_of_rank_eq_zero hr0
  · have hrem_le : M.rank ≤ M.E.ncard - M.loops.ncard := rank_le_ncard_sdiff_loops M
    have hpos_rem : 1 ≤ M.E.ncard - M.loops.ncard := by omega
    have hbin := two_mul_choose_le_two_pow hpos_rem (r := M.rank)
    have hpow : 2 ^ (M.E.ncard - M.loops.ncard) ≤ 2 ^ (M.E.ncard - M.rank) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h11 := eval_one_one_tuttePoly_le_choose_sdiff_loops M
    have h02 := pow_corank_le_aeval_zero_left M (R := ℤ) (y := 2) (by norm_num)
    rw [MvPolynomial.aeval_eq_eval] at h02
    have hcomb : (2 * Nat.choose (M.E.ncard - M.loops.ncard) M.rank : ℤ) ≤
        2 ^ (M.E.ncard - M.rank) := by
      exact_mod_cast hbin.trans hpow
    exact merinoWelshIneq_of_eval_zero_left (by omega)

private lemma two_mul_choose_le_two_pow_sub_one_of_five_le :
    ∀ r m : ℕ, 5 ≤ r → 2 * Nat.choose m r ≤ 2 ^ (m - 1) := by
  intro r m hr
  induction r, hr using Nat.le_induction generalizing m with
  | base =>
    by_cases hm5 : m < 5
    · simp [Nat.choose_eq_zero_of_lt hm5]
    · by_cases hm10 : m < 10
      · have h59 : m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
        rcases h59 with rfl | rfl | rfl | rfl | rfl <;> decide
      · exact two_mul_choose_le_two_pow_sub_one_of_base (by omega) (by omega : 2 * 5 ≤ 10)
          (by decide) (by omega)
  | succ r hr ih =>
    induction m with
    | zero => simp
    | succ m ihm =>
      by_cases hm0 : m = 0
      · subst hm0
        rw [Nat.choose_eq_zero_of_lt (by omega)]
        simp
      · rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, mul_add, Nat.add_sub_cancel]
        have h1 := ihm
        have h2 := ih m
        have hexp : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
          have hpow : m = (m - 1) + 1 := by omega
          conv_lhs => rw [hpow, pow_succ]
          omega
        omega

/-- Every finite coloopless matroid `M` with `5 ≤ M.rank` and at least `M.rank - 1` loops
satisfies `2 * T_M(1, 1) ≤ T_M(0, 2)` and hence `Matroid.MerinoWelshIneq`. -/
theorem merinoWelshIneq_of_five_le_rank_and_loops {α : Type*} (M : Matroid α) [M.Finite]
    [M✶.Loopless] (hr : 5 ≤ M.rank) (hl : M.rank - 1 ≤ M.loops.ncard) :
    M.MerinoWelshIneq := by
  have hrem_le : M.rank ≤ M.E.ncard - M.loops.ncard := rank_le_ncard_sdiff_loops M
  have hch_mono : Nat.choose (M.E.ncard - M.loops.ncard) M.rank ≤
      Nat.choose (M.E.ncard - (M.rank - 1)) M.rank :=
    Nat.choose_le_choose M.rank (by omega)
  have hbin := two_mul_choose_le_two_pow_sub_one_of_five_le M.rank
    (M.E.ncard - (M.rank - 1)) hr
  have hexp : M.E.ncard - (M.rank - 1) - 1 = M.E.ncard - M.rank := by omega
  rw [hexp] at hbin
  have h11 := eval_one_one_tuttePoly_le_choose_sdiff_loops M
  have h02 := pow_corank_le_aeval_zero_left M (R := ℤ) (y := 2) (by norm_num)
  rw [MvPolynomial.aeval_eq_eval] at h02
  have hch_cast : (2 * Nat.choose (M.E.ncard - M.loops.ncard) M.rank : ℤ) ≤
      (2 : ℤ) ^ (M.E.ncard - M.rank) := by
    exact_mod_cast (Nat.mul_le_mul_left 2 hch_mono).trans hbin
  exact merinoWelshIneq_of_eval_zero_left (by omega)

/-- Every finite coloopless matroid `M` of rank at most `1` satisfies `Matroid.MerinoWelshIneq`. -/
theorem merinoWelshIneq_of_rank_le_one_and_coloopless {α : Type*} (M : Matroid α) [M.Finite]
    [M✶.Loopless] (hr : M.rank ≤ 1) : M.MerinoWelshIneq := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with hr0 | hr1
  · exact merinoWelshIneq_of_rank_eq_zero hr0
  · by_cases hll : M.Loopless
    · have _ : M.Loopless := hll
      exact merinoWelshIneq_of_rank_eq_one M hr1
    · rw [loopless_iff_forall_not_isLoop] at hll
      push Not at hll
      obtain ⟨e, _, he_loop⟩ := hll
      have hloops : 1 ≤ M.loops.ncard := by
        have hfin : M.loops.Finite := M.ground_finite.subset M.loops_subset_ground
        have hle := ncard_le_ncard (singleton_subset_iff.mpr he_loop) hfin
        rwa [ncard_singleton] at hle
      exact merinoWelshIneq_of_rank_le_loops M (by omega)

/-- Every finite coloopless matroid `M` satisfying
`2 * Nat.choose (M.E.ncard - M.loops.ncard) M.rank ≤ 2 ^ (M.E.ncard - M.rank)` satisfies
`2 * T_M(1, 1) ≤ T_M(0, 2)` and hence `Matroid.MerinoWelshIneq`. -/
theorem merinoWelshIneq_of_two_mul_choose_sdiff_loops {α : Type*} (M : Matroid α) [M.Finite]
    [M✶.Loopless]
    (h : 2 * Nat.choose (M.E.ncard - M.loops.ncard) M.rank ≤ 2 ^ (M.E.ncard - M.rank)) :
    M.MerinoWelshIneq := by
  have h11 := eval_one_one_tuttePoly_le_choose_sdiff_loops M
  have h02 := pow_corank_le_aeval_zero_left M (R := ℤ) (y := 2) (by norm_num)
  rw [MvPolynomial.aeval_eq_eval] at h02
  have hcast : (2 * Nat.choose (M.E.ncard - M.loops.ncard) M.rank : ℤ) ≤
      (2 : ℤ) ^ (M.E.ncard - M.rank) := by
    exact_mod_cast h
  exact merinoWelshIneq_of_eval_zero_left (by omega)

private lemma two_mul_choose_add_le_of_step {j k : ℕ} (hk : 1 ≤ k) (hjk : j ≤ k + 1)
    (hbase : 2 * Nat.choose (k + j) j ≤ 2 ^ (j - 1) * (2 ^ k + j * 2 ^ (k - 1))) :
    2 * Nat.choose ((k + 1) + j) j ≤ 2 ^ (j - 1) * (2 ^ (k + 1) + j * 2 ^ k) := by
  have hmul : (k + 1) * Nat.choose ((k + 1) + j) j = (k + j + 1) * Nat.choose (k + j) j := by
    have h1 := Nat.add_one_mul_choose_eq (k + j) k
    have hs1 : Nat.choose (k + j) k = Nat.choose (k + j) j := by
      rw [← Nat.choose_symm (by omega : k ≤ k + j), Nat.add_sub_cancel_left]
    have hs2 : Nat.choose (k + j + 1) (k + 1) = Nat.choose ((k + 1) + j) j := by
      rw [show k + j + 1 = (k + 1) + j by omega,
        ← Nat.choose_symm (by omega : k + 1 ≤ (k + 1) + j), Nat.add_sub_cancel_left]
    rw [hs1, hs2] at h1
    linarith
  have hstep : (k + 1) * (2 * Nat.choose ((k + 1) + j) j) ≤
      (k + 1) * (2 * (2 * Nat.choose (k + j) j)) := by
    calc (k + 1) * (2 * Nat.choose ((k + 1) + j) j)
        = 2 * ((k + 1) * Nat.choose ((k + 1) + j) j) := by ring
      _ = 2 * ((k + j + 1) * Nat.choose (k + j) j) := by rw [hmul]
      _ ≤ 2 * (2 * (k + 1) * Nat.choose (k + j) j) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (by omega))
      _ = (k + 1) * (2 * (2 * Nat.choose (k + j) j)) := by ring
  have hch : 2 * Nat.choose ((k + 1) + j) j ≤ 2 * (2 * Nat.choose (k + j) j) :=
    Nat.le_of_mul_le_mul_left hstep (Nat.succ_pos k)
  have hrhs : 2 * (2 ^ (j - 1) * (2 ^ k + j * 2 ^ (k - 1))) =
      2 ^ (j - 1) * (2 ^ (k + 1) + j * 2 ^ k) := by
    have hpow1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    have hpow2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    rw [hpow1, hpow2]
    ring
  calc 2 * Nat.choose ((k + 1) + j) j
      ≤ 2 * (2 * Nat.choose (k + j) j) := hch
    _ ≤ 2 * (2 ^ (j - 1) * (2 ^ k + j * 2 ^ (k - 1))) := Nat.mul_le_mul_left 2 hbase
    _ = 2 ^ (j - 1) * (2 ^ (k + 1) + j * 2 ^ k) := hrhs

private lemma two_mul_choose_add_le_pow_mul {j k : ℕ} (hj1 : 1 ≤ j) (hj4 : j ≤ 4) (hk : 2 ≤ k) :
    2 * Nat.choose (k + j) j ≤ 2 ^ (j - 1) * (2 ^ k + j * 2 ^ (k - 1)) := by
  by_cases hj3 : j ≤ 3
  · have hbase : 2 * Nat.choose (2 + j) j ≤ 2 ^ (j - 1) * (2 ^ 2 + j * 2 ^ (2 - 1)) := by
      have hj : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hj with rfl | rfl | rfl <;> decide
    induction k, hk using Nat.le_induction with
    | base => exact hbase
    | succ m hm ih => exact two_mul_choose_add_le_of_step (by omega) (by omega) ih
  · obtain rfl : j = 4 := by omega
    rcases eq_or_lt_of_le hk with rfl | hk2
    · decide
    · have hk3 : 3 ≤ k := hk2
      clear hk hk2
      induction k, hk3 using Nat.le_induction with
      | base => decide
      | succ m hm ih => exact two_mul_choose_add_le_of_step (by omega) (by omega) ih

private lemma rank_three_or_four_simplification_arith {r k d : ℕ} (hr : r = 3 ∨ r = 4)
    (hk : 2 ≤ k) (hd : d ≤ r) :
    2 * Nat.choose (k + r - d) (r - d) * 2 ^ d ≤
      2 ^ (r - 1) * (2 ^ k + (r - d) * 2 ^ (k - 1)) := by
  by_cases hdr : d = r
  · subst hdr
    simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.choose_zero_right, mul_one, zero_mul,
      add_zero]
    have hpowk : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    calc 2 * 2 ^ d = 2 ^ (d - 1) * 2 ^ 2 := by
          rw [← pow_succ', ← pow_add]
          congr 1
          omega
      _ ≤ 2 ^ (d - 1) * 2 ^ k := Nat.mul_le_mul_left _ hpowk
  · have hj1 : 1 ≤ r - d := by omega
    have hj4 : r - d ≤ 4 := by omega
    have hmain := two_mul_choose_add_le_pow_mul hj1 hj4 hk
    have hexp : r - 1 = d + (r - d - 1) := by omega
    have hadd : k + r - d = k + (r - d) := by omega
    rw [hadd]
    calc 2 * Nat.choose (k + (r - d)) (r - d) * 2 ^ d
        = 2 ^ d * (2 * Nat.choose (k + (r - d)) (r - d)) := by ring
      _ ≤ 2 ^ d * (2 ^ (r - d - 1) * (2 ^ k + (r - d) * 2 ^ (k - 1))) :=
          Nat.mul_le_mul_left _ hmain
      _ = 2 ^ (r - 1) * (2 ^ k + (r - d) * 2 ^ (k - 1)) := by
          rw [hexp, pow_add, mul_assoc]

private lemma merinoWelshIneq_of_rank_three_or_four_and_loops {α : Type*} (M : Matroid α)
    [M.Finite] [M✶.Loopless] (hr : M.rank = 3 ∨ M.rank = 4)
    (hl : M.rank - 1 ≤ M.loops.ncard) : M.MerinoWelshIneq := by
  by_cases hle : M.rank ≤ M.loops.ncard
  · exact merinoWelshIneq_of_rank_le_loops M hle
  · have hl_eq : M.loops.ncard = M.rank - 1 := by omega
    set N := M.removeLoops
    have hN_dual_ll : N✶.Loopless := M.removeLoops_dual_loopless
    have hN_rank : N.rank = M.rank := M.removeLoops_rank
    have hN_rank_le : N.rank ≤ N.E.ncard := by
      rw [← rk_ground]
      exact rk_le_ncard N.ground_finite
    have hN_pos : 1 ≤ N.E.ncard - N.rank := by
      have hK2 : ∀ K, N.IsCocircuit K → 2 ≤ K.ncard :=
        (dual_loopless_iff_forall_two_le_isCocircuit (M := N)).mp hN_dual_ll
      have hlen := rank_add_sub_one_le_ncard_of_forall_isCocircuit (M := N) (by omega) hK2
      omega
    have hM_11 : MvPolynomial.eval ![1, 1] M.tuttePoly = MvPolynomial.eval ![1, 1] N.tuttePoly :=
      (eval_one_one_tuttePoly_eq_removeLoops M).symm
    have hM_02 : MvPolynomial.eval ![0, 2] M.tuttePoly =
        (2 : ℤ) ^ (M.rank - 1) * MvPolynomial.eval ![0, 2] N.tuttePoly := by
      conv_lhs => rw [removeLoops_tuttePoly M, hl_eq]
      simp only [map_mul, map_pow, MvPolynomial.eval_X, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rfl
    by_cases hk1 : N.E.ncard - N.rank = 1
    · have hN_card : N.E.ncard = M.rank + 1 := by omega
      have hN_11 : MvPolynomial.eval ![1, 1] N.tuttePoly ≤ (M.rank + 1 : ℤ) := by
        have h := eval_one_one_tuttePoly_le_choose (M := N)
        rw [hN_card, hN_rank, Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one] at h
        exact h
      have hN_02 : (2 : ℤ) ≤ MvPolynomial.eval ![0, 2] N.tuttePoly := by
        have h := pow_corank_le_aeval_zero_left N (R := ℤ) (y := 2) (by norm_num)
        rw [MvPolynomial.aeval_eq_eval, hk1, pow_one] at h
        exact h
      have hpow_nonneg : (0 : ℤ) ≤ (2 : ℤ) ^ (M.rank - 1) := by positivity
      have h02_lb : (2 : ℤ) ^ (M.rank - 1) * 2 ≤ MvPolynomial.eval ![0, 2] M.tuttePoly := by
        rw [hM_02]
        exact mul_le_mul_of_nonneg_left hN_02 hpow_nonneg
      have hnum : (2 : ℤ) * (M.rank + 1 : ℤ) ≤ (2 : ℤ) ^ (M.rank - 1) * 2 := by
        rcases hr with hr3 | hr4
        · rw [hr3]; norm_num
        · rw [hr4]; norm_num
      exact merinoWelshIneq_of_eval_zero_left (by omega)
    · have hk2 : 2 ≤ N.E.ncard - N.rank := by omega
      set k := N✶.rank
      set S := N✶.simplification
      have hN_dual_card : N✶.E.ncard = N.E.ncard := congr_arg Set.ncard N.dual_ground
      have hN_dual_rank : k = N.E.ncard - N.rank := by
        have hsum := N.rank_add_dual_rank
        omega
      have hk2' : 2 ≤ k := by omega
      have hS_rank : S.rank = k := N✶.simplification_rank_eq
      have hS_card_le : S.E.ncard ≤ N✶.E.ncard := by
        simpa only [S, simplification_ground_eq] using
          ncard_le_ncard N✶.simplificationGround_subset N✶.ground_finite
      have hS_rank_le : k ≤ S.E.ncard := by
        rw [← hS_rank, ← rk_ground]
        exact rk_le_ncard S.ground_finite
      set d := N✶.E.ncard - S.E.ncard
      have hd_le : d ≤ M.rank := by omega
      have hS_card_eq : S.E.ncard = k + M.rank - d := by omega
      have hS_corank_eq : S.E.ncard - S.rank = M.rank - d := by omega
      have h11_ub : MvPolynomial.eval ![1, 1] M.tuttePoly ≤
          (Nat.choose (k + M.rank - d) (M.rank - d) : ℤ) * (2 : ℤ) ^ d := by
        have h := Loopless.eval_one_one_tuttePoly_le_choose_simplification_mul_two_pow (M := N✶)
        rw [eval_tuttePoly_dual (M := N) 1 1, ← hM_11] at h
        change MvPolynomial.eval ![1, 1] M.tuttePoly ≤
          (Nat.choose S.E.ncard k : ℤ) * (2 : ℤ) ^ d at h
        have hch : Nat.choose S.E.ncard k = Nat.choose (k + M.rank - d) (M.rank - d) := by
          rw [hS_card_eq, ← Nat.choose_symm (by omega : k ≤ k + M.rank - d),
            show k + M.rank - d - k = M.rank - d by omega]
        rwa [hch] at h
      have h02_eq : MvPolynomial.eval ![0, 2] N.tuttePoly =
          MvPolynomial.eval ![2, 0] S.tuttePoly := by
        rw [← eval_tuttePoly_dual (M := N) 2 0, ← MvPolynomial.aeval_eq_eval,
          Loopless.aeval_tuttePoly_simplification_zero_right (M := N✶) (R := ℤ) 2,
          MvPolynomial.aeval_eq_eval]
      have h02_N_lb : (2 : ℤ) ^ k + ((M.rank - d : ℕ) : ℤ) * (2 : ℤ) ^ (k - 1) ≤
          MvPolynomial.eval ![0, 2] N.tuttePoly := by
        have h := Simple.two_pow_rank_add_mul_le_eval_two_zero_tuttePoly (M := S)
        rwa [hS_corank_eq, hS_rank, ← h02_eq] at h
      have hpow_nonneg : (0 : ℤ) ≤ (2 : ℤ) ^ (M.rank - 1) := by positivity
      have h02_M_lb : (2 : ℤ) ^ (M.rank - 1) *
          ((2 : ℤ) ^ k + ((M.rank - d : ℕ) : ℤ) * (2 : ℤ) ^ (k - 1)) ≤
          MvPolynomial.eval ![0, 2] M.tuttePoly := by
        rw [hM_02]
        exact mul_le_mul_of_nonneg_left h02_N_lb hpow_nonneg
      have harith : (2 : ℤ) * (Nat.choose (k + M.rank - d) (M.rank - d) : ℤ) * (2 : ℤ) ^ d ≤
          (2 : ℤ) ^ (M.rank - 1) *
            ((2 : ℤ) ^ k + ((M.rank - d : ℕ) : ℤ) * (2 : ℤ) ^ (k - 1)) := by
        exact_mod_cast rank_three_or_four_simplification_arith hr hk2' hd_le
      exact merinoWelshIneq_of_eval_zero_left (by linarith)

/-- Every finite coloopless matroid `M` with `M.rank ≠ 2` and at least `M.rank - 1` loops
satisfies `Matroid.MerinoWelshIneq`. -/
theorem merinoWelshIneq_of_rank_ne_two_and_loops {α : Type*} (M : Matroid α) [M.Finite]
    [M✶.Loopless] (hr : M.rank ≠ 2) (hl : M.rank - 1 ≤ M.loops.ncard) : M.MerinoWelshIneq := by
  rcases Nat.lt_trichotomy M.rank 2 with hr1 | hr2 | hr3
  · exact merinoWelshIneq_of_rank_le_one_and_coloopless M (by omega)
  · exact absurd hr2 hr
  · by_cases hr5 : 5 ≤ M.rank
    · exact merinoWelshIneq_of_five_le_rank_and_loops M hr5 hl
    · exact merinoWelshIneq_of_rank_three_or_four_and_loops M (by omega) hl

/-- Every finite coloopless matroid `M` with at least `M.rank - 1` loops satisfies
`Matroid.MerinoWelshIneq`, except in the counterexample configuration `M.rank = 2` with
`M.loops.ncard = 1`. -/
theorem merinoWelshIneq_of_rank_sub_one_le_loops {α : Type*} (M : Matroid α) [M.Finite]
    [M✶.Loopless] (hl : M.rank - 1 ≤ M.loops.ncard)
    (h2 : ¬ (M.rank = 2 ∧ M.loops.ncard = 1)) : M.MerinoWelshIneq := by
  by_cases hr2 : M.rank = 2
  · exact merinoWelshIneq_of_rank_le_loops M (by omega)
  · exact merinoWelshIneq_of_rank_ne_two_and_loops M hr2 hl

end LoopCriteria

/-! ### 2. Non-Vacuity Witnesses Across Ranks `3`, `4`, and `5` -/

section LoopWitnesses

private lemma unif_self_indep_loop (k : ℕ) (J : Set (Fin k)) : (unif k k).Indep J := by
  rw [unif_indep_iff]
  exact (encard_mono (subset_univ J)).trans_eq
    (by rw [← Set.finite_univ.cast_ncard_eq, ncard_univ, Nat.card_fin])

/-- Positive loop-bound witness at rank `3`: `(unif 3 5).sum (unif 0 2)` is coloopless, has a
loop, has rank `3` and `2 = 3 - 1` loops, and satisfies `MerinoWelshIneq`. -/
theorem sum_unif_three_five_zero_two_loop_witness :
    let M := (unif 3 5).sum (unif 0 2)
    M✶.Loopless ∧ ¬ M.Loopless ∧ M.rank = 3 ∧ M.loops.ncard = 2 ∧ M.MerinoWelshIneq := by
  intro M
  obtain ⟨hdll, hnll, hrk, _, hloops⟩ :=
    sum_unif_zero_witness_props (r := 3) (n := 5) (l := 2) (by omega) (by omega) (by omega)
  have : M✶.Loopless := hdll
  exact ⟨hdll, hnll, hrk, hloops,
    merinoWelshIneq_of_rank_ne_two_and_loops M (by dsimp only [M]; omega)
      (by dsimp only [M]; omega)⟩

/-- Positive loop-bound witness at rank `4`: `(unif 4 7).sum (unif 0 3)` is coloopless, has a
loop, has rank `4` and `3 = 4 - 1` loops, and satisfies `MerinoWelshIneq`. -/
theorem sum_unif_four_seven_zero_three_loop_witness :
    let M := (unif 4 7).sum (unif 0 3)
    M✶.Loopless ∧ ¬ M.Loopless ∧ M.rank = 4 ∧ M.loops.ncard = 3 ∧ M.MerinoWelshIneq := by
  intro M
  obtain ⟨hdll, hnll, hrk, _, hloops⟩ :=
    sum_unif_zero_witness_props (r := 4) (n := 7) (l := 3) (by omega) (by omega) (by omega)
  have : M✶.Loopless := hdll
  exact ⟨hdll, hnll, hrk, hloops,
    merinoWelshIneq_of_rank_ne_two_and_loops M (by dsimp only [M]; omega)
      (by dsimp only [M]; omega)⟩

/-- Positive loop-bound witness at `r = 5`: `(unif 5 6).sum (unif 0 4)` is coloopless, has a loop,
rank `5`, and `4 = 5 - 1` loops, yet violates the rank-plus-one cocircuit bound (`2 < 6`) and
satisfies `MerinoWelshIneq`. -/
theorem sum_unif_five_six_zero_four_loop_witness :
    let M := (unif 5 6).sum (unif 0 4)
    M✶.Loopless ∧ ¬ M.Loopless ∧ M.rank = 5 ∧ M.E.ncard = 10 ∧ M.loops.ncard = 4 ∧
      M.rank - 1 ≤ M.loops.ncard ∧ (∃ K, M.IsCocircuit K ∧ K.ncard < M.rank + 1) ∧
      M.MerinoWelshIneq := by
  intro M
  obtain ⟨hdll, hnll, hrk, hcard, hloops⟩ :=
    sum_unif_zero_witness_props (r := 5) (n := 6) (l := 4) (by omega) (by omega) (by omega)
  have hcoc : ∃ K, M.IsCocircuit K ∧ K.ncard < M.rank + 1 := by
    have hdep : (unif 5 6)✶.Dep {(0 : Fin 6), 1} := by
      rw [dep_iff, unif_dual_eq (by omega), unif_indep_iff]
      refine ⟨?_, subset_univ _⟩
      have h2 : ({(0 : Fin 6), 1} : Set (Fin 6)).encard = 2 := encard_pair (by decide)
      rw [h2]
      decide
    obtain ⟨K', _, hK'⟩ := hdep.exists_isCircuit_subset
    have hK : M.IsCocircuit (Sum.inl '' K') := by
      have hd : M✶ = (unif 5 6)✶.sum (unif 4 4) := by
        change ((unif 5 6).sum (unif 0 4))✶ = (unif 5 6)✶.sum (unif 4 4)
        rw [sum_dual_eq]
        congr 1
        rw [unif_dual_eq (by omega : 0 ≤ 4), Nat.sub_zero]
      change M✶.IsCircuit (Sum.inl '' K')
      rw [hd]
      refine isCircuit_def.mpr ⟨dep_iff.mpr ⟨fun hind ↦ ?_, image_subset_iff.mpr fun a _ ↦ ?_⟩,
        fun I hI hIK ↦ ?_⟩
      · rw [sum_indep_iff, preimage_image_eq _ Sum.inl_injective] at hind
        exact hK'.not_indep hind.1
      · simp
      · have hIsub : I ⊆ Sum.inl '' K' := hIK
        have hpre : Sum.inl ⁻¹' I ⊆ K' := by
          intro a ha
          obtain ⟨b, hbK, hEq⟩ := hIsub ha
          cases Sum.inl.inj hEq
          exact hbK
        have hpre_dep : (unif 5 6)✶.Dep (Sum.inl ⁻¹' I) := by
          refine dep_iff.mpr
            ⟨fun hind ↦ hI.not_indep ((sum_indep_iff _ _).mpr ⟨hind, unif_self_indep_loop 4 _⟩),
              hpre.trans hK'.subset_ground⟩
        have hK'_sub : K' ⊆ Sum.inl ⁻¹' I := hK'.minimal.2 hpre_dep hpre
        rintro _ ⟨a, ha, rfl⟩
        exact hK'_sub ha
    have hc : K'.ncard = 2 := unif_cocircuit_ncard_eq (by omega : 5 ≤ 6) hK'
    refine ⟨Sum.inl '' K', hK, ?_⟩
    dsimp only [M]
    rw [ncard_image_of_injective _ Sum.inl_injective, hc, hrk]
    omega
  exact ⟨hdll, hnll, hrk, hcard, hloops, by dsimp only [M]; omega, hcoc,
    merinoWelshIneq_of_five_le_rank_and_loops M (by dsimp only [M]; omega)
      (by dsimp only [M]; omega)⟩

end LoopWitnesses

end Papers.arxiv_2105_01825
