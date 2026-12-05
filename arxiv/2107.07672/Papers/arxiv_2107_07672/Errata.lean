module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami, Andrii Riazanov,
   "Linear Programming Bounds for Almost-Balanced Binary Codes", arXiv:2107.07672 (v1),
   https://arxiv.org/abs/2107.07672. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07672.AsymptoticLowerBound
public import Papers.arxiv_2107_07672.LargeDistanceLP

/-!
# Formalization Notes Counterexamples and Repaired Statements (`arXiv:2107.07672v1`)

This module formalizes concrete counterexamples on genuine carriers for three boundary/parity
omissions in compiled `main.tex` (`arXiv:2107.07672v1`), together
with the sharp repaired statements proved in `LargeDistanceLP` and `AsymptoticLowerBound`:

1. **Theorem 1 (`\label{thm:B_bounds}`, `main.tex:341–348`)**: omits the upper bound $d \le n / 2$
   from its statement (required by Lemma `\label{lem:optimal}` at `main.tex:489–491` and used in
   Theorem 1's proof at `main.tex:643`). At $(n, d) = (4, 4)$, $n$ and $d$ are even and
   $d \ge (n - \sqrt{n})/2 + 1$, the Gray–Rankin formula evaluates to $0$, yet
   `almostBalancedLPBound 4 4 = 1` (`erratum_thm_B_bounds_counterexample_4_4`).
2. **Proof of Lemma 2 (`\label{lem:optimal}`, `main.tex:492`)**: defines the optimal primal vector
   via $\alpha_0 = 1$, $\alpha_d = \alpha_{n-d} = -\binom{n}{2}/(2 K_2(d))$, and $\alpha_k = 0$
   otherwise, without summing the two coincident contributions when $d = n / 2$. At
   $(n, d) = (4, 2)$, the unsummed assignment gives total mass $\frac{5}{2} \ne 4 = B_{LP}(4, 2)$
   (`erratum_lem_optimal_unsummed_primal_counterexample_4_2`).
3. **Lemma 5 (`\label{lem:bal_Samor}`, `main.tex:692–702`)**: omits the parity assumption that $d$
   is even (inherited from Samorodnitsky's construction). At $(n, d) = (120, 31)$ ($d$ odd,
   $2 \le d$, $2d < n$), the $s = 120$ MacWilliams inequality is strictly violated, so
   `samorodnitskyPrimalVec 120 31` is not primal feasible
   (`erratum_lem_bal_Samor_odd_d_counterexample_120_31`).

## Main declarations

- `erratum_thm_B_bounds_counterexample_4_4`, `erratum_thm_B_bounds_repaired`
- `unsummedLargeDistPrimalVec`, `erratum_lem_optimal_unsummed_primal_counterexample_4_2`,
  `erratum_lem_optimal_repaired`
- `erratum_lem_bal_Samor_odd_d_counterexample_120_31`, `erratum_lem_bal_Samor_repaired`
-/

@[expose] public section

namespace Papers.arxiv_2107_07672

/-! ### 1. Theorem 1: Omitted Upper Bound $d \le n / 2$ -/

section ErratumThmBBounds

/-- **Counterexample to unguarded Theorem 1 (`\label{thm:B_bounds}`, `main.tex:341–348`)**:
at $(n, d) = (4, 4)$, both $n$ and $d$ are even and $\frac{n - \sqrt{n}}{2} + 1 = 2 \le 4 = d$,
the Gray–Rankin formula evaluates to $0$, yet $B_{LP}(4, 4) = 1 \ne 0$. -/
theorem erratum_thm_B_bounds_counterexample_4_4 :
    Even 4 ∧
      (((4 : ℝ) - Real.sqrt 4) / 2 + 1 ≤ (4 : ℝ)) ∧
      almostBalancedLPBound 4 4 = 1 ∧
      almostBalancedLPBound 4 4 ≠
        4 * (4 : ℝ) * ((4 : ℝ) - 4) / ((4 : ℝ) - ((4 : ℝ) - 2 * 4) ^ 2) := by
  have hsqrt : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1_le : (1 : ℝ) ≤ almostBalancedLPBound 4 4 := one_le_almostBalancedLPBound 4 4
  let β : Fin 5 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hβ_feas : IsAlmostBalancedLPDualFeasible 4 4 β := by
    refine isAlmostBalancedLPDualFeasible_iff.mpr ⟨rfl, fun i ↦ ?_, fun u hu1 hu2 ↦ by omega⟩
    dsimp [β]
    split_ifs <;> norm_num
  have hβ_eval : (dualPoly 4 β).eval 0 = 1 := by
    rw [eval_dualPoly_zero, Fin.sum_univ_five]
    norm_num [β]
  have hle_1 : almostBalancedLPBound 4 4 ≤ 1 := by
    rw [← hβ_eval]
    exact almostBalancedLPBound_le_of_dualFeasible hβ_feas
  have hB_eq : almostBalancedLPBound 4 4 = 1 := le_antisymm hle_1 h1_le
  refine ⟨by decide, by norm_num [hsqrt], hB_eq, ?_⟩
  rw [hB_eq]
  norm_num

/-- **Repaired Theorem 1**: adding the hypothesis $2 d \le n$
($d \le n / 2$) restores the exact Gray–Rankin value for $B_{LP}(n, d)$. -/
theorem erratum_thm_B_bounds_repaired {n d : ℕ}
    (hn_even : Even n) (hd_even : Even d)
    (hd_lo : ((n : ℝ) - Real.sqrt n) / 2 + 1 ≤ d) (hd_hi : 2 * d ≤ n) :
    almostBalancedLPBound n d =
      4 * (d : ℝ) * ((n : ℝ) - d) / ((n : ℝ) - ((n : ℝ) - 2 * d) ^ 2) :=
  almostBalancedLPBound_eq_grayRankin hn_even hd_even hd_lo hd_hi

end ErratumThmBBounds

/-! ### 2. Proof of Lemma 2: Coincident $d = n - d$ Assignment -/

section ErratumLemOptimal

/-- The literal unsummed primal assignment written in `main.tex:492` ($\alpha_0 = 1$,
$\alpha_d = \alpha_{n-d} = -\binom{n}{2}/(2 K_2(d))$, and $\alpha_k = 0$ otherwise), which omits
combining the two terms when $d = n / 2$. -/
noncomputable def unsummedLargeDistPrimalVec (n d : ℕ) (i : Fin (n + 1)) : ℝ :=
  if i.1 = 0 then 1
  else if i.1 = d ∨ i.1 = n - d then
    -(n.choose 2 : ℝ) / (2 * (TauCeti.krawtchouk 2 n 2 d : ℝ))
  else 0

/-- **Counterexample to unsummed primal formula in proof of Lemma 2 (`main.tex:492`)**:
at $(n, d) = (4, 2)$ ($d = n / 2$, $\frac{n - \sqrt{n}}{2} + 1 = 2 \le d \le n / 2$),
`unsummedLargeDistPrimalVec 4 2` has total sum $\frac{5}{2} \ne 4 = B_{LP}(4, 2)$. -/
theorem erratum_lem_optimal_unsummed_primal_counterexample_4_2 :
    Even 4 ∧ Even 2 ∧
      (((4 : ℝ) - Real.sqrt 4) / 2 + 1 ≤ (2 : ℝ)) ∧ 2 * 2 ≤ 4 ∧
      ∑ k : Fin 5, unsummedLargeDistPrimalVec 4 2 k = 5 / 2 ∧
      almostBalancedLPBound 4 2 = 4 ∧
      ∑ k : Fin 5, unsummedLargeDistPrimalVec 4 2 k ≠ almostBalancedLPBound 4 2 := by
  have hsqrt : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hK2 : (TauCeti.krawtchouk 2 4 2 2 : ℝ) = -2 := by
    have h := krawtchouk_two_two_eq_neg_half (n := 4) (x := 2) (by omega)
    norm_num at h
    exact h
  have hsum_unsummed : ∑ k : Fin 5, unsummedLargeDistPrimalVec 4 2 k = 5 / 2 := by
    rw [Fin.sum_univ_five]
    norm_num [unsummedLargeDistPrimalVec, hK2, Nat.choose]
  have hB : almostBalancedLPBound 4 2 = 4 := by
    have h := almostBalancedLPBound_eq_grayRankin (n := 4) (d := 2)
      (by decide) (by decide) (by norm_num [hsqrt]) (by omega)
    norm_num at h
    exact h
  refine ⟨by decide, by decide, by norm_num [hsqrt], by omega, hsum_unsummed, hB, ?_⟩
  rw [hsum_unsummed, hB]
  norm_num

/-- **Repaired Lemma 2**: summing the $d$ and $n - d$ weights when
$d = n / 2$ (`largeDistPrimalVec`) yields a primal feasible solution whose sum equals
$B_{LP}(n, d)$. -/
theorem erratum_lem_optimal_repaired {n d : ℕ}
    (hn_even : Even n) (hd_even : Even d)
    (hd_lo : ((n : ℝ) - Real.sqrt n) / 2 + 1 ≤ d) (hd_hi : 2 * d ≤ n) :
    IsAlmostBalancedLPPrimalFeasible n d (largeDistPrimalVec n d) ∧
      ∑ k : Fin (n + 1), largeDistPrimalVec n d k =
        4 * (d : ℝ) * ((n : ℝ) - d) / ((n : ℝ) - ((n : ℝ) - 2 * d) ^ 2) :=
  ⟨isAlmostBalancedLPPrimalFeasible_largeDistPrimalVec hn_even hd_even hd_lo hd_hi,
    (sum_largeDistPrimalVec_eq_grayRankin hd_lo hd_hi).1⟩

end ErratumLemOptimal

/-! ### 3. Lemma 5: Omitted Even-Parity Assumption on $d$ -/

section ErratumLemBalSamor

/-- **Counterexample to unguarded Lemma 5 (`\label{lem:bal_Samor}`, `main.tex:692–702`)**:
at $(n, d) = (120, 31)$, $d = 31$ is odd with $2 \le d$ and $2d = 62 < 120 = n$, yet
`samorodnitskyPrimalVec 120 31` violates the $s = 120$ MacWilliams inequality and is therefore not
primal feasible. -/
theorem erratum_lem_bal_Samor_odd_d_counterexample_120_31 :
    2 ≤ 31 ∧ 2 * 31 < 120 ∧ ¬ Even 31 ∧
      ¬ IsAlmostBalancedLPPrimalFeasible 120 31 (samorodnitskyPrimalVec 120 31) := by
  refine ⟨by omega, by omega, by decide, fun hfeas ↦ ?_⟩
  have hmac := (isAlmostBalancedLPPrimalFeasible_iff.mp hfeas).2.2.2.2 ⟨120, by omega⟩
  have hK120_val : ∀ k : ℕ, k ≤ 120 →
      (TauCeti.krawtchouk 2 120 120 k : ℝ) = (-1 : ℝ) ^ k := by
    intro k hk
    have hsub := krawtchouk_two_sub_left_real (n := 120) (s := 0) (i := k)
      (Nat.zero_le 120) hk
    simp only [Nat.sub_zero] at hsub
    have h0 := congrArg (Int.cast (R := ℝ)) (Krawtchouk.tauCeti_two_zero 120 k)
    push_cast at h0
    rw [hsub, h0, mul_one]
  have hsum_eq :
      ∑ k : Fin 121, samorodnitskyPrimalVec 120 31 k * (TauCeti.krawtchouk 2 120 120 k.1 : ℝ) =
        ∑ k : Fin 121, samorodnitskyPrimalVec 120 31 k * (-1 : ℝ) ^ k.1 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hK120_val k.1 (Nat.lt_succ_iff.mp k.2)]
  rw [hsum_eq, sum_samorodnitskyPrimalVec_mul (n := 120) (d := 31) (by omega) (by omega)
    (fun k ↦ (-1 : ℝ) ^ k)] at hmac
  have halt_tot :
      ∑ k ∈ Finset.range 121, (Nat.choose 120 k : ℝ) * (-1 : ℝ) ^ k = 0 := by
    have h := add_pow (-1 : ℝ) (1 : ℝ) 120
    rw [neg_add_cancel, zero_pow (by omega : 120 ≠ 0)] at h
    have hrew :
        ∑ k ∈ Finset.range 121, (Nat.choose 120 k : ℝ) * (-1 : ℝ) ^ k =
          ∑ k ∈ Finset.range (120 + 1),
            (-1 : ℝ) ^ k * (1 : ℝ) ^ (120 - k) * (Nat.choose 120 k : ℝ) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [one_pow, mul_one, mul_comm]
    rw [hrew, ← h]
  have hIcc : Finset.Icc 31 89 = Finset.Ico 31 90 := by ext k; simp; omega
  have hIoc : Finset.Ioc 89 120 = Finset.Ico 90 121 := by ext k; simp; omega
  have hdecomp :
      ∑ k ∈ Finset.range 121, (Nat.choose 120 k : ℝ) * (-1 : ℝ) ^ k =
        (∑ k ∈ Finset.range 31, (Nat.choose 120 k : ℝ) * (-1 : ℝ) ^ k) +
          (∑ k ∈ Finset.Icc 31 89, (Nat.choose 120 k : ℝ) * (-1 : ℝ) ^ k) +
          (∑ k ∈ Finset.Ioc 89 120, (Nat.choose 120 k : ℝ) * (-1 : ℝ) ^ k) := by
    conv_lhs => rw [Finset.range_eq_Ico]
    rw [hIcc, hIoc]
    rw [← Finset.sum_Ico_consecutive (fun k ↦ (Nat.choose 120 k : ℝ) * (-1 : ℝ) ^ k)
      (by omega : 0 ≤ 31) (by omega : 31 ≤ 121)]
    rw [← Finset.sum_Ico_consecutive (fun k ↦ (Nat.choose 120 k : ℝ) * (-1 : ℝ) ^ k)
      (by omega : 31 ≤ 90) (by omega : 90 ≤ 121)]
    rw [← Finset.range_eq_Ico]
    ring
  have htail_eq :
      ∑ k ∈ Finset.Ioc 89 120, (Nat.choose 120 k : ℝ) * (-1 : ℝ) ^ k =
        ∑ k ∈ Finset.range 31, (Nat.choose 120 k : ℝ) * (-1 : ℝ) ^ k := by
    refine Finset.sum_bij (fun k _ ↦ 120 - k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Ioc] at hk
      exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb heq
      rw [Finset.mem_Ioc] at ha hb
      omega
    · intro m hm
      have hm' : m < 31 := Finset.mem_range.mp hm
      refine ⟨120 - m, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Ioc] at hk
      rw [Nat.choose_symm hk.2]
      have hpar : (-1 : ℝ) ^ (120 - k) = (-1 : ℝ) ^ k := by
        have h120 : (-1 : ℝ) ^ 120 = 1 := by norm_num
        calc
          (-1 : ℝ) ^ (120 - k) = (-1 : ℝ) ^ (120 - k) * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) := by
                have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
                  rw [← pow_add, ← two_mul, pow_mul]; norm_num
                rw [hsq, mul_one]
          _ = ((-1 : ℝ) ^ (120 - k) * (-1 : ℝ) ^ k) * (-1 : ℝ) ^ k := by ring
          _ = (-1 : ℝ) ^ (120 - k + k) * (-1 : ℝ) ^ k := by rw [← pow_add]
          _ = (-1 : ℝ) ^ 120 * (-1 : ℝ) ^ k := by rw [Nat.sub_add_cancel hk.2]
          _ = (-1 : ℝ) ^ k := by rw [h120, one_mul]
      rw [hpar]
  have hmid_eq :
      ∑ k ∈ Finset.Icc 31 89, (Nat.choose 120 k : ℝ) * (-1 : ℝ) ^ k =
        -2 * ∑ k ∈ Finset.range 31, (Nat.choose 120 k : ℝ) * (-1 : ℝ) ^ k := by
    rw [hdecomp, htail_eq] at halt_tot
    linarith
  have halt_prefix_nonneg :
      0 ≤ ∑ k ∈ Finset.range 31, (Nat.choose 120 k : ℝ) * (-1 : ℝ) ^ k := by
    have hsplit0 :
        ∑ k ∈ Finset.range 31, (Nat.choose 120 k : ℝ) * (-1 : ℝ) ^ k =
          (Nat.choose 120 0 : ℝ) * (-1 : ℝ) ^ 0 +
            ∑ k ∈ Finset.range 30, (Nat.choose 120 (k + 1) : ℝ) * (-1 : ℝ) ^ (k + 1) := by
      rw [Finset.sum_range_succ' (fun k ↦ (Nat.choose 120 k : ℝ) * (-1 : ℝ) ^ k) 30, add_comm]
    rw [hsplit0]
    have hpairs :
        ∑ k ∈ Finset.range 30, (Nat.choose 120 (k + 1) : ℝ) * (-1 : ℝ) ^ (k + 1) =
          ∑ j ∈ Finset.range 15,
            ((Nat.choose 120 (2 * j + 1) : ℝ) * (-1 : ℝ) ^ (2 * j + 1) +
              (Nat.choose 120 (2 * j + 2) : ℝ) * (-1 : ℝ) ^ (2 * j + 2)) := by
      have hpairs_ind : ∀ m : ℕ,
          ∑ k ∈ Finset.range (2 * m), (Nat.choose 120 (k + 1) : ℝ) * (-1 : ℝ) ^ (k + 1) =
            ∑ j ∈ Finset.range m,
              ((Nat.choose 120 (2 * j + 1) : ℝ) * (-1 : ℝ) ^ (2 * j + 1) +
                (Nat.choose 120 (2 * j + 2) : ℝ) * (-1 : ℝ) ^ (2 * j + 2)) := by
        intro m
        induction m with
        | zero => simp only [Nat.mul_zero, Finset.range_zero, Finset.sum_empty]
        | succ m ihm =>
          rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ihm]
          ring
      exact hpairs_ind 15
    rw [hpairs]
    have hsum_pairs_nn :
        0 ≤ ∑ j ∈ Finset.range 15,
          ((Nat.choose 120 (2 * j + 1) : ℝ) * (-1 : ℝ) ^ (2 * j + 1) +
            (Nat.choose 120 (2 * j + 2) : ℝ) * (-1 : ℝ) ^ (2 * j + 2)) := by
      refine Finset.sum_nonneg fun j hj ↦ ?_
      have hj15 : j < 15 := Finset.mem_range.mp hj
      have hch_le : (Nat.choose 120 (2 * j + 1) : ℝ) ≤ (Nat.choose 120 (2 * j + 2) : ℝ) := by
        exact_mod_cast choose_le_choose_of_le_half (n := 120) (by omega) (by omega)
      have hp1 : (-1 : ℝ) ^ (2 * j + 1) = -1 := by
        rw [pow_add, pow_mul]; norm_num
      have hp2 : (-1 : ℝ) ^ (2 * j + 2) = 1 := by
        rw [pow_add, pow_mul]; norm_num
      rw [hp1, hp2]
      linarith
    have h0 : (Nat.choose 120 0 : ℝ) * (-1 : ℝ) ^ 0 = 1 := by norm_num
    linarith
  have hx_ge7 : 7 ≤ ⌊krawtchoukSmallestRoot 120 31⌋₊ := by
    have hmrrw := krawtchoukSmallestRoot_ge_mrrw_lower (n := 120) (d := 31) (by omega) (by omega)
    have hsqrt_lt :
        Real.sqrt (((31 - 1 : ℕ) : ℝ) * ((120 - 31 + 2 : ℕ) : ℝ)) < 53 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 53)]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    exact Nat.le_floor (by norm_num at hmrrw hsqrt_lt ⊢; linarith)
  have hx_le60 : ⌊krawtchoukSmallestRoot 120 31⌋₊ ≤ 60 := by
    have hlt_half := krawtchoukSmallestRoot_lt_half (n := 120) (d := 31) (by omega) (by omega)
    have hlt61 : ⌊krawtchoukSmallestRoot 120 31⌋₊ < 61 := by
      rw [Nat.floor_lt (krawtchoukSmallestRoot_pos (by omega) (by omega)).le]
      norm_num at hlt_half ⊢
      linarith
    omega
  have hch7_le :
      (Nat.choose 120 7 : ℝ) ≤ (Nat.choose 120 ⌊krawtchoukSmallestRoot 120 31⌋₊ : ℝ) := by
    exact_mod_cast choose_le_choose_of_le_half hx_ge7 hx_le60
  have heps_large : 1 < 2 * samorodnitskyEps 120 31 * (31 * (Nat.choose 120 31 : ℝ)) := by
    rw [samorodnitskyEps_def]
    have hnum_ge :
        (Nat.choose 120 7 : ℝ) / ((2 : ℝ) ^ 120 * (Nat.choose 120 31 : ℝ)) ≤
          (Nat.choose 120 ⌊krawtchoukSmallestRoot 120 31⌋₊ : ℝ) /
            ((2 : ℝ) ^ 120 * (Nat.choose 120 31 : ℝ)) := by
      gcongr
    have hsqrt_ge :
        Real.sqrt ((Nat.choose 120 7 : ℝ) / ((2 : ℝ) ^ 120 * (Nat.choose 120 31 : ℝ))) ≤
          Real.sqrt ((Nat.choose 120 ⌊krawtchoukSmallestRoot 120 31⌋₊ : ℝ) /
            ((2 : ℝ) ^ 120 * (Nat.choose 120 31 : ℝ))) :=
      Real.sqrt_le_sqrt hnum_ge
    have hprod_ge :
        2 * ((1 / (4 * (120 : ℝ))) *
            Real.sqrt ((Nat.choose 120 7 : ℝ) / ((2 : ℝ) ^ 120 * (Nat.choose 120 31 : ℝ)))) *
          (31 * (Nat.choose 120 31 : ℝ)) ≤
        2 * ((1 / (4 * (120 : ℝ))) *
            Real.sqrt ((Nat.choose 120 ⌊krawtchoukSmallestRoot 120 31⌋₊ : ℝ) /
              ((2 : ℝ) ^ 120 * (Nat.choose 120 31 : ℝ)))) *
          (31 * (Nat.choose 120 31 : ℝ)) := by
      gcongr
    have hstrict :
        1 < 2 * ((1 / (4 * (120 : ℝ))) *
            Real.sqrt ((Nat.choose 120 7 : ℝ) / ((2 : ℝ) ^ 120 * (Nat.choose 120 31 : ℝ)))) *
          (31 * (Nat.choose 120 31 : ℝ)) := by
      have hch7_nat : Nat.choose 120 7 = 59487568920 := by
        have hdf : Nat.factorial 7 * Nat.choose 120 7 = Nat.descFactorial 120 7 :=
          (Nat.descFactorial_eq_factorial_mul_choose 120 7).symm
        have hdf_val : Nat.descFactorial 120 7 = Nat.factorial 7 * 59487568920 := by decide
        have h7pos : 0 < Nat.factorial 7 := Nat.factorial_pos 7
        exact Nat.mul_left_cancel h7pos (hdf.trans hdf_val)
      have hch7 : (Nat.choose 120 7 : ℝ) = 59487568920 := by exact_mod_cast hch7_nat
      have hch31_pos : (0 : ℝ) < (Nat.choose 120 31 : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hch31_big : 2 ^ 94 ≤ Nat.choose 120 31 := by
        have hdf : Nat.factorial 31 * Nat.choose 120 31 = Nat.descFactorial 120 31 :=
          (Nat.descFactorial_eq_factorial_mul_choose 120 31).symm
        have hstep_df : ∀ a b c : ℕ,
            Nat.descFactorial a (b + c) =
              Nat.descFactorial a b * Nat.descFactorial (a - b) c := by
          intro a b c
          induction c with
          | zero => simp [Nat.descFactorial_zero]
          | succ c ih =>
            rw [← Nat.add_assoc, Nat.descFactorial_succ, Nat.descFactorial_succ, ih,
              Nat.sub_add_eq a b c]
            ring
        have hdf31 :
            Nat.descFactorial 120 31 =
              Nat.descFactorial 120 8 * Nat.descFactorial 112 8 *
                Nat.descFactorial 104 8 * Nat.descFactorial 96 7 := by
          have h1 := hstep_df 120 8 23
          have h2 := hstep_df 112 8 15
          have h3 := hstep_df 104 8 7
          rw [h1, h2, h3]
          ring
        have hfac31 :
            Nat.factorial 31 =
              31 * 30 * 29 * 28 * 27 * 26 * 25 * 24 * 23 * 22 * 21 * 20 * 19 * 18 * 17 * 16 *
                15 * 14 * 13 * 12 * 11 * 10 * 9 * 8 * 7 * 6 * 5 * 4 * 3 * 2 := by
          decide
        have ha1 : Nat.descFactorial 120 8 = 120 * 119 * 118 * 117 * 116 * 115 * 114 * 113 := by
          decide
        have ha2 : Nat.descFactorial 112 8 = 112 * 111 * 110 * 109 * 108 * 107 * 106 * 105 := by
          decide
        have ha3 : Nat.descFactorial 104 8 = 104 * 103 * 102 * 101 * 100 * 99 * 98 * 97 := by
          decide
        have ha4 : Nat.descFactorial 96 7 = 96 * 95 * 94 * 93 * 92 * 91 * 90 := by
          decide
        have hdf_ge : Nat.factorial 31 * 2 ^ 94 ≤ Nat.descFactorial 120 31 := by
          rw [hdf31, hfac31, ha1, ha2, ha3, ha4]
          have hq :
              (31 * 30 * 29 * 28 * 27 * 26 * 25 * 24 * 23 * 22 * 21 * 20 * 19 * 18 * 17 * 16 *
                15 * 14 * 13 * 12 * 11 * 10 * 9 * 8 * 7 * 6 * 5 * 4 * 3 * 2) * (2 ^ 94) ≤
              (120 * 119 * 118 * 117 * 116 * 115 * 114 * 113) *
                (112 * 111 * 110 * 109 * 108 * 107 * 106 * 105) *
                (104 * 103 * 102 * 101 * 100 * 99 * 98 * 97) *
                (96 * 95 * 94 * 93 * 92 * 91 * 90) := by
            norm_num
          exact hq
        have h31pos : 0 < Nat.factorial 31 := Nat.factorial_pos 31
        exact Nat.le_of_mul_le_mul_left (hdf_ge.trans hdf.symm.le) h31pos
      rw [hch7]
      have hsq :
          (240 : ℝ) ^ 2 * (2 : ℝ) ^ 120 <
            (31 : ℝ) ^ 2 * 59487568920 * (Nat.choose 120 31 : ℝ) := by
        have h2p26 : 240 ^ 2 * 2 ^ 26 < 31 ^ 2 * 59487568920 := by norm_num
        have hnat_bound : 240 ^ 2 * 2 ^ 120 < 31 ^ 2 * 59487568920 * (2 ^ 94) := by
          calc
            240 ^ 2 * 2 ^ 120 = (240 ^ 2 * 2 ^ 26) * 2 ^ 94 := by ring
            _ < (31 ^ 2 * 59487568920) * 2 ^ 94 :=
              Nat.mul_lt_mul_of_pos_right h2p26 (by positivity)
        have hnat_bound_r :
            (240 : ℝ) ^ 2 * (2 : ℝ) ^ 120 < (31 : ℝ) ^ 2 * 59487568920 * (2 : ℝ) ^ 94 := by
          have h : ((240 ^ 2 * 2 ^ 120 : ℕ) : ℝ) < ((31 ^ 2 * 59487568920 * 2 ^ 94 : ℕ) : ℝ) :=
            Nat.cast_lt.mpr hnat_bound
          simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
        have hch31_r : (2 : ℝ) ^ 94 ≤ (Nat.choose 120 31 : ℝ) := by
          have h : ((2 ^ 94 : ℕ) : ℝ) ≤ (Nat.choose 120 31 : ℝ) := Nat.cast_le.mpr hch31_big
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
        have hcoeff_nn : (0 : ℝ) ≤ (31 : ℝ) ^ 2 * 59487568920 := by positivity
        calc
          (240 : ℝ) ^ 2 * (2 : ℝ) ^ 120 < (31 : ℝ) ^ 2 * 59487568920 * (2 : ℝ) ^ 94 :=
            hnat_bound_r
          _ ≤ (31 : ℝ) ^ 2 * 59487568920 * (Nat.choose 120 31 : ℝ) :=
            mul_le_mul_of_nonneg_left hch31_r hcoeff_nn
      have hlt_sqrt :
          (240 : ℝ) / (31 * (Nat.choose 120 31 : ℝ)) <
            Real.sqrt (59487568920 / ((2 : ℝ) ^ 120 * (Nat.choose 120 31 : ℝ))) := by
        rw [Real.lt_sqrt (by positivity), div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
        have h1 :
            (240 : ℝ) ^ 2 * ((2 : ℝ) ^ 120 * (Nat.choose 120 31 : ℝ)) =
              ((240 : ℝ) ^ 2 * (2 : ℝ) ^ 120) * (Nat.choose 120 31 : ℝ) := by ring
        have h2 :
            59487568920 * (31 * (Nat.choose 120 31 : ℝ)) ^ 2 =
              ((31 : ℝ) ^ 2 * 59487568920 * (Nat.choose 120 31 : ℝ)) *
                (Nat.choose 120 31 : ℝ) := by ring
        rw [h1, h2]
        exact mul_lt_mul_of_pos_right hsq hch31_pos
      have hmul := mul_lt_mul_of_pos_right hlt_sqrt
        (show (0 : ℝ) < (31 * (Nat.choose 120 31 : ℝ)) / 240 by positivity)
      have h1 :
          ((240 : ℝ) / (31 * (Nat.choose 120 31 : ℝ))) *
            ((31 * (Nat.choose 120 31 : ℝ)) / 240) = 1 := by
        field_simp [hch31_pos.ne']
      linarith
    have hprod_ge' :
        2 * ((1 / (4 * (120 : ℝ))) *
            Real.sqrt ((Nat.choose 120 7 : ℝ) / ((2 : ℝ) ^ 120 * (Nat.choose 120 31 : ℝ)))) *
          (31 * (Nat.choose 120 31 : ℝ)) ≤
        2 * ((1 / (4 * ((120 : ℕ) : ℝ))) *
            Real.sqrt ((Nat.choose 120 ⌊krawtchoukSmallestRoot 120 31⌋₊ : ℝ) /
              ((2 : ℝ) ^ 120 * (Nat.choose 120 31 : ℝ)))) *
          (31 * (Nat.choose 120 31 : ℝ)) := by
      simpa only [Nat.cast_ofNat] using hprod_ge
    linarith
  have hf0 : (-1 : ℝ) ^ 0 = 1 := by norm_num
  have hf31 : (-1 : ℝ) ^ 31 = -1 := by norm_num
  have hf89 : (-1 : ℝ) ^ 89 = -1 := by norm_num
  rw [hf0, hf31, hf89, hmid_eq] at hmac
  have heps_nn : 0 ≤ samorodnitskyEps 120 31 := samorodnitskyEps_nonneg 120 31
  have h1 :
      0 ≤ samorodnitskyEps 120 31 *
        ∑ k ∈ Finset.range 31, (Nat.choose 120 k : ℝ) * (-1 : ℝ) ^ k :=
    mul_nonneg heps_nn halt_prefix_nonneg
  have hcast31 : ((31 : ℕ) : ℝ) = (31 : ℝ) := by norm_num
  rw [hcast31] at hmac
  have hmac_rew :
      (1 : ℝ) +
          samorodnitskyEps 120 31 *
            (-2 * ∑ k ∈ Finset.range 31, (Nat.choose 120 k : ℝ) * (-1 : ℝ) ^ k) +
          samorodnitskyEps 120 31 * 31 * (Nat.choose 120 31 : ℝ) * (-1 + -1) =
        1 - 2 * (samorodnitskyEps 120 31 *
            ∑ k ∈ Finset.range 31, (Nat.choose 120 k : ℝ) * (-1 : ℝ) ^ k) -
          2 * samorodnitskyEps 120 31 * (31 * (Nat.choose 120 31 : ℝ)) := by ring
  rw [hmac_rew] at hmac
  linarith

/-- **Repaired Lemma 5**: assuming $d$ is even with $2 \le d$ and
$2 d < n$, `samorodnitskyPrimalVec n d` is feasible for the almost-balanced Delsarte primal
linear program `(\mathcal{BP})`. -/
theorem erratum_lem_bal_Samor_repaired {n d : ℕ}
    (hd_even : Even d) (hd2 : 2 ≤ d) (hdn : 2 * d < n) :
    IsAlmostBalancedLPPrimalFeasible n d (samorodnitskyPrimalVec n d) :=
  isAlmostBalancedLPPrimalFeasible_samorodnitskyPrimalVec hd_even hd2 hdn

end ErratumLemBalSamor

end Papers.arxiv_2107_07672
