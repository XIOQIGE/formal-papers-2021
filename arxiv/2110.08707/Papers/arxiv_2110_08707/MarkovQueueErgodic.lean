module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Marzban, Ahmed El Shafie, Naofal
   Al-Dhahir, "Novel Secret-Key-Assisted Schemes for Secure MISOME-OFDM Systems",
   arXiv:2110.08707 (v1), https://arxiv.org/abs/2110.08707. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_08707.MarkovQueue
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

/-!
# Ergodicity, Pointwise Convergence, `f = 1` Bridge, and Edge Balance for Secret-Key Queue

This module extends `Papers.arxiv_2110_08707.MarkovQueue` with the full ergodicity and
pointwise convergence theory for the secret-key buffer Markov chain in `arXiv:2110.08707v1`
(*Novel Secret-Key-Assisted Schemes for Secure MISOME-OFDM Systems* by M. Marzban, A. El Shafie,
and N. Al-Dhahir):

## Main declarations

* `isIrreducible_queueTransitionMatrix`, `isUnichain_queueTransitionMatrix`,
  `queueTransitionMatrix_aperiodic_on_closedClass`, `queueTransitionMatrix_tendsto_pow`:
  irreducibility (`Matrix.IsIrreducible`), unichainness (`Matrix.IsUnichain`), aperiodicity
  on the unique closed class (from self-loop $P_{0,0} = 1 - \lambda > 0$), and pointwise matrix /
  total-variation / vector convergence $\mathbf{P}_T^n \to \mathbf{\Pi}$ and
  $\mathbf{\Pi}^{(0)} \mathbf{P}_T^n \to \mathbf{\Pi}$ for the exact finite-buffer chain
  (Appendix B, Eq. (44)).
* `approxQueueTransitionMatrix_tendsto_pow`: pointwise matrix and initial-distribution
  convergence for the approximated $f = 1$ Markov chain on `Fin (K + 1)` (Appendix B Eq. (44),
  Appendix C Eq. (49)).
* `approxQueueStationaryExtended`, `queueTransitionMatrix_f_one_eq_approx`,
  `isUnichain_queueTransitionMatrix_f_one`, `approxQueueStationaryExtended_unique`: exact $f = 1$
  embedding into the $(Q_{\max} + 1)$-state buffer chain, uniqueness of its stationary
  distribution via unichainness, and vanishing tail probabilities
  $\Pr\{Q_{\mathrm{key}}(t) = \nu\} = 0$ for all $\nu > K$ (Section IV Eq. (26), Appendix C).
* `queueBalance_k1_mid`, `queueBalance_k1_top`, `queueBalance_top_eq_K`: exact stationary
  balance equations in the boundary regimes $K = 1$ and $K = Q_{\max}$, complementing
  `queueBalance_top` ($2 \le K < Q_{\max}$) in Eq. (41).

## Source correspondence

* `main.tex`: Section IV (Eq. (26)), Appendix B (Eq. (44),
  Eq. (41) boundary regimes), and Appendix C (Eqs. (45)--(49)).
-/

@[expose] public section

noncomputable section

open Filter Matrix ProbabilityTheory
open scoped BigOperators Topology

namespace Papers.arxiv_2110_08707

private lemma pow_entry_nonneg {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hStoch : ProbabilityTheory.IsStochasticMatrix P) (m : ℕ) (a b : Fin n) :
    0 ≤ (P ^ m) a b := by
  induction m generalizing a b with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (ih a k) (hStoch.nonneg k b)

private lemma pow_entry_mul_pos {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hStoch : ProbabilityTheory.IsStochasticMatrix P) {m₁ m₂ : ℕ} {a b c : Fin n}
    (h1 : 0 < (P ^ m₁) a b) (h2 : 0 < (P ^ m₂) b c) :
    0 < (P ^ (m₁ + m₂)) a c := by
  rw [pow_add, Matrix.mul_apply]
  refine lt_of_lt_of_le (mul_pos h1 h2) (Finset.single_le_sum (f := fun k ↦
    (P ^ m₁) a k * (P ^ m₂) k c)
    (fun k _ ↦ mul_nonneg (pow_entry_nonneg hStoch m₁ a k) (pow_entry_nonneg hStoch m₂ k c))
    (Finset.mem_univ b))

private lemma pow_self_pos_of_zero_loop {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hStoch : ProbabilityTheory.IsStochasticMatrix P) (z : Fin n) (hzz : 0 < P z z)
    (x : Fin n) {m₁ m₂ : ℕ} (hx0 : 0 < (P ^ m₁) x z) (h0x : 0 < (P ^ m₂) z x) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 0 < (P ^ k) x x := by
  have hloop : ∀ d : ℕ, 0 < (P ^ d) z z := by
    intro d
    induction d with
    | zero => rw [pow_zero, Matrix.one_apply_eq]; exact zero_lt_one
    | succ d ih =>
      have h1 : 0 < (P ^ 1) z z := by simpa using hzz
      simpa [Nat.add_comm] using pow_entry_mul_pos hStoch ih h1
  refine ⟨m₁ + m₂, fun k hk ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hxd : 0 < (P ^ (m₁ + d)) x z := pow_entry_mul_pos hStoch hx0 (hloop d)
  have hxx : 0 < (P ^ (m₁ + d + m₂)) x x := pow_entry_mul_pos hStoch hxd h0x
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hxx

/-! ### Part A: Exact finite-buffer irreducibility, unichainness, aperiodicity & convergence -/

private lemma qtm_zero_loop_pos {Qmax K : ℕ} (hK : 1 ≤ K) (hKQ : K ≤ Qmax)
    {lam f : ℝ} (hlam1 : lam < 1) :
    0 < queueTransitionMatrix Qmax K lam f 0 0 := by
  rw [queueTransitionMatrix_apply]
  have h0K : ((0 : Fin (Qmax + 1)) : ℕ) < K := by simp; omega
  have h0Q : ((0 : Fin (Qmax + 1)) : ℕ) + 1 ≤ Qmax := by simp; omega
  have hn1 : ((0 : Fin (Qmax + 1)) : ℕ) ≠ ((0 : Fin (Qmax + 1)) : ℕ) + 1 := by simp
  rw [ite_eq_left h0K, ite_eq_left h0Q, ite_eq_right hn1, ite_eq_left rfl, zero_add]
  exact sub_pos.mpr hlam1

private lemma qtm_step_up_pos {Qmax K : ℕ} (hK : 1 ≤ K)
    {lam f : ℝ} (hlam0 : 0 < lam) (hf1 : f < 1)
    {a : ℕ} (ha : a < Qmax) :
    0 < queueTransitionMatrix Qmax K lam f ⟨a, Nat.lt_succ_of_le ha.le⟩
      ⟨a + 1, Nat.succ_lt_succ ha⟩ := by
  rw [queueTransitionMatrix_apply]
  by_cases haK : a < K
  · have ha1 : a + 1 ≤ Qmax := ha
    have hne : a + 1 ≠ a := by omega
    rw [ite_eq_left haK, ite_eq_left ha1, ite_eq_left rfl, ite_eq_right hne, add_zero]
    exact hlam0
  · have hKa : K ≤ a := not_lt.mp haK
    have hn1 : a + 1 ≠ a - K := by omega
    have hn2 : a + 1 ≠ a - K + 1 := by omega
    have hn3 : a + 1 ≠ a := by omega
    rw [ite_eq_right haK, ite_eq_left ha, ite_eq_right hn1, ite_eq_right hn2,
      ite_eq_right hn3, ite_eq_left rfl, zero_add, zero_add, zero_add]
    exact mul_pos hlam0 (sub_pos.mpr hf1)

private lemma qtm_pow_reach_up_diff {Qmax K : ℕ} (hK : 1 ≤ K) (hKQ : K ≤ Qmax)
    {lam f : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hf0 : 0 < f) (hf1 : f < 1)
    (d : ℕ) : ∀ a : ℕ, ∀ had : a + d ≤ Qmax,
    0 < (queueTransitionMatrix Qmax K lam f ^ d)
      ⟨a, Nat.lt_succ_of_le (by omega)⟩ ⟨a + d, Nat.lt_succ_of_le had⟩ := by
  have hStoch := isStochasticMatrix_queueTransitionMatrix hK hKQ hlam0.le hlam1.le hf0.le hf1.le
  induction d with
  | zero =>
    intro a had
    simp only [Nat.add_zero, pow_zero, Matrix.one_apply_eq]
    exact zero_lt_one
  | succ d ih =>
    intro a had
    have haQ : a < Qmax := by omega
    have hstep1 : 0 < (queueTransitionMatrix Qmax K lam f ^ 1)
        ⟨a, Nat.lt_succ_of_le (by omega)⟩ ⟨a + 1, Nat.lt_succ_of_le (by omega)⟩ := by
      simpa using qtm_step_up_pos hK hlam0 hf1 haQ
    have ih' := ih (a + 1) (by omega)
    have hmul := pow_entry_mul_pos hStoch hstep1 ih'
    have hpow : 1 + d = d + 1 := Nat.add_comm 1 d
    have hfin : (⟨a + 1 + d, Nat.lt_succ_of_le (by omega)⟩ : Fin (Qmax + 1)) =
        ⟨a + (d + 1), Nat.lt_succ_of_le had⟩ := Fin.ext (by dsimp; omega)
    rwa [hpow, hfin] at hmul

private lemma qtm_pow_reach_up {Qmax K : ℕ} (hK : 1 ≤ K) (hKQ : K ≤ Qmax)
    {lam f : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hf0 : 0 < f) (hf1 : f < 1)
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ Qmax) :
    ∃ m : ℕ, 0 < (queueTransitionMatrix Qmax K lam f ^ m)
      ⟨a, Nat.lt_succ_of_le (le_trans hab hb)⟩ ⟨b, Nat.lt_succ_of_le hb⟩ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  exact ⟨d, qtm_pow_reach_up_diff hK hKQ hlam0 hlam1 hf0 hf1 d a hb⟩

private lemma qtm_jump_down_K_pos {Qmax K : ℕ} (hK : 1 ≤ K)
    {lam f : ℝ} (hlam1 : lam < 1) (hf0 : 0 < f)
    {a : ℕ} (haK : K ≤ a) (haQ : a ≤ Qmax) :
    0 < queueTransitionMatrix Qmax K lam f ⟨a, Nat.lt_succ_of_le haQ⟩
      ⟨a - K, Nat.lt_succ_of_le (le_trans (Nat.sub_le a K) haQ)⟩ := by
  rw [queueTransitionMatrix_apply]
  have hnK : ¬ a < K := not_lt.mpr haK
  have h1lamf : 0 < (1 - lam) * f := mul_pos (sub_pos.mpr hlam1) hf0
  by_cases ha_lt : a < Qmax
  · have hn1 : a - K ≠ a - K + 1 := by omega
    have hn2 : a - K ≠ a := by omega
    have hn3 : a - K ≠ a + 1 := by omega
    rw [ite_eq_right hnK, ite_eq_left ha_lt, ite_eq_left rfl, ite_eq_right hn1,
      ite_eq_right hn2, ite_eq_right hn3, add_zero, add_zero, add_zero]
    exact h1lamf
  · have ha_eq : a = Qmax := le_antisymm haQ (not_lt.mp ha_lt)
    have he1 : a - K = Qmax - K := by rw [ha_eq]
    have hn1 : a - K ≠ Qmax - K + 1 := by omega
    have hn2 : a - K ≠ Qmax := by omega
    rw [ite_eq_right hnK, ite_eq_right ha_lt, ite_eq_left he1, ite_eq_right hn1,
      ite_eq_right hn2, add_zero, add_zero]
    exact h1lamf

private lemma qtm_reach_zero_nat {Qmax K : ℕ} (hK : 1 ≤ K) (hKQ : K ≤ Qmax)
    {lam f : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hf0 : 0 < f) (hf1 : f < 1) :
    ∀ a : ℕ, ∀ ha : a ≤ Qmax, ∃ m : ℕ, 0 < (queueTransitionMatrix Qmax K lam f ^ m)
      ⟨a, Nat.lt_succ_of_le ha⟩ 0 := by
  have hStoch := isStochasticMatrix_queueTransitionMatrix hK hKQ hlam0.le hlam1.le hf0.le hf1.le
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro ha
    by_cases haK : a < K
    · obtain ⟨m₁, hm₁⟩ := qtm_pow_reach_up hK hKQ hlam0 hlam1 hf0 hf1 a K haK.le hKQ
      have hjump : 0 < (queueTransitionMatrix Qmax K lam f ^ 1)
          ⟨K, Nat.lt_succ_of_le hKQ⟩ 0 := by
        simpa [Nat.sub_self] using qtm_jump_down_K_pos hK hlam1 hf0 le_rfl hKQ
      exact ⟨m₁ + 1, pow_entry_mul_pos hStoch hm₁ hjump⟩
    · have hKa : K ≤ a := not_lt.mp haK
      have hlt : a - K < a := Nat.sub_lt (lt_of_lt_of_le hK hKa) hK
      obtain ⟨m₂, hm₂⟩ := ih (a - K) hlt (le_trans (Nat.sub_le a K) ha)
      have hjump : 0 < (queueTransitionMatrix Qmax K lam f ^ 1)
          ⟨a, Nat.lt_succ_of_le ha⟩ ⟨a - K, Nat.lt_succ_of_le (le_trans (Nat.sub_le a K) ha)⟩ := by
        simpa using qtm_jump_down_K_pos hK hlam1 hf0 hKa ha
      exact ⟨1 + m₂, pow_entry_mul_pos hStoch hjump hm₂⟩

/-- For $1 \le K \le Q_{\max}$ and $0 < \lambda, f < 1$, the exact secret-key buffer transition
matrix `queueTransitionMatrix Qmax K lam f` is irreducible (`Matrix.IsIrreducible`) (Appendix B,
Eq. (44)). -/
theorem isIrreducible_queueTransitionMatrix {Qmax K : ℕ} (hK : 1 ≤ K) (hKQ : K ≤ Qmax)
    {lam f : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hf0 : 0 < f) (hf1 : f < 1) :
    (queueTransitionMatrix Qmax K lam f).IsIrreducible := by
  have hStoch := isStochasticMatrix_queueTransitionMatrix hK hKQ hlam0.le hlam1.le hf0.le hf1.le
  rw [Matrix.isIrreducible_iff_exists_pow_pos hStoch.nonneg]
  intro i j
  obtain ⟨m₁, hm₁⟩ :=
    qtm_reach_zero_nat hK hKQ hlam0 hlam1 hf0 hf1 i.val (Nat.lt_succ_iff.mp i.isLt)
  obtain ⟨m₂, hm₂⟩ := qtm_pow_reach_up hK hKQ hlam0 hlam1 hf0 hf1 0 j.val
    (Nat.zero_le _) (Nat.lt_succ_iff.mp j.isLt)
  have h0loop : 0 < (queueTransitionMatrix Qmax K lam f ^ 1) 0 0 := by
    simpa using qtm_zero_loop_pos hK hKQ hlam1
  have hm₁' : 0 < (queueTransitionMatrix Qmax K lam f ^ (m₁ + 1)) i 0 :=
    pow_entry_mul_pos hStoch hm₁ h0loop
  exact ⟨m₁ + 1 + m₂, by omega, pow_entry_mul_pos hStoch hm₁' hm₂⟩

/-- For $1 \le K \le Q_{\max}$ and $0 < \lambda, f < 1$, `queueTransitionMatrix Qmax K lam f` is
unichain (`Matrix.IsUnichain`) (Appendix B, Eq. (44)). -/
theorem isUnichain_queueTransitionMatrix {Qmax K : ℕ} (hK : 1 ≤ K) (hKQ : K ≤ Qmax)
    {lam f : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hf0 : 0 < f) (hf1 : f < 1) :
    (queueTransitionMatrix Qmax K lam f).IsUnichain :=
  (isIrreducible_queueTransitionMatrix hK hKQ hlam0 hlam1 hf0 hf1).isUnichain
    (isStochasticMatrix_queueTransitionMatrix hK hKQ hlam0.le hlam1.le hf0.le hf1.le)

/-- For $1 \le K \le Q_{\max}$ and $0 < \lambda, f < 1$, every state in the unique closed
communicating class of `queueTransitionMatrix Qmax K lam f` has strictly positive return
probabilities for all sufficiently large step counts (aperiodicity on the closed class,
Appendix B, Eq. (44)). -/
theorem queueTransitionMatrix_aperiodic_on_closedClass {Qmax K : ℕ} (hK : 1 ≤ K) (hKQ : K ≤ Qmax)
    {lam f : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hf0 : 0 < f) (hf1 : f < 1) :
    let P := queueTransitionMatrix Qmax K lam f
    let hU := isUnichain_queueTransitionMatrix hK hKQ hlam0 hlam1 hf0 hf1
    ∀ x ∈ hU.uniqueClosedClass, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 0 < (P ^ k) x x := by
  intro P hU x _
  have hStoch := isStochasticMatrix_queueTransitionMatrix hK hKQ hlam0.le hlam1.le hf0.le hf1.le
  obtain ⟨m₁, hm₁⟩ :=
    qtm_reach_zero_nat hK hKQ hlam0 hlam1 hf0 hf1 x.val (Nat.lt_succ_iff.mp x.isLt)
  obtain ⟨m₂, hm₂⟩ := qtm_pow_reach_up hK hKQ hlam0 hlam1 hf0 hf1 0 x.val
    (Nat.zero_le _) (Nat.lt_succ_iff.mp x.isLt)
  exact pow_self_pos_of_zero_loop hStoch 0 (qtm_zero_loop_pos hK hKQ hlam1) x hm₁ hm₂

/-- **Pointwise and total-variation ergodic convergence of the exact finite-buffer chain
(Appendix B, Eq. (44)).** For $1 \le K \le Q_{\max}$ and $0 < \lambda, f < 1$:
1. $\mathbf{P}_T^n \to \mathbf{\Pi}$ entrywise as $n \to \infty$;
2. for every initial distribution $\mathbf{\Pi}^{(0)}$ (`IsProbDist`),
   $\mathrm{d}_{\mathrm{TV}}(\mathbf{\Pi}^{(0)} \mathbf{P}_T^n, \mathbf{\Pi}) \to 0$;
3. for every initial distribution $\mathbf{\Pi}^{(0)}$,
   $\mathbf{\Pi}^{(0)} \mathbf{P}_T^n \to \mathbf{\Pi}$. -/
theorem queueTransitionMatrix_tendsto_pow {Qmax K : ℕ} (hK : 1 ≤ K) (hKQ : K ≤ Qmax)
    {lam f : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hf0 : 0 < f) (hf1 : f < 1) :
    let P := queueTransitionMatrix Qmax K lam f
    let hU := isUnichain_queueTransitionMatrix hK hKQ hlam0 hlam1 hf0 hf1
    Tendsto (fun n : ℕ ↦ P ^ n) atTop (𝓝 hU.stationaryMatrix) ∧
    (∀ μ : Fin (Qmax + 1) → ℝ, ProbabilityTheory.IsProbDist μ →
      Tendsto (fun n : ℕ ↦ ProbabilityTheory.tvDistVec (μ ᵥ* (P ^ n)) hU.stationary)
        atTop (𝓝 0)) ∧
    (∀ μ : Fin (Qmax + 1) → ℝ, ProbabilityTheory.IsProbDist μ →
      Tendsto (fun n : ℕ ↦ μ ᵥ* (P ^ n)) atTop (𝓝 hU.stationary)) := by
  intro P hU
  have hAp := queueTransitionMatrix_aperiodic_on_closedClass hK hKQ hlam0 hlam1 hf0 hf1
  refine ⟨hU.tendsto_pow_matrix_of_isAperiodic_on_closedClass hAp,
    fun μ hμ ↦ hU.tendsto_tvDistVec_vecMul_pow_of_isAperiodic_on_closedClass hAp hμ,
    fun μ hμ ↦ ?_⟩
  rw [tendsto_pi_nhds]
  intro j
  have hsum := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) ↦
    (tendsto_const_nhds (x := μ i)).mul (hU.tendsto_pow_of_isAperiodic_on_closedClass hAp i j)
  simpa [Matrix.vecMul, dotProduct, ← Finset.sum_mul, hμ.sum_eq_one] using hsum

/-! ### Part B: Pointwise convergence for `approxQueueTransitionMatrix K lam` -/

private lemma aqtm_zero_loop_pos {K : ℕ} (hK : 1 ≤ K) {lam : ℝ} (hlam1 : lam < 1) :
    0 < approxQueueTransitionMatrix K lam 0 0 := by
  rw [approxQueueTransitionMatrix_apply]
  have h0K : ((0 : Fin (K + 1)) : ℕ) < K := by simp; omega
  have hn1 : ((0 : Fin (K + 1)) : ℕ) ≠ ((0 : Fin (K + 1)) : ℕ) + 1 := by simp
  rw [ite_eq_left h0K, ite_eq_right hn1, ite_eq_left rfl, zero_add]
  exact sub_pos.mpr hlam1

private lemma aqtm_pow_reach_up_diff {K : ℕ} {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (d : ℕ) : ∀ a : ℕ, ∀ had : a + d ≤ K,
    0 < (approxQueueTransitionMatrix K lam ^ d)
      ⟨a, Nat.lt_succ_of_le (by omega)⟩ ⟨a + d, Nat.lt_succ_of_le had⟩ := by
  have hStoch := isStochasticMatrix_approxQueueTransitionMatrix K hlam0.le hlam1.le
  induction d with
  | zero =>
    intro a had
    simp only [Nat.add_zero, pow_zero, Matrix.one_apply_eq]
    exact zero_lt_one
  | succ d ih =>
    intro a had
    have haK : a < K := by omega
    have hstep1 : 0 < (approxQueueTransitionMatrix K lam ^ 1)
        ⟨a, Nat.lt_succ_of_le (by omega)⟩ ⟨a + 1, Nat.lt_succ_of_le (by omega)⟩ := by
      rw [pow_one, approxQueueTransitionMatrix_apply]
      have hne : a + 1 ≠ a := by omega
      rw [ite_eq_left haK, ite_eq_left rfl, ite_eq_right hne, add_zero]
      exact hlam0
    have ih' := ih (a + 1) (by omega)
    have hmul := pow_entry_mul_pos hStoch hstep1 ih'
    have hpow : 1 + d = d + 1 := Nat.add_comm 1 d
    have hfin : (⟨a + 1 + d, Nat.lt_succ_of_le (by omega)⟩ : Fin (K + 1)) =
        ⟨a + (d + 1), Nat.lt_succ_of_le had⟩ := Fin.ext (by dsimp; omega)
    rwa [hpow, hfin] at hmul

private lemma aqtm_pow_reach_up {K : ℕ} {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ K) :
    ∃ m : ℕ, 0 < (approxQueueTransitionMatrix K lam ^ m)
      ⟨a, Nat.lt_succ_of_le (le_trans hab hb)⟩ ⟨b, Nat.lt_succ_of_le hb⟩ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  exact ⟨d, aqtm_pow_reach_up_diff hlam0 hlam1 d a hb⟩

private lemma aqtm_reach_zero {K : ℕ} (hK : 1 ≤ K) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (x : Fin (K + 1)) :
    ∃ m : ℕ, 0 < (approxQueueTransitionMatrix K lam ^ m) x 0 := by
  have hStoch := isStochasticMatrix_approxQueueTransitionMatrix K hlam0.le hlam1.le
  obtain ⟨m₁, hm₁⟩ := aqtm_pow_reach_up hlam0 hlam1 x.val K (Nat.lt_succ_iff.mp x.isLt) le_rfl
  have htop : 0 < (approxQueueTransitionMatrix K lam ^ 1) ⟨K, Nat.lt_succ_self K⟩ 0 := by
    rw [pow_one, approxQueueTransitionMatrix_apply]
    have hnK : ¬ ((⟨K, Nat.lt_succ_self K⟩ : Fin (K + 1)) : ℕ) < K := by simp
    have h01 : ((0 : Fin (K + 1)) : ℕ) ≠ 1 := by simp
    have h00 : ((0 : Fin (K + 1)) : ℕ) = 0 := rfl
    rw [ite_eq_right hnK, ite_eq_left hK, ite_eq_right h01, ite_eq_left h00, zero_add]
    exact sub_pos.mpr hlam1
  exact ⟨m₁ + 1, pow_entry_mul_pos hStoch hm₁ htop⟩

/-- **Pointwise ergodic convergence for the approximated $f = 1$ Markov chain (Appendix B
Eq. (44), Appendix C Eq. (49)).** For $K \ge 1$ and $0 < \lambda < 1$, both
`(approxQueueTransitionMatrix K lam) ^ n` converges entrywise to `hU.stationaryMatrix` and every
initial probability distribution converges pointwise to `approxQueueStationary K lam`. -/
theorem approxQueueTransitionMatrix_tendsto_pow {K : ℕ} (hK : 1 ≤ K) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    let P := approxQueueTransitionMatrix K lam
    let hU := isUnichain_approxQueueTransitionMatrix hK hlam0 hlam1
    Tendsto (fun n : ℕ ↦ P ^ n) atTop (𝓝 hU.stationaryMatrix) ∧
    (∀ μ : Fin (K + 1) → ℝ, ProbabilityTheory.IsProbDist μ →
      Tendsto (fun n : ℕ ↦ μ ᵥ* (P ^ n)) atTop (𝓝 (approxQueueStationary K lam))) := by
  intro P hU
  have hStoch := isStochasticMatrix_approxQueueTransitionMatrix K hlam0.le hlam1.le
  have hAp : ∀ x ∈ hU.uniqueClosedClass, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 0 < (P ^ k) x x := by
    intro x _
    obtain ⟨m₁, hm₁⟩ := aqtm_reach_zero hK hlam0 hlam1 x
    obtain ⟨m₂, hm₂⟩ := aqtm_pow_reach_up hlam0 hlam1 0 x.val
      (Nat.zero_le _) (Nat.lt_succ_iff.mp x.isLt)
    exact pow_self_pos_of_zero_loop hStoch 0 (aqtm_zero_loop_pos hK hlam1) x hm₁ hm₂
  have hstat_eq : hU.stationary = approxQueueStationary K lam :=
    (approxQueueStationary_unique hK hlam0 hlam1).1
  refine ⟨hU.tendsto_pow_matrix_of_isAperiodic_on_closedClass hAp, fun μ hμ ↦ ?_⟩
  rw [← hstat_eq, tendsto_pi_nhds]
  intro j
  have hsum := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) ↦
    (tendsto_const_nhds (x := μ i)).mul (hU.tendsto_pow_of_isAperiodic_on_closedClass hAp i j)
  simpa [Matrix.vecMul, dotProduct, ← Finset.sum_mul, hμ.sum_eq_one] using hsum

/-! ### Part C: Exact `f = 1` bridge & zero tail probabilities `Pr{Q = ν} = 0 ∀ ν > K` -/

/-- Embedding of `approxQueueStationary K lam` into `Fin (Qmax + 1)` by zero-padding all buffer
states $\nu > K$ (Section IV, Eq. (26)). -/
def approxQueueStationaryExtended (Qmax K : ℕ) (lam : ℝ) (j : Fin (Qmax + 1)) : ℝ :=
  if h : (j : ℕ) ≤ K then approxQueueStationary K lam ⟨j, Nat.lt_succ_of_le h⟩ else 0

/-- Entrywise evaluation of `approxQueueStationaryExtended`. -/
theorem approxQueueStationaryExtended_apply (Qmax K : ℕ) (lam : ℝ) (j : Fin (Qmax + 1)) :
    approxQueueStationaryExtended Qmax K lam j =
      if h : (j : ℕ) ≤ K then approxQueueStationary K lam ⟨j, Nat.lt_succ_of_le h⟩ else 0 :=
  rfl

/-- On states $\{0, \dots, K\}$, setting $f = 1$ in `queueTransitionMatrix Qmax K lam 1` recovers
`approxQueueTransitionMatrix K lam` whenever $1 \le K \le Q_{\max}$ (Appendix C,
Eqs. (45)--(46)). -/
theorem queueTransitionMatrix_f_one_eq_approx {Qmax K : ℕ} (hK : 1 ≤ K) (hKQ : K ≤ Qmax)
    (lam : ℝ) (i j : Fin (K + 1)) :
    queueTransitionMatrix Qmax K lam 1 ⟨i, by omega⟩ ⟨j, by omega⟩ =
      approxQueueTransitionMatrix K lam i j := by
  rw [queueTransitionMatrix_apply, approxQueueTransitionMatrix_apply]
  by_cases hiK : (i : ℕ) < K
  · have hi1 : (i : ℕ) + 1 ≤ Qmax := le_trans hiK hKQ
    rw [ite_eq_left hiK, ite_eq_left hi1, ite_eq_left hiK]
  · have hi_eq : (i : ℕ) = K := le_antisymm (Nat.lt_succ_iff.mp i.isLt) (not_lt.mp hiK)
    rw [ite_eq_right hiK, ite_eq_right hiK, ite_eq_left hK]
    by_cases hKQ_lt : K < Qmax
    · have hiQ : (i : ℕ) < Qmax := by omega
      rw [ite_eq_left hiQ]
      simp only [hi_eq, Nat.sub_self, sub_self, mul_zero, mul_one]
      split_ifs <;> ring
    · have hKQ_eq : K = Qmax := le_antisymm hKQ (not_lt.mp hKQ_lt)
      have hiQ : ¬ (i : ℕ) < Qmax := by omega
      rw [ite_eq_right hiQ]
      simp only [hKQ_eq, Nat.sub_self, sub_self, mul_one]
      split_ifs <;> ring

private lemma qtm_f_one_reach_up_to_K {Qmax K : ℕ} (hK : 1 ≤ K) (hKQ : K ≤ Qmax)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (t : ℕ) :
    ∀ b : ℕ, ∀ hbt : b + t = K,
      0 < (queueTransitionMatrix Qmax K lam 1 ^ t)
        ⟨b, Nat.lt_succ_of_le (by omega)⟩ ⟨K, Nat.lt_succ_of_le hKQ⟩ := by
  have hStoch :=
    isStochasticMatrix_queueTransitionMatrix hK hKQ hlam0.le hlam1.le zero_le_one le_rfl
  induction t with
  | zero =>
    intro b hb
    have hbe : (⟨b, Nat.lt_succ_of_le (by omega)⟩ : Fin (Qmax + 1)) =
        ⟨K, Nat.lt_succ_of_le hKQ⟩ := Fin.ext (by omega)
    rw [hbe, pow_zero, Matrix.one_apply_eq]
    exact zero_lt_one
  | succ t iht =>
    intro b hb
    have hbK : b < K := by omega
    have hb1 : b + 1 ≤ Qmax := le_trans hbK hKQ
    have hstep : 0 < (queueTransitionMatrix Qmax K lam 1 ^ 1)
        ⟨b, Nat.lt_succ_of_le (by omega)⟩ ⟨b + 1, Nat.lt_succ_of_le hb1⟩ := by
      rw [pow_one, queueTransitionMatrix_apply]
      have hne : b + 1 ≠ b := by omega
      rw [ite_eq_left hbK, ite_eq_left hb1, ite_eq_left rfl, ite_eq_right hne, add_zero]
      exact hlam0
    have hmul := pow_entry_mul_pos hStoch hstep (iht (b + 1) (by omega))
    have hpow : 1 + t = t + 1 := Nat.add_comm 1 t
    rwa [hpow] at hmul

/-- Even at the boundary $f = 1$ (where states $> K$ become transient),
`queueTransitionMatrix Qmax K lam 1` remains unichain (`Matrix.IsUnichain`) whenever
$1 \le K \le Q_{\max}$ and $0 < \lambda < 1$, because every state still accesses state $0$. -/
theorem isUnichain_queueTransitionMatrix_f_one {Qmax K : ℕ} (hK : 1 ≤ K) (hKQ : K ≤ Qmax)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    (queueTransitionMatrix Qmax K lam 1).IsUnichain := by
  have hStoch :=
    isStochasticMatrix_queueTransitionMatrix hK hKQ hlam0.le hlam1.le zero_le_one le_rfl
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos hStoch]
  refine ⟨0, ?_⟩
  have hreach_nat : ∀ a : ℕ, ∀ ha : a ≤ Qmax,
      ∃ n : ℕ,
        0 < (queueTransitionMatrix Qmax K lam 1 ^ n) ⟨a, Nat.lt_succ_of_le ha⟩ 0 := by
    intro a
    induction a using Nat.strong_induction_on with
    | ind a ih =>
      intro ha
      by_cases haK : a < K
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le haK.le
        have hup := qtm_f_one_reach_up_to_K hK hKQ hlam0 hlam1 d a hd.symm
        have hjump0 : 0 < (queueTransitionMatrix Qmax K lam 1 ^ 1)
            ⟨K, Nat.lt_succ_of_le hKQ⟩ 0 := by
          simpa [Nat.sub_self] using qtm_jump_down_K_pos hK hlam1 zero_lt_one le_rfl hKQ
        exact ⟨d + 1, pow_entry_mul_pos hStoch hup hjump0⟩
      · have hKa : K ≤ a := not_lt.mp haK
        have hlt : a - K < a := Nat.sub_lt (lt_of_lt_of_le hK hKa) hK
        obtain ⟨m, hm⟩ := ih (a - K) hlt (le_trans (Nat.sub_le a K) ha)
        have hjump : 0 < (queueTransitionMatrix Qmax K lam 1 ^ 1)
            ⟨a, Nat.lt_succ_of_le ha⟩ ⟨a -
              K, Nat.lt_succ_of_le (le_trans (Nat.sub_le a K) ha)⟩ := by
          simpa using qtm_jump_down_K_pos hK hlam1 zero_lt_one hKa ha
        exact ⟨1 + m, pow_entry_mul_pos hStoch hjump hm⟩
  intro x
  exact hreach_nat x.val (Nat.lt_succ_iff.mp x.isLt)

/-- For $1 \le K \le Q_{\max}$ and $0 < \lambda < 1$, `queueTransitionMatrix Qmax K lam 1` is
unichain (`Matrix.IsUnichain`), and its unique stationary distribution is
`approxQueueStationaryExtended Qmax K lam`, which vanishes for all $\nu > K$ (Section IV,
Eq. (26)). -/
theorem approxQueueStationaryExtended_unique {Qmax K : ℕ} (hK : 1 ≤ K) (hKQ : K ≤ Qmax)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ProbabilityTheory.IsProbDist (approxQueueStationaryExtended Qmax K lam) ∧
    IsStationaryMeasure (queueTransitionMatrix Qmax K lam 1)
      (approxQueueStationaryExtended Qmax K lam) ∧
    (isUnichain_queueTransitionMatrix_f_one hK hKQ hlam0 hlam1).stationary =
      approxQueueStationaryExtended Qmax K lam ∧
    (∀ j : Fin (Qmax + 1), K < (j : ℕ) →
      (isUnichain_queueTransitionMatrix_f_one hK hKQ hlam0 hlam1).stationary j = 0) := by
  have hprobK := isProbDist_approxQueueStationary hK hlam0.le hlam1.le
  have hstatK := isStationaryMeasure_approxQueueStationary hK lam
  have hProb : ProbabilityTheory.IsProbDist (approxQueueStationaryExtended Qmax K lam) := by
    refine ⟨fun j ↦ ?_, ?_⟩
    · rw [approxQueueStationaryExtended_apply]
      split_ifs
      · exact hprobK.nonneg _
      · exact le_rfl
    · let fEmb : Fin (K + 1) ↪ Fin (Qmax + 1) := ⟨fun i ↦ ⟨i, by omega⟩,
        fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
      have hsum_emb :
          (∑ i : Fin (K + 1), approxQueueStationary K lam i) =
            ∑ j ∈ Finset.univ.map fEmb, approxQueueStationaryExtended Qmax K lam j := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hiK : (i : ℕ) ≤ K := Nat.lt_succ_iff.mp i.isLt
        rw [approxQueueStationaryExtended_apply]
        change approxQueueStationary K lam i =
          if h : (i : ℕ) ≤ K then approxQueueStationary K lam ⟨i, Nat.lt_succ_of_le h⟩ else 0
        rw [dite_eq_left hiK]
      have hsum_compl :
          ∑ j ∈ (Finset.univ.map fEmb)ᶜ, approxQueueStationaryExtended Qmax K lam j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hnK : ¬ (j : ℕ) ≤ K := by
          intro hjK
          apply (Finset.mem_compl.mp hj)
          rw [Finset.mem_map]
          exact ⟨⟨j, Nat.lt_succ_of_le hjK⟩, Finset.mem_univ _, Fin.ext rfl⟩
        rw [approxQueueStationaryExtended_apply]
        exact dite_eq_right hnK
      rw [← Finset.sum_add_sum_compl (Finset.univ.map fEmb), ← hsum_emb, hsum_compl, add_zero,
        hprobK.sum_eq_one]
  have hStat : IsStationaryMeasure (queueTransitionMatrix Qmax K lam 1)
      (approxQueueStationaryExtended Qmax K lam) := by
    rw [isStationaryMeasure_iff]
    ext j
    rw [Matrix.vecMul, dotProduct]
    let fEmb : Fin (K + 1) ↪ Fin (Qmax + 1) := ⟨fun i ↦ ⟨i, by omega⟩,
      fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
    have hzero_tail :
        ∑ i ∈ (Finset.univ.map fEmb)ᶜ,
          approxQueueStationaryExtended Qmax K lam i *
            queueTransitionMatrix Qmax K lam 1 i j = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hnK : ¬ (i : ℕ) ≤ K := by
        intro hiK
        apply (Finset.mem_compl.mp hi)
        rw [Finset.mem_map]
        exact ⟨⟨i, Nat.lt_succ_of_le hiK⟩, Finset.mem_univ _, Fin.ext rfl⟩
      rw [approxQueueStationaryExtended_apply, dite_eq_right hnK, zero_mul]
    rw [← Finset.sum_add_sum_compl (Finset.univ.map fEmb), hzero_tail, add_zero, Finset.sum_map]
    by_cases hjK : (j : ℕ) ≤ K
    · have hcongr :
          (∑ x : Fin (K + 1),
              approxQueueStationaryExtended Qmax K lam (fEmb x) *
                queueTransitionMatrix Qmax K lam 1 (fEmb x) j) =
            ∑ x : Fin (K + 1),
              approxQueueStationary K lam x *
                approxQueueTransitionMatrix K lam x ⟨j, Nat.lt_succ_of_le hjK⟩ := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hxK : (x : ℕ) ≤ K := Nat.lt_succ_iff.mp x.isLt
        have hleft : approxQueueStationaryExtended Qmax K lam (fEmb x) =
            approxQueueStationary K lam x := by
          rw [approxQueueStationaryExtended_apply]
          change (if h : (x : ℕ) ≤ K then
              approxQueueStationary K lam ⟨x, Nat.lt_succ_of_le h⟩ else 0) =
            approxQueueStationary K lam x
          rw [dite_eq_left hxK]
        have hright : queueTransitionMatrix Qmax K lam 1 (fEmb x) j =
            approxQueueTransitionMatrix K lam x ⟨j, Nat.lt_succ_of_le hjK⟩ :=
          queueTransitionMatrix_f_one_eq_approx hK hKQ lam x ⟨j, Nat.lt_succ_of_le hjK⟩
        rw [hleft, hright]
      rw [hcongr]
      have hj_stat := congrFun hstatK ⟨j, Nat.lt_succ_of_le hjK⟩
      rw [Matrix.vecMul, dotProduct] at hj_stat
      rw [hj_stat, approxQueueStationaryExtended_apply, dite_eq_left hjK]
    · rw [approxQueueStationaryExtended_apply, dite_eq_right hjK]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hxK : (x : ℕ) ≤ K := Nat.lt_succ_iff.mp x.isLt
      have hq0 : queueTransitionMatrix Qmax K lam 1 (fEmb x) j = 0 := by
        change queueTransitionMatrix Qmax K lam 1 ⟨x, by omega⟩ j = 0
        rw [queueTransitionMatrix_apply]
        by_cases hx_lt : (x : ℕ) < K
        · have hx1 : (x : ℕ) + 1 ≤ Qmax := le_trans hx_lt hKQ
          have hn1 : (j : ℕ) ≠ (x : ℕ) + 1 := by omega
          have hn2 : (j : ℕ) ≠ (x : ℕ) := by omega
          rw [ite_eq_left hx_lt, ite_eq_left hx1, ite_eq_right hn1, ite_eq_right hn2, add_zero]
        · have hx_eq : (x : ℕ) = K := le_antisymm hxK (not_lt.mp hx_lt)
          have hj_gt : K < (j : ℕ) := not_le.mp hjK
          have hn1 : (j : ℕ) ≠ (x : ℕ) - K := by rw [hx_eq]; omega
          have hn2 : (j : ℕ) ≠ (x : ℕ) - K + 1 := by rw [hx_eq]; omega
          have hn3 : (j : ℕ) ≠ (x : ℕ) := by omega
          rw [ite_eq_right hx_lt]
          by_cases hxQ : (x : ℕ) < Qmax
          · rw [ite_eq_left hxQ, ite_eq_right hn1, ite_eq_right hn2,
              ite_eq_right hn3]
            split_ifs <;> ring
          · have hKQ_eq : K = Qmax := le_antisymm hKQ (not_lt.mp (hx_eq ▸ hxQ))
            have hn1' : (j : ℕ) ≠ Qmax - K := by omega
            have hn2' : (j : ℕ) ≠ Qmax - K + 1 := by omega
            have hn3' : (j : ℕ) ≠ Qmax := by omega
            rw [ite_eq_right hxQ, ite_eq_right hn1', ite_eq_right hn2',
              ite_eq_right hn3', add_zero, add_zero]
      rw [hq0, mul_zero]
  have hU := isUnichain_queueTransitionMatrix_f_one hK hKQ hlam0 hlam1
  have hUniq : hU.stationary = approxQueueStationaryExtended Qmax K lam :=
    (hU.eq_stationary hProb hStat).symm
  refine ⟨hProb, hStat, hUniq, fun j hj ↦ ?_⟩
  rw [hUniq, approxQueueStationaryExtended_apply, dite_eq_right (not_le.mpr hj)]

/-- Under the approximated $f = 1$ Markov chain (Section IV, `main.tex:885`), for any buffer
capacity $Q_{\max} \ge K \ge 1$ and $0 < \lambda < 1$, the steady-state OTP availability
probability $\Pr\{Q_{\mathrm{key}} \ge K\}$ equals $\lambda / K$, independent of $Q_{\max}$. -/
theorem approxQueueStationaryExtended_ge_K_sum_eq {Qmax K : ℕ} (hK : 1 ≤ K) (hKQ : K ≤ Qmax)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin (Qmax + 1) ↦ K ≤ (j : ℕ)),
        (isUnichain_queueTransitionMatrix_f_one hK hKQ hlam0 hlam1).stationary j) =
      lam / (K : ℝ) := by
  have huniq := approxQueueStationaryExtended_unique hK hKQ hlam0 hlam1
  let jK : Fin (Qmax + 1) := ⟨K, Nat.lt_succ_of_le hKQ⟩
  have hjK_mem : jK ∈ Finset.univ.filter (fun j : Fin (Qmax + 1) ↦ K ≤ (j : ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  rw [Finset.sum_eq_single jK]
  · rw [huniq.2.2.1, approxQueueStationaryExtended_apply, dite_eq_left le_rfl,
      approxQueueStationary_apply, ite_eq_right (Nat.ne_of_gt hK), ite_eq_left rfl]
  · intro j hj hne
    have hjK : K ≤ (j : ℕ) := (Finset.mem_filter.mp hj).2
    have hgt : K < (j : ℕ) := lt_of_le_of_ne hjK (fun h ↦ hne (Fin.ext h.symm))
    exact huniq.2.2.2 j hgt
  · intro h
    exact (h hjK_mem).elim

/-! ### Part D: Edge-regime exact balance equations (`K = 1` and `K = Qmax`) -/

private lemma sum_three_distinct {n : ℕ} {i₀ i₁ i₂ : Fin n}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (g : Fin n → ℝ) (v₀ v₁ v₂ : ℝ)
    (h0 : g i₀ = v₀) (h1 : g i₁ = v₁) (h2 : g i₂ = v₂)
    (hother : ∀ i : Fin n, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → g i = 0) :
    (∑ i : Fin n, g i) = v₀ + v₁ + v₂ := by
  have hsplit : ∀ i : Fin n,
      g i = (if i = i₀ then v₀ else 0) + (if i = i₁ then v₁ else 0) +
        (if i = i₂ then v₂ else 0) := by
    intro i
    by_cases hi0 : i = i₀
    · subst hi0; rw [h0, ite_eq_left rfl, ite_eq_right h01, ite_eq_right h02, add_zero, add_zero]
    · by_cases hi1 : i = i₁
      · subst hi1; rw [h1, ite_eq_right h01.symm, ite_eq_left rfl, ite_eq_right h12,
          zero_add, add_zero]
      · by_cases hi2 : i = i₂
        · subst hi2; rw [h2, ite_eq_right h02.symm, ite_eq_right h12.symm, ite_eq_left rfl,
            zero_add, zero_add]
        · rw [hother i hi0 hi1 hi2, ite_eq_right hi0, ite_eq_right hi1, ite_eq_right hi2,
            add_zero, add_zero]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  simp

private lemma sum_two_distinct {n : ℕ} {i₀ i₁ : Fin n} (h01 : i₀ ≠ i₁)
    (g : Fin n → ℝ) (v₀ v₁ : ℝ) (h0 : g i₀ = v₀) (h1 : g i₁ = v₁)
    (hother : ∀ i : Fin n, i ≠ i₀ → i ≠ i₁ → g i = 0) :
    (∑ i : Fin n, g i) = v₀ + v₁ := by
  have hsplit : ∀ i : Fin n,
      g i = (if i = i₀ then v₀ else 0) + (if i = i₁ then v₁ else 0) := by
    intro i
    by_cases hi0 : i = i₀
    · subst hi0; rw [h0, ite_eq_left rfl, ite_eq_right h01, add_zero]
    · by_cases hi1 : i = i₁
      · subst hi1; rw [h1, ite_eq_right h01.symm, ite_eq_left rfl, zero_add]
      · rw [hother i hi0 hi1, ite_eq_right hi0, ite_eq_right hi1, add_zero]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  simp

/-- Exact stationary balance equation for intermediate states $1 \le j < Q_{\max}$ when $K = 1$
(complementing Eq. (35) and Eq. (36) at $K = 1$, where state $j$ receives self-transition mass
$\lambda f + (1 - \lambda)\overline{f}$ from $j - 1 + 1 = j$ and $j$):
$$\pi_j \left(1 - \lambda f - (1 - \lambda)(1 - f)\right) =
\left(\text{if } j = 1 \text{ then } \pi_0 \lambda \text{ else } \pi_{j-1} \lambda (1 - f)\right)
+ \pi_{j+1} (1 - \lambda) f.$$ -/
theorem queueBalance_k1_mid {Qmax j : ℕ} (hj1 : 1 ≤ j) (hjQ : j < Qmax)
    {lam f : ℝ} {π : Fin (Qmax + 1) → ℝ}
    (hstat : IsStationaryMeasure (queueTransitionMatrix Qmax 1 lam f) π) :
    π ⟨j, Nat.lt_succ_of_le hjQ.le⟩ * (1 - lam * f - (1 - lam) * (1 - f)) =
      (if h : j = 1 then π 0 * lam else π ⟨j - 1, by omega⟩ * (lam * (1 - f))) +
        π ⟨j + 1, Nat.succ_lt_succ hjQ⟩ * ((1 - lam) * f) := by
  have hj := congrFun hstat ⟨j, Nat.lt_succ_of_le hjQ.le⟩
  rw [Matrix.vecMul, dotProduct] at hj
  let i₀ : Fin (Qmax + 1) := ⟨j, Nat.lt_succ_of_le hjQ.le⟩
  let i₁ : Fin (Qmax + 1) := ⟨j - 1, by omega⟩
  let i₂ : Fin (Qmax + 1) := ⟨j + 1, Nat.succ_lt_succ hjQ⟩
  have h01 : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  have h02 : i₀ ≠ i₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₂] at this; omega
  have h12 : i₁ ≠ i₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₁, i₂] at this; omega
  have hsum :
      (∑ i : Fin (Qmax + 1), π i * queueTransitionMatrix Qmax 1 lam f i i₀) =
        π i₀ * (lam * f + (1 - lam) * (1 - f)) +
          (if h : j = 1 then π 0 * lam else π i₁ * (lam * (1 - f))) +
          π i₂ * ((1 - lam) * f) := by
    refine sum_three_distinct h01 h02 h12 _ _ _ _ ?_ ?_ ?_ ?_
    · rw [queueTransitionMatrix_apply]
      have hn1 : ¬ (i₀ : ℕ) < 1 := by dsimp [i₀]; omega
      have hiQ' : (i₀ : ℕ) < Qmax := hjQ
      have hn1' : (i₀ : ℕ) ≠ (i₀ : ℕ) - 1 := by dsimp [i₀]; omega
      have he2 : (i₀ : ℕ) = (i₀ : ℕ) - 1 + 1 := by dsimp [i₀]; omega
      have hn4 : (i₀ : ℕ) ≠ (i₀ : ℕ) + 1 := by dsimp [i₀]; omega
      rw [ite_eq_right hn1, ite_eq_left hiQ', ite_eq_right hn1', ite_eq_left he2,
        ite_eq_left rfl, ite_eq_right hn4, zero_add, add_zero]
    · by_cases hj_eq1 : j = 1
      · rw [dite_eq_left hj_eq1]
        have hi₁0 : i₁ = 0 := Fin.ext (by dsimp [i₁]; omega)
        rw [hi₁0, queueTransitionMatrix_apply]
        have hlt1 : ((0 : Fin (Qmax + 1)) : ℕ) < 1 := by simp
        have hleQ : ((0 : Fin (Qmax + 1)) : ℕ) + 1 ≤ Qmax := by simp; omega
        have he1 : (i₀ : ℕ) = ((0 : Fin (Qmax + 1)) : ℕ) + 1 := by dsimp [i₀]; omega
        have hn2 : (i₀ : ℕ) ≠ ((0 : Fin (Qmax + 1)) : ℕ) := by dsimp [i₀]; omega
        rw [ite_eq_left hlt1, ite_eq_left hleQ, ite_eq_left he1, ite_eq_right hn2, add_zero]
      · rw [dite_eq_right hj_eq1, queueTransitionMatrix_apply]
        have hn1 : ¬ (i₁ : ℕ) < 1 := by dsimp [i₁]; omega
        have hiQ' : (i₁ : ℕ) < Qmax := by dsimp [i₁]; omega
        have hn1' : (i₀ : ℕ) ≠ (i₁ : ℕ) - 1 := by dsimp [i₀, i₁]; omega
        have hn2 : (i₀ : ℕ) ≠ (i₁ : ℕ) - 1 + 1 := by dsimp [i₀, i₁]; omega
        have hn3 : (i₀ : ℕ) ≠ (i₁ : ℕ) := by dsimp [i₀, i₁]; omega
        have he4 : (i₀ : ℕ) = (i₁ : ℕ) + 1 := by dsimp [i₀, i₁]; omega
        rw [ite_eq_right hn1, ite_eq_left hiQ', ite_eq_right hn1', ite_eq_right hn2,
          ite_eq_right hn3, ite_eq_left he4, zero_add, zero_add, zero_add]
    · rw [queueTransitionMatrix_apply]
      have hn1 : ¬ (i₂ : ℕ) < 1 := by dsimp [i₂]; omega
      rw [ite_eq_right hn1]
      by_cases hiQ' : j + 1 < Qmax
      · have hiQ'' : (i₂ : ℕ) < Qmax := hiQ'
        rw [ite_eq_left hiQ'']
        have hi0_val : (i₀ : ℕ) = j := rfl
        have hi2_val : (i₂ : ℕ) = j + 1 := rfl
        have he1 : (i₀ : ℕ) = (i₂ : ℕ) - 1 := by omega
        have hn2 : (i₀ : ℕ) ≠ (i₂ : ℕ) - 1 + 1 := by omega
        have hn3 : (i₀ : ℕ) ≠ (i₂ : ℕ) := by omega
        have hn4 : (i₀ : ℕ) ≠ (i₂ : ℕ) + 1 := by omega
        rw [ite_eq_left he1, ite_eq_right hn2, ite_eq_right hn3, ite_eq_right hn4,
          add_zero, add_zero, add_zero]
      · have hi_eq : j + 1 = Qmax := by omega
        have hnQ'' : ¬ (i₂ : ℕ) < Qmax := by dsimp [i₂]; omega
        rw [ite_eq_right hnQ'']
        have he1 : (i₀ : ℕ) = Qmax - 1 := by dsimp [i₀]; omega
        have hn2 : (i₀ : ℕ) ≠ Qmax - 1 + 1 := by dsimp [i₀]; omega
        have hn3 : (i₀ : ℕ) ≠ Qmax := by dsimp [i₀]; omega
        rw [ite_eq_left he1, ite_eq_right hn2, ite_eq_right hn3]
        ring
    · intro i hi0 hi1 hi2
      have hiv0 : (i : ℕ) ≠ j := fun h ↦ hi0 (Fin.ext h)
      have hiv1 : (i : ℕ) ≠ j - 1 := fun h ↦ hi1 (Fin.ext h)
      have hiv2 : (i : ℕ) ≠ j + 1 := fun h ↦ hi2 (Fin.ext h)
      rw [queueTransitionMatrix_apply]
      by_cases hiK : (i : ℕ) < 1
      · have hn1 : (i₀ : ℕ) ≠ (i : ℕ) + 1 := by dsimp [i₀]; omega
        have hn2 : (i₀ : ℕ) ≠ (i : ℕ) := by dsimp [i₀]; omega
        rw [ite_eq_left hiK]
        by_cases hiQ : (i : ℕ) + 1 ≤ Qmax
        · rw [ite_eq_left hiQ, ite_eq_right hn1, ite_eq_right hn2, add_zero, mul_zero]
        · rw [ite_eq_right hiQ, ite_eq_right hn2, mul_zero]
      · rw [ite_eq_right hiK]
        by_cases hiQ : (i : ℕ) < Qmax
        · have hn1 : (i₀ : ℕ) ≠ (i : ℕ) - 1 := by dsimp [i₀]; omega
          have hn2 : (i₀ : ℕ) ≠ (i : ℕ) - 1 + 1 := by dsimp [i₀]; omega
          have hn3 : (i₀ : ℕ) ≠ (i : ℕ) := by dsimp [i₀]; omega
          have hn4 : (i₀ : ℕ) ≠ (i : ℕ) + 1 := by dsimp [i₀]; omega
          rw [ite_eq_left hiQ, ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn3,
            ite_eq_right hn4, add_zero, add_zero, add_zero, mul_zero]
        · have hn1 : (i₀ : ℕ) ≠ Qmax - 1 := by dsimp [i₀]; omega
          have hn2 : (i₀ : ℕ) ≠ Qmax - 1 + 1 := by dsimp [i₀]; omega
          have hn3 : (i₀ : ℕ) ≠ Qmax := by dsimp [i₀]; omega
          rw [ite_eq_right hiQ, ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn3,
            add_zero, add_zero, mul_zero]
  rw [hsum] at hj
  change π i₀ * (lam * f + (1 - lam) * (1 - f)) +
      (if h : j = 1 then π 0 * lam else π i₁ * (lam * (1 - f))) +
      π i₂ * ((1 - lam) * f) = π i₀ at hj
  change π i₀ * (1 - lam * f - (1 - lam) * (1 - f)) =
    (if h : j = 1 then π 0 * lam else π i₁ * (lam * (1 - f))) + π i₂ * ((1 - lam) * f)
  linarith

/-- Exact stationary balance equation at the top state $Q_{\max}$ when $K = 1$ and $2 \le Q_{\max}$
(explaining why Eq. (41) fails at $K = 1$, since state $Q_{\max}$ receives a downward
self-transition
$Q_{\max} - 1 + 1 = Q_{\max}$ of probability $\lambda f$):
$$\pi_{Q_{\max}} ((1 - \lambda) f) = \pi_{Q_{\max} - 1} (\lambda (1 - f)).$$ -/
theorem queueBalance_k1_top {Qmax : ℕ} (hQ : 2 ≤ Qmax) {lam f : ℝ}
    {π : Fin (Qmax + 1) → ℝ}
    (hstat : IsStationaryMeasure (queueTransitionMatrix Qmax 1 lam f) π) :
    π ⟨Qmax, Nat.lt_succ_self Qmax⟩ * ((1 - lam) * f) =
      π ⟨Qmax - 1, by omega⟩ * (lam * (1 - f)) := by
  have hQeq := congrFun hstat ⟨Qmax, Nat.lt_succ_self Qmax⟩
  rw [Matrix.vecMul, dotProduct] at hQeq
  let i₀ : Fin (Qmax + 1) := ⟨Qmax, Nat.lt_succ_self Qmax⟩
  let i₁ : Fin (Qmax + 1) := ⟨Qmax - 1, by omega⟩
  have h01 : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  have hsum :
      (∑ i : Fin (Qmax + 1), π i * queueTransitionMatrix Qmax 1 lam f i i₀) =
        π i₀ * (lam * f + (1 - f)) + π i₁ * (lam * (1 - f)) := by
    refine sum_two_distinct h01 _ _ _ ?_ ?_ ?_
    · rw [queueTransitionMatrix_apply]
      have hn1 : ¬ (i₀ : ℕ) < 1 := by dsimp [i₀]; omega
      have hn2 : ¬ (i₀ : ℕ) < Qmax := by dsimp [i₀]; omega
      have hn3 : (i₀ : ℕ) ≠ Qmax - 1 := by dsimp [i₀]; omega
      have he4 : (i₀ : ℕ) = Qmax - 1 + 1 := by dsimp [i₀]; omega
      have he5 : (i₀ : ℕ) = Qmax := rfl
      rw [ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn3, ite_eq_left he4,
        ite_eq_left he5, zero_add]
    · rw [queueTransitionMatrix_apply]
      have hn1 : ¬ (i₁ : ℕ) < 1 := by dsimp [i₁]; omega
      have hiQ' : (i₁ : ℕ) < Qmax := by dsimp [i₁]; omega
      have hn2 : (i₀ : ℕ) ≠ (i₁ : ℕ) - 1 := by dsimp [i₀, i₁]; omega
      have hn3 : (i₀ : ℕ) ≠ (i₁ : ℕ) - 1 + 1 := by dsimp [i₀, i₁]; omega
      have hn4 : (i₀ : ℕ) ≠ (i₁ : ℕ) := by dsimp [i₀, i₁]; omega
      have he5 : (i₀ : ℕ) = (i₁ : ℕ) + 1 := by dsimp [i₀, i₁]; omega
      rw [ite_eq_right hn1, ite_eq_left hiQ', ite_eq_right hn2, ite_eq_right hn3,
        ite_eq_right hn4, ite_eq_left he5, zero_add, zero_add, zero_add]
    · intro i hi0 hi1
      have hiv0 : (i : ℕ) ≠ Qmax := fun h ↦ hi0 (Fin.ext h)
      have hiv1 : (i : ℕ) ≠ Qmax - 1 := fun h ↦ hi1 (Fin.ext h)
      rw [queueTransitionMatrix_apply]
      by_cases hiK : (i : ℕ) < 1
      · have hn1 : (i₀ : ℕ) ≠ (i : ℕ) + 1 := by dsimp [i₀]; omega
        have hn2 : (i₀ : ℕ) ≠ (i : ℕ) := by dsimp [i₀]; omega
        rw [ite_eq_left hiK]
        by_cases hiQ : (i : ℕ) + 1 ≤ Qmax
        · rw [ite_eq_left hiQ, ite_eq_right hn1, ite_eq_right hn2, add_zero, mul_zero]
        · rw [ite_eq_right hiQ, ite_eq_right hn2, mul_zero]
      · rw [ite_eq_right hiK]
        by_cases hiQ : (i : ℕ) < Qmax
        · have hn1 : (i₀ : ℕ) ≠ (i : ℕ) - 1 := by dsimp [i₀]; omega
          have hn2 : (i₀ : ℕ) ≠ (i : ℕ) - 1 + 1 := by dsimp [i₀]; omega
          have hn3 : (i₀ : ℕ) ≠ (i : ℕ) := by dsimp [i₀]; omega
          have hn4 : (i₀ : ℕ) ≠ (i : ℕ) + 1 := by dsimp [i₀]; omega
          rw [ite_eq_left hiQ, ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn3,
            ite_eq_right hn4, add_zero, add_zero, add_zero, mul_zero]
        · exact absurd (Fin.ext (by have := i.isLt; omega)) hi0
  rw [hsum] at hQeq
  change π i₀ * (lam * f + (1 - f)) + π i₁ * (lam * (1 - f)) = π i₀ at hQeq
  change π i₀ * ((1 - lam) * f) = π i₁ * (lam * (1 - f))
  linarith

/-- Exact stationary balance equation at the top state $Q_{\max} = K$ when $2 \le K$
(explaining why Eq. (41) requires $K < Q_{\max}$, since state $K - 1 < K$ transitions to $K$
with probability $\lambda$ rather than $\lambda (1 - f)$):
$$\pi_K f = \pi_{K - 1} \lambda.$$ -/
theorem queueBalance_top_eq_K {K : ℕ} (hK : 2 ≤ K) {lam f : ℝ} {π : Fin (K + 1) → ℝ}
    (hstat : IsStationaryMeasure (queueTransitionMatrix K K lam f) π) :
    π ⟨K, Nat.lt_succ_self K⟩ * f = π ⟨K - 1, by omega⟩ * lam := by
  have hKeq := congrFun hstat ⟨K, Nat.lt_succ_self K⟩
  rw [Matrix.vecMul, dotProduct] at hKeq
  let i₀ : Fin (K + 1) := ⟨K, Nat.lt_succ_self K⟩
  let i₁ : Fin (K + 1) := ⟨K - 1, by omega⟩
  have h01 : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  have hsum :
      (∑ i : Fin (K + 1), π i * queueTransitionMatrix K K lam f i i₀) =
        π i₀ * (1 - f) + π i₁ * lam := by
    refine sum_two_distinct h01 _ _ _ ?_ ?_ ?_
    · rw [queueTransitionMatrix_apply]
      have hn1 : ¬ (i₀ : ℕ) < K := by dsimp [i₀]; omega
      have hn2 : (i₀ : ℕ) ≠ K - K := by dsimp [i₀]; omega
      have hn3 : (i₀ : ℕ) ≠ K - K + 1 := by dsimp [i₀]; omega
      have he4 : (i₀ : ℕ) = K := rfl
      rw [ite_eq_right hn1, ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn3,
        ite_eq_left he4, zero_add, zero_add]
    · rw [queueTransitionMatrix_apply]
      have hlt1 : (i₁ : ℕ) < K := by dsimp [i₁]; omega
      have hleK : (i₁ : ℕ) + 1 ≤ K := by dsimp [i₁]; omega
      have he1 : (i₀ : ℕ) = (i₁ : ℕ) + 1 := by dsimp [i₀, i₁]; omega
      have hn2 : (i₀ : ℕ) ≠ (i₁ : ℕ) := by dsimp [i₀, i₁]; omega
      rw [ite_eq_left hlt1, ite_eq_left hleK, ite_eq_left he1, ite_eq_right hn2, add_zero]
    · intro i hi0 hi1
      have hiv0 : (i : ℕ) ≠ K := fun h ↦ hi0 (Fin.ext h)
      have hiv1 : (i : ℕ) ≠ K - 1 := fun h ↦ hi1 (Fin.ext h)
      rw [queueTransitionMatrix_apply]
      by_cases hiK : (i : ℕ) < K
      · have hn1 : (i₀ : ℕ) ≠ (i : ℕ) + 1 := by dsimp [i₀]; omega
        have hn2 : (i₀ : ℕ) ≠ (i : ℕ) := by dsimp [i₀]; omega
        rw [ite_eq_left hiK]
        by_cases hiK' : (i : ℕ) + 1 ≤ K
        · rw [ite_eq_left hiK', ite_eq_right hn1, ite_eq_right hn2, add_zero, mul_zero]
        · rw [ite_eq_right hiK', ite_eq_right hn2, mul_zero]
      · exact absurd (Fin.ext (by have := i.isLt; omega)) hi0
  rw [hsum] at hKeq
  change π i₀ * (1 - f) + π i₁ * lam = π i₀ at hKeq
  change π i₀ * f = π i₁ * lam
  linarith

end Papers.arxiv_2110_08707
