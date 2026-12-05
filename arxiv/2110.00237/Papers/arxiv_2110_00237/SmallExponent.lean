module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prapanpong Pongsriiam,
   "Sums of divisors on arithmetic progressions", arXiv:2110.00237v1 (main.tex, 2021-10-01),
   https://arxiv.org/abs/2110.00237v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original author
   or copyright holders is implied. See README.md. -/

public import PaperLib.NumberTheory.ArithmeticFunction.SigmaReal
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.NumberTheory.LSeries.PrimesInAP
import TauCeti.NumberTheory.SumPrimeReciprocals

/-!
# Small-Exponent Divisor Sum Comparisons on Arithmetic Progressions

This module formalizes the small-exponent ($|s| \le 1$) comparison results for
$\sigma_s(an + b) / \sigma_s(cn + d)$ from Prapanpong Pongsriiam,
*"Sums of divisors on arithmetic progressions"* (`arXiv:2110.00237v1`, `main.tex`, 2021-10-01),
under the non-proportionality condition $a, c > 0$ and $ad \neq bc$:

* Construction of a canonical strictly increasing sequence $k \mapsto n_k \ge 1$
  (`Papers.arxiv_2110_00237.apDivisorZeroSeq`) via Dirichlet's theorem on primes in arithmetic
  progressions (`Papers.arxiv_2110_00237.exists_apDivisorZeroStep`) such that $a n_k + b =
  \delta q$ with $\delta \mid |ad - bc|$, $q$ prime, $q > \delta$, and
  $c n_k + d = (\prod_{p \le k,\, p \nmid c} p)\, y$.
* Convergence $\sigma_s(a n_k + b) / \sigma_s(c n_k + d) \to 0$ uniformly in $n_k$ for all
  $s \in [0, 1]$ (`Papers.arxiv_2110_00237.tendsto_sigmaReal_div_apDivisorZeroSeq_Icc_zero_one`),
  yielding $\liminf = 0$ and $\limsup = \infty$ in `EReal`
  (`Papers.arxiv_2110_00237.sigmaReal_div_small_exp_zero_one`).
* Extension of both the zero-limit subsequence and the $\infty$-limit subsequence to all
  $s \in [-1, 1]$
  (`Papers.arxiv_2110_00237.tendsto_sigmaReal_div_apDivisorZeroSeq_Icc_neg_one_one`,
  `Papers.arxiv_2110_00237.sigmaReal_div_small_exp_neg_one_one`).
* Simultaneous sign changes for any finite subset $S \subseteq [-1, 1]$
  (`Papers.arxiv_2110_00237.infinite_simultaneous_sign_changes_Icc_neg_one_one`,
  `Papers.arxiv_2110_00237.infinite_simultaneous_sign_changes_strictMono`).

## Main declarations

* `Papers.arxiv_2110_00237.exists_apDivisorZeroStep`,
  `Papers.arxiv_2110_00237.apDivisorZeroSeq`,
  `Papers.arxiv_2110_00237.apDivisorZeroSeq_strictMono`,
  `Papers.arxiv_2110_00237.apDivisorZeroSeq_pos`,
  `Papers.arxiv_2110_00237.apDivisorZeroSeq_spec`:
  canonical witness sequence $(n_k)$ and its arithmetic specification.
* `Papers.arxiv_2110_00237.tendsto_sigmaReal_div_apDivisorZeroSeq_Icc_zero_one`,
  `Papers.arxiv_2110_00237.sigmaReal_div_small_exp_zero_one`: small-exponent divergence results
  on $[0, 1]$.
* `Papers.arxiv_2110_00237.tendsto_sigmaReal_div_apDivisorZeroSeq_Icc_neg_one_one`,
  `Papers.arxiv_2110_00237.sigmaReal_div_small_exp_neg_one_one`: extension to $[-1, 1]$.
* `Papers.arxiv_2110_00237.infinite_simultaneous_sign_changes_Icc_neg_one_one`,
  `Papers.arxiv_2110_00237.infinite_simultaneous_sign_changes_strictMono`: infinitely many
  simultaneous sign changes on finite subsets of $[-1, 1]$.

## Source correspondence

Section 2.2 of `main.tex` (`arXiv:2110.00237v1`, 2021-10-01):
* Condition `(A)` (equation (2.1), lines 152–155): standing hypotheses `0 < a`, `0 < c`,
  `a * d ≠ b * c`.
* Theorem 2.4 (lines 160–193):
  `Papers.arxiv_2110_00237.exists_apDivisorZeroStep`,
  `Papers.arxiv_2110_00237.apDivisorZeroSeq`,
  `Papers.arxiv_2110_00237.apDivisorZeroSeq_strictMono`,
  `Papers.arxiv_2110_00237.apDivisorZeroSeq_pos`,
  `Papers.arxiv_2110_00237.apDivisorZeroSeq_spec`,
  `Papers.arxiv_2110_00237.tendsto_sigmaReal_div_apDivisorZeroSeq_Icc_zero_one`,
  `Papers.arxiv_2110_00237.sigmaReal_div_small_exp_zero_one`.
* Theorem 2.5 (lines 196–212):
  `Papers.arxiv_2110_00237.tendsto_sigmaReal_div_apDivisorZeroSeq_Icc_neg_one_one`,
  `Papers.arxiv_2110_00237.sigmaReal_div_small_exp_neg_one_one`.
* Corollary 2.6 (lines 213–222):
  `Papers.arxiv_2110_00237.infinite_simultaneous_sign_changes_Icc_neg_one_one`,
  `Papers.arxiv_2110_00237.infinite_simultaneous_sign_changes_strictMono`.
-/

public section

namespace Papers.arxiv_2110_00237

open ArithmeticFunction

/-! ### Canonical Witness Sequence via Dirichlet's Theorem -/

section WitnessSequence

/-- Inductive existence step for the canonical small-exponent witness sequence: for any
`a, b, c, d : ℕ` with `0 < a`, `0 < c`, `a * d ≠ b * c`, and any `k M : ℕ`, there exists
`n > M` together with `δ, y, q : ℕ` satisfying `1 ≤ δ`, `δ ∣ |a * d - b * c|`, `q` prime,
`δ < q`, `1 ≤ y`, `a * n + b = δ * q`, and
`c * n + d = (∏ p ∈ Nat.primesLE k with p ∉ c.primeFactors, p) * y`. -/
theorem exists_apDivisorZeroStep (a b c d : ℕ) (ha : 0 < a) (hc : 0 < c)
    (hne : a * d ≠ b * c) (k M : ℕ) :
    ∃ n : ℕ, M < n ∧ ∃ δ y q : ℕ,
      1 ≤ δ ∧ δ ∣ Int.natAbs ((a : ℤ) * d - b * c) ∧ q.Prime ∧ δ < q ∧ 1 ≤ y ∧
        a * n + b = δ * q ∧
        c * n + d = (∏ p ∈ Nat.primesLE k with p ∉ c.primeFactors, p) * y := by
  let m : ℕ := ∏ p ∈ Nat.primesLE k with p ∉ c.primeFactors, p
  have hm_pos : 0 < m := Finset.prod_pos fun p hp ↦
    (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).pos
  have hm_cop : m.Coprime c := by
    refine Nat.Coprime.prod_left fun p hp ↦ ?_
    have hp_mem := Finset.mem_filter.mp hp
    have hp_pr : p.Prime := Nat.prime_of_mem_primesLE hp_mem.1
    refine hp_pr.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
    exact hp_mem.2 (Nat.mem_primeFactors.mpr ⟨hp_pr, hdvd, hc.ne'⟩)
  let n₀ : ℤ := -(d : ℤ) * Nat.gcdB m c
  let y₀ : ℤ := (d : ℤ) * Nat.gcdA m c
  have hbez : (c : ℤ) * n₀ - (m : ℤ) * y₀ = -(d : ℤ) := by
    have hgcd : (1 : ℤ) = (m : ℤ) * Nat.gcdA m c + (c : ℤ) * Nat.gcdB m c := by
      have h := Nat.gcd_eq_gcd_ab m c
      rw [hm_cop.gcd_eq_one, Nat.cast_one] at h
      exact h
    calc (c : ℤ) * n₀ - (m : ℤ) * y₀
        = -(d : ℤ) * ((m : ℤ) * Nat.gcdA m c + (c : ℤ) * Nat.gcdB m c) := by
          dsimp [n₀, y₀]
          ring
      _ = -(d : ℤ) * 1 := by rw [← hgcd]
      _ = -(d : ℤ) := mul_one _
  let δ : ℕ := Int.gcd ((a : ℤ) * n₀ + b) ((a : ℤ) * m)
  have hδ_dvd_lhs : (δ : ℤ) ∣ (a : ℤ) * n₀ + b := Int.gcd_dvd_left _ _
  have hδ_dvd_rhs : (δ : ℤ) ∣ (a : ℤ) * m := Int.gcd_dvd_right _ _
  have hcomb : (c : ℤ) * ((a : ℤ) * n₀ + b) - y₀ * ((a : ℤ) * m) = -((a : ℤ) * d - b * c) := by
    calc (c : ℤ) * ((a : ℤ) * n₀ + b) - y₀ * ((a : ℤ) * m)
        = (a : ℤ) * ((c : ℤ) * n₀ - (m : ℤ) * y₀) + (b : ℤ) * c := by ring
      _ = (a : ℤ) * (-(d : ℤ)) + (b : ℤ) * c := by rw [hbez]
      _ = -((a : ℤ) * d - b * c) := by ring
  have hδ_dvd_det : (δ : ℤ) ∣ (a : ℤ) * d - b * c := by
    have hdvd_neg : (δ : ℤ) ∣ -((a : ℤ) * d - b * c) := by
      rw [← hcomb]
      exact Int.dvd_sub (dvd_mul_of_dvd_right hδ_dvd_lhs _) (dvd_mul_of_dvd_right hδ_dvd_rhs _)
    exact Int.dvd_neg.mp hdvd_neg
  have hdet_ne : (a : ℤ) * d - b * c ≠ 0 := by
    intro h0
    apply hne
    rw [← Int.natCast_inj]
    push_cast
    exact sub_eq_zero.mp h0
  have hδ_dvd_abs : δ ∣ Int.natAbs ((a : ℤ) * d - b * c) := by
    rw [← Int.natCast_dvd]
    exact hδ_dvd_det
  have hδ_pos : 1 ≤ δ := by
    have hne0 : Int.natAbs ((a : ℤ) * d - b * c) ≠ 0 := Int.natAbs_ne_zero.mpr hdet_ne
    have hδ0 : δ ≠ 0 := fun h0 ↦ hne0 (zero_dvd_iff.mp (h0 ▸ hδ_dvd_abs))
    exact Nat.pos_of_ne_zero hδ0
  let A : ℤ := ((a : ℤ) * n₀ + b) / (δ : ℤ)
  let B : ℕ := (a * m) / δ
  have hδ_dvd_am : δ ∣ a * m := by
    rw [← Int.natCast_dvd_natCast]
    push_cast
    exact hδ_dvd_rhs
  have hB_mul : δ * B = a * m := Nat.mul_div_cancel' hδ_dvd_am
  have hB_pos : 0 < B := by
    by_contra! hB0
    have hB_eq : B = 0 := Nat.le_zero.mp hB0
    have ham_pos : 0 < a * m := Nat.mul_pos ha hm_pos
    rw [hB_eq, mul_zero] at hB_mul
    exact ham_pos.ne' hB_mul.symm
  have hA_mul : (δ : ℤ) * A = (a : ℤ) * n₀ + b := Int.mul_ediv_cancel' hδ_dvd_lhs
  have hB_cast : (B : ℤ) = ((a : ℤ) * m) / (δ : ℤ) := by
    have hcast : ((a * m : ℕ) : ℤ) = (a : ℤ) * m := by push_cast; rfl
    rw [← hcast]
    exact (Int.natCast_div (a * m) δ).symm
  have hAB_gcd : Int.gcd A (B : ℤ) = 1 := by
    rw [hB_cast]
    exact Int.gcd_ediv_gcd_ediv_gcd hδ_pos
  have hAB_cop : IsCoprime A (B : ℤ) := by
    refine ⟨A.gcdA B, A.gcdB B, ?_⟩
    have h := Int.gcd_eq_gcd_ab A (B : ℤ)
    rw [hAB_gcd, Nat.cast_one] at h
    linarith
  let T₀ : ℕ := max (Int.natAbs n₀ + M + 1) (Int.natAbs y₀ + 1)
  let N : ℕ := max δ (Int.natAbs A + B * T₀)
  obtain ⟨q, hq_gt, hq_pr, hq_mod⟩ :=
    Nat.forall_exists_prime_gt_and_zmodEq N hB_pos.ne' hAB_cop
  have hB_dvd_qA : (B : ℤ) ∣ (q : ℤ) - A := Int.modEq_iff_dvd.mp hq_mod.symm
  let t : ℤ := ((q : ℤ) - A) / (B : ℤ)
  have ht_mul : (B : ℤ) * t = (q : ℤ) - A := Int.mul_ediv_cancel' hB_dvd_qA
  have hq_eq : (q : ℤ) = A + (B : ℤ) * t := by linarith
  have hq_ge : (Int.natAbs A + B * T₀ : ℕ) ≤ q := (le_max_right δ _).trans hq_gt.le
  have ht_ge : (T₀ : ℤ) ≤ t := by
    have hA_le : A ≤ Int.natAbs A := Int.le_natAbs
    have hq_ge' : (Int.natAbs A : ℤ) + (B : ℤ) * T₀ ≤ (q : ℤ) := by
      exact_mod_cast hq_ge
    have hBt : (B : ℤ) * T₀ ≤ (B : ℤ) * t := by linarith
    have hB_z : (0 : ℤ) < (B : ℤ) := Int.natCast_pos.mpr hB_pos
    exact le_of_mul_le_mul_left hBt hB_z
  have ht_nonneg : 0 ≤ t := (Int.natCast_nonneg T₀).trans ht_ge
  have hn₀_neg : -(Int.natAbs n₀ : ℤ) ≤ n₀ := by omega
  have hy₀_neg : -(Int.natAbs y₀ : ℤ) ≤ y₀ := by omega
  have hn_gt : (M : ℤ) < n₀ + (m : ℤ) * t := by
    have hm_ge : (1 : ℤ) ≤ m := by exact_mod_cast hm_pos
    have hmt : t ≤ (m : ℤ) * t := le_mul_of_one_le_left ht_nonneg hm_ge
    have hT₀_n : (Int.natAbs n₀ + M + 1 : ℤ) ≤ T₀ := by
      exact_mod_cast le_max_left (Int.natAbs n₀ + M + 1) (Int.natAbs y₀ + 1)
    linarith
  have hy_ge : 1 ≤ y₀ + (c : ℤ) * t := by
    have hc_ge : (1 : ℤ) ≤ c := by exact_mod_cast hc
    have hct : t ≤ (c : ℤ) * t := le_mul_of_one_le_left ht_nonneg hc_ge
    have hT₀_y : (Int.natAbs y₀ + 1 : ℤ) ≤ T₀ := by
      exact_mod_cast le_max_right (Int.natAbs n₀ + M + 1) (Int.natAbs y₀ + 1)
    linarith
  let n : ℕ := (n₀ + (m : ℤ) * t).toNat
  let y : ℕ := (y₀ + (c : ℤ) * t).toNat
  have hn_cast : (n : ℤ) = n₀ + (m : ℤ) * t :=
    Int.toNat_of_nonneg (by linarith [Int.natCast_nonneg M])
  have hy_cast : (y : ℤ) = y₀ + (c : ℤ) * t := Int.toNat_of_nonneg (by linarith)
  have hMn : M < n := by
    rw [← Int.ofNat_lt, hn_cast]
    exact hn_gt
  have h1y : 1 ≤ y := by
    rw [← Int.ofNat_le, Nat.cast_one, hy_cast]
    exact hy_ge
  have hδ_lt_q : δ < q := (le_max_left δ _).trans_lt hq_gt
  have hanb : a * n + b = δ * q := by
    rw [← Int.natCast_inj]
    push_cast
    rw [hn_cast, hq_eq]
    have hB_z : (δ : ℤ) * B = (a : ℤ) * m := by
      exact_mod_cast hB_mul
    calc (a : ℤ) * (n₀ + (m : ℤ) * t) + b
        = ((a : ℤ) * n₀ + b) + ((a : ℤ) * m) * t := by ring
      _ = (δ : ℤ) * A + ((δ : ℤ) * B) * t := by rw [hA_mul, hB_z]
      _ = (δ : ℤ) * (A + (B : ℤ) * t) := by ring
  have hcnd : c * n + d = m * y := by
    rw [← Int.natCast_inj]
    push_cast
    rw [hn_cast, hy_cast]
    calc (c : ℤ) * (n₀ + (m : ℤ) * t) + d
        = ((c : ℤ) * n₀ - (m : ℤ) * y₀ + d) + (m : ℤ) * (y₀ + (c : ℤ) * t) := by ring
      _ = (m : ℤ) * (y₀ + (c : ℤ) * t) := by rw [hbez]; ring
  exact ⟨n, hMn, δ, y, q, hδ_pos, hδ_dvd_abs, hq_pr, hδ_lt_q, h1y, hanb, hcnd⟩

/-- Canonical strictly increasing sequence $(n_k)_{k \ge 0}$ of positive integers constructed via
Dirichlet's theorem on primes in arithmetic progressions, such that for each $k$,
$a n_k + b = \delta q$ with $\delta \mid |ad - bc|$, $q$ prime, $\delta < q$, and $c n_k + d$ is
divisible by every prime $p \le k$ not dividing $c$. -/
noncomputable def apDivisorZeroSeq (a b c d : ℕ) (ha : 0 < a) (hc : 0 < c)
    (hne : a * d ≠ b * c) : ℕ → ℕ
  | 0 => (exists_apDivisorZeroStep a b c d ha hc hne 0 0).choose
  | k + 1 =>
    (exists_apDivisorZeroStep a b c d ha hc hne (k + 1)
      (apDivisorZeroSeq a b c d ha hc hne k)).choose

private lemma apDivisorZeroSeq_step_prop (a b c d : ℕ) (ha : 0 < a) (hc : 0 < c)
    (hne : a * d ≠ b * c) : ∀ k : ℕ,
    (match k with
      | 0 => 0
      | k' + 1 => apDivisorZeroSeq a b c d ha hc hne k') <
        apDivisorZeroSeq a b c d ha hc hne k ∧
    ∃ δ y q : ℕ,
      1 ≤ δ ∧ δ ∣ Int.natAbs ((a : ℤ) * d - b * c) ∧ q.Prime ∧ δ < q ∧ 1 ≤ y ∧
        a * apDivisorZeroSeq a b c d ha hc hne k + b = δ * q ∧
        c * apDivisorZeroSeq a b c d ha hc hne k + d =
          (∏ p ∈ Nat.primesLE k with p ∉ c.primeFactors, p) * y
  | 0 => (exists_apDivisorZeroStep a b c d ha hc hne 0 0).choose_spec
  | k + 1 =>
    (exists_apDivisorZeroStep a b c d ha hc hne (k + 1)
      (apDivisorZeroSeq a b c d ha hc hne k)).choose_spec

/-- The canonical sequence `apDivisorZeroSeq` is strictly increasing. -/
theorem apDivisorZeroSeq_strictMono (a b c d : ℕ) (ha : 0 < a) (hc : 0 < c)
    (hne : a * d ≠ b * c) : StrictMono (apDivisorZeroSeq a b c d ha hc hne) :=
  strictMono_nat_of_lt_succ fun k ↦ (apDivisorZeroSeq_step_prop a b c d ha hc hne (k + 1)).1

/-- Every term of `apDivisorZeroSeq` is at least `1`. -/
theorem apDivisorZeroSeq_pos (a b c d : ℕ) (ha : 0 < a) (hc : 0 < c)
    (hne : a * d ≠ b * c) (k : ℕ) : 1 ≤ apDivisorZeroSeq a b c d ha hc hne k := by
  have h0 : 0 < apDivisorZeroSeq a b c d ha hc hne 0 :=
    (apDivisorZeroSeq_step_prop a b c d ha hc hne 0).1
  have hmono : apDivisorZeroSeq a b c d ha hc hne 0 ≤ apDivisorZeroSeq a b c d ha hc hne k :=
    (apDivisorZeroSeq_strictMono a b c d ha hc hne).monotone (Nat.zero_le k)
  omega

/-- Arithmetic factorization property of `apDivisorZeroSeq` at index `k`:
`a * n_k + b = δ * q` with `1 ≤ δ`, `δ ∣ |a * d - b * c|`, `q` prime, `δ < q`, and
`c * n_k + d = (∏ p ∈ primesLE k with p ∉ c.primeFactors, p) * y` with `1 ≤ y`. -/
theorem apDivisorZeroSeq_spec (a b c d : ℕ) (ha : 0 < a) (hc : 0 < c)
    (hne : a * d ≠ b * c) (k : ℕ) :
    ∃ δ y q : ℕ,
      1 ≤ δ ∧ δ ∣ Int.natAbs ((a : ℤ) * d - b * c) ∧ q.Prime ∧ δ < q ∧ 1 ≤ y ∧
        a * apDivisorZeroSeq a b c d ha hc hne k + b = δ * q ∧
        c * apDivisorZeroSeq a b c d ha hc hne k + d =
          (∏ p ∈ Nat.primesLE k with p ∉ c.primeFactors, p) * y :=
  (apDivisorZeroSeq_step_prop a b c d ha hc hne k).2

end WitnessSequence

/-! ### Small-Exponent Convergence on [0, 1] -/

section ZeroToOne

private lemma one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have ht0 : ∀ i ∈ t, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_nonneg : 0 ≤ ∑ i ∈ t, f i := Finset.sum_nonneg ht0
    rw [Finset.sum_insert hat, Finset.prod_insert hat]
    have ih' := ih ht0
    nlinarith

private lemma liminf_coe_eq_zero_of_subseq {f : ℕ → ℝ} (hf_nonneg : ∀ k, 0 ≤ f k)
    {n : ℕ → ℕ} (hn_mono : StrictMono n)
    (hlim : Filter.Tendsto (fun k ↦ f (n k)) Filter.atTop (nhds 0)) :
    Filter.liminf (fun k : ℕ ↦ (f k : EReal)) Filter.atTop = 0 := by
  have hge : (0 : EReal) ≤ Filter.liminf (fun k : ℕ ↦ (f k : EReal)) Filter.atTop :=
    Filter.le_liminf_of_le (by isBoundedDefault)
      (Filter.Eventually.of_forall fun k ↦ EReal.coe_nonneg.mpr (hf_nonneg k))
  have hcoe : Filter.Tendsto (fun k ↦ (f (n k) : EReal)) Filter.atTop (nhds (0 : EReal)) := by
    simpa only [EReal.coe_zero] using EReal.tendsto_coe.mpr hlim
  have hle : Filter.liminf (fun k : ℕ ↦ (f k : EReal)) Filter.atTop ≤ 0 := by
    calc Filter.liminf (fun k : ℕ ↦ (f k : EReal)) Filter.atTop
        ≤ Filter.liminf (fun k ↦ (f (n k) : EReal)) Filter.atTop :=
          Filter.Tendsto.liminf_le_liminf_comp (u := fun k ↦ (f k : EReal)) hn_mono.tendsto_atTop
      _ = 0 := hcoe.liminf_eq
  exact le_antisymm hle hge

private lemma limsup_coe_eq_top_of_subseq {f : ℕ → ℝ} {m : ℕ → ℕ} (hm_mono : StrictMono m)
    (hlim : Filter.Tendsto (fun k ↦ f (m k)) Filter.atTop Filter.atTop) :
    Filter.limsup (fun k : ℕ ↦ (f k : EReal)) Filter.atTop = ⊤ := by
  have hcoe : Filter.Tendsto (fun k ↦ (f (m k) : EReal)) Filter.atTop (nhds (⊤ : EReal)) :=
    EReal.tendsto_coe_nhds_top_iff.mpr hlim
  have hge : (⊤ : EReal) ≤ Filter.limsup (fun k : ℕ ↦ (f k : EReal)) Filter.atTop := by
    calc (⊤ : EReal)
        = Filter.limsup (fun k ↦ (f (m k) : EReal)) Filter.atTop := hcoe.limsup_eq.symm
      _ ≤ Filter.limsup (fun k ↦ (f k : EReal)) Filter.atTop :=
          Filter.Tendsto.limsup_comp_le_limsup (u := fun k ↦ (f k : EReal)) hm_mono.tendsto_atTop
  exact top_unique hge

private lemma tendsto_sigmaReal_div_atTop_of_subseq_tendsto_zero
    {a b c d : ℕ} (ha : 0 < a) (hc : 0 < c) {m : ℕ → ℕ} (hm_pos : ∀ k, 1 ≤ m k) {s : ℝ}
    (hrec_tend : Filter.Tendsto
      (fun k ↦ sigmaReal s (c * m k + d) / sigmaReal s (a * m k + b))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun k ↦ sigmaReal s (a * m k + b) / sigmaReal s (c * m k + d))
      Filter.atTop Filter.atTop := by
  have hrec_pos : ∀ k, 0 < sigmaReal s (c * m k + d) / sigmaReal s (a * m k + b) := by
    intro k
    have ha_ne : a * m k + b ≠ 0 := by have := Nat.mul_pos ha (hm_pos k); omega
    have hc_ne : c * m k + d ≠ 0 := by have := Nat.mul_pos hc (hm_pos k); omega
    exact div_pos (sigmaReal_pos s hc_ne) (sigmaReal_pos s ha_ne)
  have hwithin : Filter.Tendsto
      (fun k ↦ sigmaReal s (c * m k + d) / sigmaReal s (a * m k + b))
      Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hrec_tend
      (Filter.Eventually.of_forall hrec_pos)
  simpa only [Function.comp_def, inv_div] using tendsto_inv_nhdsGT_zero.comp hwithin

/-- For all `a, b, c, d : ℕ` with `0 < a`, `0 < c`, `a * d ≠ b * c`, and every `s ∈ [0, 1]`,
`sigmaReal s (a * apDivisorZeroSeq ... k + b) / sigmaReal s (c * apDivisorZeroSeq ... k + d)`
converges to `0` as `k → ∞`. -/
theorem tendsto_sigmaReal_div_apDivisorZeroSeq_Icc_zero_one
    (a b c d : ℕ) (ha : 0 < a) (hc : 0 < c) (hne : a * d ≠ b * c)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Filter.Tendsto
      (fun k ↦ sigmaReal s (a * apDivisorZeroSeq a b c d ha hc hne k + b) /
        sigmaReal s (c * apDivisorZeroSeq a b c d ha hc hne k + d))
      Filter.atTop (nhds 0) := by
  have hs0 : 0 ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  let n : ℕ → ℕ := apDivisorZeroSeq a b c d ha hc hne
  let detNat : ℕ := Int.natAbs ((a : ℤ) * d - b * c)
  have hdet_ne : detNat ≠ 0 := by
    apply Int.natAbs_ne_zero.mpr
    intro h0
    apply hne
    rw [← Int.natCast_inj]
    push_cast
    exact sub_eq_zero.mp h0
  let D : ℝ := 2 * (detNat.divisors.card : ℝ)
  let C_ratio : ℝ := (((a + b : ℕ) : ℝ) / (c : ℝ)) ^ s
  let S : ℕ → ℝ := fun k ↦ ∑ p ∈ Nat.primesLE k with p ∉ c.primeFactors, (p : ℝ)⁻¹
  have hS_tend : Filter.Tendsto S Filter.atTop Filter.atTop :=
    Nat.tendsto_sum_primesLE_filter_notMem_inv_atTop c.primeFactors
  have hinv_tend : Filter.Tendsto (fun k ↦ D * C_ratio * (1 + S k)⁻¹) Filter.atTop (nhds 0) := by
    have h1S : Filter.Tendsto (fun k ↦ 1 + S k) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left Filter.atTop 1 hS_tend
    have hinv : Filter.Tendsto (fun k ↦ (1 + S k)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp h1S
    simpa only [mul_zero] using hinv.const_mul (D * C_ratio)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv_tend
    (fun k ↦ div_nonneg (sigmaReal_nonneg _ _) (sigmaReal_nonneg _ _)) (fun k ↦ ?_)
  obtain ⟨δ, y, q, hδ_pos, hδ_dvd, hq_pr, hδ_lt_q, h1y, hanb, hcnd⟩ :=
    apDivisorZeroSeq_spec a b c d ha hc hne k
  have hnk_pos : 1 ≤ n k := apDivisorZeroSeq_pos a b c d ha hc hne k
  have hanb_ne : a * n k + b ≠ 0 := by
    have : 1 ≤ a * n k := Nat.mul_pos ha hnk_pos
    omega
  have hcnd_ne : c * n k + d ≠ 0 := by
    have : 1 ≤ c * n k := Nat.mul_pos hc hnk_pos
    omega
  have hanb_pos : (0 : ℝ) < ((a * n k + b : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hanb_ne)
  have hcnd_pos : (0 : ℝ) < ((c * n k + d : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcnd_ne)
  have hsig_c_pos : 0 < sigmaReal s (c * n k + d) := sigmaReal_pos s hcnd_ne
  have h1 : sigmaReal s (a * n k + b) / ((a * n k + b : ℕ) : ℝ) ^ s ≤ D := by
    have hcard := sigmaReal_div_rpow_le_card_divisors hs0 hanb_ne
    have hnot_dvd : ¬ q ∣ δ := Nat.not_dvd_of_pos_of_lt hδ_pos hδ_lt_q
    have hcop : δ.Coprime q := (hq_pr.coprime_iff_not_dvd.mpr hnot_dvd).symm
    have hcard_mul : ((δ * q).divisors.card : ℝ) = (δ.divisors.card : ℝ) * 2 := by
      have h0 := sigmaReal_mul_of_coprime 0 hcop
      rw [sigmaReal_zero_right, sigmaReal_zero_right, sigmaReal_prime 0 hq_pr,
        Real.rpow_zero] at h0
      norm_num at h0
      exact h0
    have hsub : δ.divisors ⊆ detNat.divisors := Nat.divisors_subset_of_dvd hdet_ne hδ_dvd
    have hδ_le : (δ.divisors.card : ℝ) ≤ (detNat.divisors.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    calc sigmaReal s (a * n k + b) / ((a * n k + b : ℕ) : ℝ) ^ s
        ≤ ((a * n k + b).divisors.card : ℝ) := hcard
      _ = ((δ * q).divisors.card : ℝ) := by rw [hanb]
      _ = (δ.divisors.card : ℝ) * 2 := hcard_mul
      _ ≤ (detNat.divisors.card : ℝ) * 2 := by linarith
      _ = D := by ring
  have h2 : (((a * n k + b : ℕ) : ℝ) / ((c * n k + d : ℕ) : ℝ)) ^ s ≤ C_ratio := by
    have hfrac : ((a * n k + b : ℕ) : ℝ) / ((c * n k + d : ℕ) : ℝ) ≤
        ((a + b : ℕ) : ℝ) / (c : ℝ) := by
      have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
      have hnat_mul : (a * n k + b) * c ≤ (a + b) * (c * n k + d) := by
        have hbc : b * c ≤ b * c * n k := Nat.le_mul_of_pos_right (b * c) hnk_pos
        calc (a * n k + b) * c
            = a * c * n k + b * c := by ring
          _ ≤ a * c * n k + b * c * n k + (a * d + b * d) := by omega
          _ = (a + b) * (c * n k + d) := by ring
      rw [div_le_div_iff₀ hcnd_pos hc_pos]
      exact_mod_cast hnat_mul
    exact Real.rpow_le_rpow (div_nonneg hanb_pos.le hcnd_pos.le) hfrac hs0
  have h3 : ((c * n k + d : ℕ) : ℝ) ^ s / sigmaReal s (c * n k + d) ≤ (1 + S k)⁻¹ := by
    let T : Finset ℕ := (Nat.primesLE k).filter (· ∉ c.primeFactors)
    let m : ℕ := ∏ p ∈ T, p
    have hm_pf : m.primeFactors = T :=
      Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
    have hm_sub : T ⊆ (c * n k + d).primeFactors := by
      rw [← hm_pf]
      exact Nat.primeFactors_mono (hcnd ▸ dvd_mul_right m y) hcnd_ne
    have hprod_le : ∏ p ∈ T, (1 + (p : ℝ)⁻¹) ≤
        sigmaReal s (c * n k + d) / ((c * n k + d : ℕ) : ℝ) ^ s := by
      calc ∏ p ∈ T, (1 + (p : ℝ)⁻¹)
          ≤ ∏ p ∈ T, (1 + (p : ℝ) ^ (-s)) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ ?_
            have hp1 : (1 : ℝ) ≤ (p : ℝ) :=
              Nat.one_le_cast.mpr (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).one_lt.le
            have hrpow : (p : ℝ) ^ (-1 : ℝ) ≤ (p : ℝ) ^ (-s) :=
              Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
            rw [Real.rpow_neg_one] at hrpow
            linarith
        _ ≤ ∏ p ∈ (c * n k + d).primeFactors, (1 + (p : ℝ) ^ (-s)) :=
            Finset.prod_le_prod_of_subset_of_one_le₀ hm_sub
              (fun _ _ ↦ by positivity)
              (fun p _ _ ↦ by
                have : 0 ≤ (p : ℝ) ^ (-s) := by positivity
                linarith)
        _ ≤ sigmaReal s (c * n k + d) / ((c * n k + d : ℕ) : ℝ) ^ s :=
            prod_primeFactors_one_add_rpow_neg_le_sigmaReal_div s hcnd_ne
    have h1S_le : 1 + S k ≤ sigmaReal s (c * n k + d) / ((c * n k + d : ℕ) : ℝ) ^ s :=
      (one_add_sum_le_prod_one_add T fun _ _ ↦ by positivity).trans hprod_le
    have hS_nonneg : 0 ≤ S k := Finset.sum_nonneg fun _ _ ↦ by positivity
    have h1S_pos : 0 < 1 + S k := by linarith
    have hinv_le := inv_anti₀ h1S_pos h1S_le
    rwa [inv_div] at hinv_le
  have hdecomp : sigmaReal s (a * n k + b) / sigmaReal s (c * n k + d) =
      (sigmaReal s (a * n k + b) / ((a * n k + b : ℕ) : ℝ) ^ s) *
        ((((a * n k + b : ℕ) : ℝ) / ((c * n k + d : ℕ) : ℝ)) ^ s) *
        (((c * n k + d : ℕ) : ℝ) ^ s / sigmaReal s (c * n k + d)) := by
    rw [Real.div_rpow hanb_pos.le hcnd_pos.le]
    have ha_rpow_ne : ((a * n k + b : ℕ) : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos hanb_pos s).ne'
    have hc_rpow_ne : ((c * n k + d : ℕ) : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos hcnd_pos s).ne'
    field_simp
  have h2_nonneg : 0 ≤ (((a * n k + b : ℕ) : ℝ) / ((c * n k + d : ℕ) : ℝ)) ^ s := by positivity
  have h3_nonneg : 0 ≤ ((c * n k + d : ℕ) : ℝ) ^ s / sigmaReal s (c * n k + d) :=
    div_nonneg (by positivity) hsig_c_pos.le
  have hD_nonneg : 0 ≤ D := by positivity
  have hC_nonneg : 0 ≤ C_ratio := by positivity
  rw [hdecomp]
  exact mul_le_mul (mul_le_mul h1 h2 h2_nonneg hD_nonneg) h3 h3_nonneg
    (mul_nonneg hD_nonneg hC_nonneg)

/-- For all `a, b, c, d : ℕ` with `0 < a`, `0 < c`, and `a * d ≠ b * c`:
(i) there exists a strictly increasing sequence `(n k)` of positive integers independent of `s`
such that `sigmaReal s (a * n k + b) / sigmaReal s (c * n k + d) → 0` for all `s ∈ [0, 1]`;
(ii) `liminf_{k → ∞} (sigmaReal s (a * k + b) / sigmaReal s (c * k + d)) = 0` in `EReal`;
(iii) `limsup_{k → ∞} (sigmaReal s (a * k + b) / sigmaReal s (c * k + d)) = ⊤` in `EReal`. -/
theorem sigmaReal_div_small_exp_zero_one
    (a b c d : ℕ) (ha : 0 < a) (hc : 0 < c) (hne : a * d ≠ b * c) :
    (∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k, 1 ≤ n k) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, Filter.Tendsto
        (fun k ↦ sigmaReal s (a * n k + b) / sigmaReal s (c * n k + d))
        Filter.atTop (nhds 0)) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1,
      Filter.liminf
        (fun k : ℕ ↦ ((sigmaReal s (a * k + b) / sigmaReal s (c * k + d) : ℝ) : EReal))
        Filter.atTop = 0) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1,
      Filter.limsup
        (fun k : ℕ ↦ ((sigmaReal s (a * k + b) / sigmaReal s (c * k + d) : ℝ) : EReal))
        Filter.atTop = ⊤) := by
  refine ⟨⟨apDivisorZeroSeq a b c d ha hc hne,
      apDivisorZeroSeq_strictMono a b c d ha hc hne,
      apDivisorZeroSeq_pos a b c d ha hc hne,
      fun s hs ↦ tendsto_sigmaReal_div_apDivisorZeroSeq_Icc_zero_one a b c d ha hc hne hs⟩,
    fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · exact liminf_coe_eq_zero_of_subseq
      (fun k ↦ div_nonneg (sigmaReal_nonneg _ _) (sigmaReal_nonneg _ _))
      (apDivisorZeroSeq_strictMono a b c d ha hc hne)
      (tendsto_sigmaReal_div_apDivisorZeroSeq_Icc_zero_one a b c d ha hc hne hs)
  · have hne' : c * b ≠ d * a := fun h ↦ hne (by linarith)
    have hinv_tend := tendsto_sigmaReal_div_atTop_of_subseq_tendsto_zero ha hc
      (apDivisorZeroSeq_pos c d a b hc ha hne')
      (tendsto_sigmaReal_div_apDivisorZeroSeq_Icc_zero_one c d a b hc ha hne' hs)
    exact limsup_coe_eq_top_of_subseq (apDivisorZeroSeq_strictMono c d a b hc ha hne') hinv_tend

end ZeroToOne

/-! ### Extension to [-1, 1] and Simultaneous Sign Changes -/

section NegOneToOne

/-- For all `a, b, c, d : ℕ` with `0 < a`, `0 < c`, `a * d ≠ b * c`, and every `s ∈ [-1, 1]`,
`sigmaReal s (a * apDivisorZeroSeq ... k + b) / sigmaReal s (c * apDivisorZeroSeq ... k + d)`
converges to `0` as `k → ∞`. -/
theorem tendsto_sigmaReal_div_apDivisorZeroSeq_Icc_neg_one_one
    (a b c d : ℕ) (ha : 0 < a) (hc : 0 < c) (hne : a * d ≠ b * c)
    {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    Filter.Tendsto
      (fun k ↦ sigmaReal s (a * apDivisorZeroSeq a b c d ha hc hne k + b) /
        sigmaReal s (c * apDivisorZeroSeq a b c d ha hc hne k + d))
      Filter.atTop (nhds 0) := by
  by_cases hs0 : 0 ≤ s
  · exact tendsto_sigmaReal_div_apDivisorZeroSeq_Icc_zero_one a b c d ha hc hne ⟨hs0, hs.2⟩
  · let r : ℝ := -s
    have hr_mem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hs.1]⟩
    have hr_tend :=
      tendsto_sigmaReal_div_apDivisorZeroSeq_Icc_zero_one a b c d ha hc hne hr_mem
    let C_bound : ℝ := (((c + d : ℕ) : ℝ) / (a : ℝ)) ^ r
    have hupper_tend : Filter.Tendsto
        (fun k ↦ (sigmaReal r (a * apDivisorZeroSeq a b c d ha hc hne k + b) /
          sigmaReal r (c * apDivisorZeroSeq a b c d ha hc hne k + d)) * C_bound)
        Filter.atTop (nhds 0) := by
      simpa only [zero_mul] using hr_tend.mul_const C_bound
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_tend
      (fun k ↦ div_nonneg (sigmaReal_nonneg _ _) (sigmaReal_nonneg _ _)) (fun k ↦ ?_)
    have hnk_pos : 1 ≤ apDivisorZeroSeq a b c d ha hc hne k :=
      apDivisorZeroSeq_pos a b c d ha hc hne k
    have hanb_ne : a * apDivisorZeroSeq a b c d ha hc hne k + b ≠ 0 := by
      have := Nat.mul_pos ha hnk_pos
      omega
    have hcnd_ne : c * apDivisorZeroSeq a b c d ha hc hne k + d ≠ 0 := by
      have := Nat.mul_pos hc hnk_pos
      omega
    have hanb_pos : (0 : ℝ) < ((a * apDivisorZeroSeq a b c d ha hc hne k + b : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hanb_ne)
    have hcnd_pos : (0 : ℝ) < ((c * apDivisorZeroSeq a b c d ha hc hne k + d : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcnd_ne)
    have hs_eq : s = -r := by ring
    have hsig_a : sigmaReal s (a * apDivisorZeroSeq a b c d ha hc hne k + b) =
        sigmaReal r (a * apDivisorZeroSeq a b c d ha hc hne k + b) /
          ((a * apDivisorZeroSeq a b c d ha hc hne k + b : ℕ) : ℝ) ^ r := by
      rw [hs_eq]
      exact sigmaReal_neg r hanb_ne
    have hsig_c : sigmaReal s (c * apDivisorZeroSeq a b c d ha hc hne k + d) =
        sigmaReal r (c * apDivisorZeroSeq a b c d ha hc hne k + d) /
          ((c * apDivisorZeroSeq a b c d ha hc hne k + d : ℕ) : ℝ) ^ r := by
      rw [hs_eq]
      exact sigmaReal_neg r hcnd_ne
    have hdiv_eq : sigmaReal s (a * apDivisorZeroSeq a b c d ha hc hne k + b) /
          sigmaReal s (c * apDivisorZeroSeq a b c d ha hc hne k + d) =
        (sigmaReal r (a * apDivisorZeroSeq a b c d ha hc hne k + b) /
          sigmaReal r (c * apDivisorZeroSeq a b c d ha hc hne k + d)) *
          (((c * apDivisorZeroSeq a b c d ha hc hne k + d : ℕ) : ℝ) /
            ((a * apDivisorZeroSeq a b c d ha hc hne k + b : ℕ) : ℝ)) ^ r := by
      rw [hsig_a, hsig_c, Real.div_rpow hcnd_pos.le hanb_pos.le]
      have ha_rpow_ne : ((a * apDivisorZeroSeq a b c d ha hc hne k + b : ℕ) : ℝ) ^ r ≠ 0 :=
        (Real.rpow_pos_of_pos hanb_pos r).ne'
      have hc_rpow_ne : ((c * apDivisorZeroSeq a b c d ha hc hne k + d : ℕ) : ℝ) ^ r ≠ 0 :=
        (Real.rpow_pos_of_pos hcnd_pos r).ne'
      have hsr_ne : sigmaReal r (c * apDivisorZeroSeq a b c d ha hc hne k + d) ≠ 0 :=
        (sigmaReal_pos r hcnd_ne).ne'
      field_simp
    have hfrac_le : ((c * apDivisorZeroSeq a b c d ha hc hne k + d : ℕ) : ℝ) /
        ((a * apDivisorZeroSeq a b c d ha hc hne k + b : ℕ) : ℝ) ≤
        ((c + d : ℕ) : ℝ) / (a : ℝ) := by
      have ha_pos_r : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
      have hnat_mul :
          (c * apDivisorZeroSeq a b c d ha hc hne k + d) * a ≤
            (c + d) * (a * apDivisorZeroSeq a b c d ha hc hne k + b) := by
        have hda : d * a ≤ d * a * apDivisorZeroSeq a b c d ha hc hne k :=
          Nat.le_mul_of_pos_right (d * a) hnk_pos
        calc (c * apDivisorZeroSeq a b c d ha hc hne k + d) * a
            = c * a * apDivisorZeroSeq a b c d ha hc hne k + d * a := by ring
          _ ≤ c * a * apDivisorZeroSeq a b c d ha hc hne k +
                d * a * apDivisorZeroSeq a b c d ha hc hne k + (c * b + d * b) := by omega
          _ = (c + d) * (a * apDivisorZeroSeq a b c d ha hc hne k + b) := by ring
      rw [div_le_div_iff₀ hanb_pos ha_pos_r]
      exact_mod_cast hnat_mul
    have hrpow_le : (((c * apDivisorZeroSeq a b c d ha hc hne k + d : ℕ) : ℝ) /
        ((a * apDivisorZeroSeq a b c d ha hc hne k + b : ℕ) : ℝ)) ^ r ≤ C_bound :=
      Real.rpow_le_rpow (div_nonneg hcnd_pos.le hanb_pos.le) hfrac_le hr_mem.1
    have hratio_nonneg : 0 ≤ sigmaReal r (a * apDivisorZeroSeq a b c d ha hc hne k + b) /
        sigmaReal r (c * apDivisorZeroSeq a b c d ha hc hne k + d) :=
      div_nonneg (sigmaReal_nonneg _ _) (sigmaReal_nonneg _ _)
    rw [hdiv_eq]
    exact mul_le_mul_of_nonneg_left hrpow_le hratio_nonneg

/-- Extension of the small-exponent theorem to `s ∈ [-1, 1]`:
(i) `apDivisorZeroSeq` yields convergence to `0` for every `s ∈ [-1, 1]`;
(ii) there exists a strictly increasing sequence `(m k)` of positive integers independent of `s`
such that `sigmaReal s (a * m k + b) / sigmaReal s (c * m k + d) → ∞` for every `s ∈ [-1, 1]`;
(iii) for every `s` with `|s| ≤ 1`, `liminf = 0` and `limsup = ⊤` in `EReal`. -/
theorem sigmaReal_div_small_exp_neg_one_one
    (a b c d : ℕ) (ha : 0 < a) (hc : 0 < c) (hne : a * d ≠ b * c) :
    (∀ s ∈ Set.Icc (-1 : ℝ) 1, Filter.Tendsto
      (fun k ↦ sigmaReal s (a * apDivisorZeroSeq a b c d ha hc hne k + b) /
        sigmaReal s (c * apDivisorZeroSeq a b c d ha hc hne k + d))
      Filter.atTop (nhds 0)) ∧
    (∃ m : ℕ → ℕ, StrictMono m ∧ (∀ k, 1 ≤ m k) ∧
      ∀ s ∈ Set.Icc (-1 : ℝ) 1, Filter.Tendsto
        (fun k ↦ sigmaReal s (a * m k + b) / sigmaReal s (c * m k + d))
        Filter.atTop Filter.atTop) ∧
    (∀ s : ℝ, |s| ≤ 1 →
      Filter.liminf
        (fun k : ℕ ↦ ((sigmaReal s (a * k + b) / sigmaReal s (c * k + d) : ℝ) : EReal))
        Filter.atTop = 0 ∧
      Filter.limsup
        (fun k : ℕ ↦ ((sigmaReal s (a * k + b) / sigmaReal s (c * k + d) : ℝ) : EReal))
        Filter.atTop = ⊤) := by
  have hne' : c * b ≠ d * a := fun h ↦ hne (by linarith)
  let m : ℕ → ℕ := apDivisorZeroSeq c d a b hc ha hne'
  have hm_mono : StrictMono m := apDivisorZeroSeq_strictMono c d a b hc ha hne'
  have hm_pos : ∀ k, 1 ≤ m k := apDivisorZeroSeq_pos c d a b hc ha hne'
  have hm_tend : ∀ s ∈ Set.Icc (-1 : ℝ) 1, Filter.Tendsto
      (fun k ↦ sigmaReal s (a * m k + b) / sigmaReal s (c * m k + d))
      Filter.atTop Filter.atTop := fun s hs ↦
    tendsto_sigmaReal_div_atTop_of_subseq_tendsto_zero ha hc hm_pos
      (tendsto_sigmaReal_div_apDivisorZeroSeq_Icc_neg_one_one c d a b hc ha hne' hs)
  refine ⟨fun s hs ↦ tendsto_sigmaReal_div_apDivisorZeroSeq_Icc_neg_one_one a b c d ha hc hne hs,
    ⟨m, hm_mono, hm_pos, hm_tend⟩, fun s hs ↦ ?_⟩
  have hs_mem : s ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hs
  refine ⟨liminf_coe_eq_zero_of_subseq
      (fun k ↦ div_nonneg (sigmaReal_nonneg _ _) (sigmaReal_nonneg _ _))
      (apDivisorZeroSeq_strictMono a b c d ha hc hne)
      (tendsto_sigmaReal_div_apDivisorZeroSeq_Icc_neg_one_one a b c d ha hc hne hs_mem),
    limsup_coe_eq_top_of_subseq hm_mono (hm_tend s hs_mem)⟩

private lemma infinite_simultaneous_lt_Icc_neg_one_one
    (a b c d : ℕ) (ha : 0 < a) (hc : 0 < c) (hne : a * d ≠ b * c)
    (S : Finset ℝ) (hS : ∀ s ∈ S, s ∈ Set.Icc (-1 : ℝ) 1) :
    {m : ℕ | 1 ≤ m ∧ ∀ s ∈ S, sigmaReal s (a * m + b) < sigmaReal s (c * m + d)}.Infinite := by
  let n : ℕ → ℕ := apDivisorZeroSeq a b c d ha hc hne
  have hev : ∀ᶠ k in Filter.atTop, ∀ s ∈ S,
      sigmaReal s (a * n k + b) / sigmaReal s (c * n k + d) < 1 := by
    rw [Finset.eventually_all]
    intro s hs
    have htend :=
      tendsto_sigmaReal_div_apDivisorZeroSeq_Icc_neg_one_one a b c d ha hc hne (hS s hs)
    exact (tendsto_order.1 htend).2 1 zero_lt_one
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
  refine Set.infinite_iff_exists_gt.mpr fun M ↦ ?_
  let k : ℕ := max K (M + 1)
  have hk_ge_K : K ≤ k := le_max_left K (M + 1)
  have hnk_pos : 1 ≤ n k := apDivisorZeroSeq_pos a b c d ha hc hne k
  have hnk_gt : M < n k := by
    have hid : k ≤ n k := (apDivisorZeroSeq_strictMono a b c d ha hc hne).id_le k
    have hMk : M + 1 ≤ k := le_max_right K (M + 1)
    omega
  refine ⟨n k, ⟨hnk_pos, fun s hs ↦ ?_⟩, hnk_gt⟩
  have hdiv_lt : sigmaReal s (a * n k + b) / sigmaReal s (c * n k + d) < 1 := hK k hk_ge_K s hs
  have hcnd_ne : c * n k + d ≠ 0 := by have := Nat.mul_pos hc hnk_pos; omega
  exact (div_lt_one (sigmaReal_pos s hcnd_ne)).mp hdiv_lt

/-- For all `a, b, c, d : ℕ` with `0 < a`, `0 < c`, `a * d ≠ b * c`, and every finite set
`S ⊆ [-1, 1]`, there are infinitely many positive integers `m` with
`σ_s(a * m + b) < σ_s(c * m + d)` for all `s ∈ S`, and infinitely many positive integers `n`
with `σ_s(a * n + b) > σ_s(c * n + d)` for all `s ∈ S`. -/
theorem infinite_simultaneous_sign_changes_Icc_neg_one_one
    (a b c d : ℕ) (ha : 0 < a) (hc : 0 < c) (hne : a * d ≠ b * c)
    (S : Finset ℝ) (hS : ∀ s ∈ S, s ∈ Set.Icc (-1 : ℝ) 1) :
    {m : ℕ | 1 ≤ m ∧ ∀ s ∈ S, sigmaReal s (a * m + b) < sigmaReal s (c * m + d)}.Infinite ∧
    {n : ℕ | 1 ≤ n ∧ ∀ s ∈ S, sigmaReal s (a * n + b) > sigmaReal s (c * n + d)}.Infinite := by
  have hne' : c * b ≠ d * a := fun h ↦ hne (by linarith)
  exact ⟨infinite_simultaneous_lt_Icc_neg_one_one a b c d ha hc hne S hS,
    infinite_simultaneous_lt_Icc_neg_one_one c d a b hc ha hne' S hS⟩

/-- Finite-chain specialization of simultaneous sign changes: for
`-1 ≤ s₀ < s₁ < ... < s_{l-1} ≤ 1` (`0 < l`) and `a, b, c, d : ℕ` with `0 < a`, `0 < c`,
`a * d ≠ b * c`, there are infinitely many positive integers `m` and `n` giving simultaneous `<`
and simultaneous `>` across all `s i`. -/
theorem infinite_simultaneous_sign_changes_strictMono
    (a b c d : ℕ) (ha : 0 < a) (hc : 0 < c) (hne : a * d ≠ b * c)
    (l : ℕ) (hl : 0 < l) (s : Fin l → ℝ) (hs_mono : StrictMono s)
    (hs_lo : -1 ≤ s ⟨0, hl⟩) (hs_hi : s ⟨l - 1, Nat.sub_lt hl one_pos⟩ ≤ 1) :
    {m : ℕ | 1 ≤ m ∧ ∀ i : Fin l,
      sigmaReal (s i) (a * m + b) < sigmaReal (s i) (c * m + d)}.Infinite ∧
    {n : ℕ | 1 ≤ n ∧ ∀ i : Fin l,
      sigmaReal (s i) (a * n + b) > sigmaReal (s i) (c * n + d)}.Infinite := by
  classical
  let S : Finset ℝ := Finset.univ.image s
  have hS : ∀ x ∈ S, x ∈ Set.Icc (-1 : ℝ) 1 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    have h0i : (⟨0, hl⟩ : Fin l) ≤ i := Fin.mk_le_mk.mpr (Nat.zero_le i.1)
    have hil : i ≤ ⟨l - 1, Nat.sub_lt hl one_pos⟩ := Fin.mk_le_mk.mpr (by omega)
    exact ⟨hs_lo.trans (hs_mono.monotone h0i), (hs_mono.monotone hil).trans hs_hi⟩
  obtain ⟨h_lt, h_gt⟩ := infinite_simultaneous_sign_changes_Icc_neg_one_one a b c d ha hc hne S hS
  refine ⟨h_lt.mono fun m hm ↦ ?_, h_gt.mono fun n hn ↦ ?_⟩
  · have hm' : 1 ≤ m ∧ ∀ x ∈ S, sigmaReal x (a * m + b) < sigmaReal x (c * m + d) := hm
    exact ⟨hm'.1, fun i ↦ hm'.2 (s i) (Finset.mem_image_of_mem s (Finset.mem_univ i))⟩
  · have hn' : 1 ≤ n ∧ ∀ x ∈ S, sigmaReal x (a * n + b) > sigmaReal x (c * n + d) := hn
    exact ⟨hn'.1, fun i ↦ hn'.2 (s i) (Finset.mem_image_of_mem s (Finset.mem_univ i))⟩

end NegOneToOne

end Papers.arxiv_2110_00237
