module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angeliki Koutsoukou-Argyraki, Wenda Li,
   Lawrence C. Paulson, "Irrationality and Transcendence Criteria for Infinite Series in
   Isabelle/HOL", arXiv:2101.05257, https://arxiv.org/abs/2101.05257, DOI:
   https://doi.org/10.1080/10586458.2021.1980465. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Operations
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2101_05257.PrimeAsymptotics

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Erdős–Straus Irrationality Criteria for Infinite Series

This module formalizes the Erdős–Straus (1974) irrationality criteria for infinite series
presented in Section 3 of Angeliki Koutsoukou-Argyraki, Wenda Li, and Lawrence C. Paulson,
*Irrationality and Transcendence Criteria for Infinite Series in Isabelle/HOL* (`arXiv:2101.05257`),
proved unconditionally under standard Lean axioms.

Built on the prime-asymptotic prerequisites in
`Papers.«arxiv-2101.05257».PrimeAsymptotics` (re-exported here), these results cover the
Erdős–Straus rationality characterization, its monotone-numerator-difference irrationality
corollary, and the prime-numerator irrationality theorem, together with an intended-domain witness
and a counterexample illustrating the sign slip in the informal proof sketch of the necessity
direction.

## Main declarations

- `summable_div_prod_of_tendsto_zero`: absolute convergence of
  $\sum b_n / \prod_{i \le n} \alpha_i$.
- `erdos_straus_thm_2_1`: rationality characterization for $\sum b_n / \prod_{i \le n} \alpha_i$.
- `sign_erratum_witness`: concrete arithmetic witness showing `+ R` vs `- R` for the tail.
- `erdos_straus_cor_2_10`: general irrationality criterion under
  $\lim_{n \to \infty} (b_{n+1} - b_n) / \alpha_n \le 0$ and $\liminf \alpha_n / b_n = 0$.
- `erdos_straus_thm_3_1`, `erdos_straus_thm_3_1_witness`: irrationality of
  $\sum p_n / \prod_{i \le n} \alpha_i$ and an explicit sequence satisfying its hypotheses.

## Source correspondence

- `main.tex`, Section 3 (`\label{thm:erdos_straus_thm_2.1}`):
  `summable_div_prod_of_tendsto_zero`, `erdos_straus_thm_2_1`.
- `main.tex`, Section 3 (Corollary 3.1 / Erdős–Straus Cor. 2.10):
  `erdos_straus_cor_2_10`.
- `main.tex`, Section 3 (`\label{thm:erdos_straus_thm_3.1}`):
  `erdos_straus_thm_3_1`, `erdos_straus_thm_3_1_witness`.
- `main.tex`, Section 3.2 (`\label{eq:RN_integer}`):
  `sign_erratum_witness`.

## Formalization notes

- In `main.tex`, Section 3.2, line 181 (`\label{eq:RN_integer}`),
  the proof sketch writes $(B b_N)/\alpha_N - R_N \in \mathbb{Z}$ for the tail sequence $R_n$
  satisfying $R_{n+1} = \alpha_n R_n - (B b_{n+1})/\alpha_{n+1}$ (`\label{eq:R_inductive}`) and
  $c_n - (B b_n)/\alpha_n = R_n$. With $R_n = (\prod_{i < n} \alpha_i) B \sum_{k > n} b_k /
  \prod_{i \le k} \alpha_i$, the integer quantity is $(B b_N)/\alpha_N + R_N$ rather than
  $(B b_N)/\alpha_N - R_N$, as demonstrated by `sign_erratum_witness` ($\alpha_n = n + 3$,
  $b_n = n + 2$, $B = 1$, $c_n = 1$, $N \ge 2$, which satisfy all Theorem 2.1 hypotheses, where
  $R_N = 1/(N + 3)$ and $(N + 2)/(N + 3) + 1/(N + 3) = 1 \in \mathbb{Z}$ while
  $(N + 2)/(N + 3) - 1/(N + 3) = (N + 1)/(N + 3) \notin \mathbb{Z}$).
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2101_05257

/-! ### Summability and Erdős–Straus Rationality Characterization -/

section RationalityCriterion

private noncomputable def prodAlpha (α : ℕ → ℤ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.Iic n, (α i : ℝ)

private lemma prodAlpha_pos {α : ℕ → ℤ} (hα_pos : ∀ n, 0 < α n) (n : ℕ) : 0 < prodAlpha α n :=
  Finset.prod_pos fun i _ ↦ Int.cast_pos.mpr (hα_pos i)

private lemma prodAlpha_ne_zero {α : ℕ → ℤ} (hα_pos : ∀ n, 0 < α n) (n : ℕ) : prodAlpha α n ≠ 0 :=
  (prodAlpha_pos hα_pos n).ne'

private lemma prodAlpha_succ {α : ℕ → ℤ} (n : ℕ) :
    prodAlpha α (n + 1) = prodAlpha α n * (α (n + 1) : ℝ) := by
  dsimp only [prodAlpha]
  have h : Finset.Iic (n + 1) = insert (n + 1) (Finset.Iic n) := by
    ext x; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
  rw [h, Finset.prod_insert (by simp), mul_comm]

private lemma prodAlpha_sub_one_mul {α : ℕ → ℤ} {n : ℕ} (hn : 1 ≤ n) :
    prodAlpha α (n - 1) * (α n : ℝ) = prodAlpha α n := by
  have h := prodAlpha_succ (α := α) (n - 1)
  rw [Nat.sub_add_cancel hn] at h
  exact h.symm

private lemma prodAlpha_ge_one {α : ℕ → ℤ} (hα_pos : ∀ n, 0 < α n) (n : ℕ) :
    1 ≤ prodAlpha α n := by
  dsimp only [prodAlpha]
  induction (Finset.Iic n) using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : (1 : ℝ) ≤ (α a : ℝ) := by exact_mod_cast (hα_pos a : (1 : ℤ) ≤ α a)
    exact one_le_mul_of_one_le_of_one_le ha1 ih

private lemma prodAlpha_ge_two_pow {α : ℕ → ℤ} (hα_pos : ∀ n, 0 < α n) {N : ℕ}
    (hN : ∀ n ≥ N, (2 : ℤ) ≤ α n) (m : ℕ) (hm : N ≤ m) :
    (2 : ℝ) ^ (m - N) ≤ prodAlpha α m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => rw [add_zero, pow_zero]; exact prodAlpha_ge_one hα_pos N
  | succ k ih =>
    rw [← add_assoc, prodAlpha_succ, pow_succ]
    have hα_ge2 : (2 : ℝ) ≤ (α (N + k + 1) : ℝ) := by exact_mod_cast hN (N + k + 1) (by omega)
    exact mul_le_mul (ih (by omega)) hα_ge2 zero_le_two (prodAlpha_pos hα_pos (N + k)).le

private lemma prodAlpha_tendsto_atTop {α : ℕ → ℤ} (hα_pos : ∀ n, 0 < α n)
    (hα_gt : ∀ᶠ n in atTop, 1 < α n) :
    Tendsto (prodAlpha α) atTop atTop := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hα_gt
  have hpow : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (m - N)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_sub_atTop_nat N)
  refine tendsto_atTop_mono (fun m ↦ ?_) hpow
  by_cases hm : N ≤ m
  · exact prodAlpha_ge_two_pow hα_pos (fun n hn ↦ hN n hn) m hm
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hm), pow_zero]
    exact prodAlpha_ge_one hα_pos m

/-- Summability of the Erdős–Straus series $\sum_{n=0}^\infty b_n / \prod_{i=0}^n \alpha_i$ under
the hypotheses $\alpha_n > 0$, $\alpha_n > 1$ eventually, and
$|b_n| / (\alpha_{n-1} \alpha_n) \to 0$. -/
theorem summable_div_prod_of_tendsto_zero (b α : ℕ → ℤ)
    (hα_pos : ∀ n, 0 < α n) (hα_gt : ∀ᶠ n in atTop, 1 < α n)
    (hlim : Tendsto (fun n ↦ |(b n : ℝ)| / ((α (n - 1) : ℝ) * α n)) atTop (𝓝 0)) :
    Summable (fun n ↦ (b n : ℝ) / ∏ i ∈ Finset.Iic n, (α i : ℝ)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hα_gt
  have hle1 : ∀ᶠ n in atTop, |(b n : ℝ)| / ((α (n - 1) : ℝ) * α n) ≤ 1 :=
    ((tendsto_order.mp hlim).2 1 one_pos).mono fun _ h ↦ h.le
  have hg : Summable (fun n : ℕ ↦ (2 : ℝ) ^ (N + 2) * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_norm_bounded_eventually_nat hg ?_
  filter_upwards [eventually_ge_atTop (N + 2), hle1] with n hn hratio
  change |(b n : ℝ) / prodAlpha α n| ≤ (2 : ℝ) ^ (N + 2) * (1 / 2 : ℝ) ^ n
  have hprod_eq : prodAlpha α n = prodAlpha α (n - 2) * ((α (n - 1) : ℝ) * (α n : ℝ)) := by
    have h1 := prodAlpha_sub_one_mul (α := α) (by omega : 1 ≤ n)
    have h2 := prodAlpha_sub_one_mul (α := α) (by omega : 1 ≤ n - 1)
    rw [show n - 1 - 1 = n - 2 by omega] at h2
    rw [← h1, ← h2, mul_assoc]
  have hα_prod_pos : 0 < (α (n - 1) : ℝ) * (α n : ℝ) :=
    mul_pos (Int.cast_pos.mpr (hα_pos _)) (Int.cast_pos.mpr (hα_pos _))
  have hb_le : |(b n : ℝ)| ≤ (α (n - 1) : ℝ) * (α n : ℝ) :=
    (div_le_one hα_prod_pos).mp hratio
  have hpow_ge : (2 : ℝ) ^ (n - 2 - N) ≤ prodAlpha α (n - 2) :=
    prodAlpha_ge_two_pow hα_pos (fun m hm ↦ hN m hm) (n - 2) (by omega)
  have hexp : (2 : ℝ) ^ (N + 2) * (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ (n - 2 - N) = 1 := by
    have hn_eq : (2 : ℝ) ^ n = (2 : ℝ) ^ (N + 2) * (2 : ℝ) ^ (n - 2 - N) := by
      rw [← pow_add, show N + 2 + (n - 2 - N) = n by omega]
    rw [show (1 / 2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ by rw [one_div, inv_pow], hn_eq]
    field_simp
  rw [abs_div, abs_of_pos (prodAlpha_pos hα_pos n), hprod_eq,
    div_le_iff₀ (mul_pos (prodAlpha_pos hα_pos (n - 2)) hα_prod_pos)]
  calc |(b n : ℝ)|
      ≤ (α (n - 1) : ℝ) * (α n : ℝ) := hb_le
    _ = ((2 : ℝ) ^ (N + 2) * (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ (n - 2 - N)) *
          ((α (n - 1) : ℝ) * (α n : ℝ)) := by rw [hexp, one_mul]
    _ ≤ ((2 : ℝ) ^ (N + 2) * (1 / 2 : ℝ) ^ n * prodAlpha α (n - 2)) *
          ((α (n - 1) : ℝ) * (α n : ℝ)) := by gcongr
    _ = (2 : ℝ) ^ (N + 2) * (1 / 2 : ℝ) ^ n *
          (prodAlpha α (n - 2) * ((α (n - 1) : ℝ) * (α n : ℝ))) := by ring

private noncomputable def tailSeq (b α : ℕ → ℤ) (B : ℤ) (n : ℕ) : ℝ :=
  prodAlpha α (n - 1) * (B : ℝ) * ∑' k : ℕ, (b (n + 1 + k) : ℝ) / prodAlpha α (n + 1 + k)

private def erdosStrausSeq (b α : ℕ → ℤ) (B cN : ℤ) (N : ℕ) : ℕ → ℤ
  | 0 => cN
  | k + 1 => erdosStrausSeq b α B cN N k * α (N + k) - B * b (N + k)

private lemma tailSeq_rec {b α : ℕ → ℤ} (hα_pos : ∀ n, 0 < α n)
    (hsumm : Summable (fun n ↦ (b n : ℝ) / prodAlpha α n)) (B : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    tailSeq b α B (n + 1) =
      (α n : ℝ) * tailSeq b α B n - (B * b (n + 1) : ℝ) / (α (n + 1) : ℝ) := by
  have hshift1 : Summable (fun k : ℕ ↦ (b (n + 1 + k) : ℝ) / prodAlpha α (n + 1 + k)) := by
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      (summable_nat_add_iff (n + 1)).2 hsumm
  have hsplit :
      (∑' k : ℕ, (b (n + 1 + k) : ℝ) / prodAlpha α (n + 1 + k)) =
        (b (n + 1) : ℝ) / prodAlpha α (n + 1) +
          ∑' k : ℕ, (b (n + 2 + k) : ℝ) / prodAlpha α (n + 2 + k) := by
    simpa [Nat.add_assoc, show ∀ k, n + 1 + (k + 1) = n + 2 + k by intro k; omega] using
      hshift1.tsum_eq_zero_add
  have hprod_n : prodAlpha α (n - 1) * (α n : ℝ) = prodAlpha α n := prodAlpha_sub_one_mul hn
  have hprod_n1 : prodAlpha α n * (α (n + 1) : ℝ) = prodAlpha α (n + 1) :=
    (prodAlpha_succ n).symm
  have hne_n : prodAlpha α n ≠ 0 := prodAlpha_ne_zero hα_pos n
  have hα_n1_ne : (α (n + 1) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (hα_pos (n + 1)).ne'
  dsimp only [tailSeq]
  rw [Nat.add_sub_cancel, show n + 1 + 1 = n + 2 by omega]
  calc prodAlpha α n * (B : ℝ) * ∑' k, (b (n + 2 + k) : ℝ) / prodAlpha α (n + 2 + k)
      = prodAlpha α n * (B : ℝ) *
          ((∑' k, (b (n + 1 + k) : ℝ) / prodAlpha α (n + 1 + k)) -
            (b (n + 1) : ℝ) / prodAlpha α (n + 1)) := by rw [hsplit, add_sub_cancel_left]
    _ = (α n : ℝ) * (prodAlpha α (n - 1) * (B : ℝ) *
          ∑' k, (b (n + 1 + k) : ℝ) / prodAlpha α (n + 1 + k)) -
          prodAlpha α n * (B : ℝ) * ((b (n + 1) : ℝ) / prodAlpha α (n + 1)) := by
        rw [← hprod_n]; ring
    _ = (α n : ℝ) * (prodAlpha α (n - 1) * (B : ℝ) *
          ∑' k, (b (n + 1 + k) : ℝ) / prodAlpha α (n + 1 + k)) -
          (B * b (n + 1) : ℝ) / (α (n + 1) : ℝ) := by
        congr 1; rw [← hprod_n1]; field_simp [hne_n, hα_n1_ne]

private lemma tailSeq_abs_bound {b α : ℕ → ℤ} (hα_pos : ∀ n, 0 < α n)
    (hα_gt : ∀ᶠ n in atTop, 1 < α n)
    (hlim : Tendsto (fun n ↦ |(b n : ℝ)| / ((α (n - 1) : ℝ) * α n)) atTop (𝓝 0))
    {B : ℤ} (hB : 0 < B) :
    ∀ᶠ n : ℕ in atTop, |tailSeq b α B n| < 1 / 4 := by
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hα_gt
  have hB_pos : (0 : ℝ) < (B : ℝ) := Int.cast_pos.mpr hB
  have hlim_eps : ∀ᶠ k in atTop, |(b k : ℝ)| / ((α (k - 1) : ℝ) * α k) ≤ 1 / (16 * (B : ℝ)) :=
    ((tendsto_order.mp hlim).2 (1 / (16 * (B : ℝ))) (by positivity)).mono fun _ h ↦ h.le
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hlim_eps
  filter_upwards [eventually_ge_atTop (max 1 (max N₁ N₂))] with n hn
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hnN₁ : N₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hnN₂ : N₂ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hg : Summable (fun k : ℕ ↦ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hterm_bound : ∀ k : ℕ,
      |prodAlpha α (n - 1) * (B : ℝ) * ((b (n + 1 + k) : ℝ) / prodAlpha α (n + 1 + k))| ≤
        (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ k := by
    intro k
    have hdisj : Disjoint (Finset.Iic (n - 1)) (Finset.Icc n (n + k - 1)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_Iic] at hx1
      rw [Finset.mem_Icc] at hx2
      omega
    have hunion : Finset.Iic (n - 1) ∪ Finset.Icc n (n + k - 1) = Finset.Iic (n + k - 1) := by
      ext x; simp only [Finset.mem_union, Finset.mem_Iic, Finset.mem_Icc]; omega
    have hprod_sub : prodAlpha α (n + 1 + k) =
        prodAlpha α (n - 1) * (∏ i ∈ Finset.Icc n (n + k - 1), (α i : ℝ)) *
          ((α (n + k) : ℝ) * (α (n + 1 + k) : ℝ)) := by
      have hm1 : prodAlpha α (n + k - 1) =
          prodAlpha α (n - 1) * ∏ i ∈ Finset.Icc n (n + k - 1), (α i : ℝ) := by
        dsimp only [prodAlpha]; rw [← hunion, Finset.prod_union hdisj]
      have hm2 := prodAlpha_sub_one_mul (α := α) (by omega : 1 ≤ n + k)
      have hm3 : prodAlpha α (n + 1 + k) = prodAlpha α (n + k) * (α (n + 1 + k) : ℝ) := by
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
          prodAlpha_succ (α := α) (n + k)
      rw [hm3, ← hm2, hm1]; ring
    have hpow_ge : (2 : ℝ) ^ k ≤ ∏ i ∈ Finset.Icc n (n + k - 1), (α i : ℝ) := by
      have hcard : (Finset.Icc n (n + k - 1)).card = k := by rw [Nat.card_Icc]; omega
      have hgen : ∀ s : Finset ℕ, (∀ i ∈ s, (2 : ℝ) ≤ (α i : ℝ)) →
          (2 : ℝ) ^ s.card ≤ ∏ i ∈ s, (α i : ℝ) := fun s hs ↦ by
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha]
          exact mul_le_mul (hs a (Finset.mem_insert_self a s))
            (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)) (by positivity)
            ((by norm_num : (0 : ℝ) ≤ 2).trans (hs a (Finset.mem_insert_self a s)))
      conv_lhs => rw [← hcard]
      exact hgen (Finset.Icc n (n + k - 1)) fun i hi ↦ by
        rw [Finset.mem_Icc] at hi; exact_mod_cast (hN₁ i (by omega) : (2 : ℤ) ≤ α i)
    have hα_pair_pos : 0 < (α (n + k) : ℝ) * (α (n + 1 + k) : ℝ) :=
      mul_pos (Int.cast_pos.mpr (hα_pos _)) (Int.cast_pos.mpr (hα_pos _))
    have hratio := hN₂ (n + 1 + k) (by omega)
    rw [show n + 1 + k - 1 = n + k by omega] at hratio
    have hb_bound : (B : ℝ) * |(b (n + 1 + k) : ℝ)| ≤
        ((α (n + k) : ℝ) * (α (n + 1 + k) : ℝ)) / 16 := by
      have h1 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hα_pair_pos).mp hratio) hB_pos.le
      calc (B : ℝ) * |(b (n + 1 + k) : ℝ)| = |(b (n + 1 + k) : ℝ)| * (B : ℝ) := mul_comm _ _
        _ ≤ (1 / (16 * (B : ℝ)) * ((α (n + k) : ℝ) * (α (n + 1 + k) : ℝ))) * (B : ℝ) := h1
        _ = ((α (n + k) : ℝ) * (α (n + 1 + k) : ℝ)) / 16 := by field_simp [hB_pos.ne']
    have hprod_Icc_pos : 0 < ∏ i ∈ Finset.Icc n (n + k - 1), (α i : ℝ) :=
      Finset.prod_pos fun i _ ↦ Int.cast_pos.mpr (hα_pos i)
    have hsim :
        prodAlpha α (n - 1) * (B : ℝ) * ((b (n + 1 + k) : ℝ) / prodAlpha α (n + 1 + k)) =
          ((B : ℝ) * (b (n + 1 + k) : ℝ)) /
            ((∏ i ∈ Finset.Icc n (n + k - 1), (α i : ℝ)) *
              ((α (n + k) : ℝ) * (α (n + 1 + k) : ℝ))) := by
      rw [hprod_sub]
      field_simp [prodAlpha_ne_zero hα_pos (n - 1), hprod_Icc_pos.ne', hα_pair_pos.ne']
    have hhalf : (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k = 1 / 16 := by
      rw [mul_assoc, ← mul_pow]; norm_num
    rw [hsim, abs_div, abs_mul, abs_of_pos hB_pos,
      abs_of_pos (mul_pos hprod_Icc_pos hα_pair_pos),
      div_le_iff₀ (mul_pos hprod_Icc_pos hα_pair_pos)]
    calc (B : ℝ) * |(b (n + 1 + k) : ℝ)|
        ≤ ((α (n + k) : ℝ) * (α (n + 1 + k) : ℝ)) / 16 := hb_bound
      _ = (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k *
            ((α (n + k) : ℝ) * (α (n + 1 + k) : ℝ)) := by rw [hhalf]; ring
      _ ≤ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ k * (∏ i ∈ Finset.Icc n (n + k - 1), (α i : ℝ)) *
            ((α (n + k) : ℝ) * (α (n + 1 + k) : ℝ)) := by gcongr
      _ = (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ k *
            ((∏ i ∈ Finset.Icc n (n + k - 1), (α i : ℝ)) *
              ((α (n + k) : ℝ) * (α (n + 1 + k) : ℝ))) := by ring
  have hnorm_sum :
      Summable (fun k : ℕ ↦
        ‖prodAlpha α (n - 1) * (B : ℝ) * ((b (n + 1 + k) : ℝ) / prodAlpha α (n + 1 + k))‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ by simpa only [Real.norm_eq_abs] using hterm_bound k) hg
  have hsumm0 : Summable (fun m ↦ (b m : ℝ) / prodAlpha α m) :=
    summable_div_prod_of_tendsto_zero b α hα_pos hα_gt hlim
  have hshift : Summable (fun k : ℕ ↦ (b (n + 1 + k) : ℝ) / prodAlpha α (n + 1 + k)) := by
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      (summable_nat_add_iff (n + 1)).2 hsumm0
  have hmul_sum :
      tailSeq b α B n =
        ∑' k : ℕ, prodAlpha α (n - 1) * (B : ℝ) *
          ((b (n + 1 + k) : ℝ) / prodAlpha α (n + 1 + k)) := by
    dsimp only [tailSeq]
    exact (hshift.tsum_mul_left (prodAlpha α (n - 1) * (B : ℝ))).symm
  have htsum_bound : |tailSeq b α B n| ≤ ∑' k : ℕ, (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ k := by
    rw [hmul_sum, ← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hnorm_sum).trans ?_
    exact hnorm_sum.tsum_le_tsum (fun k ↦ by simpa only [Real.norm_eq_abs] using hterm_bound k) hg
  have hgeom_val : ∑' k : ℕ, (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ k = 1 / 8 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  linarith

private lemma erdosStraus_thm_2_1_mp (b α : ℕ → ℤ)
    (hα_pos : ∀ n, 0 < α n) (hα_gt : ∀ᶠ n in atTop, 1 < α n)
    (hlim : Tendsto (fun n ↦ |(b n : ℝ)| / ((α (n - 1) : ℝ) * α n)) atTop (𝓝 0)) :
    (∑' n, (b n : ℝ) / prodAlpha α n) ∈ Set.range ((↑) : ℚ → ℝ) →
      ∃ B : ℤ, 0 < B ∧ ∃ c : ℕ → ℤ, ∀ᶠ n in atTop,
        B * b n = c n * α n - c (n + 1) ∧ |(c (n + 1) : ℝ)| < (α n : ℝ) / 2 := by
  have hsumm : Summable (fun n ↦ (b n : ℝ) / prodAlpha α n) :=
    summable_div_prod_of_tendsto_zero b α hα_pos hα_gt hlim
  rintro ⟨q, hq⟩
  have hq_pos_den : 0 < (q.den : ℤ) := Int.natCast_pos.mpr q.pos
  let B : ℤ := (q.den : ℤ)
  let A : ℤ := q.num
  have hBS : (B : ℝ) * (∑' n, (b n : ℝ) / prodAlpha α n) = (A : ℝ) := by
    rw [← hq]; dsimp only [B, A]; rw [Rat.cast_def]
    field_simp [Nat.cast_ne_zero.mpr q.den_nz]
    exact mul_comm _ _
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (tailSeq_abs_bound hα_pos hα_gt hlim hq_pos_den)
  let N : ℕ := max 1 N₁
  have hN_ge1 : 1 ≤ N := le_max_left 1 N₁
  have hsplit :
      (∑' n, (b n : ℝ) / prodAlpha α n) =
        (∑ k ∈ Finset.range N, (b k : ℝ) / prodAlpha α k) +
          (b N : ℝ) / prodAlpha α N +
          ∑' k, (b (N + 1 + k) : ℝ) / prodAlpha α (N + 1 + k) := by
    have h1 : (∑' n, (b n : ℝ) / prodAlpha α n) =
        (∑ k ∈ Finset.range N, (b k : ℝ) / prodAlpha α k) +
          ∑' k, (b (N + k) : ℝ) / prodAlpha α (N + k) := by
      simpa [Nat.add_comm] using (hsumm.sum_add_tsum_nat_add N).symm
    have hN_summ : Summable (fun k : ℕ ↦ (b (N + k) : ℝ) / prodAlpha α (N + k)) := by
      simpa [Nat.add_comm] using (summable_nat_add_iff N).2 hsumm
    have h2 := hN_summ.tsum_eq_zero_add
    simp only [add_zero] at h2
    have h2' :
        (∑' k, (b (N + k) : ℝ) / prodAlpha α (N + k)) =
          (b N : ℝ) / prodAlpha α N + ∑' k, (b (N + 1 + k) : ℝ) / prodAlpha α (N + 1 + k) := by
      rw [h2]; congr 1; refine tsum_congr fun k ↦ ?_; rw [Nat.add_assoc, Nat.add_comm 1 k]
    linarith
  have hint_pre :
      ∃ Z : ℤ, (Z : ℝ) = prodAlpha α (N - 1) * (B : ℝ) *
        ∑ k ∈ Finset.range N, (b k : ℝ) / prodAlpha α k := by
    have hterm : ∀ k ∈ Finset.range N, ∃ z : ℤ,
        (z : ℝ) = prodAlpha α (N - 1) * (B : ℝ) * ((b k : ℝ) / prodAlpha α k) := by
      intro k hk
      rw [Finset.mem_range] at hk
      let P_Z : ℕ → ℤ := fun m ↦ ∏ i ∈ Finset.Iic m, α i
      obtain ⟨d, hd⟩ := Finset.prod_dvd_prod_of_subset _ _ α
        (Finset.Iic_subset_Iic.mpr (by omega : k ≤ N - 1))
      refine ⟨d * B * b k, ?_⟩
      have hP_cast : ∀ m, prodAlpha α m = (P_Z m : ℝ) := fun m ↦ by
        dsimp only [prodAlpha, P_Z]; push_cast; rfl
      have hk_ne : (P_Z k : ℝ) ≠ 0 := by rw [← hP_cast]; exact prodAlpha_ne_zero hα_pos k
      have hd_eq : P_Z (N - 1) = P_Z k * d := hd
      rw [hP_cast (N - 1), hP_cast k, hd_eq]; push_cast; field_simp [hk_ne]
    choose z hz using hterm
    have hsum_z :
        prodAlpha α (N - 1) * (B : ℝ) * ∑ k ∈ Finset.range N, (b k : ℝ) / prodAlpha α k =
          ∑ k ∈ Finset.range N,
            if h : k ∈ Finset.range N then ((z k h : ℤ) : ℝ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      split_ifs; exact (hz k hk).symm
    refine ⟨∑ k ∈ Finset.range N, if h : k ∈ Finset.range N then z k h else 0, ?_⟩
    push_cast
    rw [hsum_z]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    split_ifs; rfl
  obtain ⟨Z_pre, hZ_pre⟩ := hint_pre
  let P_N1 : ℤ := ∏ i ∈ Finset.Iic (N - 1), α i
  have hP_N1 : (P_N1 : ℝ) = prodAlpha α (N - 1) := by dsimp only [P_N1, prodAlpha]; push_cast; rfl
  let cN : ℤ := P_N1 * A - Z_pre
  have hcN_eq : (cN : ℝ) = (B * b N : ℝ) / (α N : ℝ) + tailSeq b α B N := by
    have h1 : prodAlpha α (N - 1) * (α N : ℝ) = prodAlpha α N := prodAlpha_sub_one_mul hN_ge1
    have hmul :
        prodAlpha α (N - 1) * (B : ℝ) * (∑' n, (b n : ℝ) / prodAlpha α n) =
          prodAlpha α (N - 1) * (B : ℝ) * (∑ k ∈ Finset.range N, (b k : ℝ) / prodAlpha α k) +
            (B * b N : ℝ) / (α N : ℝ) + tailSeq b α B N := by
      rw [hsplit]; dsimp only [tailSeq]
      have hmid : prodAlpha α (N - 1) * (B : ℝ) * ((b N : ℝ) / prodAlpha α N) =
          (B * b N : ℝ) / (α N : ℝ) := by
        rw [← h1]
        field_simp [prodAlpha_ne_zero hα_pos (N - 1), Int.cast_ne_zero.mpr (hα_pos N).ne']
      linarith
    have hLHS :
        prodAlpha α (N - 1) * (B : ℝ) * (∑' n, (b n : ℝ) / prodAlpha α n) =
          (P_N1 : ℝ) * (A : ℝ) := by rw [mul_assoc, hBS, hP_N1]
    rw [hLHS, ← hZ_pre] at hmul
    dsimp only [cN]; push_cast; linarith
  let c : ℕ → ℤ := fun n ↦ if n < N then 0 else erdosStrausSeq b α B cN N (n - N)
  have hg_eq : ∀ k : ℕ,
      (erdosStrausSeq b α B cN N k : ℝ) - (B * b (N + k) : ℝ) / (α (N + k) : ℝ) =
        tailSeq b α B (N + k) := by
    intro k
    induction k with
    | zero => simp only [erdosStrausSeq, add_zero, hcN_eq]; ring
    | succ k ih =>
      have hrec := tailSeq_rec hα_pos hsumm B (by omega : 1 ≤ N + k)
      rw [show N + (k + 1) = N + k + 1 by omega, erdosStrausSeq]; push_cast
      have hαk_ne : (α (N + k) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (hα_pos (N + k)).ne'
      calc (erdosStrausSeq b α B cN N k : ℝ) * (α (N + k) : ℝ) -
            (B : ℝ) * (b (N + k) : ℝ) -
            ((B : ℝ) * (b (N + k + 1) : ℝ)) / (α (N + k + 1) : ℝ)
          = (α (N + k) : ℝ) *
                ((erdosStrausSeq b α B cN N k : ℝ) - (B * b (N + k) : ℝ) / (α (N + k) : ℝ)) -
              (B * b (N + k + 1) : ℝ) / (α (N + k + 1) : ℝ) := by field_simp [hαk_ne]
        _ = (α (N + k) : ℝ) * tailSeq b α B (N + k) -
              (B * b (N + k + 1) : ℝ) / (α (N + k + 1) : ℝ) := by rw [ih]
        _ = tailSeq b α B (N + k + 1) := hrec.symm
  refine ⟨B, hq_pos_den, c, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  have hc_n : c n = erdosStrausSeq b α B cN N (n - N) := by
    dsimp only [c]; exact ite_eq_right_iff.mpr fun h ↦ by omega
  have hc_succ : c (n + 1) = erdosStrausSeq b α B cN N (n - N + 1) := by
    dsimp only [c]
    rw [ite_eq_right_iff.mpr fun h ↦ by omega, show n + 1 - N = n - N + 1 by omega]
  have hrec_c : c (n + 1) = c n * α n - B * b n := by
    rw [hc_succ, hc_n, erdosStrausSeq, Nat.add_sub_cancel' hn]
  refine ⟨by linarith, ?_⟩
  have hgn := hg_eq (n - N); rw [Nat.add_sub_cancel' hn] at hgn
  have hc_real : (c (n + 1) : ℝ) = (α n : ℝ) * tailSeq b α B n := by
    rw [hrec_c]; push_cast
    have hαn_ne : (α n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (hα_pos n).ne'
    calc (c n : ℝ) * (α n : ℝ) - (B : ℝ) * (b n : ℝ)
        = (α n : ℝ) * ((erdosStrausSeq b α B cN N (n - N) : ℝ) -
            (B * b n : ℝ) / (α n : ℝ)) := by rw [hc_n]; field_simp [hαn_ne]
      _ = (α n : ℝ) * tailSeq b α B n := by rw [hgn]
  have htail : |tailSeq b α B n| < 1 / 4 := hN₁ n (le_trans (le_max_right 1 N₁) hn)
  have hαn_pos : (0 : ℝ) < (α n : ℝ) := Int.cast_pos.mpr (hα_pos n)
  rw [hc_real, abs_mul, abs_of_pos hαn_pos]; nlinarith

private lemma erdosStraus_thm_2_1_mpr (b α : ℕ → ℤ)
    (hα_pos : ∀ n, 0 < α n) (hα_gt : ∀ᶠ n in atTop, 1 < α n)
    (hlim : Tendsto (fun n ↦ |(b n : ℝ)| / ((α (n - 1) : ℝ) * α n)) atTop (𝓝 0)) :
    (∃ B : ℤ, 0 < B ∧ ∃ c : ℕ → ℤ, ∀ᶠ n in atTop,
        B * b n = c n * α n - c (n + 1) ∧ |(c (n + 1) : ℝ)| < (α n : ℝ) / 2) →
      (∑' n, (b n : ℝ) / prodAlpha α n) ∈ Set.range ((↑) : ℚ → ℝ) := by
  have hsumm : Summable (fun n ↦ (b n : ℝ) / prodAlpha α n) :=
    summable_div_prod_of_tendsto_zero b α hα_pos hα_gt hlim
  rintro ⟨B, hB, c, hbc⟩
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hbc
  let N : ℕ := max 1 N₁
  have hN_ge1 : 1 ≤ N := le_max_left 1 N₁
  have htelesc : ∀ k : ℕ,
      ∑ j ∈ Finset.range k, ((B : ℝ) * (b (N + j) : ℝ) / prodAlpha α (N + j)) =
        (c N : ℝ) / prodAlpha α (N - 1) - (c (N + k) : ℝ) / prodAlpha α (N + k - 1) := by
    intro k
    induction k with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, add_zero, sub_self]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      obtain ⟨hrec, _⟩ := hN₁ (N + k) (by omega)
      have hrec_r : (B : ℝ) * (b (N + k) : ℝ) =
          (c (N + k) : ℝ) * (α (N + k) : ℝ) - (c (N + k + 1) : ℝ) := by exact_mod_cast hrec
      have hprod_eq := prodAlpha_sub_one_mul (α := α) (by omega : 1 ≤ N + k)
      rw [show N + (k + 1) = N + k + 1 by omega, show N + k + 1 - 1 = N + k by omega]
      rw [hrec_r, ← hprod_eq]
      field_simp [prodAlpha_ne_zero hα_pos (N + k), prodAlpha_ne_zero hα_pos (N + k - 1),
        Int.cast_ne_zero.mpr (hα_pos (N + k)).ne']
      ring
  have hrem_zero :
      Tendsto (fun k : ℕ ↦ (c (N + k) : ℝ) / prodAlpha α (N + k - 1)) atTop (𝓝 0) := by
    have hbound : ∀ᶠ k : ℕ in atTop,
        |(c (N + k) : ℝ) / prodAlpha α (N + k - 1)| ≤ (2 * prodAlpha α (N + k - 2))⁻¹ := by
      filter_upwards [eventually_ge_atTop 2] with k hk
      obtain ⟨_, hcn⟩ := hN₁ (N + k - 1) (by omega)
      rw [show N + k - 1 + 1 = N + k by omega] at hcn
      have hprod_eq : prodAlpha α (N + k - 2) * (α (N + k - 1) : ℝ) =
          prodAlpha α (N + k - 1) := by
        have h := prodAlpha_sub_one_mul (α := α) (by omega : 1 ≤ N + k - 1)
        rwa [show N + k - 1 - 1 = N + k - 2 by omega] at h
      have hα_pos' : 0 < (α (N + k - 1) : ℝ) := Int.cast_pos.mpr (hα_pos _)
      have hpre_pos : 0 < prodAlpha α (N + k - 2) := prodAlpha_pos hα_pos _
      rw [abs_div, abs_of_pos (prodAlpha_pos hα_pos _), ← hprod_eq]
      calc |(c (N + k) : ℝ)| / (prodAlpha α (N + k - 2) * (α (N + k - 1) : ℝ))
          ≤ ((α (N + k - 1) : ℝ) / 2) / (prodAlpha α (N + k - 2) * (α (N + k - 1) : ℝ)) :=
            div_le_div_of_nonneg_right hcn.le (mul_pos hpre_pos hα_pos').le
        _ = (2 * prodAlpha α (N + k - 2))⁻¹ := by field_simp [hα_pos'.ne', hpre_pos.ne']
    have hshift_idx : Tendsto (fun k : ℕ ↦ N + k - 2) atTop atTop :=
      tendsto_atTop_atTop.mpr fun m ↦ ⟨m + 2, fun k hk ↦ by omega⟩
    have hinv_zero : Tendsto (fun k : ℕ ↦ (2 * prodAlpha α (N + k - 2))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (((prodAlpha_tendsto_atTop hα_pos hα_gt).comp hshift_idx).const_mul_atTop two_pos)
    exact squeeze_zero_norm' hbound hinv_zero
  have htail_lim :
      Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range k, (B : ℝ) * (b (N + j) : ℝ) / prodAlpha α (N + j))
        atTop (𝓝 ((c N : ℝ) / prodAlpha α (N - 1))) := by
    have hsub := (tendsto_const_nhds (x := (c N : ℝ) / prodAlpha α (N - 1))).sub hrem_zero
    rw [sub_zero] at hsub; exact hsub.congr fun k ↦ (htelesc k).symm
  have htail_summ : Summable (fun j : ℕ ↦ (B : ℝ) * (b (N + j) : ℝ) / prodAlpha α (N + j)) := by
    have h1 : Summable (fun j : ℕ ↦ (b (N + j) : ℝ) / prodAlpha α (N + j)) := by
      simpa [Nat.add_comm] using (summable_nat_add_iff N).2 hsumm
    simpa [mul_div_assoc] using h1.mul_left (B : ℝ)
  have htail_val :
      (∑' j : ℕ, (B : ℝ) * (b (N + j) : ℝ) / prodAlpha α (N + j)) =
        (c N : ℝ) / prodAlpha α (N - 1) :=
    tendsto_nhds_unique htail_summ.tendsto_sum_tsum_nat htail_lim
  have hB_sum :
      (B : ℝ) * (∑' n, (b n : ℝ) / prodAlpha α n) =
        (∑ k ∈ Finset.range N, (B : ℝ) * (b k : ℝ) / prodAlpha α k) +
          (c N : ℝ) / prodAlpha α (N - 1) := by
    have hsummB : Summable (fun n ↦ (B : ℝ) * (b n : ℝ) / prodAlpha α n) := by
      simpa [mul_div_assoc] using hsumm.mul_left (B : ℝ)
    have hsp := hsummB.sum_add_tsum_nat_add N
    simp only [Nat.add_comm _ N] at hsp
    rw [← hsumm.tsum_mul_left]; simp only [← mul_div_assoc]; rw [← hsp, htail_val]
  let q_tail : ℚ := (c N : ℚ) / ∏ i ∈ Finset.Iic (N - 1), (α i : ℚ)
  let q_pre : ℚ := ∑ k ∈ Finset.range N, (B : ℚ) * (b k : ℚ) / ∏ i ∈ Finset.Iic k, (α i : ℚ)
  refine ⟨(q_pre + q_tail) / (B : ℚ), ?_⟩
  have h_rat : (((q_pre + q_tail) / (B : ℚ) : ℚ) : ℝ) =
      ((∑ k ∈ Finset.range N, (B : ℝ) * (b k : ℝ) / prodAlpha α k) +
        (c N : ℝ) / prodAlpha α (N - 1)) / (B : ℝ) := by
    dsimp only [q_pre, q_tail, prodAlpha]; push_cast; rfl
  rw [h_rat, ← hB_sum, mul_div_cancel_left₀ _ (Int.cast_ne_zero.mpr hB.ne')]

/-- **Erdős–Straus rationality criterion**: under $\alpha_n > 0$, $\alpha_n > 1$ eventually, and
$|b_n| / (\alpha_{n-1} \alpha_n) \to 0$, the series
$\sum_{n=0}^\infty b_n / \prod_{i=0}^n \alpha_i$ is rational if and only if there exist $B > 0$
and an integer sequence $c_n$ such that eventually $B b_n = c_n \alpha_n - c_{n+1}$ and
$|c_{n+1}| < \alpha_n / 2$. -/
theorem erdos_straus_thm_2_1 (b α : ℕ → ℤ)
    (hα_pos : ∀ n, 0 < α n) (hα_gt : ∀ᶠ n in atTop, 1 < α n)
    (hlim : Tendsto (fun n ↦ |(b n : ℝ)| / ((α (n - 1) : ℝ) * α n)) atTop (𝓝 0)) :
    (∑' n, (b n : ℝ) / ∏ i ∈ Finset.Iic n, (α i : ℝ)) ∈ Set.range ((↑) : ℚ → ℝ) ↔
      ∃ B : ℤ, 0 < B ∧ ∃ c : ℕ → ℤ, ∀ᶠ n in atTop,
        B * b n = c n * α n - c (n + 1) ∧ |(c (n + 1) : ℝ)| < (α n : ℝ) / 2 :=
  ⟨erdosStraus_thm_2_1_mp b α hα_pos hα_gt hlim,
    erdosStraus_thm_2_1_mpr b α hα_pos hα_gt hlim⟩

private lemma prod_Iic_add_three (m : ℕ) :
    (∏ i ∈ Finset.Iic m, ((i : ℝ) + 3)) = ((m + 3).factorial : ℝ) / 2 := by
  induction m with
  | zero =>
    have h0 : Finset.Iic (0 : ℕ) = {0} := by ext x; simp
    rw [h0, Finset.prod_singleton]
    norm_num [Nat.factorial]
  | succ m ih =>
    have hIic : Finset.Iic (m + 1) = insert (m + 1) (Finset.Iic m) := by
      ext x; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
    rw [hIic, Finset.prod_insert (by simp), ih, show m + 1 + 3 = (m + 3) + 1 by omega,
      Nat.factorial_succ (m + 3)]
    push_cast
    ring

private lemma tsum_erratum_tail (m : ℕ) :
    (∑' k : ℕ, (((m + 1 + k : ℕ) : ℝ) + 2) / ∏ i ∈ Finset.Iic (m + 1 + k), ((i : ℝ) + 3)) =
      2 / ((m + 3).factorial : ℝ) := by
  let f : ℕ → ℝ := fun k ↦
    (((m + 1 + k : ℕ) : ℝ) + 2) / ∏ i ∈ Finset.Iic (m + 1 + k), ((i : ℝ) + 3)
  let g : ℕ → ℝ := fun k ↦ 2 / ((m + k + 3).factorial : ℝ)
  have hf_eq : ∀ k : ℕ, f k = g k - g (k + 1) := fun k ↦ by
    dsimp only [f, g]
    rw [prod_Iic_add_three (m + 1 + k), show m + 1 + k + 3 = m + k + 4 by omega,
      show m + (k + 1) + 3 = m + k + 4 by omega, Nat.factorial_succ (m + k + 3)]
    have hfac_ne : ((m + k + 3).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast
    field_simp [hfac_ne, show (m : ℝ) + (k : ℝ) + 3 + 1 ≠ 0 by positivity]
    ring
  have hpart : ∀ K : ℕ, ∑ k ∈ Finset.range K, f k = g 0 - g K := fun K ↦ by
    induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ, ih, hf_eq K]; ring
  have hf_nn : ∀ k : ℕ, 0 ≤ f k := fun k ↦ by
    dsimp only [f]; rw [prod_Iic_add_three]; positivity
  have hle : ∀ K : ℕ, ∑ k ∈ Finset.range K, f k ≤ g 0 := fun K ↦ by
    rw [hpart K]
    have hgK : 0 ≤ g K := by dsimp only [g]; positivity
    linarith
  have hsumm : Summable f := summable_of_sum_range_le hf_nn hle
  have hg_tendsto : Tendsto g atTop (𝓝 0) := by
    have hinv : Tendsto (fun K : ℕ ↦ (2 : ℝ) / (K : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
      (Eventually.of_forall fun K ↦ by dsimp only [g]; positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    dsimp only [g]
    have hK_le : K ≤ (m + K + 3).factorial :=
      (by omega : K ≤ m + K + 3).trans (Nat.self_le_factorial _)
    exact div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hK) (by exact_mod_cast hK_le)
  have hsum_tendsto : Tendsto (fun K ↦ ∑ k ∈ Finset.range K, f k) atTop (𝓝 (g 0)) := by
    have h1 := (tendsto_const_nhds (x := g 0)).sub hg_tendsto
    rw [sub_zero] at h1
    exact h1.congr fun K ↦ (hpart K).symm
  have hres := tendsto_nhds_unique hsumm.tendsto_sum_tsum_nat hsum_tendsto
  simpa only [f, g, add_zero] using hres

/-- Concrete arithmetic witness showing that for $\alpha_n = n + 3$, $b_n = n + 2$, $B = 1$,
$c_n = 1$, and $N \ge 2$ (which satisfy all rationality-criterion hypotheses), the tail
$R_m = \bigl(\prod_{i < m} \alpha_i\bigr) B \sum_{k > m} b_k / \prod_{i \le k} \alpha_i$
satisfies $R_N = 1/(N + 3)$, $|R_N| < 1/4$, $c_N - (B b_N)/\alpha_N = R_N$, and
$R_{N+1} = \alpha_N R_N - (B b_{N+1})/\alpha_{N+1}$, with $(B b_N)/\alpha_N + R_N = 1 \in
\mathbb{Z}$ whereas $(B b_N)/\alpha_N - R_N = (N + 1)/(N + 3) \notin \mathbb{Z}$. -/
theorem sign_erratum_witness (N : ℕ) (hN : 2 ≤ N) :
    let α : ℕ → ℤ := fun n ↦ (n : ℤ) + 3
    let b : ℕ → ℤ := fun n ↦ (n : ℤ) + 2
    let B : ℤ := 1
    let c : ℕ → ℤ := fun _ ↦ 1
    let R : ℕ → ℝ := fun m ↦
      (∏ i ∈ Finset.Iic (m - 1), (α i : ℝ)) * (B : ℝ) *
        ∑' k, (b (m + 1 + k) : ℝ) / ∏ i ∈ Finset.Iic (m + 1 + k), (α i : ℝ)
    ((∀ n, 0 < α n) ∧ (∀ᶠ n in atTop, 1 < α n) ∧
        Tendsto (fun n ↦ |(b n : ℝ)| / ((α (n - 1) : ℝ) * α n)) atTop (𝓝 0)) ∧
      (R N = 1 / ((N : ℝ) + 3) ∧ |R N| < 1 / 4) ∧
      ((B * b N : ℝ) / (α N : ℝ) + R N = 1 ∧
        ((B * b N : ℝ) / (α N : ℝ) + R N) ∈ Set.range ((↑) : ℤ → ℝ)) ∧
      ((B * b N : ℝ) / (α N : ℝ) - R N = ((N : ℝ) + 1) / ((N : ℝ) + 3) ∧
        ((B * b N : ℝ) / (α N : ℝ) - R N) ∉ Set.range ((↑) : ℤ → ℝ)) ∧
      (c N : ℝ) - (B * b N : ℝ) / (α N : ℝ) = R N ∧
      (α N : ℝ) * R N - (B * b (N + 1) : ℝ) / (α (N + 1) : ℝ) = R (N + 1) ∧
      (B * b N = c N * α N - c (N + 1) ∧ |(c (N + 1) : ℝ)| < (α N : ℝ) / 2) := by
  intro α b B c R
  have hα_pos : ∀ n, 0 < α n := fun n ↦ by dsimp only [α]; omega
  have hα_gt : ∀ᶠ n in atTop, 1 < α n := Eventually.of_forall fun n ↦ by dsimp only [α]; omega
  have hlim : Tendsto (fun n ↦ |(b n : ℝ)| / ((α (n - 1) : ℝ) * α n)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 3)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsub : (((n - 1 : ℕ) : ℤ) + 3 : ℝ) = (n : ℝ) + 2 := by
      have : ((n - 1 : ℕ) : ℝ) + 3 = (n : ℝ) + 2 := by
        rw [Nat.cast_sub hn, Nat.cast_one]; ring
      simpa [Int.cast_add, Int.cast_natCast] using this
    dsimp only [b, α]
    push_cast
    rw [Nat.cast_sub hn, Nat.cast_one, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have hsub_r : (n : ℝ) - 1 + 3 = (n : ℝ) + 2 := by ring
    rw [hsub_r]
    field_simp [hn2]
  have hR_val : ∀ m : ℕ, 1 ≤ m → R m = 1 / ((m : ℝ) + 3) := fun m hm ↦ by
    dsimp only [R, α, b, B]
    have hpre : (∏ i ∈ Finset.Iic (m - 1), (((i : ℤ) + 3 : ℤ) : ℝ)) =
        ((m + 2).factorial : ℝ) / 2 := by
      have h1 := prod_Iic_add_three (m - 1)
      rw [show m - 1 + 3 = m + 2 by omega] at h1
      simpa only [Int.cast_add, Int.cast_natCast, Int.cast_ofNat] using h1
    have hsum :
        (∑' k : ℕ, (((m + 1 + k : ℕ) : ℤ) + 2 : ℝ) /
            ∏ i ∈ Finset.Iic (m + 1 + k), (((i : ℤ) + 3 : ℤ) : ℝ)) =
          2 / ((m + 3).factorial : ℝ) := by
      simpa only [Int.cast_add, Int.cast_natCast, Int.cast_ofNat] using tsum_erratum_tail m
    rw [show (∏ i ∈ Finset.Iic (m - 1), (((i : ℤ) + 3 : ℤ) : ℝ)) =
        ((m + 2).factorial : ℝ) / 2 from hpre, Int.cast_one, mul_one]
    have hsum' :
        (∑' k : ℕ, ((((m + 1 + k : ℕ) : ℤ) + 2 : ℤ) : ℝ) /
            ∏ i ∈ Finset.Iic (m + 1 + k), (((i : ℤ) + 3 : ℤ) : ℝ)) =
          2 / ((m + 3).factorial : ℝ) := by
      simpa only [Int.cast_add, Int.cast_natCast, Int.cast_ofNat] using tsum_erratum_tail m
    rw [hsum', show m + 3 = (m + 2) + 1 by omega, Nat.factorial_succ (m + 2)]
    have hfac_ne : ((m + 2).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast
    field_simp [hfac_ne, show (m : ℝ) + 2 + 1 ≠ 0 by positivity]
    ring
  have hRN : R N = 1 / ((N : ℝ) + 3) := hR_val N (by omega)
  have hRN1 : R (N + 1) = 1 / ((N : ℝ) + 4) := by
    have h := hR_val (N + 1) (by omega)
    push_cast at h
    rwa [show (N : ℝ) + 1 + 3 = (N : ℝ) + 4 by ring] at h
  have hN3_pos : (0 : ℝ) < (N : ℝ) + 3 := by positivity
  have hR_abs : |R N| < 1 / 4 := by
    rw [hRN, abs_of_pos (div_pos one_pos hN3_pos), div_lt_div_iff₀ hN3_pos (by norm_num)]
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hplus : (B * b N : ℝ) / (α N : ℝ) + R N = 1 := by
    rw [hRN]; dsimp only [B, b, α]; push_cast; field_simp [hN3_pos.ne']; ring
  have hminus : (B * b N : ℝ) / (α N : ℝ) - R N = ((N : ℝ) + 1) / ((N : ℝ) + 3) := by
    rw [hRN]; dsimp only [B, b, α]; push_cast; field_simp [hN3_pos.ne']; ring
  have hnot_int : (((N : ℝ) + 1) / ((N : ℝ) + 3)) ∉ Set.range ((↑) : ℤ → ℝ) := by
    rintro ⟨z, hz⟩
    have h1 : (z : ℝ) * ((N : ℝ) + 3) = (N : ℝ) + 1 := by
      rw [hz, div_mul_cancel₀ _ hN3_pos.ne']
    have h2 : z * ((N : ℤ) + 3) = (N : ℤ) + 1 := by exact_mod_cast h1
    have h3 : 0 < z * ((N : ℤ) + 3) := by omega
    have h4 : z * ((N : ℤ) + 3) < (N : ℤ) + 3 := by omega
    by_cases hz0 : z ≤ 0
    · have : z * ((N : ℤ) + 3) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hz0 (by omega)
      omega
    · have : (N : ℤ) + 3 ≤ z * ((N : ℤ) + 3) := le_mul_of_one_le_left (by omega) (by omega)
      omega
  have hrec_R : (α N : ℝ) * R N - (B * b (N + 1) : ℝ) / (α (N + 1) : ℝ) = R (N + 1) := by
    rw [hRN, hRN1]; dsimp only [α, B, b]; push_cast
    have hN4_pos : (0 : ℝ) < (N : ℝ) + 4 := by positivity
    field_simp [hN3_pos.ne', hN4_pos.ne']; ring
  have hrec_c : B * b N = c N * α N - c (N + 1) := by
    dsimp only [B, b, c, α]; ring
  have hcn1_lt : |(c (N + 1) : ℝ)| < (α N : ℝ) / 2 := by
    dsimp only [c, α]; push_cast
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    rw [abs_of_pos one_pos]; linarith
  refine ⟨⟨hα_pos, hα_gt, hlim⟩, ⟨hRN, hR_abs⟩, ⟨hplus, ⟨1, by simp [hplus]⟩⟩,
    ⟨hminus, by rwa [hminus]⟩, ?_, hrec_R, ⟨hrec_c, hcn1_lt⟩⟩
  rw [hRN]; dsimp only [c, B, b, α]; push_cast; field_simp [hN3_pos.ne']; ring

end RationalityCriterion

/-! ### Erdős–Straus Irrationality Criteria -/

section IrrationalityCriteria

private lemma frequently_lt_of_ereal_liminf_eq_zero {u : ℕ → ℝ}
    (h : Filter.liminf (fun n ↦ (u n : EReal)) atTop = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ n in atTop, u n < ε := by
  have hlt : Filter.liminf (fun n ↦ (u n : EReal)) atTop < (ε : EReal) := by
    rw [h]; exact EReal.coe_pos.mpr hε
  have hfreq := Filter.frequently_lt_of_liminf_lt (u := fun n ↦ (u n : EReal))
    (f := atTop) (IsBounded.isCobounded_ge (by isBoundedDefault)) hlt
  exact hfreq.mono fun _ hn ↦ EReal.coe_lt_coe_iff.mp hn

private lemma erdosStraus_c_nonneg {B αn bn cn cn1 : ℤ} (hB : 0 < B) (hα : 0 < αn)
    (hb : 0 < bn) (hrec : B * bn = cn * αn - cn1) (hcn1 : |(cn1 : ℝ)| < (αn : ℝ) / 2) :
    0 ≤ cn := by
  have hα_pos : (0 : ℝ) < (αn : ℝ) := Int.cast_pos.mpr hα
  have hBb_pos : (0 : ℝ) < (B * bn : ℝ) := by exact_mod_cast mul_pos hB hb
  have hc_next_gt : -((αn : ℝ) / 2) < (cn1 : ℝ) := (abs_lt.mp hcn1).1
  have hrec_r : (B * bn : ℝ) = (cn : ℝ) * (αn : ℝ) - (cn1 : ℝ) := by exact_mod_cast hrec
  have hc_gt_half : -(1 / 2 : ℝ) < (cn : ℝ) := by nlinarith
  have hc_gt_neg1 : (-1 : ℤ) < cn := by
    by_contra! hle
    have : (cn : ℝ) ≤ -1 := by exact_mod_cast hle
    linarith
  omega

private lemma erdosStraus_diff_gt_of_lt {B αn αn1 bn bn1 cn cn1 cn2 : ℤ}
    (hαn : 0 < αn) (hα_mono : αn ≤ αn1) (hcn_nn : 0 ≤ cn) (hlt : cn < cn1)
    (hrec_n : B * bn = cn * αn - cn1) (hrec_n1 : B * bn1 = cn1 * αn1 - cn2)
    (hcn2 : |(cn2 : ℝ)| < (αn1 : ℝ) / 2) :
    (αn : ℝ) / 2 < (B * bn1 : ℝ) - (B * bn : ℝ) := by
  have hαn_pos : (0 : ℝ) < (αn : ℝ) := Int.cast_pos.mpr hαn
  have hα_le : (αn : ℝ) ≤ (αn1 : ℝ) := by exact_mod_cast hα_mono
  have hcn1_pos : (1 : ℝ) ≤ (cn1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ cn1)
  have hc2_lt : (cn2 : ℝ) < (αn1 : ℝ) / 2 := (abs_lt.mp hcn2).2
  have hbn_r : (B * bn : ℝ) = (cn : ℝ) * (αn : ℝ) - (cn1 : ℝ) := by exact_mod_cast hrec_n
  have hbn1_r : (B * bn1 : ℝ) = (cn1 : ℝ) * (αn1 : ℝ) - (cn2 : ℝ) := by exact_mod_cast hrec_n1
  have hbn1_gt : ((cn1 : ℝ) - 1 / 2) * (αn : ℝ) < (B * bn1 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hα_le (by linarith : (0 : ℝ) ≤ (cn1 : ℝ) - 1 / 2)
    linarith
  have hbn_lt : (B * bn : ℝ) < (cn : ℝ) * (αn : ℝ) := by linarith
  have hle_diff : (1 / 2 : ℝ) ≤ (cn1 : ℝ) - (cn : ℝ) - 1 / 2 := by
    have : (cn : ℝ) + 1 ≤ (cn1 : ℝ) := by exact_mod_cast (by omega : cn + 1 ≤ cn1)
    linarith
  calc (αn : ℝ) / 2
      = (1 / 2 : ℝ) * (αn : ℝ) := by ring
    _ ≤ ((cn1 : ℝ) - (cn : ℝ) - 1 / 2) * (αn : ℝ) :=
        mul_le_mul_of_nonneg_right hle_diff hαn_pos.le
    _ = ((cn1 : ℝ) - 1 / 2) * (αn : ℝ) - (cn : ℝ) * (αn : ℝ) := by ring
    _ < (B * bn1 : ℝ) - (B * bn : ℝ) := sub_lt_sub hbn1_gt hbn_lt

/-- **Erdős–Straus irrationality criterion for nonpositive scaled differences**: if $b_n, \alpha_n$
satisfy the rationality-criterion hypotheses ($\alpha_n > 0$, $\alpha_n > 1$ eventually,
$|b_n| / (\alpha_{n-1} \alpha_n) \to 0$) together with $b_n > 0$ and $\alpha_n \le \alpha_{n+1}$
eventually, $\lim_{n \to \infty} (b_{n+1} - b_n)/\alpha_n \le 0$, and
$\liminf_{n \to \infty} \alpha_n / b_n = 0$, then
$\sum_{n=0}^\infty b_n / \prod_{i=0}^n \alpha_i$ is irrational. -/
theorem erdos_straus_cor_2_10 (b α : ℕ → ℤ)
    (hα_pos : ∀ n, 0 < α n) (hα_gt : ∀ᶠ n in atTop, 1 < α n)
    (hlim : Tendsto (fun n ↦ |(b n : ℝ)| / ((α (n - 1) : ℝ) * α n)) atTop (𝓝 0))
    (hb_pos : ∀ᶠ n in atTop, 0 < b n)
    (hα_mono : ∀ᶠ n in atTop, α n ≤ α (n + 1))
    (hdiff_lim : ∃ L : ℝ, L ≤ 0 ∧
      Tendsto (fun n ↦ ((b (n + 1) - b n : ℤ) : ℝ) / (α n : ℝ)) atTop (𝓝 L))
    (hliminf : Filter.liminf (fun n ↦ ((α n : ℝ) / (b n : ℝ) : EReal)) atTop = 0) :
    Irrational (∑' n, (b n : ℝ) / ∏ i ∈ Finset.Iic n, (α i : ℝ)) := by
  intro hrat
  obtain ⟨B, hB, c, hbc⟩ := (erdos_straus_thm_2_1 b α hα_pos hα_gt hlim).mp hrat
  obtain ⟨L, hL, hdiff⟩ := hdiff_lim
  have hB_pos : (0 : ℝ) < (B : ℝ) := Int.cast_pos.mpr hB
  have hBdiff_lt : ∀ᶠ n in atTop,
      (B : ℝ) * (((b (n + 1) - b n : ℤ) : ℝ) / (α n : ℝ)) < 1 / 2 :=
    (tendsto_order.mp (hdiff.const_mul (B : ℝ))).2 (1 / 2) (by nlinarith)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hbc.and (hb_pos.and (hα_mono.and hBdiff_lt)))
  have hc_nonneg : ∀ n ≥ N₀, 0 ≤ c n := fun n hn ↦ by
    obtain ⟨⟨hrec, hcn⟩, hb, _, _⟩ := hN₀ n hn
    exact erdosStraus_c_nonneg hB (hα_pos n) hb hrec hcn
  have hc_anti : ∀ n ≥ N₀, c (n + 1) ≤ c n := by
    intro n hn; by_contra! hlt
    obtain ⟨⟨hrec_n, _⟩, _, hmono, hdiff_n⟩ := hN₀ n hn
    obtain ⟨⟨hrec_n1, hcn2⟩, _, _, _⟩ := hN₀ (n + 1) (by omega)
    have hdiff_gt := erdosStraus_diff_gt_of_lt (hα_pos n) hmono (hc_nonneg n hn) hlt
      hrec_n hrec_n1 hcn2
    have heq :
        (B : ℝ) * (((b (n + 1) - b n : ℤ) : ℝ) / (α n : ℝ)) =
          ((B * b (n + 1) : ℝ) - (B * b n : ℝ)) / (α n : ℝ) := by push_cast; ring
    have hdiv_gt : 1 / 2 < (B : ℝ) * (((b (n + 1) - b n : ℤ) : ℝ) / (α n : ℝ)) := by
      rw [heq, lt_div_iff₀ (Int.cast_pos.mpr (hα_pos n))]; linarith
    linarith
  have hc_le_N₀ : ∀ n ≥ N₀, c n ≤ c N₀ := fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction k with
    | zero => simp
    | succ k ih => rw [← add_assoc]; exact (hc_anti (N₀ + k) (by omega)).trans (ih (by omega))
  have hcN₀_nn : 0 ≤ c N₀ := hc_nonneg N₀ le_rfl
  let δ : ℝ := (B : ℝ) / ((c N₀ : ℝ) + 1 / 2)
  have hc_pos : (0 : ℝ) < (c N₀ : ℝ) + 1 / 2 := by
    have h0 : (0 : ℝ) ≤ (c N₀ : ℝ) := by exact_mod_cast hcN₀_nn
    linarith
  have hfreq := frequently_lt_of_ereal_liminf_eq_zero hliminf (div_pos hB_pos hc_pos)
  obtain ⟨n, hlt, hn⟩ := (hfreq.and_eventually (eventually_ge_atTop N₀)).exists
  obtain ⟨⟨hrec, hcn⟩, hb, _, _⟩ := hN₀ n hn
  have hαn_pos : (0 : ℝ) < (α n : ℝ) := Int.cast_pos.mpr (hα_pos n)
  have hbn_pos : (0 : ℝ) < (b n : ℝ) := Int.cast_pos.mpr hb
  have hcn_le : (c n : ℝ) ≤ (c N₀ : ℝ) := by exact_mod_cast hc_le_N₀ n hn
  have hcn1_gt : -((α n : ℝ) / 2) < (c (n + 1) : ℝ) := (abs_lt.mp hcn).1
  have hrec_r : (B * b n : ℝ) = (c n : ℝ) * (α n : ℝ) - (c (n + 1) : ℝ) := by exact_mod_cast hrec
  have hBbn_lt : (B : ℝ) * (b n : ℝ) < ((c N₀ : ℝ) + 1 / 2) * (α n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hcn_le hαn_pos.le; linarith
  have hlt_div : (α n : ℝ) / (b n : ℝ) < δ := by dsimp only [δ]; rwa [← div_eq_mul_inv] at hlt
  have hδ_le : δ ≤ (α n : ℝ) / (b n : ℝ) := by
    dsimp only [δ]; rw [div_le_div_iff₀ hc_pos hbn_pos]
    calc (B : ℝ) * (b n : ℝ) ≤ ((c N₀ : ℝ) + 1 / 2) * (α n : ℝ) := hBbn_lt.le
      _ = (α n : ℝ) * ((c N₀ : ℝ) + 1 / 2) := mul_comm _ _
  linarith

private lemma tendsto_nat_add_one_div_nat :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 + (n : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  rw [add_zero] at h1; refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast (by omega : n ≠ 0)]

private lemma tendsto_two_mul_atTop : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ hn ↦ by omega⟩

private lemma tendsto_nth_prime_double_div :
    Tendsto (fun n : ℕ ↦ (Nat.nth Nat.Prime (2 * n) : ℝ) / (Nat.nth Nat.Prime n : ℝ))
      atTop (𝓝 2) := by
  have h2n :
      Tendsto (fun n : ℕ ↦ (Nat.nth Nat.Prime (2 * n) : ℝ) /
        ((2 * (n : ℝ) + 1) * Real.log (2 * (n : ℝ) + 1))) atTop (𝓝 1) := by
    refine (tendsto_nth_prime_div_mul_log.comp tendsto_two_mul_atTop).congr fun n ↦ ?_
    dsimp only [Function.comp_apply]; rw [Nat.cast_mul, Nat.cast_ofNat]
  have hinv := tendsto_nth_prime_div_mul_log.inv₀ one_ne_zero; rw [inv_one] at hinv
  have hlin : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 2) := by
    have h : Tendsto (fun n : ℕ ↦ 2 - ((n : ℝ) + 1)⁻¹) atTop (𝓝 (2 - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [sub_zero] at h; refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]; ring
  have hlog :
      Tendsto (fun n : ℕ ↦ Real.log (2 * (n : ℝ) + 1) / Real.log ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have hlog2 := (Real.continuousAt_log two_ne_zero).tendsto.comp hlin
    have hlog_den : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsum := (tendsto_const_nhds (x := (1 : ℝ))).add (hlog2.div_atTop hlog_den)
    rw [add_zero] at hsum; refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (by omega : 1 < n + 1)
    have hlogn : Real.log ((n : ℝ) + 1) ≠ 0 := (Real.log_pos hn1).ne'
    dsimp only [Function.comp_apply]; rw [Real.log_div (by positivity) (by positivity)]
    field_simp [hlogn]; ring
  have hprod := ((h2n.mul hinv).mul hlin).mul hlog
  rw [one_mul, one_mul, mul_one] at hprod; refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp0 : (Nat.nth Nat.Prime n : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_nth_prime n).ne_zero
  have hn1 : (1 : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (by omega : 1 < n + 1)
  have hlogn : Real.log ((n : ℝ) + 1) ≠ 0 := (Real.log_pos hn1).ne'
  have hlog2n : Real.log (2 * (n : ℝ) + 1) ≠ 0 := (Real.log_pos (by linarith)).ne'
  field_simp [hp0, hlogn, hlog2n, show (n : ℝ) + 1 ≠ 0 by positivity,
    show 2 * (n : ℝ) + 1 ≠ 0 by positivity]

private lemma tendsto_sqrt_nth_prime_div_nat :
    Tendsto (fun n : ℕ ↦ Real.sqrt (Nat.nth Nat.Prime n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hadd1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hlog : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero.comp hadd1
    have hmul := h.mul tendsto_nat_add_one_div_nat
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    dsimp only [Function.comp_apply]
    rw [Real.rpow_one]
    field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast (by omega : n ≠ 0),
      show (n : ℝ) + 1 ≠ 0 by positivity]
  have hsq : Tendsto (fun n : ℕ ↦ (Nat.nth Nat.Prime n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    have hmul := (tendsto_nth_prime_div_mul_log.mul tendsto_nat_add_one_div_nat).mul hlog
    rw [one_mul, mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hlog_ne : Real.log ((n : ℝ) + 1) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))).ne'
    field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast (by omega : n ≠ 0),
      show (n : ℝ) + 1 ≠ 0 by positivity, hlog_ne]
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  dsimp only [Function.comp_apply]
  rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq hn_pos.le]

private lemma sum_Ico_sub_eq (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, (f (i + 1) - f i) = f b - f a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih (by omega)]
    ring

private lemma erdosStraus_thm_3_1_alpha_gt (α : ℕ → ℤ) (hα_pos : ∀ n, 0 < α n)
    (hlim : Tendsto (fun n ↦ (Nat.nth Nat.Prime n : ℝ) / (α n : ℝ) ^ 2) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, 1 < α n := by
  filter_upwards [(tendsto_order.mp hlim).2 1 one_pos] with n hlt
  have hp2 : (2 : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) := by
    exact_mod_cast (Nat.prime_nth_prime n).two_le
  have hα_pos_r : (0 : ℝ) < (α n : ℝ) := Int.cast_pos.mpr (hα_pos n)
  have hsq_pos : (0 : ℝ) < (α n : ℝ) ^ 2 := sq_pos_of_pos hα_pos_r
  have hsq_gt : (2 : ℝ) ≤ (α n : ℝ) ^ 2 := by have := (div_lt_one hsq_pos).mp hlt; linarith
  have h1_lt : (1 : ℝ) < (α n : ℝ) := by nlinarith
  exact_mod_cast h1_lt

private lemma erdosStraus_thm_3_1_lim_ratio (α : ℕ → ℤ)
    (hα_pos : ∀ n, 0 < α n) (hα_mono : Monotone α)
    (hlim : Tendsto (fun n ↦ (Nat.nth Nat.Prime n : ℝ) / (α n : ℝ) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ |((Nat.nth Nat.Prime n : ℤ) : ℝ)| / ((α (n - 1) : ℝ) * α n))
      atTop (𝓝 0) := by
  have hlim_sub := hlim.comp (tendsto_sub_atTop_nat 1)
  have hratio_sub :
      Tendsto (fun n ↦ (Nat.nth Nat.Prime n : ℝ) / (Nat.nth Nat.Prime (n - 1) : ℝ))
        atTop (𝓝 1) := by
    refine (tendsto_nth_prime_succ_div.comp (tendsto_sub_atTop_nat 1)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp_apply, Nat.sub_add_cancel hn]
  have hupper := hratio_sub.mul hlim_sub
  rw [one_mul] at hupper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun n ↦ div_nonneg (abs_nonneg _)
      (mul_nonneg (by exact_mod_cast (hα_pos _).le) (by exact_mod_cast (hα_pos _).le))) ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  have hp_prev_pos : (0 : ℝ) < (Nat.nth Nat.Prime (n - 1) : ℝ) := by
    exact_mod_cast (Nat.prime_nth_prime (n - 1)).pos
  have hα_prev_pos : (0 : ℝ) < (α (n - 1) : ℝ) := Int.cast_pos.mpr (hα_pos (n - 1))
  have hα_le : (α (n - 1) : ℝ) ≤ (α n : ℝ) := by exact_mod_cast hα_mono (Nat.sub_le n 1)
  have hb_eq : |((Nat.nth Nat.Prime n : ℤ) : ℝ)| = (Nat.nth Nat.Prime n : ℝ) := by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  have heq :
      (Nat.nth Nat.Prime n : ℝ) / (Nat.nth Nat.Prime (n - 1) : ℝ) *
          ((Nat.nth Nat.Prime (n - 1) : ℝ) / (α (n - 1) : ℝ) ^ 2) =
        (Nat.nth Nat.Prime n : ℝ) / ((α (n - 1) : ℝ) * (α (n - 1) : ℝ)) := by
    rw [sq]; field_simp [hp_prev_pos.ne', hα_prev_pos.ne']
  rw [hb_eq]; dsimp only [Function.comp_apply]; rw [heq]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hα_prev_pos hα_prev_pos)
    (mul_le_mul_of_nonneg_left hα_le hα_prev_pos.le)

private lemma erdosStraus_thm_3_1_ne_of_le_prime (α c : ℕ → ℤ) (B : ℤ) (n : ℕ)
    (hB : 0 < B) (hα_pos : ∀ m, 0 < α m)
    (hrec : B * (Nat.nth Nat.Prime n : ℤ) = c n * α n - c (n + 1))
    (hcn_pos : 0 < c n) (hcn1_pos : 0 < c (n + 1))
    (hα_gt_B : (B : ℝ) + 1 < (α n : ℝ))
    (hα_le_p : (α n : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ)) :
    c (n + 1) ≠ c n := by
  intro heq
  have hmul_eq : B * (Nat.nth Nat.Prime n : ℤ) = c n * (α n - 1) := by rw [hrec, heq]; ring
  let p : ℕ := Nat.nth Nat.Prime n
  have hp_prime : Nat.Prime p := Nat.prime_nth_prime n
  have hdvd_z : c n ∣ B * (p : ℤ) := ⟨α n - 1, hmul_eq⟩
  have hdvd_nat : (c n).natAbs ∣ B.natAbs * p := by
    simpa [p, Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hdvd_z
  by_cases hp_dvd : p ∣ (c n).natAbs
  · have hp_le_c : (p : ℤ) ≤ c n := by
      calc (p : ℤ) ≤ ((c n).natAbs : ℤ) :=
            Int.ofNat_le.mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr hcn_pos.ne') hp_dvd)
        _ = c n := Int.natAbs_of_nonneg hcn_pos.le
    have h3 : (p : ℤ) * (α n - 1) ≤ (p : ℤ) * B := by
      have := mul_le_mul_of_nonneg_right hp_le_c (by linarith [hα_pos n] : 0 ≤ α n - 1)
      linarith
    have hα_le_B1 := le_of_mul_le_mul_left h3 (Int.natCast_pos.mpr hp_prime.pos)
    have hα_le_B1_r : (α n : ℝ) ≤ (B : ℝ) + 1 := by exact_mod_cast (by omega : α n ≤ B + 1)
    linarith
  · have hcop : Nat.Coprime (c n).natAbs p := (hp_prime.coprime_iff_not_dvd.mpr hp_dvd).symm
    have hc_dvd : (c n).natAbs ∣ B.natAbs := hcop.dvd_of_dvd_mul_right hdvd_nat
    have hcn_le_B : c n ≤ B := by
      calc c n = ((c n).natAbs : ℤ) := (Int.natAbs_of_nonneg hcn_pos.le).symm
        _ ≤ (B.natAbs : ℤ) :=
            Int.ofNat_le.mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr hB.ne') hc_dvd)
        _ = B := Int.natAbs_of_nonneg hB.le
    have h1 := mul_le_mul_of_nonneg_right hcn_le_B (hα_pos n).le
    have h2 : B * (p : ℤ) < B * α n := by
      have hrec' : B * (p : ℤ) = c n * α n - c (n + 1) := hrec; linarith
    have hp_lt_α_r : (p : ℝ) < (α n : ℝ) := by exact_mod_cast lt_of_mul_lt_mul_left h2 hB.le
    linarith

private lemma erdosStraus_thm_3_1_asymp_bounds :
    (∀ᶠ n in atTop, (Nat.nth Nat.Prime (2 * n) : ℝ) < 3 * (Nat.nth Nat.Prime n : ℝ)) ∧
      (∀ᶠ n in atTop, (Nat.nth Nat.Prime (2 * n + 1) : ℝ) < 3 * (Nat.nth Nat.Prime n : ℝ)) ∧
      (∀ᶠ n in atTop, Real.sqrt (Nat.nth Nat.Prime n : ℝ) / 2 + 1 / 2 < (n : ℝ) / 4) ∧
      (∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 / 2 + 1 / 4 : ℝ) < (n : ℝ) / 8) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [(tendsto_order.mp tendsto_nth_prime_double_div).2 3 (by norm_num)] with n hn
    exact (div_lt_iff₀ (Nat.cast_pos.mpr (Nat.prime_nth_prime n).pos)).mp hn
  · have hdiv :
        Tendsto (fun n : ℕ ↦ (Nat.nth Nat.Prime (2 * n + 1) : ℝ) / (Nat.nth Nat.Prime n : ℝ))
          atTop (𝓝 2) := by
      have hmul := (tendsto_nth_prime_succ_div.comp tendsto_two_mul_atTop).mul
        tendsto_nth_prime_double_div
      rw [one_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n _
      have hp2n_ne : (Nat.nth Nat.Prime (2 * n) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.prime_nth_prime (2 * n)).ne_zero
      dsimp only [Function.comp_apply]; field_simp [hp2n_ne]
    filter_upwards [(tendsto_order.mp hdiv).2 3 (by norm_num)] with n hn
    exact (div_lt_iff₀ (Nat.cast_pos.mpr (Nat.prime_nth_prime n).pos)).mp hn
  · filter_upwards [eventually_ge_atTop 10,
      (tendsto_order.mp tendsto_sqrt_nth_prime_div_nat).2 (1 / 4) (by norm_num)] with n hn hdiv
    have h1 : Real.sqrt (Nat.nth Nat.Prime n : ℝ) < (n : ℝ) / 4 := by
      rw [div_lt_iff₀ (by exact_mod_cast (by omega : 0 < n) : (0 : ℝ) < n)] at hdiv; linarith
    have hn_ge : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  · filter_upwards [eventually_ge_atTop 4097] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_ge : (4097 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h4 : ((n : ℝ) ^ (1 / 2 + 1 / 4 : ℝ)) ^ 4 < ((n : ℝ) / 8) ^ 4 := by
      rw [← Real.rpow_mul_natCast hn_pos.le,
        show (1 / 2 + 1 / 4 : ℝ) * (4 : ℕ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow]
      nlinarith [pow_pos hn_pos 3]
    by_contra! hle
    have := pow_le_pow_left₀ (by positivity) hle 4; linarith

private lemma erdosStraus_thm_3_1_U_sum_bound (α c : ℕ → ℤ) (B : ℤ) (N : ℕ)
    (U : Finset ℕ) (hB : 0 < B) (hα_pos : ∀ n, 0 < α n) (hα_mono : Monotone α)
    (hc_pos : ∀ n ≥ N, 0 < c n)
    (hbc : ∀ n ≥ N, B * (Nat.nth Nat.Prime n : ℤ) = c n * α n - c (n + 1) ∧
      |(c (n + 1) : ℝ)| < (α n : ℝ) / 2)
    (hU_sub : U ⊆ Finset.Ico N (2 * N))
    (hα_gt_2Bsqrt : 2 * (B : ℝ) * Real.sqrt (Nat.nth Nat.Prime N : ℝ) < (α N : ℝ))
    (hN_diff : ((Nat.nth Nat.Prime (2 * N) : ℝ) - (Nat.nth Nat.Prime N : ℝ)) /
      Real.sqrt (Nat.nth Nat.Prime N : ℝ) < (N : ℝ) ^ (1 / 2 + 1 / 4 : ℝ))
    (hN_rpow : (N : ℝ) ^ (1 / 2 + 1 / 4 : ℝ) < (N : ℝ) / 8)
    (hU_card : (U.card : ℝ) < (N : ℝ) / 8)
    (hsum_prime_le :
      (∑ i ∈ U, ((Nat.nth Nat.Prime (i + 1) : ℝ) - (Nat.nth Nat.Prime i : ℝ))) ≤
        (Nat.nth Nat.Prime (2 * N) : ℝ) - (Nat.nth Nat.Prime N : ℝ)) :
    ∑ i ∈ U, ((c (i + 1) : ℝ) - (c i : ℝ)) < (N : ℝ) / 8 := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Int.cast_pos.mpr hB
  have hterm : ∀ i ∈ U, ((c (i + 1) : ℝ) - (c i : ℝ)) ≤
      ((Nat.nth Nat.Prime (i + 1) : ℝ) - (Nat.nth Nat.Prime i : ℝ)) /
        (2 * Real.sqrt (Nat.nth Nat.Prime N : ℝ)) + 1 / 2 := by
    intro i hi
    have hi_Ico : i ∈ Finset.Ico N (2 * N) := hU_sub hi
    rw [Finset.mem_Ico] at hi_Ico
    obtain ⟨hrec_i, _⟩ := hbc i hi_Ico.1
    obtain ⟨hrec_i1, hi2⟩ := hbc (i + 1) (by omega)
    have hαi_pos : (0 : ℝ) < (α i : ℝ) := Int.cast_pos.mpr (hα_pos i)
    have hαi1_pos : (0 : ℝ) < (α (i + 1) : ℝ) := Int.cast_pos.mpr (hα_pos (i + 1))
    have hc_i_lb : (B * (Nat.nth Nat.Prime i : ℤ) : ℝ) < (c i : ℝ) * (α i : ℝ) := by
      have h1 : (B * (Nat.nth Nat.Prime i : ℤ) : ℝ) = (c i : ℝ) * (α i : ℝ) - (c (i + 1) : ℝ) := by
        exact_mod_cast hrec_i
      have h2 : (0 : ℝ) < (c (i + 1) : ℝ) := by exact_mod_cast hc_pos (i + 1) (by omega)
      linarith
    have hc_i1_ub : (c (i + 1) : ℝ) * (α (i + 1) : ℝ) <
        (B * (Nat.nth Nat.Prime (i + 1) : ℤ) : ℝ) + (α (i + 1) : ℝ) / 2 := by
      have h1 : (B * (Nat.nth Nat.Prime (i + 1) : ℤ) : ℝ) =
          (c (i + 1) : ℝ) * (α (i + 1) : ℝ) - (c (i + 2) : ℝ) := by exact_mod_cast hrec_i1
      have h2 : (c (i + 2) : ℝ) < (α (i + 1) : ℝ) / 2 := (abs_lt.mp hi2).2
      linarith
    have hci1_div : (c (i + 1) : ℝ) <
        (B * (Nat.nth Nat.Prime (i + 1) : ℤ) : ℝ) / (α (i + 1) : ℝ) + 1 / 2 := by
      calc (c (i + 1) : ℝ)
          < ((B * (Nat.nth Nat.Prime (i + 1) : ℤ) : ℝ) + (α (i + 1) : ℝ) / 2) /
              (α (i + 1) : ℝ) := (lt_div_iff₀ hαi1_pos).mpr hc_i1_ub
        _ = (B * (Nat.nth Nat.Prime (i + 1) : ℤ) : ℝ) / (α (i + 1) : ℝ) + 1 / 2 := by
            field_simp [hαi1_pos.ne']
    have hci_div : (B * (Nat.nth Nat.Prime i : ℤ) : ℝ) / (α i : ℝ) < (c i : ℝ) :=
      (div_lt_iff₀ hαi_pos).mpr hc_i_lb
    have hdiv_mono : (B * (Nat.nth Nat.Prime (i + 1) : ℤ) : ℝ) / (α (i + 1) : ℝ) ≤
        (B * (Nat.nth Nat.Prime (i + 1) : ℤ) : ℝ) / (α i : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hαi_pos (by exact_mod_cast hα_mono (Nat.le_succ i))
    have hαi_gt : 2 * (B : ℝ) * Real.sqrt (Nat.nth Nat.Prime N : ℝ) < (α i : ℝ) :=
      hα_gt_2Bsqrt.trans_le (by exact_mod_cast hα_mono hi_Ico.1)
    have hp_diff_nn : 0 ≤ (Nat.nth Nat.Prime (i + 1) : ℝ) - (Nat.nth Nat.Prime i : ℝ) := by
      have : (Nat.nth Nat.Prime i : ℝ) ≤ (Nat.nth Nat.Prime (i + 1) : ℝ) := by
        exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.le_succ i)
      linarith
    have hfrac_le : (B : ℝ) / (α i : ℝ) ≤ 1 / (2 * Real.sqrt (Nat.nth Nat.Prime N : ℝ)) := by
      have hsqrt_pos : 0 < Real.sqrt (Nat.nth Nat.Prime N : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast (Nat.prime_nth_prime N).pos)
      rw [div_le_div_iff₀ hαi_pos (mul_pos two_pos hsqrt_pos)]; linarith
    have heq1 :
        ((B * (Nat.nth Nat.Prime (i + 1) : ℤ) : ℝ) -
            (B * (Nat.nth Nat.Prime i : ℤ) : ℝ)) / (α i : ℝ) =
          ((B : ℝ) / (α i : ℝ)) *
            ((Nat.nth Nat.Prime (i + 1) : ℝ) - (Nat.nth Nat.Prime i : ℝ)) := by
      push_cast; ring
    have hdiff_le :
        ((B * (Nat.nth Nat.Prime (i + 1) : ℤ) : ℝ) -
            (B * (Nat.nth Nat.Prime i : ℤ) : ℝ)) / (α i : ℝ) ≤
          ((Nat.nth Nat.Prime (i + 1) : ℝ) - (Nat.nth Nat.Prime i : ℝ)) /
            (2 * Real.sqrt (Nat.nth Nat.Prime N : ℝ)) := by
      rw [heq1]
      have h1 := mul_le_mul_of_nonneg_right hfrac_le hp_diff_nn
      rwa [one_div_mul_eq_div] at h1
    calc (c (i + 1) : ℝ) - (c i : ℝ)
        ≤ ((B * (Nat.nth Nat.Prime (i + 1) : ℤ) : ℝ) -
            (B * (Nat.nth Nat.Prime i : ℤ) : ℝ)) / (α i : ℝ) + 1 / 2 := by
          have : (B * (Nat.nth Nat.Prime (i + 1) : ℤ) : ℝ) / (α i : ℝ) -
              (B * (Nat.nth Nat.Prime i : ℤ) : ℝ) / (α i : ℝ) =
              ((B * (Nat.nth Nat.Prime (i + 1) : ℤ) : ℝ) -
                (B * (Nat.nth Nat.Prime i : ℤ) : ℝ)) / (α i : ℝ) := by ring
          linarith
      _ ≤ ((Nat.nth Nat.Prime (i + 1) : ℝ) - (Nat.nth Nat.Prime i : ℝ)) /
            (2 * Real.sqrt (Nat.nth Nat.Prime N : ℝ)) + 1 / 2 := by linarith
  have hhalf :
      ((Nat.nth Nat.Prime (2 * N) : ℝ) - (Nat.nth Nat.Prime N : ℝ)) /
          (2 * Real.sqrt (Nat.nth Nat.Prime N : ℝ)) <
        (N : ℝ) ^ (1 / 2 + 1 / 4 : ℝ) / 2 := by
    have h1 :
        ((Nat.nth Nat.Prime (2 * N) : ℝ) - (Nat.nth Nat.Prime N : ℝ)) /
            (2 * Real.sqrt (Nat.nth Nat.Prime N : ℝ)) =
          (((Nat.nth Nat.Prime (2 * N) : ℝ) - (Nat.nth Nat.Prime N : ℝ)) /
            Real.sqrt (Nat.nth Nat.Prime N : ℝ)) / 2 := by ring
    rw [h1]; exact div_lt_div_of_pos_right hN_diff two_pos
  calc ∑ i ∈ U, ((c (i + 1) : ℝ) - (c i : ℝ))
      ≤ ∑ i ∈ U, (((Nat.nth Nat.Prime (i + 1) : ℝ) - (Nat.nth Nat.Prime i : ℝ)) /
          (2 * Real.sqrt (Nat.nth Nat.Prime N : ℝ)) + 1 / 2) := Finset.sum_le_sum hterm
    _ = (∑ i ∈ U, ((Nat.nth Nat.Prime (i + 1) : ℝ) - (Nat.nth Nat.Prime i : ℝ))) /
          (2 * Real.sqrt (Nat.nth Nat.Prime N : ℝ)) + (U.card : ℝ) / 2 := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ((Nat.nth Nat.Prime (2 * N) : ℝ) - (Nat.nth Nat.Prime N : ℝ)) /
          (2 * Real.sqrt (Nat.nth Nat.Prime N : ℝ)) + (U.card : ℝ) / 2 := by gcongr
    _ < (N : ℝ) ^ (1 / 2 + 1 / 4 : ℝ) / 2 + ((N : ℝ) / 8) / 2 := by linarith
    _ < (N : ℝ) / 8 := by linarith

private lemma erdosStraus_thm_3_1_interval_contradiction (α c : ℕ → ℤ) (B : ℤ)
    (N₀ N k : ℕ) (hB : 0 < B) (hα_pos : ∀ n, 0 < α n) (hα_mono : Monotone α)
    (hc_pos : ∀ n ≥ N₀, 0 < c n)
    (hbc : ∀ n ≥ N₀, B * (Nat.nth Nat.Prime n : ℤ) = c n * α n - c (n + 1) ∧
      |(c (n + 1) : ℝ)| < (α n : ℝ) / 2)
    (hα_gt_B : ∀ n ≥ N₀, (B : ℝ) + 1 < (α n : ℝ))
    (hα_gt_2Bsqrt : ∀ n ≥ N₀, 2 * (B : ℝ) * Real.sqrt (Nat.nth Nat.Prime n : ℝ) < (α n : ℝ))
    (hinc_prime : ∀ n ≥ N₀, c n < c (n + 1) →
      Real.sqrt (Nat.nth Nat.Prime n : ℝ) <
        (Nat.nth Nat.Prime (n + 1) : ℝ) - (Nat.nth Nat.Prime n : ℝ))
    (hk_lt : (α k : ℝ) / (Nat.nth Nat.Prime k : ℝ) < 1 / 3) (hk_N : N = k / 2)
    (hN_N₀ : N₀ ≤ N)
    (hN_diff : ((Nat.nth Nat.Prime (2 * N) : ℝ) - (Nat.nth Nat.Prime N : ℝ)) /
      Real.sqrt (Nat.nth Nat.Prime N : ℝ) < (N : ℝ) ^ (1 / 2 + 1 / 4 : ℝ))
    (hN_2n : (Nat.nth Nat.Prime (2 * N) : ℝ) < 3 * (Nat.nth Nat.Prime N : ℝ))
    (hN_2n1 : (Nat.nth Nat.Prime (2 * N + 1) : ℝ) < 3 * (Nat.nth Nat.Prime N : ℝ))
    (hN_sqrt : Real.sqrt (Nat.nth Nat.Prime N : ℝ) / 2 + 1 / 2 < (N : ℝ) / 4)
    (hN_rpow : (N : ℝ) ^ (1 / 2 + 1 / 4 : ℝ) < (N : ℝ) / 8) :
    False := by
  have hpk_lt : (Nat.nth Nat.Prime k : ℝ) < 3 * (Nat.nth Nat.Prime N : ℝ) := by
    rcases (by omega : k = 2 * N ∨ k = 2 * N + 1) with h | h <;> rw [h]
    · exact hN_2n
    · exact hN_2n1
  have hα2N_lt_pN : (α (2 * N) : ℝ) < (Nat.nth Nat.Prime N : ℝ) := by
    have hα_le_k : (α (2 * N) : ℝ) ≤ (α k : ℝ) := by exact_mod_cast hα_mono (by omega)
    have hp_k_pos : (0 : ℝ) < (Nat.nth Nat.Prime k : ℝ) := by
      exact_mod_cast (Nat.prime_nth_prime k).pos
    have hαk_lt : (α k : ℝ) < 1 / 3 * (Nat.nth Nat.Prime k : ℝ) :=
      (div_lt_iff₀ hp_k_pos).mp hk_lt
    linarith
  let I := Finset.Ico N (2 * N)
  let U := I.filter (fun i ↦ c i < c (i + 1))
  let D := I.filter (fun i ↦ c (i + 1) < c i)
  have hdisj : Disjoint U D := by
    rw [Finset.disjoint_left]; intro i hiU hiD; rw [Finset.mem_filter] at hiU hiD; omega
  have hunion : U ∪ D = I := by
    ext i
    simp only [U, D, Finset.mem_union, Finset.mem_filter, I, Finset.mem_Ico]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hi ↦ ?_⟩
    have hαi_le : (α i : ℝ) ≤ (Nat.nth Nat.Prime i : ℝ) := by
      have h1 : (α i : ℝ) ≤ (α (2 * N) : ℝ) := by exact_mod_cast hα_mono (by omega)
      have h2 : (Nat.nth Nat.Prime N : ℝ) ≤ (Nat.nth Nat.Prime i : ℝ) := by
        exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hi.1
      linarith
    rcases lt_trichotomy (c i) (c (i + 1)) with hlt | heq | hgt
    · exact Or.inl ⟨hi, hlt⟩
    · exact (erdosStraus_thm_3_1_ne_of_le_prime α c B i hB hα_pos (hbc i (by omega)).1
        (hc_pos i (by omega)) (hc_pos (i + 1) (by omega)) (hα_gt_B i (by omega))
        hαi_le heq.symm).elim
    · exact Or.inr ⟨hi, hgt⟩
  have hsum_prime_le :
      (∑ i ∈ U, ((Nat.nth Nat.Prime (i + 1) : ℝ) - (Nat.nth Nat.Prime i : ℝ))) ≤
        (Nat.nth Nat.Prime (2 * N) : ℝ) - (Nat.nth Nat.Prime N : ℝ) := by
    have hle_I :
        (∑ i ∈ U, ((Nat.nth Nat.Prime (i + 1) : ℝ) - (Nat.nth Nat.Prime i : ℝ))) ≤
          ∑ i ∈ I, ((Nat.nth Nat.Prime (i + 1) : ℝ) - (Nat.nth Nat.Prime i : ℝ)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦ ?_
      have : (Nat.nth Nat.Prime i : ℝ) ≤ (Nat.nth Nat.Prime (i + 1) : ℝ) := by
        exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.le_succ i)
      linarith
    exact hle_I.trans_eq (sum_Ico_sub_eq (fun i ↦ (Nat.nth Nat.Prime i : ℝ)) (by omega))
  have hsqrt_pN_pos : 0 < Real.sqrt (Nat.nth Nat.Prime N : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (Nat.prime_nth_prime N).pos)
  have hU_card_bound : (U.card : ℝ) < (N : ℝ) / 8 := by
    have h1 : (U.card : ℝ) * Real.sqrt (Nat.nth Nat.Prime N : ℝ) ≤
        ∑ i ∈ U, ((Nat.nth Nat.Prime (i + 1) : ℝ) - (Nat.nth Nat.Prime i : ℝ)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Finset.mem_filter, Finset.mem_Ico] at hi
      have hsqrt_le : Real.sqrt (Nat.nth Nat.Prime N : ℝ) ≤ Real.sqrt (Nat.nth Nat.Prime i : ℝ) :=
        Real.sqrt_le_sqrt
          (by exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hi.1.1)
      exact hsqrt_le.trans (hinc_prime i (by omega) hi.2).le
    have h2 := (le_div_iff₀ hsqrt_pN_pos).mpr (h1.trans hsum_prime_le)
    exact h2.trans_lt (hN_diff.trans hN_rpow)
  have hU_sum_bound := erdosStraus_thm_3_1_U_sum_bound α c B N U hB hα_pos hα_mono
    (fun n hn ↦ hc_pos n (by omega)) (fun n hn ↦ hbc n (by omega)) (Finset.filter_subset _ _)
    (hα_gt_2Bsqrt N hN_N₀) hN_diff hN_rpow hU_card_bound hsum_prime_le
  have hcard_total : U.card + D.card = N := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    simp [I, Nat.card_Ico]; omega
  have hD_card : (7 : ℝ) / 8 * (N : ℝ) < (D.card : ℝ) := by
    have : (U.card : ℝ) + (D.card : ℝ) = (N : ℝ) := by exact_mod_cast hcard_total
    linarith
  have hD_sum_bound : ∑ i ∈ D, ((c (i + 1) : ℝ) - (c i : ℝ)) < -(7 / 8 : ℝ) * (N : ℝ) := by
    have h1 : ∑ i ∈ D, ((c (i + 1) : ℝ) - (c i : ℝ)) ≤ -(D.card : ℝ) := by
      calc ∑ i ∈ D, ((c (i + 1) : ℝ) - (c i : ℝ))
          ≤ ∑ _i ∈ D, (-1 : ℝ) := Finset.sum_le_sum fun i hi ↦ by
            rw [Finset.mem_filter] at hi
            have hle : c (i + 1) ≤ c i - 1 := by omega
            have : (c (i + 1) : ℝ) ≤ (c i : ℝ) - 1 := by exact_mod_cast hle
            linarith
        _ = -(D.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    linarith
  have htele_c : (c (2 * N) : ℝ) - (c N : ℝ) =
      (∑ i ∈ U, ((c (i + 1) : ℝ) - (c i : ℝ))) + ∑ i ∈ D, ((c (i + 1) : ℝ) - (c i : ℝ)) := by
    rw [← Finset.sum_union hdisj, hunion]
    exact (sum_Ico_sub_eq (fun i ↦ (c i : ℝ)) (by omega : N ≤ 2 * N)).symm
  have hc2N_pos : (0 : ℝ) < (c (2 * N) : ℝ) := by exact_mod_cast hc_pos (2 * N) (by omega)
  have hcN_lt : (c N : ℝ) < (N : ℝ) / 4 := by
    obtain ⟨hrec_N, hN1⟩ := hbc N hN_N₀
    have hαN_pos : (0 : ℝ) < (α N : ℝ) := Int.cast_pos.mpr (hα_pos N)
    have hrec_r : (c N : ℝ) * (α N : ℝ) = (B * (Nat.nth Nat.Prime N : ℤ) : ℝ) +
        (c (N + 1) : ℝ) := by
      exact_mod_cast (by linarith : c N * α N = B * (Nat.nth Nat.Prime N : ℤ) + c (N + 1))
    have hcN1_lt : (c (N + 1) : ℝ) < (α N : ℝ) / 2 := (abs_lt.mp hN1).2
    have hdiv_lt : (c N : ℝ) < (B * (Nat.nth Nat.Prime N : ℤ) : ℝ) / (α N : ℝ) + 1 / 2 := by
      calc (c N : ℝ)
          < ((B * (Nat.nth Nat.Prime N : ℤ) : ℝ) + (α N : ℝ) / 2) / (α N : ℝ) :=
            (lt_div_iff₀ hαN_pos).mpr (by linarith)
        _ = (B * (Nat.nth Nat.Prime N : ℤ) : ℝ) / (α N : ℝ) + 1 / 2 := by
            field_simp [hαN_pos.ne']
    have hαN_gt := hα_gt_2Bsqrt N hN_N₀
    have hBb_div : (B * (Nat.nth Nat.Prime N : ℤ) : ℝ) / (α N : ℝ) <
        Real.sqrt (Nat.nth Nat.Prime N : ℝ) / 2 := by
      rw [div_lt_div_iff₀ hαN_pos two_pos]
      calc (B * (Nat.nth Nat.Prime N : ℤ) : ℝ) * 2
          = (2 * (B : ℝ) * Real.sqrt (Nat.nth Nat.Prime N : ℝ)) *
              Real.sqrt (Nat.nth Nat.Prime N : ℝ) := by
            rw [mul_assoc (2 * (B : ℝ)), Real.mul_self_sqrt (Nat.cast_nonneg _)]
            push_cast
            ring
        _ < (α N : ℝ) * Real.sqrt (Nat.nth Nat.Prime N : ℝ) :=
            mul_lt_mul_of_pos_right hαN_gt hsqrt_pN_pos
        _ = Real.sqrt (Nat.nth Nat.Prime N : ℝ) * (α N : ℝ) := mul_comm _ _
    linarith
  linarith

/-- **Erdős–Straus prime-numerator irrationality criterion**: if $\alpha$ is a monotone sequence of
positive integers satisfying $p_n / \alpha_n^2 \to 0$ and $\liminf_{n \to \infty} \alpha_n / p_n =
0$, then $\sum_{n=0}^\infty p_n / \prod_{i=0}^n \alpha_i$ is irrational. -/
theorem erdos_straus_thm_3_1 (α : ℕ → ℤ)
    (hα_pos : ∀ n, 0 < α n) (hα_mono : Monotone α)
    (hlim : Tendsto (fun n ↦ (Nat.nth Nat.Prime n : ℝ) / (α n : ℝ) ^ 2) atTop (𝓝 0))
    (hliminf : Filter.liminf (fun n ↦ ((α n : ℝ) / (Nat.nth Nat.Prime n : ℝ) : EReal))
      atTop = 0) :
    Irrational (∑' n, (Nat.nth Nat.Prime n : ℝ) / ∏ i ∈ Finset.Iic n, (α i : ℝ)) := by
  let b : ℕ → ℤ := fun n ↦ (Nat.nth Nat.Prime n : ℤ)
  have hα_gt := erdosStraus_thm_3_1_alpha_gt α hα_pos hlim
  have hlim_ratio := erdosStraus_thm_3_1_lim_ratio α hα_pos hα_mono hlim
  intro hrat
  have hrat_b : (∑' n, (b n : ℝ) / ∏ i ∈ Finset.Iic n, (α i : ℝ)) ∈ Set.range ((↑) : ℚ → ℝ) := by
    simpa only [b, Int.cast_natCast] using hrat
  obtain ⟨B, hB, c, hbc⟩ := (erdos_straus_thm_2_1 b α hα_pos hα_gt hlim_ratio).mp hrat_b
  have hB_pos : (0 : ℝ) < (B : ℝ) := Int.cast_pos.mpr hB
  have hα_sq_bound := (tendsto_order.mp hlim).2 (1 / (4 * (B : ℝ) ^ 2)) (by positivity)
  have hα_atTop : Tendsto (fun n : ℕ ↦ (α n : ℝ)) atTop atTop := by
    have hge : ∀ᶠ n in atTop, (Nat.nth Nat.Prime n : ℝ) ≤ (α n : ℝ) ^ 2 := by
      filter_upwards [(tendsto_order.mp hlim).2 1 one_pos] with n hlt
      exact ((div_lt_one (sq_pos_of_pos (Int.cast_pos.mpr (hα_pos n)))).mp hlt).le
    have hsqrt :=
      Real.tendsto_sqrt_atTop.comp (tendsto_atTop_mono' atTop hge tendsto_nth_prime_atTop)
    refine hsqrt.congr fun n ↦ ?_
    simp only [Function.comp_apply, Real.sqrt_sq (by exact_mod_cast (hα_pos n).le : (0 : ℝ) ≤ α n)]
  obtain ⟨N₀, hN₀⟩ :=
    eventually_atTop.mp (hbc.and (hα_sq_bound.and (hα_atTop.eventually_gt_atTop ((B : ℝ) + 1))))
  have hc_nonneg : ∀ n ≥ N₀, 0 ≤ c n := fun n hn ↦ by
    obtain ⟨⟨hrec, hcn⟩, _⟩ := hN₀ n hn
    have hp_pos : (0 : ℤ) < b n := by dsimp only [b]; exact_mod_cast (Nat.prime_nth_prime n).pos
    exact erdosStraus_c_nonneg hB (hα_pos n) hp_pos hrec hcn
  have hc_pos : ∀ n ≥ N₀, 0 < c n := fun n hn ↦ by
    obtain ⟨⟨hrec, _⟩, _⟩ := hN₀ n hn
    have hcn1_nn := hc_nonneg (n + 1) (by omega)
    have hp_pos : (0 : ℤ) < b n := by dsimp only [b]; exact_mod_cast (Nat.prime_nth_prime n).pos
    have hbp_pos : 0 < B * b n := mul_pos hB hp_pos
    exact pos_of_mul_pos_left (by linarith) (hα_pos n).le
  have hα_gt_2Bsqrt : ∀ n ≥ N₀, 2 * (B : ℝ) * Real.sqrt (Nat.nth Nat.Prime n : ℝ) < (α n : ℝ) := by
    intro n hn
    obtain ⟨_, hsq, _⟩ := hN₀ n hn
    have hsq_pos : 0 < (α n : ℝ) ^ 2 := sq_pos_of_pos (Int.cast_pos.mpr (hα_pos n))
    rw [div_lt_div_iff₀ hsq_pos (by positivity)] at hsq
    have hsq_lt : (2 * (B : ℝ) * Real.sqrt (Nat.nth Nat.Prime n : ℝ)) ^ 2 < (α n : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; linarith
    have hnn : 0 ≤ 2 * (B : ℝ) * Real.sqrt (Nat.nth Nat.Prime n : ℝ) := by positivity
    nlinarith
  have hinc_prime : ∀ n ≥ N₀, c n < c (n + 1) →
      Real.sqrt (Nat.nth Nat.Prime n : ℝ) <
        (Nat.nth Nat.Prime (n + 1) : ℝ) - (Nat.nth Nat.Prime n : ℝ) := by
    intro n hn hlt
    obtain ⟨⟨hrec_n, _⟩, _⟩ := hN₀ n hn
    obtain ⟨⟨hrec_n1, hcn2⟩, _⟩ := hN₀ (n + 1) (by omega)
    have hdiff_gt := erdosStraus_diff_gt_of_lt (hα_pos n) (hα_mono (Nat.le_succ n))
      (hc_nonneg n hn) hlt hrec_n hrec_n1 hcn2
    have hα_gt_sqrt := hα_gt_2Bsqrt n hn
    have hb_cast :
        (B * b (n + 1) : ℝ) - (B * b n : ℝ) =
          (B : ℝ) * ((Nat.nth Nat.Prime (n + 1) : ℝ) - (Nat.nth Nat.Prime n : ℝ)) := by
      dsimp only [b]; push_cast; ring
    rw [hb_cast] at hdiff_gt
    nlinarith
  obtain ⟨hp2n_lt, hp2n1_lt, hsqrt_div_lt, hrpow_lt⟩ := erdosStraus_thm_3_1_asymp_bounds
  have hall_N := eventually_ge_atTop N₀ |>.and <|
    (eventually_nth_prime_double_sub_div_sqrt_lt (ε := 1 / 4) (by norm_num)).and <|
    hp2n_lt.and <| hp2n1_lt.and <| hsqrt_div_lt.and hrpow_lt
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hall_N
  have hfreq_liminf :=
    frequently_lt_of_ereal_liminf_eq_zero hliminf (by norm_num : (0 : ℝ) < 1 / 3)
  obtain ⟨k, hk_lt, hk_ge⟩ := (hfreq_liminf.and_eventually (eventually_ge_atTop (2 * M₀))).exists
  let N : ℕ := k / 2
  obtain ⟨hN_N₀, hN_diff, hN_2n, hN_2n1, hN_sqrt, hN_rpow⟩ := hM₀ N (by dsimp only [N]; omega)
  exact erdosStraus_thm_3_1_interval_contradiction α c B N₀ N k hB hα_pos hα_mono hc_pos
    (fun n hn ↦ (hN₀ n hn).1) (fun n hn ↦ (hN₀ n hn).2.2) hα_gt_2Bsqrt hinc_prime
    hk_lt rfl hN_N₀ hN_diff hN_2n hN_2n1 hN_sqrt hN_rpow


/-- Intended-domain witness confirming joint satisfiability of `erdos_straus_thm_3_1` on the
sequence $\alpha_n = \lfloor p_n^{3/4} \rfloor + 1$. -/
theorem erdos_straus_thm_3_1_witness :
    let α : ℕ → ℤ := fun n ↦ (⌊(Nat.nth Nat.Prime n : ℝ) ^ (3 / 4 : ℝ)⌋₊ : ℤ) + 1
    (∀ n, 0 < α n) ∧ Monotone α ∧
      Tendsto (fun n ↦ (Nat.nth Nat.Prime n : ℝ) / (α n : ℝ) ^ 2) atTop (𝓝 0) ∧
      Filter.liminf (fun n ↦ ((α n : ℝ) / (Nat.nth Nat.Prime n : ℝ) : EReal)) atTop = 0 ∧
      Irrational (∑' n, (Nat.nth Nat.Prime n : ℝ) / ∏ i ∈ Finset.Iic n, (α i : ℝ)) := by
  intro α
  have hα_pos : ∀ n, 0 < α n := fun n ↦ by dsimp only [α]; omega
  have hα_mono : Monotone α := fun m n hmn ↦ by
    dsimp only [α]
    have hp_le : (Nat.nth Nat.Prime m : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) := by
      exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hmn
    have hr := Real.rpow_le_rpow (Nat.cast_nonneg _) hp_le (by norm_num : (0 : ℝ) ≤ 3 / 4)
    exact Int.add_le_add_right (Int.ofNat_le.mpr (Nat.floor_mono hr)) 1
  have hlim : Tendsto (fun n ↦ (Nat.nth Nat.Prime n : ℝ) / (α n : ℝ) ^ 2) atTop (𝓝 0) := by
    have hsqrt_inv : Tendsto (fun n : ℕ ↦ (Real.sqrt (Nat.nth Nat.Prime n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_nth_prime_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt_inv
      (fun n ↦ div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) fun n ↦ ?_
    have hp_pos : (0 : ℝ) < (Nat.nth Nat.Prime n : ℝ) := by
      exact_mod_cast (Nat.prime_nth_prime n).pos
    have hα_ge : (Nat.nth Nat.Prime n : ℝ) ^ (3 / 4 : ℝ) ≤ (α n : ℝ) := by
      dsimp only [α]; push_cast; exact (Nat.lt_floor_add_one _).le
    have hα_sq_ge :
        (Nat.nth Nat.Prime n : ℝ) * Real.sqrt (Nat.nth Nat.Prime n : ℝ) ≤ (α n : ℝ) ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hp_pos.le _) hα_ge 2
      rwa [← Real.rpow_mul_natCast hp_pos.le,
        show (3 / 4 : ℝ) * (2 : ℕ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp_pos,
        Real.rpow_one, ← Real.sqrt_eq_rpow] at h1
    calc (Nat.nth Nat.Prime n : ℝ) / (α n : ℝ) ^ 2
        ≤ (Nat.nth Nat.Prime n : ℝ) /
            ((Nat.nth Nat.Prime n : ℝ) * Real.sqrt (Nat.nth Nat.Prime n : ℝ)) :=
          div_le_div_of_nonneg_left hp_pos.le
            (mul_pos hp_pos (Real.sqrt_pos.mpr hp_pos)) hα_sq_ge
      _ = (Real.sqrt (Nat.nth Nat.Prime n : ℝ))⁻¹ := by field_simp [hp_pos.ne']
  have hlim_ratio : Tendsto (fun n : ℕ ↦ (α n : ℝ) / (Nat.nth Nat.Prime n : ℝ)) atTop (𝓝 0) := by
    have hupper :
        Tendsto (fun n : ℕ ↦
          ((Nat.nth Nat.Prime n : ℝ) ^ (1 / 4 : ℝ))⁻¹ + (Nat.nth Nat.Prime n : ℝ)⁻¹)
          atTop (𝓝 (0 + 0)) :=
      (tendsto_inv_atTop_zero.comp
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_nth_prime_atTop)).add
        (tendsto_inv_atTop_zero.comp tendsto_nth_prime_atTop)
    rw [add_zero] at hupper
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun n ↦ div_nonneg (by exact_mod_cast (hα_pos n).le) (Nat.cast_nonneg _)) fun n ↦ ?_
    have hp_pos : (0 : ℝ) < (Nat.nth Nat.Prime n : ℝ) := by
      exact_mod_cast (Nat.prime_nth_prime n).pos
    have hα_le : (α n : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) ^ (3 / 4 : ℝ) + 1 := by
      dsimp only [α]
      have hf : (⌊(Nat.nth Nat.Prime n : ℝ) ^ (3 / 4 : ℝ)⌋₊ : ℝ) ≤
          (Nat.nth Nat.Prime n : ℝ) ^ (3 / 4 : ℝ) :=
        Nat.floor_le (Real.rpow_nonneg hp_pos.le (3 / 4 : ℝ))
      push_cast; linarith
    have hdiv_le := div_le_div_of_nonneg_right hα_le hp_pos.le
    have hsplit : ((Nat.nth Nat.Prime n : ℝ) ^ (3 / 4 : ℝ) + 1) / (Nat.nth Nat.Prime n : ℝ) =
        ((Nat.nth Nat.Prime n : ℝ) ^ (1 / 4 : ℝ))⁻¹ + (Nat.nth Nat.Prime n : ℝ)⁻¹ := by
      rw [add_div, one_div]; congr 1
      have hp_eq : (Nat.nth Nat.Prime n : ℝ) =
          (Nat.nth Nat.Prime n : ℝ) ^ (3 / 4 : ℝ) * (Nat.nth Nat.Prime n : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hp_pos, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]
      conv_lhs => rhs; rw [hp_eq]
      rw [div_mul_cancel_left₀ (Real.rpow_pos_of_pos hp_pos _).ne', one_div]
    exact hdiv_le.trans_eq hsplit
  have hliminf : Filter.liminf (fun n ↦ ((α n : ℝ) / (Nat.nth Nat.Prime n : ℝ) : EReal))
      atTop = 0 := (EReal.tendsto_coe.mpr hlim_ratio).liminf_eq
  exact ⟨hα_pos, hα_mono, hlim, hliminf, erdos_straus_thm_3_1 α hα_pos hα_mono hlim hliminf⟩

end IrrationalityCriteria
end Papers.arxiv_2101_05257
