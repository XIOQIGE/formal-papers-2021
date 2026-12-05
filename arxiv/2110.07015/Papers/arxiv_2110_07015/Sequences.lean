/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Ouyang, "Weak and Strong Convergence of
   Generalized Proximal Point Algorithms with Relaxed Parameters", arXiv:2110.07015,
   https://arxiv.org/abs/2110.07015. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.FejerMonotone
public import PaperLib.Analysis.FormalizedPaper.XuRecurrence

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Auxiliary Sequence Lemmas for Generalized Proximal Point Algorithms

Formalization of the scalar and Hilbert-space sequence results in Section 2 (*Preliminaries*,
subsection *Limits of sequences*) of Hui Ouyang, *Weak and Strong Convergence of Generalized
Proximal Point Algorithms with Relaxed Parameters* (`arXiv:2110.07015`):

- `xu_2002_lem2_5` (``) and the divergence/infinite-product equivalences
  `not_summable_iff_forall_tendsto_prod_one_sub_zero` and
  `not_summable_iff_tendsto_prod_one_sub_zero_of_lt_one`;
- `sum_prod_mul_le_one_sub_prod` (``);
- `seq_rec_bounded_of_limsup_lt_one`, `seq_rec_bounded_of_le_one`,
  `seq_rec_tendsto_zero_of_le_one`, `seq_rec_tendsto_zero_of_div_bdd` (``);
- `suzuki_2005_lem2_2` (``);
- `tendsto_liminf_of_le_add_summable` (``);
- `norm_add_sq_le_add_two_inner`, `norm_add_sq_le_add_two_norm`, `norm_add_sq_le_add_mul`
  (``).

All `limsup` hypotheses on real sequences include explicit `IsBoundedUnder (· ≤ ·) atTop` guards
against Lean's conditionally-complete-lattice default value.
-/

@[expose] public section

open Filter Finset Real Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2110_07015

section SequencePreliminaries

private lemma one_sub_sum_le_prod_one_sub' {f : ℕ → ℝ}
    (hf₀ : ∀ i, 0 ≤ f i) (hf₁ : ∀ i, f i ≤ 1) (m : ℕ) :
    1 - ∑ i ∈ range m, f i ≤ ∏ i ∈ range m, (1 - f i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, prod_range_succ]
    have h1 : 0 ≤ 1 - f m := sub_nonneg.mpr (hf₁ m)
    have h2 : 0 ≤ ∑ i ∈ range m, f i := sum_nonneg fun i _ ↦ hf₀ i
    have h3 : (1 - ∑ i ∈ range m, f i) * (1 - f m) ≤
        (∏ i ∈ range m, (1 - f i)) * (1 - f m) :=
      mul_le_mul_of_nonneg_right ih h1
    nlinarith [mul_nonneg h2 (hf₀ m)]

/-- For a sequence `a : ℕ → ℝ` in `[0, 1]`, divergence of `∑ a_k` is equivalent to every tail
product `∏_{i=0}^{m-1} (1 - a_{N + i})` converging to `0` as `m → ∞`. -/
theorem not_summable_iff_forall_tendsto_prod_one_sub_zero {a : ℕ → ℝ}
    (ha₀ : ∀ k, 0 ≤ a k) (ha₁ : ∀ k, a k ≤ 1) :
    ¬ Summable a ↔
      ∀ N : ℕ, Tendsto (fun m ↦ ∏ i ∈ range m, (1 - a (N + i))) atTop (𝓝 0) := by
  constructor
  · intro hdiv N
    have hdivN : ¬ Summable (fun i ↦ a (N + i)) := by
      simpa only [Nat.add_comm N] using (summable_nat_add_iff N).not.mpr hdiv
    have hsum_div : Tendsto (fun m ↦ ∑ i ∈ range m, a (N + i)) atTop atTop :=
      (not_summable_iff_tendsto_nat_atTop_of_nonneg fun i ↦ ha₀ (N + i)).mp hdivN
    have hexp_zero : Tendsto (fun m ↦ Real.exp (-∑ i ∈ range m, a (N + i))) atTop (𝓝 0) := by
      have hinv : Tendsto (fun m ↦ (1 + ∑ i ∈ range m, a (N + i))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop (1 : ℝ) hsum_div)
      refine squeeze_zero (fun _ ↦ (Real.exp_pos _).le) (fun m ↦ ?_) hinv
      have hpos : 0 < 1 + ∑ i ∈ range m, a (N + i) := by
        linarith [sum_nonneg (s := range m) fun i _ ↦ ha₀ (N + i)]
      rw [Real.exp_neg]
      exact inv_anti₀ hpos ((add_comm 1 _).trans_le (add_one_le_exp (∑ i ∈ range m, a (N + i))))
    refine squeeze_zero (fun m ↦ prod_nonneg fun i _ ↦ sub_nonneg.mpr (ha₁ (N + i)))
      (fun m ↦ ?_) hexp_zero
    calc ∏ i ∈ range m, (1 - a (N + i))
        ≤ ∏ i ∈ range m, Real.exp (-a (N + i)) :=
          Finset.prod_le_prod₀ (fun i _ ↦ sub_nonneg.mpr (ha₁ (N + i))) fun i _ ↦ by
            simpa only [neg_add_eq_sub] using add_one_le_exp (-a (N + i))
      _ = Real.exp (-∑ i ∈ range m, a (N + i)) := by
          rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
  · intro hprod hsum
    have htail : Tendsto (fun N ↦ ∑' i, a (N + i)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun N ↦ (∑' k, a k) - ∑ k ∈ range N, a k) atTop (𝓝 0) := by
        simpa only [sub_self] using
          (tendsto_const_nhds (x := ∑' k, a k)).sub hsum.hasSum.tendsto_sum_nat
      refine h0.congr fun N ↦ ?_
      have hsplit := hsum.sum_add_tsum_nat_add N
      linarith [show (∑' i, a (i + N)) = ∑' i, a (N + i) by
        congr 1; ext i; rw [Nat.add_comm]]
    obtain ⟨N, hN⟩ := (eventually_atTop.mp ((tendsto_order.mp htail).2 (1 / 2) (by norm_num)))
    have hN_lt : (∑' i, a (N + i)) < 1 / 2 := hN N le_rfl
    have hsumN : Summable (fun i ↦ a (N + i)) := by
      simpa only [Nat.add_comm N] using (summable_nat_add_iff N).mpr hsum
    have hprodN := hprod N
    have hle_half : ∀ m : ℕ, (1 / 2 : ℝ) ≤ ∏ i ∈ range m, (1 - a (N + i)) := fun m ↦ by
      have h1 := one_sub_sum_le_prod_one_sub' (fun i ↦ ha₀ (N + i)) (fun i ↦ ha₁ (N + i)) m
      have h2 : ∑ i ∈ range m, a (N + i) ≤ ∑' i, a (N + i) :=
        hsumN.sum_le_tsum (range m) fun i _ ↦ ha₀ (N + i)
      linarith
    have hlim_ge : (1 / 2 : ℝ) ≤ 0 := ge_of_tendsto hprodN (Eventually.of_forall hle_half)
    linarith

/-- When `a k ∈ [0, 1)` for all `k`, divergence `∑ a_k = ∞` is equivalent to the single infinite
product `∏_{i=0}^{m-1} (1 - a_i) → 0`. -/
theorem not_summable_iff_tendsto_prod_one_sub_zero_of_lt_one {a : ℕ → ℝ}
    (ha₀ : ∀ k, 0 ≤ a k) (ha₁ : ∀ k, a k < 1) :
    ¬ Summable a ↔ Tendsto (fun m ↦ ∏ i ∈ range m, (1 - a i)) atTop (𝓝 0) := by
  have ha₁' : ∀ k, a k ≤ 1 := fun k ↦ (ha₁ k).le
  refine ⟨fun hdiv ↦ ?_, fun hprod0 ↦ ?_⟩
  · simpa using ((not_summable_iff_forall_tendsto_prod_one_sub_zero ha₀ ha₁').mp hdiv 0)
  · refine (not_summable_iff_forall_tendsto_prod_one_sub_zero ha₀ ha₁').mpr fun N ↦ ?_
    have hpref_pos : 0 < ∏ i ∈ range N, (1 - a i) :=
      prod_pos fun i _ ↦ sub_pos.mpr (ha₁ i)
    have hsplit : ∀ m : ℕ,
        ∏ i ∈ range m, (1 - a (N + i)) =
          (∏ i ∈ range N, (1 - a i))⁻¹ * ∏ i ∈ range (m + N), (1 - a i) := fun m ↦ by
      have hmul :
          (∏ i ∈ range N, (1 - a i)) * (∏ i ∈ range m, (1 - a (N + i))) =
            ∏ i ∈ range (m + N), (1 - a i) := by
        rw [Nat.add_comm m N, ← prod_range_add]
      exact (eq_inv_mul_iff_mul_eq₀ hpref_pos.ne').mpr hmul
    simp_rw [hsplit]
    have hcomp : Tendsto (fun m ↦ ∏ i ∈ range (m + N), (1 - a i)) atTop (𝓝 0) :=
      hprod0.comp (tendsto_add_atTop_nat N)
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := (∏ i ∈ range N, (1 - a i))⁻¹)).mul hcomp

/-- Xu's sequence convergence criterion (``, Xu 2002):
if `s k ≥ 0`, `a k ∈ [0, 1]` with `∑ a k = ∞`, `limsup b k ≤ 0`, `ε k ≥ 0`, `∑ ε k < ∞`, and
`s (k + 1) ≤ (1 - a k) * s k + a k * b k + ε k` for all `k`, then `s k → 0`. -/
theorem xu_2002_lem2_5 {s a b ε : ℕ → ℝ}
    (hs : ∀ k, 0 ≤ s k)
    (ha₀ : ∀ k, 0 ≤ a k) (ha₁ : ∀ k, a k ≤ 1)
    (ha_div : ¬ Summable a)
    (hb_bdd : IsBoundedUnder (· ≤ ·) atTop b) (hb_ls : limsup b atTop ≤ 0)
    (hε₀ : ∀ k, 0 ≤ ε k) (hε_sum : Summable ε)
    (hrec : ∀ k, s (k + 1) ≤ (1 - a k) * s k + a k * b k + ε k) :
    Tendsto s atTop (𝓝 0) :=
  xu_tendsto_zero_of_summable_add
    (Eventually.of_forall hs)
    (Eventually.of_forall ha₀)
    (Eventually.of_forall ha₁)
    (Eventually.of_forall hrec)
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg ha₀).mp ha_div)
    (fun _ hδ ↦ (eventually_lt_of_limsup_lt (hb_ls.trans_lt hδ) hb_bdd).mono fun _ h ↦ h.le)
    (Eventually.of_forall hε₀)
    hε_sum

/-- Telescoping product-sum inequality (``):
if `α k ≥ 0` and `α k + β k ≤ 1` for all `k`, then
`∑_{i=m}^{m+k} (∏_{j=i+1}^{m+k} α_j) β_i ≤ 1 - ∏_{i=m}^{m+k} α_i` for all `m, k : ℕ`. -/
theorem sum_prod_mul_le_one_sub_prod {α β : ℕ → ℝ}
    (hα : ∀ k, 0 ≤ α k) (hαβ : ∀ k, α k + β k ≤ 1) (m k : ℕ) :
    ∑ i ∈ Icc m (m + k), (∏ j ∈ Icc (i + 1) (m + k), α j) * β i ≤
      1 - ∏ i ∈ Icc m (m + k), α i := by
  induction k with
  | zero =>
    rw [add_zero, Icc_self, sum_singleton, Icc_eq_empty (by omega), prod_empty, one_mul,
      prod_singleton]
    linarith [hαβ m]
  | succ k ih =>
    have hm1 : m ≤ m + k + 1 := by omega
    have hsum_split :
        ∑ i ∈ Icc m (m + (k + 1)), (∏ j ∈ Icc (i + 1) (m + (k + 1)), α j) * β i =
          β (m + (k + 1)) +
            α (m + (k + 1)) *
              ∑ i ∈ Icc m (m + k), (∏ j ∈ Icc (i + 1) (m + k), α j) * β i := by
      have hlt : m + (k + 1) = (m + k) + 1 := rfl
      rw [hlt, sum_Icc_succ_top hm1]
      have hself : Icc (m + k + 1 + 1) (m + k + 1) = ∅ := Icc_eq_empty (by omega)
      rw [hself, prod_empty, one_mul, add_comm _ (β (m + k + 1)), mul_sum]
      congr 1
      refine sum_congr rfl fun i hi ↦ ?_
      have hi_le : i + 1 ≤ m + k + 1 := by
        rw [mem_Icc] at hi; omega
      rw [prod_Icc_succ_top hi_le]
      ring
    have hprod_split :
        ∏ i ∈ Icc m (m + (k + 1)), α i =
          (∏ i ∈ Icc m (m + k), α i) * α (m + (k + 1)) := by
      rw [show m + (k + 1) = (m + k) + 1 by rfl, prod_Icc_succ_top hm1]
    rw [hsum_split, hprod_split]
    have hstep :
        α (m + (k + 1)) *
            ∑ i ∈ Icc m (m + k), (∏ j ∈ Icc (i + 1) (m + k), α j) * β i ≤
          α (m + (k + 1)) * (1 - ∏ i ∈ Icc m (m + k), α i) :=
      mul_le_mul_of_nonneg_left ih (hα (m + (k + 1)))
    linarith [hαβ (m + (k + 1))]

/-- Special case of `sum_prod_mul_le_one_sub_prod` with `β k = 1 - α k`. -/
theorem sum_prod_mul_one_sub_le_one_sub_prod {α : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k) (m k : ℕ) :
    ∑ i ∈ Icc m (m + k), (∏ j ∈ Icc (i + 1) (m + k), α j) * (1 - α i) ≤
      1 - ∏ i ∈ Icc m (m + k), α i :=
  sum_prod_mul_le_one_sub_prod hα (fun _ ↦ by linarith) m k

private lemma seq_rec_iter_bound {t α β γ ω : ℕ → ℝ}
    (hα : ∀ k, 0 ≤ α k)
    (hrec : ∀ k, t (k + 1) ≤ α k * t k + β k * ω k + γ k) (m k : ℕ) :
    t (m + k) ≤
      (∏ j ∈ Ico m (m + k), α j) * t m +
        ∑ i ∈ Ico m (m + k), (∏ j ∈ Ico (i + 1) (m + k), α j) * (β i * ω i) +
        ∑ i ∈ Ico m (m + k), (∏ j ∈ Ico (i + 1) (m + k), α j) * γ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hm_le : m ≤ m + k := Nat.le_add_right m k
    have hrec_k : t (m + (k + 1)) ≤
        α (m + k) * t (m + k) + β (m + k) * ω (m + k) + γ (m + k) := hrec (m + k)
    have hmul :
        α (m + k) * t (m + k) ≤
          α (m + k) *
            ((∏ j ∈ Ico m (m + k), α j) * t m +
              ∑ i ∈ Ico m (m + k), (∏ j ∈ Ico (i + 1) (m + k), α j) * (β i * ω i) +
              ∑ i ∈ Ico m (m + k), (∏ j ∈ Ico (i + 1) (m + k), α j) * γ i) :=
      mul_le_mul_of_nonneg_left ih (hα (m + k))
    have hprod_eq :
        ∏ j ∈ Ico m (m + (k + 1)), α j = (∏ j ∈ Ico m (m + k), α j) * α (m + k) := by
      rw [show m + (k + 1) = (m + k) + 1 by rfl, prod_Ico_succ_top hm_le]
    have hsum_eq : ∀ f : ℕ → ℝ,
        ∑ i ∈ Ico m (m + (k + 1)), (∏ j ∈ Ico (i + 1) (m + (k + 1)), α j) * f i =
          f (m + k) +
            α (m + k) * ∑ i ∈ Ico m (m + k), (∏ j ∈ Ico (i + 1) (m + k), α j) * f i := by
      intro f
      rw [show m + (k + 1) = (m + k) + 1 by ring, sum_Ico_succ_top hm_le]
      have hself : Ico (m + k + 1) (m + k + 1) = ∅ := Ico_self _
      rw [hself, prod_empty, one_mul, add_comm _ (f (m + k)), mul_sum]
      congr 1
      refine sum_congr rfl fun i hi ↦ ?_
      have hi_le : i + 1 ≤ m + k := (mem_Ico.mp hi).2
      rw [prod_Ico_succ_top hi_le]
      ring
    rw [hprod_eq, hsum_eq (fun i ↦ β i * ω i), hsum_eq γ]
    linarith

/-- Sequence boundedness under `limsup α < 1`
(``, ``):
if `t k ≥ 0`, `α k ≥ 0`, `t (k + 1) ≤ α k * t k + β k * ω k + γ k`, `limsup α k < 1` (with `α`
bounded above), and `sup_k (β k * ω k + γ k) < ∞`, then `t` is bounded above. -/
theorem seq_rec_bounded_of_limsup_lt_one {t α β γ ω : ℕ → ℝ}
    (ht : ∀ k, 0 ≤ t k) (hα : ∀ k, 0 ≤ α k)
    (hrec : ∀ k, t (k + 1) ≤ α k * t k + β k * ω k + γ k)
    (hα_bdd : IsBoundedUnder (· ≤ ·) atTop α) (hα_ls : limsup α atTop < 1)
    (hM_bdd : BddAbove (Set.range fun k ↦ β k * ω k + γ k)) :
    BddAbove (Set.range t) := by
  obtain ⟨M, hM⟩ := hM_bdd
  have hM_le : ∀ k, β k * ω k + γ k ≤ max M 0 := fun k ↦
    (hM (Set.mem_range_self k)).trans (le_max_left M 0)
  have hmax_nn : 0 ≤ max M 0 := le_max_right M 0
  let α_hat : ℝ := max ((limsup α atTop + 1) / 2) (1 / 2)
  have hα_hat_pos : 0 < α_hat := lt_max_of_lt_right (by norm_num)
  have hα_hat_lt : α_hat < 1 := max_lt (by linarith) (by norm_num)
  have hls_lt : limsup α atTop < α_hat :=
    lt_of_lt_of_le (by linarith) (le_max_left _ _)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hls_lt hα_bdd)
  let β0 : ℕ → ℝ := fun _ ↦ 0
  let ω0 : ℕ → ℝ := fun _ ↦ 0
  have hrec' : ∀ k, t (k + 1) ≤ α k * t k + β0 k * ω0 k + (β k * ω k + γ k) := fun k ↦ by
    dsimp only [β0, ω0]
    linarith [hrec k]
  have htail_bd : ∀ k : ℕ, t (N + k) ≤ t N + (1 - α_hat)⁻¹ * max M 0 := fun k ↦ by
    rcases k with _ | k
    · have h0 : 0 ≤ (1 - α_hat)⁻¹ * max M 0 :=
        mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hα_hat_lt.le)) hmax_nn
      rw [add_zero]
      linarith
    · have hiter := seq_rec_iter_bound hα hrec' N (k + 1)
      have hprod_le : ∏ j ∈ Ico N (N + (k + 1)), α j ≤ 1 :=
        prod_le_one₀ (fun j _ ↦ hα j) fun j hj ↦ (hN j (mem_Ico.mp hj).1).le.trans hα_hat_lt.le
      have hsum_le :
          ∑ i ∈ Ico N (N + (k + 1)),
              (∏ j ∈ Ico (i + 1) (N + (k + 1)), α j) * (β i * ω i + γ i) ≤
            (1 - α_hat)⁻¹ * max M 0 := by
        have hstep1' :
            ∑ i ∈ Ico N (N + (k + 1)),
                (∏ j ∈ Ico (i + 1) (N + (k + 1)), α j) * (β i * ω i + γ i) ≤
              (∑ i ∈ Ico N (N + (k + 1)), α_hat ^ (N + k - i)) * max M 0 := by
          rw [sum_mul]
          refine sum_le_sum fun i hi ↦ ?_
          obtain ⟨hNi, hiN⟩ := mem_Ico.mp hi
          have hprod_pow :
              ∏ j ∈ Ico (i + 1) (N + (k + 1)), α j ≤ α_hat ^ (N + k - i) := by
            have hle_exp : ∏ j ∈ Ico (i + 1) (N + (k + 1)), α j ≤
                ∏ _j ∈ Ico (i + 1) (N + (k + 1)), α_hat :=
              prod_le_prod₀ (fun j _ ↦ hα j) fun j hj ↦
                (hN j (by have := (mem_Ico.mp hj).1; omega)).le
            rw [prod_const, Nat.card_Ico,
              show N + (k + 1) - (i + 1) = N + k - i by omega] at hle_exp
            exact hle_exp
          have hprod_nn : 0 ≤ ∏ j ∈ Ico (i + 1) (N + (k + 1)), α j :=
            prod_nonneg fun j _ ↦ hα j
          rcases le_total (β i * ω i + γ i) 0 with hneg | hpos
          · exact (mul_nonpos_of_nonneg_of_nonpos hprod_nn hneg).trans
              (mul_nonneg (pow_nonneg hα_hat_pos.le _) hmax_nn)
          · exact mul_le_mul hprod_pow (hM_le i) hpos (pow_nonneg hα_hat_pos.le _)
        have hgeom : ∑ i ∈ Ico N (N + (k + 1)), α_hat ^ (N + k - i) ≤ (1 - α_hat)⁻¹ := by
          have hreindex :
              ∑ i ∈ Ico N (N + (k + 1)), α_hat ^ (N + k - i) =
                ∑ j ∈ range (k + 1), α_hat ^ j := by
            rw [show Ico N (N + (k + 1)) = Ico (0 + N) (k + 1 + N) by
              rw [Nat.zero_add, Nat.add_comm N]]
            rw [← sum_Ico_add (fun i ↦ α_hat ^ (N + k - i)) 0 (k + 1) N]
            simp only [Nat.Ico_zero_eq_range]
            refine sum_bij (fun j _ ↦ k - j) (fun j hj ↦ mem_range.mpr (by
              rw [mem_range] at hj; omega))
              (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [mem_range] at hj₁ hj₂; omega)
              (fun r hr ↦ ⟨k - r, mem_range.mpr (by rw [mem_range] at hr; omega), by
                rw [mem_range] at hr; omega⟩)
              (fun j hj ↦ by rw [mem_range] at hj; congr 1; omega)
          rw [hreindex, geom_sum_eq hα_hat_lt.ne]
          have hsub_neg : α_hat - 1 < 0 := sub_neg.mpr hα_hat_lt
          rw [div_eq_mul_inv, show (α_hat ^ (k + 1) - 1) * (α_hat - 1)⁻¹ =
              (1 - α_hat ^ (k + 1)) * (1 - α_hat)⁻¹ by field_simp [hsub_neg.ne]; ring]
          have hpow_nn : 0 ≤ α_hat ^ (k + 1) := pow_nonneg hα_hat_pos.le _
          have hinv_nn : 0 ≤ (1 - α_hat)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hα_hat_lt.le)
          nlinarith
        exact hstep1'.trans (mul_le_mul_of_nonneg_right hgeom hmax_nn)
      have ht_prod : (∏ j ∈ Ico N (N + (k + 1)), α j) * t N ≤ t N :=
        mul_le_of_le_one_left (ht N) hprod_le
      simp only [β0, ω0, mul_zero, sum_const_zero, add_zero] at hiter
      linarith
  let B : ℝ := max (t N + (1 - α_hat)⁻¹ * max M 0) (∑ i ∈ range N, t i)
  refine ⟨B, ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases le_or_gt N n with hn | hn
  · have hEq : n = N + (n - N) := (Nat.add_sub_of_le hn).symm
    rw [hEq]
    exact (htail_bd (n - N)).trans (le_max_left _ _)
  · have hle_sum : t n ≤ ∑ i ∈ range N, t i :=
      single_le_sum (fun i _ ↦ ht i) (mem_range.mpr hn)
    exact hle_sum.trans (le_max_right _ _)

/-- Sequence boundedness under contractive sum condition
(``, ``):
if `t k ≥ 0`, `α k ∈ [0, 1]`, `α k + β k ≤ 1`, `ω k ≥ 0`, `sup_k ω k < ∞`,
`t (k + 1) ≤ α k * t k + β k * ω k + γ k`, and either `∀ k, α k + γ k ≤ 1` or `∑ |γ k| < ∞`,
then `t` is bounded above. -/
theorem seq_rec_bounded_of_le_one {t α β γ ω : ℕ → ℝ}
    (ht : ∀ k, 0 ≤ t k)
    (hα₀ : ∀ k, 0 ≤ α k) (hα₁ : ∀ k, α k ≤ 1)
    (hαβ : ∀ k, α k + β k ≤ 1)
    (hω₀ : ∀ k, 0 ≤ ω k) (hω_bdd : BddAbove (Set.range ω))
    (hγ : (∀ k, α k + γ k ≤ 1) ∨ Summable fun k ↦ |γ k|)
    (hrec : ∀ k, t (k + 1) ≤ α k * t k + β k * ω k + γ k) :
    BddAbove (Set.range t) := by
  obtain ⟨ω_hat, hω_hat⟩ := hω_bdd
  have hω_le : ∀ k, ω k ≤ max ω_hat 0 := fun k ↦
    (hω_hat (Set.mem_range_self k)).trans (le_max_left ω_hat 0)
  have hω_hat_nn : 0 ≤ max ω_hat 0 := le_max_right ω_hat 0
  let β' : ℕ → ℝ := fun k ↦ max (β k) 0
  have hαβ' : ∀ k, α k + β' k ≤ 1 := fun k ↦ by
    dsimp only [β']
    rcases le_total (β k) 0 with hneg | hpos
    · rw [max_eq_right hneg, add_zero]; exact hα₁ k
    · rw [max_eq_left hpos]; exact hαβ k
  have hIco_eq : ∀ a b : ℕ, Ico a (b + 1) = Icc a b := fun a b ↦ by
    ext x; simp
  have hterm_ω : ∀ m : ℕ,
      ∑ i ∈ Ico 0 (0 + m), (∏ j ∈ Ico (i + 1) (0 + m), α j) * (β i * ω i) ≤ max ω_hat 0 := by
    intro m
    rcases m with _ | m
    · simp [hω_hat_nn]
    · have h1 :
          ∑ i ∈ Ico 0 (0 + (m + 1)), (∏ j ∈ Ico (i + 1) (0 + (m + 1)), α j) * (β i * ω i) ≤
            (∑ i ∈ Icc 0 (0 + m), (∏ j ∈ Icc (i + 1) (0 + m), α j) * β' i) *
              max ω_hat 0 := by
        simp_rw [Nat.zero_add, hIco_eq]
        rw [sum_mul]
        refine sum_le_sum fun i _ ↦ ?_
        have hprod_nn : 0 ≤ ∏ j ∈ Icc (i + 1) m, α j := prod_nonneg fun j _ ↦ hα₀ j
        have hβω : β i * ω i ≤ β' i * max ω_hat 0 := by
          have hβ1 : β i * ω i ≤ β' i * ω i :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (hω₀ i)
          exact hβ1.trans (mul_le_mul_of_nonneg_left (hω_le i) (le_max_right _ _))
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hβω hprod_nn
      have h2 := sum_prod_mul_le_one_sub_prod hα₀ hαβ' 0 m
      have hprod_le : 0 ≤ ∏ i ∈ Icc 0 (0 + m), α i := prod_nonneg fun i _ ↦ hα₀ i
      have hprod_le1 : 1 - ∏ i ∈ Icc 0 (0 + m), α i ≤ 1 := by linarith
      have h3 : (∑ i ∈ Icc 0 (0 + m), (∏ j ∈ Icc (i + 1) (0 + m), α j) * β' i) * max ω_hat 0 ≤
          (1 - ∏ i ∈ Icc 0 (0 + m), α i) * max ω_hat 0 :=
        mul_le_mul_of_nonneg_right h2 hω_hat_nn
      exact h1.trans (h3.trans (mul_le_of_le_one_left hω_hat_nn hprod_le1))
  rcases hγ with hαγ | hγ_sum
  · refine ⟨t 0 + max ω_hat 0 + 1, ?_⟩
    rintro _ ⟨m, rfl⟩
    have hiter := seq_rec_iter_bound hα₀ hrec 0 m
    rw [zero_add] at hiter
    have hprod_t0 : (∏ j ∈ Ico 0 m, α j) * t 0 ≤ t 0 :=
      mul_le_of_le_one_left (ht 0) (prod_le_one₀ (fun j _ ↦ hα₀ j) fun j _ ↦ hα₁ j)
    have hterm_γ : ∑ i ∈ Ico 0 m, (∏ j ∈ Ico (i + 1) m, α j) * γ i ≤ 1 := by
      rcases m with _ | m
      · norm_num
      · simp_rw [hIco_eq]
        have hstep :
            ∑ i ∈ Icc 0 m, (∏ j ∈ Icc (i + 1) m, α j) * γ i =
              ∑ i ∈ Icc 0 (0 + m), (∏ j ∈ Icc (i + 1) (0 + m), α j) * γ i := by
          simp_rw [Nat.zero_add]
        rw [hstep]
        have h2 := sum_prod_mul_le_one_sub_prod hα₀ hαγ 0 m
        have hprod_nn : 0 ≤ ∏ i ∈ Icc 0 (0 + m), α i := prod_nonneg fun i _ ↦ hα₀ i
        linarith
    have hωm := hterm_ω m
    rw [zero_add] at hωm
    linarith
  · refine ⟨t 0 + max ω_hat 0 + ∑' i, |γ i|, ?_⟩
    rintro _ ⟨m, rfl⟩
    have hiter := seq_rec_iter_bound hα₀ hrec 0 m
    rw [zero_add] at hiter
    have hprod_t0 : (∏ j ∈ Ico 0 m, α j) * t 0 ≤ t 0 :=
      mul_le_of_le_one_left (ht 0) (prod_le_one₀ (fun j _ ↦ hα₀ j) fun j _ ↦ hα₁ j)
    have hterm_γ : ∑ i ∈ Ico 0 m, (∏ j ∈ Ico (i + 1) m, α j) * γ i ≤ ∑' i, |γ i| := by
      calc ∑ i ∈ Ico 0 m, (∏ j ∈ Ico (i + 1) m, α j) * γ i
          ≤ ∑ i ∈ Ico 0 m, 1 * |γ i| := by
            refine sum_le_sum fun i _ ↦ ?_
            have hprod_nn : 0 ≤ ∏ j ∈ Ico (i + 1) m, α j := prod_nonneg fun j _ ↦ hα₀ j
            have hprod_le : ∏ j ∈ Ico (i + 1) m, α j ≤ 1 :=
              prod_le_one₀ (fun j _ ↦ hα₀ j) fun j _ ↦ hα₁ j
            exact (mul_le_mul_of_nonneg_left (le_abs_self (γ i)) hprod_nn).trans
              (mul_le_mul_of_nonneg_right hprod_le (abs_nonneg (γ i)))
        _ = ∑ i ∈ range m, |γ i| := by simp [Nat.Ico_zero_eq_range]
        _ ≤ ∑' i, |γ i| := hγ_sum.sum_le_tsum (range m) fun i _ ↦ abs_nonneg (γ i)
    have hωm := hterm_ω m
    rw [zero_add] at hωm
    linarith

/-- Additive sequence convergence criterion (``, ``):
if `t k ≥ 0`, `α k ∈ [0, 1]`, `β k ∈ [0, 1]`, `α k + β k ≤ 1`, `∑ (1 - α k) = ∞`,
`limsup ω k ≤ 0` (guarded), `∑ |γ k| < ∞`, and `t (k + 1) ≤ α k * t k + β k * ω k + γ k`, then
`t k → 0`. -/
theorem seq_rec_tendsto_zero_of_le_one {t α β γ ω : ℕ → ℝ}
    (ht : ∀ k, 0 ≤ t k)
    (hα₀ : ∀ k, 0 ≤ α k) (hα₁ : ∀ k, α k ≤ 1)
    (hβ₀ : ∀ k, 0 ≤ β k) (hαβ : ∀ k, α k + β k ≤ 1)
    (hdiv : ¬ Summable fun k ↦ 1 - α k)
    (hω_bdd : IsBoundedUnder (· ≤ ·) atTop ω) (hω_ls : limsup ω atTop ≤ 0)
    (hγ_sum : Summable fun k ↦ |γ k|)
    (hrec : ∀ k, t (k + 1) ≤ α k * t k + β k * ω k + γ k) :
    Tendsto t atTop (𝓝 0) := by
  have hrec' : ∀ k, t (k + 1) ≤ (1 - (1 - α k)) * t k + (1 - α k) * max (ω k) 0 + |γ k| := by
    intro k
    have hsub : 1 - (1 - α k) = α k := by ring
    have hβ_le : β k ≤ 1 - α k := by linarith [hαβ k]
    have hbw : β k * ω k ≤ (1 - α k) * max (ω k) 0 := by
      rcases le_total (ω k) 0 with hneg | hpos
      · rw [max_eq_right hneg, mul_zero]
        exact mul_nonpos_of_nonneg_of_nonpos (hβ₀ k) hneg
      · rw [max_eq_left hpos]
        exact mul_le_mul_of_nonneg_right hβ_le hpos
    rw [hsub]
    linarith [hrec k, le_abs_self (γ k)]
  have hmax_bdd : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ max (ω k) 0) := by
    obtain ⟨M, hM⟩ := hω_bdd
    rw [eventually_map] at hM
    exact ⟨max M 0, eventually_map.mpr (hM.mono fun _ hk ↦ max_le_max hk le_rfl)⟩
  have hmax_cobdd : IsCoboundedUnder (· ≤ ·) atTop (fun k ↦ max (ω k) 0) :=
    isCoboundedUnder_le_of_le atTop fun _ ↦ le_max_right _ _
  have hmax_ls : limsup (fun k ↦ max (ω k) 0) atTop ≤ 0 := by
    refine le_of_forall_pos_le_add fun c hc ↦ ?_
    rw [zero_add]
    refine limsup_le_of_le hmax_cobdd ?_
    filter_upwards [eventually_lt_of_limsup_lt (hω_ls.trans_lt hc) hω_bdd] with k hk
    exact max_le hk.le hc.le
  exact xu_2002_lem2_5 ht (fun k ↦ sub_nonneg.mpr (hα₁ k)) (fun k ↦ by linarith [hα₀ k])
    hdiv hmax_bdd hmax_ls (fun k ↦ abs_nonneg (γ k)) hγ_sum hrec'

/-- Ratio-bounded sequence convergence criterion
(``, ``):
if `t k ≥ 0`, `α k ∈ [0, 1)`, `β k ≥ 0`, `sup_k (β k / (1 - α k)) < ∞`, `∑ (1 - α k) = ∞`,
`limsup ω k ≤ 0` (guarded), `∑ |γ k| < ∞`, and `t (k + 1) ≤ α k * t k + β k * ω k + γ k`, then
`t k → 0`. -/
theorem seq_rec_tendsto_zero_of_div_bdd {t α β γ ω : ℕ → ℝ}
    (ht : ∀ k, 0 ≤ t k)
    (hα₀ : ∀ k, 0 ≤ α k) (hα₁ : ∀ k, α k < 1)
    (hβ₀ : ∀ k, 0 ≤ β k)
    (hdiv_bdd : BddAbove (Set.range fun k ↦ β k / (1 - α k)))
    (hdiv : ¬ Summable fun k ↦ 1 - α k)
    (hω_bdd : IsBoundedUnder (· ≤ ·) atTop ω) (hω_ls : limsup ω atTop ≤ 0)
    (hγ_sum : Summable fun k ↦ |γ k|)
    (hrec : ∀ k, t (k + 1) ≤ α k * t k + β k * ω k + γ k) :
    Tendsto t atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hdiv_bdd
  have hM_nn : 0 ≤ max M 0 := le_max_right M 0
  let ω' : ℕ → ℝ := fun k ↦ max M 0 * max (ω k) 0
  have hrec' : ∀ k, t (k + 1) ≤ (1 - (1 - α k)) * t k + (1 - α k) * ω' k + |γ k| := by
    intro k
    have hpos : 0 < 1 - α k := sub_pos.mpr (hα₁ k)
    have hq_le : β k / (1 - α k) ≤ max M 0 :=
      (hM (Set.mem_range_self k)).trans (le_max_left M 0)
    have hβ_le : β k ≤ max M 0 * (1 - α k) := (div_le_iff₀ hpos).mp hq_le
    have hbw : β k * ω k ≤ (1 - α k) * ω' k := by
      rcases le_total (ω k) 0 with hneg | hpos_ω
      · have h0 : β k * ω k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hβ₀ k) hneg
        have h1 : 0 ≤ (1 - α k) * ω' k :=
          mul_nonneg hpos.le (mul_nonneg hM_nn (le_max_right _ _))
        exact h0.trans h1
      · dsimp only [ω']
        rw [max_eq_left hpos_ω]
        calc β k * ω k ≤ (max M 0 * (1 - α k)) * ω k := mul_le_mul_of_nonneg_right hβ_le hpos_ω
          _ = (1 - α k) * (max M 0 * ω k) := by ring
    rw [show 1 - (1 - α k) = α k by ring]
    linarith [hrec k, le_abs_self (γ k)]
  have hω'_bdd : IsBoundedUnder (· ≤ ·) atTop ω' := by
    obtain ⟨W, hW⟩ := hω_bdd
    rw [eventually_map] at hW
    refine ⟨max M 0 * max W 0, eventually_map.mpr ?_⟩
    filter_upwards [hW] with k hk
    exact mul_le_mul_of_nonneg_left (max_le_max hk le_rfl) hM_nn
  have hω'_cobdd : IsCoboundedUnder (· ≤ ·) atTop ω' :=
    isCoboundedUnder_le_of_le atTop fun _ ↦ mul_nonneg hM_nn (le_max_right _ _)
  have hω'_ls : limsup ω' atTop ≤ 0 := by
    refine le_of_forall_pos_le_add fun c hc ↦ ?_
    rw [zero_add]
    refine limsup_le_of_le hω'_cobdd ?_
    have hδ : 0 < c / (max M 0 + 1) := div_pos hc (by positivity)
    filter_upwards [eventually_lt_of_limsup_lt (hω_ls.trans_lt hδ) hω_bdd] with k hk
    dsimp only [ω']
    have hmax_le : max (ω k) 0 ≤ c / (max M 0 + 1) := max_le hk.le hδ.le
    have h1 : max M 0 * max (ω k) 0 ≤ max M 0 * (c / (max M 0 + 1)) :=
      mul_le_mul_of_nonneg_left hmax_le hM_nn
    have h2 : max M 0 * (c / (max M 0 + 1)) ≤ c := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [hc]
    exact h1.trans h2
  exact xu_2002_lem2_5 ht (fun k ↦ sub_nonneg.mpr (hα₁ k).le) (fun k ↦ by linarith [hα₀ k])
    hdiv hω'_bdd hω'_ls (fun k ↦ abs_nonneg (γ k)) hγ_sum hrec'

/-- Suzuki's asymptotic regularity lemma (``, Suzuki 2005):
let `(u_k)`, `(v_k)` be bounded sequences in a real Hilbert space `H` and `(α_k)` in `[0, 1]`
satisfy `0 < liminf α_k ≤ limsup α_k < 1`, `u_{k+1} = α_k v_k + (1 - α_k) u_k`, and
`limsup (‖v_{k+1} - v_k‖ - ‖u_{k+1} - u_k‖) ≤ 0`. Then `‖v_k - u_k‖ → 0`. -/
theorem suzuki_2005_lem2_2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u v : ℕ → H} {α : ℕ → ℝ}
    (hu_bdd : Bornology.IsBounded (Set.range u))
    (hv_bdd : Bornology.IsBounded (Set.range v))
    (hα₀ : ∀ k, 0 ≤ α k) (hα₁ : ∀ k, α k ≤ 1)
    (hα_inf : 0 < liminf α atTop) (hα_sup : limsup α atTop < 1)
    (hrec : ∀ k, u (k + 1) = α k • v k + (1 - α k) • u k)
    (hdiff : limsup (fun k ↦ ‖v (k + 1) - v k‖ - ‖u (k + 1) - u k‖) atTop ≤ 0) :
    Tendsto (fun k ↦ ‖v k - u k‖) atTop (𝓝 0) := by
  obtain ⟨Ru, hRu⟩ := isBounded_iff_forall_norm_le.mp hu_bdd
  obtain ⟨Rv, hRv⟩ := isBounded_iff_forall_norm_le.mp hv_bdd
  let K : ℝ := max 0 Rv + max 0 Ru
  have hK_nn : 0 ≤ K := by positivity
  have hvu_le_K : ∀ k l : ℕ, ‖v k - u l‖ ≤ K := fun k l ↦
    (norm_sub_le (v k) (u l)).trans <| add_le_add
      ((hRv _ (Set.mem_range_self k)).trans (le_max_right 0 Rv))
      ((hRu _ (Set.mem_range_self l)).trans (le_max_right 0 Ru))
  have hα_bdd : IsBoundedUnder (· ≤ ·) atTop α := isBoundedUnder_of ⟨1, hα₁⟩
  let d : ℕ → ℝ := fun k ↦ ‖v k - u k‖
  have hd_nn : ∀ k, 0 ≤ d k := fun k ↦ norm_nonneg _
  have hd_le_K : ∀ k, d k ≤ K := fun k ↦ hvu_le_K k k
  have hd_bdd : IsBoundedUnder (· ≤ ·) atTop d := isBoundedUnder_of ⟨K, hd_le_K⟩
  have hd_cobdd : IsCoboundedUnder (· ≤ ·) atTop d :=
    isCoboundedUnder_le_of_le atTop hd_nn
  have hdiff_bdd : IsBoundedUnder (· ≤ ·) atTop
      (fun k ↦ ‖v (k + 1) - v k‖ - ‖u (k + 1) - u k‖) :=
    isBoundedUnder_of ⟨2 * K, fun k ↦ by
      have hv1 := (norm_sub_le (v (k + 1)) (v k)).trans
        (add_le_add ((hRv _ (Set.mem_range_self _)).trans (le_max_right 0 Rv))
          ((hRv _ (Set.mem_range_self _)).trans (le_max_right 0 Rv)))
      have hu1 := norm_nonneg (u (k + 1) - u k)
      have hRu_nn : 0 ≤ max 0 Ru := le_max_left 0 Ru
      dsimp only [K]; linarith⟩
  have hc_nn : 0 ≤ limsup d atTop :=
    le_limsup_of_frequently_le (Frequently.of_forall hd_nn) hd_bdd
  suffices hc_eq : limsup d atTop = 0 by
    refine squeeze_zero hd_nn (fun _ ↦ le_rfl) ?_
    exact tendsto_of_le_liminf_of_limsup_le
      (le_liminf_of_le hd_bdd.isCoboundedUnder_ge (Eventually.of_forall hd_nn))
      hc_eq.le hd_bdd (isBoundedUnder_of ⟨0, hd_nn⟩)
  by_contra hc_ne
  set c : ℝ := limsup d atTop
  have hc_pos : 0 < c := lt_of_le_of_ne hc_nn (Ne.symm hc_ne)
  let a : ℝ := liminf α atTop / 2
  let b : ℝ := (limsup α atTop + 1) / 2
  have ha_pos : 0 < a := half_pos hα_inf
  have hb_lt : b < 1 := by dsimp only [b]; linarith
  have hα_ls_nn : 0 ≤ limsup α atTop :=
    le_limsup_of_frequently_le (Frequently.of_forall hα₀) hα_bdd
  have hb_pos : 0 < b := by dsimp only [b]; linarith
  have ha_ev : ∀ᶠ k in atTop, a < α k :=
    eventually_lt_of_lt_liminf (by dsimp only [a]; linarith) (isBoundedUnder_of ⟨0, hα₀⟩)
  have hb_ev : ∀ᶠ k in atTop, α k < b :=
    eventually_lt_of_limsup_lt (by dsimp only [b]; linarith) hα_bdd
  obtain ⟨m, hm⟩ := exists_nat_gt ((K + 1) / (a * c))
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    rw [hm_zero] at hm
    have hpos_div : 0 < (K + 1) / (a * c) := by positivity
    simp only [Nat.cast_zero] at hm
    linarith
  have hm_ineq : (m : ℝ) * a * c > K + 1 := by
    have hac : 0 < a * c := mul_pos ha_pos hc_pos
    calc (m : ℝ) * a * c = (m : ℝ) * (a * c) := by ring
      _ > ((K + 1) / (a * c)) * (a * c) := mul_lt_mul_of_pos_right hm hac
      _ = K + 1 := div_mul_cancel₀ _ hac.ne'
  have h1mb_pos : 0 < 1 - b := sub_pos.mpr hb_lt
  let θ : ℝ := min (c / 2) ((1 - b) ^ m / (2 * ((m : ℝ) + 1) ^ 2 + 2))
  have hθ_pos : 0 < θ := lt_min (half_pos hc_pos) (by positivity)
  have hev_all : ∀ᶠ k in atTop,
      a < α k ∧ α k < b ∧ d k ≤ c + θ ∧ ‖v (k + 1) - v k‖ - ‖u (k + 1) - u k‖ ≤ θ :=
    ha_ev.and (hb_ev.and ((eventually_lt_of_limsup_lt (lt_add_of_pos_right c hθ_pos) hd_bdd).mono
      (fun _ h ↦ h.le) |>.and ((eventually_lt_of_limsup_lt (hdiff.trans_lt hθ_pos)
      hdiff_bdd).mono fun _ h ↦ h.le)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_all
  have hfreq : ∃ n ≥ N + m, c - θ < d n := by
    have hlt : c - θ < limsup d atTop := sub_lt_self c hθ_pos
    obtain ⟨n, hn_ge, hn_lt⟩ := (frequently_atTop.mp (frequently_lt_of_lt_limsup hd_cobdd hlt))
      (N + m)
    exact ⟨n, hn_ge, hn_lt⟩
  obtain ⟨n₀, hn₀_ge, hn₀_gt⟩ := hfreq
  let n : ℕ := n₀ - m
  have hn_ge_N : N ≤ n := by omega
  have hn_add_m : n + m = n₀ := Nat.sub_add_cancel (by omega)
  let r : ℝ := c + θ
  have hr_pos : 0 < r := by positivity
  let S : ℕ → ℝ := fun k ↦ ∑ j ∈ Ico k m, α (n + j)
  have hS_step : ∀ k < m, S k = α (n + k) + S (k + 1) := fun k hk ↦ by
    dsimp only [S]
    rw [sum_eq_sum_Ico_succ_bot hk]
  have hS_m : S m = 0 := by simp [S]
  have hS_0 : (m : ℝ) * a ≤ S 0 := by
    dsimp only [S]
    calc (m : ℝ) * a = ∑ _j ∈ Ico 0 m, a := by
          rw [sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Ico 0 m, α (n + j) := sum_le_sum fun j _ ↦ (hN (n + j) (by omega)).1.le
  have hvn_diff : ∀ j, n + j ≥ N → ‖v (n + (j + 1)) - v (n + j)‖ ≤ α (n + j) * r + θ := by
    intro j hj
    have hjN := hN (n + j) hj
    have hu_step : u (n + j + 1) - u (n + j) = α (n + j) • (v (n + j) - u (n + j)) := by
      rw [hrec (n + j), sub_smul, one_smul, smul_sub]
      abel
    have hu_norm : ‖u (n + j + 1) - u (n + j)‖ = α (n + j) * d (n + j) := by
      rw [hu_step, norm_smul, Real.norm_of_nonneg (hα₀ (n + j))]
    have hdiff_j : ‖v (n + (j + 1)) - v (n + j)‖ - ‖u (n + j + 1) - u (n + j)‖ ≤ θ := by
      simpa only [Nat.add_assoc] using hjN.2.2.2
    have hd_j : d (n + j) ≤ r := hjN.2.2.1
    have hα_j : 0 ≤ α (n + j) := hα₀ (n + j)
    linarith [hdiff_j, mul_le_mul_of_nonneg_left hd_j hα_j]
  have hvn_seg : ∀ k ≤ m, ‖v (n + m) - v (n + k)‖ ≤ S k * r + ((m - k : ℕ) : ℝ) * θ := by
    intro k hk
    have heq_sum : v (n + m) - v (n + k) =
        ∑ j ∈ Ico k m, (v (n + (j + 1)) - v (n + j)) := by
      have htel :
          ∑ j ∈ Ico k m, (v (n + (j + 1)) - v (n + j)) = v (n + m) - v (n + k) := by
        have hind : ∀ p : ℕ, k ≤ p →
            ∑ j ∈ Ico k p, (v (n + (j + 1)) - v (n + j)) = v (n + p) - v (n + k) := fun p hp ↦ by
          induction p with
          | zero =>
            have hk0 : k = 0 := by omega
            rw [hk0]
            simp
          | succ p ihp =>
            rcases eq_or_lt_of_le hp with rfl | hlt
            · simp
            · have hk_p : k ≤ p := by omega
              rw [sum_Ico_succ_top hk_p, ihp hk_p, ← Nat.add_assoc]
              abel
        exact hind m hk
      exact htel.symm
    rw [heq_sum]
    calc ‖∑ j ∈ Ico k m, (v (n + (j + 1)) - v (n + j))‖
        ≤ ∑ j ∈ Ico k m, ‖v (n + (j + 1)) - v (n + j)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Ico k m, (α (n + j) * r + θ) :=
          sum_le_sum fun j hj ↦ hvn_diff j (by have := (mem_Ico.mp hj).1; omega)
      _ = S k * r + ((m - k : ℕ) : ℝ) * θ := by
          rw [sum_add_distrib, ← sum_mul, sum_const, Nat.card_Ico, nsmul_eq_mul]
  let E : ℕ → ℝ := fun j ↦ (1 - b)⁻¹ ^ j * (2 * θ + (j : ℝ) * ((m : ℝ) * θ))
  have hE_back : ∀ j : ℕ, (E j + ((m : ℝ) * θ)) / (1 - b) ≤ E (j + 1) := fun j ↦ by
    dsimp only [E]
    have hpow_ge : 1 ≤ (1 - b)⁻¹ ^ j :=
      one_le_pow₀ ((one_le_inv₀ h1mb_pos).mpr (by linarith [hb_pos]))
    have hmul : (m : ℝ) * θ ≤ (1 - b)⁻¹ ^ j * ((m : ℝ) * θ) :=
      le_mul_of_one_le_left (by positivity) hpow_ge
    rw [pow_succ, div_eq_mul_inv, Nat.cast_succ]
    have h1 :
        ((1 - b)⁻¹ ^ j * (2 * θ + (j : ℝ) * ((m : ℝ) * θ)) + (m : ℝ) * θ) * (1 - b)⁻¹ ≤
          ((1 - b)⁻¹ ^ j * (2 * θ + (j : ℝ) * ((m : ℝ) * θ)) +
            (1 - b)⁻¹ ^ j * ((m : ℝ) * θ)) * (1 - b)⁻¹ :=
      mul_le_mul_of_nonneg_right (add_le_add_right hmul _) (inv_nonneg.mpr h1mb_pos.le)
    refine h1.trans_eq ?_
    ring
  have hB_back : ∀ j ≤ m,
      (1 + S (m - j)) * r - E j ≤ ‖v (n + m) - u (n + (m - j))‖ := by
    intro j hj
    induction j with
    | zero =>
      simp only [Nat.sub_zero, hS_m, add_zero, one_mul, E, pow_zero, Nat.cast_zero, zero_mul,
        add_zero, hn_add_m]
      change r - 2 * θ ≤ d n₀
      dsimp only [r]
      linarith
    | succ j ih =>
      have hj_le : j ≤ m := by omega
      have ih' := ih hj_le
      have hk_eq : m - (j + 1) + 1 = m - j := by omega
      set k : ℕ := m - (j + 1)
      have hk_lt : k < m := by omega
      have hN_k := hN (n + k) (by omega)
      have h1mα_pos : 0 < 1 - α (n + k) := by linarith [hN_k.2.1]
      have h1mα_ge : 1 - b ≤ 1 - α (n + k) := by linarith [hN_k.2.1]
      have htri :
          ‖v (n + m) - u (n + k + 1)‖ ≤
            α (n + k) * ‖v (n + m) - v (n + k)‖ + (1 - α (n + k)) * ‖v (n + m) - u (n + k)‖ := by
        have hsplit :
            v (n + m) - u (n + k + 1) =
              α (n + k) • (v (n + m) - v (n + k)) + (1 - α (n + k)) • (v (n + m) - u (n + k)) := by
          rw [hrec (n + k)]
          module
        rw [hsplit]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (hα₀ _),
          Real.norm_of_nonneg (sub_nonneg.mpr (hα₁ _))]
      rw [show n + (m - j) = n + k + 1 by omega] at ih'
      have hseg := hvn_seg k hk_lt.le
      have hmk_le : ((m - k : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m k
      have hmθ : α (n + k) * (((m - k : ℕ) : ℝ) * θ) ≤ (m : ℝ) * θ :=
        (mul_le_of_le_one_left (by positivity) (hα₁ _)).trans
          (mul_le_mul_of_nonneg_right hmk_le hθ_pos.le)
      have hSk := hS_step k hk_lt
      rw [hk_eq] at hSk
      have hnum : (1 - α (n + k)) * ((1 + S k) * r) ≤
          ((1 + S (m - j)) * r - α (n + k) * (S k * r)) := by
        rw [hSk]
        ring_nf
        exact le_rfl
      have hbound_mul : (1 - α (n + k)) * ((1 + S k) * r) - (E j + (m : ℝ) * θ) ≤
          (1 - α (n + k)) * ‖v (n + m) - u (n + k)‖ := by
        nlinarith [mul_le_mul_of_nonneg_left hseg (hα₀ (n + k))]
      have hdiv_step : (1 + S k) * r - (E j + (m : ℝ) * θ) / (1 - α (n + k)) ≤
          ‖v (n + m) - u (n + k)‖ := by
        have := div_le_div_of_nonneg_right hbound_mul h1mα_pos.le
        rw [sub_div, mul_div_cancel_left₀ _ h1mα_pos.ne',
          mul_div_cancel_left₀ _ h1mα_pos.ne'] at this
        exact this
      have hE_le : (E j + (m : ℝ) * θ) / (1 - α (n + k)) ≤ (E j + (m : ℝ) * θ) / (1 - b) := by
        have hEnn : 0 ≤ E j + (m : ℝ) * θ := by positivity
        exact div_le_div_of_nonneg_left hEnn h1mb_pos h1mα_ge
      linarith [hE_back j]
  have hB0 := hB_back m le_rfl
  rw [Nat.sub_self, add_zero] at hB0
  have hEm_bound : E m ≤ 1 := by
    dsimp only [E]
    have hpoly : 2 + (m : ℝ) * (m : ℝ) ≤ 2 * ((m : ℝ) + 1) ^ 2 + 2 := by nlinarith
    have hθ_le : θ ≤ (1 - b) ^ m / (2 * ((m : ℝ) + 1) ^ 2 + 2) := min_le_right _ _
    have h2m : 2 * θ + (m : ℝ) * ((m : ℝ) * θ) = (2 + (m : ℝ) * (m : ℝ)) * θ := by ring
    have hinv_pow : (1 - b)⁻¹ ^ m * (1 - b) ^ m = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ h1mb_pos.ne', one_pow]
    calc (1 - b)⁻¹ ^ m * (2 * θ + (m : ℝ) * ((m : ℝ) * θ))
        = (1 - b)⁻¹ ^ m * ((2 + (m : ℝ) * (m : ℝ)) * θ) := by rw [h2m]
      _ ≤ (1 - b)⁻¹ ^ m * ((2 + (m : ℝ) * (m : ℝ)) *
            ((1 - b) ^ m / (2 * ((m : ℝ) + 1) ^ 2 + 2))) := by
          gcongr
      _ = ((2 + (m : ℝ) * (m : ℝ)) / (2 * ((m : ℝ) + 1) ^ 2 + 2)) *
            ((1 - b)⁻¹ ^ m * (1 - b) ^ m) := by ring
      _ = (2 + (m : ℝ) * (m : ℝ)) / (2 * ((m : ℝ) + 1) ^ 2 + 2) := by rw [hinv_pow, mul_one]
      _ ≤ 1 := (div_le_one (by positivity)).mpr hpoly
  have hS0_r : (1 + (m : ℝ) * a) * c ≤ (1 + S 0) * r := by
    have hr_ge : c ≤ r := le_add_of_nonneg_right hθ_pos.le
    nlinarith [hS_0, show (0 : ℝ) ≤ (m : ℝ) * a by positivity]
  have hcontra : K < ‖v (n + m) - u n‖ := by linarith
  exact not_lt_of_ge (hvu_le_K (n + m) n) hcontra

/-- Additive quasi-Fejér convergence (``):
if `(a_k)` and `(b_k)` are nonnegative real sequences with `∑ b_k < ∞` and `a_{k+1} ≤ a_k + b_k`
for all `k`, then `a_k → liminf a_k ∈ [0, ∞)`. -/
theorem tendsto_liminf_of_le_add_summable {a b : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (hb_sum : Summable b)
    (hrec : ∀ k, a (k + 1) ≤ a k + b k) :
    0 ≤ liminf a atTop ∧ Tendsto a atTop (𝓝 (liminf a atTop)) := by
  have hrec0 : ∀ k, a (k + 1) ≤ a k - 0 + b k := fun k ↦ by simpa only [sub_zero] using hrec k
  obtain ⟨_, _, l, hl0, hlim⟩ := quasi_fejer_additive ha (fun _ ↦ le_rfl) hb hrec0 hb_sum
  have hli : l = liminf a atTop := hlim.liminf_eq.symm
  subst hli
  exact ⟨hl0, hlim⟩

/-- Norm-square inner-product inequality (``, Marino–Xu 2004):
first form `‖x + y‖² ≤ ‖x‖² + 2 ⟪y, x + y⟫`. -/
theorem norm_add_sq_le_add_two_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) : ‖x + y‖ ^ 2 ≤ ‖x‖ ^ 2 + 2 * ⟪y, x + y⟫_ℝ := by
  have hx : ‖x‖ ^ 2 = ‖x + y‖ ^ 2 - 2 * ⟪y, x + y⟫_ℝ + ‖y‖ ^ 2 := by
    have hsub : x = (x + y) - y := by abel
    conv_lhs => rw [hsub, norm_sub_sq_real, real_inner_comm]
  linarith [sq_nonneg ‖y‖]

/-- Norm-square Cauchy–Schwarz inequality (``, Marino–Xu 2004):
second form `‖x + y‖² ≤ ‖x‖² + 2 ‖y‖ ‖x + y‖`. -/
theorem norm_add_sq_le_add_two_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) : ‖x + y‖ ^ 2 ≤ ‖x‖ ^ 2 + 2 * ‖y‖ * ‖x + y‖ := by
  have hcs : ⟪y, x + y⟫_ℝ ≤ ‖y‖ * ‖x + y‖ := real_inner_le_norm y (x + y)
  linarith [norm_add_sq_le_add_two_inner x y]

/-- Norm-square triangle inequality (``, Marino–Xu 2004):
third form `‖x + y‖² ≤ ‖x‖² + ‖y‖ (2 ‖x‖ + ‖y‖)`. -/
theorem norm_add_sq_le_add_mul {H : Type*} [NormedAddCommGroup H]
    (x y : H) : ‖x + y‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖y‖ * (2 * ‖x‖ + ‖y‖) := by
  have htri : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  linarith

end SequencePreliminaries

end Papers.arxiv_2110_07015
