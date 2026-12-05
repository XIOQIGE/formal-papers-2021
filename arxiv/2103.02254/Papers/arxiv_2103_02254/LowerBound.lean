/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volker Mayer, Mariusz Urbański, "The exact
   value of Hausdorff dimension of escaping sets of class $${\mathcal {B}}$$ meromorphic
   functions", arXiv:2103.02254, https://arxiv.org/abs/2103.02254, DOI:
   https://doi.org/10.1007/s00039-021-00582-4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.Nonautonomous.Bowen
public import Papers.arxiv_2103_02254.BranchContraction

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Nat.Nth
import Papers.arxiv_2103_02254.Setup

/-!
# Section 5 Lower Bound for Hausdorff Dimension of Escaping Sets in Class $\mathcal{B}$

This module completes Section 5 ("Lower bound") of Volker Mayer and Mariusz Urbański,
*The exact value of Hausdorff dimension of escaping sets of class $\mathcal{B}$ meromorphic
functions* (`main.tex`), building on
`Papers.«arxiv-2103.02254».ConeDesingularization` (Lemmas 5.1–5.2 and the Section 5.2 convexity
erratum) and `Papers.«arxiv-2103.02254».BranchContraction` (Lemmas 5.3–5.5):

1. `exists_subexponential_interpolation_blocks` (**Lemma 5.6**): interpolates divergent
   pole-series blocks `I n = {l_seq n} ×ˢ Finset.Icc (j_seq (l_seq n)) (h_seq n)` with
   `(I (n + 1)).card ≤ (I n).card + 1`, `HasSubexponentialGrowth I`, and weighted block sum `≥ 2`.
2. `le_dimH_meromorphicOrbitInSet_poleSeriesCriticalExponentOn`: constructs the
   non-autonomous conformal IFS of 3-step desingularized inverse branches on the convex sector
   `Ω`, applies Bowen's formula (`Dynamics.le_dimH_nonautoLimitSet`) and Lipschitz transfer via
   `desingInv`, and injects the limit set under `desingPow M` into `meromorphicOrbitInSet`.
3. `lt_dimH_meromorphicEventuallyLargeSet_of_not_poleSeriesSummable` and
   `lt_dimH_meromorphicEventuallyLargeSet_of_divergent_at_criticalExponent`
   (**Remark 7.5** strict inequality): under divergence at $t \ge 0$, constructs a finite-alphabet
   autonomous 3-step IFS inside $\mathcal{I}_R(f)$ of strictly larger dimension $t' > t$.
4. `le_dimH_meromorphicOrbitInSet_poleSeriesCriticalExponentLE` (**Proposition 5.7**),
   `le_dimH_meromorphicEscapingSet_of_infinite_poles`, and
   `le_dimH_meromorphicEscapingSet_of_inClassB` (**Theorem 1.3 lower half**).

## Main declarations

* `exists_subexponential_interpolation_blocks`
* `le_dimH_meromorphicOrbitInSet_poleSeriesCriticalExponentOn`
* `lt_dimH_meromorphicEventuallyLargeSet_of_not_poleSeriesSummable`
* `lt_dimH_meromorphicEventuallyLargeSet_of_divergent_at_criticalExponent`
* `le_dimH_meromorphicOrbitInSet_poleSeriesCriticalExponentLE`
* `le_dimH_meromorphicEscapingSet_of_infinite_poles`
* `le_dimH_meromorphicEscapingSet_of_inClassB`

## Source correspondence

Corresponds to `main.tex` Section 5.3–5.4 and Remark 7.5:
* Lemma `\ref{36}` (`exists_subexponential_interpolation_blocks`),
* Proposition `\ref{prop lower bd}`
  (`le_dimH_meromorphicOrbitInSet_poleSeriesCriticalExponentLE`),
* Theorem `\ref{theo main}` lower bound (`le_dimH_meromorphicEscapingSet_of_inClassB`),
* Remark 7.5 (`main.tex:1562–1567`, strict inequality on $\mathcal{I}_R(f)$ under divergence:
  `lt_dimH_meromorphicEventuallyLargeSet_of_divergent_at_criticalExponent`).

## Formalization notes

* See `Papers.«arxiv-2103.02254».ConeDesingularization` for the Section 5.2 (`7π / 4` vs `< π`)
  cone-convexity witness and repair (`not_convex_desingInv_seven_pi_div_four` and
  `convex_desingInv_repaired_cone_one`), which ensures convexity of `Ω` for `M = 1` as
  required by Bowen's formula here.
-/

@[expose] public section

namespace Papers.arxiv_2103_02254

open Dynamics Filter MeasureTheory Metric OnePoint Set Topology ValueDistribution
open scoped ENNReal NNReal Real

/-! ### Subexponential Interpolation and Escaping Lower Bound -/

section EscapingLowerBound

private lemma exists_block_end_ge {j_seq : ℕ → ℕ} {b d : ℕ → ℝ} (hb_pos : ∀ l, 0 < b l)
    (hd_nonneg : ∀ j, 0 ≤ d j) {t : ℝ} (hdiv : ¬ Summable (fun j : ℕ ↦ d j ^ t))
    (C : ℝ) (hC_nn : 0 ≤ C) (l : ℕ) :
    ∃ K₀ : ℕ, j_seq l ≤ K₀ ∧ C ≤ b l ^ t * ∑ j ∈ Finset.Icc (j_seq l) K₀, d j ^ t := by
  have hterm_nn : ∀ j, 0 ≤ d j ^ t := fun j ↦ Real.rpow_nonneg (hd_nonneg j) t
  have hbt_pos : 0 < b l ^ t := Real.rpow_pos_of_pos (hb_pos l) t
  have hdiv_tail : ¬ Summable (fun k : ℕ ↦ d (k + j_seq l) ^ t) := by
    rw [_root_.summable_nat_add_iff (f := fun j : ℕ ↦ d j ^ t) (j_seq l)]
    exact hdiv
  have hnot_bdd : ¬ ∀ m : ℕ, ∑ k ∈ Finset.range m, d (k + j_seq l) ^ t ≤ C / b l ^ t := by
    intro hbdd
    exact hdiv_tail (summable_of_sum_range_le (fun k ↦ hterm_nn _) hbdd)
  push Not at hnot_bdd
  obtain ⟨m, hm_gt⟩ := hnot_bdd
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [Finset.range_zero, Finset.sum_empty] at hm_gt
    exact (div_nonneg hC_nn hbt_pos.le).not_gt hm_gt
  let K₀ := j_seq l + (m - 1)
  have hsum_eq : ∑ j ∈ Finset.Icc (j_seq l) K₀, d j ^ t =
      ∑ k ∈ Finset.range m, d (k + j_seq l) ^ t := by
    refine Finset.sum_bij (fun j _ ↦ j - j_seq l) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro k hk; rw [Finset.mem_range] at hk
      refine ⟨k + j_seq l, Finset.mem_Icc.mpr ⟨by omega, by dsimp [K₀]; omega⟩, by omega⟩
    · intro j hj; rw [Finset.mem_Icc] at hj; simp [Nat.sub_add_cancel hj.1]
  refine ⟨K₀, by omega, ?_⟩
  rw [hsum_eq]
  have h1 := (div_lt_iff₀ hbt_pos).mp hm_gt
  linarith

/-- **Lemma 5.6 (Subexponential-growth block interpolation)**: given a divergent nonnegative series
$\sum_{j=0}^\infty d_j^t = +\infty$, positive scales $b_l > 0$, and an index sequence $(j_l)$, there
exist finite index blocks $I_n = \{l_n\} \times [j_{l_n}, h_n]$ with $l_n \to \infty$,
$(I_{n+1}).\mathrm{card} \le (I_n).\mathrm{card} + 1$,
`HasSubexponentialGrowth I`, and weighted block sum $\ge 2$ at every level $n$. -/
theorem exists_subexponential_interpolation_blocks
    (j_seq : ℕ → ℕ) {b d : ℕ → ℝ} (hb_pos : ∀ l, 0 < b l) (hd_nonneg : ∀ j, 0 ≤ d j)
    {t : ℝ} (hdiv : ¬ Summable (fun j : ℕ ↦ d j ^ t)) :
    ∃ (I : ℕ → Finset (ℕ × ℕ)) (l_seq h_seq : ℕ → ℕ),
      Tendsto l_seq atTop atTop ∧
      (∀ n, (I n).Nonempty) ∧
      (∀ n, I n = {l_seq n} ×ˢ Finset.Icc (j_seq (l_seq n)) (h_seq n)) ∧
      (∀ n, j_seq (l_seq n) ≤ h_seq n) ∧
      (∀ n, (I (n + 1)).card ≤ (I n).card + 1) ∧
      HasSubexponentialGrowth I ∧
      (∀ n, 2 ≤ b (l_seq n) ^ t * ∑ j ∈ Finset.Icc (j_seq (l_seq n)) (h_seq n), d j ^ t) := by
  have hterm_nn : ∀ j, 0 ≤ d j ^ t := fun j ↦ Real.rpow_nonneg (hd_nonneg j) t
  choose K0 hK0_ge hK0_sum using exists_block_end_ge hb_pos hd_nonneg hdiv 2 zero_le_two
  let k_seq : ℕ → ℕ :=
    Nat.rec (K0 0) fun l prev ↦ max (K0 (l + 1)) (j_seq (l + 1) + (prev - j_seq l))
  have hk_ge : ∀ l, K0 l ≤ k_seq l := fun l ↦ by
    cases l with
    | zero => exact le_rfl
    | succ l => exact le_max_left _ _
  have hj_le_k : ∀ l, j_seq l ≤ k_seq l := fun l ↦ (hK0_ge l).trans (hk_ge l)
  have hk_step : ∀ l, k_seq l - j_seq l ≤ k_seq (l + 1) - j_seq (l + 1) := fun l ↦ by
    change k_seq l - j_seq l ≤
      max (K0 (l + 1)) (j_seq (l + 1) + (k_seq l - j_seq l)) - j_seq (l + 1)
    have := le_max_right (K0 (l + 1)) (j_seq (l + 1) + (k_seq l - j_seq l))
    omega
  let N : ℕ → ℕ := fun l ↦ k_seq l - j_seq l + 1
  have hN_mono : ∀ l, N l ≤ N (l + 1) := fun l ↦ by dsimp [N]; have := hk_step l; omega
  let s : ℕ → ℕ := Nat.rec 0 fun l prev ↦ prev + (N (l + 1) - N l) + 1
  have hs_zero : s 0 = 0 := rfl
  have hs_succ : ∀ l, s (l + 1) = s l + (N (l + 1) - N l) + 1 := fun _ ↦ rfl
  have hs_strict : StrictMono s := strictMono_nat_of_lt_succ fun l ↦ by rw [hs_succ]; omega
  have hs_unbdd : ∀ n : ℕ, ∃ l : ℕ, n < s (l + 1) := fun n ↦
    ⟨n, lt_of_le_of_lt (hs_strict.id_le n) (hs_strict (Nat.lt_succ_self n))⟩
  let l_seq : ℕ → ℕ := fun n ↦ Nat.find (hs_unbdd n)
  have hl_upper : ∀ n, n < s (l_seq n + 1) := fun n ↦ Nat.find_spec (hs_unbdd n)
  have hl_lower : ∀ n, s (l_seq n) ≤ n := fun n ↦ by
    cases h0 : l_seq n with
    | zero => rw [hs_zero]; exact Nat.zero_le n
    | succ l' => exact not_lt.mp (Nat.find_min (hs_unbdd n) (show l' < l_seq n by rw [h0]; omega))
  let h_seq : ℕ → ℕ := fun n ↦ k_seq (l_seq n) + (n - s (l_seq n))
  let I : ℕ → Finset (ℕ × ℕ) := fun n ↦ {l_seq n} ×ˢ Finset.Icc (j_seq (l_seq n)) (h_seq n)
  have hj_le_h : ∀ n, j_seq (l_seq n) ≤ h_seq n := fun n ↦ by
    dsimp [h_seq]; exact (hj_le_k (l_seq n)).trans (Nat.le_add_right _ _)
  have hI_card : ∀ n, (I n).card = N (l_seq n) + (n - s (l_seq n)) := fun n ↦ by
    dsimp [I, N, h_seq]
    rw [Finset.card_product, Finset.card_singleton, one_mul, Nat.card_Icc]
    have := hj_le_k (l_seq n)
    omega
  have hl_tendsto : Tendsto l_seq atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro L
    refine ⟨s L, fun n hn ↦ ?_⟩
    have hlt' : L < l_seq n + 1 := hs_strict.lt_iff_lt.mp (hn.trans_lt (hl_upper n))
    omega
  have hI_ne : ∀ n, (I n).Nonempty := fun n ↦
    (Finset.singleton_nonempty _).product
      ⟨j_seq (l_seq n), Finset.mem_Icc.mpr ⟨le_rfl, hj_le_h n⟩⟩
  have hI_step : ∀ n, (I (n + 1)).card ≤ (I n).card + 1 := fun n ↦ by
    rw [hI_card (n + 1), hI_card n]
    have hlow := hl_lower n
    have hup := hl_upper n
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hup) with hlt_succ | heq_succ
    · have hl_eq : l_seq (n + 1) = l_seq n := by
        apply le_antisymm
        · exact Nat.find_min' (hs_unbdd (n + 1)) hlt_succ
        · have h1 : s (l_seq n) < s (l_seq (n + 1) + 1) :=
            (hlow.trans (Nat.le_succ n)).trans_lt (hl_upper (n + 1))
          have : l_seq n < l_seq (n + 1) + 1 :=
            not_le.mp fun hge ↦ h1.not_ge (hs_strict.monotone hge)
          omega
      rw [hl_eq]; omega
    · have hl_eq : l_seq (n + 1) = l_seq n + 1 := by
        apply le_antisymm
        · exact Nat.find_min' (hs_unbdd (n + 1))
            (by
              have h_eq : n + 1 = s (l_seq n + 1) :=
                (Nat.succ_eq_add_one n).symm.trans heq_succ
              exact h_eq ▸ hs_strict (Nat.lt_succ_self (l_seq n + 1)))
        · have h1 : s (l_seq n + 1) ≤ n + 1 := heq_succ.symm.le
          have h2 : s (l_seq n + 1) < s (l_seq (n + 1) + 1) := h1.trans_lt (hl_upper (n + 1))
          have : l_seq n + 1 < l_seq (n + 1) + 1 :=
            not_le.mp fun hge ↦ h2.not_ge (hs_strict.monotone hge)
          omega
      rw [hl_eq]
      have hs_eq := hs_succ (l_seq n)
      have hN := hN_mono (l_seq n)
      omega
  have hI_subexp : HasSubexponentialGrowth I :=
    hasSubexponentialGrowth_of_card_succ_le hI_ne hI_step
  have hsum_ge2 : ∀ n, 2 ≤ b (l_seq n) ^ t *
      ∑ j ∈ Finset.Icc (j_seq (l_seq n)) (h_seq n), d j ^ t := fun n ↦ by
    have hsub : Finset.Icc (j_seq (l_seq n)) (K0 (l_seq n)) ⊆
        Finset.Icc (j_seq (l_seq n)) (h_seq n) := by
      intro j hj; rw [Finset.mem_Icc] at hj ⊢
      exact ⟨hj.1, hj.2.trans ((hk_ge (l_seq n)).trans (Nat.le_add_right _ _))⟩
    have hsum_le : ∑ j ∈ Finset.Icc (j_seq (l_seq n)) (K0 (l_seq n)), d j ^ t ≤
        ∑ j ∈ Finset.Icc (j_seq (l_seq n)) (h_seq n), d j ^ t :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hterm_nn j
    exact (hK0_sum (l_seq n)).trans
      (mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg (hb_pos _).le t))
  exact ⟨I, l_seq, h_seq, hl_tendsto, hI_ne, fun _ ↦ rfl, hj_le_h, hI_step, hI_subexp, hsum_ge2⟩


private lemma foldr_nonautoComp_eq {ι : Type*} (Φ : ℕ → ι → ℂ → ℂ) {n : ℕ} (w : Fin n → ι) :
    nonautoComp Φ w = Fin.foldr n (fun k acc ↦ Φ k.1 (w k) ∘ acc) id := by
  induction n generalizing Φ with
  | zero => ext z; simp [nonautoComp_zero]
  | succ n ih =>
    ext z
    rw [nonautoComp_succ, Fin.foldr_succ, Function.comp_apply]
    congr 1
    have hsub := congrFun (ih (fun k ↦ Φ (k + 1)) (fun j ↦ w j.succ)) z
    simpa [Nat.add_comm] using hsub

private lemma prod_le_nonautoSupDerivNorm {ι : Type*} {Ω : Set ℂ} {I : ℕ → Finset ι}
    {Φ : ℕ → ι → ℂ → ℂ} (hCIFS : IsNonautonomousCIFS Ω I Φ) (hne_Ω : Ω.Nonempty)
    {d : ℕ → ι → ℝ} (hd_nn : ∀ k p, 0 ≤ d k p)
    (hd_le : ∀ k, ∀ p ∈ I k, ∀ ξ ∈ Ω, d k p ≤ ‖deriv (Φ k p) ξ‖) :
    ∀ {n : ℕ} {w : Fin n → ι}, w ∈ nonautoWords I n →
      ∏ k : Fin n, d k (w k) ≤ nonautoSupDerivNorm Ω Φ w := by
  obtain ⟨ξ₀, hξ₀⟩ := hne_Ω
  have hmaps : ∀ k, ∀ p ∈ I k, MapsTo (Φ k p) Ω Ω := fun _ _ hp ↦ hCIFS.mapsTo_step hp
  have hdiff_tail : ∀ (k n : ℕ) (w : Fin n → ι),
      (∀ j : Fin n, w j ∈ I (k + j)) →
      DifferentiableOn ℂ (nonautoComp (fun m ↦ Φ (k + m)) w) Ω ∧
        MapsTo (nonautoComp (fun m ↦ Φ (k + m)) w) Ω Ω ∧
        ∀ ξ ∈ Ω, ∏ j : Fin n, d (k + j) (w j) ≤
          ‖deriv (nonautoComp (fun m ↦ Φ (k + m)) w) ξ‖ := by
    intro k n
    induction n generalizing k with
    | zero =>
      intro w _
      refine ⟨differentiableOn_id, mapsTo_id _, fun ξ _ ↦ by simp⟩
    | succ m ih =>
      intro w hw
      have h0 : w 0 ∈ I k := by simpa using hw 0
      obtain ⟨hdt, hmt, hpt⟩ := ih (k + 1) (fun j ↦ w j.succ) fun j ↦ by
        have hj := hw j.succ
        rwa [Fin.val_succ, ← Nat.add_assoc, Nat.add_right_comm k (j : ℕ) 1] at hj
      have hd0 := hCIFS.differentiableOn_step h0
      have hm0 := hmaps k (w 0) h0
      have hcomp : nonautoComp (fun r ↦ Φ (k + r)) w =
          Φ k (w 0) ∘ nonautoComp (fun r ↦ Φ ((k + 1) + r)) (fun j ↦ w j.succ) := by
        ext ξ; rw [nonautoComp_succ]; congr 1
        refine nonautoComp_congr rfl (fun r _ ↦ by rw [Nat.add_assoc, Nat.add_comm 1 r])
          (fun _ ↦ rfl) ξ
      refine ⟨?_, ?_, fun ξ hξ ↦ ?_⟩
      · rw [hcomp]; exact hd0.comp hdt hmt
      · rw [hcomp]; exact hm0.comp hmt
      · have hΩ_open : IsOpen Ω := hCIFS.isOpen
        have h1 : HasDerivAt (nonautoComp (fun r ↦ Φ ((k + 1) + r)) (fun j ↦ w j.succ))
            (deriv (nonautoComp (fun r ↦ Φ ((k + 1) + r)) (fun j ↦ w j.succ)) ξ) ξ :=
          (hdt.differentiableAt (hΩ_open.mem_nhds hξ)).hasDerivAt
        have h2 : HasDerivAt (Φ k (w 0))
            (deriv (Φ k (w 0)) (nonautoComp (fun r ↦ Φ ((k + 1) + r)) (fun j ↦ w j.succ) ξ))
            (nonautoComp (fun r ↦ Φ ((k + 1) + r)) (fun j ↦ w j.succ) ξ) :=
          (hd0.differentiableAt (hΩ_open.mem_nhds (hmt hξ))).hasDerivAt
        rw [hcomp, (h2.comp ξ h1).deriv, norm_mul, Fin.prod_univ_succ]
        have h_first := hd_le k (w 0) h0 _ (hmt hξ)
        have h_rest := hpt ξ hξ
        have h_prod_nn : 0 ≤ ∏ j : Fin m, d (k + 1 + j) (w j.succ) :=
          Finset.prod_nonneg fun j _ ↦ hd_nn _ _
        have h_prod_eq : ∏ j : Fin m, d (k + (j : Fin m).succ.1) (w j.succ) =
            ∏ j : Fin m, d (k + 1 + (j : ℕ)) (w j.succ) :=
          Finset.prod_congr rfl fun j _ ↦ by
            rw [Fin.val_succ, ← Nat.add_assoc, Nat.add_right_comm k j.1 1]
        rw [h_prod_eq]
        exact mul_le_mul h_first h_rest h_prod_nn (norm_nonneg _)
  intro n w hw
  have hw' : ∀ j : Fin n, w j ∈ I (0 + j) := fun j ↦ by
    simpa using mem_nonautoWords.mp hw j
  have hpoint := (hdiff_tail 0 n w hw').2.2 ξ₀ hξ₀
  have hpoint' : ∏ k : Fin n, d k (w k) ≤ ‖deriv (nonautoComp Φ w) ξ₀‖ := by
    simpa using hpoint
  exact hpoint'.trans (hCIFS.norm_deriv_le_nonautoSupDerivNorm hw hξ₀)

private lemma sum_nonautoWords_prod {ι : Type*} (I : ℕ → Finset ι) (f : ℕ → ι → ℝ) :
    ∀ n : ℕ, ∑ w ∈ nonautoWords I n, ∏ k : Fin n, f k (w k) =
      ∏ k : Fin n, ∑ p ∈ I k, f k p := by
  intro n
  induction n generalizing I f with
  | zero => simp [nonautoWords_def]
  | succ m ih =>
    let e : (ι × (Fin m → ι)) ↪ (Fin (m + 1) → ι) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        inj' := fun _ _ h ↦ Prod.ext (by simpa using congrFun h 0)
          (funext fun j ↦ by simpa using congrFun h j.succ) }
    have hwords : nonautoWords I (m + 1) =
        (I 0 ×ˢ nonautoWords (fun k ↦ I (k + 1)) m).map e := by
      ext w
      simp only [Finset.mem_map, Finset.mem_product, mem_nonautoWords, e]
      constructor
      · intro hw
        refine ⟨(w 0, fun j ↦ w j.succ), ⟨hw 0, fun j ↦ hw j.succ⟩, ?_⟩
        exact funext fun k ↦ Fin.cases rfl (fun _ ↦ rfl) k
      · rintro ⟨⟨x, v⟩, ⟨hx, hv⟩, rfl⟩ k
        exact Fin.cases hx hv k
    rw [hwords, Finset.sum_map, Finset.sum_product]
    have hstep : ∀ x : ι, ∀ v : Fin m → ι,
        ∏ k : Fin (m + 1), f k.1 (e (x, v) k) = f 0 x * ∏ j : Fin m, f (j.1 + 1) (v j) := by
      intro x v
      rw [Fin.prod_univ_succ]
      have he : ∀ a b, e (a, b) = Fin.cons a b := fun _ _ ↦ rfl
      have h0 : e (x, v) 0 = x := by rw [he, Fin.cons_zero]
      have hs : ∀ j : Fin m, e (x, v) j.succ = v j := fun j ↦ by rw [he, Fin.cons_succ]
      simp [h0, hs]
    simp_rw [hstep, ← Finset.mul_sum, ih (fun k ↦ I (k + 1)) (fun k p ↦ f (k + 1) p),
      ← Finset.sum_mul]
    exact (Fin.prod_univ_succ (fun k : Fin (m + 1) ↦ ∑ p ∈ I k.1, f k.1 p)).symm

private lemma exists_lower_cone_threshold (f : ℂ → ℂ) {R₀ : ℝ} (hR₀ : 0 < R₀) {M : ℕ}
    (hM : 1 ≤ M) (R_target : ℝ) :
    ∃ R₂ : ℝ, 2 * R_target ≤ R₂ ∧
      (32 : ℝ) ^ M * zeroAvoidanceThreshold f R₀ ≤ R₂ / 2 ∧
      (2 : ℝ) ^ M * zeroAvoidanceThreshold f R₀ ≤ R₂ / 2 ∧
      1 ≤ R₂ / 2 ∧
      (256 * (2 * (48 : ℝ) ^ 3) * zeroAvoidanceThreshold f R₀ ^ (2 / (M : ℝ)) *
        max 1 (zeroAvoidanceThreshold f R₀)) ^ M ≤ R₂ / 2 ∧
      16 * (zeroAvoidanceThreshold f R₀ / (R₂ / 2)) ^ (1 / (M : ℝ)) ≤ 1 / 5 := by
  let Rz : ℝ := zeroAvoidanceThreshold f R₀
  have hRz_pos : 0 < Rz := zeroAvoidanceThreshold_pos f hR₀
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  let C_contr : ℝ := 256 * (2 * (48 : ℝ) ^ 3) * Rz ^ (2 / (M : ℝ)) * max 1 Rz
  let R_half : ℝ := max 1 (max ((80 : ℝ) ^ M * Rz) (C_contr ^ M))
  let R₂ : ℝ := max (2 * R_target) (2 * R_half)
  have hR_half_ge1 : 1 ≤ R_half := le_max_left _ _
  have hR_half_80 : (80 : ℝ) ^ M * Rz ≤ R_half := (le_max_left _ _).trans (le_max_right _ _)
  have hR_half_contr : C_contr ^ M ≤ R_half := (le_max_right _ _).trans (le_max_right _ _)
  have h2R_half_le : 2 * R_half ≤ R₂ := le_max_right _ _
  have hR₂_half_32 : (32 : ℝ) ^ M * Rz ≤ R₂ / 2 := by
    have h32_le_80 : (32 : ℝ) ^ M ≤ (80 : ℝ) ^ M := pow_le_pow_left₀ (by norm_num) (by norm_num) M
    have h1 : (32 : ℝ) ^ M * Rz ≤ (80 : ℝ) ^ M * Rz :=
      mul_le_mul_of_nonneg_right h32_le_80 hRz_pos.le
    linarith
  have hR₂_half_2M : (2 : ℝ) ^ M * Rz ≤ R₂ / 2 := by
    have h2_le_32 : (2 : ℝ) ^ M ≤ (32 : ℝ) ^ M := pow_le_pow_left₀ (by norm_num) (by norm_num) M
    exact (mul_le_mul_of_nonneg_right h2_le_32 hRz_pos.le).trans hR₂_half_32
  have hR₂_half_ge1 : 1 ≤ R₂ / 2 := by linarith
  have hR₂_half_pos : 0 < R₂ / 2 := by linarith
  have hη_le : 16 * (Rz / (R₂ / 2)) ^ (1 / (M : ℝ)) ≤ 1 / 5 := by
    have h80_le : (80 : ℝ) ^ M * Rz ≤ R₂ / 2 := by linarith
    have hdiv : Rz / (R₂ / 2) ≤ ((80 : ℝ) ^ M)⁻¹ := by
      rw [div_le_iff₀ hR₂_half_pos, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
      exact h80_le
    have hrpow : (Rz / (R₂ / 2)) ^ (1 / (M : ℝ)) ≤ (((80 : ℝ) ^ M)⁻¹) ^ (1 / (M : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hdiv (by positivity)
    have h80_eq : (((80 : ℝ) ^ M)⁻¹) ^ (1 / (M : ℝ)) = (80 : ℝ)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast (80 : ℝ) M,
        ← Real.rpow_mul (by norm_num)]
      have : (M : ℝ) * (1 / (M : ℝ)) = 1 := by field_simp [hM_pos.ne']
      rw [this, Real.rpow_one]
    rw [h80_eq] at hrpow
    linarith
  have hR₂_half_contr : C_contr ^ M ≤ R₂ / 2 := by linarith
  exact ⟨R₂, le_max_left _ _, hR₂_half_32, hR₂_half_2M, hR₂_half_ge1, hR₂_half_contr, hη_le⟩

private def coneTailPoles (f : ℂ → ℂ) (S : Set ℂ) (M : ℕ) (θ₁ θ₂ R₂ : ℝ) : Set ℂ :=
  {a ∈ (S ∩ meromorphicPolesLE f M) ∩ openCone θ₁ θ₂ | 4 * R₂ < ‖a‖}

private lemma exists_pole_cone_enumeration_at {f : ℂ → ℂ} {S : Set ℂ}
    (hS_sub : S ⊆ meromorphicPoles f) {M : ℕ} (hM_fin : {a ∈ S | M < poleMultiplicity f a}.Finite)
    {θ₁ θ₂ : ℝ} (hP_M_inf : ({a ∈ S | poleMultiplicity f a = M} ∩ openCone θ₁ θ₂).Infinite)
    {t : ℝ} (hcone_div : ¬ poleSeriesSummable f (S ∩ openCone θ₁ θ₂) M t)
    (R₂ : ℝ) (hR₂_nn : 0 ≤ R₂) :
    ∃ (e : ℕ ≃ ↥(coneTailPoles f S M θ₁ θ₂ R₂)) (j_seq : ℕ → ℕ),
      (∀ j, (e j : ℂ) ∈ S) ∧
      (∀ j, (e j : ℂ) ∈ meromorphicPoles f) ∧
      (∀ j, (e j : ℂ) ∈ meromorphicPolesLE f M) ∧
      (∀ j, 4 * R₂ < ‖(e j : ℂ)‖) ∧
      (∀ j, (e j : ℂ) ≠ 0) ∧
      (∀ j, (e j : ℂ) ∈ openCone θ₁ θ₂) ∧
      Tendsto (fun j ↦ ‖(e j : ℂ)‖) atTop atTop ∧
      (¬ poleSeriesSummable f (coneTailPoles f S M θ₁ θ₂ R₂) M t) ∧
      StrictMono j_seq ∧
      (∀ l, poleMultiplicity f (e (j_seq l) : ℂ) = M) := by
  let P_C := coneTailPoles f S M θ₁ θ₂ R₂
  have hP_C_sub : P_C ⊆ meromorphicPoles f := fun a ha ↦ hS_sub ha.1.1.1
  have hsymm_fin : (symmDiff (S ∩ openCone θ₁ θ₂) P_C).Finite := by
    have hsub : symmDiff (S ∩ openCone θ₁ θ₂) P_C ⊆
        {a ∈ S | M < poleMultiplicity f a} ∪
          (meromorphicPoles f ∩ Metric.closedBall 0 (4 * R₂)) := by
      rintro a (⟨⟨haS, haC⟩, hnot⟩ | ⟨haP, hnot⟩)
      · by_cases hle : poleMultiplicity f a ≤ M
        · right; refine ⟨hS_sub haS, mem_closedBall_zero_iff.mpr ?_⟩
          by_contra hgt; push Not at hgt
          exact hnot ⟨⟨⟨haS, mem_meromorphicPolesLE_iff.mpr
            ⟨mem_meromorphicPoles_iff.mp (hS_sub haS), hle⟩⟩, haC⟩, hgt⟩
        · left; exact ⟨haS, not_le.mp hle⟩
      · exfalso; exact hnot ⟨haP.1.1.1, haP.1.2⟩
    exact (hM_fin.union (finite_meromorphicPoles_inter_closedBall f (4 * R₂))).subset hsub
  have hP_C_div : ¬ poleSeriesSummable f P_C M t := by
    rwa [← poleSeriesSummable_congr_symmDiff_finite hsymm_fin M]
  have hP_CM_inf : {a ∈ P_C | poleMultiplicity f a = M}.Infinite := by
    have hsub : ({a ∈ S | poleMultiplicity f a = M} ∩ openCone θ₁ θ₂) \
        (meromorphicPoles f ∩ Metric.closedBall 0 (4 * R₂)) ⊆
        {a ∈ P_C | poleMultiplicity f a = M} := by
      rintro a ⟨⟨⟨haS, hm⟩, haC⟩, hnot⟩
      have haP : a ∈ meromorphicPoles f := hS_sub haS
      have hnorm : 4 * R₂ < ‖a‖ := by
        by_contra hle; push Not at hle
        exact hnot ⟨haP, mem_closedBall_zero_iff.mpr hle⟩
      exact ⟨⟨⟨⟨haS, mem_meromorphicPolesLE_iff.mpr
        ⟨mem_meromorphicPoles_iff.mp haP, hm.le⟩⟩, haC⟩, hnorm⟩, hm⟩
    exact (hP_M_inf.sdiff (finite_meromorphicPoles_inter_closedBall f (4 * R₂))).mono hsub
  have hP_C_inf : P_C.Infinite := hP_CM_inf.mono (Set.sep_subset P_C _)
  have hP_C_count : P_C.Countable := by
    have hsub : P_C ⊆ ⋃ n : ℕ, meromorphicPoles f ∩ Metric.closedBall 0 n := fun a ha ↦ by
      obtain ⟨n, hn⟩ := exists_nat_gt ‖a‖
      exact mem_iUnion.mpr ⟨n, hP_C_sub ha, mem_closedBall_zero_iff.mpr hn.le⟩
    exact (countable_iUnion fun n : ℕ ↦
      (finite_meromorphicPoles_inter_closedBall f (n : ℝ)).countable).mono hsub
  obtain ⟨e⟩ := @nonempty_equiv_of_countable ℕ ↥P_C inferInstance inferInstance
    hP_C_count.to_subtype hP_C_inf.to_subtype
  have ha_inj : Function.Injective (fun j ↦ (e j : ℂ)) := fun _ _ h ↦ e.injective (Subtype.ext h)
  have ha_tendsto : Tendsto (fun j ↦ ‖(e j : ℂ)‖) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro B
    have hfin_pre : ({j : ℕ | ‖(e j : ℂ)‖ ≤ B}).Finite := by
      refine (finite_meromorphicPoles_inter_closedBall f B).preimage ha_inj.injOn |>.subset ?_
      intro j hj; exact ⟨hP_C_sub (e j).2, mem_closedBall_zero_iff.mpr hj⟩
    rcases hfin_pre.bddAbove with ⟨N, hN⟩
    exact ⟨N + 1, fun j hj ↦ by
      by_contra hle; push Not at hle
      have hjn : j ≤ N := hN hle.le
      omega⟩
  have hj_set_inf : {k : ℕ | poleMultiplicity f (e k : ℂ) = M}.Infinite := fun hfin ↦
    hP_CM_inf ((hfin.image fun k ↦ (e k : ℂ)).subset fun z hz ↦
      ⟨e.symm ⟨z, hz.1⟩, by simpa using hz.2, by simp⟩)
  refine ⟨e, Nat.nth (fun k ↦ poleMultiplicity f (e k : ℂ) = M),
    fun j ↦ (e j).2.1.1.1, fun j ↦ hP_C_sub (e j).2, fun j ↦ (e j).2.1.1.2,
    fun j ↦ (e j).2.2, fun j ↦ norm_pos_iff.mp (by have := (e j).2.2; linarith [hR₂_nn]),
    fun j ↦ (e j).2.1.2, ha_tendsto, hP_C_div, Nat.nth_strictMono hj_set_inf,
    fun l ↦ Nat.nth_mem_of_infinite hj_set_inf l⟩

private lemma not_summable_dScale_of_cone {f : ℂ → ℂ} {S : Set ℂ} {M : ℕ} {θ₁ θ₂ R₂ t : ℝ}
    (e : ℕ ≃ ↥(coneTailPoles f S M θ₁ θ₂ R₂)) (ha_ne0 : ∀ j, (e j : ℂ) ≠ 0)
    (hP_C_div : ¬ poleSeriesSummable f (coneTailPoles f S M θ₁ θ₂ R₂) M t) :
    ¬ Summable (fun j : ℕ ↦
      (poleScale f (e j : ℂ) / ‖(e j : ℂ)‖ ^ (1 + 1 / (M : ℝ))) ^ t) := by
  intro hsum
  apply hP_C_div
  rw [poleSeriesSummable_iff]
  let P_C := coneTailPoles f S M θ₁ θ₂ R₂
  let e_sub : ↥(P_C \ {0}) ≃ ℕ :=
    { toFun := fun z ↦ e.symm ⟨z.1, z.2.1⟩
      invFun := fun j ↦ ⟨(e j : ℂ), (e j).2, ha_ne0 j⟩
      left_inv := fun _ ↦ by simp
      right_inv := fun _ ↦ by simp }
  refine (hsum.comp_injective e_sub.injective).congr fun z ↦ ?_
  have hez : (e (e_sub z) : ℂ) = z.1 := by simp [e_sub]
  dsimp only [Function.comp_apply]
  rw [hez]

private lemma threeStep_maps_closure_subset {f : ℂ → ℂ} (hfB : InClassB f) {R₀ : ℝ}
    (hR₀ : 0 < R₀) (hS_sing : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {M : ℕ}
    (hM : 1 ≤ M) {θ₁' θ₂' θ₀ R₂ : ℝ} (hlt' : θ₂' - θ₁' < 2 * π)
    (hθ₀_eq : (θ₁' + θ₂') / 2 = θ₀) (hR₂_half_pos : 0 < R₂ / 2)
    (hR₂_half_32 : (32 : ℝ) ^ M * zeroAvoidanceThreshold f R₀ ≤ R₂ / 2)
    (h2R₀_le : 2 * R₀ ≤ R₂) {a₁ a₂ : ℂ} (ha₁_le : a₁ ∈ meromorphicPolesLE f M)
    (ha₂_le : a₂ ∈ meromorphicPolesLE f M) (ha₂_ne0 : a₂ ≠ 0) (ha₂_norm : 4 * R₂ < ‖a₂‖)
    (hU₁_sub : poleTract f a₁ (R₂ / 2) ⊆ openExteriorCone θ₁' θ₂' (R₂ / 2))
    (hU₂_sub : poleTract f a₂ (R₂ / 2) ⊆ openExteriorCone θ₁' θ₂' (R₂ / 2))
    {g₁ g₂ : ℂ → ℂ}
    (hg₁_an : AnalyticOnNhd ℂ g₁ (openExteriorCone θ₁' θ₂' (R₂ / 2)))
    (hg₁_inj : InjOn g₁ (openExteriorCone θ₁' θ₂' (R₂ / 2)))
    (hg₁_maps : MapsTo g₁ (openExteriorCone θ₁' θ₂' (R₂ / 2)) (poleTract f a₁ (R₂ / 2) \ {a₁}))
    (hg₁_inv : ∀ w ∈ openExteriorCone θ₁' θ₂' (R₂ / 2), meroEval f (g₁ w) = w)
    (hg₂_an : AnalyticOnNhd ℂ g₂ (openExteriorCone θ₁' θ₂' (R₂ / 2)))
    (hg₂_inj : InjOn g₂ (openExteriorCone θ₁' θ₂' (R₂ / 2)))
    (hg₂_maps : MapsTo g₂ (openExteriorCone θ₁' θ₂' (R₂ / 2)) (poleTract f a₂ (R₂ / 2) \ {a₂})) :
    let Ω := desingInv θ₀ M '' openExteriorCone θ₁' θ₂' (R₂ / 2)
    let Φ := desingBranch θ₀ M g₁ ∘ desingBranch θ₀ M g₂ ∘ desingBranch θ₀ M g₁
    DifferentiableOn ℂ Φ Ω ∧ InjOn Φ Ω ∧ closure (Φ '' Ω) ⊆ Ω := by
  intro Ω Φ
  subst θ₀
  let Ω_hat := openExteriorCone θ₁' θ₂' (R₂ / 2)
  obtain ⟨hd₁, hi₁, hm₁, _⟩ :=
    desingBranch_props hlt' hM hR₂_half_pos hU₁_sub hg₁_an hg₁_inj fun w hw ↦ (hg₁_maps hw).1
  obtain ⟨hd₂, hi₂, hm₂, hp₂⟩ :=
    desingBranch_props hlt' hM hR₂_half_pos hU₂_sub hg₂_an hg₂_inj fun w hw ↦ (hg₂_maps hw).1
  have hmaps₁_Ω : MapsTo (desingBranch ((θ₁' + θ₂') / 2) M g₁) Ω Ω :=
    hm₁.mono_right (image_mono hU₁_sub)
  have hmaps₂_Ω : MapsTo (desingBranch ((θ₁' + θ₂') / 2) M g₂) Ω Ω :=
    hm₂.mono_right (image_mono hU₂_sub)
  have hmaps_in_R₂ : MapsTo Φ Ω (desingInv ((θ₁' + θ₂') / 2) M '' poleTract f a₁ R₂) :=
    fun ξ hξ ↦ by
    have hη₁ : desingBranch ((θ₁' + θ₂') / 2) M g₁ ξ ∈ Ω := hmaps₁_Ω hξ
    let w₂ := desingPow M
      (desingBranch ((θ₁' + θ₂') / 2) M g₂ (desingBranch ((θ₁' + θ₂') / 2) M g₁ ξ))
    have hw₂_tract : w₂ ∈ poleTract f a₂ (R₂ / 2) := by
      have hpow := hp₂ (desingBranch ((θ₁' + θ₂') / 2) M g₁ ξ) hη₁
      have hw₂_eq : w₂ = g₂ (desingPow M (desingBranch ((θ₁' + θ₂') / 2) M g₁ ξ)) := hpow
      rw [hw₂_eq]
      have hξ_pow : desingPow M (desingBranch ((θ₁' + θ₂') / 2) M g₁ ξ) ∈ Ω_hat :=
        (Complex.isBiholomorphicOn_iff.mp
          (isBiholomorphicOn_desingPow_openExteriorCone hlt' hM hR₂_half_pos)).2.1.mapsTo hη₁
      exact (hg₂_maps hξ_pow).1
    obtain ⟨hκ_gt, hκ_le, hnb⟩ := norm_mem_poleTract_bounds hfB hR₀ hS_sing hM hR₂_half_32
    have hw₂_norm : R₂ < ‖w₂‖ := by
      have hlow := (hnb a₂ ha₂_le ha₂_ne0 w₂ hw₂_tract).2.1
      have hκ_pos : 0 <
          (1 - 16 * (zeroAvoidanceThreshold f R₀ / (R₂ / 2)) ^ (1 / (M : ℝ)))⁻¹ :=
        zero_lt_one.trans hκ_gt
      have h12 : (1 / 2 : ℝ) * ‖a₂‖ ≤ ‖w₂‖ :=
        (mul_le_mul_of_nonneg_right (by rw [one_div]; exact inv_anti₀ hκ_pos hκ_le)
          (norm_nonneg _)).trans hlow
      linarith
    have hg₁_half : g₁ w₂ ∈ poleTract f a₁ (R₂ / 2) := (hg₁_maps (hU₂_sub hw₂_tract)).1
    have ha₁_pole := mem_meromorphicPoles_iff.mpr (mem_meromorphicPolesLE_iff.mp ha₁_le).1
    have hg₁_R₂ : g₁ w₂ ∈ poleTract f a₁ R₂ :=
      mem_poleTract_of_mem_half_of_norm_meroEval hfB hR₀ hS_sing ha₁_pole h2R₀_le hg₁_half
        (by rw [hg₁_inv w₂ (hU₂_sub hw₂_tract)]; exact hw₂_norm)
    exact mem_image_of_mem _ hg₁_R₂
  have hnest := exists_conformalDisk_nest_of_poleTract hfB hR₀ hS_sing hM hlt' h2R₀_le ha₁_le
    hU₁_sub
  have hcl_sub : closure (Φ '' Ω) ⊆ Ω := by
    have him_sub : Φ '' Ω ⊆ desingInv ((θ₁' + θ₂') / 2) M '' poleTract f a₁ R₂ :=
      image_subset_iff.mpr hmaps_in_R₂
    have hV_Ω : desingInv ((θ₁' + θ₂') / 2) M '' poleTract f a₁ (R₂ / 2) ⊆ Ω :=
      image_mono hU₁_sub
    exact (closure_mono him_sub).trans (hnest.2.2.1.trans hV_Ω)
  exact ⟨hd₁.comp (hd₂.comp hd₁ hmaps₁_Ω) (fun ξ hξ ↦ hmaps₂_Ω (hmaps₁_Ω hξ)),
    hi₁.comp (hi₂.comp hi₁ hmaps₁_Ω) (fun ξ hξ ↦ hmaps₂_Ω (hmaps₁_Ω hξ)), hcl_sub⟩

private lemma threeStep_pairwiseDisjoint {f : ℂ → ℂ} (hfB : InClassB f) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hS_sing : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {M : ℕ} (hM : 1 ≤ M)
    {θ₁' θ₂' θ₀ R₂ : ℝ} (hlt' : θ₂' - θ₁' < 2 * π) (hθ₀_eq : (θ₁' + θ₂') / 2 = θ₀)
    (hR₂_half_pos : 0 < R₂ / 2)
    (hR₂_half_2M : (2 : ℝ) ^ M * zeroAvoidanceThreshold f R₀ ≤ R₂ / 2)
    {a : ℕ → ℂ} (ha_inj : Function.Injective a) (ha_pole : ∀ j, a j ∈ meromorphicPoles f)
    {j_seq l_seq h_seq : ℕ → ℕ} {I : ℕ → Finset (ℕ × ℕ)}
    (hI_eq : ∀ n, I n = {l_seq n} ×ˢ Finset.Icc (j_seq (l_seq n)) (h_seq n))
    (h_tract_sub : ∀ j, poleTract f (a j) (R₂ / 2) ⊆ openExteriorCone θ₁' θ₂' (R₂ / 2))
    {g : ℕ → ℂ → ℂ}
    (hg_an : ∀ j, AnalyticOnNhd ℂ (g j) (openExteriorCone θ₁' θ₂' (R₂ / 2)))
    (hg_inj : ∀ j, InjOn (g j) (openExteriorCone θ₁' θ₂' (R₂ / 2)))
    (hg_maps : ∀ j, MapsTo (g j) (openExteriorCone θ₁' θ₂' (R₂ / 2))
      (poleTract f (a j) (R₂ / 2) \ {a j})) :
    let Ω := desingInv θ₀ M '' openExteriorCone θ₁' θ₂' (R₂ / 2)
    let φ : ℕ → ℂ → ℂ := fun j ↦ desingBranch θ₀ M (g j)
    let Φ_step : ℕ → ℕ × ℕ → ℂ → ℂ := fun _ p ↦ φ (j_seq p.1) ∘ φ p.2 ∘ φ (j_seq p.1)
    ∀ n : ℕ, (I n : Set (ℕ × ℕ)).PairwiseDisjoint fun p ↦ Φ_step n p '' Ω := by
  intro Ω φ Φ_step n p₁ hp₁ p₂ hp₂ hne
  subst θ₀
  let Ω_hat := openExteriorCone θ₁' θ₂' (R₂ / 2)
  dsimp only [Function.onFun]
  rw [Set.disjoint_iff]
  rintro ξ ⟨⟨η₁, hη₁, rfl⟩, ⟨η₂, hη₂, heq⟩⟩
  have hp₁' : p₁.1 = l_seq n := by
    rw [Finset.mem_coe, hI_eq n, Finset.mem_product, Finset.mem_singleton] at hp₁; exact hp₁.1
  have hp₂' : p₂.1 = l_seq n := by
    rw [Finset.mem_coe, hI_eq n, Finset.mem_product, Finset.mem_singleton] at hp₂; exact hp₂.1
  have hp_ne_snd : p₁.2 ≠ p₂.2 := fun h2 ↦ hne (Prod.ext (hp₁'.trans hp₂'.symm) h2)
  obtain ⟨_, hi₁, hm₁, _⟩ := desingBranch_props hlt' hM hR₂_half_pos
    (h_tract_sub (j_seq (l_seq n))) (hg_an _) (hg_inj _) fun w hw ↦ (hg_maps _ hw).1
  have hmaps₁ : MapsTo (φ (j_seq (l_seq n))) Ω Ω :=
    hm₁.mono_right (image_mono (h_tract_sub (j_seq (l_seq n))))
  have hmaps₂ : ∀ j, MapsTo (φ j) Ω Ω := fun j ↦ by
    obtain ⟨_, _, hm, _⟩ := desingBranch_props hlt' hM hR₂_half_pos (h_tract_sub j)
      (hg_an j) (hg_inj j) fun w hw ↦ (hg_maps j hw).1
    exact hm.mono_right (image_mono (h_tract_sub j))
  have hinj_eq : φ p₁.2 (φ (j_seq (l_seq n)) η₁) = φ p₂.2 (φ (j_seq (l_seq n)) η₂) := by
    refine hi₁ (hmaps₂ p₁.2 (hmaps₁ hη₁)) (hmaps₂ p₂.2 (hmaps₁ hη₂)) ?_
    change φ (j_seq p₂.1) (φ p₂.2 (φ (j_seq p₂.1) η₂)) =
        φ (j_seq p₁.1) (φ p₁.2 (φ (j_seq p₁.1) η₁)) at heq
    rw [hp₁', hp₂'] at heq
    exact heq.symm
  have hpow_eq := congrArg (desingPow M) hinj_eq
  obtain ⟨_, _, _, hp₂₁⟩ := desingBranch_props hlt' hM hR₂_half_pos (h_tract_sub p₁.2)
    (hg_an p₁.2) (hg_inj p₁.2) fun w hw ↦ (hg_maps p₁.2 hw).1
  obtain ⟨_, _, _, hp₂₂⟩ := desingBranch_props hlt' hM hR₂_half_pos (h_tract_sub p₂.2)
    (hg_an p₂.2) (hg_inj p₂.2) fun w hw ↦ (hg_maps p₂.2 hw).1
  rw [hp₂₁ _ (hmaps₁ hη₁), hp₂₂ _ (hmaps₁ hη₂)] at hpow_eq
  have hw₁_mem : desingPow M (φ (j_seq (l_seq n)) η₁) ∈ Ω_hat :=
    (Complex.isBiholomorphicOn_iff.mp
      (isBiholomorphicOn_desingPow_openExteriorCone hlt' hM hR₂_half_pos)).2.1.mapsTo (hmaps₁ hη₁)
  have hw₂_mem : desingPow M (φ (j_seq (l_seq n)) η₂) ∈ Ω_hat :=
    (Complex.isBiholomorphicOn_iff.mp
      (isBiholomorphicOn_desingPow_openExteriorCone hlt' hM hR₂_half_pos)).2.1.mapsTo (hmaps₁ hη₂)
  have hR₀_le : R₀ ≤ R₂ / 2 :=
    (le_mul_of_one_le_left hR₀.le (one_le_pow₀ (by norm_num))).trans
      ((mul_le_mul_of_nonneg_left (le_zeroAvoidanceThreshold f R₀) (by positivity)).trans
        hR₂_half_2M)
  have hdisj := disjoint_poleTract hfB hR₀ hS_sing (ha_pole p₁.2) (ha_pole p₂.2)
    (fun heq_a ↦ hp_ne_snd (ha_inj heq_a)) hR₀_le
  exact Set.disjoint_left.mp hdisj ((hg_maps p₁.2 hw₁_mem).1) (hpow_eq ▸ (hg_maps p₂.2 hw₂_mem).1)

private lemma threeStep_step_scale_le {f : ℂ → ℂ} (hfB : InClassB f) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hS_sing : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {M : ℕ} (hM : 1 ≤ M)
    {θ₁' θ₂' θ₀ R₂ : ℝ} (hlt' : θ₂' - θ₁' < 2 * π) (hθ₀_eq : (θ₁' + θ₂') / 2 = θ₀)
    (hR₂_half_32 : (32 : ℝ) ^ M * zeroAvoidanceThreshold f R₀ ≤ R₂ / 2)
    (hR₂_half_ge1 : 1 ≤ R₂ / 2)
    {a : ℕ → ℂ} (ha_pole : ∀ j, a j ∈ meromorphicPoles f)
    (ha_le : ∀ j, a j ∈ meromorphicPolesLE f M) (ha_ne0 : ∀ j, a j ≠ 0)
    (ha_norm : ∀ j, 4 * R₂ < ‖a j‖)
    {j_seq l_seq h_seq : ℕ → ℕ} (hj_mult : ∀ l, poleMultiplicity f (a (j_seq l)) = M)
    {I : ℕ → Finset (ℕ × ℕ)}
    (hI_eq : ∀ n, I n = {l_seq n} ×ˢ Finset.Icc (j_seq (l_seq n)) (h_seq n))
    (h_tract_sub : ∀ j, poleTract f (a j) (R₂ / 2) ⊆ openExteriorCone θ₁' θ₂' (R₂ / 2))
    {g : ℕ → ℂ → ℂ}
    (hg_an : ∀ j, AnalyticOnNhd ℂ (g j) (openExteriorCone θ₁' θ₂' (R₂ / 2)))
    (hg_maps : ∀ j, MapsTo (g j) (openExteriorCone θ₁' θ₂' (R₂ / 2))
      (poleTract f (a j) (R₂ / 2) \ {a j}))
    (hg_inv : ∀ j, ∀ w ∈ openExteriorCone θ₁' θ₂' (R₂ / 2), meroEval f (g j w) = w) :
    let Ω := desingInv θ₀ M '' openExteriorCone θ₁' θ₂' (R₂ / 2)
    let φ : ℕ → ℂ → ℂ := fun j ↦ desingBranch θ₀ M (g j)
    let Φ_step : ℕ → ℕ × ℕ → ℂ → ℂ := fun _ p ↦ φ (j_seq p.1) ∘ φ p.2 ∘ φ (j_seq p.1)
    let b_scale : ℕ → ℝ := fun l ↦ 1 / (2 * (48 * (M : ℝ)) ^ 3) *
      (poleScale f (a (j_seq l)) ^ 2 / ‖a (j_seq l)‖ ^ (3 + 1 / (M : ℝ)))
    let d_scale : ℕ → ℝ := fun j ↦ poleScale f (a j) / ‖a j‖ ^ (1 + 1 / (M : ℝ))
    ∀ n, ∀ p ∈ I n, ∀ ξ ∈ Ω, b_scale (l_seq n) * d_scale p.2 ≤ ‖deriv (Φ_step n p) ξ‖ := by
  intro Ω φ Φ_step b_scale d_scale n p hp ξ hξ
  subst θ₀
  have hp1 : p.1 = l_seq n := by
    rw [hI_eq n, Finset.mem_product, Finset.mem_singleton] at hp; exact hp.1
  have hlow := (norm_deriv_threeStepBranch_bounds hfB hR₀ hS_sing hM hlt' hR₂_half_32
    (ha_pole (j_seq p.1)) (hj_mult p.1) (ha_ne0 (j_seq p.1)) (ha_le p.2) (ha_ne0 p.2)
    (h_tract_sub (j_seq p.1)) (h_tract_sub p.2) (hg_an _) (hg_maps _) (hg_inv _)
    (hg_an _) (hg_maps _) (hg_inv _) hξ).1
  dsimp [Φ_step, φ, b_scale, d_scale]; rw [← hp1]
  have ha1_pos : 0 < ‖a (j_seq p.1)‖ := norm_pos_iff.mpr (ha_ne0 (j_seq p.1))
  have ha1_ge1 : 1 ≤ ‖a (j_seq p.1)‖ := by linarith [ha_norm (j_seq p.1), hR₂_half_ge1]
  obtain ⟨hm₂_pos, _⟩ := mem_meromorphicPolesLE_iff.mp (ha_le p.2)
  have hm₂_ge1 : (1 : ℝ) ≤ poleMultiplicity f (a p.2) := Nat.one_le_cast.mpr hm₂_pos
  have hdiv_le1 : 1 / (poleMultiplicity f (a p.2) : ℝ) ≤ 1 :=
    div_le_one_of_le₀ hm₂_ge1 (by positivity)
  have hexp_le : 2 + 1 / (poleMultiplicity f (a p.2) : ℝ) + 1 / (M : ℝ) ≤ 3 + 1 / (M : ℝ) := by
    linarith
  have hden_le : ‖a (j_seq p.1)‖ ^ (2 + 1 / (poleMultiplicity f (a p.2) : ℝ) + 1 / (M : ℝ)) ≤
      ‖a (j_seq p.1)‖ ^ (3 + 1 / (M : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le ha1_ge1 hexp_le
  have hquot_le : poleScale f (a (j_seq p.1)) ^ 2 / ‖a (j_seq p.1)‖ ^ (3 + 1 / (M : ℝ)) ≤
      poleScale f (a (j_seq p.1)) ^ 2 /
        ‖a (j_seq p.1)‖ ^ (2 + 1 / (poleMultiplicity f (a p.2) : ℝ) + 1 / (M : ℝ)) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_le
  have hd_nn : 0 ≤ poleScale f (a p.2) / ‖a p.2‖ ^ (1 + 1 / (M : ℝ)) :=
    div_nonneg (poleScale_nonneg f _) (by positivity)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hquot_le hd_nn) (by positivity)).trans hlow

private lemma nonautoBowenDim_threeStep_ge {M : ℕ} (hM : 1 ≤ M) {θ₁' θ₂' θ₀ R_half : ℝ}
    (hlt' : θ₂' - θ₁' < 2 * π) (hθ₀_eq : (θ₁' + θ₂') / 2 = θ₀) (hR_half_pos : 0 < R_half)
    {I : ℕ → Finset (ℕ × ℕ)} {Φ_step : ℕ → ℕ × ℕ → ℂ → ℂ}
    (hCIFS : IsNonautonomousCIFS (desingInv θ₀ M '' openExteriorCone θ₁' θ₂' R_half) I Φ_step)
    (hI_subexp : HasSubexponentialGrowth I) {j_seq l_seq h_seq : ℕ → ℕ}
    (hI_eq : ∀ n, I n = {l_seq n} ×ˢ Finset.Icc (j_seq (l_seq n)) (h_seq n))
    {b_scale d_scale : ℕ → ℝ} (hb_pos : ∀ l, 0 < b_scale l) (hd_nonneg : ∀ j, 0 ≤ d_scale j)
    {t : ℝ} (ht_pos : 0 < t)
    (hsum_ge2 : ∀ n, 2 ≤ b_scale (l_seq n) ^ t *
      ∑ j ∈ Finset.Icc (j_seq (l_seq n)) (h_seq n), d_scale j ^ t)
    (hd_step_le : ∀ n, ∀ p ∈ I n,
      ∀ ξ ∈ desingInv θ₀ M '' openExteriorCone θ₁' θ₂' R_half,
        b_scale (l_seq n) * d_scale p.2 ≤ ‖deriv (Φ_step n p) ξ‖) :
    let Ω := desingInv θ₀ M '' openExteriorCone θ₁' θ₂' R_half
    ENNReal.ofReal t ≤ dimH (desingPow M '' nonautoLimitSet Ω I Φ_step) := by
  intro Ω
  subst θ₀
  let d_step : ℕ → ℕ × ℕ → ℝ := fun n p ↦ b_scale (l_seq n) * d_scale p.2
  have hd_step_nn : ∀ n p, 0 ≤ d_step n p := fun n p ↦
    mul_nonneg (hb_pos (l_seq n)).le (hd_nonneg p.2)
  have hZ_ge1 : ∀ n : ℕ, 1 ≤ nonautoPartitionSum Ω I Φ_step t (n + 1) := fun n ↦ by
    rw [nonautoPartitionSum_def]
    have hword_le : ∑ w ∈ nonautoWords I (n + 1),
        (∏ k : Fin (n + 1), d_step k.1 (w k)) ^ t ≤
        ∑ w ∈ nonautoWords I (n + 1), (nonautoSupDerivNorm Ω Φ_step w) ^ t :=
      Finset.sum_le_sum fun w hw ↦ Real.rpow_le_rpow
        (Finset.prod_nonneg fun k _ ↦ hd_step_nn _ _)
        (prod_le_nonautoSupDerivNorm hCIFS hCIFS.nonempty hd_step_nn hd_step_le hw) ht_pos.le
    have hprod_rpow : ∀ w : Fin (n + 1) → ℕ × ℕ,
        (∏ k : Fin (n + 1), d_step k.1 (w k)) ^ t = ∏ k : Fin (n + 1), d_step k.1 (w k) ^ t :=
      fun _ ↦ (Real.finsetProd_rpow Finset.univ _ (fun _ _ ↦ hd_step_nn _ _) t).symm
    simp_rw [hprod_rpow] at hword_le
    rw [sum_nonautoWords_prod I (fun k p ↦ d_step k p ^ t)] at hword_le
    have hlevel_ge2 : ∀ k : ℕ, 2 ≤ ∑ p ∈ I k, d_step k p ^ t := fun k ↦ by
      rw [hI_eq k, Finset.sum_product, Finset.sum_singleton]
      have hmul : ∑ j ∈ Finset.Icc (j_seq (l_seq k)) (h_seq k), d_step k (l_seq k, j) ^ t =
          b_scale (l_seq k) ^ t *
            ∑ j ∈ Finset.Icc (j_seq (l_seq k)) (h_seq k), d_scale j ^ t := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        exact Real.mul_rpow (hb_pos _).le (hd_nonneg _)
      rw [hmul]; exact hsum_ge2 k
    have hprod_ge1 : (1 : ℝ) ≤ ∏ k : Fin (n + 1), ∑ p ∈ I k.1, d_step k.1 p ^ t :=
      Finset.one_le_prod₀ fun k _ ↦ by linarith [hlevel_ge2 k.1]
    exact hprod_ge1.trans hword_le
  have hpress_nn : (0 : EReal) ≤ nonautoLowerPressure Ω I Φ_step t :=
    coe_le_nonautoLowerPressure_of_eventually_le <| Filter.Eventually.of_forall fun n ↦
      div_nonneg (Real.log_nonneg (hZ_ge1 n)) (by positivity)
  have ht_le_bowen : t ≤ nonautoBowenDim Ω I Φ_step := by
    by_contra hlt_bowen; push Not at hlt_bowen
    exact (hCIFS.nonautoLowerPressure_lt_zero_of_nonautoBowenDim_lt
      hI_subexp.nonempty hlt_bowen).not_ge hpress_nn
  have hdim_J : ENNReal.ofReal t ≤ dimH (nonautoLimitSet Ω I Φ_step) :=
    (ENNReal.ofReal_le_ofReal ht_le_bowen).trans (le_dimH_nonautoLimitSet hCIFS hI_subexp)
  have hJ_sub_Ω : nonautoLimitSet Ω I Φ_step ⊆ Ω := fun ξ hξ ↦ by
    rw [mem_nonautoLimitSet_iff] at hξ
    obtain ⟨w, hw, η, hη, rfl⟩ := hξ 0
    rw [nonautoComp_succ, nonautoComp_zero]
    exact hCIFS.mapsTo_step (mem_nonautoWords.mp hw 0) hη
  have hinv_diff : DifferentiableOn ℂ (desingInv ((θ₁' + θ₂') / 2) M)
      (desingPow M '' nonautoLimitSet Ω I Φ_step) := by
    refine (analyticOnNhd_desingInv_openCone hlt' M).differentiableOn.mono ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    exact ((Complex.isBiholomorphicOn_iff.mp
      (isBiholomorphicOn_desingPow_openExteriorCone hlt' hM hR_half_pos)).2.1.mapsTo
      (hJ_sub_Ω hξ)).1
  have him_eq : desingInv ((θ₁' + θ₂') / 2) M '' (desingPow M '' nonautoLimitSet Ω I Φ_step) =
      nonautoLimitSet Ω I Φ_step := by
    ext ξ; constructor
    · rintro ⟨_, ⟨ζ, hζ, rfl⟩, rfl⟩
      rwa [desingInv_desingPow_eq hlt' hM (hJ_sub_Ω hζ)]
    · intro hξ
      exact ⟨desingPow M ξ, mem_image_of_mem _ hξ,
        desingInv_desingPow_eq hlt' hM (hJ_sub_Ω hξ)⟩
  calc ENNReal.ofReal t
      ≤ dimH (nonautoLimitSet Ω I Φ_step) := hdim_J
    _ = dimH (desingInv ((θ₁' + θ₂') / 2) M '' (desingPow M '' nonautoLimitSet Ω I Φ_step)) := by
        rw [him_eq]
    _ ≤ dimH (desingPow M '' nonautoLimitSet Ω I Φ_step) := hinv_diff.dimH_image_le

private lemma threeStep_iterate_orbit {f : ℂ → ℂ} {M : ℕ} (hM : 1 ≤ M) {θ₁' θ₂' θ₀ R₂ : ℝ}
    (hlt' : θ₂' - θ₁' < 2 * π) (hθ₀_eq : (θ₁' + θ₂') / 2 = θ₀) (hR₂_half_pos : 0 < R₂ / 2)
    {a : ℕ → ℂ} {j_seq : ℕ → ℕ} {I : ℕ → Finset (ℕ × ℕ)}
    (h_tract_sub : ∀ j, poleTract f (a j) (R₂ / 2) ⊆ openExteriorCone θ₁' θ₂' (R₂ / 2))
    {g : ℕ → ℂ → ℂ}
    (hg_an : ∀ j, AnalyticOnNhd ℂ (g j) (openExteriorCone θ₁' θ₂' (R₂ / 2)))
    (hg_inj : ∀ j, InjOn (g j) (openExteriorCone θ₁' θ₂' (R₂ / 2)))
    (hg_maps : ∀ j, MapsTo (g j) (openExteriorCone θ₁' θ₂' (R₂ / 2))
      (poleTract f (a j) (R₂ / 2) \ {a j}))
    (hg_inv : ∀ j, ∀ w ∈ openExteriorCone θ₁' θ₂' (R₂ / 2), meroEval f (g j w) = w) :
    let Ω_hat := openExteriorCone θ₁' θ₂' (R₂ / 2)
    let Ω := desingInv θ₀ M '' Ω_hat
    let φ : ℕ → ℂ → ℂ := fun j ↦ desingBranch θ₀ M (g j)
    let Φ_step : ℕ → ℕ × ℕ → ℂ → ℂ := fun _ p ↦ φ (j_seq p.1) ∘ φ p.2 ∘ φ (j_seq p.1)
    (∀ n p, p ∈ I n → closure (Φ_step n p '' Ω) ⊆ Ω) →
    ∀ (k s : ℕ) (u : Fin k → ℕ × ℕ), (∀ i : Fin k, u i ∈ I (s + i.1)) →
      ∀ η ∈ Ω,
        (meroEval f)^[3 * k] (desingPow M (nonautoComp (fun m ↦ Φ_step (s + m)) u η)) =
          desingPow M η ∧
        ∀ m : ℕ, ∀ hm : m < 3 * k,
          let q := m / 3
          let hq : q < k := Nat.div_lt_of_lt_mul (by omega)
          let b_m := if m % 3 = 1 then a (u ⟨q, hq⟩).2 else a (j_seq (u ⟨q, hq⟩).1)
          (meroEval f)^[m] (desingPow M (nonautoComp (fun r ↦ Φ_step (s + r)) u η)) ∈
            poleTract f b_m (R₂ / 2) \ {b_m} := by
  intro Ω_hat Ω φ Φ_step hstep_cl k
  subst θ₀
  induction k with
  | zero => intro s u _ η _; exact ⟨rfl, fun m hm ↦ (Nat.not_lt_zero m hm).elim⟩
  | succ k ih =>
    intro s u hu η hη
    let η_tail := nonautoComp (fun m ↦ Φ_step ((s + 1) + m)) (fun j ↦ u j.succ) η
    have hη_tail_Ω : η_tail ∈ Ω := by
      clear ih; dsimp [η_tail]
      induction k generalizing s with
      | zero => simpa [nonautoComp_zero] using hη
      | succ p ihp =>
        have h0 : u (0 : Fin (p + 1)).succ ∈ I (s + 1) := by simpa using hu (0 : Fin (p + 1)).succ
        have htail' : nonautoComp (fun m ↦ Φ_step ((s + 1 + 1) + m))
            (fun j : Fin p ↦ u j.succ.succ) η ∈ Ω :=
          ihp (s + 1) (fun j ↦ u j.succ) fun j ↦ by
            have hj := hu j.succ
            rwa [Fin.val_succ, ← Nat.add_assoc, Nat.add_right_comm s (j : ℕ) 1] at hj
        have hstep' : nonautoComp (fun m ↦ Φ_step ((s + 1) + m)) (fun j ↦ u j.succ) η =
            Φ_step (s + 1) (u (0 : Fin (p + 1)).succ)
              (nonautoComp (fun m ↦ Φ_step ((s + 1 + 1) + m))
                (fun j : Fin p ↦ u j.succ.succ) η) := by
          rw [nonautoComp_succ]
        rw [hstep']
        exact hstep_cl (s + 1) _ h0 (subset_closure (mem_image_of_mem _ htail'))
    have hcomp_eq : nonautoComp (fun m ↦ Φ_step (s + m)) u η = Φ_step s (u 0) η_tail := by
      rw [nonautoComp_succ]
    have hpow_beh := fun (j : ℕ) (ζ : ℂ) (hζ : ζ ∈ Ω) ↦
      (desingBranch_props hlt' hM hR₂_half_pos (h_tract_sub j) (hg_an j) (hg_inj j)
        fun w hw ↦ (hg_maps j hw).1).2.2.2 ζ hζ
    have hm_beh := fun (j : ℕ) (ζ : ℂ) (hζ : ζ ∈ Ω) ↦
      (desingBranch_props hlt' hM hR₂_half_pos (h_tract_sub j) (hg_an j) (hg_inj j)
        fun w hw ↦ (hg_maps j hw).1).2.2.1.mono_right (image_mono (h_tract_sub j)) hζ
    have hζ₁ : φ (j_seq (u 0).1) η_tail ∈ Ω := hm_beh (j_seq (u 0).1) η_tail hη_tail_Ω
    have hζ₂ : φ (u 0).2 (φ (j_seq (u 0).1) η_tail) ∈ Ω := hm_beh (u 0).2 _ hζ₁
    have hw0_hat : desingPow M η_tail ∈ Ω_hat :=
      (Complex.isBiholomorphicOn_iff.mp
        (isBiholomorphicOn_desingPow_openExteriorCone hlt' hM hR₂_half_pos)).2.1.mapsTo hη_tail_Ω
    have hw1_hat : desingPow M (φ (j_seq (u 0).1) η_tail) ∈ Ω_hat :=
      (Complex.isBiholomorphicOn_iff.mp
        (isBiholomorphicOn_desingPow_openExteriorCone hlt' hM hR₂_half_pos)).2.1.mapsTo hζ₁
    have hw2_hat : desingPow M (φ (u 0).2 (φ (j_seq (u 0).1) η_tail)) ∈ Ω_hat :=
      (Complex.isBiholomorphicOn_iff.mp
        (isBiholomorphicOn_desingPow_openExteriorCone hlt' hM hR₂_half_pos)).2.1.mapsTo hζ₂
    let z := desingPow M (nonautoComp (fun m ↦ Φ_step (s + m)) u η)
    have hzp : z = desingPow M (Φ_step s (u 0) η_tail) := congrArg (desingPow M) hcomp_eq
    have hz_eq : z = g (j_seq (u 0).1) (desingPow M (φ (u 0).2 (φ (j_seq (u 0).1) η_tail))) := by
      rw [hzp]; exact hpow_beh (j_seq (u 0).1) _ hζ₂
    have hz0_mem : z ∈ poleTract f (a (j_seq (u 0).1)) (R₂ / 2) \ {a (j_seq (u 0).1)} := by
      rw [hz_eq]; exact hg_maps (j_seq (u 0).1) hw2_hat
    have hz1_eq : meroEval f z = g (u 0).2 (desingPow M (φ (j_seq (u 0).1) η_tail)) := by
      rw [hz_eq, hg_inv (j_seq (u 0).1) _ hw2_hat]; exact hpow_beh (u 0).2 _ hζ₁
    have hz1_mem : (meroEval f)^[1] z ∈ poleTract f (a (u 0).2) (R₂ / 2) \ {a (u 0).2} := by
      simp only [Function.iterate_one]; rw [hz1_eq]; exact hg_maps (u 0).2 hw1_hat
    have hz2_eq : (meroEval f)^[2] z = g (j_seq (u 0).1) (desingPow M η_tail) := by
      change meroEval f (meroEval f z) = _
      rw [hz1_eq, hg_inv (u 0).2 _ hw1_hat]; exact hpow_beh (j_seq (u 0).1) _ hη_tail_Ω
    have hz2_mem : (meroEval f)^[2] z ∈
        poleTract f (a (j_seq (u 0).1)) (R₂ / 2) \ {a (j_seq (u 0).1)} := by
      rw [hz2_eq]; exact hg_maps (j_seq (u 0).1) hw0_hat
    have hz3_eq : (meroEval f)^[3] z = desingPow M η_tail := by
      change meroEval f ((meroEval f)^[2] z) = _; rw [hz2_eq, hg_inv (j_seq (u 0).1) _ hw0_hat]
    have hih :=
      ih (s + 1) (fun j ↦ u j.succ)
        (fun j ↦ by
          have hj := hu j.succ
          rwa [Fin.val_succ, ← Nat.add_assoc, Nat.add_right_comm s (j : ℕ) 1] at hj)
        η hη
    refine ⟨?_, fun m hm ↦ ?_⟩
    · rw [show 3 * (k + 1) = 3 * k + 3 by omega, Function.iterate_add_apply, hz3_eq]; exact hih.1
    · by_cases hm3 : m < 3
      · change (meroEval f)^[m] z ∈ _
        rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl
        · simpa using hz0_mem
        · simpa using hz1_mem
        · simpa using hz2_mem
      · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ m by omega)
        rw [Function.iterate_add_apply, hz3_eq]
        have hsub_ih := hih.2 m' (by omega)
        dsimp only at hsub_ih ⊢
        have hr_eq : (m' + 3) % 3 = m' % 3 := by omega
        have hfin : (⟨(m' + 3) / 3, Nat.div_lt_of_lt_mul hm⟩ : Fin (k + 1)) =
            (⟨m' / 3, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin k).succ :=
          Fin.ext (by change (m' + 3) / 3 = m' / 3 + 1; omega)
        rw [hr_eq, hfin]
        exact hsub_ih

private lemma threeStep_limitSet_step_orbit {f : ℂ → ℂ} (hfB : InClassB f) {R₀ : ℝ}
    (hR₀ : 0 < R₀) (hS_sing : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀)
    {M : ℕ} (hM : 1 ≤ M) {θ₁' θ₂' θ₀ R₂ : ℝ} (hlt' : θ₂' - θ₁' < 2 * π)
    (hθ₀_eq : (θ₁' + θ₂') / 2 = θ₀) (hR₂_half_pos : 0 < R₂ / 2) (hR₀_le_half : R₀ ≤ R₂ / 2)
    {a : ℕ → ℂ} (ha_pole : ∀ j, a j ∈ meromorphicPoles f)
    {j_seq l_seq h_seq : ℕ → ℕ} {I : ℕ → Finset (ℕ × ℕ)}
    (hI_eq : ∀ n, I n = {l_seq n} ×ˢ Finset.Icc (j_seq (l_seq n)) (h_seq n))
    (h_tract_sub : ∀ j, poleTract f (a j) (R₂ / 2) ⊆ openExteriorCone θ₁' θ₂' (R₂ / 2))
    {g : ℕ → ℂ → ℂ}
    (hg_an : ∀ j, AnalyticOnNhd ℂ (g j) (openExteriorCone θ₁' θ₂' (R₂ / 2)))
    (hg_inj : ∀ j, InjOn (g j) (openExteriorCone θ₁' θ₂' (R₂ / 2)))
    (hg_maps : ∀ j, MapsTo (g j) (openExteriorCone θ₁' θ₂' (R₂ / 2))
      (poleTract f (a j) (R₂ / 2) \ {a j}))
    (hg_inv : ∀ j, ∀ w ∈ openExteriorCone θ₁' θ₂' (R₂ / 2), meroEval f (g j w) = w) :
    let Ω := desingInv θ₀ M '' openExteriorCone θ₁' θ₂' (R₂ / 2)
    let φ : ℕ → ℂ → ℂ := fun j ↦ desingBranch θ₀ M (g j)
    let Φ_step : ℕ → ℕ × ℕ → ℂ → ℂ := fun _ p ↦ φ (j_seq p.1) ∘ φ p.2 ∘ φ (j_seq p.1)
    (∀ n p, p ∈ I n → closure (Φ_step n p '' Ω) ⊆ Ω) →
    ∀ ξ ∈ nonautoLimitSet Ω I Φ_step,
      HasInfiniteMeromorphicOrbit f (desingPow M ξ) ∧
        ∀ m : ℕ, ∃ idx : ℕ, j_seq (l_seq (m / 3)) ≤ idx ∧
          (meroEval f)^[m] (desingPow M ξ) ∈ poleTract f (a idx) (R₂ / 2) \ {a idx} := by
  intro Ω φ Φ_step hstep_cl ξ hξ
  subst θ₀
  rw [mem_nonautoLimitSet_iff] at hξ
  have hiter_orbit := threeStep_iterate_orbit hM hlt' rfl hR₂_half_pos h_tract_sub
    hg_an hg_inj hg_maps hg_inv hstep_cl
  have hstep_orbit : ∀ m : ℕ, ∃ idx : ℕ, j_seq (l_seq (m / 3)) ≤ idx ∧
      (meroEval f)^[m] (desingPow M ξ) ∈ poleTract f (a idx) (R₂ / 2) \ {a idx} := fun m ↦ by
    let q := m / 3
    obtain ⟨w, hw, η, hη, hξ_eq⟩ := hξ q
    have hres := (hiter_orbit (q + 1) 0 w (fun i ↦ by simpa using mem_nonautoWords.mp hw i)
      η hη).2 m (by omega)
    have hξ_eq' : nonautoComp (fun r ↦ Φ_step (0 + r)) w η = ξ := by
      simpa [Φ_step, φ] using hξ_eq
    rw [hξ_eq'] at hres
    dsimp only at hres
    have hmem_I : w ⟨q, Nat.div_lt_of_lt_mul (by omega)⟩ ∈ I q :=
      mem_nonautoWords.mp hw ⟨q, Nat.div_lt_of_lt_mul (by omega)⟩
    have hmem_I' : (w ⟨q, Nat.div_lt_of_lt_mul (by omega)⟩).1 = l_seq q ∧
        j_seq (l_seq q) ≤ (w ⟨q, Nat.div_lt_of_lt_mul (by omega)⟩).2 := by
      rw [hI_eq q, Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc] at hmem_I
      exact ⟨hmem_I.1, hmem_I.2.1⟩
    by_cases hr : m % 3 = 1
    · refine ⟨(w ⟨q, _⟩).2, hmem_I'.2, ?_⟩; simpa [q, hr] using hres
    · refine ⟨j_seq (l_seq q), le_rfl, ?_⟩; simpa [q, hr, hmem_I'.1] using hres
  have horbit : HasInfiniteMeromorphicOrbit f (desingPow M ξ) := by
    rw [hasInfiniteMeromorphicOrbit_iff]; intro m
    obtain ⟨idx, _, hmem⟩ := hstep_orbit m
    by_contra hne0
    have hpole : (meroEval f)^[m] (desingPow M ξ) ∈ meromorphicPoles f :=
      mem_meromorphicPoles_iff.mpr (Nat.pos_of_ne_zero hne0)
    have hinter : (meroEval f)^[m] (desingPow M ξ) ∈ poleTract f (a idx) (R₂ / 2) ∩
        meromorphicPoles f := ⟨hmem.1, hpole⟩
    rw [poleTract_inter_meromorphicPoles hfB hR₀ hS_sing (ha_pole idx) hR₀_le_half,
      mem_singleton_iff] at hinter
    exact hmem.2 hinter
  exact ⟨horbit, hstep_orbit⟩

private lemma threeStep_limitSet_subset_orbit {f : ℂ → ℂ} (hfB : InClassB f) {R₀ : ℝ}
    (hR₀ : 0 < R₀) (hS_sing : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {S : Set ℂ}
    {M : ℕ} (hM : 1 ≤ M) {θ₁' θ₂' θ₀ R₂ R_target : ℝ} (hlt' : θ₂' - θ₁' < 2 * π)
    (hθ₀_eq : (θ₁' + θ₂') / 2 = θ₀) (hR_target_half : R_target ≤ R₂ / 2)
    (hR₂_half_pos : 0 < R₂ / 2)
    (hR₂_half_32 : (32 : ℝ) ^ M * zeroAvoidanceThreshold f R₀ ≤ R₂ / 2)
    (hR₀_le_half : R₀ ≤ R₂ / 2)
    {a : ℕ → ℂ} (ha_S : ∀ j, a j ∈ S) (ha_pole : ∀ j, a j ∈ meromorphicPoles f)
    (ha_le : ∀ j, a j ∈ meromorphicPolesLE f M) (ha_ne0 : ∀ j, a j ≠ 0)
    (ha_tendsto : Tendsto (fun j ↦ ‖a j‖) atTop atTop) {j_seq l_seq h_seq : ℕ → ℕ}
    (hj_mono : StrictMono j_seq) (hl_tendsto : Tendsto l_seq atTop atTop)
    {I : ℕ → Finset (ℕ × ℕ)}
    (hI_eq : ∀ n, I n = {l_seq n} ×ˢ Finset.Icc (j_seq (l_seq n)) (h_seq n))
    (h_tract_sub : ∀ j, poleTract f (a j) (R₂ / 2) ⊆ openExteriorCone θ₁' θ₂' (R₂ / 2))
    {g : ℕ → ℂ → ℂ}
    (hg_an : ∀ j, AnalyticOnNhd ℂ (g j) (openExteriorCone θ₁' θ₂' (R₂ / 2)))
    (hg_inj : ∀ j, InjOn (g j) (openExteriorCone θ₁' θ₂' (R₂ / 2)))
    (hg_maps : ∀ j, MapsTo (g j) (openExteriorCone θ₁' θ₂' (R₂ / 2))
      (poleTract f (a j) (R₂ / 2) \ {a j}))
    (hg_inv : ∀ j, ∀ w ∈ openExteriorCone θ₁' θ₂' (R₂ / 2), meroEval f (g j w) = w) :
    let Ω := desingInv θ₀ M '' openExteriorCone θ₁' θ₂' (R₂ / 2)
    let φ : ℕ → ℂ → ℂ := fun j ↦ desingBranch θ₀ M (g j)
    let Φ_step : ℕ → ℕ × ℕ → ℂ → ℂ := fun _ p ↦ φ (j_seq p.1) ∘ φ p.2 ∘ φ (j_seq p.1)
    (∀ n p, p ∈ I n → closure (Φ_step n p '' Ω) ⊆ Ω) →
    desingPow M '' nonautoLimitSet Ω I Φ_step ⊆
      meromorphicOrbitInSet f (⋃ b ∈ S, poleTract f b R_target) := by
  intro Ω φ Φ_step hstep_cl
  rintro _ ⟨ξ, hξ, rfl⟩
  obtain ⟨horbit, hstep_orbit⟩ := threeStep_limitSet_step_orbit hfB hR₀ hS_sing hM hlt' hθ₀_eq
    hR₂_half_pos hR₀_le_half ha_pole hI_eq h_tract_sub hg_an hg_inj hg_maps hg_inv hstep_cl ξ hξ
  have htend : Tendsto (fun m : ℕ ↦ ‖(meroEval f)^[m] (desingPow M ξ)‖) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro B
    obtain ⟨N_a, hN_a⟩ := (tendsto_atTop_atTop.mp ha_tendsto) (2 * max 0 B)
    obtain ⟨N_l, hN_l⟩ := (tendsto_atTop_atTop.mp hl_tendsto) N_a
    refine ⟨3 * N_l, fun m hm ↦ ?_⟩
    obtain ⟨idx, hidx_ge, hmem⟩ := hstep_orbit m
    have hnorm_a : 2 * max 0 B ≤ ‖a idx‖ :=
      hN_a idx (((hN_l (m / 3) (by omega)).trans (hj_mono.id_le _)).trans hidx_ge)
    have h12 := half_norm_le_of_mem_poleTract hfB hR₀ hS_sing hM hR₂_half_32
      (ha_le idx) (ha_ne0 idx) hmem.1
    linarith [le_max_right (0 : ℝ) B]
  have hinU : ∀ m ≥ 1, (meroEval f)^[m] (desingPow M ξ) ∈ ⋃ b ∈ S, poleTract f b R_target :=
    fun m _ ↦ let ⟨idx, _, hmem⟩ := hstep_orbit m
      mem_biUnion (ha_S idx) (antitone_poleTract f (a idx) hR_target_half hmem.1)
  exact mem_meromorphicOrbitInSet_iff.mpr
    ⟨mem_meromorphicEscapingSet_iff.mpr ⟨horbit, htend⟩, 1, le_rfl, hinU⟩

private lemma threeStep_limitSet_subset_eventuallyLargeSet {f : ℂ → ℂ} (hfB : InClassB f)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hS_sing : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀)
    {M : ℕ} (hM : 1 ≤ M) {θ₁' θ₂' θ₀ R₂ R_target : ℝ} (hlt' : θ₂' - θ₁' < 2 * π)
    (hθ₀_eq : (θ₁' + θ₂') / 2 = θ₀) (hR_target_2 : 2 * (max R_target 0 + 1) ≤ R₂)
    (hR₂_half_pos : 0 < R₂ / 2)
    (hR₂_half_32 : (32 : ℝ) ^ M * zeroAvoidanceThreshold f R₀ ≤ R₂ / 2)
    (hR₀_le_half : R₀ ≤ R₂ / 2)
    {a : ℕ → ℂ} (ha_pole : ∀ j, a j ∈ meromorphicPoles f)
    (ha_le : ∀ j, a j ∈ meromorphicPolesLE f M) (ha_ne0 : ∀ j, a j ≠ 0)
    (ha_norm : ∀ j, 4 * R₂ < ‖a j‖) {j_seq l_seq h_seq : ℕ → ℕ}
    {I : ℕ → Finset (ℕ × ℕ)}
    (hI_eq : ∀ n, I n = {l_seq n} ×ˢ Finset.Icc (j_seq (l_seq n)) (h_seq n))
    (h_tract_sub : ∀ j, poleTract f (a j) (R₂ / 2) ⊆ openExteriorCone θ₁' θ₂' (R₂ / 2))
    {g : ℕ → ℂ → ℂ}
    (hg_an : ∀ j, AnalyticOnNhd ℂ (g j) (openExteriorCone θ₁' θ₂' (R₂ / 2)))
    (hg_inj : ∀ j, InjOn (g j) (openExteriorCone θ₁' θ₂' (R₂ / 2)))
    (hg_maps : ∀ j, MapsTo (g j) (openExteriorCone θ₁' θ₂' (R₂ / 2))
      (poleTract f (a j) (R₂ / 2) \ {a j}))
    (hg_inv : ∀ j, ∀ w ∈ openExteriorCone θ₁' θ₂' (R₂ / 2), meroEval f (g j w) = w) :
    let Ω := desingInv θ₀ M '' openExteriorCone θ₁' θ₂' (R₂ / 2)
    let φ : ℕ → ℂ → ℂ := fun j ↦ desingBranch θ₀ M (g j)
    let Φ_step : ℕ → ℕ × ℕ → ℂ → ℂ := fun _ p ↦ φ (j_seq p.1) ∘ φ p.2 ∘ φ (j_seq p.1)
    (∀ n p, p ∈ I n → closure (Φ_step n p '' Ω) ⊆ Ω) →
    desingPow M '' nonautoLimitSet Ω I Φ_step ⊆ meromorphicEventuallyLargeSet f R_target := by
  intro Ω φ Φ_step hstep_cl
  rintro _ ⟨ξ, hξ, rfl⟩
  obtain ⟨horbit, hstep_orbit⟩ := threeStep_limitSet_step_orbit hfB hR₀ hS_sing hM hlt' hθ₀_eq
    hR₂_half_pos hR₀_le_half ha_pole hI_eq h_tract_sub hg_an hg_inj hg_maps hg_inv hstep_cl ξ hξ
  rw [mem_meromorphicEventuallyLargeSet_iff]
  refine ⟨horbit, ?_⟩
  have hev : ∀ m : ℕ, ENNReal.ofReal R_target ≤ (‖(meroEval f)^[m] (desingPow M ξ)‖₊ : ℝ≥0∞) :=
    fun m ↦ by
    obtain ⟨idx, _, hmem⟩ := hstep_orbit m
    have h12 := half_norm_le_of_mem_poleTract hfB hR₀ hS_sing hM hR₂_half_32
      (ha_le idx) (ha_ne0 idx) hmem.1
    have hR_le : R_target ≤ ‖(meroEval f)^[m] (desingPow M ξ)‖ := by
      have hna := ha_norm idx
      linarith [le_max_left R_target (0 : ℝ), le_max_right R_target (0 : ℝ)]
    rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top]
    simpa using hR_le
  have hlim : Filter.liminf (fun _ : ℕ ↦ ENNReal.ofReal R_target) atTop ≤
      Filter.liminf (fun m : ℕ ↦ (‖(meroEval f)^[m] (desingPow M ξ)‖₊ : ℝ≥0∞)) atTop :=
    liminf_le_liminf (Filter.Eventually.of_forall hev)
  simpa only [liminf_const] using hlim

private noncomputable def threeStepBScale (f : ℂ → ℂ) (M : ℕ) (a : ℂ) : ℝ :=
  1 / (2 * (48 * (M : ℝ)) ^ 3) * (poleScale f a ^ 2 / ‖a‖ ^ (3 + 1 / (M : ℝ)))

private noncomputable def poleDScale (f : ℂ → ℂ) (M : ℕ) (a : ℂ) : ℝ :=
  poleScale f a / ‖a‖ ^ (1 + 1 / (M : ℝ))

private lemma threeStepBScale_pos {f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ) {M : ℕ}
    (hM : 1 ≤ M) {a : ℂ} (ha : a ∈ meromorphicPoles f) (ha0 : a ≠ 0) :
    0 < threeStepBScale f M a := by
  have hps := poleScale_pos hf ha
  have ha_pos := norm_pos_iff.mpr ha0
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  dsimp [threeStepBScale]; positivity

private lemma poleDScale_nonneg (f : ℂ → ℂ) (M : ℕ) (a : ℂ) :
    0 ≤ poleDScale f M a :=
  div_nonneg (poleScale_nonneg f _) (Real.rpow_nonneg (norm_nonneg _) _)

private lemma poleDScale_pos {f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ) (M : ℕ) {a : ℂ}
    (ha : a ∈ meromorphicPoles f) (ha0 : a ≠ 0) :
    0 < poleDScale f M a :=
  div_pos (poleScale_pos hf ha) (Real.rpow_pos_of_pos (norm_pos_iff.mpr ha0) _)

private lemma threeStep_CIFS_dimH_ge {f : ℂ → ℂ} (hfB : InClassB f) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hS_sing : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {M : ℕ} (hM : 1 ≤ M)
    {θ₁' θ₂' θ₀ R₂ : ℝ} (hθ' : θ₁' < θ₂') (hlt' : θ₂' - θ₁' < 2 * π)
    (hMπ' : θ₂' - θ₁' ≤ (M : ℝ) * π) (hθ₀_eq : (θ₁' + θ₂') / 2 = θ₀)
    (hR₂_half_pos : 0 < R₂ / 2)
    (hR₂_half_32 : (32 : ℝ) ^ M * zeroAvoidanceThreshold f R₀ ≤ R₂ / 2)
    (hR₂_half_2M : (2 : ℝ) ^ M * zeroAvoidanceThreshold f R₀ ≤ R₂ / 2)
    (hR₂_half_ge1 : 1 ≤ R₂ / 2)
    (hR₂_half_contr : (256 * (2 * (48 : ℝ) ^ 3) * zeroAvoidanceThreshold f R₀ ^ (2 / (M : ℝ)) *
      max 1 (zeroAvoidanceThreshold f R₀)) ^ M ≤ R₂ / 2)
    (h2R₀_le : 2 * R₀ ≤ R₂) {a : ℕ → ℂ} (ha_inj : Function.Injective a)
    (ha_pole : ∀ j, a j ∈ meromorphicPoles f) (ha_le : ∀ j, a j ∈ meromorphicPolesLE f M)
    (ha_ne0 : ∀ j, a j ≠ 0) (ha_norm : ∀ j, 4 * R₂ < ‖a j‖)
    {j_seq l_seq h_seq : ℕ → ℕ} (hj_mult : ∀ l, poleMultiplicity f (a (j_seq l)) = M)
    (h_tract_sub : ∀ j, poleTract f (a j) (R₂ / 2) ⊆ openExteriorCone θ₁' θ₂' (R₂ / 2))
    {g : ℕ → ℂ → ℂ}
    (hg_an : ∀ j, AnalyticOnNhd ℂ (g j) (openExteriorCone θ₁' θ₂' (R₂ / 2)))
    (hg_inj : ∀ j, InjOn (g j) (openExteriorCone θ₁' θ₂' (R₂ / 2)))
    (hg_maps : ∀ j, MapsTo (g j) (openExteriorCone θ₁' θ₂' (R₂ / 2))
      (poleTract f (a j) (R₂ / 2) \ {a j}))
    (hg_inv : ∀ j, ∀ w ∈ openExteriorCone θ₁' θ₂' (R₂ / 2), meroEval f (g j w) = w)
    {I : ℕ → Finset (ℕ × ℕ)}
    (hI_eq : ∀ n, I n = {l_seq n} ×ˢ Finset.Icc (j_seq (l_seq n)) (h_seq n))
    (hI_subexp : HasSubexponentialGrowth I) {t : ℝ} (ht_pos : 0 < t)
    (hsum_ge2 : ∀ n, 2 ≤
      (1 / (2 * (48 * (M : ℝ)) ^ 3) *
        (poleScale f (a (j_seq (l_seq n))) ^ 2 / ‖a (j_seq (l_seq n))‖ ^ (3 + 1 / (M : ℝ)))) ^ t *
        ∑ j ∈ Finset.Icc (j_seq (l_seq n)) (h_seq n),
          (poleScale f (a j) / ‖a j‖ ^ (1 + 1 / (M : ℝ))) ^ t) :
    let Ω := desingInv θ₀ M '' openExteriorCone θ₁' θ₂' (R₂ / 2)
    let φ : ℕ → ℂ → ℂ := fun j ↦ desingBranch θ₀ M (g j)
    let Φ_step : ℕ → ℕ × ℕ → ℂ → ℂ := fun _ p ↦ φ (j_seq p.1) ∘ φ p.2 ∘ φ (j_seq p.1)
    (∀ n p, p ∈ I n → closure (Φ_step n p '' Ω) ⊆ Ω) ∧
      ENNReal.ofReal t ≤ dimH (desingPow M '' nonautoLimitSet Ω I Φ_step) := by
  intro Ω φ Φ_step
  let b_scale : ℕ → ℝ := fun l ↦ threeStepBScale f M (a (j_seq l))
  let d_scale : ℕ → ℝ := fun j ↦ poleDScale f M (a j)
  have hb_pos : ∀ l, 0 < b_scale l := fun l ↦
    threeStepBScale_pos hfB.meromorphicOn hM (ha_pole (j_seq l)) (ha_ne0 (j_seq l))
  have hd_nonneg : ∀ j, 0 ≤ d_scale j := fun j ↦ poleDScale_nonneg f M (a j)
  have hΩ_eq : Ω = desingInv ((θ₁' + θ₂') / 2) M '' openExteriorCone θ₁' θ₂' (R₂ / 2) := by
    rw [hθ₀_eq]
  obtain ⟨hΩ_open, hΩ_ne, hΩ_bdd, hΩ_conv⟩ :=
    hΩ_eq ▸ desingInv_image_openExteriorCone_props hθ' hlt' hM hMπ' hR₂_half_pos
  have hstep_props : ∀ n : ℕ, ∀ p ∈ I n,
      DifferentiableOn ℂ (Φ_step n p) Ω ∧ InjOn (Φ_step n p) Ω ∧
        closure (Φ_step n p '' Ω) ⊆ Ω := fun n p _ ↦
    threeStep_maps_closure_subset hfB hR₀ hS_sing hM hlt' hθ₀_eq hR₂_half_pos hR₂_half_32
      h2R₀_le (ha_le (j_seq p.1)) (ha_le p.2) (ha_ne0 p.2) (ha_norm p.2)
      (h_tract_sub (j_seq p.1)) (h_tract_sub p.2) (hg_an (j_seq p.1)) (hg_inj (j_seq p.1))
      (hg_maps (j_seq p.1)) (hg_inv (j_seq p.1)) (hg_an p.2) (hg_inj p.2) (hg_maps p.2)
  have hosc := threeStep_pairwiseDisjoint hfB hR₀ hS_sing hM hlt' hθ₀_eq hR₂_half_pos
    hR₂_half_2M ha_inj ha_pole hI_eq h_tract_sub hg_an hg_inj hg_maps
  obtain ⟨K, hK_ge1, hKoebe_comp⟩ :=
    norm_deriv_comp_threeStep_le hfB hR₀ hS_sing hM hlt' hR₂_half_32
  have hdist : ∃ K' ≥ (1 : ℝ), ∀ n ≥ 1, ∀ w ∈ nonautoWords I n, ∀ ξ₁ ∈ Ω, ∀ ξ₂ ∈ Ω,
      ‖deriv (nonautoComp Φ_step w) ξ₁‖ ≤ K' * ‖deriv (nonautoComp Φ_step w) ξ₂‖ := by
    refine ⟨K, hK_ge1, fun n hn w hw ξ₁ hξ₁ ξ₂ hξ₂ ↦ ?_⟩
    rw [foldr_nonautoComp_eq]
    let a₁ : Fin n → ℂ := fun k ↦ a (j_seq (w k).1)
    let a₂ : Fin n → ℂ := fun k ↦ a (w k).2
    let g₁ : Fin n → ℂ → ℂ := fun k ↦ g (j_seq (w k).1)
    let g₂ : Fin n → ℂ → ℂ := fun k ↦ g (w k).2
    have hcomp_rew :
        Fin.foldr n (fun k acc ↦ Φ_step k.1 (w k) ∘ acc) id =
          Fin.foldr n (fun k acc ↦ (desingBranch ((θ₁' + θ₂') / 2) M (g₁ k) ∘
            desingBranch ((θ₁' + θ₂') / 2) M (g₂ k) ∘
            desingBranch ((θ₁' + θ₂') / 2) M (g₁ k)) ∘ acc) id := by
      simp only [Φ_step, φ, g₁, g₂, hθ₀_eq]
    rw [hcomp_rew]
    exact hKoebe_comp n hn a₁ (fun k ↦ ⟨ha_pole _, hj_mult _, ha_norm _, h_tract_sub _⟩)
      a₂ (fun k ↦ ⟨ha_le _, ha_norm _, h_tract_sub _⟩)
      g₁ (fun k ↦ ⟨hg_an _, hg_maps _, hg_inv _⟩)
      g₂ (fun k ↦ ⟨hg_an _, hg_maps _, hg_inv _⟩)
      (hΩ_eq ▸ hξ₁) (hΩ_eq ▸ hξ₂)
  have hcontr : ∃ s ∈ Set.Ioo (0 : ℝ) 1, ∀ n, ∀ p ∈ I n, ∀ ξ ∈ Ω,
      ‖deriv (Φ_step n p) ξ‖ ≤ s := by
    refine ⟨1 / 4, ⟨by norm_num, by norm_num⟩, fun n p _ ξ hξ ↦ ?_⟩
    simpa [Φ_step, φ, hθ₀_eq] using norm_deriv_threeStepBranch_le_quarter hfB hR₀ hS_sing hM
      hlt' hR₂_half_32 hR₂_half_ge1 hR₂_half_contr (ha_pole (j_seq p.1)) (hj_mult p.1)
      (ha_ne0 (j_seq p.1)) (ha_le p.2) (ha_ne0 p.2) (by linarith [ha_norm (j_seq p.1)])
      (by linarith [ha_norm p.2]) (h_tract_sub (j_seq p.1)) (h_tract_sub p.2)
      (hg_an (j_seq p.1)) (hg_maps (j_seq p.1)) (hg_inv (j_seq p.1))
      (hg_an p.2) (hg_maps p.2) (hg_inv p.2) (hΩ_eq ▸ hξ)
  have hCIFS : IsNonautonomousCIFS Ω I Φ_step :=
    ⟨hΩ_open, hΩ_ne, hΩ_bdd, hΩ_conv, hstep_props, hosc, hdist, hcontr⟩
  have hd_step_le := threeStep_step_scale_le hfB hR₀ hS_sing hM hlt' hθ₀_eq hR₂_half_32
    hR₂_half_ge1 ha_pole ha_le ha_ne0 ha_norm hj_mult hI_eq h_tract_sub hg_an
    hg_maps hg_inv
  exact ⟨fun n p hp ↦ (hstep_props n p hp).2.2,
    nonautoBowenDim_threeStep_ge hM hlt' hθ₀_eq hR₂_half_pos hCIFS hI_subexp hI_eq hb_pos
      hd_nonneg ht_pos hsum_ge2 hd_step_le⟩

/-- **Orbit-restricted escaping lower bound for general subsets $S \subseteq \mathcal{P}(f)$**:
if $f \in \mathcal{B}$, $R_0 > 0$ encloses $\overline{\mathcal{S}(f)}$, $S \subseteq \mathcal{P}(f)$
is infinite, $M \ge 1$ has $\{a \in S \mid M < m_f(a)\}$ finite and $\{a \in S \mid m_f(a) = M\}$
infinite, then for every $R \in \mathbb{R}$,
$$\mathrm{ENNReal.ofReal}(\delta(f, S, M)) \le
\dim_{\mathrm{H}}\Big(\mathcal{I}\Big(f, \bigcup_{a \in S} U_a(R)\Big)\Big).$$ -/
theorem le_dimH_meromorphicOrbitInSet_poleSeriesCriticalExponentOn {f : ℂ → ℂ} (hfB : InClassB f)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hS_sing : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀)
    {S : Set ℂ} (hS_sub : S ⊆ meromorphicPoles f) (hS_inf : S.Infinite)
    {M : ℕ} (hM : 1 ≤ M) (hM_fin : {a ∈ S | M < poleMultiplicity f a}.Finite)
    (hM_inf : {a ∈ S | poleMultiplicity f a = M}.Infinite) (R_target : ℝ) :
    ENNReal.ofReal (poleSeriesCriticalExponentOn f S M) ≤
      dimH (meromorphicOrbitInSet f (⋃ a ∈ S, poleTract f a R_target)) := by
  let δ := poleSeriesCriticalExponentOn f S M
  by_cases hδ_pos : 0 < δ
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let t : ℝ := max (δ / 2) (δ - (ε : ℝ))
    have ht_pos : 0 < t := lt_of_lt_of_le (half_pos hδ_pos) (le_max_left _ _)
    have ht_lt : t < δ := max_lt (half_lt_self hδ_pos) (sub_lt_self δ (NNReal.coe_pos.mpr hε))
    have hδ_le : δ ≤ t + (ε : ℝ) := by linarith [le_max_right (δ / 2) (δ - (ε : ℝ))]
    obtain ⟨θ₁, θ₂, hθ, hlt0, hlt_pad, hMπ_pad, hP_M_inf, hcone_div⟩ :=
      exists_divergence_openCone hfB hS_sub hS_inf hM hM_fin hM_inf hδ_pos
    let θ₁' : ℝ := θ₁ - π / 8
    let θ₂' : ℝ := θ₂ + π / 8
    let θ₀ : ℝ := (θ₁ + θ₂) / 2
    have hθ' : θ₁' < θ₂' := by dsimp [θ₁', θ₂']; linarith [Real.pi_pos]
    have hlt' : θ₂' - θ₁' < 2 * π := by dsimp [θ₁', θ₂']; linarith
    have hMπ' : θ₂' - θ₁' ≤ (M : ℝ) * π := by dsimp [θ₁', θ₂']; linarith
    have hθ₀_eq : (θ₁' + θ₂') / 2 = θ₀ := by dsimp [θ₁', θ₂', θ₀]; ring
    obtain ⟨R₂, h2R_target, hR₂_half_32, hR₂_half_2M, hR₂_half_ge1, hR₂_half_contr, hη_le⟩ :=
      exists_lower_cone_threshold f hR₀ hM R_target
    have hR_target_half : R_target ≤ R₂ / 2 := by linarith
    have hR₂_half_pos : 0 < R₂ / 2 := by linarith
    have hR₀_le_half : R₀ ≤ R₂ / 2 := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ M := one_le_pow₀ (by norm_num)
      have hRz := le_zeroAvoidanceThreshold f R₀
      nlinarith
    have h2R₀_le : 2 * R₀ ≤ R₂ := by linarith
    obtain ⟨e, j_seq, ha_S, ha_pole, ha_le, ha_norm, ha_ne0, ha_cone, ha_tendsto, hP_C_div,
        hj_mono, hj_mult⟩ :=
      exists_pole_cone_enumeration_at hS_sub hM_fin hP_M_inf
        (hcone_div t ⟨ht_pos.le, ht_lt⟩) R₂ (by linarith)
    let a : ℕ → ℂ := fun j ↦ (e j : ℂ)
    have ha_inj : Function.Injective a := fun _ _ h ↦ e.injective (Subtype.ext h)
    let Ω_hat : Set ℂ := openExteriorCone θ₁' θ₂' (R₂ / 2)
    have hΩ_hat_open : IsOpen Ω_hat := isOpen_openExteriorCone hlt'.le hR₂_half_pos
    have hΩ_hat_sc : IsSimplyConnected Ω_hat :=
      isSimplyConnected_openExteriorCone hθ' hlt'.le hR₂_half_pos
    have hΩ_hat_sub : Ω_hat ⊆ {w : ℂ | R₂ / 2 < ‖w‖} := fun _ h ↦ h.2
    have h_tract_sub : ∀ j : ℕ, poleTract f (a j) (R₂ / 2) ⊆ Ω_hat := fun j ↦ by
      have h1 := poleTract_subset_openExteriorCone hfB hR₀ hS_sing (R₂ := R₂ / 2) hR₂_half_2M
        hη_le (ha_le j) (ha_cone j) (by linarith [ha_norm j])
      simpa [Ω_hat, θ₁', θ₂'] using h1
    have hbranch_ex : ∀ j : ℕ, ∃ g : ℂ → ℂ,
        AnalyticOnNhd ℂ g Ω_hat ∧ InjOn g Ω_hat ∧
          MapsTo g Ω_hat (poleTract f (a j) (R₂ / 2) \ {a j}) ∧
          ∀ w ∈ Ω_hat, meroEval f (g w) = w := fun j ↦ by
      obtain ⟨gs, hgs_props, -⟩ := exists_poleTract_inverse_branches hfB hR₀ hS_sing (ha_pole j)
        hR₀_le_half hΩ_hat_open hΩ_hat_sc hΩ_hat_sub
      have hm_pos : 0 < poleMultiplicity f (a j) := mem_meromorphicPoles_iff.mp (ha_pole j)
      exact ⟨gs ⟨0, hm_pos⟩, hgs_props ⟨0, hm_pos⟩⟩
    choose g hg_an hg_inj hg_maps hg_inv using hbranch_ex
    let b_scale : ℕ → ℝ := fun l ↦ threeStepBScale f M (a (j_seq l))
    let d_scale : ℕ → ℝ := fun j ↦ poleDScale f M (a j)
    have hb_pos : ∀ l, 0 < b_scale l := fun l ↦
      threeStepBScale_pos hfB.meromorphicOn hM (ha_pole (j_seq l)) (ha_ne0 (j_seq l))
    have hd_nonneg : ∀ j, 0 ≤ d_scale j := fun j ↦ poleDScale_nonneg f M (a j)
    have hd_div : ¬ Summable (fun j : ℕ ↦ d_scale j ^ t) :=
      not_summable_dScale_of_cone e ha_ne0 hP_C_div
    obtain ⟨I, l_seq, h_seq, hl_tendsto, _, hI_eq, _, _, hI_subexp, hsum_ge2⟩ :=
      exists_subexponential_interpolation_blocks j_seq hb_pos hd_nonneg hd_div
    obtain ⟨hstep_cl, hdim_pow⟩ := threeStep_CIFS_dimH_ge hfB hR₀ hS_sing hM hθ' hlt' hMπ'
      hθ₀_eq hR₂_half_pos hR₂_half_32 hR₂_half_2M hR₂_half_ge1 hR₂_half_contr h2R₀_le ha_inj
      ha_pole ha_le ha_ne0 ha_norm hj_mult h_tract_sub hg_an hg_inj hg_maps hg_inv hI_eq
      hI_subexp ht_pos hsum_ge2
    have him_sub_orbit := threeStep_limitSet_subset_orbit hfB hR₀ hS_sing hM hlt' hθ₀_eq
      hR_target_half hR₂_half_pos hR₂_half_32 hR₀_le_half ha_S ha_pole ha_le ha_ne0
      ha_tendsto hj_mono hl_tendsto hI_eq h_tract_sub hg_an hg_inj hg_maps hg_inv hstep_cl
    calc ENNReal.ofReal δ
        ≤ ENNReal.ofReal (t + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hδ_le
      _ = ENNReal.ofReal t + (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add ht_pos.le ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      _ ≤ dimH (meromorphicOrbitInSet f (⋃ a ∈ S, poleTract f a R_target)) + (ε : ℝ≥0∞) := by
          gcongr
          exact hdim_pow.trans (dimH_mono him_sub_orbit)
  · push Not at hδ_pos
    rw [ENNReal.ofReal_of_nonpos hδ_pos]
    exact zero_le

/-- **Strict eventually-large lower bound under divergence at exponent `t` (`Remark 7.5`)**: if
$f \in \mathcal{B}$, $S \subseteq \mathcal{P}(f)$, $M \ge 1$ has $\{a \in S \mid M < m_f(a)\}$
finite and $\{a \in S \mid m_f(a) = M\}$ infinite, and the pole series diverges at $t \ge 0$, then
$$\mathrm{ENNReal.ofReal}(t) < \dim_{\mathrm{H}}(\mathcal{I}_R(f))$$
for every $R \in \mathbb{R}$. -/
theorem lt_dimH_meromorphicEventuallyLargeSet_of_not_poleSeriesSummable {f : ℂ → ℂ}
    (hfB : InClassB f) {S : Set ℂ} (hS_sub : S ⊆ meromorphicPoles f) {M : ℕ} (hM : 1 ≤ M)
    (hM_fin : {a ∈ S | M < poleMultiplicity f a}.Finite)
    (hM_inf : {a ∈ S | poleMultiplicity f a = M}.Infinite)
    {t : ℝ} (ht_nn : 0 ≤ t) (hdiv : ¬ poleSeriesSummable f S M t) (R_target : ℝ) :
    ENNReal.ofReal t < dimH (meromorphicEventuallyLargeSet f R_target) := by
  obtain ⟨R₀, hR₀, _, hS_sing⟩ := hfB.exists_radius_finiteSingularValues_subset_ball
  obtain ⟨θ₁, θ₂, hθ, hlt0, hlt_pad, hMπ_pad, hP_M_inf, hcone_div⟩ :=
    exists_divergence_openCone_at hS_sub hM hM_fin hM_inf hdiv
  let θ₁' : ℝ := θ₁ - π / 8
  let θ₂' : ℝ := θ₂ + π / 8
  let θ₀ : ℝ := (θ₁ + θ₂) / 2
  have hθ' : θ₁' < θ₂' := by dsimp [θ₁', θ₂']; linarith [Real.pi_pos]
  have hlt' : θ₂' - θ₁' < 2 * π := by dsimp [θ₁', θ₂']; linarith
  have hMπ' : θ₂' - θ₁' ≤ (M : ℝ) * π := by dsimp [θ₁', θ₂']; linarith
  have hθ₀_eq : (θ₁' + θ₂') / 2 = θ₀ := by dsimp [θ₁', θ₂', θ₀]; ring
  obtain ⟨R₂, h2R_target, hR₂_half_32, hR₂_half_2M, hR₂_half_ge1, hR₂_half_contr, hη_le⟩ :=
    exists_lower_cone_threshold f hR₀ hM (max R_target 0 + 1)
  have hR₂_half_pos : 0 < R₂ / 2 := by linarith
  have hR₀_le_half : R₀ ≤ R₂ / 2 := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ M := one_le_pow₀ (by norm_num)
    have hRz := le_zeroAvoidanceThreshold f R₀
    nlinarith
  have h2R₀_le : 2 * R₀ ≤ R₂ := by linarith
  obtain ⟨e, j_seq, _, ha_pole, ha_le, ha_norm, ha_ne0, ha_cone, _, hP_C_div, _, hj_mult⟩ :=
    exists_pole_cone_enumeration_at hS_sub hM_fin hP_M_inf hcone_div R₂ (by linarith)
  let a : ℕ → ℂ := fun j ↦ (e j : ℂ)
  have ha_inj : Function.Injective a := fun _ _ h ↦ e.injective (Subtype.ext h)
  let Ω_hat : Set ℂ := openExteriorCone θ₁' θ₂' (R₂ / 2)
  have hΩ_hat_open : IsOpen Ω_hat := isOpen_openExteriorCone hlt'.le hR₂_half_pos
  have hΩ_hat_sc : IsSimplyConnected Ω_hat :=
    isSimplyConnected_openExteriorCone hθ' hlt'.le hR₂_half_pos
  have hΩ_hat_sub : Ω_hat ⊆ {w : ℂ | R₂ / 2 < ‖w‖} := fun _ h ↦ h.2
  have h_tract_sub : ∀ j : ℕ, poleTract f (a j) (R₂ / 2) ⊆ Ω_hat := fun j ↦ by
    have h1 := poleTract_subset_openExteriorCone hfB hR₀ hS_sing (R₂ := R₂ / 2) hR₂_half_2M
      hη_le (ha_le j) (ha_cone j) (by linarith [ha_norm j])
    simpa [Ω_hat, θ₁', θ₂'] using h1
  have hbranch_ex : ∀ j : ℕ, ∃ g : ℂ → ℂ,
      AnalyticOnNhd ℂ g Ω_hat ∧ InjOn g Ω_hat ∧
        MapsTo g Ω_hat (poleTract f (a j) (R₂ / 2) \ {a j}) ∧
        ∀ w ∈ Ω_hat, meroEval f (g w) = w := fun j ↦ by
    obtain ⟨gs, hgs_props, -⟩ := exists_poleTract_inverse_branches hfB hR₀ hS_sing (ha_pole j)
      hR₀_le_half hΩ_hat_open hΩ_hat_sc hΩ_hat_sub
    have hm_pos : 0 < poleMultiplicity f (a j) := mem_meromorphicPoles_iff.mp (ha_pole j)
    exact ⟨gs ⟨0, hm_pos⟩, hgs_props ⟨0, hm_pos⟩⟩
  choose g hg_an hg_inj hg_maps hg_inv using hbranch_ex
  let b_scale : ℕ → ℝ := fun l ↦ threeStepBScale f M (a (j_seq l))
  let d_scale : ℕ → ℝ := fun j ↦ poleDScale f M (a j)
  have hb_pos : ∀ l, 0 < b_scale l := fun l ↦
    threeStepBScale_pos hfB.meromorphicOn hM (ha_pole (j_seq l)) (ha_ne0 (j_seq l))
  have hd_pos : ∀ j, 0 < d_scale j := fun j ↦
    poleDScale_pos hfB.meromorphicOn M (ha_pole j) (ha_ne0 j)
  have hd_div : ¬ Summable (fun j : ℕ ↦ d_scale j ^ t) :=
    not_summable_dScale_of_cone e ha_ne0 hP_C_div
  obtain ⟨K₀, hK₀_ge, hK₀_sum⟩ :=
    exists_block_end_ge (j_seq := j_seq) hb_pos (fun j ↦ (hd_pos j).le) hd_div 3 (by norm_num) 0
  let F : ℝ → ℝ := fun s ↦ b_scale 0 ^ s * ∑ j ∈ Finset.Icc (j_seq 0) K₀, d_scale j ^ s
  have hsum_cont : ∀ s : Finset ℕ, Continuous (fun x : ℝ ↦ ∑ j ∈ s, d_scale j ^ x) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      exact (Real.continuous_const_rpow (hd_pos j).ne').add ih
  have hF_cont : Continuous F :=
    (Real.continuous_const_rpow (hb_pos 0).ne').mul (hsum_cont _)
  have hlt2 : F t ∈ Set.Ioi 2 := by change (2 : ℝ) < F t; dsimp [F]; linarith
  obtain ⟨δ', hδ'_pos, hδ'⟩ :=
    Metric.mem_nhds_iff.mp (hF_cont.continuousAt (isOpen_Ioi.mem_nhds hlt2))
  let t' : ℝ := t + δ' / 2
  have ht_lt' : t < t' := by dsimp [t']; linarith
  have ht'_pos : 0 < t' := ht_nn.trans_lt ht_lt'
  have ht'_mem : t' ∈ Metric.ball t δ' := by
    rw [Metric.mem_ball, Real.dist_eq]
    dsimp [t']
    rw [show t + δ' / 2 - t = δ' / 2 by ring, abs_of_pos (half_pos hδ'_pos)]
    linarith
  have hFt' : 2 ≤ F t' := le_of_lt (hδ' ht'_mem)
  let l_seq : ℕ → ℕ := fun _ ↦ 0
  let h_seq : ℕ → ℕ := fun _ ↦ K₀
  let I : ℕ → Finset (ℕ × ℕ) := fun _ ↦ {0} ×ˢ Finset.Icc (j_seq 0) K₀
  have hI_ne : ∀ n, (I n).Nonempty := fun _ ↦
    (Finset.singleton_nonempty 0).product ⟨j_seq 0, Finset.mem_Icc.mpr ⟨le_rfl, hK₀_ge⟩⟩
  have hI_subexp : HasSubexponentialGrowth I :=
    hasSubexponentialGrowth_of_card_succ_le hI_ne fun _ ↦ Nat.le_succ _
  obtain ⟨hstep_cl, hdim_pow⟩ := threeStep_CIFS_dimH_ge hfB hR₀ hS_sing hM hθ' hlt' hMπ'
    hθ₀_eq hR₂_half_pos hR₂_half_32 hR₂_half_2M hR₂_half_ge1 hR₂_half_contr h2R₀_le ha_inj
    ha_pole ha_le ha_ne0 ha_norm hj_mult h_tract_sub hg_an hg_inj hg_maps hg_inv
    (l_seq := l_seq) (h_seq := h_seq) (fun _ ↦ rfl) hI_subexp ht'_pos (fun _ ↦ hFt')
  have him_sub := threeStep_limitSet_subset_eventuallyLargeSet hfB hR₀ hS_sing hM hlt' hθ₀_eq
    h2R_target hR₂_half_pos hR₂_half_32 hR₀_le_half ha_pole ha_le ha_ne0 ha_norm
    (fun _ ↦ rfl) h_tract_sub hg_an hg_inj hg_maps hg_inv hstep_cl
  calc ENNReal.ofReal t < ENNReal.ofReal t' := (ENNReal.ofReal_lt_ofReal_iff ht'_pos).mpr ht_lt'
    _ ≤ dimH (desingPow M '' nonautoLimitSet _ I _) := hdim_pow
    _ ≤ dimH (meromorphicEventuallyLargeSet f R_target) := dimH_mono him_sub

/-- **Remark 7.5 strict inequality at critical exponent**: if $f \in \mathcal{B}$ has infinitely
many poles with cofinitely bounded multiplicities and its pole series diverges at $t = \delta(f)$,
then $\mathrm{ENNReal.ofReal}(\delta(f)) < \dim_{\mathrm{H}}(\mathcal{I}_R(f))$ for every
$R \in \mathbb{R}$. -/
theorem lt_dimH_meromorphicEventuallyLargeSet_of_divergent_at_criticalExponent {f : ℂ → ℂ}
    (hfB : InClassB f) (hinf : (meromorphicPoles f).Infinite) {B : ℕ}
    (hB : {a ∈ meromorphicPoles f | B < poleMultiplicity f a}.Finite)
    (hdiv : ¬ poleSeriesSummable f (meromorphicPoles f) (maxPoleMultiplicityLimsup f)
      (poleSeriesCriticalExponent f)) (R : ℝ) :
    ENNReal.ofReal (poleSeriesCriticalExponent f) <
      dimH (meromorphicEventuallyLargeSet f R) :=
  lt_dimH_meromorphicEventuallyLargeSet_of_not_poleSeriesSummable hfB Subset.rfl
    (one_le_maxPoleMultiplicityLimsup hinf hB).1
    (finite_gt_maxPoleMultiplicityLimsup hinf hB)
    (infinite_eq_maxPoleMultiplicityLimsup hinf hB)
    (poleSeriesCriticalExponent_mem_Icc hfB hinf hB).1
    (by simpa [poleSeriesCriticalExponent_def] using hdiv) R

/-- **Proposition 5.7 (Truncated orbit-restricted escaping lower bound)**:
for $f \in \mathcal{B}$, $R_0 > 0$ enclosing $\overline{\mathcal{S}(f)}$, and $M \in \mathbb{N}$
such that $\mathcal{P}_{\le M}(f)$ is infinite, for every $R \in \mathbb{R}$,
$$\mathrm{ENNReal.ofReal}(\delta_M(f)) \le
\dim_{\mathrm{H}}\Big(\mathcal{I}\Big(f, \bigcup_{a \in \mathcal{P}_{\le M}(f)}
  U_a(R)\Big)\Big).$$ -/
theorem le_dimH_meromorphicOrbitInSet_poleSeriesCriticalExponentLE {f : ℂ → ℂ} (hfB : InClassB f)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hS_sing : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀)
    {M : ℕ} (hinf : (meromorphicPolesLE f M).Infinite) (R : ℝ) :
    ENNReal.ofReal (poleSeriesCriticalExponentLE f M) ≤
      dimH (meromorphicOrbitInSet f (⋃ a ∈ meromorphicPolesLE f M, poleTract f a R)) := by
  rw [poleSeriesCriticalExponentLE_def]
  obtain ⟨hM'_pos, _, hM'_fin, hM'_inf⟩ := poleMultiplicityLimsupLE_spec hinf
  exact le_dimH_meromorphicOrbitInSet_poleSeriesCriticalExponentOn hfB hR₀ hS_sing
    (meromorphicPolesLE_subset f M) hinf hM'_pos hM'_fin hM'_inf R

/-- **Escaping lower bound for class $\mathcal{B}$ maps with infinitely many poles of bounded
multiplicity**: if $f \in \mathcal{B}$, $\mathcal{P}(f)$ is infinite, and at most finitely many
poles have multiplicity exceeding $B$, then
$$\mathrm{ENNReal.ofReal}(\delta(f)) \le \dim_{\mathrm{H}}(\mathcal{I}(f)).$$ -/
theorem le_dimH_meromorphicEscapingSet_of_infinite_poles {f : ℂ → ℂ} (hfB : InClassB f)
    (hinf : (meromorphicPoles f).Infinite) {B : ℕ}
    (hB : {a ∈ meromorphicPoles f | B < poleMultiplicity f a}.Finite) :
    ENNReal.ofReal (poleSeriesCriticalExponent f) ≤ dimH (meromorphicEscapingSet f) := by
  obtain ⟨R₀, hR₀, _, hS_sing⟩ := hfB.exists_radius_finiteSingularValues_subset_ball
  rw [poleSeriesCriticalExponent_def]
  obtain ⟨hM_pos, _⟩ := one_le_maxPoleMultiplicityLimsup hinf hB
  have hM_fin := finite_gt_maxPoleMultiplicityLimsup hinf hB
  have hM_inf := infinite_eq_maxPoleMultiplicityLimsup hinf hB
  exact (le_dimH_meromorphicOrbitInSet_poleSeriesCriticalExponentOn hfB hR₀ hS_sing Subset.rfl hinf
    hM_pos hM_fin hM_inf R₀).trans
    (dimH_mono (meromorphicOrbitInSet_subset_escapingSet f _))

/-- **Main lower bound (Theorem 1.3 lower half)**: for any transcendental meromorphic function
$f \in \mathcal{B}$ with $\infty \notin \mathrm{AV}(f)$ and at most finitely many poles of
multiplicity exceeding $B$,
$$\mathrm{ENNReal.ofReal}(\delta(f)) \le \dim_{\mathrm{H}}(\mathcal{I}(f)).$$ -/
theorem le_dimH_meromorphicEscapingSet_of_inClassB {f : ℂ → ℂ}
    (hf_tr : ValueDistribution.IsTranscendental f) (hfB : InClassB f)
    (hav : ¬ IsMeromorphicAsymptoticValue f (∞ : OnePoint ℂ)) {B : ℕ}
    (hB : {a ∈ meromorphicPoles f | B < poleMultiplicity f a}.Finite) :
    ENNReal.ofReal (poleSeriesCriticalExponent f) ≤ dimH (meromorphicEscapingSet f) :=
  le_dimH_meromorphicEscapingSet_of_infinite_poles hfB
    (infinite_meromorphicPoles_of_inClassB_of_not_asymptoticValue_infty hf_tr hfB hav) hB

end EscapingLowerBound

end Papers.arxiv_2103_02254
