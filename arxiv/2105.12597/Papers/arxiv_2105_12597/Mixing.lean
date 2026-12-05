module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Li, Mohamad Assaad, "Distributed
   Zeroth-Order Stochastic Optimization in Time-varying Networks", arXiv:2105.12597 (v1),
   https://arxiv.org/abs/2105.12597. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TimeVaryingStochastic.Basic
public import Papers.arxiv_2105_12597.Algorithm

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Distributed Zeroth-Order Stochastic Optimization: Network Mixing and Disagreement Bounds

Time-varying doubly stochastic transition-matrix mixing and quantitative node-to-average consensus
disagreement bounds for Wenjie Li and Mohamad Assaad, *Distributed Zeroth-Order Stochastic
Optimization in Time-varying Networks* (`arXiv:2105.12597v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_12597.isPeriodicStronglyConnected_of_forall_Ico`,
  `Papers.arxiv_2105_12597.a_le_half_of_isPeriodicStronglyConnected`
* `Papers.arxiv_2105_12597.abs_timeVaryingTransition_sub_inv_le_nedic_succ`,
  `Papers.arxiv_2105_12597.abs_timeVaryingTransition_sub_inv_le_nedic`
* `Papers.arxiv_2105_12597.disagreementBoundVanishing`,
  `Papers.arxiv_2105_12597.disagreementBoundConst`
* `Papers.arxiv_2105_12597.dzoscoStepResidual`,
  `Papers.arxiv_2105_12597.norm_dzoscoStepResidual_le`,
  `Papers.arxiv_2105_12597.dzoscoIter_sub_nodeAvg_eq_zero_of_le_one`
* `Papers.arxiv_2105_12597.dzoscoIter_eq_neg_dzoscoStepResidual_sub_sum`,
  `Papers.arxiv_2105_12597.nodeAvg_dzoscoIter_eq_neg_sub_sum`,
  `Papers.arxiv_2105_12597.norm_dzoscoIter_sub_nodeAvg_le_of_stepResidual_bound`
* `Papers.arxiv_2105_12597.norm_dzoscoBoxIter_sub_nodeAvg_le_vanishing_of_query_mem`,
  `Papers.arxiv_2105_12597.norm_dzoscoBoxIter_sub_nodeAvg_le_vanishing`,
  `Papers.arxiv_2105_12597.norm_dzoscoBallIter_sub_nodeAvg_le_const`

## Source correspondence & errata

* Section II.B, Assumption A1 & Nedić–Ozdaglar (2009) mixing (`arxiv_siam.tex`, lines 270–276,
  461–462, 861–868); Section III.B & Appendix B (lines 451–469, 822–901).
* Errata: Assumption A1 omits positive self-loops `0 < A t i i`, needed to rule out bipartite
  switching; vanishing-step disagreement (`arxiv_siam.tex`, lines 452–462, 891) requires `0 ≤ c₂`
  and `0 ≤ c₃ ≤ 1` (`c₃ = c₁ - c₂`) for `K_t ⊆ K_{t+1}` and `(1 + x) ^ c₃ ≤ 1 + c₃ * x`.
-/

public section
noncomputable section

open Finset Filter MeasureTheory Metric Module ProbabilityTheory Set Topology
open scoped ENNReal NNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2105_12597

/-! ### 1. Periodic Strong Connectivity and Nedić–Ozdaglar Geometric Mixing -/

section NetworkMixing

variable {N τ : ℕ} {a : ℝ} {A : ℕ → Matrix (Fin N) (Fin N) ℝ}

private lemma pow_block_pos_lt_one (hN : 2 ≤ N) (hτ : 1 ≤ τ) (ha₀ : 0 < a) (ha₁ : a < 1) :
    1 ≤ (N - 1) * τ ∧ 0 < a ^ ((N - 1) * τ) ∧ a ^ ((N - 1) * τ) < 1 := by
  have hB : 1 ≤ (N - 1) * τ := Nat.mul_pos (by omega) hτ
  exact ⟨hB, pow_pos ha₀ _, pow_lt_one₀ ha₀.le ha₁ (by omega)⟩

/-- Strong connectivity over every `τ`-slot window `[t₀, t₀ + τ)` implies
`Matrix.IsPeriodicStronglyConnected A τ` (`arxiv_siam.tex`, lines 273–276). -/
theorem isPeriodicStronglyConnected_of_forall_Ico (hτ : 1 ≤ τ) (hconn : ∀ t₀ : ℕ,
    (Digraph.ofArcSet {(i, j) | ∃ t ∈ Finset.Ico t₀ (t₀ + τ), 0 < A t i j}).IsStronglyConnected) :
    Matrix.IsPeriodicStronglyConnected A τ := by
  rw [Matrix.isPeriodicStronglyConnected_iff]
  refine ⟨hτ, fun k ↦ (Digraph.isStronglyConnected_reverse_iff).mp ((hconn (k + 1)).mono ?_)⟩
  rintro i j ⟨t, ht, hpos⟩; simp only [Finset.mem_Ico] at ht
  exact ⟨t - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by rwa [show k + (t - k) = t by omega]⟩

private def vecOsc [NeZero N] (x : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty x - Finset.univ.inf' Finset.univ_nonempty x

private lemma vecOsc_nonneg [NeZero N] (x : Fin N → ℝ) : 0 ≤ vecOsc x := by
  obtain ⟨i₀⟩ := Finset.univ_nonempty (α := Fin N)
  exact sub_nonneg.mpr ((Finset.inf'_le x (mem_univ i₀)).trans (Finset.le_sup' x (mem_univ i₀)))

private lemma vecOsc_mulVec_le [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hM_lb : ∀ i j, δ ≤ M i j) (hM_row : ∀ i, ∑ j, M i j = 1) (x : Fin N → ℝ) :
    vecOsc (M *ᵥ x) ≤ (1 - δ) * vecOsc x := by
  let mx := Finset.univ.sup' Finset.univ_nonempty x
  let mn := Finset.univ.inf' Finset.univ_nonempty x
  have hW : ∀ i j, 0 ≤ M i j - δ := fun i j ↦ sub_nonneg.mpr (hM_lb i j)
  have hid : ∀ i, (M *ᵥ x) i = ∑ j, (M i j - δ) * x j + δ * ∑ j, x j := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum : ∀ (c : ℝ) (i : Fin N), ∑ j, (M i j - δ) * c = (1 - (N : ℝ) * δ) * c := fun c i ↦ by
    simp [← Finset.sum_mul, Finset.sum_sub_distrib, hM_row i, Finset.sum_const, nsmul_eq_mul]
  have hub : Finset.univ.sup' Finset.univ_nonempty (M *ᵥ x) ≤
      (1 - (N : ℝ) * δ) * mx + δ * ∑ j, x j := Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by
    linarith [hid i, hsum mx i, Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (Finset.le_sup' x (Finset.mem_univ j)) (hW i j)]
  have hlb : (1 - (N : ℝ) * δ) * mn + δ * ∑ j, x j ≤
      Finset.univ.inf' Finset.univ_nonempty (M *ᵥ x) := Finset.le_inf' Finset.univ_nonempty _
    fun i _ ↦ by linarith [hid i, hsum mn i, Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (Finset.inf'_le x (Finset.mem_univ j)) (hW i j)]
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hosc : vecOsc (M *ᵥ x) ≤ (1 - (N : ℝ) * δ) * (mx - mn) := by
    change Finset.univ.sup' _ _ - Finset.univ.inf' _ _ ≤ _; linarith
  exact hosc.trans (mul_le_mul_of_nonneg_right (by nlinarith) (vecOsc_nonneg x))

private lemma abs_sub_inv_le_vecOsc_of_sum_eq_one [NeZero N] {col : Fin N → ℝ}
    (hsum : ∑ u : Fin N, col u = 1) (i : Fin N) : |col i - (N : ℝ)⁻¹| ≤ vecOsc col := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have h1 : ∑ _u : Fin N, Finset.univ.inf' Finset.univ_nonempty col ≤ ∑ u, col u :=
    Finset.sum_le_sum fun u _ ↦ Finset.inf'_le col (Finset.mem_univ u)
  have h2 : ∑ u, col u ≤ ∑ _u : Fin N, Finset.univ.sup' Finset.univ_nonempty col :=
    Finset.sum_le_sum fun u _ ↦ Finset.le_sup' col (Finset.mem_univ u)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum] at h1 h2
  have hinf := ((le_div_iff₀' hN).mpr h1).trans_eq (one_div _)
  have hsup := (one_div (N : ℝ)).symm.trans_le ((div_le_iff₀' hN).mpr h2)
  rw [abs_le]; dsimp only [vecOsc]
  exact ⟨by linarith [Finset.inf'_le col (mem_univ i)],
    by linarith [Finset.le_sup' col (mem_univ i)]⟩

/-- Under `2 ≤ N`, double stochasticity, positive self-loops, positive-entry lower bound `a`,
and `Matrix.IsPeriodicStronglyConnected A τ`, the threshold satisfies `a ≤ 1 / 2` (`a < 1`). -/
theorem a_le_half_of_isPeriodicStronglyConnected (hN : 2 ≤ N)
    (hA_ds : ∀ t, A t ∈ doublyStochastic ℝ (Fin N)) (hA_diag : ∀ t (i : Fin N), 0 < A t i i)
    (hA_lb : ∀ t (i j : Fin N), 0 < A t i j → a ≤ A t i j)
    (hA_conn : Matrix.IsPeriodicStronglyConnected A τ) : a ≤ 1 / 2 := by
  let i₀ : Fin N := ⟨0, by omega⟩; let i₁ : Fin N := ⟨1, by omega⟩
  have hnu : ({i₀} : Set (Fin N)) ≠ Set.univ := fun h ↦ by
    have hv := congrArg Fin.val (Set.mem_singleton_iff.mp (h ▸ Set.mem_univ i₁))
    norm_num [i₀, i₁] at hv
  obtain ⟨t, _, j, hj, i, hi, hpos⟩ := hA_conn.exists_pos_mem_notMem 0 ⟨i₀, rfl⟩ hnu
  obtain rfl : j = i₀ := Set.mem_singleton_iff.mp hj
  have hsum_le : A (0 + 1 + t) i i + A (0 + 1 + t) i i₀ ≤ ∑ k : Fin N, A (0 + 1 + t) i k := by
    rw [← Finset.sum_pair (fun h ↦ hi (Set.mem_singleton_iff.mpr h))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦
      nonneg_of_mem_doublyStochastic (hA_ds _)
  linarith [sum_row_of_mem_doublyStochastic (hA_ds (0 + 1 + t)) i,
    hA_lb (0 + 1 + t) i i (hA_diag (0 + 1 + t) i), hA_lb (0 + 1 + t) i i₀ hpos]

private lemma nedic_constants_bounds (hN : 2 ≤ N) (ha : 0 < a)
    (hA_ds : ∀ t, A t ∈ doublyStochastic ℝ (Fin N)) (hA_diag : ∀ t (i : Fin N), 0 < A t i i)
    (hA_lb : ∀ t (i j : Fin N), 0 < A t i j → a ≤ A t i j)
    (hA_conn : Matrix.IsPeriodicStronglyConnected A τ) : 1 ≤ τ ∧ a < 1 ∧ 0 < nedicRho N τ a ∧
      0 < nedicEta N τ a ∧ nedicEta N τ a < 1 ∧ 0 < 1 - nedicEta N τ a := by
  have hτ : 1 ≤ τ := hA_conn.one_le
  have ha₁ : a < 1 :=
    (a_le_half_of_isPeriodicStronglyConnected hN hA_ds hA_diag hA_lb hA_conn).trans_lt (by norm_num)
  have hη_lt : nedicEta N τ a < 1 := nedicEta_lt_one hN hτ ha ha₁
  exact ⟨hτ, ha₁, nedicRho_pos hN hτ ha ha₁, nedicEta_pos hN hτ ha ha₁, hη_lt, sub_pos.mpr hη_lt⟩

private lemma transitionProd_block_entry_ge (hN : 2 ≤ N) (ha : 0 < a)
    (hA_ds : ∀ t, A t ∈ doublyStochastic ℝ (Fin N)) (hA_diag : ∀ t (i : Fin N), 0 < A t i i)
    (hA_lb : ∀ t (i j : Fin N), 0 < A t i j → a ≤ A t i j)
    (hA_conn : Matrix.IsPeriodicStronglyConnected A τ) {s : ℕ} (hs : 1 ≤ s) (i j₀ : Fin N) :
    a ^ ((N - 1) * τ) ≤ Matrix.transitionProd A s ((N - 1) * τ) i j₀ := by
  let R : ℕ → Finset (Fin N) := fun m ↦
    Finset.univ.filter fun u ↦ a ^ m ≤ Matrix.transitionProd A s m u j₀
  have hj₀_mem0 : j₀ ∈ R 0 := by simp [R]
  have hadvance : ∀ (k : ℕ) (u v : Fin N), 0 < A (s + k) v u → u ∈ R k → v ∈ R (k + 1) := by
    intro k u v hpos hu; simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rw [Matrix.transitionProd_succ, Matrix.mul_apply, pow_succ']
    exact (mul_le_mul (hA_lb _ v u hpos) hu (pow_nonneg ha.le k)
      (nonneg_of_mem_doublyStochastic (hA_ds _))).trans
      (Finset.single_le_sum (f := fun w ↦ A (s + k) v w * Matrix.transitionProd A s k w j₀)
        (fun w _ ↦ mul_nonneg (nonneg_of_mem_doublyStochastic (hA_ds _))
          (Matrix.transitionProd_nonneg hA_ds s k w j₀)) (Finset.mem_univ u))
  have hR_mono : Monotone R := monotone_nat_of_le_succ fun m u hu ↦
    hadvance m u u (hA_diag (s + m) u) hu
  have hR_grow : ∀ m : ℕ, R m ≠ Finset.univ → (R m).card + 1 ≤ (R (m + τ)).card := fun m hne ↦ by
    obtain ⟨t, ht, u, hu, v, hv, hpos⟩ := hA_conn.exists_pos_mem_notMem (s + m - 1)
      ⟨j₀, Finset.mem_coe.mpr (hR_mono (Nat.zero_le m) hj₀_mem0)⟩
      (fun h ↦ hne (Finset.coe_injective (by simpa using h)))
    rw [show s + m - 1 + 1 + t = s + (m + t) by omega] at hpos
    have hv_mτ : v ∈ R (m + τ) := hR_mono (by omega)
      (hadvance (m + t) u v hpos (hR_mono (Nat.le_add_right m t) (Finset.mem_coe.mp hu)))
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset
      (hR_mono (Nat.le_add_right m τ))).mpr ⟨v, hv_mτ, Finset.mem_coe.not.mp hv⟩)
  by_contra hnot
  have hne_top : R ((N - 1) * τ) ≠ Finset.univ := fun h ↦ by
    have hi : i ∈ R ((N - 1) * τ) := h ▸ Finset.mem_univ i
    exact hnot (Finset.mem_filter.mp hi).2
  have hlb : ∀ b ≤ N - 1, b + 1 ≤ (R (b * τ)).card := fun b hb ↦ by
    induction b with
    | zero => rw [Nat.zero_mul]; exact Finset.one_le_card.mpr ⟨j₀, hj₀_mem0⟩
    | succ b ih =>
      have hne_b : R (b * τ) ≠ Finset.univ := fun h ↦ hne_top (Finset.eq_univ_of_forall fun x ↦
        hR_mono (Nat.mul_le_mul_right τ (by omega)) (h ▸ Finset.mem_univ x))
      have hg := hR_grow (b * τ) hne_b
      rw [show b * τ + τ = (b + 1) * τ by ring] at hg; linarith [ih (by omega)]
  have hc1 := hlb (N - 1) le_rfl
  have hc2 : (R ((N - 1) * τ)).card ≤ N := by simpa using Finset.card_le_univ (R ((N - 1) * τ))
  exact hne_top (Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega))

/-- Geometric mixing bound with sharper `k + 1 - s` exponent for `1 ≤ s ≤ k`
(`arxiv_siam.tex`, lines 461–462, 861–868). -/
theorem abs_timeVaryingTransition_sub_inv_le_nedic_succ (hN : 2 ≤ N) (ha : 0 < a)
    (hA_ds : ∀ t, A t ∈ doublyStochastic ℝ (Fin N)) (hA_diag : ∀ t (i : Fin N), 0 < A t i i)
    (hA_lb : ∀ t (i j : Fin N), 0 < A t i j → a ≤ A t i j)
    (hA_conn : Matrix.IsPeriodicStronglyConnected A τ) {k s : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k)
    (i j : Fin N) : |(Matrix.timeVaryingTransition A k s) i j - (N : ℝ)⁻¹| ≤
        (1 - a ^ ((N - 1) * τ))⁻¹ * nedicEta N τ a ^ (k + 1 - s) ∧
      |(Matrix.timeVaryingTransition A k s) i j - (N : ℝ)⁻¹| ≤
        nedicRho N τ a * nedicEta N τ a ^ (k + 1 - s) := by
  have hNe : NeZero N := ⟨by omega⟩
  obtain ⟨hτ, ha₁, _, hη_pos, hη_lt, _⟩ := nedic_constants_bounds hN ha hA_ds hA_diag hA_lb hA_conn
  let B₀ := (N - 1) * τ; obtain ⟨hB₀, haB_pos, haB_lt⟩ := pow_block_pos_lt_one hN hτ ha ha₁
  let x₀ := 1 - a ^ B₀; have hx₀_pos : 0 < x₀ := sub_pos.mpr haB_lt
  let d := k + 1 - s; let q := d / B₀; let rem := d % B₀
  have hq_osc : ∀ (m : ℕ) (z : Fin N → ℝ),
      vecOsc (Matrix.transitionProd A s (m * B₀) *ᵥ z) ≤ x₀ ^ m * vecOsc z := fun m z ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Nat.add_comm (m * B₀) B₀, Matrix.transitionProd_add, ← Matrix.mulVec_mulVec]
      have hM_ds := Matrix.transitionProd_mem_doublyStochastic hA_ds (s + m * B₀) B₀
      exact (vecOsc_mulVec_le haB_pos.le (transitionProd_block_entry_ge hN ha hA_ds hA_diag hA_lb
        hA_conn (Nat.le_add_right_of_le hs)) (sum_row_of_mem_doublyStochastic hM_ds) _).trans
        ((mul_le_mul_of_nonneg_left ih hx₀_pos.le).trans_eq (by ring))
  let ej : Fin N → ℝ := Pi.single j 1
  have hej_osc : vecOsc ej ≤ 1 := by
    have hsup : Finset.univ.sup' Finset.univ_nonempty ej ≤ 1 :=
      Finset.sup'_le Finset.univ_nonempty ej fun u _ ↦ by by_cases h : u = j <;> simp [ej, h]
    have hinf : 0 ≤ Finset.univ.inf' Finset.univ_nonempty ej :=
      Finset.le_inf' Finset.univ_nonempty ej fun u _ ↦ by by_cases h : u = j <;> simp [ej, h]
    change Finset.univ.sup' _ _ - Finset.univ.inf' _ _ ≤ 1; linarith
  have hΦ_osc : vecOsc (Matrix.timeVaryingTransition A k s *ᵥ ej) ≤ x₀ ^ q := by
    rw [Matrix.timeVaryingTransition_of_le A hsk]
    change vecOsc (Matrix.transitionProd A s d *ᵥ ej) ≤ x₀ ^ q
    rw [show d = rem + q * B₀ by have := Nat.div_add_mod d B₀; dsimp only [q, rem] at *; linarith,
      Matrix.transitionProd_add, ← Matrix.mulVec_mulVec]
    have hrem_ds := Matrix.transitionProd_mem_doublyStochastic hA_ds (s + q * B₀) rem
    have hrem := vecOsc_mulVec_le le_rfl (fun u v ↦ nonneg_of_mem_doublyStochastic hrem_ds)
      (sum_row_of_mem_doublyStochastic hrem_ds) (Matrix.transitionProd A s (q * B₀) *ᵥ ej)
    rw [sub_zero, one_mul] at hrem
    exact hrem.trans ((hq_osc q ej).trans (mul_le_of_le_one_right (pow_nonneg hx₀_pos.le q)
      hej_osc))
  have hcol_eq : ∀ u, (Matrix.timeVaryingTransition A k s *ᵥ ej) u =
      (Matrix.timeVaryingTransition A k s) u j := fun u ↦ by simp [ej, Matrix.mulVec_single]
  have habs_le_osc : |(Matrix.timeVaryingTransition A k s) i j - (N : ℝ)⁻¹| ≤ x₀ ^ q := by
    rw [← hcol_eq i]; refine (abs_sub_inv_le_vecOsc_of_sum_eq_one ?_ i).trans hΦ_osc
    simp_rw [hcol_eq]; exact Matrix.sum_col_timeVaryingTransition hA_ds k s j
  have hη_B₀ : nedicEta N τ a ^ B₀ = x₀ := by
    rw [nedicEta_def, ← Real.rpow_natCast, ← Real.rpow_mul hx₀_pos.le,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  have hpow_cmp : x₀ * x₀ ^ q ≤ nedicEta N τ a ^ d := by
    have hmod : rem < B₀ := Nat.mod_lt d hB₀
    have hd_le : d ≤ (q + 1) * B₀ := by
      have hdiv := Nat.div_add_mod d B₀; dsimp only [q, rem] at hmod ⊢; nlinarith
    rw [show x₀ * x₀ ^ q = (nedicEta N τ a ^ B₀) ^ (q + 1) by rw [hη_B₀]; ring, ← pow_mul, mul_comm]
    exact pow_le_pow_of_le_one hη_pos.le hη_lt.le hd_le
  have hres1 : |(Matrix.timeVaryingTransition A k s) i j - (N : ℝ)⁻¹| ≤
      x₀⁻¹ * nedicEta N τ a ^ d := by
    rw [show x₀ ^ q = x₀⁻¹ * (x₀ * x₀ ^ q) by field_simp [hx₀_pos.ne']] at habs_le_osc
    exact habs_le_osc.trans (mul_le_mul_of_nonneg_left hpow_cmp (inv_nonneg.mpr hx₀_pos.le))
  exact ⟨hres1, hres1.trans (mul_le_mul_of_nonneg_right
    (inv_one_sub_pow_le_nedicRho hN hτ ha ha₁) (pow_nonneg hη_pos.le d))⟩

/-- Geometric mixing bound for all `s ≤ k` (`arxiv_siam.tex`, line 864). -/
theorem abs_timeVaryingTransition_sub_inv_le_nedic (hN : 2 ≤ N) (ha : 0 < a)
    (hA_ds : ∀ t, A t ∈ doublyStochastic ℝ (Fin N)) (hA_diag : ∀ t (i : Fin N), 0 < A t i i)
    (hA_lb : ∀ t (i j : Fin N), 0 < A t i j → a ≤ A t i j)
    (hA_conn : Matrix.IsPeriodicStronglyConnected A τ) {k s : ℕ} (hsk : s ≤ k) (i j : Fin N) :
    |(Matrix.timeVaryingTransition A k s) i j - (N : ℝ)⁻¹| ≤
        (1 - a ^ ((N - 1) * τ))⁻¹ * nedicEta N τ a ^ (k - s) ∧
      |(Matrix.timeVaryingTransition A k s) i j - (N : ℝ)⁻¹| ≤
        nedicRho N τ a * nedicEta N τ a ^ (k - s) := by
  obtain ⟨hτ, ha₁, _, hη_pos, hη_lt, _⟩ := nedic_constants_bounds hN ha hA_ds hA_diag hA_lb hA_conn
  obtain ⟨_, haB_pos, haB_lt⟩ := pow_block_pos_lt_one hN hτ ha ha₁
  have hx₀_pos : 0 < 1 - a ^ ((N - 1) * τ) := sub_pos.mpr haB_lt
  suffices h1 : |(Matrix.timeVaryingTransition A k s) i j - (N : ℝ)⁻¹| ≤
      (1 - a ^ ((N - 1) * τ))⁻¹ * nedicEta N τ a ^ (k - s) from
    ⟨h1, h1.trans (mul_le_mul_of_nonneg_right
      (inv_one_sub_pow_le_nedicRho hN hτ ha ha₁) (pow_nonneg hη_pos.le _))⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [Nat.sub_zero, pow_zero, mul_one, Matrix.timeVaryingTransition_self]
      have h00 : 0 ≤ A 0 i j := nonneg_of_mem_doublyStochastic (hA_ds 0)
      have h01 : A 0 i j ≤ 1 := (Finset.single_le_sum (f := fun u ↦ A 0 i u)
        (fun _ _ ↦ nonneg_of_mem_doublyStochastic (hA_ds 0)) (mem_univ j)).trans_eq
        (sum_row_of_mem_doublyStochastic (hA_ds 0) i)
      have hinv0 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
      have hinv1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N))
      exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans
        ((one_le_inv₀ hx₀_pos).mpr (sub_lt_self 1 haB_pos).le)
    · rw [Nat.sub_zero, ← Matrix.timeVaryingTransition_mul_right A (Nat.zero_le k)]
      have hcol0 := sum_col_of_mem_doublyStochastic (hA_ds 0) j
      rw [show (Matrix.timeVaryingTransition A k 1 * A 0) i j - (N : ℝ)⁻¹ =
          ∑ m : Fin N, ((Matrix.timeVaryingTransition A k 1) i m - (N : ℝ)⁻¹) * A 0 m j by
        simp [Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hcol0]]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun m ↦
        ((1 - a ^ ((N - 1) * τ))⁻¹ * nedicEta N τ a ^ (k + 1 - 1)) * A 0 m j)
          fun m _ ↦ ?_).trans_eq (by rw [← Finset.mul_sum, hcol0, mul_one, Nat.add_sub_cancel]))
      rw [abs_mul, abs_of_nonneg (nonneg_of_mem_doublyStochastic (hA_ds 0))]
      exact mul_le_mul_of_nonneg_right (abs_timeVaryingTransition_sub_inv_le_nedic_succ hN ha
        hA_ds hA_diag hA_lb hA_conn le_rfl hk_pos i m).1 (nonneg_of_mem_doublyStochastic (hA_ds 0))
  · exact ((abs_timeVaryingTransition_sub_inv_le_nedic_succ hN ha hA_ds hA_diag hA_lb hA_conn
      hs_pos hsk i j).1).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hη_pos.le hη_lt.le (by omega)) (inv_nonneg.mpr hx₀_pos.le))

end NetworkMixing

/-! ### 2. Consensus Disagreement Bounds for D-ZOSCO Trajectories -/

section ConsensusDisagreement

/-- Consensus disagreement bound `δ_t` under vanishing step-sizes (`arxiv_siam.tex`, line 459). -/
def disagreementBoundVanishing (N τ M : ℕ) (a c₃ V C : ℝ) (α β : ℕ → ℝ) (t : ℕ) : ℝ :=
  ((2 : ℝ) ^ (1 + c₃) + (N : ℝ) * nedicRho N τ a *
    ((1 + c₃) / (1 - nedicEta N τ a) + c₃ / (1 - nedicEta N τ a) ^ 2)) *
    Real.sqrt M * V * C * (α t / β t)

/-- Definitional unfolding of `disagreementBoundVanishing`. -/
theorem disagreementBoundVanishing_def (N τ M : ℕ) (a c₃ V C : ℝ) (α β : ℕ → ℝ) :
    disagreementBoundVanishing N τ M a c₃ V C α β = fun t ↦
      ((2 : ℝ) ^ (1 + c₃) + (N : ℝ) * nedicRho N τ a *
        ((1 + c₃) / (1 - nedicEta N τ a) + c₃ / (1 - nedicEta N τ a) ^ 2)) *
        Real.sqrt M * V * C * (α t / β t) := by rfl

@[simp, grind =]
theorem disagreementBoundVanishing_apply (N τ M : ℕ) (a c₃ V C : ℝ) (α β : ℕ → ℝ) (t : ℕ) :
    disagreementBoundVanishing N τ M a c₃ V C α β t =
      ((2 : ℝ) ^ (1 + c₃) + (N : ℝ) * nedicRho N τ a *
        ((1 + c₃) / (1 - nedicEta N τ a) + c₃ / (1 - nedicEta N τ a) ^ 2)) *
        Real.sqrt M * V * C * (α t / β t) := by rfl

/-- Consensus disagreement bound `δ` under constant step-sizes (`arxiv_siam.tex`, line 467). -/
def disagreementBoundConst (N τ : ℕ) (a C α₀ β₀ : ℝ) : ℝ :=
  (2 + (N : ℝ) * nedicRho N τ a * (nedicEta N τ a / (1 - nedicEta N τ a))) * C * (α₀ / β₀)

/-- Definitional unfolding of `disagreementBoundConst`. -/
theorem disagreementBoundConst_def (N τ : ℕ) (a C α₀ β₀ : ℝ) :
    disagreementBoundConst N τ a C α₀ β₀ =
      (2 + (N : ℝ) * nedicRho N τ a * (nedicEta N τ a / (1 - nedicEta N τ a))) * C * (α₀ / β₀) := by
  rfl

section ExplicitTrajectoryUnrolling

variable {N M : ℕ} {Ω Ξ : Type*} (Kseq : ℕ → Set (EuclideanSpace ℝ (Fin M)))
  (A : ℕ → Matrix (Fin N) (Fin N) ℝ) (F : Fin N → EuclideanSpace ℝ (Fin M) → Ξ → ℝ)
  (α β : ℕ → ℝ) (ν : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin M)) (ξ : Fin N → ℕ → Ω → Ξ)

/-- At initialization `t ≤ 1`, every local iterate coincides with `nodeAvg` (`0`). -/
theorem dzoscoIter_sub_nodeAvg_eq_zero_of_le_one {t : ℕ} (ht : t ≤ 1) (ω : Ω) (i : Fin N) :
    dzoscoIter Kseq A F α β ν ξ t ω i - nodeAvg (dzoscoIter Kseq A F α β ν ξ) t ω = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl <;> simp

/-- Projected consensus step residual `Δ_i(s) = ∑ j, A_{i,j}(s) • θ_j(s) - θ_i(s + 1)`. -/
def dzoscoStepResidual (s : ℕ) (ω : Ω) (i : Fin N) : EuclideanSpace ℝ (Fin M) :=
  ∑ j : Fin N, A s i j • dzoscoIter Kseq A F α β ν ξ s ω j -
    dzoscoIter Kseq A F α β ν ξ (s + 1) ω i

/-- Definitional unfolding of `dzoscoStepResidual`. -/
theorem dzoscoStepResidual_def : dzoscoStepResidual Kseq A F α β ν ξ = fun s ω i ↦
    ∑ j : Fin N, A s i j • dzoscoIter Kseq A F α β ν ξ s ω j -
      dzoscoIter Kseq A F α β ν ξ (s + 1) ω i := by rfl

@[simp, grind =]
theorem dzoscoStepResidual_apply (s : ℕ) (ω : Ω) (i : Fin N) :
    dzoscoStepResidual Kseq A F α β ν ξ s ω i =
      ∑ j : Fin N, A s i j • dzoscoIter Kseq A F α β ν ξ s ω j -
        dzoscoIter Kseq A F α β ν ξ (s + 1) ω i := by rfl

/-- Trajectory unrolling of `dzoscoIter` for `t ≥ 2` from `θ_j(1) = 0` (`arxiv_siam.tex`,
lines 842–847). -/
theorem dzoscoIter_eq_neg_dzoscoStepResidual_sub_sum {t : ℕ} (ht : 2 ≤ t) (ω : Ω) (i : Fin N) :
    dzoscoIter Kseq A F α β ν ξ t ω i = -dzoscoStepResidual Kseq A F α β ν ξ (t - 1) ω i -
      ∑ s ∈ Finset.Icc 1 (t - 2), ∑ j : Fin N,
        (Matrix.timeVaryingTransition A (t - 1) (s + 1)) i j •
          dzoscoStepResidual Kseq A F α β ν ξ s ω j := by
  ext m
  let x : ℕ → Fin N → ℝ := fun r j ↦ (dzoscoIter Kseq A F α β ν ξ r ω j).ofLp m
  let u : ℕ → Fin N → ℝ := fun r j ↦ -(dzoscoStepResidual Kseq A F α β ν ξ r ω j).ofLp m
  have hx : ∀ r, x (r + 1) = A r *ᵥ x r + u r := fun r ↦ by
    ext k; simp only [x, u, Matrix.mulVec, dotProduct, Pi.add_apply, dzoscoStepResidual_apply,
      WithLp.ofLp_sub, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, Pi.sub_apply]; ring
  have hrec := congrFun (Matrix.mulVec_recurrence_eq_timeVaryingTransition_of_pos A x u hx
    (by omega : 1 ≤ t) (by omega : 1 ≤ t)) i
  rw [show x 1 = 0 by ext k; simp [x], Matrix.mulVec_zero, zero_add, Finset.sum_apply,
    show Finset.Ico 1 t = insert (t - 1) (Finset.Icc 1 (t - 2)) by
      ext r; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
    Matrix.timeVaryingTransition_succ_right, Matrix.one_mulVec] at hrec
  simp only [x, u, Matrix.mulVec, dotProduct, mul_neg, Finset.sum_neg_distrib] at hrec
  change (dzoscoIter Kseq A F α β ν ξ t ω i).ofLp m = _
  simp only [WithLp.ofLp_sub, WithLp.ofLp_neg, Pi.sub_apply, Pi.neg_apply, WithLp.ofLp_sum,
    Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; linarith

end ExplicitTrajectoryUnrolling

variable {N τ M : ℕ} {Ω Ξ : Type*}

/-- Trajectory unrolling of `nodeAvg (dzoscoIter ...)` for `t ≥ 2` (`arxiv_siam.tex`,
lines 849–853). -/
theorem nodeAvg_dzoscoIter_eq_neg_sub_sum (Kseq : ℕ → Set (EuclideanSpace ℝ (Fin M)))
    {A : ℕ → Matrix (Fin N) (Fin N) ℝ} (hA_ds : ∀ s, A s ∈ doublyStochastic ℝ (Fin N))
    (F : Fin N → EuclideanSpace ℝ (Fin M) → Ξ → ℝ) (α β : ℕ → ℝ)
    (ν : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin M)) (ξ : Fin N → ℕ → Ω → Ξ)
    {t : ℕ} (ht : 2 ≤ t) (ω : Ω) : nodeAvg (dzoscoIter Kseq A F α β ν ξ) t ω =
      -(N : ℝ)⁻¹ • ∑ j : Fin N, dzoscoStepResidual Kseq A F α β ν ξ (t - 1) ω j -
        ∑ s ∈ Finset.Icc 1 (t - 2),
          ∑ j : Fin N, (N : ℝ)⁻¹ • dzoscoStepResidual Kseq A F α β ν ξ s ω j := by
  rw [nodeAvg_apply]; simp_rw [dzoscoIter_eq_neg_dzoscoStepResidual_sub_sum Kseq A F α β ν ξ ht ω]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, smul_sub, smul_neg, neg_smul]
  congr 1; rw [Finset.sum_comm, Finset.smul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_comm, Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [← Finset.sum_smul, Matrix.sum_col_timeVaryingTransition hA_ds (t - 1) (s + 1) j, one_smul]

variable {Kseq : ℕ → Set (EuclideanSpace ℝ (Fin M))} {K : Set (EuclideanSpace ℝ (Fin M))}
  {a c₁ c₂ c₃ α₀ β₀ V C : ℝ} {A : ℕ → Matrix (Fin N) (Fin N) ℝ}
  {F : Fin N → EuclideanSpace ℝ (Fin M) → Ξ → ℝ} {α β : ℕ → ℝ}
  {ν : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin M)} {ξ : Fin N → ℕ → Ω → Ξ}

/-- Nonexpansiveness bound `‖Δ_i(s)‖ ≤ (α s / β s) * C * ‖ν i s ω‖` (`arxiv_siam.tex`,
lines 826–839). -/
theorem norm_dzoscoStepResidual_le {s : ℕ} (hs : 1 ≤ s) {ω : Ω} {i : Fin N}
    (hconv : Convex ℝ (Kseq (s + 1))) (hA : A s ∈ doublyStochastic ℝ (Fin N))
    (hθ : ∀ j : Fin N, dzoscoIter Kseq A F α β ν ξ s ω j ∈ Kseq (s + 1)) (hα : 0 ≤ α s)
    (hβ : 0 < β s) (hF : |F i (dzoscoIter Kseq A F α β ν ξ s ω i + β s • ν i s ω) (ξ i s ω)| ≤ C) :
    ‖dzoscoStepResidual Kseq A F α β ν ξ s ω i‖ ≤ (α s / β s) * C * ‖ν i s ω‖ := by
  let avg := ∑ j : Fin N, A s i j • dzoscoIter Kseq A F α β ν ξ s ω j
  let g := singlePointGradEst (F i) (β s) (dzoscoIter Kseq A F α β ν ξ s ω i) (ν i s ω) (ξ i s ω)
  have hlip := (Optimization.lipschitzWith_one_metricProj (Kseq (s + 1))).dist_le_mul
    avg (avg - α s • g)
  rw [Optimization.metricProj_eq_self (hconv.sum_mem (fun _ _ ↦ nonneg_of_mem_doublyStochastic hA)
    (sum_row_of_mem_doublyStochastic hA i) fun j _ ↦ hθ j), NNReal.coe_one, one_mul, dist_eq_norm,
    dist_eq_norm, sub_sub_self, norm_smul, Real.norm_of_nonneg hα] at hlip
  rw [dzoscoStepResidual_apply, dzoscoIter_succ_of_one_le Kseq A F α β ν ξ hs ω i]
  exact hlip.trans ((mul_le_mul_of_nonneg_left (norm_singlePointGradEst_le hβ hF) hα).trans_eq
    (by ring))

/-- General consensus disagreement bound for `dzoscoIter` at `t ≥ 2` from uniform step-residual
bounds `‖Δ_j(s)‖ ≤ B s` (`arxiv_siam.tex`, lines 858–876). -/
theorem norm_dzoscoIter_sub_nodeAvg_le_of_stepResidual_bound (hN : 2 ≤ N) (ha : 0 < a)
    (hA_ds : ∀ s, A s ∈ doublyStochastic ℝ (Fin N)) (hA_diag : ∀ s (i : Fin N), 0 < A s i i)
    (hA_lb : ∀ s (i j : Fin N), 0 < A s i j → a ≤ A s i j)
    (hA_conn : Matrix.IsPeriodicStronglyConnected A τ) {t : ℕ} (ht : 2 ≤ t) {ω : Ω} {B : ℕ → ℝ}
    (hΔ : ∀ s ∈ Finset.Icc 1 (t - 1), ∀ j : Fin N,
      ‖dzoscoStepResidual Kseq A F α β ν ξ s ω j‖ ≤ B s) (i : Fin N) :
    ‖dzoscoIter Kseq A F α β ν ξ t ω i - nodeAvg (dzoscoIter Kseq A F α β ν ξ) t ω‖ ≤
      2 * B (t - 1) + (N : ℝ) * nedicRho N τ a *
        ∑ s ∈ Finset.Icc 1 (t - 2), nedicEta N τ a ^ (t - 1 - s) * B s := by
  let Δ := dzoscoStepResidual Kseq A F α β ν ξ
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨_, _, hρ_pos, hη_pos, _, _⟩ := nedic_constants_bounds hN ha hA_ds hA_diag hA_lb hA_conn
  have hdiff : dzoscoIter Kseq A F α β ν ξ t ω i - nodeAvg (dzoscoIter Kseq A F α β ν ξ) t ω =
      (-Δ (t - 1) ω i + (N : ℝ)⁻¹ • ∑ j : Fin N, Δ (t - 1) ω j) - ∑ s ∈ Finset.Icc 1 (t - 2),
        ∑ j : Fin N, ((Matrix.timeVaryingTransition A (t - 1) (s + 1)) i j - (N : ℝ)⁻¹) •
          Δ s ω j := by
    rw [dzoscoIter_eq_neg_dzoscoStepResidual_sub_sum Kseq A F α β ν ξ ht ω i,
      nodeAvg_dzoscoIter_eq_neg_sub_sum Kseq hA_ds F α β ν ξ ht ω]
    dsimp only [Δ]; simp only [sub_smul, Finset.sum_sub_distrib, neg_smul]; abel
  have ht1_mem : t - 1 ∈ Finset.Icc 1 (t - 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hhead : ‖-Δ (t - 1) ω i + (N : ℝ)⁻¹ • ∑ j : Fin N, Δ (t - 1) ω j‖ ≤ 2 * B (t - 1) := by
    refine (norm_add_le _ _).trans ?_; rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine (add_le_add (hΔ (t - 1) ht1_mem i) (mul_le_mul_of_nonneg_left
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hΔ (t - 1) ht1_mem j))
      (by positivity))).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN_ne]; ring
  have htail : ‖∑ s ∈ Finset.Icc 1 (t - 2), ∑ j : Fin N,
        ((Matrix.timeVaryingTransition A (t - 1) (s + 1)) i j - (N : ℝ)⁻¹) • Δ s ω j‖ ≤
      (N : ℝ) * nedicRho N τ a *
        ∑ s ∈ Finset.Icc 1 (t - 2), nedicEta N τ a ^ (t - 1 - s) * B s := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s hs ↦ (norm_sum_le _ _).trans ?_
    have hs_mem : s ∈ Finset.Icc 1 (t - 1) := by simp only [Finset.mem_Icc] at hs ⊢; omega
    have hs1_le : s + 1 ≤ t - 1 := by simp only [Finset.mem_Icc] at hs; omega
    refine (Finset.sum_le_sum
      (g := fun _ ↦ nedicRho N τ a * nedicEta N τ a ^ (t - 1 - s) * B s) fun j _ ↦ ?_).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
    rw [norm_smul, Real.norm_eq_abs]
    have hnedic := (abs_timeVaryingTransition_sub_inv_le_nedic_succ hN ha hA_ds hA_diag
      hA_lb hA_conn (by omega) hs1_le i j).2
    rw [show t - 1 + 1 - (s + 1) = t - 1 - s by omega] at hnedic
    exact mul_le_mul hnedic (hΔ s hs_mem j) (norm_nonneg _)
      (mul_nonneg hρ_pos.le (pow_nonneg hη_pos.le _))
  rw [hdiff]; exact (norm_sub_le _ _).trans (add_le_add hhead htail)

private lemma sum_Icc_pow_identities {η : ℝ} (m : ℕ) :
    ((1 - η) * ∑ k ∈ Finset.Icc 1 m, η ^ k = η * (1 - η ^ m)) ∧ ((1 - η) *
      ∑ k ∈ Finset.Icc 1 m, (k : ℝ) * η ^ k = (∑ k ∈ Finset.Icc 1 m, η ^ k) - m * η ^ (m + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    refine ⟨by rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), mul_add, ih.1, pow_succ]; ring,
      by rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m),
          Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), mul_add, ih.2]
         push_cast; rw [pow_succ η (m + 1)]; ring⟩

private lemma sum_Icc_pow_le {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η < 1) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, η ^ k ≤ η / (1 - η) := by
  rw [le_div_iff₀' (sub_pos.mpr hη₁), (sum_Icc_pow_identities m).1]; nlinarith [pow_nonneg hη₀ m]

private lemma sum_Icc_mul_pow_le {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η < 1) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, (k : ℝ) * η ^ k ≤ 1 / (1 - η) ^ 2 := by
  have hpos : 0 < 1 - η := sub_pos.mpr hη₁; rw [le_div_iff₀' (sq_pos_of_pos hpos)]
  obtain ⟨h1, h2⟩ := sum_Icc_pow_identities (η := η) m
  nlinarith [pow_nonneg hη₀ m,
    mul_nonneg hpos.le (mul_nonneg (Nat.cast_nonneg m) (pow_nonneg hη₀ (m + 1)))]

private lemma sum_Icc_rev_eq {t : ℕ} (ht : 2 ≤ t) (g : ℕ → ℝ) :
    ∑ s ∈ Finset.Icc 1 (t - 2), g s = ∑ k ∈ Finset.Icc 1 (t - 2), g (t - 1 - k) :=
  Finset.sum_bij (fun s _ ↦ t - 1 - s)
    (fun s hs ↦ by simp only [Finset.mem_Icc] at hs ⊢; omega)
    (fun s₁ hs₁ s₂ hs₂ h ↦ by simp only [Finset.mem_Icc] at hs₁ hs₂; omega)
    (fun k hk ↦ ⟨t - 1 - k, by simp only [Finset.mem_Icc] at hk ⊢; omega,
      by simp only [Finset.mem_Icc] at hk; omega⟩)
    (fun s hs ↦ by rw [show t - 1 - (t - 1 - s) = s by simp only [Finset.mem_Icc] at hs; omega])

private lemma sum_Icc_pow_sub_le {η : ℝ} {t : ℕ} (ht2 : 2 ≤ t) (hη₀ : 0 ≤ η) (hη₁ : η < 1) :
    ∑ s ∈ Finset.Icc 1 (t - 2), η ^ (t - 1 - s) ≤ η / (1 - η) := by
  rw [sum_Icc_rev_eq ht2 _, Finset.sum_congr rfl fun k hk ↦ by
    rw [show t - 1 - (t - 1 - k) = k by simp only [Finset.mem_Icc] at hk; omega]]
  exact sum_Icc_pow_le hη₀ hη₁ (t - 2)

private lemma rpow_neg_eq_div_rpow_mul {u v c : ℝ} (hu : 0 < u) (hv : 0 < v) :
    u ^ (-c) = (v / u) ^ c * v ^ (-c) := by
  rw [Real.div_rpow hv.le hu.le c, Real.rpow_neg hu.le c, Real.rpow_neg hv.le c]
  field_simp [(Real.rpow_pos_of_pos hv c).ne']

private lemma beta_antitone_of_rpow_neg (hβ₀ : 0 < β₀) (hc₂ : 0 ≤ c₂)
    (hβ : ∀ s, 1 ≤ s → β s = β₀ * (s : ℝ) ^ (-c₂)) {s : ℕ} (hs : 1 ≤ s) :
    0 ≤ β (s + 1) ∧ β (s + 1) ≤ β s := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hs1_pos : (0 : ℝ) < (s + 1 : ℕ) := by positivity
  rw [hβ (s + 1) (by omega), hβ s hs, Real.rpow_neg hs1_pos.le, Real.rpow_neg hs_pos.le]
  exact ⟨by positivity, mul_le_mul_of_nonneg_left (inv_anti₀ (Real.rpow_pos_of_pos hs_pos c₂)
    (Real.rpow_le_rpow hs_pos.le (by exact_mod_cast Nat.le_succ s) hc₂)) hβ₀.le⟩

private lemma vanishing_rpow_series_le {η : ℝ} {t : ℕ} (ht2 : 2 ≤ t) (hη₀ : 0 ≤ η)
    (hη₁ : η < 1) (hc₃₀ : 0 ≤ c₃) (hc₃₁ : c₃ ≤ 1) :
    2 * ((t - 1 : ℕ) : ℝ) ^ (-c₃) ≤ (2 : ℝ) ^ (1 + c₃) * (t : ℝ) ^ (-c₃) ∧
      ∑ s ∈ Finset.Icc 1 (t - 2), η ^ (t - 1 - s) * (s : ℝ) ^ (-c₃) ≤
        ((1 + c₃) / (1 - η) + c₃ / (1 - η) ^ 2) * (t : ℝ) ^ (-c₃) := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have ht_rpow_nn : 0 ≤ (t : ℝ) ^ (-c₃) := Real.rpow_nonneg ht_pos.le _
  have hhead : 2 * ((t - 1 : ℕ) : ℝ) ^ (-c₃) ≤ (2 : ℝ) ^ (1 + c₃) * (t : ℝ) ^ (-c₃) := by
    have ht1_pos : (0 : ℝ) < (t - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hdiv2 : (t : ℝ) / ((t - 1 : ℕ) : ℝ) ≤ 2 := by
      rw [div_le_iff₀ ht1_pos, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
      linarith [show (2 : ℝ) ≤ t by exact_mod_cast ht2]
    have hrpow2 := Real.rpow_le_rpow (by positivity) hdiv2 hc₃₀
    rw [rpow_neg_eq_div_rpow_mul ht1_pos ht_pos, Real.rpow_add two_pos 1 c₃, Real.rpow_one,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) ht_rpow_nn
  refine ⟨hhead, ?_⟩
  have hterm : ∀ s ∈ Finset.Icc 1 (t - 2), η ^ (t - 1 - s) * (s : ℝ) ^ (-c₃) ≤
      (η ^ (t - 1 - s) * (1 + c₃ * ((t : ℝ) - (s : ℝ)))) * (t : ℝ) ^ (-c₃) := fun s hs ↦ by
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hst : (s : ℝ) ≤ t := by
      exact_mod_cast (show s ≤ t by simp only [Finset.mem_Icc] at hs; omega)
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
    have hx_nn : 0 ≤ ((t : ℝ) - (s : ℝ)) / (s : ℝ) := div_nonneg (sub_nonneg.mpr hst) hs_pos.le
    have hbern : ((t : ℝ) / (s : ℝ)) ^ c₃ ≤ 1 + c₃ * ((t : ℝ) - (s : ℝ)) := by
      rw [show (t : ℝ) / (s : ℝ) = 1 + ((t : ℝ) - (s : ℝ)) / (s : ℝ) by
        field_simp [hs_pos.ne']; ring]
      exact (rpow_one_add_le_one_add_mul_self (by linarith) hc₃₀ hc₃₁).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (div_le_self (sub_nonneg.mpr hst) (by exact_mod_cast hs1)) hc₃₀))
    rw [rpow_neg_eq_div_rpow_mul hs_pos ht_pos, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbern (pow_nonneg hη₀ _)) ht_rpow_nn
  have hcongr : ∑ k ∈ Finset.Icc 1 (t - 2),
        η ^ (t - 1 - (t - 1 - k)) * (1 + c₃ * ((t : ℝ) - ((t - 1 - k : ℕ) : ℝ))) =
      ∑ k ∈ Finset.Icc 1 (t - 2), ((1 + c₃) * η ^ k + c₃ * ((k : ℝ) * η ^ k)) :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hk_mem := Finset.mem_Icc.mp hk
      have hcast : ((t - 1 - k : ℕ) : ℝ) + (k : ℝ) + 1 = (t : ℝ) := by
        exact_mod_cast (show (t - 1 - k) + k + 1 = t by omega)
      rw [show t - 1 - (t - 1 - k) = k by omega,
        show (t : ℝ) - ((t - 1 - k : ℕ) : ℝ) = (k : ℝ) + 1 by linarith]; ring
  have hseries : ∑ s ∈ Finset.Icc 1 (t - 2), η ^ (t - 1 - s) * (1 + c₃ * ((t : ℝ) - (s : ℝ))) ≤
      (1 + c₃) / (1 - η) + c₃ / (1 - η) ^ 2 := by
    rw [sum_Icc_rev_eq ht2 _, hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left ((sum_Icc_pow_le hη₀ hη₁ (t - 2)).trans
      (div_le_div_of_nonneg_right hη₁.le (sub_pos.mpr hη₁).le)) (by linarith))
      (mul_le_mul_of_nonneg_left (sum_Icc_mul_pow_le hη₀ hη₁ (t - 2)) hc₃₀)).trans_eq (by ring)
  exact ((Finset.sum_le_sum hterm).trans_eq (Finset.sum_mul _ _ _).symm).trans
    (mul_le_mul_of_nonneg_right hseries ht_rpow_nn)

/-- Consensus disagreement bound `‖θ_i(t) - θ̄(t)‖ ≤ disagreementBoundVanishing ... t` for
`dzoscoBoxIter` under vanishing step-sizes (`0 ≤ c₂`, `c₃ = c₁ - c₂ ∈ [0, 1]`), assuming query
feasibility and `‖ν_{j,s}‖ ≤ √M * V` (`arxiv_siam.tex`, lines 452–462, 870–892). -/
theorem norm_dzoscoBoxIter_sub_nodeAvg_le_vanishing_of_query_mem
    (hN : 2 ≤ N) (ha : 0 < a) (hA_ds : ∀ s, A s ∈ doublyStochastic ℝ (Fin N))
    (hA_diag : ∀ s (i : Fin N), 0 < A s i i) (hA_lb : ∀ s (i j : Fin N), 0 < A s i j → a ≤ A s i j)
    (hA_conn : Matrix.IsPeriodicStronglyConnected A τ) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) (hV : 0 ≤ V) (hC : 0 ≤ C)
    (h0 : (0 : EuclideanSpace ℝ (Fin M)) ∈ erodedSet K V (β 1))
    (hF_bdd : ∀ (j : Fin N), ∀ x ∈ K, ∀ z, |F j x z| ≤ C) (hα₀ : 0 ≤ α₀) (hβ₀ : 0 < β₀)
    (hc₂ : 0 ≤ c₂) (hc₃_eq : c₃ = c₁ - c₂) (hc₃₀ : 0 ≤ c₃) (hc₃₁ : c₃ ≤ 1)
    (hα : ∀ s, 1 ≤ s → α s = α₀ * (s : ℝ) ^ (-c₁)) (hβ : ∀ s, 1 ≤ s → β s = β₀ * (s : ℝ) ^ (-c₂))
    {t : ℕ} (ht : 1 ≤ t) {ω : Ω} (hquery : ∀ j : Fin N, ∀ s ∈ Finset.Icc 1 (t - 1),
      dzoscoBoxIter K V A F α β ν ξ s ω j + β s • ν j s ω ∈ K)
    (hν_norm : ∀ j : Fin N, ∀ s ∈ Finset.Icc 1 (t - 1), ‖ν j s ω‖ ≤ Real.sqrt M * V) (i : Fin N) :
    ‖dzoscoBoxIter K V A F α β ν ξ t ω i - nodeAvg (dzoscoBoxIter K V A F α β ν ξ) t ω‖ ≤
      disagreementBoundVanishing N τ M a c₃ V C α β t := by
  obtain ⟨_, _, hρ_pos, hη_pos, hη_lt, _⟩ :=
    nedic_constants_bounds hN ha hA_ds hA_diag hA_lb hA_conn
  have hα_nn : ∀ s, 1 ≤ s → 0 ≤ α s := fun s hs ↦ by
    rw [hα s hs]; exact mul_nonneg hα₀ (Real.rpow_nonneg (Nat.cast_nonneg s) _)
  have hβ_pos : ∀ s, 1 ≤ s → 0 < β s := fun s hs ↦ by
    rw [hβ s hs]; exact mul_pos hβ₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
  let γ₀ := Real.sqrt M * V * C * (α₀ / β₀); have hγ₀_nn : 0 ≤ γ₀ := by positivity
  have hB_eq : ∀ s, 1 ≤ s → Real.sqrt M * V * C * (α s / β s) = γ₀ * (s : ℝ) ^ (-c₃) := by
    intro s hs; have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
    rw [hα s hs, hβ s hs, mul_div_mul_comm, ← Real.rpow_sub hs_pos,
      show -c₁ - -c₂ = -c₃ by linarith [hc₃_eq]]; dsimp only [γ₀]; ring
  rcases eq_or_lt_of_le ht with rfl | ht2
  · rw [dzoscoBoxIter_def, dzoscoIter_sub_nodeAvg_eq_zero_of_le_one _ _ _ _ _ _ _ le_rfl,
      norm_zero, disagreementBoundVanishing_apply]
    have hαβ1 : 0 ≤ α 1 / β 1 := div_nonneg (hα_nn 1 le_rfl) (hβ_pos 1 le_rfl).le; positivity
  · have hβ_anti : ∀ s, 1 ≤ s → 0 ≤ β (s + 1) ∧ β (s + 1) ≤ β s :=
      fun _ hs ↦ beta_antitone_of_rpow_neg hβ₀ hc₂ hβ hs
    let B : ℕ → ℝ := fun s ↦ γ₀ * (s : ℝ) ^ (-c₃)
    have hΔ_bdd : ∀ s ∈ Finset.Icc 1 (t - 1), ∀ j : Fin N,
        ‖dzoscoStepResidual (fun r ↦ erodedSet K V (β r)) A F α β ν ξ s ω j‖ ≤ B s := by
      intro s hs j; have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      have hθ_mem : ∀ u : Fin N, dzoscoIter (fun r ↦ erodedSet K V (β r)) A F α β ν ξ s ω u ∈
          erodedSet K V (β (s + 1)) := fun u ↦ by
        have hm := (dzoscoBoxIter_mem_and_query_mem hK_closed hK_conv h0 hβ_anti
          A F α ν ξ hs1 ω u).1
        rw [dzoscoBoxIter_def] at hm
        exact erodedSet_antitone_beta (hβ_anti s hs1).1 (hβ_anti s hs1).2 hm
      have hF_s : |F j (dzoscoIter (fun r ↦ erodedSet K V (β r)) A F α β ν ξ s ω j +
          β s • ν j s ω) (ξ j s ω)| ≤ C := by
        have hq := hquery j s hs; rw [dzoscoBoxIter_def] at hq; exact hF_bdd j _ hq _
      have hres := norm_dzoscoStepResidual_le hs1 (convex_erodedSet hK_conv V (β (s + 1)))
        (hA_ds s) hθ_mem (hα_nn s hs1) (hβ_pos s hs1) hF_s
      have hαβ_nn : 0 ≤ (α s / β s) * C :=
        mul_nonneg (div_nonneg (hα_nn s hs1) (hβ_pos s hs1).le) hC
      exact (hres.trans (mul_le_mul_of_nonneg_left (hν_norm j s hs) hαβ_nn)).trans_eq
        (by dsimp only [B]; rw [← hB_eq s hs1]; ring)
    have hgen := norm_dzoscoIter_sub_nodeAvg_le_of_stepResidual_bound hN ha hA_ds hA_diag
      hA_lb hA_conn ht2 hΔ_bdd i
    obtain ⟨hhead, htail⟩ :=
      vanishing_rpow_series_le (c₃ := c₃) (t := t) ht2 hη_pos.le hη_lt hc₃₀ hc₃₁
    have hhead' := mul_le_mul_of_nonneg_left hhead hγ₀_nn
    have htail' := mul_le_mul_of_nonneg_left htail
      (show 0 ≤ (N : ℝ) * nedicRho N τ a * γ₀ by positivity)
    have hsum_eq : ∑ s ∈ Finset.Icc 1 (t - 2), nedicEta N τ a ^ (t - 1 - s) * B s =
        γ₀ * ∑ s ∈ Finset.Icc 1 (t - 2), nedicEta N τ a ^ (t - 1 - s) * (s : ℝ) ^ (-c₃) := by
      simp_rw [B, mul_left_comm _ γ₀, ← Finset.mul_sum]
    let K_net := (2 : ℝ) ^ (1 + c₃) + (N : ℝ) * nedicRho N τ a *
      ((1 + c₃) / (1 - nedicEta N τ a) + c₃ / (1 - nedicEta N τ a) ^ 2)
    have hrhs : disagreementBoundVanishing N τ M a c₃ V C α β t =
        K_net * (γ₀ * (t : ℝ) ^ (-c₃)) := by
      rw [disagreementBoundVanishing_apply]; dsimp only [K_net]
      rw [show K_net * Real.sqrt M * V * C * (α t / β t) =
        K_net * (Real.sqrt M * V * C * (α t / β t)) by ring, hB_eq t ht]
    rw [dzoscoBoxIter_def, hrhs]; refine hgen.trans ?_
    rw [hsum_eq, ← mul_assoc ((N : ℝ) * nedicRho N τ a) γ₀]; dsimp only [B, K_net]; linarith

/-- Consensus disagreement bound `‖θ_i(t) - θ̄(t)‖ ≤ disagreementBoundVanishing ... t` for
`dzoscoBoxIter` under vanishing step-sizes and box-valued perturbations
`ν j s ω ∈ perturbationBox M V` (`arxiv_siam.tex`, lines 324, 452–462). -/
theorem norm_dzoscoBoxIter_sub_nodeAvg_le_vanishing
    (hN : 2 ≤ N) (ha : 0 < a) (hA_ds : ∀ s, A s ∈ doublyStochastic ℝ (Fin N))
    (hA_diag : ∀ s (i : Fin N), 0 < A s i i) (hA_lb : ∀ s (i j : Fin N), 0 < A s i j → a ≤ A s i j)
    (hA_conn : Matrix.IsPeriodicStronglyConnected A τ) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) (hV : 0 ≤ V) (hC : 0 ≤ C)
    (h0 : (0 : EuclideanSpace ℝ (Fin M)) ∈ erodedSet K V (β 1))
    (hF_bdd : ∀ (j : Fin N), ∀ x ∈ K, ∀ z, |F j x z| ≤ C) (hα₀ : 0 ≤ α₀) (hβ₀ : 0 < β₀)
    (hc₂ : 0 ≤ c₂) (hc₃_eq : c₃ = c₁ - c₂) (hc₃₀ : 0 ≤ c₃) (hc₃₁ : c₃ ≤ 1)
    (hα : ∀ s, 1 ≤ s → α s = α₀ * (s : ℝ) ^ (-c₁)) (hβ : ∀ s, 1 ≤ s → β s = β₀ * (s : ℝ) ^ (-c₂))
    {t : ℕ} (ht : 1 ≤ t) {ω : Ω}
    (hν : ∀ j : Fin N, ∀ s ∈ Finset.Icc 1 (t - 1), ν j s ω ∈ perturbationBox M V) (i : Fin N) :
    ‖dzoscoBoxIter K V A F α β ν ξ t ω i - nodeAvg (dzoscoBoxIter K V A F α β ν ξ) t ω‖ ≤
      disagreementBoundVanishing N τ M a c₃ V C α β t :=
  norm_dzoscoBoxIter_sub_nodeAvg_le_vanishing_of_query_mem hN ha hA_ds hA_diag hA_lb
    hA_conn hK_closed hK_conv hV hC h0 hF_bdd hα₀ hβ₀ hc₂ hc₃_eq hc₃₀ hc₃₁ hα hβ ht
    (fun j s hs ↦ (dzoscoBoxIter_mem_and_query_mem hK_closed hK_conv h0
      (fun _ hr ↦ beta_antitone_of_rpow_neg hβ₀ hc₂ hβ hr)
      A F α ν ξ (Finset.mem_Icc.mp hs).1 ω j).2 (hν j s hs))
    (fun j s hs ↦ norm_le_sqrt_mul_of_mem_perturbationBox hV (hν j s hs)) i

/-- Consensus disagreement bound `‖θ_i(t) - θ̄(t)‖ ≤ disagreementBoundConst N τ a C α₀ β₀` for
`dzoscoBallIter` under constant step-sizes `α₀, β₀` and unit-sphere perturbations `‖ν_{j,s}‖ = 1`
(`arxiv_siam.tex`, lines 463–468, 894–901). -/
theorem norm_dzoscoBallIter_sub_nodeAvg_le_const
    (hN : 2 ≤ N) (ha : 0 < a) (hA_ds : ∀ s, A s ∈ doublyStochastic ℝ (Fin N))
    (hA_diag : ∀ s (i : Fin N), 0 < A s i i) (hA_lb : ∀ s (i j : Fin N), 0 < A s i j → a ≤ A s i j)
    (hA_conn : Matrix.IsPeriodicStronglyConnected A τ) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) (hC : 0 ≤ C) (hα₀ : 0 ≤ α₀) (hβ₀ : 0 < β₀)
    (h0 : (0 : EuclideanSpace ℝ (Fin M)) ∈ ballErodedSet K β₀)
    (hF_bdd : ∀ (j : Fin N), ∀ x ∈ K, ∀ z, |F j x z| ≤ C) {t : ℕ} (ht : 1 ≤ t) {ω : Ω}
    (hν : ∀ j : Fin N, ∀ s ∈ Finset.Icc 1 (t - 1), ‖ν j s ω‖ = 1) (i : Fin N) :
    ‖dzoscoBallIter K A F α₀ β₀ ν ξ t ω i - nodeAvg (dzoscoBallIter K A F α₀ β₀ ν ξ) t ω‖ ≤
      disagreementBoundConst N τ a C α₀ β₀ := by
  obtain ⟨_, _, hρ_pos, hη_pos, hη_lt, _⟩ :=
    nedic_constants_bounds hN ha hA_ds hA_diag hA_lb hA_conn
  rcases eq_or_lt_of_le ht with rfl | ht2
  · rw [dzoscoBallIter_def, dzoscoIter_sub_nodeAvg_eq_zero_of_le_one _ _ _ _ _ _ _ le_rfl,
      norm_zero, disagreementBoundConst_def]; positivity
  · let B₀ : ℝ := C * (α₀ / β₀); have hB₀_nn : 0 ≤ B₀ := mul_nonneg hC (div_nonneg hα₀ hβ₀.le)
    have hΔ_bdd : ∀ s ∈ Finset.Icc 1 (t - 1), ∀ j : Fin N,
        ‖dzoscoStepResidual (fun _ ↦ ballErodedSet K β₀) A F (fun _ ↦ α₀) (fun _ ↦ β₀)
          ν ξ s ω j‖ ≤ B₀ := fun s hs j ↦ by
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      have hθ_mem : ∀ u : Fin N, dzoscoIter (fun _ ↦ ballErodedSet K β₀) A F
          (fun _ ↦ α₀) (fun _ ↦ β₀) ν ξ s ω u ∈ ballErodedSet K β₀ := fun u ↦ by
        have hm := (dzoscoBallIter_mem_and_query_mem hK_closed hK_conv h0 A F α₀ ν ξ hs1 ω u).1
        rwa [dzoscoBallIter_def] at hm
      have hF_s : |F j (dzoscoIter (fun _ ↦ ballErodedSet K β₀) A F
          (fun _ ↦ α₀) (fun _ ↦ β₀) ν ξ s ω j + β₀ • ν j s ω) (ξ j s ω)| ≤ C := by
        have hq := (dzoscoBallIter_mem_and_query_mem hK_closed hK_conv h0 A F α₀ ν ξ hs1 ω j).2
          (hν j s hs)
        rw [dzoscoBallIter_def] at hq; exact hF_bdd j _ hq _
      exact (norm_dzoscoStepResidual_le hs1 (convex_ballErodedSet hK_conv β₀)
        (hA_ds s) hθ_mem hα₀ hβ₀ hF_s).trans_eq (by dsimp only [B₀]; rw [hν j s hs]; ring)
    have hgen := norm_dzoscoIter_sub_nodeAvg_le_of_stepResidual_bound (B := fun _ ↦ B₀)
      hN ha hA_ds hA_diag hA_lb hA_conn ht2 hΔ_bdd i
    have hmul_tail : (N : ℝ) * nedicRho N τ a *
        (∑ s ∈ Finset.Icc 1 (t - 2), nedicEta N τ a ^ (t - 1 - s) * B₀) ≤
        (N : ℝ) * nedicRho N τ a * ((nedicEta N τ a / (1 - nedicEta N τ a)) * B₀) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (sum_Icc_pow_sub_le ht2 hη_pos.le hη_lt) hB₀_nn) (by positivity)
    rw [dzoscoBallIter_def, disagreementBoundConst_def]
    refine hgen.trans ?_; dsimp only [B₀] at hmul_tail ⊢; linarith

end ConsensusDisagreement

end Papers.arxiv_2105_12597
