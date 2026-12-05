module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Liang, Youlong Wu, "Improved
   Communication Efficiency for Distributed Mean Estimation with Side Information",
   arXiv:2102.02525 (v1), https://arxiv.org/abs/2102.02525. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2102_02525.ChainProtocol

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Appendix A Error Analysis for the Unsubsampled Chain Quantizer (`chainMR`)

Sound Appendix A analysis of the unsubsampled rotated modulo chain quantizer (`chainMR`) from
Liang and Wu (`arXiv:2102.02525v1`, Appendix A): bad Rademacher-sign events, union tail bound
(`\eqref{seq1}`), Lemma 5, unbiasedness on the good event, and base/step
MSE and squared-bias recursions (`\eqref{a1}`, `\eqref{b1}`).
-/

public section

namespace Papers.arxiv_2102_02525

open MeasureTheory ProbabilityTheory Real Finset
open scoped BigOperators

/-! ### Appendix A Bad Events, Union Tail Bound, and Lemma 5 for `chainMR` -/

/-- Bad Rademacher-sign event $\bigcup_{s \in [t]} \mathcal{A}_s^c(j)$ along a reversed chain
list `[i_t, ..., i_1]` at rotated coordinate `j`. -/
def revChainBadEvent {n d' : ℕ} (W : Matrix (Fin d') (Fin d') ℝ)
    (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    (x y : Fin n → EuclideanSpace ℝ (Fin d')) (j : Fin d') :
    List (Fin n) → Set (Fin d' → ℝ)
  | [] => ∅
  | [i₁] => {s | Δs' i₁ < |hadamardRotate W s (x i₁ - y i₁) j|}
  | i_t :: i_prev :: rest =>
      revChainBadEvent W Δs' Δc' x y j (i_prev :: rest) ∪
        {s | Δc' i_prev i_t < |hadamardRotate W s (x i_t - x i_prev) j|}

@[simp] theorem revChainBadEvent_nil {n d' : ℕ} (W : Matrix (Fin d') (Fin d') ℝ)
    (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    (x y : Fin n → EuclideanSpace ℝ (Fin d')) (j : Fin d') :
    revChainBadEvent W Δs' Δc' x y j [] = ∅ := by rfl

@[simp] theorem revChainBadEvent_singleton {n d' : ℕ} (W : Matrix (Fin d') (Fin d') ℝ)
    (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    (x y : Fin n → EuclideanSpace ℝ (Fin d')) (j : Fin d') (i₁ : Fin n) :
    revChainBadEvent W Δs' Δc' x y j [i₁] =
      {s | Δs' i₁ < |hadamardRotate W s (x i₁ - y i₁) j|} := by rfl

@[simp] theorem revChainBadEvent_cons_cons {n d' : ℕ} (W : Matrix (Fin d') (Fin d') ℝ)
    (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    (x y : Fin n → EuclideanSpace ℝ (Fin d')) (j : Fin d')
    (i_t i_prev : Fin n) (rest : List (Fin n)) :
    revChainBadEvent W Δs' Δc' x y j (i_t :: i_prev :: rest) =
      revChainBadEvent W Δs' Δc' x y j (i_prev :: rest) ∪
        {s | Δc' i_prev i_t < |hadamardRotate W s (x i_t - x i_prev) j|} := by rfl

private theorem measurable_hadamardRotate_coord_comp {α : Type*} [MeasurableSpace α]
    {d' : ℕ} (W : Matrix (Fin d') (Fin d') ℝ) {rSign : α → Fin d' → ℝ}
    {v : α → EuclideanSpace ℝ (Fin d')} (hr : Measurable rSign) (hv : Measurable v)
    (j : Fin d') : Measurable (fun a ↦ hadamardRotate W (rSign a) (v a) j) := by
  rw [show (fun a ↦ hadamardRotate W (rSign a) (v a) j) =
      fun a ↦ (Real.sqrt d')⁻¹ * ∑ k : Fin d', W j k * (rSign a k * (v a) k) from
    funext fun a ↦ hadamardRotate_apply W (rSign a) (v a) j]
  exact measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ measurable_const.mul
    (((measurable_pi_apply k).comp hr).mul
      ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d') →L[ℝ] ℝ).measurable.comp hv)))

private theorem measurableSet_revChainBadEvent {n d' : ℕ} (W : Matrix (Fin d') (Fin d') ℝ)
    (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    (x y : Fin n → EuclideanSpace ℝ (Fin d')) (j : Fin d') :
    ∀ revNodes : List (Fin n), MeasurableSet (revChainBadEvent W Δs' Δc' x y j revNodes)
  | [] => MeasurableSet.empty
  | [_] => measurableSet_lt measurable_const (continuous_abs.measurable.comp
      (measurable_hadamardRotate_coord_comp W measurable_id measurable_const j))
  | _ :: i_prev :: rest =>
      (measurableSet_revChainBadEvent W Δs' Δc' x y j (i_prev :: rest)).union
        (measurableSet_lt measurable_const (continuous_abs.measurable.comp
          (measurable_hadamardRotate_coord_comp W measurable_id measurable_const j)))

private theorem chainMRRev_tail_edge_le {n d' : ℕ} (hn : 1 ≤ n) (hd' : 1 ≤ d')
    {W : Matrix (Fin d') (Fin d') ℝ} (hW : W.IsHadamard)
    {z : EuclideanSpace ℝ (Fin d')} {Δ : ℝ} (hΔ : 0 ≤ Δ) (hz : ‖z‖ ≤ Δ) (j : Fin d') :
    let Δ' := chainEdgeParam n d' Δ
    (rademacherSignMeasure d').real {s | Δ' < |hadamardRotate W s z j|} ≤
        2 * (n : ℝ) ^ (-(3 : ℝ) / 2) ∧
      ∫ s, (hadamardRotate W s z j) ^ 2 *
          (if Δ' < |hadamardRotate W s z j| then (1 : ℝ) else 0) ∂rademacherSignMeasure d' ≤
        2 * (2 * (Δ ^ 2 / (d' : ℝ)) + Δ' ^ 2) * (n : ℝ) ^ (-(3 : ℝ) / 2) := by
  intro Δ'
  have hn_pos : (0 : ℝ) < n := by positivity
  have hd'_pos : (0 : ℝ) < d' := by positivity
  have hΔ'_nonneg : 0 ≤ Δ' := chainEdgeParam_nonneg n d' Δ
  rcases hΔ.eq_or_lt with rfl | hΔ_pos
  · obtain rfl : z = 0 := norm_eq_zero.mp (le_antisymm hz (norm_nonneg _))
    simp only [Δ', chainEdgeParam_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, mul_zero, zero_mul, Real.sqrt_zero, hadamardRotate_zero, PiLp.zero_apply,
      abs_zero, lt_self_iff_false, Set.ofPred_false, measureReal_empty, ↓reduceIte,
      integral_zero]
    exact ⟨by positivity, by positivity⟩
  · have hΔ'sq : Δ' ^ 2 = 6 * (Δ ^ 2 / (d' : ℝ)) * Real.log (Real.sqrt n) :=
      chainEdgeParam_sq hn d' Δ
    have hexp_eq : Real.exp (-Δ' ^ 2 * (d' : ℝ) / (2 * Δ ^ 2)) = (n : ℝ) ^ (-(3 : ℝ) / 2) := by
      rw [hΔ'sq, Real.log_sqrt hn_pos.le,
        show -(6 * (Δ ^ 2 / (d' : ℝ)) * (Real.log (n : ℝ) / 2)) * (d' : ℝ) / (2 * Δ ^ 2) =
          Real.log (n : ℝ) * (-(3 : ℝ) / 2) by field_simp [hΔ_pos.ne', hd'_pos.ne']; ring,
        ← Real.rpow_def_of_pos hn_pos]
    refine ⟨hexp_eq ▸ (measureReal_mono (s₁ := {s | Δ' < |hadamardRotate W s z j|})
        (s₂ := {s | Δ' ≤ |hadamardRotate W s z j|}) (fun _ (hs : Δ' < _) ↦ le_of_lt hs)
        (measure_ne_top _ _)).trans (hadamardRotate_coord_tail hW hz hΔ'_nonneg hΔ_pos j), ?_⟩
    by_cases h0 : ‖z‖ = 0
    · simp only [norm_eq_zero.mp h0, hadamardRotate_zero, PiLp.zero_apply,
        zero_pow two_ne_zero, zero_mul, integral_zero]; positivity
    · have hnorm_pos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hσ_le : ‖z‖ ^ 2 / (d' : ℝ) ≤ Δ ^ 2 / (d' : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hnorm_pos.le hz 2) hd'_pos.le
      have hexp_le : Real.exp (-Δ' ^ 2 / (2 * (‖z‖ ^ 2 / (d' : ℝ)))) ≤
          (n : ℝ) ^ (-(3 : ℝ) / 2) :=
        hexp_eq ▸ Real.exp_le_exp.mpr (by
          rw [show -Δ' ^ 2 * (d' : ℝ) / (2 * Δ ^ 2) = -Δ' ^ 2 / (2 * (Δ ^ 2 / (d' : ℝ))) by
            field_simp, neg_div, neg_div, neg_le_neg_iff]
          gcongr)
      have hsg := integral_sq_indicator_gt_subgaussian
        (hasSubgaussianMGF_hadamardRotate_coord hW z j) hΔ'_nonneg
      change ∫ s, (hadamardRotate W s z j) ^ 2 *
          (if Δ' < |hadamardRotate W s z j| then (1 : ℝ) else 0) ∂rademacherSignMeasure d' ≤
        2 * (2 * (‖z‖ ^ 2 / (d' : ℝ)) + Δ' ^ 2) *
          Real.exp (-Δ' ^ 2 / (2 * (‖z‖ ^ 2 / (d' : ℝ)))) at hsg
      exact hsg.trans (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
        hexp_le (Real.exp_pos _).le (by positivity))

/-- Appendix A union tail bound (`\eqref{seq1}`): the bad-event probability at coordinate `j`
along `revNodes` is at most `2 * revNodes.length * n ^ (-3 / 2)`. -/
theorem chain_union_tail_bound {n d' : ℕ} (hn : 1 ≤ n) {W : Matrix (Fin d') (Fin d') ℝ}
    (hW : W.IsHadamard) {x y : Fin n → EuclideanSpace ℝ (Fin d')}
    {Δs : Fin n → ℝ} {Δc : Fin n → Fin n → ℝ} (hxy : ValidDistances x y Δs Δc)
    (j : Fin d') :
    ∀ revNodes : List (Fin n),
      (rademacherSignMeasure d').real (revChainBadEvent W (fun a ↦ chainSideParam n d' (Δs a))
        (fun a b ↦ chainEdgeParam n d' (Δc a b)) x y j revNodes) ≤
        2 * (revNodes.length : ℝ) * (n : ℝ) ^ (-(3 : ℝ) / 2)
  | [] => by simp
  | [i₁] => by
      simpa [chainSideParam_def, chainEdgeParam_def] using
        (chainMRRev_tail_edge_le hn j.pos hW (hxy.nonneg_side i₁) (hxy.side_le i₁) j).1
  | i_t :: i_prev :: rest => by
      have ih := chain_union_tail_bound hn hW hxy j (i_prev :: rest)
      have ht := (chainMRRev_tail_edge_le hn j.pos hW (hxy.nonneg_pair i_prev i_t)
        (by rw [norm_sub_rev]; exact hxy.pair_le i_prev i_t) j).1
      rw [revChainBadEvent_cons_cons]
      have hu := measureReal_union_le (μ := rademacherSignMeasure d')
        (revChainBadEvent W (fun a ↦ chainSideParam n d' (Δs a))
          (fun a b ↦ chainEdgeParam n d' (Δc a b)) x y j (i_prev :: rest))
        {s | chainEdgeParam n d' (Δc i_prev i_t) < |hadamardRotate W s (x i_t - x i_prev) j|}
      have hlen : ((i_t :: i_prev :: rest).length : ℝ) = ((i_prev :: rest).length : ℝ) + 1 := by
        simp [Nat.cast_add]
      rw [hlen]; linarith

private theorem moduloQuantize_chain_step {k d' : ℕ} [NeZero k] (hk : 4 ≤ k)
    {W : Matrix (Fin d') (Fin d') ℝ} (hW : W.IsHadamard)
    {rSign : Fin d' → ℝ} (hs : ∀ m, rSign m = 1 ∨ rSign m = -1)
    {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) (j : Fin d') {w : ℝ} (hw : 0 ≤ w)
    (xcur prev : EuclideanSpace ℝ (Fin d'))
    (hlink : |hadamardRotate W rSign xcur j - hadamardRotate W rSign prev j| ≤ w) :
    let ε := chainEpsParam k w
    let cur := rotatedModuloVec k ε W rSign u xcur prev
    |hadamardRotate W rSign xcur j - hadamardRotate W rSign cur j| ≤ ε ∧
    hadamardRotate W rSign cur j =
      moduloQuantize k ε (hadamardRotate W rSign xcur j) (hadamardRotate W rSign xcur j) u ∧
    (0 < ε → hadamardRotate W rSign cur j =
      (moduloGridInt ε (hadamardRotate W rSign xcur j) u : ℝ) * ε) := by
  intro ε cur
  have hε : 0 ≤ ε := chainEpsParam_nonneg (by omega) hw
  have hkcond : 2 * (ε + w) ≤ (k : ℝ) * ε := (two_mul_add_chainEpsParam_eq (by omega) w).le
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkself : 2 * (ε + 0) ≤ (k : ℝ) * ε := by nlinarith
  have hcur_eq : hadamardRotate W rSign cur j =
      moduloQuantize k ε (hadamardRotate W rSign prev j) (hadamardRotate W rSign xcur j) u :=
    hadamardRotate_rotatedModuloVec k ε hW hs u xcur prev j
  have hcur_bd : |hadamardRotate W rSign xcur j - hadamardRotate W rSign cur j| ≤ ε := by
    rw [hcur_eq, abs_sub_comm]; exact abs_moduloQuantize_sub_le hε hkcond hlink hu
  have hgrid_gen : hadamardRotate W rSign cur j =
      moduloQuantize k ε (hadamardRotate W rSign xcur j) (hadamardRotate W rSign xcur j) u := by
    rw [hcur_eq]
    rcases hε.eq_or_lt with h0 | hpos
    · rw [← h0, moduloQuantize_of_nonpos le_rfl, moduloQuantize_of_nonpos le_rfl]
      have hw0 : w = 0 := by
        symm at h0; dsimp only [ε] at h0; rw [chainEpsParam_def, div_eq_zero_iff] at h0
        rcases h0 with h | h <;> linarith
      rw [hw0] at hlink; exact (sub_eq_zero.mp (abs_nonpos_iff.mp hlink)).symm
    · rw [moduloQuantize_eq_grid hpos hkcond hlink hu,
        moduloQuantize_eq_grid hpos hkself (by simp) hu]
  exact ⟨hcur_bd, hgrid_gen, fun hpos ↦ hgrid_gen ▸ moduloQuantize_eq_grid hpos hkself (by simp) hu⟩

/-- Lemma 5, `\eqref{estiA}`, and the $y$-independent lattice grid identity
for `chainMRRev` on the good event `rSign ∉ revChainBadEvent ...` and `u ∈ [0, 1)`. -/
theorem chainMR_lemma5_bound {n d' k : ℕ} [NeZero k] (hk : 4 ≤ k)
    {W : Matrix (Fin d') (Fin d') ℝ} (hW : W.IsHadamard)
    {Δs' : Fin n → ℝ} {Δc' : Fin n → Fin n → ℝ}
    (hΔs' : ∀ i, 0 ≤ Δs' i) (hΔc' : ∀ a b, 0 ≤ Δc' a b)
    (x y : Fin n → EuclideanSpace ℝ (Fin d')) {rSign : Fin d' → ℝ}
    (hs : ∀ m, rSign m = 1 ∨ rSign m = -1) {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1)
    (j : Fin d') :
    ∀ (revNodes : List (Fin n)) (hrev : revNodes ≠ []),
      rSign ∉ revChainBadEvent W Δs' Δc' x y j revNodes →
      let i_t := revNodes.head hrev
      let prev := match revNodes with
        | [] => 0
        | [i₁] => y i₁
        | _ :: i_prev :: rest => chainMRRev k W Δs' Δc' x y rSign u (i_prev :: rest)
      let w := revChainWeight Δs' Δc' revNodes
      let ε := chainEpsParam k w
      let cur := chainMRRev k W Δs' Δc' x y rSign u revNodes
      |hadamardRotate W rSign (x i_t) j - hadamardRotate W rSign prev j| ≤ w ∧
      |hadamardRotate W rSign (x i_t) j - hadamardRotate W rSign cur j| ≤ ε ∧
      hadamardRotate W rSign cur j =
        moduloQuantize k ε (hadamardRotate W rSign (x i_t) j)
          (hadamardRotate W rSign (x i_t) j) u ∧
      (0 < ε → hadamardRotate W rSign cur j =
        (moduloGridInt ε (hadamardRotate W rSign (x i_t) j) u : ℝ) * ε)
  | [], hrev, _ => False.elim (hrev rfl)
  | [i₁], _, hgood => by
      have hlink : |hadamardRotate W rSign (x i₁) j - hadamardRotate W rSign (y i₁) j| ≤
          Δs' i₁ := by
        rw [← PiLp.sub_apply, ← hadamardRotate_sub]; exact not_lt.mp hgood
      simpa only [List.head_cons, revChainWeight_singleton, chainMRRev_singleton] using
        ⟨hlink, moduloQuantize_chain_step hk hW hs hu j (hΔs' i₁) (x i₁) (y i₁) hlink⟩
  | i_t :: i_prev :: rest, _, hgood => by
      have ih := chainMR_lemma5_bound hk hW hΔs' hΔc' x y hs hu j
        (i_prev :: rest) (List.cons_ne_nil i_prev rest) (fun h ↦ hgood (Or.inl h))
      have hedge : |hadamardRotate W rSign (x i_t) j - hadamardRotate W rSign (x i_prev) j| ≤
          Δc' i_prev i_t := by
        rw [← PiLp.sub_apply, ← hadamardRotate_sub]; exact not_lt.mp (fun h ↦ hgood (Or.inr h))
      have hprev_bd := ih.2.1; dsimp only [List.head_cons] at hprev_bd
      have hlink : |hadamardRotate W rSign (x i_t) j - hadamardRotate W rSign
          (chainMRRev k W Δs' Δc' x y rSign u (i_prev :: rest)) j| ≤
          revChainWeight Δs' Δc' (i_t :: i_prev :: rest) := by
        have htri : |hadamardRotate W rSign (x i_t) j - hadamardRotate W rSign
            (chainMRRev k W Δs' Δc' x y rSign u (i_prev :: rest)) j| ≤
            |hadamardRotate W rSign (x i_t) j - hadamardRotate W rSign (x i_prev) j| +
            |hadamardRotate W rSign (x i_prev) j - hadamardRotate W rSign
              (chainMRRev k W Δs' Δc' x y rSign u (i_prev :: rest)) j| := by
          simpa only [sub_add_sub_cancel] using abs_add_le
            (hadamardRotate W rSign (x i_t) j - hadamardRotate W rSign (x i_prev) j)
            (hadamardRotate W rSign (x i_prev) j - hadamardRotate W rSign
              (chainMRRev k W Δs' Δc' x y rSign u (i_prev :: rest)) j)
        have hle_self := chainEpsParam_le_self hk (revChainWeight_nonneg hΔs' hΔc' (i_prev :: rest))
        rw [revChainWeight_cons_cons]; linarith
      simpa only [List.head_cons, chainMRRev_cons_cons] using ⟨hlink,
        moduloQuantize_chain_step hk hW hs hu j
          (revChainWeight_nonneg hΔs' hΔc' (i_t :: i_prev :: rest)) (x i_t)
          (chainMRRev k W Δs' Δc' x y rSign u (i_prev :: rest)) hlink⟩

/-- Unbiasedness of `hadamardRotate W rSign (chainMRRev ...) j` over `unitIntervalMeasure` on
the good event `rSign ∉ revChainBadEvent ...`. -/
theorem chainMR_good_event_integral_eq {n d' k : ℕ} [NeZero k] (hk : 4 ≤ k)
    {W : Matrix (Fin d') (Fin d') ℝ} (hW : W.IsHadamard)
    {Δs' : Fin n → ℝ} {Δc' : Fin n → Fin n → ℝ}
    (hΔs' : ∀ i, 0 ≤ Δs' i) (hΔc' : ∀ a b, 0 ≤ Δc' a b)
    (x y : Fin n → EuclideanSpace ℝ (Fin d')) {rSign : Fin d' → ℝ}
    (hs : ∀ m, rSign m = 1 ∨ rSign m = -1) (j : Fin d')
    (revNodes : List (Fin n)) (hrev : revNodes ≠ [])
    (hgood : rSign ∉ revChainBadEvent W Δs' Δc' x y j revNodes) :
    ∫ u, hadamardRotate W rSign (chainMRRev k W Δs' Δc' x y rSign u revNodes) j
        ∂unitIntervalMeasure =
      hadamardRotate W rSign (x (revNodes.head hrev)) j := by
  set ε := chainEpsParam k (revChainWeight Δs' Δc' revNodes)
  have hε : 0 ≤ ε := chainEpsParam_nonneg (by omega) (revChainWeight_nonneg hΔs' hΔc' revNodes)
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkself : 2 * (ε + 0) ≤ (k : ℝ) * ε := by nlinarith
  have hae : (fun u ↦ hadamardRotate W rSign (chainMRRev k W Δs' Δc' x y rSign u revNodes) j) =ᵐ[
      unitIntervalMeasure]
      fun u ↦ moduloQuantize k ε (hadamardRotate W rSign (x (revNodes.head hrev)) j)
        (hadamardRotate W rSign (x (revNodes.head hrev)) j) u := by
    filter_upwards [ae_unitIntervalMeasure_mem] with u hu
    exact (chainMR_lemma5_bound hk hW hΔs' hΔc' x y hs hu j revNodes hrev hgood).2.2.1
  rw [integral_congr_ae hae]; exact integral_moduloQuantize hε hkself (by simp)

/-! ### Measurability, Uniform Bounds, and Appendix A Recursive Error Bounds for `chainMR` -/

private noncomputable def hadamardRotateCLM {d' : ℕ} (W : Matrix (Fin d') (Fin d') ℝ)
    (s : Fin d' → ℝ) : EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d') :=
  LinearMap.toContinuousLinearMap
    { toFun := hadamardRotate W s, map_add' := hadamardRotate_add W s,
      map_smul' := hadamardRotate_smul W s }

/-- Continuous linear map projecting `EuclideanSpace ℝ (Fin d')` to `Fin d`. -/
noncomputable def unpadCLM (d d' : ℕ) :
    EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := unpadVec
      map_add' := fun _ _ ↦ by
        ext j; simp only [PiLp.add_apply, unpadVec_apply]; split_ifs <;> simp
      map_smul' := fun _ _ ↦ by
        ext j; simp only [PiLp.smul_apply, unpadVec_apply, smul_eq_mul]; split_ifs <;> simp }

@[simp] theorem unpadCLM_apply (d d' : ℕ) (v : EuclideanSpace ℝ (Fin d')) :
    unpadCLM d d' v = unpadVec v := by rfl

private theorem sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : Integrable g μ)
    (hg2 : Integrable (fun ω ↦ g ω ^ 2) μ) : (∫ ω, g ω ∂μ) ^ 2 ≤ ∫ ω, g ω ^ 2 ∂μ := by
  set m : ℝ := ∫ ω, g ω ∂μ
  have hnn : 0 ≤ ∫ ω, (g ω ^ 2 - 2 * m * g ω + m ^ 2) ∂μ :=
    integral_nonneg fun ω ↦ by change (0 : ℝ) ≤ _; nlinarith [sq_nonneg (g ω - m)]
  rw [integral_add (f := fun ω ↦ g ω ^ 2 - 2 * m * g ω) (g := fun _ ↦ m ^ 2)
      (hg2.sub (hg.const_mul (2 * m))) (integrable_const (m ^ 2)),
    integral_sub (f := fun ω ↦ g ω ^ 2) (g := fun ω ↦ 2 * m * g ω) hg2 (hg.const_mul (2 * m)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
  linarith

private theorem sq_integral_norm_le_integral_norm_sq {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Ω → E} (hf : Integrable f μ) (hf2 : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ) :
    ‖∫ ω, f ω ∂μ‖ ^ 2 ≤ ∫ ω, ‖f ω‖ ^ 2 ∂μ :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm f) 2).trans
    (sq_integral_le_integral_sq hf.norm hf2)

private theorem norm_le_add_norm_sub {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a‖ ≤ ‖b‖ + ‖a - b‖ := by
  have h := norm_add_le b (a - b); rwa [add_sub_cancel] at h

private theorem measurable_hadamardInvRotate_comp {α : Type*} [MeasurableSpace α] {d' : ℕ}
    (W : Matrix (Fin d') (Fin d') ℝ) {rSign : α → Fin d' → ℝ} {v : α → Fin d' → ℝ}
    (hr : Measurable rSign) (hv : ∀ j, Measurable fun a ↦ v a j) :
    Measurable (fun a ↦ hadamardInvRotate W (rSign a) (WithLp.toLp 2 (v a))) := by
  refine (WithLp.measurable_toLp 2 (Fin d' → ℝ)).comp (measurable_pi_iff.mpr fun k ↦ ?_)
  rw [show (fun a ↦ (hadamardInvRotate W (rSign a) (WithLp.toLp 2 (v a))).ofLp k) =
      fun a ↦ (Real.sqrt d')⁻¹ * rSign a k * ∑ j : Fin d', W j k * v a j from
    funext fun a ↦ hadamardInvRotate_apply W (rSign a) (WithLp.toLp 2 (v a)) k]
  exact (measurable_const.mul ((measurable_pi_apply k).comp hr)).mul
    (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (hv j))

private theorem measurable_rotatedModuloVec_comp {α : Type*} [MeasurableSpace α] {d' : ℕ}
    (k : ℕ) [NeZero k] (ε : ℝ) (W : Matrix (Fin d') (Fin d') ℝ)
    {rSign : α → Fin d' → ℝ} {u : α → ℝ} {x h : α → EuclideanSpace ℝ (Fin d')}
    (hr : Measurable rSign) (hu : Measurable u) (hx : Measurable x) (hh : Measurable h) :
    Measurable (fun a ↦ rotatedModuloVec k ε W (rSign a) (u a) (x a) (h a)) := by
  rw [show (fun a ↦ rotatedModuloVec k ε W (rSign a) (u a) (x a) (h a)) =
      fun a ↦ hadamardInvRotate W (rSign a) (WithLp.toLp 2 fun j ↦
        moduloQuantize k ε (hadamardRotate W (rSign a) (h a) j)
          (hadamardRotate W (rSign a) (x a) j) (u a)) from
    funext fun a ↦ rotatedModuloVec_def k ε W (rSign a) (u a) (x a) (h a)]
  exact measurable_hadamardInvRotate_comp W hr fun j ↦ measurable_moduloQuantize_comp k ε
    (measurable_hadamardRotate_coord_comp W hr hh j)
    (measurable_hadamardRotate_coord_comp W hr hx j) hu

/-- Measurability of the recursive unsubsampled chain quantizer `chainMRRev`. -/
theorem measurable_chainMRRev {n d' k : ℕ} [NeZero k] (W : Matrix (Fin d') (Fin d') ℝ)
    (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    (x y : Fin n → EuclideanSpace ℝ (Fin d')) :
    ∀ revNodes : List (Fin n),
      Measurable (fun p : (Fin d' → ℝ) × ℝ ↦ chainMRRev k W Δs' Δc' x y p.1 p.2 revNodes)
  | [] => by simp only [chainMRRev_nil]; exact measurable_const
  | [i₁] => by
      simp only [chainMRRev_singleton]
      exact measurable_rotatedModuloVec k _ W (x i₁) (y i₁)
  | _ :: i_prev :: rest => by
      simp only [chainMRRev_cons_cons]
      exact measurable_rotatedModuloVec_comp k _ W measurable_fst measurable_snd measurable_const
        (measurable_chainMRRev W Δs' Δc' x y (i_prev :: rest))

private theorem norm_rotatedModuloVec_sub_le {d' k : ℕ} [NeZero k] (ε : ℝ)
    {W : Matrix (Fin d') (Fin d') ℝ} (hW : W.IsHadamard) {s : Fin d' → ℝ}
    (hs : ∀ j, s j = 1 ∨ s j = -1) (u : ℝ) (x h : EuclideanSpace ℝ (Fin d')) :
    ‖rotatedModuloVec k ε W s u x h - h‖ ≤ Real.sqrt d' * ((k : ℝ) * max ε 0 / 2) := by
  rw [← norm_hadamardRotate hW hs, hadamardRotate_sub, EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_sqrt (Finset.sum_le_sum (g := fun _ : Fin d' ↦
      ((k : ℝ) * max ε 0 / 2) ^ 2) fun j _ ↦ ?_)).trans_eq ?_
  · rw [PiLp.sub_apply, hadamardRotate_rotatedModuloVec k ε hW hs, Real.norm_eq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    by_cases hε : ε ≤ 0
    · rw [moduloQuantize_of_nonpos hε, sub_self, abs_zero]; positivity
    · simpa [max_eq_left (not_le.mp hε).le] using
        abs_moduloQuantize_sub_h_le k (not_le.mp hε).le _ _ u
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Real.sqrt_mul (Nat.cast_nonneg d'), Real.sqrt_sq (by positivity)]

private theorem norm_chainMRRev_le {n d' k : ℕ} [NeZero k] {W : Matrix (Fin d') (Fin d') ℝ}
    (hW : W.IsHadamard) (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    (x y : Fin n → EuclideanSpace ℝ (Fin d')) :
    ∀ revNodes : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (s : Fin d' → ℝ) (u : ℝ), (∀ j, s j = 1 ∨ s j = -1) →
        ‖chainMRRev k W Δs' Δc' x y s u revNodes‖ ≤ C
  | [] => ⟨0, le_rfl, fun _ _ _ ↦ by simp⟩
  | [i₁] => by
      set ε₁ := chainEpsParam k (Δs' i₁)
      refine ⟨‖y i₁‖ + Real.sqrt d' * ((k : ℝ) * max ε₁ 0 / 2), by positivity, fun s u hs ↦ ?_⟩
      rw [chainMRRev_singleton]
      exact (norm_le_add_norm_sub (rotatedModuloVec k ε₁ W s u (x i₁) (y i₁)) (y i₁)).trans
        (add_le_add le_rfl (norm_rotatedModuloVec_sub_le ε₁ hW hs u (x i₁) (y i₁)))
  | i_t :: i_prev :: rest => by
      obtain ⟨C, _, ih⟩ := norm_chainMRRev_le (k := k) hW Δs' Δc' x y (i_prev :: rest)
      set ε := chainEpsParam k (revChainWeight Δs' Δc' (i_t :: i_prev :: rest))
      refine ⟨C + Real.sqrt d' * ((k : ℝ) * max ε 0 / 2), by positivity, fun s u hs ↦ ?_⟩
      rw [chainMRRev_cons_cons]
      exact (norm_le_add_norm_sub
        (rotatedModuloVec k ε W s u (x i_t) (chainMRRev k W Δs' Δc' x y s u (i_prev :: rest)))
        (chainMRRev k W Δs' Δc' x y s u (i_prev :: rest))).trans
        (add_le_add (ih s u hs) (norm_rotatedModuloVec_sub_le (k := k) ε hW hs u (x i_t) _))

private theorem hadamardRotate_coord_sq_le {d' : ℕ} {W : Matrix (Fin d') (Fin d') ℝ}
    (hW : W.IsHadamard) {s : Fin d' → ℝ} (hs : ∀ j, s j = 1 ∨ s j = -1)
    (v : EuclideanSpace ℝ (Fin d')) (j : Fin d') {B : ℝ} (hv : ‖v‖ ≤ B) :
    ‖hadamardRotate W s v j ^ 2‖ ≤ B ^ 2 := by
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  have hp := PiLp.norm_apply_le (hadamardRotate W s v) j
  rw [Real.norm_eq_abs, norm_hadamardRotate hW hs] at hp
  exact pow_le_pow_left₀ (abs_nonneg _) (hp.trans hv) 2

/-- Integrability of `chainMRRev` error, squared error, and estimate on the product space. -/
theorem integrable_chainMRRev_err {n d' k : ℕ} [NeZero k]
    {W : Matrix (Fin d') (Fin d') ℝ} (hW : W.IsHadamard)
    (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    (x y : Fin n → EuclideanSpace ℝ (Fin d')) (revNodes : List (Fin n)) (target : Fin n) :
    let P := (rademacherSignMeasure d').prod unitIntervalMeasure
    Integrable (fun p : (Fin d' → ℝ) × ℝ ↦
      chainMRRev k W Δs' Δc' x y p.1 p.2 revNodes - x target) P ∧
    Integrable (fun p : (Fin d' → ℝ) × ℝ ↦
      ‖chainMRRev k W Δs' Δc' x y p.1 p.2 revNodes - x target‖ ^ 2) P ∧
    Integrable (fun p : (Fin d' → ℝ) × ℝ ↦
      chainMRRev k W Δs' Δc' x y p.1 p.2 revNodes) P := by
  intro P
  have : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  obtain ⟨C, _, hC⟩ := norm_chainMRRev_le (k := k) hW Δs' Δc' x y revNodes
  have hm := measurable_chainMRRev (k := k) W Δs' Δc' x y revNodes
  have hae : ∀ᵐ p : (Fin d' → ℝ) × ℝ ∂P, ∀ j, p.1 j = 1 ∨ p.1 j = -1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_sign_rademacherSignMeasure d')
  have hvec : Integrable (fun p : (Fin d' → ℝ) × ℝ ↦
      chainMRRev k W Δs' Δc' x y p.1 p.2 revNodes) P :=
    Integrable.of_bound hm.aestronglyMeasurable C (hae.mono fun p hp ↦ hC p.1 p.2 hp)
  have hsq : Integrable (fun p : (Fin d' → ℝ) × ℝ ↦
      ‖chainMRRev k W Δs' Δc' x y p.1 p.2 revNodes - x target‖ ^ 2) P :=
    Integrable.of_bound ((hm.sub measurable_const).norm.pow_const 2).aestronglyMeasurable
      ((C + ‖x target‖) ^ 2) (hae.mono fun p hp ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (add_le_add (hC p.1 p.2 hp) le_rfl)) 2)
  exact ⟨hvec.sub (integrable_const _), hsq, hvec⟩

private theorem integrable_chainMRRev_u {n d' k : ℕ} [NeZero k]
    {W : Matrix (Fin d') (Fin d') ℝ} (hW : W.IsHadamard)
    (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    (x y : Fin n → EuclideanSpace ℝ (Fin d')) (revNodes : List (Fin n))
    (target : Fin n) {s : Fin d' → ℝ} (hs : ∀ j, s j = 1 ∨ s j = -1) :
    Integrable (fun u : ℝ ↦
        chainMRRev k W Δs' Δc' x y s u revNodes - x target) unitIntervalMeasure ∧
      (∀ j : Fin d', Integrable (fun u : ℝ ↦
        hadamardRotate W s (chainMRRev k W Δs' Δc' x y s u revNodes - x target) j ^ 2)
        unitIntervalMeasure) := by
  obtain ⟨C, _, hC⟩ := norm_chainMRRev_le (k := k) hW Δs' Δc' x y revNodes
  have hm : Measurable (fun u : ℝ ↦ chainMRRev k W Δs' Δc' x y s u revNodes) :=
    (measurable_chainMRRev (k := k) W Δs' Δc' x y revNodes).comp
      ((measurable_const (a := s)).prodMk measurable_id)
  refine ⟨Integrable.of_bound (hm.sub measurable_const).aestronglyMeasurable (C + ‖x target‖)
    (ae_of_all _ fun u ↦ (norm_sub_le _ _).trans (add_le_add (hC s u hs) le_rfl)), fun j ↦ ?_⟩
  exact Integrable.of_bound
    ((measurable_hadamardRotate_coord_comp W measurable_const
      (hm.sub measurable_const) j).pow_const 2).aestronglyMeasurable
    ((C + ‖x target‖) ^ 2) (ae_of_all _ fun u ↦ hadamardRotate_coord_sq_le hW hs _ j
      ((norm_sub_le _ _).trans (add_le_add (hC s u hs) le_rfl)))

private theorem integrable_bad_coord_sq_s {n d' k : ℕ} [NeZero k]
    {W : Matrix (Fin d') (Fin d') ℝ} (hW : W.IsHadamard)
    (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    (x y : Fin n → EuclideanSpace ℝ (Fin d')) (revNodes : List (Fin n))
    (target : Fin n) (B : Set (Fin d' → ℝ)) (hB : MeasurableSet B) (j : Fin d') :
    Integrable (fun s : Fin d' → ℝ ↦
      ∫ u, hadamardRotate W s (chainMRRev k W Δs' Δc' x y s u revNodes - x target) j ^ 2
        ∂unitIntervalMeasure) (rademacherSignMeasure d') ∧
    Integrable (B.indicator fun s : Fin d' → ℝ ↦
      ∫ u, hadamardRotate W s (chainMRRev k W Δs' Δc' x y s u revNodes - x target) j ^ 2
        ∂unitIntervalMeasure) (rademacherSignMeasure d') := by
  let P := (rademacherSignMeasure d').prod unitIntervalMeasure
  obtain ⟨C, _, hC⟩ := norm_chainMRRev_le (k := k) hW Δs' Δc' x y revNodes
  have hm_coord : Measurable (fun p : (Fin d' → ℝ) × ℝ ↦
      hadamardRotate W p.1 (chainMRRev k W Δs' Δc' x y p.1 p.2 revNodes - x target) j ^ 2) :=
    (measurable_hadamardRotate_coord_comp W measurable_fst
      ((measurable_chainMRRev (k := k) W Δs' Δc' x y revNodes).sub measurable_const) j).pow_const
      2
  have hae : ∀ᵐ p : (Fin d' → ℝ) × ℝ ∂P, ∀ m, p.1 m = 1 ∨ p.1 m = -1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_sign_rademacherSignMeasure d')
  have hint_s := (Integrable.of_bound hm_coord.aestronglyMeasurable ((C + ‖x target‖) ^ 2)
    (hae.mono fun p hp ↦ hadamardRotate_coord_sq_le hW hp _ j
      ((norm_sub_le _ _).trans (add_le_add (hC p.1 p.2 hp) le_rfl)))).integral_prod_left
  exact ⟨hint_s, hint_s.indicator hB⟩

private theorem integrable_rot_sq_ite {d' : ℕ} {W : Matrix (Fin d') (Fin d') ℝ}
    (hW : W.IsHadamard) (v : EuclideanSpace ℝ (Fin d')) (j : Fin d') (c : ℝ) :
    Integrable (fun s ↦ hadamardRotate W s v j ^ 2 *
      if c < |hadamardRotate W s v j| then (1 : ℝ) else 0) (rademacherSignMeasure d') := by
  have hmZ : Measurable fun s ↦ hadamardRotate W s v j :=
    measurable_hadamardRotate_coord_comp W measurable_id measurable_const j
  have hE : MeasurableSet {s | c < |hadamardRotate W s v j|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hmZ)
  refine ((hasSubgaussianMGF_hadamardRotate_coord hW v j).memLp 2).integrable_sq.mono
    (((hmZ.pow_const 2).mul (Measurable.ite hE measurable_const
      measurable_const)).aestronglyMeasurable) (ae_of_all _ fun s ↦ ?_)
  dsimp only [Pi.mul_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (by split_ifs <;> norm_num)),
    Real.norm_of_nonneg (sq_nonneg _)]
  split_ifs <;> simp [sq_nonneg]

private theorem integral_chainMRRev_err_eq_sum_rot {n d' k : ℕ} [NeZero k]
    {W : Matrix (Fin d') (Fin d') ℝ} (hW : W.IsHadamard) (Δs' : Fin n → ℝ)
    (Δc' : Fin n → Fin n → ℝ) (x y : Fin n → EuclideanSpace ℝ (Fin d'))
    (revNodes : List (Fin n)) (target : Fin n) :
    let P := (rademacherSignMeasure d').prod unitIntervalMeasure
    ∫ p : (Fin d' → ℝ) × ℝ, ‖chainMRRev k W Δs' Δc' x y p.1 p.2 revNodes - x target‖ ^ 2 ∂P =
      ∑ j : Fin d', ∫ s, ∫ u, hadamardRotate W s
        (chainMRRev k W Δs' Δc' x y s u revNodes - x target) j ^ 2
        ∂unitIntervalMeasure ∂rademacherSignMeasure d' := by
  intro P
  obtain ⟨_, hsq_int, _⟩ := integrable_chainMRRev_err (k := k) hW Δs' Δc' x y revNodes target
  have hint_j : ∀ j : Fin d', Integrable (fun s ↦ ∫ u, hadamardRotate W s
      (chainMRRev k W Δs' Δc' x y s u revNodes - x target) j ^ 2 ∂unitIntervalMeasure)
      (rademacherSignMeasure d') := fun j ↦
    (integrable_bad_coord_sq_s (k := k) hW Δs' Δc' x y revNodes target
      Set.univ MeasurableSet.univ j).1
  rw [integral_prod (fun p : (Fin d' → ℝ) × ℝ ↦
      ‖chainMRRev k W Δs' Δc' x y p.1 p.2 revNodes - x target‖ ^ 2) hsq_int]
  have hae_s : (fun s ↦ ∫ u, ‖chainMRRev k W Δs' Δc' x y s u revNodes - x target‖ ^ 2
        ∂unitIntervalMeasure) =ᵐ[rademacherSignMeasure d']
      fun s ↦ ∑ j : Fin d', ∫ u, hadamardRotate W s
        (chainMRRev k W Δs' Δc' x y s u revNodes - x target) j ^ 2 ∂unitIntervalMeasure := by
    filter_upwards [ae_sign_rademacherSignMeasure d'] with s hs
    have hpt : (fun u ↦ ‖chainMRRev k W Δs' Δc' x y s u revNodes - x target‖ ^ 2) =
        fun u ↦ ∑ j : Fin d', hadamardRotate W s
          (chainMRRev k W Δs' Δc' x y s u revNodes - x target) j ^ 2 := funext fun u ↦ by
      rw [← norm_hadamardRotate hW hs, EuclideanSpace.real_norm_sq_eq]
    rw [hpt, integral_finsetSum _ fun j _ ↦
      (integrable_chainMRRev_u (k := k) hW Δs' Δc' x y revNodes target hs).2 j]
  rw [integral_congr_ae hae_s, integral_finsetSum _ fun j _ ↦ hint_j j]

private theorem sq_bias_le_sum_bad_integral {n d' k : ℕ} [NeZero k] (hk : 4 ≤ k)
    {W : Matrix (Fin d') (Fin d') ℝ} (hW : W.IsHadamard)
    {Δs' : Fin n → ℝ} {Δc' : Fin n → Fin n → ℝ}
    (hΔs' : ∀ i, 0 ≤ Δs' i) (hΔc' : ∀ a b, 0 ≤ Δc' a b)
    (x y : Fin n → EuclideanSpace ℝ (Fin d')) (revNodes : List (Fin n)) (hrev : revNodes ≠ []) :
    let target := revNodes.head hrev
    let P := (rademacherSignMeasure d').prod unitIntervalMeasure
    ‖(∫ p : (Fin d' → ℝ) × ℝ, chainMRRev k W Δs' Δc' x y p.1 p.2 revNodes ∂P) -
        x target‖ ^ 2 ≤
      ∑ j : Fin d', ∫ s, (revChainBadEvent W Δs' Δc' x y j revNodes).indicator
        (fun s ↦ ∫ u, hadamardRotate W s
          (chainMRRev k W Δs' Δc' x y s u revNodes - x target) j ^ 2 ∂unitIntervalMeasure) s
        ∂rademacherSignMeasure d' := by
  intro target P
  have : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  obtain ⟨hsub_int, _, hvec_int⟩ :=
    integrable_chainMRRev_err (k := k) hW Δs' Δc' x y revNodes target
  let F : (Fin d' → ℝ) → ℝ → EuclideanSpace ℝ (Fin d') :=
    fun s u ↦ chainMRRev k W Δs' Δc' x y s u revNodes - x target
  have hF_left : Integrable (fun s ↦ ∫ u, F s u ∂unitIntervalMeasure)
      (rademacherSignMeasure d') := hsub_int.integral_prod_left
  have hF_left_sq : Integrable (fun s ↦ ‖∫ u, F s u ∂unitIntervalMeasure‖ ^ 2)
      (rademacherSignMeasure d') := by
    obtain ⟨C, _, hC⟩ := norm_chainMRRev_le (k := k) hW Δs' Δc' x y revNodes
    refine Integrable.of_bound (hF_left.aestronglyMeasurable.norm.pow 2) ((C + ‖x target‖) ^ 2)
      ((ae_sign_rademacherSignMeasure d').mono fun s hs ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_integral_le_integral_norm _).trans
      ((integral_mono (integrable_chainMRRev_u (k := k) hW Δs' Δc' x y revNodes target hs).1.norm
        (integrable_const _) fun u ↦
          (norm_sub_le _ _).trans (add_le_add (hC s u hs) le_rfl)).trans_eq
        (by rw [integral_const, probReal_univ, one_smul]))) 2
  have hsub_eq : (∫ p : (Fin d' → ℝ) × ℝ, chainMRRev k W Δs' Δc' x y p.1 p.2 revNodes ∂P) -
      x target = ∫ s, (∫ u, F s u ∂unitIntervalMeasure) ∂rademacherSignMeasure d' := by
    rw [show (∫ p : (Fin d' → ℝ) × ℝ, chainMRRev k W Δs' Δc' x y p.1 p.2 revNodes ∂P) -
        x target = ∫ p : (Fin d' → ℝ) × ℝ, F p.1 p.2 ∂P by
      dsimp [F]; rw [integral_sub hvec_int (integrable_const _), integral_const,
        probReal_univ, one_smul],
      integral_prod (fun p : (Fin d' → ℝ) × ℝ ↦ F p.1 p.2) hsub_int]
  rw [hsub_eq]
  have hint_bad : ∀ j : Fin d', Integrable (fun s ↦
      (revChainBadEvent W Δs' Δc' x y j revNodes).indicator
        (fun s ↦ ∫ u, hadamardRotate W s (F s u) j ^ 2 ∂unitIntervalMeasure) s)
      (rademacherSignMeasure d') := fun j ↦
    (integrable_bad_coord_sq_s (k := k) hW Δs' Δc' x y revNodes target
      (revChainBadEvent W Δs' Δc' x y j revNodes)
      (measurableSet_revChainBadEvent W Δs' Δc' x y j revNodes) j).2
  refine (sq_integral_norm_le_integral_norm_sq hF_left hF_left_sq).trans ?_
  rw [← integral_finsetSum Finset.univ fun j _ ↦ hint_bad j]
  refine integral_mono_ae hF_left_sq (integrable_finsetSum _ fun j _ ↦ hint_bad j) ?_
  filter_upwards [ae_sign_rademacherSignMeasure d'] with s hs
  obtain ⟨hu_int, huc_int⟩ := integrable_chainMRRev_u (k := k) hW Δs' Δc' x y revNodes target hs
  have hrot_eq : ‖∫ u, F s u ∂unitIntervalMeasure‖ ^ 2 =
      ‖∫ u, hadamardRotateCLM W s (F s u) ∂unitIntervalMeasure‖ ^ 2 := by
    rw [(hadamardRotateCLM W s).integral_comp_comm hu_int]
    change _ = ‖hadamardRotate W s (∫ u, F s u ∂unitIntervalMeasure)‖ ^ 2
    rw [norm_hadamardRotate hW hs]
  rw [hrot_eq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [show (∫ u, hadamardRotateCLM W s (F s u) ∂unitIntervalMeasure) j =
      ∫ u, hadamardRotate W s (F s u) j ∂unitIntervalMeasure from
    (((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d') →L[ℝ] ℝ).integral_comp_comm
      ((hadamardRotateCLM W s).integrable_comp hu_int)).symm).trans rfl]
  by_cases hbad : s ∈ revChainBadEvent W Δs' Δc' x y j revNodes
  · rw [Set.indicator_of_mem hbad]
    exact sq_integral_le_integral_sq (((EuclideanSpace.proj j :
      EuclideanSpace ℝ (Fin d') →L[ℝ] ℝ).comp (hadamardRotateCLM W s)).integrable_comp hu_int)
      (huc_int j)
  · rw [Set.indicator_of_notMem hbad]
    have hvec_u : Integrable (fun u ↦ chainMRRev k W Δs' Δc' x y s u revNodes)
        unitIntervalMeasure :=
      (hu_int.add (integrable_const (x target))).congr
        (ae_of_all _ fun u ↦ by dsimp [F]; exact sub_add_cancel _ _)
    have hint_j : Integrable (fun u ↦ hadamardRotate W s
        (chainMRRev k W Δs' Δc' x y s u revNodes) j) unitIntervalMeasure :=
      ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d') →L[ℝ] ℝ).comp
        (hadamardRotateCLM W s)).integrable_comp hvec_u
    have hae_eq : (fun u ↦ hadamardRotate W s (F s u) j) =ᵐ[unitIntervalMeasure]
        fun u ↦ hadamardRotate W s (chainMRRev k W Δs' Δc' x y s u revNodes) j -
          hadamardRotate W s (x target) j :=
      ae_of_all _ fun u ↦ by dsimp [F]; rw [hadamardRotate_sub, PiLp.sub_apply]
    rw [integral_congr_ae hae_eq, integral_sub hint_j (integrable_const _),
      chainMR_good_event_integral_eq hk hW hΔs' hΔc' x y hs j revNodes hrev hbad,
      integral_const, probReal_univ, one_smul, sub_self]
    norm_num

private theorem mse_eq_sum_good_add_bad {n d' k : ℕ} [NeZero k]
    {W : Matrix (Fin d') (Fin d') ℝ} (hW : W.IsHadamard)
    (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    (x y : Fin n → EuclideanSpace ℝ (Fin d')) (revNodes : List (Fin n)) (target : Fin n) :
    let P := (rademacherSignMeasure d').prod unitIntervalMeasure
    ∫ p : (Fin d' → ℝ) × ℝ, ‖chainMRRev k W Δs' Δc' x y p.1 p.2 revNodes - x target‖ ^ 2 ∂P =
      ∑ j : Fin d', ∫ s, (revChainBadEvent W Δs' Δc' x y j revNodes)ᶜ.indicator
        (fun s ↦ ∫ u, hadamardRotate W s
          (chainMRRev k W Δs' Δc' x y s u revNodes - x target) j ^ 2 ∂unitIntervalMeasure) s
        ∂rademacherSignMeasure d' +
      ∑ j : Fin d', ∫ s, (revChainBadEvent W Δs' Δc' x y j revNodes).indicator
        (fun s ↦ ∫ u, hadamardRotate W s
          (chainMRRev k W Δs' Δc' x y s u revNodes - x target) j ^ 2 ∂unitIntervalMeasure) s
        ∂rademacherSignMeasure d' := by
  intro P
  rw [integral_chainMRRev_err_eq_sum_rot (k := k) hW Δs' Δc' x y revNodes target,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hB := measurableSet_revChainBadEvent W Δs' Δc' x y j revNodes
  have hint_j := (integrable_bad_coord_sq_s (k := k) hW Δs' Δc' x y revNodes target
    Set.univ MeasurableSet.univ j).1
  rw [← integral_add (hint_j.indicator hB.compl) (hint_j.indicator hB)]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  dsimp only [Pi.add_apply]
  by_cases hs : s ∈ revChainBadEvent W Δs' Δc' x y j revNodes
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hs), Set.indicator_of_mem hs, zero_add]
  · rw [Set.indicator_of_mem hs, Set.indicator_of_notMem hs, add_zero]

private theorem mul_rpow_neg_three_halves {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    x * (n : ℝ) ^ (-(3 : ℝ) / 2) = (x / Real.sqrt n) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [show (-(3 : ℝ) / 2) = -(1 / 2 : ℝ) + (-1 : ℝ) by ring,
    Real.rpow_add hn_pos, Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, Real.rpow_neg_one]
  ring

private theorem good_event_sum_le {n d' k : ℕ} [NeZero k] (hn : 1 ≤ n) (hd' : 1 ≤ d')
    (hk : 4 ≤ k) {W : Matrix (Fin d') (Fin d') ℝ} (hW : W.IsHadamard)
    (x y : Fin n → EuclideanSpace ℝ (Fin d')) (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ)
    (_hΔs : ∀ i, 0 ≤ Δs i) (_hΔc : ∀ a b, 0 ≤ Δc a b)
    (revNodes : List (Fin n)) (hrev : revNodes ≠ []) :
    let Δs' := fun a ↦ chainSideParam n d' (Δs a)
    let Δc' := fun a b ↦ chainEdgeParam n d' (Δc a b)
    let A := revChainWeight (fun a ↦ (Δs a) ^ 2) (fun a b ↦ (Δc a b) ^ 2) revNodes
    ∑ j : Fin d', ∫ s, (revChainBadEvent W Δs' Δc' x y j revNodes)ᶜ.indicator
      (fun s ↦ ∫ u, hadamardRotate W s
        (chainMRRev k W Δs' Δc' x y s u revNodes - x (revNodes.head hrev)) j ^ 2
        ∂unitIntervalMeasure) s ∂rademacherSignMeasure d' ≤
      24 * (revNodes.length : ℝ) * A * Real.log (Real.sqrt n) / ((k : ℝ) - 2) ^ 2 := by
  intro Δs' Δc' A
  have hd'_pos : (0 : ℝ) < d' := by positivity
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hk2_pos : (0 : ℝ) < (k : ℝ) - 2 := by linarith
  set w := revChainWeight Δs' Δc' revNodes
  set ε := chainEpsParam k w
  have hΔs'_nn : ∀ i, 0 ≤ Δs' i := fun i ↦ chainSideParam_nonneg n d' (Δs i)
  have hΔc'_nn : ∀ a b, 0 ≤ Δc' a b := fun a b ↦ chainEdgeParam_nonneg n d' (Δc a b)
  have hε_nn : 0 ≤ ε := chainEpsParam_nonneg (by omega) (revChainWeight_nonneg hΔs'_nn hΔc'_nn _)
  have hj_le : ∀ j : Fin d', ∫ s, (revChainBadEvent W Δs' Δc' x y j revNodes)ᶜ.indicator
      (fun s ↦ ∫ u, hadamardRotate W s
        (chainMRRev k W Δs' Δc' x y s u revNodes - x (revNodes.head hrev)) j ^ 2
        ∂unitIntervalMeasure) s ∂rademacherSignMeasure d' ≤ ε ^ 2 := fun j ↦ by
    have hB := measurableSet_revChainBadEvent W Δs' Δc' x y j revNodes
    have hint_l := (integrable_bad_coord_sq_s (k := k) hW Δs' Δc' x y revNodes
      (revNodes.head hrev) (revChainBadEvent W Δs' Δc' x y j revNodes)ᶜ hB.compl j).2
    refine (integral_mono_ae hint_l (integrable_const (ε ^ 2)) ?_).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
    filter_upwards [ae_sign_rademacherSignMeasure d'] with s hs
    by_cases hbad : s ∈ revChainBadEvent W Δs' Δc' x y j revNodes
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hbad)]; positivity
    · rw [Set.indicator_of_mem hbad]
      refine (integral_mono_ae
        ((integrable_chainMRRev_u (k := k) hW Δs' Δc' x y revNodes (revNodes.head hrev) hs).2 j)
        (integrable_const (ε ^ 2)) ?_).trans_eq (by rw [integral_const, probReal_univ, one_smul])
      filter_upwards [ae_unitIntervalMeasure_mem] with u hu
      have hbd := (chainMR_lemma5_bound hk hW hΔs'_nn hΔc'_nn x y hs hu j revNodes hrev hbad).2.1
      rw [hadamardRotate_sub, PiLp.sub_apply]
      rw [abs_sub_comm] at hbd
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hbd 2
  have hw2 : w ^ 2 ≤ (revNodes.length : ℝ) * (6 * (Real.log (Real.sqrt n) / (d' : ℝ)) * A) :=
    (revChainWeight_sq_le Δs' Δc' revNodes).trans_eq
      (congrArg ((revNodes.length : ℝ) * ·) (revChainWeight_sq_param_eq hn hd' Δs Δc revNodes))
  have hd'ε2 : (d' : ℝ) * ε ^ 2 ≤
      24 * (revNodes.length : ℝ) * A * Real.log (Real.sqrt n) / ((k : ℝ) - 2) ^ 2 := by
    dsimp only [ε]; rw [chainEpsParam_def, div_pow, mul_pow]
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hw2 (by norm_num)) (sq_nonneg ((k : ℝ) - 2)))
      hd'_pos.le).trans_eq ?_
    field_simp [hd'_pos.ne', hk2_pos.ne']; ring
  exact (Finset.sum_le_sum fun j _ ↦ hj_le j).trans (by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hd'ε2)

private theorem bad_base_integral_le {n d' k : ℕ} [NeZero k] (hn : 1 ≤ n) (hd' : 1 ≤ d')
    (hk : 4 ≤ k) {W : Matrix (Fin d') (Fin d') ℝ} (hW : W.IsHadamard)
    {x y : Fin n → EuclideanSpace ℝ (Fin d')} {Δs : Fin n → ℝ} {Δc : Fin n → Fin n → ℝ}
    (hxy : ValidDistances x y Δs Δc) (i₁ : Fin n) :
    let Δs' := fun a ↦ chainSideParam n d' (Δs a)
    let Δc' := fun a b ↦ chainEdgeParam n d' (Δc a b)
    ∑ j : Fin d', ∫ s, (revChainBadEvent W Δs' Δc' x y j [i₁]).indicator
      (fun s ↦ ∫ u, hadamardRotate W s (chainMRRev k W Δs' Δc' x y s u [i₁] - x i₁) j ^ 2
        ∂unitIntervalMeasure) s ∂rademacherSignMeasure d' ≤ 154 * (Δs i₁) ^ 2 / (n : ℝ) := by
  intro Δs' Δc'
  have hd'_pos : (0 : ℝ) < d' := by positivity
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hk2_pos : (0 : ℝ) < (k : ℝ) - 2 := by linarith
  set ε₁ := chainEpsParam k (Δs' i₁)
  have hε₁_nn : 0 ≤ ε₁ := chainEpsParam_nonneg (by omega) (chainSideParam_nonneg n d' (Δs i₁))
  have hj_le : ∀ j : Fin d',
      ∫ s, (revChainBadEvent W Δs' Δc' x y j [i₁]).indicator
        (fun s ↦ ∫ u, hadamardRotate W s (chainMRRev k W Δs' Δc' x y s u [i₁] - x i₁) j ^ 2
          ∂unitIntervalMeasure) s ∂rademacherSignMeasure d' ≤
        4 * (k : ℝ) ^ 2 * ε₁ ^ 2 * (n : ℝ) ^ (-(3 : ℝ) / 2) +
          4 * (2 * ((Δs i₁) ^ 2 / (d' : ℝ)) + Δs' i₁ ^ 2) * (n : ℝ) ^ (-(3 : ℝ) / 2) := fun j ↦ by
    let Z : (Fin d' → ℝ) → ℝ := fun s ↦ hadamardRotate W s (x i₁ - y i₁) j
    let B : Set (Fin d' → ℝ) := revChainBadEvent W Δs' Δc' x y j [i₁]
    have hB : MeasurableSet B := measurableSet_revChainBadEvent W Δs' Δc' x y j [i₁]
    have hint_c : Integrable (B.indicator fun _ ↦ 2 * ((k : ℝ) * ε₁) ^ 2)
        (rademacherSignMeasure d') := (integrable_const _).indicator hB
    have hint_Z : Integrable (fun s ↦ 2 * (Z s ^ 2 * if Δs' i₁ < |Z s| then (1 : ℝ) else 0))
        (rademacherSignMeasure d') :=
          (integrable_rot_sq_ite hW (x i₁ - y i₁) j (Δs' i₁)).const_mul 2
    have hmono := integral_mono_ae
      (integrable_bad_coord_sq_s (k := k) hW Δs' Δc' x y [i₁] i₁ B hB j).2 (hint_c.add hint_Z) ?_
    · dsimp only [Pi.add_apply] at hmono
      rw [integral_add hint_c hint_Z,
        integral_indicator hB (f := fun _ ↦ 2 * ((k : ℝ) * ε₁) ^ 2),
        setIntegral_const, smul_eq_mul, integral_const_mul] at hmono
      have ht := chainMRRev_tail_edge_le hn hd' hW (hxy.nonneg_side i₁) (hxy.side_le i₁) j
      have hparam : Δs' i₁ = chainEdgeParam n d' (Δs i₁) := by
        dsimp [Δs']; rw [chainSideParam_def, chainEdgeParam_def]
      have hb_prob : (rademacherSignMeasure d').real B ≤ 2 * (n : ℝ) ^ (-(3 : ℝ) / 2) := by
        simpa only [B, revChainBadEvent_singleton, hparam] using ht.1
      have ht1 : (rademacherSignMeasure d').real B * (2 * ((k : ℝ) * ε₁) ^ 2) ≤
          4 * (k : ℝ) ^ 2 * ε₁ ^ 2 * (n : ℝ) ^ (-(3 : ℝ) / 2) :=
        (mul_le_mul_of_nonneg_right hb_prob (by positivity)).trans_eq (by ring)
      have ht2 : 2 * ∫ s, Z s ^ 2 * (if Δs' i₁ < |Z s| then (1 : ℝ) else 0)
            ∂rademacherSignMeasure d' ≤
          4 * (2 * ((Δs i₁) ^ 2 / (d' : ℝ)) + Δs' i₁ ^ 2) * (n : ℝ) ^ (-(3 : ℝ) / 2) := by
        simpa only [Z, hparam] using
          (mul_le_mul_of_nonneg_left ht.2 (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
      exact hmono.trans (add_le_add ht1 ht2)
    · filter_upwards [ae_sign_rademacherSignMeasure d'] with s hs
      by_cases hbad : s ∈ B
      · rw [Set.indicator_of_mem hbad]
        dsimp only [Pi.add_apply]
        rw [Set.indicator_of_mem hbad,
          ite_eq_left_iff.mpr fun h ↦ absurd (by simpa [B, Z] using hbad) h, mul_one]
        refine (integral_mono ((integrable_chainMRRev_u (k := k) hW Δs' Δc' x y [i₁] i₁ hs).2 j)
          (integrable_const _) fun u ↦ ?_).trans_eq (by
            rw [integral_const, probReal_univ, one_smul])
        rw [hadamardRotate_sub, PiLp.sub_apply, chainMRRev_singleton,
          hadamardRotate_rotatedModuloVec k ε₁ hW hs]
        set a := moduloQuantize k ε₁ (hadamardRotate W s (y i₁) j) (hadamardRotate W s (x i₁) j) u -
          hadamardRotate W s (y i₁) j
        have ha2 : a ^ 2 ≤ ((k : ℝ) * ε₁) ^ 2 :=
          sq_abs a ▸ pow_le_pow_left₀ (abs_nonneg _)
            (abs_moduloQuantize_sub_h_le_mul k hε₁_nn _ _ u) 2
        rw [show moduloQuantize k ε₁ (hadamardRotate W s (y i₁) j)
            (hadamardRotate W s (x i₁) j) u - hadamardRotate W s (x i₁) j = a - Z s by
          dsimp [a, Z]; rw [hadamardRotate_sub, PiLp.sub_apply]; ring]
        nlinarith [sq_nonneg (a + Z s)]
      · rw [Set.indicator_of_notMem hbad]
        dsimp only [Pi.add_apply]
        rw [Set.indicator_of_notMem hbad, zero_add]; positivity
  refine (Finset.sum_le_sum fun j _ ↦ hj_le j).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hΔ'sq : Δs' i₁ ^ 2 = 6 * ((Δs i₁) ^ 2 / (d' : ℝ)) * Real.log (Real.sqrt n) :=
    chainSideParam_sq hn d' (Δs i₁)
  have ht1_eq : (d' : ℝ) * (4 * (k : ℝ) ^ 2 * ε₁ ^ 2 * (n : ℝ) ^ (-(3 : ℝ) / 2)) =
      96 * ((k : ℝ) / ((k : ℝ) - 2)) ^ 2 * (Real.log (Real.sqrt n) / Real.sqrt n) *
        ((Δs i₁) ^ 2 / (n : ℝ)) := by
    dsimp [ε₁]; rw [chainEpsParam_def, div_pow, mul_pow, hΔ'sq]
    rw [show (d' : ℝ) * (4 * (k : ℝ) ^ 2 * ((2 : ℝ) ^ 2 * (6 * ((Δs i₁) ^ 2 / (d' : ℝ)) *
        Real.log (Real.sqrt n)) / ((k : ℝ) - 2) ^ 2) * (n : ℝ) ^ (-(3 : ℝ) / 2)) =
        (96 * ((k : ℝ) / ((k : ℝ) - 2)) ^ 2 * Real.log (Real.sqrt n) * (Δs i₁) ^ 2) *
          (n : ℝ) ^ (-(3 : ℝ) / 2) by field_simp [hd'_pos.ne', hk2_pos.ne']; ring,
      mul_rpow_neg_three_halves hn]; ring
  have ht2_eq : (d' : ℝ) * (4 * (2 * ((Δs i₁) ^ 2 / (d' : ℝ)) + Δs' i₁ ^ 2) *
        (n : ℝ) ^ (-(3 : ℝ) / 2)) =
      8 * ((1 + 3 * Real.log (Real.sqrt n)) / Real.sqrt n) * ((Δs i₁) ^ 2 / (n : ℝ)) := by
    rw [hΔ'sq, mul_rpow_neg_three_halves hn]; field_simp [hd'_pos.ne']; ring
  rw [mul_add, ht1_eq, ht2_eq]
  have h1 : 96 * ((k : ℝ) / ((k : ℝ) - 2)) ^ 2 * (Real.log (Real.sqrt n) / Real.sqrt n) ≤
      96 / Real.exp 1 * ((k : ℝ) / ((k : ℝ) - 2)) ^ 2 :=
    (mul_le_mul_of_nonneg_left (log_sqrt_div_sqrt_le hn) (by positivity)).trans_eq (by ring)
  have h2 : 8 * ((1 + 3 * Real.log (Real.sqrt n)) / Real.sqrt n) ≤
      24 / Real.exp ((2 : ℝ) / 3) :=
    (mul_le_mul_of_nonneg_left (one_add_three_log_sqrt_div_sqrt_le hn) (by norm_num)).trans_eq
      (by ring)
  have h12 : 96 * ((k : ℝ) / ((k : ℝ) - 2)) ^ 2 * (Real.log (Real.sqrt n) / Real.sqrt n) +
      8 * ((1 + 3 * Real.log (Real.sqrt n)) / Real.sqrt n) ≤ 154 := by
    linarith [coeff_base_le_154 hk]
  calc _ = (96 * ((k : ℝ) / ((k : ℝ) - 2)) ^ 2 * (Real.log (Real.sqrt n) / Real.sqrt n) +
        8 * ((1 + 3 * Real.log (Real.sqrt n)) / Real.sqrt n)) * ((Δs i₁) ^ 2 / (n : ℝ)) := by ring
    _ ≤ 154 * ((Δs i₁) ^ 2 / (n : ℝ)) := mul_le_mul_of_nonneg_right h12 (by positivity)
    _ = 154 * (Δs i₁) ^ 2 / (n : ℝ) := by ring

/-- Appendix A base-case (`t = 1`) MSE and squared-bias bounds for `chainMRRev`. -/
theorem chainMR_alpha_beta_base {n d' k : ℕ} [NeZero k] (hn : 1 ≤ n) (hd' : 1 ≤ d') (hk : 4 ≤ k)
    {W : Matrix (Fin d') (Fin d') ℝ} (hW : W.IsHadamard)
    {x y : Fin n → EuclideanSpace ℝ (Fin d')} {Δs : Fin n → ℝ} {Δc : Fin n → Fin n → ℝ}
    (hxy : ValidDistances x y Δs Δc) (i₁ : Fin n) :
    let Δs' := fun a ↦ chainSideParam n d' (Δs a)
    let Δc' := fun a b ↦ chainEdgeParam n d' (Δc a b)
    let P := (rademacherSignMeasure d').prod unitIntervalMeasure
    ∫ p : (Fin d' → ℝ) × ℝ, ‖chainMRRev k W Δs' Δc' x y p.1 p.2 [i₁] - x i₁‖ ^ 2 ∂P ≤
        24 * (Δs i₁) ^ 2 * Real.log (Real.sqrt n) / ((k : ℝ) - 2) ^ 2 +
          154 * (Δs i₁) ^ 2 / (n : ℝ) ∧
      ‖(∫ p : (Fin d' → ℝ) × ℝ, chainMRRev k W Δs' Δc' x y p.1 p.2 [i₁] ∂P) - x i₁‖ ^ 2 ≤
        154 * (Δs i₁) ^ 2 / (n : ℝ) := by
  intro Δs' Δc' P
  have hΔs'_nn : ∀ i, 0 ≤ Δs' i := fun i ↦ chainSideParam_nonneg n d' (Δs i)
  have hΔc'_nn : ∀ a b, 0 ≤ Δc' a b := fun a b ↦ chainEdgeParam_nonneg n d' (Δc a b)
  have hbad := bad_base_integral_le (k := k) hn hd' hk hW hxy i₁
  have hgood := good_event_sum_le (k := k) hn hd' hk hW x y Δs Δc hxy.nonneg_side hxy.nonneg_pair
    [i₁] (List.cons_ne_nil i₁ [])
  simp only [List.length_cons, List.length_nil, zero_add, Nat.cast_one, mul_one,
    revChainWeight_singleton, List.head_cons] at hgood
  have hmse : ∫ p, ‖chainMRRev k W Δs' Δc' x y p.1 p.2 [i₁] - x i₁‖ ^ 2 ∂P ≤
      24 * (Δs i₁) ^ 2 * Real.log (Real.sqrt n) / ((k : ℝ) - 2) ^ 2 +
        154 * (Δs i₁) ^ 2 / (n : ℝ) := by
    rw [mse_eq_sum_good_add_bad hW Δs' Δc' x y [i₁] i₁]
    exact add_le_add hgood hbad
  exact ⟨hmse, (sq_bias_le_sum_bad_integral hk hW hΔs'_nn hΔc'_nn x y [i₁]
    (List.cons_ne_nil i₁ [])).trans hbad⟩

private theorem bad_step_integral_le {n d' k : ℕ} [NeZero k] (hn : 1 ≤ n) (hd' : 1 ≤ d')
    (hk : 4 ≤ k) {W : Matrix (Fin d') (Fin d') ℝ} (hW : W.IsHadamard)
    {x y : Fin n → EuclideanSpace ℝ (Fin d')} {Δs : Fin n → ℝ} {Δc : Fin n → Fin n → ℝ}
    (hxy : ValidDistances x y Δs Δc) (i_t i_prev : Fin n) (rest : List (Fin n)) :
    let revNodes := i_t :: i_prev :: rest
    let Δs' := fun a ↦ chainSideParam n d' (Δs a)
    let Δc' := fun a b ↦ chainEdgeParam n d' (Δc a b)
    let A := revChainWeight (fun a ↦ (Δs a) ^ 2) (fun a b ↦ (Δc a b) ^ 2) revNodes
    let P := (rademacherSignMeasure d').prod unitIntervalMeasure
    ∑ j : Fin d', ∫ s, (revChainBadEvent W Δs' Δc' x y j revNodes).indicator
      (fun s ↦ ∫ u, hadamardRotate W s
        (chainMRRev k W Δs' Δc' x y s u revNodes - x i_t) j ^ 2 ∂unitIntervalMeasure) s
      ∂rademacherSignMeasure d' ≤
      chainCoeffC revNodes.length n * (A + (Δc i_prev i_t) ^ 2) / (n : ℝ) +
        3 * ∫ p : (Fin d' → ℝ) × ℝ,
          ‖chainMRRev k W Δs' Δc' x y p.1 p.2 (i_prev :: rest) - x i_prev‖ ^ 2 ∂P := by
  intro revNodes Δs' Δc' A P
  have hn_pos : (0 : ℝ) < n := by positivity
  have hd'_pos : (0 : ℝ) < d' := by positivity
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hk2_pos : (0 : ℝ) < (k : ℝ) - 2 := by linarith
  have hΔs'_nn : ∀ i, 0 ≤ Δs' i := fun i ↦ chainSideParam_nonneg n d' (Δs i)
  have hΔc'_nn : ∀ a b, 0 ≤ Δc' a b := fun a b ↦ chainEdgeParam_nonneg n d' (Δc a b)
  set w := revChainWeight Δs' Δc' revNodes
  set ε := chainEpsParam k w
  have hε_nn : 0 ≤ ε := chainEpsParam_nonneg (by omega) (revChainWeight_nonneg hΔs'_nn hΔc'_nn _)
  set t : ℕ := revNodes.length
  let cur := chainMRRev k W Δs' Δc' x y
  let prev := fun s u ↦ chainMRRev k W Δs' Δc' x y s u (i_prev :: rest)
  have hj_le : ∀ j : Fin d',
      ∫ s, (revChainBadEvent W Δs' Δc' x y j revNodes).indicator
        (fun s ↦ ∫ u, hadamardRotate W s (cur s u revNodes - x i_t) j ^ 2
          ∂unitIntervalMeasure) s ∂rademacherSignMeasure d' ≤
        6 * (t : ℝ) * (k : ℝ) ^ 2 * ε ^ 2 * (n : ℝ) ^ (-(3 : ℝ) / 2) +
          3 * ∫ s, ∫ u, hadamardRotate W s (prev s u - x i_prev) j ^ 2
            ∂unitIntervalMeasure ∂rademacherSignMeasure d' +
          3 * ∫ s, hadamardRotate W s (x i_t - x i_prev) j ^ 2 ∂rademacherSignMeasure d' +
          6 * (2 * ((Δc i_prev i_t) ^ 2 / (d' : ℝ)) + Δc' i_prev i_t ^ 2) *
            (n : ℝ) ^ (-(3 : ℝ) / 2) := fun j ↦ by
    let B := revChainBadEvent W Δs' Δc' x y j revNodes
    let E : Set (Fin d' → ℝ) :=
      {s | Δc' i_prev i_t < |hadamardRotate W s (x i_t - x i_prev) j|}
    have hB := measurableSet_revChainBadEvent W Δs' Δc' x y j revNodes
    have hZ_meas : Measurable (fun s ↦ hadamardRotate W s (x i_t - x i_prev) j) :=
      measurable_hadamardRotate_coord_comp W measurable_id measurable_const j
    have hE : MeasurableSet E :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp hZ_meas)
    have hZ_sg := hasSubgaussianMGF_hadamardRotate_coord hW (x i_t - x i_prev) j
    have hint1 : Integrable (B.indicator fun _ ↦ 3 * ((k : ℝ) * ε) ^ 2)
        (rademacherSignMeasure d') := (integrable_const _).indicator hB
    have hint2 : Integrable (fun s ↦ 3 * ∫ u, hadamardRotate W s (prev s u - x i_prev) j ^ 2
        ∂unitIntervalMeasure) (rademacherSignMeasure d') :=
      (integrable_bad_coord_sq_s (k :=
        k) hW Δs' Δc' x y (i_prev :: rest) i_prev B hB j).1.const_mul 3
    have hint3 : Integrable (fun s ↦ 3 * hadamardRotate W s (x i_t - x i_prev) j ^ 2)
        (rademacherSignMeasure d') := (hZ_sg.memLp 2).integrable_sq.const_mul 3
    have hint4 : Integrable (fun s ↦ 3 * (hadamardRotate W s (x i_t - x i_prev) j ^ 2 *
        if Δc' i_prev i_t < |hadamardRotate W s (x i_t - x i_prev) j| then (1 : ℝ) else 0))
        (rademacherSignMeasure d') :=
      ((hZ_sg.memLp 2).integrable_sq.mono (((hZ_meas.pow_const 2).mul (Measurable.ite hE
        measurable_const measurable_const)).aestronglyMeasurable) (ae_of_all _ fun s ↦ by
          dsimp only [Pi.mul_apply]
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (by split_ifs <;> norm_num)),
            Real.norm_of_nonneg (sq_nonneg _)]
          split_ifs <;> simp [sq_nonneg])).const_mul 3
    have hmono := integral_mono_ae
      (integrable_bad_coord_sq_s (k := k) hW Δs' Δc' x y revNodes i_t B hB j).2
      (((hint1.add hint2).add hint3).add hint4) ?_
    · dsimp only [Pi.add_apply] at hmono
      rw [integral_add (f := fun s ↦ B.indicator (fun _ ↦ 3 * ((k : ℝ) * ε) ^ 2) s +
            3 * ∫ u, hadamardRotate W s (prev s u - x i_prev) j ^ 2 ∂unitIntervalMeasure +
            3 * hadamardRotate W s (x i_t - x i_prev) j ^ 2)
          (g := fun s ↦ 3 * (hadamardRotate W s (x i_t - x i_prev) j ^ 2 *
            if Δc' i_prev i_t < |hadamardRotate W s (x i_t - x i_prev) j| then (1 : ℝ) else 0))
          ((hint1.add hint2).add hint3) hint4,
        integral_add (f := fun s ↦ B.indicator (fun _ ↦ 3 * ((k : ℝ) * ε) ^ 2) s +
            3 * ∫ u, hadamardRotate W s (prev s u - x i_prev) j ^ 2 ∂unitIntervalMeasure)
          (g := fun s ↦ 3 * hadamardRotate W s (x i_t - x i_prev) j ^ 2)
          (hint1.add hint2) hint3,
        integral_add (f := B.indicator fun _ ↦ 3 * ((k : ℝ) * ε) ^ 2)
          (g := fun s ↦ 3 * ∫ u, hadamardRotate W s (prev s u -
            x i_prev) j ^ 2 ∂unitIntervalMeasure)
          hint1 hint2,
        integral_indicator hB (f := fun _ ↦ 3 * ((k : ℝ) * ε) ^ 2),
        setIntegral_const, smul_eq_mul,
        integral_const_mul, integral_const_mul, integral_const_mul] at hmono
      have hb_prob := chain_union_tail_bound hn hW hxy j revNodes
      have ht := chainMRRev_tail_edge_le hn hd' hW (hxy.nonneg_pair i_prev i_t)
        (by rw [norm_sub_rev]; exact hxy.pair_le i_prev i_t) j
      dsimp only [chainEdgeParam_def] at ht
      have h1 : (rademacherSignMeasure d').real B * (3 * ((k : ℝ) * ε) ^ 2) ≤
          6 * (t : ℝ) * (k : ℝ) ^ 2 * ε ^ 2 * (n : ℝ) ^ (-(3 : ℝ) / 2) :=
        (mul_le_mul_of_nonneg_right hb_prob (by positivity)).trans_eq (by ring)
      have h4 : 3 * ∫ s, hadamardRotate W s (x i_t - x i_prev) j ^ 2 *
            (if Δc' i_prev i_t < |hadamardRotate W s (x i_t - x i_prev) j| then 1 else 0)
            ∂rademacherSignMeasure d' ≤
          6 * (2 * ((Δc i_prev i_t) ^ 2 / (d' : ℝ)) + Δc' i_prev i_t ^ 2) *
            (n : ℝ) ^ (-(3 : ℝ) / 2) := by
        simpa only [Δc'] using
          (mul_le_mul_of_nonneg_left ht.2 (by norm_num : (0 : ℝ) ≤ 3)).trans_eq (by ring)
      linarith
    · filter_upwards [ae_sign_rademacherSignMeasure d'] with s hs
      have hu2 := (integrable_chainMRRev_u (k := k) hW Δs' Δc' x y (i_prev :: rest) i_prev hs).2 j
      have hpt_u : ∫ u, hadamardRotate W s (cur s u revNodes - x i_t) j ^ 2
            ∂unitIntervalMeasure ≤
          3 * ((k : ℝ) * ε) ^ 2 +
            3 * ∫ u, hadamardRotate W s (prev s u - x i_prev) j ^ 2 ∂unitIntervalMeasure +
            3 * hadamardRotate W s (x i_t - x i_prev) j ^ 2 := by
        have hrhs : 3 * ((k : ℝ) * ε) ^ 2 +
            3 * ∫ u, hadamardRotate W s (prev s u - x i_prev) j ^ 2 ∂unitIntervalMeasure +
            3 * hadamardRotate W s (x i_t - x i_prev) j ^ 2 =
            ∫ u, (3 * ((k : ℝ) * ε) ^ 2 +
              3 * hadamardRotate W s (prev s u - x i_prev) j ^ 2 +
              3 * hadamardRotate W s (x i_t - x i_prev) j ^ 2) ∂unitIntervalMeasure := by
          rw [integral_add (f := fun u ↦ 3 * ((k : ℝ) * ε) ^ 2 +
                3 * hadamardRotate W s (prev s u - x i_prev) j ^ 2)
              (g := fun _ ↦ 3 * hadamardRotate W s (x i_t - x i_prev) j ^ 2)
              ((integrable_const _).add (hu2.const_mul 3)) (integrable_const _),
            integral_add (f := fun _ ↦ 3 * ((k : ℝ) * ε) ^ 2)
              (g := fun u ↦ 3 * hadamardRotate W s (prev s u - x i_prev) j ^ 2)
              (integrable_const _) (hu2.const_mul 3),
            integral_const_mul (r := (3 : ℝ))
              (f := fun u ↦ hadamardRotate W s (prev s u - x i_prev) j ^ 2),
            integral_const, integral_const, probReal_univ, one_smul, one_smul]
        rw [hrhs]
        refine integral_mono ((integrable_chainMRRev_u (k := k) hW Δs' Δc' x y revNodes i_t hs).2 j)
          (((integrable_const _).add (hu2.const_mul 3)).add (integrable_const _)) fun u ↦ ?_
        set d1 := hadamardRotate W s (cur s u revNodes) j - hadamardRotate W s (prev s u) j
        set d2 := hadamardRotate W s (prev s u - x i_prev) j
        set d3 := hadamardRotate W s (x i_t - x i_prev) j
        have hd1 : d1 ^ 2 ≤ ((k : ℝ) * ε) ^ 2 := by
          dsimp [d1, cur, prev]
          rw [chainMRRev_cons_cons, hadamardRotate_rotatedModuloVec k ε hW hs]
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_moduloQuantize_sub_h_le_mul k hε_nn _ _ u) 2
        have hsum_eq : hadamardRotate W s (cur s u revNodes - x i_t) j = d1 + d2 - d3 := by
          dsimp [d1, d2, d3]; rw [hadamardRotate_sub, hadamardRotate_sub, hadamardRotate_sub]
          simp only [PiLp.sub_apply]; ring
        rw [hsum_eq]
        nlinarith [sq_nonneg (d1 - d2), sq_nonneg (d2 + d3), sq_nonneg (d1 + d3)]
      by_cases hbad : s ∈ B
      · rw [Set.indicator_of_mem hbad]
        dsimp only [Pi.add_apply]
        rw [Set.indicator_of_mem hbad]
        by_cases hE_mem : s ∈ E
        · have hif : (if Δc' i_prev i_t < |hadamardRotate W s (x i_t - x i_prev) j|
              then (1 : ℝ) else 0) = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hE_mem h
          rw [hif, mul_one]
          linarith [sq_nonneg (hadamardRotate W s (x i_t - x i_prev) j)]
        · have hif : (if Δc' i_prev i_t < |hadamardRotate W s (x i_t - x i_prev) j|
              then (1 : ℝ) else 0) = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hE_mem
          rw [hif, mul_zero, mul_zero, add_zero]
          exact hpt_u
      · rw [Set.indicator_of_notMem hbad]
        dsimp only [Pi.add_apply]
        rw [Set.indicator_of_notMem hbad, zero_add]
        have h2nn : 0 ≤ 3 * ∫ u, hadamardRotate W s (prev s u - x i_prev) j ^ 2
            ∂unitIntervalMeasure :=
          mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)
        have h3nn : 0 ≤ 3 * hadamardRotate W s (x i_t - x i_prev) j ^ 2 := by positivity
        have h4nn : 0 ≤ 3 * (hadamardRotate W s (x i_t - x i_prev) j ^ 2 *
            if Δc' i_prev i_t < |hadamardRotate W s (x i_t - x i_prev) j| then 1 else 0) :=
          mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (by split_ifs <;> norm_num))
        linarith
  have hsum_bd := Finset.sum_le_sum (s := Finset.univ) fun (j : Fin d') _ ↦ hj_le j
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum_bd
  dsimp only [cur, prev] at hsum_bd
  have hw2 : w ^ 2 ≤ (t : ℝ) * (6 * (Real.log (Real.sqrt n) / (d' : ℝ)) * A) :=
    (revChainWeight_sq_le Δs' Δc' revNodes).trans_eq
      (congrArg ((t : ℝ) * ·) (revChainWeight_sq_param_eq hn hd' Δs Δc revNodes))
  have hterm1 : (d' : ℝ) * (6 * (t : ℝ) * (k : ℝ) ^ 2 * ε ^ 2 * (n : ℝ) ^ (-(3 : ℝ) / 2)) ≤
      chainCoeffC t n * A / (n : ℝ) := by
    have hε2 : ε ^ 2 ≤ 24 * (t : ℝ) * (Real.log (Real.sqrt n) / (d' : ℝ)) * A /
        ((k : ℝ) - 2) ^ 2 := by
      dsimp only [ε]; rw [chainEpsParam_def, div_pow, mul_pow]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw2 (by norm_num))
        (sq_nonneg _)).trans_eq (by ring)
    have hstep : (d' : ℝ) * (6 * (t : ℝ) * (k : ℝ) ^ 2 * ε ^ 2 * (n : ℝ) ^ (-(3 : ℝ) / 2)) ≤
        144 * (t : ℝ) ^ 2 * ((k : ℝ) / ((k : ℝ) - 2)) ^ 2 *
          (Real.log (Real.sqrt n) / Real.sqrt n) * A / (n : ℝ) := by
      have hm : (d' : ℝ) * (6 * (t : ℝ) * (k : ℝ) ^ 2 * ε ^ 2 * (n : ℝ) ^ (-(3 : ℝ) / 2)) ≤
          (d' : ℝ) * (6 * (t : ℝ) * (k : ℝ) ^ 2 *
            (24 * (t : ℝ) * (Real.log (Real.sqrt n) / (d' : ℝ)) * A / ((k : ℝ) - 2) ^ 2) *
            (n : ℝ) ^ (-(3 : ℝ) / 2)) := by
        gcongr
      refine hm.trans_eq ?_
      rw [mul_assoc _ _ ((n : ℝ) ^ (-(3 : ℝ) / 2)), mul_rpow_neg_three_halves hn]
      field_simp [hd'_pos.ne', hk2_pos.ne']; ring
    have hkr : ((k : ℝ) / ((k : ℝ) - 2)) ^ 2 ≤ 4 := by
      have hdiv : (k : ℝ) / ((k : ℝ) - 2) ≤ 2 := (div_le_iff₀ hk2_pos).mpr (by linarith)
      have hnn : 0 ≤ (k : ℝ) / ((k : ℝ) - 2) := div_nonneg (by linarith) hk2_pos.le
      nlinarith
    have hcoeff : 144 * (t : ℝ) ^ 2 * ((k : ℝ) / ((k : ℝ) - 2)) ^ 2 *
        (Real.log (Real.sqrt n) / Real.sqrt n) ≤ 576 * (t : ℝ) ^ 2 / Real.exp 1 := by
      have hlog_nn : 0 ≤ Real.log (Real.sqrt n) := Real.log_nonneg (by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn))
      calc _ ≤ 144 * (t : ℝ) ^ 2 * 4 * (1 / Real.exp 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hkr (by positivity)) (log_sqrt_div_sqrt_le hn)
              (div_nonneg hlog_nn (Real.sqrt_nonneg _)) (by positivity)
        _ = 576 * (t : ℝ) ^ 2 / Real.exp 1 := by ring
    have hAnn : 0 ≤ A := revChainWeight_nonneg (fun _ ↦ sq_nonneg _) (fun _ _ ↦ sq_nonneg _) _
    calc _ ≤ 576 * (t : ℝ) ^ 2 / Real.exp 1 * A / (n : ℝ) :=
          hstep.trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcoeff hAnn) hn_pos.le)
      _ ≤ chainCoeffC t n * A / (n : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by rw [chainCoeffC_def]; exact le_max_left _ _) hAnn) hn_pos.le
  have hterm2 : (∑ j : Fin d', 3 * ∫ s, ∫ u,
        hadamardRotate W s (chainMRRev k W Δs' Δc' x y s u (i_prev :: rest) - x i_prev) j ^ 2
        ∂unitIntervalMeasure ∂rademacherSignMeasure d') =
      3 * ∫ p : (Fin d' → ℝ) × ℝ,
        ‖chainMRRev k W Δs' Δc' x y p.1 p.2 (i_prev :: rest) - x i_prev‖ ^ 2 ∂P := by
    rw [← Finset.mul_sum]
    congr 1
    have hint_j : ∀ j : Fin d', Integrable (fun s ↦ ∫ u, hadamardRotate W s
        (chainMRRev k W Δs' Δc' x y s u (i_prev :: rest) - x i_prev) j ^ 2 ∂unitIntervalMeasure)
        (rademacherSignMeasure d') := fun j ↦
      (integrable_bad_coord_sq_s (k := k) hW Δs' Δc' x y (i_prev :: rest) i_prev Set.univ
        MeasurableSet.univ j).1
    rw [← integral_finsetSum _ fun j _ ↦ hint_j j]
    obtain ⟨_, hsq_prev, _⟩ :=
      integrable_chainMRRev_err (k := k) hW Δs' Δc' x y (i_prev :: rest) i_prev
    rw [integral_prod (fun p : (Fin d' → ℝ) × ℝ ↦
        ‖chainMRRev k W Δs' Δc' x y p.1 p.2 (i_prev :: rest) - x i_prev‖ ^ 2) hsq_prev]
    refine integral_congr_ae ?_
    filter_upwards [ae_sign_rademacherSignMeasure d'] with s hs
    have hpt : (fun u ↦ ‖chainMRRev k W Δs' Δc' x y s u (i_prev :: rest) - x i_prev‖ ^ 2) =
        fun u ↦ ∑ j : Fin d', hadamardRotate W s
          (chainMRRev k W Δs' Δc' x y s u (i_prev :: rest) - x i_prev) j ^ 2 := funext fun u ↦ by
      rw [← norm_hadamardRotate hW hs, EuclideanSpace.real_norm_sq_eq]
    rw [hpt, integral_finsetSum _ fun j _ ↦
      (integrable_chainMRRev_u (k := k) hW Δs' Δc' x y (i_prev :: rest) i_prev hs).2 j]
  have hterm3 : (∑ j : Fin d', 3 * ∫ s, hadamardRotate W s (x i_t - x i_prev) j ^ 2
        ∂rademacherSignMeasure d') ≤ 3 * (Δc i_prev i_t) ^ 2 := by
    have hint_j : ∀ j : Fin d', Integrable (fun s ↦ hadamardRotate W s (x i_t - x i_prev) j ^ 2)
        (rademacherSignMeasure d') := fun j ↦
      (hasSubgaussianMGF_hadamardRotate_coord hW (x i_t - x i_prev) j).memLp 2 |>.integrable_sq
    rw [← Finset.mul_sum, ← integral_finsetSum _ fun j _ ↦ hint_j j]
    have hae : (fun s ↦ ∑ j : Fin d', hadamardRotate W s (x i_t - x i_prev) j ^ 2) =ᵐ[
        rademacherSignMeasure d'] fun _ ↦ ‖x i_t - x i_prev‖ ^ 2 := by
      filter_upwards [ae_sign_rademacherSignMeasure d'] with s hs
      rw [← EuclideanSpace.real_norm_sq_eq, norm_hadamardRotate hW hs]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (by rw [norm_sub_rev]; exact hxy.pair_le i_prev i_t) 2) (by norm_num)
  have hterm4 : (d' : ℝ) * (6 * (2 * ((Δc i_prev i_t) ^ 2 / (d' : ℝ)) + Δc' i_prev i_t ^ 2) *
        (n : ℝ) ^ (-(3 : ℝ) / 2)) ≤
      (36 / Real.exp ((2 : ℝ) / 3)) * (Δc i_prev i_t) ^ 2 / (n : ℝ) := by
    have hΔ'sq : Δc' i_prev i_t ^ 2 =
        6 * ((Δc i_prev i_t) ^ 2 / (d' : ℝ)) * Real.log (Real.sqrt n) :=
      chainEdgeParam_sq hn d' (Δc i_prev i_t)
    rw [hΔ'sq, ← mul_assoc, mul_rpow_neg_three_halves hn]
    have heq : (d' : ℝ) * (6 * (2 * ((Δc i_prev i_t) ^ 2 / (d' : ℝ)) +
        6 * ((Δc i_prev i_t) ^ 2 / (d' : ℝ)) * Real.log (Real.sqrt n))) /
        Real.sqrt n / (n : ℝ) =
        12 * ((1 + 3 * Real.log (Real.sqrt n)) / Real.sqrt n) *
          ((Δc i_prev i_t) ^ 2 / (n : ℝ)) := by
      field_simp [hd'_pos.ne']; ring
    rw [heq]
    calc _ ≤ 12 * (3 / Real.exp ((2 : ℝ) / 3)) * ((Δc i_prev i_t) ^ 2 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (one_add_three_log_sqrt_div_sqrt_le hn) (by norm_num)) (by positivity)
      _ = (36 / Real.exp ((2 : ℝ) / 3)) * (Δc i_prev i_t) ^ 2 / (n : ℝ) := by ring
  have hterm34 : 3 * (Δc i_prev i_t) ^ 2 +
      (36 / Real.exp ((2 : ℝ) / 3)) * (Δc i_prev i_t) ^ 2 / (n : ℝ) ≤
      chainCoeffC t n * (Δc i_prev i_t) ^ 2 / (n : ℝ) := by
    rw [show 3 * (Δc i_prev i_t) ^ 2 +
        (36 / Real.exp ((2 : ℝ) / 3)) * (Δc i_prev i_t) ^ 2 / (n : ℝ) =
        (3 * (n : ℝ) + 36 / Real.exp ((2 : ℝ) / 3)) * (Δc i_prev i_t) ^ 2 / (n : ℝ) by
      field_simp [hn_pos.ne']]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by rw [chainCoeffC_def]; exact le_max_right _ _) (sq_nonneg _))
      hn_pos.le
  calc _ ≤ chainCoeffC t n * A / (n : ℝ) +
        3 * ∫ p : (Fin d' → ℝ) × ℝ,
          ‖chainMRRev k W Δs' Δc' x y p.1 p.2 (i_prev :: rest) - x i_prev‖ ^ 2 ∂P +
        3 * (Δc i_prev i_t) ^ 2 +
        (36 / Real.exp ((2 : ℝ) / 3)) * (Δc i_prev i_t) ^ 2 / (n : ℝ) := by
          linarith [hsum_bd, hterm1, hterm2, hterm3, hterm4]
    _ ≤ chainCoeffC t n * A / (n : ℝ) + chainCoeffC t n * (Δc i_prev i_t) ^ 2 / (n : ℝ) +
        3 * ∫ p : (Fin d' → ℝ) × ℝ,
          ‖chainMRRev k W Δs' Δc' x y p.1 p.2 (i_prev :: rest) - x i_prev‖ ^ 2 ∂P := by
          linarith [hterm34]
    _ = chainCoeffC t n * (A + (Δc i_prev i_t) ^ 2) / (n : ℝ) +
        3 * ∫ p : (Fin d' → ℝ) × ℝ,
          ‖chainMRRev k W Δs' Δc' x y p.1 p.2 (i_prev :: rest) - x i_prev‖ ^ 2 ∂P := by ring

/-- Appendix A recursive step (`\eqref{a1}` and `\eqref{b1}`) for `chainMRRev` when `t > 1`. -/
theorem chainMR_alpha_beta_step {n d' k : ℕ} [NeZero k] (hn : 1 ≤ n) (hd' : 1 ≤ d') (hk : 4 ≤ k)
    {W : Matrix (Fin d') (Fin d') ℝ} (hW : W.IsHadamard)
    {x y : Fin n → EuclideanSpace ℝ (Fin d')} {Δs : Fin n → ℝ} {Δc : Fin n → Fin n → ℝ}
    (hxy : ValidDistances x y Δs Δc) (i_t i_prev : Fin n) (rest : List (Fin n)) :
    let revNodes := i_t :: i_prev :: rest
    let Δs' := fun a ↦ chainSideParam n d' (Δs a)
    let Δc' := fun a b ↦ chainEdgeParam n d' (Δc a b)
    let A := revChainWeight (fun a ↦ (Δs a) ^ 2) (fun a b ↦ (Δc a b) ^ 2) revNodes
    let P := (rademacherSignMeasure d').prod unitIntervalMeasure
    ∫ p : (Fin d' → ℝ) × ℝ, ‖chainMRRev k W Δs' Δc' x y p.1 p.2 revNodes - x i_t‖ ^ 2 ∂P ≤
        24 * (revNodes.length : ℝ) * A * Real.log (Real.sqrt n) / ((k : ℝ) - 2) ^ 2 +
          chainCoeffC revNodes.length n * (A + (Δc i_prev i_t) ^ 2) / (n : ℝ) +
          3 * ∫ p : (Fin d' → ℝ) × ℝ,
            ‖chainMRRev k W Δs' Δc' x y p.1 p.2 (i_prev :: rest) - x i_prev‖ ^ 2 ∂P ∧
      ‖(∫ p : (Fin d' → ℝ) × ℝ,
          chainMRRev k W Δs' Δc' x y p.1 p.2 revNodes ∂P) - x i_t‖ ^ 2 ≤
        chainCoeffC revNodes.length n * (A + (Δc i_prev i_t) ^ 2) / (n : ℝ) +
          3 * ∫ p : (Fin d' → ℝ) × ℝ,
            ‖chainMRRev k W Δs' Δc' x y p.1 p.2 (i_prev :: rest) - x i_prev‖ ^ 2 ∂P := by
  intro revNodes Δs' Δc' A P
  have hΔs'_nn : ∀ i, 0 ≤ Δs' i := fun i ↦ chainSideParam_nonneg n d' (Δs i)
  have hΔc'_nn : ∀ a b, 0 ≤ Δc' a b := fun a b ↦ chainEdgeParam_nonneg n d' (Δc a b)
  have hbad := bad_step_integral_le (k := k) hn hd' hk hW hxy i_t i_prev rest
  have hgood := good_event_sum_le (k := k) hn hd' hk hW x y Δs Δc hxy.nonneg_side hxy.nonneg_pair
    revNodes (List.cons_ne_nil i_t _)
  have hmse : ∫ p, ‖chainMRRev k W Δs' Δc' x y p.1 p.2 revNodes - x i_t‖ ^ 2 ∂P ≤
      24 * (revNodes.length : ℝ) * A * Real.log (Real.sqrt n) / ((k : ℝ) - 2) ^ 2 +
        chainCoeffC revNodes.length n * (A + (Δc i_prev i_t) ^ 2) / (n : ℝ) +
        3 * ∫ p, ‖chainMRRev k W Δs' Δc' x y p.1 p.2 (i_prev :: rest) - x i_prev‖ ^ 2 ∂P := by
    rw [mse_eq_sum_good_add_bad hW Δs' Δc' x y revNodes i_t]
    dsimp only [revNodes, Δs', Δc', A, P, List.head_cons] at hbad hgood ⊢
    linarith
  have hbias : ‖(∫ p, chainMRRev k W Δs' Δc' x y p.1 p.2 revNodes ∂P) - x i_t‖ ^ 2 ≤
      chainCoeffC revNodes.length n * (A + (Δc i_prev i_t) ^ 2) / (n : ℝ) +
        3 * ∫ p, ‖chainMRRev k W Δs' Δc' x y p.1 p.2 (i_prev :: rest) - x i_prev‖ ^ 2 ∂P := by
    refine (sq_bias_le_sum_bad_integral hk hW hΔs'_nn hΔc'_nn x y revNodes
      (List.cons_ne_nil i_t _)).trans ?_
    dsimp only [revNodes, Δs', Δc', A, P, List.head_cons] at hbad ⊢
    exact hbad
  exact ⟨hmse, hbias⟩


end Papers.arxiv_2102_02525
