module

public import Papers.arxiv_2112_15486.ConsensusStability

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Uniform Stability and Generalization Bound for DFedAvgM

Formalizes the single-round coupling recurrence, Gronwall unrolling, and main uniform stability
and generalization theorem (Theorem 2.5) of Decentralized Federated Averaging with Momentum
(`DFedAvgM`) from Yifan Hua, Kevin Miller, Andrea L. Bertozzi, Chen Qian, and Bao Wang,
*"Efficient and Reliable Overlay Networks for Decentralized Federated Learning"*
(`arXiv:2112.15486v1`, `CC0 1.0`, `main.tex`, Section 2.2 and
Appendix A, lines 308–328 and 728–921), building on Lemmas A.1–A.2 in
`Papers.«arxiv-2112.15486».ConsensusStability`:

1. **Single-round coupling recurrence**: conditional expectation coupling across rounds
   $t_0 \le t < T$ (`expected_coupling_step_le`, `expected_coupling_step_stepsize_le`) using the
   repaired step-size convolution bound `repairedStepConst`.
2. **Integral-comparison Gronwall unrolling**: `sum_rpow_neg_succ_le` and
   `unroll_coupling_recurrence`.
3. **Uniform stability, generalization bound, and topology monotonicity (Theorem 2.5)**:
   `repairedStabilityBoundByRound`, closed-form `repairedStabilityBound`, `IsUniformlyStable` for
   `DFedAvgM` (`dfedAvgM_uniform_stability_by_round`, `dfedAvgM_uniform_stability`) and `DFedAvg`
   ($\beta = 0$, `dfedAvg_uniform_stability`), expected generalization error bound
   (`abs_expected_genError_dfedAvgM_le`), and strict monotonicity in
   $\lambda = \mathrm{mixingRate}(M) \in (0, 1)$ (`strictMonoOn_repairedStabilityBound`).

## Source correspondence & errata (`main.tex`, `arXiv:2112.15486v1`)

* **Momentum accumulation factor $(1 - \beta)^{-1}$ and $K^2$ drift factor (lines 771–874)**:
  cumulative momentum weights `momentumWeight K β s` are bounded on $\beta \in [0, 1)$ by
  $(1 - \beta)^{-1}$ rather than $1$, giving effective step-size constant $\tilde{c} =
  c / (1 - \beta)$. In addition, substituting Lemma A.1 ($K \sqrt{N}(\sigma + B) \sum_j
  \eta_{t-j}\lambda^j$) into $(\eta_t L / \sqrt{N}) \sum_{k=0}^{K-1}(\|X^{(t,0)}(I - P)\|_F +
  \|Y^{(t,0)}(I - P)\|_F)$ on line 807 yields $2 \eta_t L K^2 (\sigma + B) \sum_j
  \eta_{t-j}\lambda^j$ (rather than $2 \eta_t L K (\sigma + B)$ on line 822), giving
  $\eta_t L K^2 (\sigma + B)(2 \sum_{j=1}^t \eta_{t-j}\lambda^j + \eta_t)$ and $K(c + 2 C_\lambda)$
  in place of $c K + 2 C_\lambda$.
* **Theorem 2.5 (`\label{thm:main}`, lines 308–328, 728–921)**: replacing the invalid step-size
  convolution bound $C_\lambda / t$ from Lemma A.3 by $c \cdot \mathrm{repairedStepConst}(\lambda) /
  (t + 1)$ replaces $C_\lambda$ by `repairedStepConst λ = 2 λ (2 - λ) / (1 - λ) ^ 2`. Both the
  integer-$t_0$ bound (`repairedStabilityBoundByRound`) and the integer-floor bound at
  $t_0 = \lfloor T^{\alpha / (1 + \alpha)} \alpha^{1 / (1 + \alpha)} \rfloor$
  (`repairedStabilityBoundByRound_floor_le`) are formalized.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace Matrix ENNReal

namespace Papers.arxiv_2112_15486

open MeasureTheory

/-! ### 1. Single-Round Coupling Recurrence -/

section CouplingRecurrence

private lemma norm_dfedAvgMClientState_sub_roundInit_le {V E Ξ : Type*} [Fintype V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} (K : ℕ) (M : Matrix V V ℝ)
    {η : ℕ → ℝ} (hη : ∀ r : ℕ, 0 ≤ η r) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (gradSample : E → Ξ → E) (D : V → Fin n → Ξ) (wInit : V → E)
    (ω : ℕ → V → ℕ → Fin n) (t s : ℕ) (i : V) :
    ‖dfedAvgMClientState K M η β gradSample D wInit ω t s i -
        dfedAvgMRoundInit K M η β gradSample D wInit ω t i‖ ≤
      η t * (1 - β)⁻¹ * ∑ u ∈ Finset.range s,
        ‖gradSample (dfedAvgMClientState K M η β gradSample D wInit ω t u i) (D i (ω t i u))‖ := by
  rw [dfedAvgMClientState_apply, dfedAvgMLocal_sub_init, norm_smul, Real.norm_eq_abs,
    abs_neg, abs_of_nonneg (hη t), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hη t)
  simp only [← dfedAvgMClientState_apply]; refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u _ ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (momentumWeight_nonneg hβ₀ s u)]
  exact mul_le_mul_of_nonneg_right (momentumWeight_le_inv_one_sub hβ₀ hβ₁ s u) (norm_nonneg _)

private lemma expected_sum_norm_gradSample_le {T K n : ℕ} [NeZero n] {V E Ξ : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : Matrix V V ℝ) (η : ℕ → ℝ) (β : ℝ)
    {σ B : ℝ} {gradF : V → E → E} {gradSample : E → Ξ → E} {D : V → Fin n → Ξ}
    (hvar : HasBoundedLocalGradVar σ gradF gradSample D) (hB : HasBoundedLocalGradNorm B gradF)
    (wInit : V → E) (r : Fin T) (s : Fin K) :
    ∫ ξ : SampleSpace T K V n, ∑ i : V,
        ‖gradSample (dfedAvgMClientState K M η β gradSample D wInit (sampleToSeq ξ) r.1 s.1 i)
          (D i (ξ r i s))‖ ∂(uniformSampleMeasure T K V n) ≤ (Fintype.card V : ℝ) * (σ + B) := by
  calc ∫ ξ, ∑ i : V, ‖gradSample
        (dfedAvgMClientState K M η β gradSample D wInit (sampleToSeq ξ) r.1 s.1 i) (D i (ξ r i s))‖
        ∂(uniformSampleMeasure T K V n)
      ≤ ∫ ξ, Real.sqrt (Fintype.card V) * frobeniusNorm (fun i ↦ gradSample
          (dfedAvgMClientState K M η β gradSample D wInit (sampleToSeq ξ) r.1 s.1 i)
          (D i (ξ r i s))) ∂(uniformSampleMeasure T K V n) :=
        integral_mono Integrable.of_finite Integrable.of_finite
          fun _ ↦ sum_norm_le_sqrt_card_mul_frobeniusNorm _
    _ = Real.sqrt (Fintype.card V) * ∫ ξ, frobeniusNorm (fun i ↦ gradSample
          (dfedAvgMClientState K M η β gradSample D wInit (sampleToSeq ξ) r.1 s.1 i)
          (D i (ξ r i s))) ∂(uniformSampleMeasure T K V n) := integral_const_mul _ _
    _ ≤ Real.sqrt (Fintype.card V) * (Real.sqrt (Fintype.card V) * (σ + B)) :=
        mul_le_mul_of_nonneg_left
          (expected_frobeniusNorm_gradSample_le M η β hvar hB wInit r s) (Real.sqrt_nonneg _)
    _ = (Fintype.card V : ℝ) * (σ + B) := by
        rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]

private lemma expected_norm_gradSample_sub_gradF_mean_le {T K n : ℕ} [NeZero n]
    {V E Ξ : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : Matrix V V ℝ) (η : ℕ → ℝ) (β : ℝ) {σ : ℝ} {gradF : V → E → E}
    {gradSample : E → Ξ → E} {D : V → Fin n → Ξ}
    (hvar : HasBoundedLocalGradVar σ gradF gradSample D)
    (wInit : V → E) (t : Fin T) (iStar : V) (s : Fin K) :
    ∫ ξ : SampleSpace T K V n, ‖gradSample
          (meanClientState (dfedAvgMRoundInit K M η β gradSample D wInit (sampleToSeq ξ) t.1))
          (D iStar (ξ t iStar s)) -
        gradF iStar
          (meanClientState (dfedAvgMRoundInit K M η β gradSample D wInit (sampleToSeq ξ) t.1))‖
      ∂(uniformSampleMeasure T K V n) ≤ σ := by
  let mx : SampleSpace T K V n → E := fun ξ ↦
    meanClientState (dfedAvgMRoundInit K M η β gradSample D wInit (sampleToSeq ξ) t.1)
  let Z : SampleSpace T K V n → ℝ := fun ξ ↦
    ‖gradSample (mx ξ) (D iStar (ξ t iStar s)) - gradF iStar (mx ξ)‖ ^ 2
  have hsq : ∫ ξ, Z ξ ∂(uniformSampleMeasure T K V n) ≤ σ ^ 2 := by
    calc ∫ ξ, Z ξ ∂(uniformSampleMeasure T K V n)
        = ∫ ξ, ((n : ℝ)⁻¹ * ∑ l : Fin n, Z (updateSample ξ t iStar s l))
            ∂(uniformSampleMeasure T K V n) :=
          integral_uniformSampleMeasure_updateSample t iStar s Z
      _ ≤ ∫ _ξ, σ ^ 2 ∂(uniformSampleMeasure T K V n) :=
          integral_mono Integrable.of_finite Integrable.of_finite fun ξ ↦ ?_
      _ = σ ^ 2 := by simp
    have hinner : ∀ l : Fin n, Z (updateSample ξ t iStar s l) =
        ‖gradSample (mx ξ) (D iStar l) - gradF iStar (mx ξ)‖ ^ 2 := by
      intro l; have hround : mx (updateSample ξ t iStar s l) = mx ξ := by
        dsimp only [mx]; congr 1; refine dfedAvgMRoundInit_congr fun t' ht' i' s' hs' ↦ ?_
        congr 1
        rw [sampleToSeq_apply, sampleToSeq_apply]
        simp only [ht'.trans t.2, ↓reduceDIte, hs']
        rw [updateSample_apply]
        split_ifs with h
        · exact False.elim (ht'.ne (congrArg Fin.val h.1))
        · rfl
      dsimp only [Z]
      rw [hround, updateSample_apply_self]
    simp_rw [hinner]; exact hvar.2 iStar (mx ξ)
  calc ∫ ξ, ‖gradSample (mx ξ) (D iStar (ξ t iStar s)) - gradF iStar (mx ξ)‖
        ∂(uniformSampleMeasure T K V n)
      = ∫ ξ, Real.sqrt (Z ξ) ∂(uniformSampleMeasure T K V n) :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ (Real.sqrt_sq (norm_nonneg _)).symm)
    _ ≤ Real.sqrt (∫ ξ, Z ξ ∂(uniformSampleMeasure T K V n)) :=
        integral_sqrt_le_sqrt_integral fun _ ↦ sq_nonneg _
    _ ≤ Real.sqrt (σ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = σ := Real.sqrt_sq hvar.1

private lemma expected_client_drift_sum_le {T K n : ℕ} [NeZero n]
    {V E Ξ : Type*} [Fintype V] [DecidableEq V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : SimpleGraph V} {M : Matrix V V ℝ} (hM : IsMixingMatrix G M)
    {η : ℕ → ℝ} (hη : ∀ r : ℕ, 0 ≤ η r) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {σ B : ℝ} {gradF : V → E → E} {gradSample : E → Ξ → E} {D D' : V → Fin n → Ξ}
    (hvar : HasBoundedLocalGradVar σ gradF gradSample D)
    (hvar' : HasBoundedLocalGradVar σ gradF gradSample D') (hB : HasBoundedLocalGradNorm B gradF)
    {wInit : V → E} {w0 : E} (hwInit : ∀ i : V, wInit i = w0) {t : ℕ} (htT : t < T) :
    ∫ ξ : SampleSpace T K V n, ∑ s ∈ Finset.range K, ∑ i : V,
        (‖dfedAvgMClientState K M η β gradSample D wInit (sampleToSeq ξ) t s i -
            meanClientState (dfedAvgMRoundInit K M η β gradSample D wInit (sampleToSeq ξ) t)‖ +
          ‖dfedAvgMClientState K M η β gradSample D' wInit (sampleToSeq ξ) t s i -
            meanClientState (dfedAvgMRoundInit K M η β gradSample D' wInit (sampleToSeq ξ) t)‖)
      ∂(uniformSampleMeasure T K V n) ≤
    (Fintype.card V : ℝ) * (K : ℝ) ^ 2 * (1 - β)⁻¹ * (σ + B) *
      (2 * ∑ j ∈ Finset.Icc 1 t, η (t - j) * mixingRate M ^ j + η t) := by
  let μ := uniformSampleMeasure T K V n; let X := dfedAvgMRoundInit K M η β gradSample D wInit
  let Y := dfedAvgMRoundInit K M η β gradSample D' wInit
  let Xc := dfedAvgMClientState K M η β gradSample D wInit
  let Yc := dfedAvgMClientState K M η β gradSample D' wInit
  let dX : SampleSpace T K V n → V → E := fun ξ i ↦
    X (sampleToSeq ξ) t i - meanClientState (X (sampleToSeq ξ) t)
  let dY : SampleSpace T K V n → V → E := fun ξ i ↦
    Y (sampleToSeq ξ) t i - meanClientState (Y (sampleToSeq ξ) t)
  let gX : SampleSpace T K V n → ℕ → V → ℝ := fun ξ u i ↦
    ‖gradSample (Xc (sampleToSeq ξ) t u i) (D i (sampleToSeq ξ t i u))‖
  let gY : SampleSpace T K V n → ℕ → V → ℝ := fun ξ u i ↦
    ‖gradSample (Yc (sampleToSeq ξ) t u i) (D' i (sampleToSeq ξ t i u))‖
  have h1β : 0 ≤ (1 - β)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hβ₁.le)
  have hσB : 0 ≤ σ + B := add_nonneg hvar.1 hB.1
  rw [integral_finsetSum (Finset.range K) fun _ _ ↦ Integrable.of_finite]
  have hinner_s : ∀ s ∈ Finset.range K, ∫ ξ, ∑ i : V,
        (‖Xc (sampleToSeq ξ) t s i - meanClientState (X (sampleToSeq ξ) t)‖ +
          ‖Yc (sampleToSeq ξ) t s i - meanClientState (Y (sampleToSeq ξ) t)‖) ∂μ ≤
      2 * (Fintype.card V : ℝ) * (K : ℝ) * (1 - β)⁻¹ * (σ + B) *
          (∑ j ∈ Finset.Icc 1 t, η (t - j) * mixingRate M ^ j) +
        2 * η t * (1 - β)⁻¹ * (s : ℝ) * (Fintype.card V : ℝ) * (σ + B) := by
    intro s hs; have hsK : s < K := Finset.mem_range.mp hs
    have hpt_s : ∀ ξ, ∑ i : V,
        (‖Xc (sampleToSeq ξ) t s i - meanClientState (X (sampleToSeq ξ) t)‖ +
          ‖Yc (sampleToSeq ξ) t s i - meanClientState (Y (sampleToSeq ξ) t)‖) ≤
        Real.sqrt (Fintype.card V) * (frobeniusNorm (dX ξ) + frobeniusNorm (dY ξ)) +
        η t * (1 - β)⁻¹ * ∑ u ∈ Finset.range s, (∑ i : V, gX ξ u i + ∑ i : V, gY ξ u i) := by
      intro ξ; have htri_i : ∀ i : V,
          ‖Xc (sampleToSeq ξ) t s i - meanClientState (X (sampleToSeq ξ) t)‖ +
            ‖Yc (sampleToSeq ξ) t s i - meanClientState (Y (sampleToSeq ξ) t)‖ ≤
          (‖dX ξ i‖ + ‖dY ξ i‖) +
            η t * (1 - β)⁻¹ * ∑ u ∈ Finset.range s, (gX ξ u i + gY ξ u i) := by
        intro i
        have hX_tri := norm_sub_le_norm_sub_add_norm_sub
          (Xc (sampleToSeq ξ) t s i) (X (sampleToSeq ξ) t i) (meanClientState (X (sampleToSeq ξ) t))
        have hY_tri := norm_sub_le_norm_sub_add_norm_sub
          (Yc (sampleToSeq ξ) t s i) (Y (sampleToSeq ξ) t i) (meanClientState (Y (sampleToSeq ξ) t))
        have hX_loc := norm_dfedAvgMClientState_sub_roundInit_le K M hη hβ₀ hβ₁ gradSample D
          wInit (sampleToSeq ξ) t s i
        have hY_loc := norm_dfedAvgMClientState_sub_roundInit_le K M hη hβ₀ hβ₁ gradSample D'
          wInit (sampleToSeq ξ) t s i
        simp only [dX, dY, gX, gY, Finset.sum_add_distrib, mul_add]; linarith
      have hcomm : ∑ i : V, ∑ u ∈ Finset.range s, (gX ξ u i + gY ξ u i) =
          ∑ u ∈ Finset.range s, (∑ i : V, gX ξ u i + ∑ i : V, gY ξ u i) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_add_distrib
      calc ∑ i : V, _ ≤ ∑ i : V, ((‖dX ξ i‖ + ‖dY ξ i‖) +
              η t * (1 - β)⁻¹ * ∑ u ∈ Finset.range s, (gX ξ u i + gY ξ u i)) :=
            Finset.sum_le_sum fun i _ ↦ htri_i i
        _ = (∑ i : V, ‖dX ξ i‖ + ∑ i : V, ‖dY ξ i‖) +
              η t * (1 - β)⁻¹ * ∑ u ∈ Finset.range s, (∑ i : V, gX ξ u i + ∑ i : V, gY ξ u i) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hcomm]; simp only [Finset.sum_add_distrib]
        _ ≤ _ := by
            have hcsX := sum_norm_le_sqrt_card_mul_frobeniusNorm (dX ξ)
            have hcsY := sum_norm_le_sqrt_card_mul_frobeniusNorm (dY ξ)
            linarith
    calc ∫ ξ, _ ∂μ ≤ ∫ ξ, _ ∂μ := integral_mono Integrable.of_finite Integrable.of_finite hpt_s
      _ = Real.sqrt (Fintype.card V) * ((∫ ξ, frobeniusNorm (dX ξ) ∂μ) +
              (∫ ξ, frobeniusNorm (dY ξ) ∂μ)) +
          η t * (1 - β)⁻¹ * ∑ u ∈ Finset.range s,
            ((∫ ξ, ∑ i : V, gX ξ u i ∂μ) + (∫ ξ, ∑ i : V, gY ξ u i ∂μ)) := by
          rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
            integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
            integral_finsetSum (Finset.range s) fun _ _ ↦ Integrable.of_finite]
          congr 2; exact Finset.sum_congr rfl fun _ _ ↦
            integral_add Integrable.of_finite Integrable.of_finite
      _ ≤ Real.sqrt (Fintype.card V) *
            ((K : ℝ) * (1 - β)⁻¹ * Real.sqrt (Fintype.card V) * (σ + B) *
                (∑ j ∈ Finset.Icc 1 t, η (t - j) * mixingRate M ^ j) +
              (K : ℝ) * (1 - β)⁻¹ * Real.sqrt (Fintype.card V) * (σ + B) *
                (∑ j ∈ Finset.Icc 1 t, η (t - j) * mixingRate M ^ j)) +
          η t * (1 - β)⁻¹ * ∑ _u ∈ Finset.range s,
            ((Fintype.card V : ℝ) * (σ + B) + (Fintype.card V : ℝ) * (σ + B)) := by
          refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add
              (expected_frobeniusNorm_dfedAvgMRoundInit_sub_mean_le hM hη hβ₀ hβ₁
                hvar hB hwInit htT.le)
              (expected_frobeniusNorm_dfedAvgMRoundInit_sub_mean_le hM hη hβ₀ hβ₁
                hvar' hB hwInit htT.le)) (Real.sqrt_nonneg _))
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu ↦ ?_) (mul_nonneg (hη t) h1β))
          have huK : u < K := lt_of_lt_of_le (Finset.mem_range.mp hu) hsK.le
          have hseqX : ∀ (ξ : SampleSpace T K V n) (i : V),
              sampleToSeq ξ t i u = ξ ⟨t, htT⟩ i ⟨u, huK⟩ := fun ξ i ↦
            sampleToSeq_fin ξ ⟨t, htT⟩ i ⟨u, huK⟩
          dsimp only [gX, gY]; simp_rw [hseqX]; exact add_le_add
            (expected_sum_norm_gradSample_le M η β hvar hB wInit ⟨t, htT⟩ ⟨u, huK⟩)
            (expected_sum_norm_gradSample_le M η β hvar' hB wInit ⟨t, htT⟩ ⟨u, huK⟩)
      _ = _ := by
          have hsq := Real.mul_self_sqrt (Nat.cast_nonneg (Fintype.card V))
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          calc Real.sqrt (Fintype.card V) * _ + _
              = (Real.sqrt (Fintype.card V) * Real.sqrt (Fintype.card V)) *
                  (2 * (K : ℝ) * (1 - β)⁻¹ * (σ + B) *
                    ∑ j ∈ Finset.Icc 1 t, η (t - j) * mixingRate M ^ j) +
                2 * η t * (1 - β)⁻¹ * (s : ℝ) * (Fintype.card V : ℝ) * (σ + B) := by ring
            _ = _ := by rw [hsq]; ring
  have hsum_s : ∑ s ∈ Finset.range K, (s : ℝ) ≤ (K : ℝ) * (K : ℝ) / 2 := by
    have hreal : ((2 * ∑ s ∈ Finset.range K, s : ℕ) : ℝ) ≤ ((K * K : ℕ) : ℝ) :=
      Nat.cast_le.mpr (by
        rw [mul_comm 2, Finset.sum_range_id_mul_two]; exact Nat.mul_le_mul_left K (Nat.sub_le K 1))
    push_cast at hreal; linarith
  have hpre_nn : 0 ≤ 2 * η t * (1 - β)⁻¹ * (Fintype.card V : ℝ) * (σ + B) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (hη t)) h1β)
      (Nat.cast_nonneg _)) hσB
  calc ∑ s ∈ Finset.range K, _ ≤ ∑ s ∈ Finset.range K, _ := Finset.sum_le_sum hinner_s
    _ = (K : ℝ) * (2 * (Fintype.card V : ℝ) * (K : ℝ) * (1 - β)⁻¹ * (σ + B) *
          (∑ j ∈ Finset.Icc 1 t, η (t - j) * mixingRate M ^ j)) +
        2 * η t * (1 - β)⁻¹ * (Fintype.card V : ℝ) * (σ + B) * ∑ s ∈ Finset.range K, (s : ℝ) := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul,
          ← Finset.mul_sum]; ring
    _ ≤ (K : ℝ) * (2 * (Fintype.card V : ℝ) * (K : ℝ) * (1 - β)⁻¹ * (σ + B) *
          (∑ j ∈ Finset.Icc 1 t, η (t - j) * mixingRate M ^ j)) +
        2 * η t * (1 - β)⁻¹ * (Fintype.card V : ℝ) * (σ + B) * ((K : ℝ) * (K : ℝ) / 2) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hsum_s hpre_nn) _
    _ = _ := by ring

/-- Single-round coupling inequality on `avoidEvent t₀ iStar lStar` for `t < T`. -/
theorem expected_coupling_step_le {T K n : ℕ} [NeZero n]
    {V E Ξ : Type*} [Fintype V] [DecidableEq V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : SimpleGraph V} {M : Matrix V V ℝ} (hM : IsMixingMatrix G M)
    {η : ℕ → ℝ} (hη : ∀ r : ℕ, 0 ≤ η r) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {L σ B : ℝ} {loss : E → Ξ → ℝ} {f : V → E → ℝ} {gradF : V → E → E}
    {gradSample : E → Ξ → E} {D D' : V → Fin n → Ξ}
    (hsmooth : IsPerSampleSmooth L loss gradSample) (hcsmooth : IsClientSmooth L f gradF)
    (hvar : HasBoundedLocalGradVar σ gradF gradSample D)
    (hvar' : HasBoundedLocalGradVar σ gradF gradSample D') (hB : HasBoundedLocalGradNorm B gradF)
    {wInit : V → E} {w0 : E} (hwInit : ∀ i : V, wInit i = w0) {iStar : V} {lStar : Fin n}
    (hdiff : ∀ (i : V) (l : Fin n), (i, l) ≠ (iStar, lStar) → D i l = D' i l)
    {t₀ t : ℕ} (htT : t < T) :
    ∫ ξ in avoidEvent t₀ iStar lStar, ‖meanClientState
          (dfedAvgMRoundInit K M η β gradSample D wInit (sampleToSeq ξ) (t + 1)) -
        meanClientState (dfedAvgMRoundInit K M η β gradSample D' wInit (sampleToSeq ξ) (t + 1))‖
      ∂(uniformSampleMeasure T K V n) ≤
    (1 + η t * L * (K : ℝ) * (1 - β)⁻¹) * ∫ ξ in avoidEvent t₀ iStar lStar, ‖meanClientState
            (dfedAvgMRoundInit K M η β gradSample D wInit (sampleToSeq ξ) t) -
          meanClientState (dfedAvgMRoundInit K M η β gradSample D' wInit (sampleToSeq ξ) t)‖
        ∂(uniformSampleMeasure T K V n) +
    2 * η t * σ * (K : ℝ) * (Fintype.card V : ℝ)⁻¹ * (1 - β)⁻¹ +
    η t * L * (K : ℝ) ^ 2 * (σ + B) * ((1 - β)⁻¹) ^ 2 *
      (2 * ∑ j ∈ Finset.Icc 1 t, η (t - j) * mixingRate M ^ j + η t) := by
  let μ := uniformSampleMeasure T K V n; let E_avoid := avoidEvent (T := T) (K := K) t₀ iStar lStar
  let mx : SampleSpace T K V n → E := fun ξ ↦
    meanClientState (dfedAvgMRoundInit K M η β gradSample D wInit (sampleToSeq ξ) t)
  let my : SampleSpace T K V n → E := fun ξ ↦
    meanClientState (dfedAvgMRoundInit K M η β gradSample D' wInit (sampleToSeq ξ) t)
  let mx1 : SampleSpace T K V n → E := fun ξ ↦
    meanClientState (dfedAvgMRoundInit K M η β gradSample D wInit (sampleToSeq ξ) (t + 1))
  let my1 : SampleSpace T K V n → E := fun ξ ↦
    meanClientState (dfedAvgMRoundInit K M η β gradSample D' wInit (sampleToSeq ξ) (t + 1))
  let xc : SampleSpace T K V n → ℕ → V → E := fun ξ s i ↦
    dfedAvgMClientState K M η β gradSample D wInit (sampleToSeq ξ) t s i
  let yc : SampleSpace T K V n → ℕ → V → E := fun ξ s i ↦
    dfedAvgMClientState K M η β gradSample D' wInit (sampleToSeq ξ) t s i
  have hL : 0 ≤ L := (hcsmooth iStar).nonneg
  have h1β : 0 ≤ (1 - β)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hβ₁.le)
  have hσB : 0 ≤ σ + B := add_nonneg hvar.1 hB.1
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨iStar⟩)
  have hN_inv : 0 ≤ (Fintype.card V : ℝ)⁻¹ := inv_nonneg.mpr hN_pos.le
  let B1 : SampleSpace T K V n → ℝ := fun ξ ↦ η t * L * (Fintype.card V : ℝ)⁻¹ * (1 - β)⁻¹ *
      ∑ s ∈ Finset.range K, ∑ i : V, (‖xc ξ s i - mx ξ‖ + ‖yc ξ s i - my ξ‖)
  let Noise : SampleSpace T K V n → ℝ := fun ξ ↦ η t * (Fintype.card V : ℝ)⁻¹ * (1 - β)⁻¹ *
      ∑ s ∈ (Finset.univ : Finset (Fin K)),
        (‖gradSample (mx ξ) (D iStar (ξ ⟨t, htT⟩ iStar s)) - gradF iStar (mx ξ)‖ +
          ‖gradSample (my ξ) (D' iStar (ξ ⟨t, htT⟩ iStar s)) - gradF iStar (my ξ)‖)
  have hpt : ∀ ξ : SampleSpace T K V n, ‖mx1 ξ - my1 ξ‖ ≤
      B1 ξ + (1 + η t * L * (K : ℝ) * (1 - β)⁻¹) * ‖mx ξ - my ξ‖ + Noise ξ := by
    intro ξ; have hX : mx1 ξ - mx ξ = _ := meanClientState_dfedAvgMRoundInit_succ_sub
      hM.isSymm hM.mulVec_one K η β gradSample D wInit (sampleToSeq ξ) t
    have hY : my1 ξ - my ξ = _ := meanClientState_dfedAvgMRoundInit_succ_sub
      hM.isSymm hM.mulVec_one K η β gradSample D' wInit (sampleToSeq ξ) t
    let A1 : E := -(η t * (Fintype.card V : ℝ)⁻¹) •
      ∑ i : V, ∑ s ∈ Finset.range K, momentumWeight K β s •
        ((gradSample (xc ξ s i) (D i (sampleToSeq ξ t i s)) -
            gradSample (mx ξ) (D i (sampleToSeq ξ t i s))) -
          (gradSample (yc ξ s i) (D' i (sampleToSeq ξ t i s)) -
            gradSample (my ξ) (D' i (sampleToSeq ξ t i s))))
    let A2 : E := (mx ξ - my ξ) - (η t * (Fintype.card V : ℝ)⁻¹) •
      ∑ i : V, ∑ s ∈ Finset.range K, momentumWeight K β s •
        (gradSample (mx ξ) (D i (sampleToSeq ξ t i s)) -
          gradSample (my ξ) (D' i (sampleToSeq ξ t i s)))
    have hdecomp : mx1 ξ - my1 ξ = A1 + A2 := by
      have hsub : mx1 ξ - my1 ξ = (mx ξ - my ξ) + ((mx1 ξ - mx ξ) - (my1 ξ - my ξ)) := by abel
      rw [hsub, hX, hY]; dsimp only [A1, A2, xc, yc]
      simp only [← smul_sub, ← Finset.sum_sub_distrib]
      rw [sub_eq_add_neg (mx ξ - my ξ), ← add_assoc, add_comm _ (mx ξ - my ξ),
        add_assoc (mx ξ - my ξ), ← neg_smul, ← smul_add, ← Finset.sum_add_distrib]
      refine congrArg (fun z ↦ (mx ξ - my ξ) + -(η t * (Fintype.card V : ℝ)⁻¹) • z)
        (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← smul_add]; exact congrArg (momentumWeight K β s • ·) (by abel)
    have hA1 : ‖A1‖ ≤ B1 ξ := by
      dsimp only [A1, B1]
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg (hη t) hN_inv)]
      have hsum_le : ‖∑ i : V, ∑ s ∈ Finset.range K, momentumWeight K β s •
          ((gradSample (xc ξ s i) (D i (sampleToSeq ξ t i s)) -
              gradSample (mx ξ) (D i (sampleToSeq ξ t i s))) -
            (gradSample (yc ξ s i) (D' i (sampleToSeq ξ t i s)) -
              gradSample (my ξ) (D' i (sampleToSeq ξ t i s))))‖ ≤
          L * (1 - β)⁻¹ * ∑ s ∈ Finset.range K, ∑ i : V,
            (‖xc ξ s i - mx ξ‖ + ‖yc ξ s i - my ξ‖) := by
        calc ‖∑ i : V, ∑ s ∈ Finset.range K, _‖ ≤ ∑ i : V, ∑ s ∈ Finset.range K, ‖_‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _)
          _ ≤ ∑ i : V, ∑ s ∈ Finset.range K, (1 - β)⁻¹ * L *
                (‖xc ξ s i - mx ξ‖ + ‖yc ξ s i - my ξ‖) := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (momentumWeight_nonneg hβ₀ K s)]
              have htri := (norm_sub_le _ _).trans (add_le_add
                ((hsmooth (D i (sampleToSeq ξ t i s))).lipschitz (xc ξ s i) (mx ξ))
                ((hsmooth (D' i (sampleToSeq ξ t i s))).lipschitz (yc ξ s i) (my ξ)))
              calc momentumWeight K β s * ‖_‖ ≤ (1 - β)⁻¹ * (L * _ + L * _) :=
                    mul_le_mul (momentumWeight_le_inv_one_sub hβ₀ hβ₁ K s) htri
                      (norm_nonneg _) h1β
                _ = (1 - β)⁻¹ * L * (‖xc ξ s i - mx ξ‖ + ‖yc ξ s i - my ξ‖) := by ring
          _ = L * (1 - β)⁻¹ * ∑ s ∈ Finset.range K, ∑ i : V,
                (‖xc ξ s i - mx ξ‖ + ‖yc ξ s i - my ξ‖) := by
              rw [Finset.sum_comm]
              simp_rw [mul_assoc ((1 - β)⁻¹) L _, ← Finset.mul_sum]
              ring
      calc η t * (Fintype.card V : ℝ)⁻¹ * ‖∑ i : V, ∑ s ∈ Finset.range K, _‖
          ≤ η t * (Fintype.card V : ℝ)⁻¹ * (L * (1 - β)⁻¹ *
              ∑ s ∈ Finset.range K, ∑ i : V, (‖xc ξ s i - mx ξ‖ + ‖yc ξ s i - my ξ‖)) :=
            mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (hη t) hN_inv)
        _ = _ := by ring
    have hA2 : ‖A2‖ ≤ (1 + η t * L * (K : ℝ) * (1 - β)⁻¹) * ‖mx ξ - my ξ‖ + Noise ξ := by
      dsimp only [A2, Noise]; refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hη t) hN_inv)]
      let g1 : Fin K → E := fun s ↦ gradSample (mx ξ) (D iStar (ξ ⟨t, htT⟩ iStar s))
      let g2 : Fin K → E := fun s ↦ gradSample (my ξ) (D' iStar (ξ ⟨t, htT⟩ iStar s))
      let ns : Fin K → ℝ := fun s ↦ ‖g1 s - gradF iStar (mx ξ)‖ + ‖g2 s - gradF iStar (my ξ)‖
      have hterm : ∀ i : V, ‖∑ s ∈ Finset.range K, momentumWeight K β s •
            (gradSample (mx ξ) (D i (sampleToSeq ξ t i s)) -
              gradSample (my ξ) (D' i (sampleToSeq ξ t i s)))‖ ≤
          (K : ℝ) * (1 - β)⁻¹ * L * ‖mx ξ - my ξ‖ +
          if i = iStar then (1 - β)⁻¹ * ∑ s : Fin K, ns s else 0 := by
        intro i; by_cases hi : i = iStar
        · subst i; simp only [↓reduceIte, ← Fin.sum_univ_eq_sum_range]
          calc ‖∑ s : Fin K, _‖ ≤ ∑ s : Fin K, ‖_‖ := norm_sum_le _ _
            _ ≤ ∑ s : Fin K, (1 - β)⁻¹ * (L * ‖mx ξ - my ξ‖ + ns s) := by
                refine Finset.sum_le_sum fun s _ ↦ ?_
                rw [sampleToSeq_fin ξ ⟨t, htT⟩ iStar s, norm_smul, Real.norm_eq_abs,
                  abs_of_nonneg (momentumWeight_nonneg hβ₀ K s.1)]
                refine mul_le_mul (momentumWeight_le_inv_one_sub hβ₀ hβ₁ K s.1) ?_
                  (norm_nonneg _) h1β
                change ‖g1 s - g2 s‖ ≤ L * ‖mx ξ - my ξ‖ + ns s
                have hsplit3 : g1 s - g2 s = (g1 s - gradF iStar (mx ξ)) +
                    (gradF iStar (mx ξ) - gradF iStar (my ξ)) + (gradF iStar (my ξ) - g2 s) := by
                  abel
                have h3 : ‖g1 s - g2 s‖ ≤ ns s + ‖gradF iStar (mx ξ) - gradF iStar (my ξ)‖ := by
                  rw [hsplit3]; dsimp only [ns]
                  have h1 := norm_add_le ((g1 s - gradF iStar (mx ξ)) +
                    (gradF iStar (mx ξ) - gradF iStar (my ξ))) (gradF iStar (my ξ) - g2 s)
                  have h2 := norm_add_le (g1 s - gradF iStar (mx ξ))
                    (gradF iStar (mx ξ) - gradF iStar (my ξ))
                  rw [norm_sub_rev (gradF iStar (my ξ)) (g2 s)] at h1; linarith
                have hlipF := (hcsmooth iStar).lipschitz (mx ξ) (my ξ); linarith
            _ = _ := by
                simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring
        · simp only [hi, ↓reduceIte, add_zero]
          calc ‖∑ s ∈ Finset.range K, _‖
              ≤ ∑ _s ∈ Finset.range K, (1 - β)⁻¹ * L * ‖mx ξ - my ξ‖ := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs ↦ ?_)
                have hDeq : D i (sampleToSeq ξ t i s) = D' i (sampleToSeq ξ t i s) := by
                  rw [sampleToSeq_fin ξ ⟨t, htT⟩ i ⟨s, Finset.mem_range.mp hs⟩]
                  exact hdiff i _ fun heq ↦ hi (congrArg Prod.fst heq)
                rw [hDeq, norm_smul, Real.norm_eq_abs,
                  abs_of_nonneg (momentumWeight_nonneg hβ₀ K s)]
                exact (mul_le_mul (momentumWeight_le_inv_one_sub hβ₀ hβ₁ K s)
                  ((hsmooth _).lipschitz (mx ξ) (my ξ)) (norm_nonneg _) h1β).trans_eq (by ring)
            _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      have hsum : ‖∑ i : V, ∑ s ∈ Finset.range K, _‖ ≤
          (Fintype.card V : ℝ) * (K : ℝ) * (1 - β)⁻¹ * L * ‖mx ξ - my ξ‖ +
          (1 - β)⁻¹ * ∑ s : Fin K, ns s :=
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm i)).trans_eq (by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring)
      calc ‖mx ξ - my ξ‖ + η t * (Fintype.card V : ℝ)⁻¹ * ‖∑ i : V, ∑ s ∈ Finset.range K, _‖
          ≤ ‖mx ξ - my ξ‖ + η t * (Fintype.card V : ℝ)⁻¹ *
              ((Fintype.card V : ℝ) * (K : ℝ) * (1 - β)⁻¹ * L * ‖mx ξ - my ξ‖ +
                (1 - β)⁻¹ * ∑ s : Fin K, ns s) :=
            add_le_add_right (mul_le_mul_of_nonneg_left hsum (mul_nonneg (hη t) hN_inv)) _
        _ = _ := by dsimp only [g1, g2, ns]; field_simp [hN_pos.ne']; ring
    rw [hdecomp]; linarith [(norm_add_le A1 A2).trans (add_le_add hA1 hA2)]
  have hNoise_bound : ∫ ξ, Noise ξ ∂μ ≤
      2 * η t * σ * (K : ℝ) * (Fintype.card V : ℝ)⁻¹ * (1 - β)⁻¹ := by
    dsimp only [Noise]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    have hsum_le : ∑ s ∈ (Finset.univ : Finset (Fin K)),
        ∫ ξ, (‖gradSample (mx ξ) (D iStar (ξ ⟨t, htT⟩ iStar s)) - gradF iStar (mx ξ)‖ +
          ‖gradSample (my ξ) (D' iStar (ξ ⟨t, htT⟩ iStar s)) - gradF iStar (my ξ)‖) ∂μ ≤
        (K : ℝ) * (2 * σ) := by
      calc ∑ s ∈ (Finset.univ : Finset (Fin K)), _
          ≤ ∑ _s ∈ (Finset.univ : Finset (Fin K)), (σ + σ) := by
            refine Finset.sum_le_sum fun s _ ↦ ?_
            rw [integral_add Integrable.of_finite Integrable.of_finite]; exact add_le_add
              (expected_norm_gradSample_sub_gradF_mean_le M η β hvar wInit ⟨t, htT⟩ iStar s)
              (expected_norm_gradSample_sub_gradF_mean_le M η β hvar' wInit ⟨t, htT⟩ iStar s)
        _ = (K : ℝ) * (2 * σ) := by simp; ring
    exact (mul_le_mul_of_nonneg_left hsum_le
      (mul_nonneg (mul_nonneg (hη t) hN_inv) h1β)).trans_eq (by ring)
  have hB1_bound : ∫ ξ, B1 ξ ∂μ ≤ η t * L * (K : ℝ) ^ 2 * (σ + B) * ((1 - β)⁻¹) ^ 2 *
        (2 * ∑ j ∈ Finset.Icc 1 t, η (t - j) * mixingRate M ^ j + η t) := by
    dsimp only [B1]; rw [integral_const_mul]; exact (mul_le_mul_of_nonneg_left
      (expected_client_drift_sum_le hM hη hβ₀ hβ₁ hvar hvar' hB hwInit htT)
      (mul_nonneg (mul_nonneg (mul_nonneg (hη t) hL) hN_inv) h1β)).trans_eq
      (by field_simp [hN_pos.ne'])
  have hB1_u : ∫ ξ in E_avoid, B1 ξ ∂μ ≤ ∫ ξ, B1 ξ ∂μ :=
    setIntegral_le_integral Integrable.of_finite (Filter.Eventually.of_forall fun _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hη t) hL) hN_inv) h1β)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          add_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hN_u : ∫ ξ in E_avoid, Noise ξ ∂μ ≤ ∫ ξ, Noise ξ ∂μ :=
    setIntegral_le_integral Integrable.of_finite (Filter.Eventually.of_forall fun _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (hη t) hN_inv) h1β)
        (Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)))
  calc ∫ ξ in E_avoid, ‖mx1 ξ - my1 ξ‖ ∂μ
      ≤ ∫ ξ in E_avoid,
          (B1 ξ + (1 + η t * L * (K : ℝ) * (1 - β)⁻¹) * ‖mx ξ - my ξ‖ + Noise ξ) ∂μ :=
        setIntegral_mono Integrable.of_finite Integrable.of_finite hpt
    _ = (∫ ξ in E_avoid, B1 ξ ∂μ) +
          (1 + η t * L * (K : ℝ) * (1 - β)⁻¹) * (∫ ξ in E_avoid, ‖mx ξ - my ξ‖ ∂μ) +
          ∫ ξ in E_avoid, Noise ξ ∂μ := by
        rw [integral_add Integrable.of_finite Integrable.of_finite,
          integral_add Integrable.of_finite Integrable.of_finite,
          integral_const_mul (1 + η t * L * (K : ℝ) * (1 - β)⁻¹)]
    _ ≤ _ := by linarith

private lemma sum_stepsize_mul_mixingRate_pow_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Matrix V V ℝ} (hM : IsMixingMatrix G M) {c : ℝ} (hc : 0 ≤ c)
    {η : ℕ → ℝ} (hη : ∀ r : ℕ, 0 ≤ η r ∧ η r ≤ c / ((r + 1 : ℕ) : ℝ)) (t : ℕ) :
    ∑ j ∈ Finset.Icc 1 t, η (t - j) * mixingRate M ^ j ≤
      c * repairedStepConst (mixingRate M) / ((t + 1 : ℕ) : ℝ) := by
  rcases eq_or_lt_of_le (mixingRate_nonneg M) with hlam0 | hlam_pos
  · rw [← hlam0, repairedStepConst_def, Finset.sum_eq_zero fun j hj ↦ by
      simp only [Finset.mem_Icc] at hj; rw [zero_pow (by omega : j ≠ 0), mul_zero]]; simp
  · let η' : ℕ → ℝ := fun s ↦ η (s - 1)
    have hη' : ∀ s : ℕ, 1 ≤ s → 0 ≤ η' s ∧ η' s ≤ c / (s : ℝ) := fun s hs ↦ by
      simpa only [η', show (s - 1) + 1 = s by omega] using hη (s - 1)
    have hconv := sum_stepsize_mul_pow_le hlam_pos hM.mixingRate_lt_one.2 hc hη' (t := t + 1)
      (by omega)
    rw [show (t + 1) - 1 = t by omega] at hconv
    have hsum_eq : ∑ j ∈ Finset.Icc 1 t, η' ((t + 1) - j) * mixingRate M ^ j =
        ∑ j ∈ Finset.Icc 1 t, η (t - j) * mixingRate M ^ j :=
      Finset.sum_congr rfl fun j hj ↦ by
        simp only [Finset.mem_Icc] at hj; simp only [η', show (t + 1) - j - 1 = t - j by omega]
    rwa [hsum_eq] at hconv

/-- Step-size specialization of `expected_coupling_step_le` under `η r ≤ c / (r + 1)`
(`0 ≤ c`), applying `sum_inv_mul_pow_le` and `Real.add_one_le_exp`. -/
theorem expected_coupling_step_stepsize_le {T K n : ℕ} [NeZero n]
    {V E Ξ : Type*} [Fintype V] [DecidableEq V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : SimpleGraph V} {M : Matrix V V ℝ} (hM : IsMixingMatrix G M)
    {c : ℝ} (hc : 0 ≤ c) {η : ℕ → ℝ} (hη : ∀ r : ℕ, 0 ≤ η r ∧ η r ≤ c / ((r + 1 : ℕ) : ℝ))
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {L σ B : ℝ} {loss : E → Ξ → ℝ} {f : V → E → ℝ} {gradF : V → E → E}
    {gradSample : E → Ξ → E} {D D' : V → Fin n → Ξ}
    (hsmooth : IsPerSampleSmooth L loss gradSample) (hcsmooth : IsClientSmooth L f gradF)
    (hvar : HasBoundedLocalGradVar σ gradF gradSample D)
    (hvar' : HasBoundedLocalGradVar σ gradF gradSample D') (hB : HasBoundedLocalGradNorm B gradF)
    {wInit : V → E} {w0 : E} (hwInit : ∀ i : V, wInit i = w0) {iStar : V} {lStar : Fin n}
    (hdiff : ∀ (i : V) (l : Fin n), (i, l) ≠ (iStar, lStar) → D i l = D' i l)
    {t₀ t : ℕ} (htT : t < T) :
    let cEff := c * (1 - β)⁻¹
    ∫ ξ in avoidEvent t₀ iStar lStar, ‖meanClientState
          (dfedAvgMRoundInit K M η β gradSample D wInit (sampleToSeq ξ) (t + 1)) -
        meanClientState (dfedAvgMRoundInit K M η β gradSample D' wInit (sampleToSeq ξ) (t + 1))‖
      ∂(uniformSampleMeasure T K V n) ≤
    Real.exp (cEff * L * (K : ℝ) / ((t + 1 : ℕ) : ℝ)) * ∫ ξ in avoidEvent t₀ iStar lStar,
        ‖meanClientState (dfedAvgMRoundInit K M η β gradSample D wInit (sampleToSeq ξ) t) -
          meanClientState (dfedAvgMRoundInit K M η β gradSample D' wInit (sampleToSeq ξ) t)‖
        ∂(uniformSampleMeasure T K V n) +
    (2 * cEff * (K : ℝ) * σ / (Fintype.card V : ℝ)) / ((t + 1 : ℕ) : ℝ) +
    (cEff ^ 2 * L * (K : ℝ) * (σ + B) *
      ((K : ℝ) * (1 + 2 * repairedStepConst (mixingRate M)))) / (((t + 1 : ℕ) : ℝ) ^ 2) := by
  intro cEff; have hL : 0 ≤ L := (hcsmooth iStar).nonneg
  have h1β : 0 ≤ (1 - β)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hβ₁.le)
  have hcEff : 0 ≤ cEff := mul_nonneg hc h1β; have hσB : 0 ≤ σ + B := add_nonneg hvar.1 hB.1
  have hlam := hM.mixingRate_lt_one
  have hC : 0 ≤ repairedStepConst (mixingRate M) := repairedStepConst_nonneg hlam.1 hlam.2.le
  have ht1_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos t)
  have hηt : η t ≤ c / ((t + 1 : ℕ) : ℝ) := (hη t).2
  have hstep := expected_coupling_step_le (K := K) (t₀ := t₀) hM (fun r ↦ (hη r).1) hβ₀ hβ₁
    hsmooth hcsmooth hvar hvar' hB hwInit hdiff htT
  have hconv := sum_stepsize_mul_mixingRate_pow_le hM hc hη t
  let Δt : ℝ := ∫ ξ in avoidEvent t₀ iStar lStar,
    ‖meanClientState (dfedAvgMRoundInit K M η β gradSample D wInit (sampleToSeq ξ) t) -
      meanClientState (dfedAvgMRoundInit K M η β gradSample D' wInit (sampleToSeq ξ) t)‖
    ∂(uniformSampleMeasure T K V n)
  have hΔ_nonneg : 0 ≤ Δt :=
    setIntegral_nonneg (Set.toFinite _).measurableSet fun _ _ ↦ norm_nonneg _
  have hterm1 : (1 + η t * L * (K : ℝ) * (1 - β)⁻¹) * Δt ≤
      Real.exp (cEff * L * (K : ℝ) / ((t + 1 : ℕ) : ℝ)) * Δt := by
    refine mul_le_mul_of_nonneg_right ?_ hΔ_nonneg
    have hmul : η t * L * (K : ℝ) * (1 - β)⁻¹ ≤ cEff * L * (K : ℝ) / ((t + 1 : ℕ) : ℝ) :=
      (show η t * L * (K : ℝ) * (1 - β)⁻¹ ≤ (c / ((t + 1 : ℕ) : ℝ)) * L * (K : ℝ) * (1 - β)⁻¹ by
        gcongr).trans_eq (by dsimp only [cEff]; ring)
    linarith [Real.add_one_le_exp (cEff * L * (K : ℝ) / ((t + 1 : ℕ) : ℝ))]
  have hterm2 : 2 * η t * σ * (K : ℝ) * (Fintype.card V : ℝ)⁻¹ * (1 - β)⁻¹ ≤
      (2 * cEff * (K : ℝ) * σ / (Fintype.card V : ℝ)) / ((t + 1 : ℕ) : ℝ) := by
    have hσ := hvar.1; exact (show 2 * η t * σ * (K : ℝ) * (Fintype.card V : ℝ)⁻¹ * (1 - β)⁻¹ ≤
      2 * (c / ((t + 1 : ℕ) : ℝ)) * σ * (K : ℝ) * (Fintype.card V : ℝ)⁻¹ * (1 - β)⁻¹ by
      gcongr).trans_eq (by dsimp only [cEff]; ring)
  have hterm3 : η t * L * (K : ℝ) ^ 2 * (σ + B) * ((1 - β)⁻¹) ^ 2 *
      (2 * ∑ j ∈ Finset.Icc 1 t, η (t - j) * mixingRate M ^ j + η t) ≤
      (cEff ^ 2 * L * (K : ℝ) * (σ + B) *
        ((K : ℝ) * (1 + 2 * repairedStepConst (mixingRate M)))) / (((t + 1 : ℕ) : ℝ) ^ 2) := by
    have hbr : 2 * ∑ j ∈ Finset.Icc 1 t, η (t - j) * mixingRate M ^ j + η t ≤
        c * (1 + 2 * repairedStepConst (mixingRate M)) / ((t + 1 : ℕ) : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hconv zero_le_two
      linarith [show 2 * (c * repairedStepConst (mixingRate M) / ((t + 1 : ℕ) : ℝ)) +
          c / ((t + 1 : ℕ) : ℝ) =
          c * (1 + 2 * repairedStepConst (mixingRate M)) / ((t + 1 : ℕ) : ℝ) by ring]
    have hbr_nn : 0 ≤ 2 * ∑ j ∈ Finset.Icc 1 t, η (t - j) * mixingRate M ^ j + η t :=
      add_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hη (t - j)).1 (pow_nonneg (mixingRate_nonneg M) j))) (hη t).1
    have hpre_le : η t * L * (K : ℝ) ^ 2 * (σ + B) * ((1 - β)⁻¹) ^ 2 ≤
        (c / ((t + 1 : ℕ) : ℝ)) * L * (K : ℝ) ^ 2 * (σ + B) * ((1 - β)⁻¹) ^ 2 := by gcongr
    calc η t * L * (K : ℝ) ^ 2 * (σ + B) * ((1 - β)⁻¹) ^ 2 *
          (2 * ∑ j ∈ Finset.Icc 1 t, η (t - j) * mixingRate M ^ j + η t)
        ≤ (c / ((t + 1 : ℕ) : ℝ)) * L * (K : ℝ) ^ 2 * (σ + B) * ((1 - β)⁻¹) ^ 2 *
            (c * (1 + 2 * repairedStepConst (mixingRate M)) / ((t + 1 : ℕ) : ℝ)) :=
          mul_le_mul hpre_le hbr hbr_nn (by positivity)
      _ = _ := by dsimp only [cEff]; ring
  dsimp only [cEff] at hterm1 hterm2 hterm3 ⊢; linarith

end CouplingRecurrence

/-! ### 4. Gronwall Unrolling and Power-Sum Comparison -/

section RecurrenceUnrolling

private lemma sum_Icc_succ_eq_sum_Ico {M : Type*} [AddCommMonoid M] (a b : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.Icc (a + 1) b, f k = ∑ m ∈ Finset.Ico a b, f (m + 1) := by
  have hIcc : Finset.Icc (a + 1) b = Finset.Ico (a + 1) (b + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIcc]
  refine Finset.sum_nbij (fun k ↦ k - 1) (fun k hk ↦ by simp only [Finset.mem_Ico] at hk ⊢; omega)
    (fun k₁ hk₁ k₂ hk₂ h ↦ by
      simp only [Finset.mem_coe, Finset.mem_Ico] at hk₁ hk₂; dsimp at h; omega)
    (fun m hm ↦ by
      simp only [Finset.mem_coe, Finset.mem_Ico] at hm
      exact ⟨m + 1, by simp only [Finset.mem_coe, Finset.mem_Ico]; constructor <;> omega,
        by dsimp⟩)
    (fun k hk ↦ congrArg f (by simp only [Finset.mem_Ico] at hk; omega))

private lemma sum_inv_Icc_le_log_div {s T : ℕ} (hs : 1 ≤ s) (hsT : s ≤ T) :
    ∑ k ∈ Finset.Icc (s + 1) T, (k : ℝ)⁻¹ ≤ Real.log ((T : ℝ) / (s : ℝ)) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ k ∈ Finset.Icc (s + 1) T,
      (k : ℝ)⁻¹ ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
    intro k hk; simp only [Finset.mem_Icc] at hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hkm_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hk_pos hkm_pos)
    rw [inv_div, Real.log_div hk_pos.ne' hkm_pos.ne'] at hlog
    have hsub_eq : 1 - ((k - 1 : ℕ) : ℝ) / (k : ℝ) = (k : ℝ)⁻¹ := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; field_simp [hk_pos.ne']; ring
    linarith
  calc ∑ k ∈ Finset.Icc (s + 1) T, (k : ℝ)⁻¹
      ≤ ∑ k ∈ Finset.Icc (s + 1) T, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = ∑ m ∈ Finset.Ico s T, (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) := by
        rw [sum_Icc_succ_eq_sum_Ico]; simp
    _ = Real.log ((T : ℝ) / (s : ℝ)) := by
        rw [Finset.sum_Ico_sub (fun m : ℕ ↦ Real.log (m : ℝ)) hsT,
          Real.log_div hT_pos.ne' hs_pos.ne']

/-- Integral-comparison upper bound `∑_{s=t₀+1}^T s^{-(γ + 1)} ≤ 1 / (γ * t₀^γ)` for `γ > 0`
and `1 ≤ t₀ ≤ T`. -/
theorem sum_rpow_neg_succ_le {γ : ℝ} (hγ : 0 < γ) {t₀ T : ℕ} (ht₀ : 1 ≤ t₀) (ht₀T : t₀ ≤ T) :
    ∑ s ∈ Finset.Icc (t₀ + 1) T, (s : ℝ) ^ (-(γ + 1)) ≤ 1 / (γ * (t₀ : ℝ) ^ γ) := by
  let g : ℝ → ℝ := fun x ↦ -(1 / γ) * x ^ (-γ)
  have hterm : ∀ s ∈ Finset.Icc (t₀ + 1) T,
      (s : ℝ) ^ (-(γ + 1)) ≤ g (s : ℝ) - g ((s - 1 : ℕ) : ℝ) := by
    intro s hs; simp only [Finset.mem_Icc] at hs
    have hsm_pos : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle : ((s - 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : s - 1 ≤ s)
    let h : ℝ → ℝ := fun x ↦ g x - (s : ℝ) ^ (-(γ + 1)) * x
    have hmono : MonotoneOn h (Set.Icc ((s - 1 : ℕ) : ℝ) (s : ℝ)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun x ↦ x ^ (-(γ + 1)) - (s : ℝ) ^ (-(γ + 1))) (convex_Icc _ _) ?_ ?_ ?_
      · intro x hx; have hx_pos : 0 < x := lt_of_lt_of_le hsm_pos hx.1
        exact (((Real.continuousAt_rpow_const x (-γ) (Or.inl hx_pos.ne')).const_mul _).sub
          (continuous_const.mul continuous_id).continuousAt).continuousWithinAt
      · intro x hx; rw [interior_Icc] at hx
        have hd_g : HasDerivAt g (x ^ (-(γ + 1))) x := by
          have hd := (Real.hasDerivAt_rpow_const (p := -γ)
            (Or.inl (lt_trans hsm_pos hx.1).ne')).const_mul (-(1 / γ))
          convert hd using 1; rw [show -γ - 1 = -(γ + 1) by ring]; field_simp [hγ.ne']
        exact (hd_g.sub
          (by simpa using (hasDerivAt_id x).const_mul ((s : ℝ) ^ (-(γ + 1))))).hasDerivWithinAt
      · intro x hx; rw [interior_Icc] at hx
        have hle_x := Real.rpow_le_rpow_of_nonpos (z := -(γ + 1))
          (lt_trans hsm_pos hx.1) hx.2.le (by linarith)
        linarith
    have hdiff := hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle; dsimp only [h] at hdiff
    have hsub_cast : (s : ℝ) - ((s - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]; ring
    have hmul_eq : (s : ℝ) ^ (-(γ + 1)) * (s : ℝ) - (s : ℝ) ^ (-(γ + 1)) * ((s - 1 : ℕ) : ℝ) =
        (s : ℝ) ^ (-(γ + 1)) := by rw [← mul_sub, hsub_cast, mul_one]
    linarith
  have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  calc ∑ s ∈ Finset.Icc (t₀ + 1) T, (s : ℝ) ^ (-(γ + 1))
      ≤ ∑ s ∈ Finset.Icc (t₀ + 1) T, (g (s : ℝ) - g ((s - 1 : ℕ) : ℝ)) := Finset.sum_le_sum hterm
    _ = ∑ m ∈ Finset.Ico t₀ T, (g ((m + 1 : ℕ) : ℝ) - g (m : ℝ)) := by
        rw [sum_Icc_succ_eq_sum_Ico]; simp
    _ = (1 / γ) * ((t₀ : ℝ) ^ (-γ) - (T : ℝ) ^ (-γ)) := by
        rw [Finset.sum_Ico_sub (fun m : ℕ ↦ g (m : ℝ)) ht₀T]; dsimp only [g]; ring
    _ ≤ (1 / γ) * (t₀ : ℝ) ^ (-γ) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.rpow_nonneg hT_pos.le (-γ)]) (by positivity)
    _ = 1 / (γ * (t₀ : ℝ) ^ γ) := by rw [Real.rpow_neg ht₀_pos.le, one_div, one_div, mul_inv]

/-- Gronwall-style unrolling of the coupling recurrence from round `t₀` to `T` (`1 ≤ t₀ ≤ T`). -/
theorem unroll_coupling_recurrence {Δ : ℕ → ℝ} {α C₁ C₂ : ℝ}
    (hα : 0 < α) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {t₀ T : ℕ} (ht₀ : 1 ≤ t₀) (ht₀T : t₀ ≤ T) (hΔ₀ : Δ t₀ = 0)
    (hstep : ∀ t : ℕ, t₀ ≤ t → t < T → Δ (t + 1) ≤ Real.exp (α / ((t + 1 : ℕ) : ℝ)) * Δ t +
        C₁ / ((t + 1 : ℕ) : ℝ) + C₂ / (((t + 1 : ℕ) : ℝ) ^ 2)) :
    Δ T ≤ ((T : ℝ) / (t₀ : ℝ)) ^ α * (1 / α) * (C₁ + C₂ / (t₀ : ℝ)) := by
  let b : ℕ → ℝ := fun r ↦ C₁ / ((r + 1 : ℕ) : ℝ) + C₂ / (((r + 1 : ℕ) : ℝ) ^ 2)
  have hunroll : ∀ t : ℕ, t₀ ≤ t → t ≤ T →
      Δ t ≤ ∑ r ∈ Finset.Ico t₀ t, Real.exp (α * ∑ k ∈ Finset.Icc (r + 2) t, (k : ℝ)⁻¹) * b r := by
    intro t ht_ge ht_le; obtain ⟨m, rfl⟩ : ∃ m, t = t₀ + m := ⟨t - t₀, by omega⟩
    induction m with
    | zero => simp only [add_zero, Finset.Ico_self, Finset.sum_empty, hΔ₀, le_rfl]
    | succ m ih =>
      have hrec := hstep (t₀ + m) (by omega) (by omega)
      have hmul := mul_le_mul_of_nonneg_left (ih (by omega) (by omega))
        (Real.exp_pos (α / ((t₀ + m + 1 : ℕ) : ℝ))).le
      have hIco : Finset.Ico t₀ (t₀ + (m + 1)) = insert (t₀ + m) (Finset.Ico t₀ (t₀ + m)) := by
        ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp)]
      have hlast : Real.exp (α * ∑ k ∈ Finset.Icc (t₀ + m + 2) (t₀ + (m + 1)), (k : ℝ)⁻¹) *
          b (t₀ + m) = b (t₀ + m) := by
        simp [Finset.Icc_eq_empty_of_lt (by omega : t₀ + (m + 1) < t₀ + m + 2)]
      have hprev : Real.exp (α / ((t₀ + m + 1 : ℕ) : ℝ)) * ∑ r ∈ Finset.Ico t₀ (t₀ + m),
              Real.exp (α * ∑ k ∈ Finset.Icc (r + 2) (t₀ + m), (k : ℝ)⁻¹) * b r =
          ∑ r ∈ Finset.Ico t₀ (t₀ + m),
            Real.exp (α * ∑ k ∈ Finset.Icc (r + 2) (t₀ + (m + 1)), (k : ℝ)⁻¹) * b r := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
        simp only [Finset.mem_Ico] at hr; rw [← mul_assoc, ← Real.exp_add]; congr 2
        have hIcc_ins : Finset.Icc (r + 2) (t₀ + (m + 1)) =
            insert (t₀ + m + 1) (Finset.Icc (r + 2) (t₀ + m)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc_ins, Finset.sum_insert (by simp), div_eq_mul_inv]; ring
      calc Δ (t₀ + (m + 1)) = Δ (t₀ + m + 1) := congrArg Δ (by omega)
        _ ≤ _ := by dsimp only [b] at hlast hprev; linarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := Nat.cast_pos.mpr (by omega); have hshift :
      ∑ r ∈ Finset.Ico t₀ T, Real.exp (α * ∑ k ∈ Finset.Icc (r + 2) T, (k : ℝ)⁻¹) * b r ≤
      (T : ℝ) ^ α * (C₁ * ∑ s ∈ Finset.Icc (t₀ + 1) T, (s : ℝ) ^ (-(α + 1)) +
        C₂ * ∑ s ∈ Finset.Icc (t₀ + 1) T, (s : ℝ) ^ (-(α + 2))) := by
    rw [show ∑ r ∈ Finset.Ico t₀ T, Real.exp (α * ∑ k ∈ Finset.Icc (r + 2) T, (k : ℝ)⁻¹) * b r =
        ∑ s ∈ Finset.Icc (t₀ + 1) T, Real.exp (α * ∑ k ∈ Finset.Icc (s + 1) T, (k : ℝ)⁻¹) *
          (C₁ / (s : ℝ) + C₂ / ((s : ℝ) ^ 2)) from
      (sum_Icc_succ_eq_sum_Ico t₀ T fun s ↦ Real.exp (α * ∑ k ∈ Finset.Icc (s + 1) T, (k : ℝ)⁻¹) *
        (C₁ / (s : ℝ) + C₂ / ((s : ℝ) ^ 2))).symm]
    have hterm_s : ∀ s ∈ Finset.Icc (t₀ + 1) T,
        Real.exp (α * ∑ k ∈ Finset.Icc (s + 1) T, (k : ℝ)⁻¹) *
          (C₁ / (s : ℝ) + C₂ / ((s : ℝ) ^ 2)) ≤
        (T : ℝ) ^ α * (C₁ * (s : ℝ) ^ (-(α + 1)) + C₂ * (s : ℝ) ^ (-(α + 2))) := by
      intro s hs; simp only [Finset.mem_Icc] at hs
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
      have hexp : Real.exp (α * ∑ k ∈ Finset.Icc (s + 1) T, (k : ℝ)⁻¹) ≤
          (T : ℝ) ^ α * (s : ℝ) ^ (-α) := by
        calc Real.exp (α * ∑ k ∈ Finset.Icc (s + 1) T, (k : ℝ)⁻¹)
            ≤ Real.exp (α * Real.log ((T : ℝ) / (s : ℝ))) := Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left (sum_inv_Icc_le_log_div (by omega) hs.2) hα.le)
          _ = ((T : ℝ) / (s : ℝ)) ^ α := by
              rw [mul_comm, Real.rpow_def_of_pos (div_pos hT_pos hs_pos)]
          _ = (T : ℝ) ^ α * (s : ℝ) ^ (-α) := by
              rw [Real.div_rpow hT_pos.le hs_pos.le α, div_eq_mul_inv, Real.rpow_neg hs_pos.le]
      calc Real.exp (α * ∑ k ∈ Finset.Icc (s + 1) T, (k : ℝ)⁻¹) *
            (C₁ / (s : ℝ) + C₂ / ((s : ℝ) ^ 2))
          ≤ ((T : ℝ) ^ α * (s : ℝ) ^ (-α)) * (C₁ / (s : ℝ) + C₂ / ((s : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hexp (by positivity)
        _ = (T : ℝ) ^ α * (C₁ * ((s : ℝ) ^ (-α) * (s : ℝ) ^ (-1 : ℝ)) +
              C₂ * ((s : ℝ) ^ (-α) * (s : ℝ) ^ (-(2 : ℝ)))) := by
            have hs2 : ((s : ℝ) ^ 2)⁻¹ = (s : ℝ) ^ (-(2 : ℝ)) := by
              rw [← Real.rpow_natCast (s : ℝ) 2, ← Real.rpow_neg hs_pos.le]; norm_num
            rw [div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg_one, hs2]; ring
        _ = _ := by
            rw [← Real.rpow_add hs_pos, ← Real.rpow_add hs_pos]
            congr 2 <;> [congr 2; congr 2] <;> ring
    calc ∑ s ∈ Finset.Icc (t₀ + 1) T, _ ≤ ∑ s ∈ Finset.Icc (t₀ + 1) T,
            (T : ℝ) ^ α * (C₁ * (s : ℝ) ^ (-(α + 1)) + C₂ * (s : ℝ) ^ (-(α + 2))) :=
          Finset.sum_le_sum hterm_s
      _ = _ := by simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  have hsum1 := sum_rpow_neg_succ_le hα ht₀ ht₀T
  have hsum2_raw := sum_rpow_neg_succ_le (by linarith : 0 < α + 1) ht₀ ht₀T
  have hsum2 : ∑ s ∈ Finset.Icc (t₀ + 1) T, (s : ℝ) ^ (-(α + 2)) ≤
      (1 / (α * (t₀ : ℝ) ^ α)) / (t₀ : ℝ) := by
    rw [show (α + 1) + 1 = α + 2 by ring] at hsum2_raw; refine hsum2_raw.trans ?_
    rw [Real.rpow_add_one ht₀_pos.ne' α]; exact (show 1 / ((α + 1) * ((t₀ : ℝ) ^ α * (t₀ : ℝ))) ≤
      1 / (α * ((t₀ : ℝ) ^ α * (t₀ : ℝ))) by gcongr; linarith).trans_eq (by ring)
  calc Δ T ≤ ∑ r ∈ Finset.Ico t₀ T, _ := hunroll T ht₀T le_rfl
    _ ≤ (T : ℝ) ^ α * (C₁ * ∑ s ∈ Finset.Icc (t₀ + 1) T, (s : ℝ) ^ (-(α + 1)) +
          C₂ * ∑ s ∈ Finset.Icc (t₀ + 1) T, (s : ℝ) ^ (-(α + 2))) := hshift
    _ ≤ (T : ℝ) ^ α * (C₁ * (1 / (α * (t₀ : ℝ) ^ α)) +
          C₂ * ((1 / (α * (t₀ : ℝ) ^ α)) / (t₀ : ℝ))) := by gcongr
    _ = _ := by rw [Real.div_rpow hT_pos.le ht₀_pos.le α]; ring

end RecurrenceUnrolling

/-! ### 5. Repaired Uniform Stability Bound, Generalization Corollary, and Monotonicity -/

section MainTheorem

/-- Round-parameterized repaired uniform stability bound for `DFedAvgM` at collision-avoidance
horizon `t₀ : ℕ`. -/
noncomputable def repairedStabilityBoundByRound (Mf B σ L c : ℝ) (N n K T t₀ : ℕ) (lam : ℝ) : ℝ :=
  ((t₀ * K : ℝ) / (n : ℝ)) * Mf + ((T : ℝ) / (t₀ : ℝ)) ^ (c * L * K) *
    (2 * σ * B / ((N : ℝ) * L) +
      c * B * (σ + B) * ((K : ℝ) * (1 + 2 * repairedStepConst lam)) / (t₀ : ℝ))

/-- Definitional unfolding of `repairedStabilityBoundByRound`. -/
theorem repairedStabilityBoundByRound_def (Mf B σ L c : ℝ) (N n K T t₀ : ℕ) (lam : ℝ) :
    repairedStabilityBoundByRound Mf B σ L c N n K T t₀ lam =
      ((t₀ * K : ℝ) / (n : ℝ)) * Mf + ((T : ℝ) / (t₀ : ℝ)) ^ (c * L * K) *
        (2 * σ * B / ((N : ℝ) * L) +
          c * B * (σ + B) * ((K : ℝ) * (1 + 2 * repairedStepConst lam)) / (t₀ : ℝ)) := rfl

/-- Evaluation of `repairedStabilityBoundByRound`. -/
@[simp, grind =]
theorem repairedStabilityBoundByRound_apply (Mf B σ L c : ℝ) (N n K T t₀ : ℕ) (lam : ℝ) :
    repairedStabilityBoundByRound Mf B σ L c N n K T t₀ lam =
      ((t₀ * K : ℝ) / (n : ℝ)) * Mf + ((T : ℝ) / (t₀ : ℝ)) ^ (c * L * K) *
        (2 * σ * B / ((N : ℝ) * L) +
          c * B * (σ + B) * ((K : ℝ) * (1 + 2 * repairedStepConst lam)) / (t₀ : ℝ)) := rfl

/-- Closed-form repaired uniform stability bound for `DFedAvgM` (Theorem 2.5 with
`repairedStepConst`). -/
noncomputable def repairedStabilityBound (Mf B σ L c : ℝ) (N n K T : ℕ) (lam : ℝ) : ℝ :=
  (T : ℝ) ^ (c * L * K / (1 + c * L * K)) *
    (Mf * (K : ℝ) * (c * L * K) ^ (1 / (1 + c * L * K)) / (n : ℝ) +
      (2 * σ * B / ((N : ℝ) * L)) / (c * L * K) ^ (c * L * K / (1 + c * L * K))) +
    B * (σ + B) * ((K : ℝ) * (c + 2 * repairedStepConst lam)) / (c * L * K)

/-- Definitional unfolding of `repairedStabilityBound`. -/
theorem repairedStabilityBound_def (Mf B σ L c : ℝ) (N n K T : ℕ) (lam : ℝ) :
    repairedStabilityBound Mf B σ L c N n K T lam = (T : ℝ) ^ (c * L * K / (1 + c * L * K)) *
        (Mf * (K : ℝ) * (c * L * K) ^ (1 / (1 + c * L * K)) / (n : ℝ) +
          (2 * σ * B / ((N : ℝ) * L)) / (c * L * K) ^ (c * L * K / (1 + c * L * K))) +
        B * (σ + B) * ((K : ℝ) * (c + 2 * repairedStepConst lam)) / (c * L * K) := rfl

/-- Evaluation of `repairedStabilityBound`. -/
@[simp, grind =]
theorem repairedStabilityBound_apply (Mf B σ L c : ℝ) (N n K T : ℕ) (lam : ℝ) :
    repairedStabilityBound Mf B σ L c N n K T lam = (T : ℝ) ^ (c * L * K / (1 + c * L * K)) *
        (Mf * (K : ℝ) * (c * L * K) ^ (1 / (1 + c * L * K)) / (n : ℝ) +
          (2 * σ * B / ((N : ℝ) * L)) / (c * L * K) ^ (c * L * K / (1 + c * L * K))) +
        B * (σ + B) * ((K : ℝ) * (c + 2 * repairedStepConst lam)) / (c * L * K) := rfl

private lemma minimizer_rpow_identities {T α : ℝ} (hT : 0 < T) (hα : 0 < α) :
    let rStar := T ^ (α / (1 + α)) * α ^ (1 / (1 + α))
    rStar ^ α = T ^ (α ^ 2 / (1 + α)) * α ^ (α / (1 + α)) ∧ rStar ^ (α + 1) = T ^ α * α ∧
      T ^ α * (rStar ^ α)⁻¹ = T ^ (α / (1 + α)) / α ^ (α / (1 + α)) := by
  intro rStar; have h1α : 0 < 1 + α := by linarith
  have hr_pos : 0 < rStar := mul_pos (Real.rpow_pos_of_pos hT _) (Real.rpow_pos_of_pos hα _)
  have hpow_α : rStar ^ α = T ^ (α ^ 2 / (1 + α)) * α ^ (α / (1 + α)) := by
    dsimp only [rStar]; rw [Real.mul_rpow (Real.rpow_nonneg hT.le _) (Real.rpow_nonneg hα.le _),
      ← Real.rpow_mul hT.le, ← Real.rpow_mul hα.le]
    congr 2 <;> field_simp [h1α.ne']
  have hpow_α1 : rStar ^ (α + 1) = T ^ α * α := by
    rw [Real.rpow_add_one hr_pos.ne' α, hpow_α]; dsimp only [rStar]
    calc (T ^ (α ^ 2 / (1 + α)) * α ^ (α / (1 + α))) * (T ^ (α / (1 + α)) * α ^ (1 / (1 + α)))
        = (T ^ (α ^ 2 / (1 + α)) * T ^ (α / (1 + α))) *
            (α ^ (α / (1 + α)) * α ^ (1 / (1 + α))) := by ring
      _ = T ^ (α ^ 2 / (1 + α) + α / (1 + α)) * α ^ (α / (1 + α) + 1 / (1 + α)) := by
          rw [← Real.rpow_add hT, ← Real.rpow_add hα]
      _ = T ^ α * α := by
          rw [show α ^ 2 / (1 + α) + α / (1 + α) = α by field_simp [h1α.ne']; ring,
            show α / (1 + α) + 1 / (1 + α) = 1 by field_simp [h1α.ne']; ring, Real.rpow_one]
  refine ⟨hpow_α, hpow_α1, ?_⟩
  rw [hpow_α, mul_inv, ← mul_assoc, ← div_eq_mul_inv (T ^ α), ← Real.rpow_sub hT, div_eq_mul_inv]
  congr 2; field_simp [h1α.ne']; ring

private lemma inv_rpow_le_two_rpow_mul_inv {t r γ : ℝ} (ht : 0 < t) (hr : 0 < r) (hγ : 0 ≤ γ)
    (hle : r ≤ 2 * t) : (t ^ γ)⁻¹ ≤ (2 : ℝ) ^ γ * (r ^ γ)⁻¹ := by
  have h1 : r ^ γ ≤ (2 : ℝ) ^ γ * t ^ γ :=
    (Real.rpow_le_rpow hr.le hle hγ).trans_eq (Real.mul_rpow zero_le_two ht.le)
  have hpos : 0 < ((2 : ℝ) ^ γ)⁻¹ * r ^ γ :=
    mul_pos (inv_pos.mpr (Real.rpow_pos_of_pos zero_lt_two γ)) (Real.rpow_pos_of_pos hr γ)
  have h2 := (inv_le_inv₀ (Real.rpow_pos_of_pos ht γ) hpos).mpr
    ((inv_mul_le_iff₀ (Real.rpow_pos_of_pos zero_lt_two γ)).mpr h1)
  rwa [mul_inv, inv_inv] at h2

/-- Exact algebraic reduction of `repairedStabilityBoundByRound` at the continuous minimizer
`t₀ = T ^ (α / (1 + α)) * α ^ (1 / (1 + α))` (`α = c * L * K > 0`, `c ≤ 1`). -/
theorem repairedStabilityBoundByRound_eq_repairedStabilityBound
    {Mf B σ L c lam : ℝ} (hB : 0 ≤ B) (hσ : 0 ≤ σ) (hc₀ : 0 < c) (hc₁ : c ≤ 1)
    (hL : 0 < L) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) {N n K T t₀ : ℕ} (hK : 1 ≤ K) (hT : 1 ≤ T)
    (ht₀ : (t₀ : ℝ) =
      (T : ℝ) ^ (c * L * K / (1 + c * L * K)) * (c * L * K) ^ (1 / (1 + c * L * K))) :
    repairedStabilityBoundByRound Mf B σ L c N n K T t₀ lam ≤
      repairedStabilityBound Mf B σ L c N n K T lam := by
  let α : ℝ := c * L * K; have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have ht₀_pos : 0 < (t₀ : ℝ) := by
    rw [ht₀]; exact mul_pos (Real.rpow_pos_of_pos hT_pos _) (Real.rpow_pos_of_pos hα_pos _)
  have hC_nonneg : 0 ≤ repairedStepConst lam := repairedStepConst_nonneg hlam₀ hlam₁
  have hσB : 0 ≤ σ + B := add_nonneg hσ hB
  obtain ⟨_, hpow_α1, hdiv_α⟩ := minimizer_rpow_identities hT_pos hα_pos
  rw [← ht₀] at hpow_α1 hdiv_α; have hterm3 : ((T : ℝ) / (t₀ : ℝ)) ^ α *
      (c * B * (σ + B) * ((K : ℝ) * (1 + 2 * repairedStepConst lam)) / (t₀ : ℝ)) ≤
      B * (σ + B) * ((K : ℝ) * (c + 2 * repairedStepConst lam)) / α := by
    rw [show ((T : ℝ) / (t₀ : ℝ)) ^ α *
        (c * B * (σ + B) * ((K : ℝ) * (1 + 2 * repairedStepConst lam)) / (t₀ : ℝ)) =
        ((T : ℝ) ^ α * (c * B * (σ + B) * ((K : ℝ) * (1 + 2 * repairedStepConst lam)))) /
          ((t₀ : ℝ) ^ (α + 1)) by
        rw [Real.div_rpow hT_pos.le ht₀_pos.le α, Real.rpow_add_one ht₀_pos.ne' α]; ring,
      hpow_α1, mul_div_mul_left _ _ (Real.rpow_pos_of_pos hT_pos α).ne']
    refine div_le_div_of_nonneg_right ?_ hα_pos.le
    have h2c : 2 * c * repairedStepConst lam ≤ 2 * repairedStepConst lam := by nlinarith [hc₀.le]
    exact (show c * B * (σ + B) * ((K : ℝ) * (1 + 2 * repairedStepConst lam)) =
      B * (σ + B) * ((K : ℝ) * (c + 2 * c * repairedStepConst lam)) by ring).trans_le (by gcongr)
  rw [repairedStabilityBoundByRound_apply, repairedStabilityBound_apply]
  have h1 : ((t₀ * K : ℝ) / (n : ℝ)) * Mf =
      (T : ℝ) ^ (α / (1 + α)) * (Mf * (K : ℝ) * α ^ (1 / (1 + α)) / (n : ℝ)) := by rw [ht₀]; ring
  have h2 : ((T : ℝ) / (t₀ : ℝ)) ^ α * (2 * σ * B / ((N : ℝ) * L)) =
      (T : ℝ) ^ (α / (1 + α)) * ((2 * σ * B / ((N : ℝ) * L)) / α ^ (α / (1 + α))) := by
    rw [Real.div_rpow hT_pos.le ht₀_pos.le α, div_eq_mul_inv, hdiv_α]; ring
  dsimp only [α] at h1 h2 hterm3; linarith

/-- Discrete integer-floor bound at `t₀ = ⌊T ^ (α / (1 + α)) * α ^ (1 / (1 + α))⌋ ≥ 1`,
accounting for the factor `2 ^ (α + 1)` from `t₀ ≥ t₀* / 2`. -/
theorem repairedStabilityBoundByRound_floor_le
    {Mf B σ L c lam : ℝ} (hMf : 0 ≤ Mf) (hB : 0 ≤ B) (hσ : 0 ≤ σ) (hc₀ : 0 < c) (hc₁ : c ≤ 1)
    (hL : 0 < L) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) {N n K T : ℕ} (hK : 1 ≤ K) (hT : 1 ≤ T)
    (hfloor : 1 ≤ Nat.floor
      ((T : ℝ) ^ (c * L * K / (1 + c * L * K)) * (c * L * K) ^ (1 / (1 + c * L * K)))) :
    let α := c * L * K; let t₀ := Nat.floor ((T : ℝ) ^ (α / (1 + α)) * α ^ (1 / (1 + α)))
    repairedStabilityBoundByRound Mf B σ L c N n K T t₀ lam ≤ (T : ℝ) ^ (α / (1 + α)) *
        (Mf * (K : ℝ) * α ^ (1 / (1 + α)) / (n : ℝ) +
          (2 : ℝ) ^ α * (2 * σ * B / ((N : ℝ) * L)) / α ^ (α / (1 + α))) +
      (2 : ℝ) ^ (α + 1) * B * (σ + B) *
        ((K : ℝ) * (c + 2 * repairedStepConst lam)) / α := by
  intro α t₀; let rStar : ℝ := (T : ℝ) ^ (α / (1 + α)) * α ^ (1 / (1 + α))
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hrStar_pos : 0 < rStar :=
    mul_pos (Real.rpow_pos_of_pos hT_pos _) (Real.rpow_pos_of_pos hα_pos _)
  have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := Nat.cast_pos.mpr hfloor
  have ht₀_le : (t₀ : ℝ) ≤ rStar := Nat.floor_le hrStar_pos.le
  have hrStar_le_two : rStar ≤ 2 * (t₀ : ℝ) := by
    have hlt := Nat.lt_floor_add_one rStar
    have h1_le : (1 : ℝ) ≤ (t₀ : ℝ) := Nat.one_le_cast.mpr hfloor; linarith
  have hC_nonneg : 0 ≤ repairedStepConst lam := repairedStepConst_nonneg hlam₀ hlam₁
  have hσB : 0 ≤ σ + B := add_nonneg hσ hB
  obtain ⟨_, hpow_α1, hdiv_α⟩ := minimizer_rpow_identities hT_pos hα_pos
  have hterm1 : ((t₀ * K : ℝ) / (n : ℝ)) * Mf ≤
      (T : ℝ) ^ (α / (1 + α)) * (Mf * (K : ℝ) * α ^ (1 / (1 + α)) / (n : ℝ)) :=
    (show ((t₀ * K : ℝ) / (n : ℝ)) * Mf ≤ ((rStar * K) / (n : ℝ)) * Mf by gcongr).trans_eq
      (by dsimp only [rStar]; ring)
  have hterm2 : ((T : ℝ) / (t₀ : ℝ)) ^ α * (2 * σ * B / ((N : ℝ) * L)) ≤ (T : ℝ) ^ (α / (1 + α)) *
        ((2 : ℝ) ^ α * (2 * σ * B / ((N : ℝ) * L)) / α ^ (α / (1 + α))) := by
    rw [Real.div_rpow hT_pos.le ht₀_pos.le α]
    have hinv_le := inv_rpow_le_two_rpow_mul_inv ht₀_pos hrStar_pos hα_pos.le hrStar_le_two
    exact (show (T : ℝ) ^ α / (t₀ : ℝ) ^ α * (2 * σ * B / ((N : ℝ) * L)) ≤
      (T : ℝ) ^ α * ((2 : ℝ) ^ α * (rStar ^ α)⁻¹) * (2 * σ * B / ((N : ℝ) * L)) by
      rw [div_eq_mul_inv]; gcongr).trans_eq (by
      calc (T : ℝ) ^ α * ((2 : ℝ) ^ α * (rStar ^ α)⁻¹) * (2 * σ * B / ((N : ℝ) * L))
          = ((T : ℝ) ^ α * (rStar ^ α)⁻¹) * ((2 : ℝ) ^ α * (2 * σ * B / ((N : ℝ) * L))) := by ring
        _ = _ := by rw [hdiv_α]; ring)
  have hterm3 : ((T : ℝ) / (t₀ : ℝ)) ^ α *
      (c * B * (σ + B) * ((K : ℝ) * (1 + 2 * repairedStepConst lam)) / (t₀ : ℝ)) ≤
      (2 : ℝ) ^ (α + 1) * B * (σ + B) *
        ((K : ℝ) * (c + 2 * repairedStepConst lam)) / α := by
    have hinv1 := inv_rpow_le_two_rpow_mul_inv ht₀_pos hrStar_pos (by positivity : 0 ≤ α + 1)
      hrStar_le_two
    have h2c : 2 * c * repairedStepConst lam ≤ 2 * repairedStepConst lam := by nlinarith [hc₀.le]
    calc ((T : ℝ) / (t₀ : ℝ)) ^ α *
          (c * B * (σ + B) * ((K : ℝ) * (1 + 2 * repairedStepConst lam)) / (t₀ : ℝ))
        = ((T : ℝ) ^ α * (c * B * (σ + B) * ((K : ℝ) * (1 + 2 * repairedStepConst lam)))) *
            ((t₀ : ℝ) ^ (α + 1))⁻¹ := by
          rw [Real.div_rpow hT_pos.le ht₀_pos.le α, Real.rpow_add_one ht₀_pos.ne' α]; ring
      _ ≤ ((T : ℝ) ^ α * (c * B * (σ + B) * ((K : ℝ) * (1 + 2 * repairedStepConst lam)))) *
            ((2 : ℝ) ^ (α + 1) * (rStar ^ (α + 1))⁻¹) := by gcongr
      _ = (2 : ℝ) ^ (α + 1) * B * (σ + B) *
            ((K : ℝ) * (c + 2 * c * repairedStepConst lam)) / α := by
          rw [hpow_α1]; field_simp [(Real.rpow_pos_of_pos hT_pos α).ne', hα_pos.ne']
      _ ≤ _ := by gcongr
  rw [repairedStabilityBoundByRound_apply]; dsimp only [α] at hterm1 hterm2 hterm3; linarith

/-- Round-parameterized uniform stability of `DFedAvgM` (Theorem 2.5 at horizon `1 ≤ t₀ ≤ T`)
with effective step-size constant `cEff = c * (1 - β)⁻¹`. -/
theorem dfedAvgM_uniform_stability_by_round {T K n : ℕ} [NeZero n]
    {V E Ξ : Type*} [Fintype V] [DecidableEq V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : SimpleGraph V} {M : Matrix V V ℝ} (hM : IsMixingMatrix G M)
    {c : ℝ} (hc : 0 < c) {η : ℕ → ℝ} (hη : ∀ r : ℕ, 0 ≤ η r ∧ η r ≤ c / ((r + 1 : ℕ) : ℝ))
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {L σ B Mf : ℝ} (hL : 0 < L)
    {loss : E → Ξ → ℝ} {f : V → E → ℝ} {gradF : V → E → E} {gradSample : E → Ξ → E}
    (hsmooth : IsPerSampleSmooth L loss gradSample) (hLip : IsPerSampleLipschitz B loss)
    (hBd : IsPerSampleNonnegBounded Mf loss) (hcsmooth : IsClientSmooth L f gradF)
    (hB : HasBoundedLocalGradNorm B gradF)
    (hvar_all : ∀ D : V × Fin n → Ξ, HasBoundedLocalGradVar σ gradF gradSample (Function.curry D))
    {wInit : V → E} {w0 : E} (hwInit : ∀ i : V, wInit i = w0)
    (hK : 1 ≤ K) {t₀ : ℕ} (ht₀ : 1 ≤ t₀) (ht₀T : t₀ ≤ T) :
    IsUniformlyStable (uniformSampleMeasure T K V n) loss
      (fun D : V × Fin n → Ξ ↦ dfedAvgMOutput M η β gradSample (Function.curry D) wInit)
      (repairedStabilityBoundByRound Mf B σ L (c * (1 - β)⁻¹) (Fintype.card V) n K T t₀
        (mixingRate M)) := by
  intro D D' hDD' z; dsimp only; obtain ⟨⟨iStar, lStar⟩, hpStar⟩ := hDD'
  have hdiff : ∀ (i : V) (l : Fin n),
      (i, l) ≠ (iStar, lStar) → Function.curry D i l = Function.curry D' i l :=
    fun i l hne ↦ hpStar (i, l) hne
  have hvar := hvar_all D; have hvar' := hvar_all D'; let μ := uniformSampleMeasure T K V n
  let E_avoid := avoidEvent (T := T) (K := K) t₀ iStar lStar
  let rD : (V × Fin n → Ξ) → ℕ → SampleSpace T K V n → E := fun D₀ r ξ ↦
    meanClientState
      (dfedAvgMRoundInit K M η β gradSample (Function.curry D₀) wInit (sampleToSeq ξ) r)
  let outD : (V × Fin n → Ξ) → SampleSpace T K V n → E := fun D₀ ξ ↦
    dfedAvgMOutput M η β gradSample (Function.curry D₀) wInit ξ
  let Δ : ℕ → ℝ := fun r ↦ ∫ ξ in E_avoid, ‖rD D r ξ - rD D' r ξ‖ ∂μ
  have hΔ₀ : Δ t₀ = 0 := setIntegral_eq_zero_of_forall_eq_zero fun ξ hξ ↦ by
    dsimp only [rD]; rw [dfedAvgMRoundInit_eq_on_avoidEvent (T := T) (K := K) (n := n) M η β
      gradSample hdiff wInit ht₀T hξ, sub_self, norm_zero]
  let cEff : ℝ := c * (1 - β)⁻¹; have hcEff : 0 < cEff := mul_pos hc (inv_pos.mpr (sub_pos.mpr hβ₁))
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hN_ne : (Fintype.card V : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨iStar⟩).ne'
  have hlam := hM.mixingRate_lt_one
  have hC : 0 ≤ repairedStepConst (mixingRate M) := repairedStepConst_nonneg hlam.1 hlam.2.le
  have hσ := hvar.1; have hσB : 0 ≤ σ + B := add_nonneg hσ hB.1
  have hunroll := unroll_coupling_recurrence (by positivity : 0 < cEff * L * (K : ℝ))
    (by positivity : 0 ≤ 2 * cEff * (K : ℝ) * σ / (Fintype.card V : ℝ))
    (by positivity : 0 ≤ cEff ^ 2 * L * (K : ℝ) * (σ + B) *
      ((K : ℝ) * (1 + 2 * repairedStepConst (mixingRate M))))
    ht₀ ht₀T hΔ₀ fun t _ htT ↦ expected_coupling_step_stepsize_le hM hc.le hη hβ₀ hβ₁ hsmooth
      hcsmooth hvar hvar' hB hwInit hdiff htT (t₀ := t₀)
  have hsplit := hardt_stability_linear_splitting (K := K) (gradSample := gradSample) M η β
    hLip hBd (Function.curry D) (Function.curry D') iStar lStar wInit ht₀T z
  have habs_le : ∫ ξ, (loss (outD D ξ) z - loss (outD D' ξ) z) ∂μ ≤
      ∫ ξ, |loss (outD D ξ) z - loss (outD D' ξ) z| ∂μ :=
    integral_mono Integrable.of_finite Integrable.of_finite fun _ ↦ le_abs_self _
  have hB_Δ : B * Δ T ≤ ((T : ℝ) / (t₀ : ℝ)) ^ (cEff * L * (K : ℝ)) *
      (2 * σ * B / ((Fintype.card V : ℝ) * L) +
        cEff * B * (σ + B) *
          ((K : ℝ) * (1 + 2 * repairedStepConst (mixingRate M))) / (t₀ : ℝ)) :=
    (mul_le_mul_of_nonneg_left hunroll hB.1).trans_eq
      (by field_simp [hcEff.ne', hL.ne', hK_pos.ne', hN_ne])
  have hout : ∀ ξ, ‖outD D ξ - outD D' ξ‖ = ‖rD D T ξ - rD D' T ξ‖ := fun _ ↦ rfl
  dsimp only [outD] at habs_le hout; simp_rw [hout] at hsplit
  rw [repairedStabilityBoundByRound_apply]; dsimp only [cEff] at hB_Δ; linarith

/-- Closed-form uniform stability of `DFedAvgM` (Theorem 2.5) at the optimal integer horizon
`t₀ = ⌊T ^ (α / (1 + α)) * α ^ (1 / (1 + α))⌋` (`α = cEff * L * K`, `cEff = c * (1 - β)⁻¹ ≤ 1`). -/
theorem dfedAvgM_uniform_stability {T K n : ℕ} [NeZero n]
    {V E Ξ : Type*} [Fintype V] [DecidableEq V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : SimpleGraph V} {M : Matrix V V ℝ} (hM : IsMixingMatrix G M)
    {c : ℝ} (hc : 0 < c) {η : ℕ → ℝ} (hη : ∀ r : ℕ, 0 ≤ η r ∧ η r ≤ c / ((r + 1 : ℕ) : ℝ))
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hcEff₁ : c * (1 - β)⁻¹ ≤ 1) {L σ B Mf : ℝ} (hL : 0 < L)
    {loss : E → Ξ → ℝ} {f : V → E → ℝ} {gradF : V → E → E} {gradSample : E → Ξ → E}
    (hsmooth : IsPerSampleSmooth L loss gradSample) (hLip : IsPerSampleLipschitz B loss)
    (hBd : IsPerSampleNonnegBounded Mf loss) (hcsmooth : IsClientSmooth L f gradF)
    (hB : HasBoundedLocalGradNorm B gradF)
    (hvar_all : ∀ D : V × Fin n → Ξ, HasBoundedLocalGradVar σ gradF gradSample (Function.curry D))
    {wInit : V → E} {w0 : E} (hwInit : ∀ i : V, wInit i = w0) (hK : 1 ≤ K) (hT : 1 ≤ T)
    (hfloor₁ : 1 ≤ Nat.floor ((T : ℝ) ^ (c * (1 - β)⁻¹ * L * K / (1 + c * (1 - β)⁻¹ * L * K)) *
        (c * (1 - β)⁻¹ * L * K) ^ (1 / (1 + c * (1 - β)⁻¹ * L * K))))
    (hfloorT : Nat.floor ((T : ℝ) ^ (c * (1 - β)⁻¹ * L * K / (1 + c * (1 - β)⁻¹ * L * K)) *
        (c * (1 - β)⁻¹ * L * K) ^ (1 / (1 + c * (1 - β)⁻¹ * L * K))) ≤ T) :
    let α := c * (1 - β)⁻¹ * L * K
    IsUniformlyStable (uniformSampleMeasure T K V n) loss
      (fun D : V × Fin n → Ξ ↦ dfedAvgMOutput M η β gradSample (Function.curry D) wInit)
      ((T : ℝ) ^ (α / (1 + α)) * (Mf * (K : ℝ) * α ^ (1 / (1 + α)) / (n : ℝ) +
          (2 : ℝ) ^ α * (2 * σ * B / ((Fintype.card V : ℝ) * L)) / α ^ (α / (1 + α))) +
      (2 : ℝ) ^ (α + 1) * B * (σ + B) *
        ((K : ℝ) * (c * (1 - β)⁻¹ + 2 * repairedStepConst (mixingRate M))) / α) := by
  intro α D D' hDD' z
  have hcEff : 0 < c * (1 - β)⁻¹ := mul_pos hc (inv_pos.mpr (sub_pos.mpr hβ₁))
  have hlam := hM.mixingRate_lt_one
  exact (dfedAvgM_uniform_stability_by_round hM hc hη hβ₀ hβ₁ hL hsmooth hLip hBd
    hcsmooth hB hvar_all hwInit hK hfloor₁ hfloorT D D' hDD' z).trans
    (repairedStabilityBoundByRound_floor_le hBd.1 hLip.1 (hvar_all D).1 hcEff hcEff₁ hL
      hlam.1 hlam.2.le hK hT hfloor₁ (N := Fintype.card V) (n := n))

/-- Zero-momentum (`β = 0`) specialization (`DFedAvg`) of
`dfedAvgM_uniform_stability_by_round`. -/
theorem dfedAvg_uniform_stability {T K n : ℕ} [NeZero n]
    {V E Ξ : Type*} [Fintype V] [DecidableEq V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : SimpleGraph V} {M : Matrix V V ℝ} (hM : IsMixingMatrix G M)
    {c : ℝ} (hc : 0 < c) {η : ℕ → ℝ} (hη : ∀ r : ℕ, 0 ≤ η r ∧ η r ≤ c / ((r + 1 : ℕ) : ℝ))
    {L σ B Mf : ℝ} (hL : 0 < L)
    {loss : E → Ξ → ℝ} {f : V → E → ℝ} {gradF : V → E → E} {gradSample : E → Ξ → E}
    (hsmooth : IsPerSampleSmooth L loss gradSample) (hLip : IsPerSampleLipschitz B loss)
    (hBd : IsPerSampleNonnegBounded Mf loss) (hcsmooth : IsClientSmooth L f gradF)
    (hB : HasBoundedLocalGradNorm B gradF)
    (hvar_all : ∀ D : V × Fin n → Ξ, HasBoundedLocalGradVar σ gradF gradSample (Function.curry D))
    {wInit : V → E} {w0 : E} (hwInit : ∀ i : V, wInit i = w0)
    (hK : 1 ≤ K) {t₀ : ℕ} (ht₀ : 1 ≤ t₀) (ht₀T : t₀ ≤ T) :
    IsUniformlyStable (uniformSampleMeasure T K V n) loss
      (fun D : V × Fin n → Ξ ↦ dfedAvgMOutput M η 0 gradSample (Function.curry D) wInit)
      (repairedStabilityBoundByRound Mf B σ L c (Fintype.card V) n K T t₀ (mixingRate M)) := by
  simpa using dfedAvgM_uniform_stability_by_round hM hc hη
    (le_rfl : (0 : ℝ) ≤ 0) (zero_lt_one : (0 : ℝ) < 1) hL hsmooth hLip hBd
    hcsmooth hB hvar_all hwInit hK ht₀ ht₀T

/-- Expected generalization error bound for `DFedAvgM` deduced from uniform stability via
`abs_expected_genError_le_of_isUniformlyStable_fintype`. -/
theorem abs_expected_genError_dfedAvgM_le {T K n : ℕ} [NeZero n]
    {V E Ξ : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Finite Ξ] [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν]
    {G : SimpleGraph V} {M : Matrix V V ℝ} (hM : IsMixingMatrix G M)
    {c : ℝ} (hc : 0 < c) {η : ℕ → ℝ} (hη : ∀ r : ℕ, 0 ≤ η r ∧ η r ≤ c / ((r + 1 : ℕ) : ℝ))
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {L σ B Mf : ℝ} (hL : 0 < L)
    {loss : E → Ξ → ℝ} {f : V → E → ℝ} {gradF : V → E → E} {gradSample : E → Ξ → E}
    (hsmooth : IsPerSampleSmooth L loss gradSample) (hLip : IsPerSampleLipschitz B loss)
    (hBd : IsPerSampleNonnegBounded Mf loss) (hcsmooth : IsClientSmooth L f gradF)
    (hB : HasBoundedLocalGradNorm B gradF)
    (hvar_all : ∀ D : V × Fin n → Ξ, HasBoundedLocalGradVar σ gradF gradSample (Function.curry D))
    {wInit : V → E} {w0 : E} (hwInit : ∀ i : V, wInit i = w0)
    (hK : 1 ≤ K) {t₀ : ℕ} (ht₀ : 1 ≤ t₀) (ht₀T : t₀ ≤ T) :
    |∫ D : V × Fin n → Ξ, ∫ ξ : SampleSpace T K V n,
        genError ν loss D (dfedAvgMOutput M η β gradSample (Function.curry D) wInit ξ)
      ∂(uniformSampleMeasure T K V n) ∂(Measure.pi fun _ : V × Fin n ↦ ν)| ≤
    repairedStabilityBoundByRound Mf B σ L (c * (1 - β)⁻¹) (Fintype.card V) n K T t₀
      (mixingRate M) :=
  abs_expected_genError_le_of_isUniformlyStable_fintype ν (uniformSampleMeasure T K V n) loss
    (fun D : V × Fin n → Ξ ↦ dfedAvgMOutput M η β gradSample (Function.curry D) wInit)
    (repairedStabilityBoundByRound Mf B σ L (c * (1 - β)⁻¹) (Fintype.card V) n K T t₀
      (mixingRate M))
    (dfedAvgM_uniform_stability_by_round hM hc hη hβ₀ hβ₁ hL hsmooth hLip hBd
      hcsmooth hB hvar_all hwInit hK ht₀ ht₀T)

/-- `repairedStabilityBound` is strictly increasing in the mixing rate `λ ∈ (0, 1)` whenever
`0 < B`, `0 ≤ σ`, `0 < c`, `0 < L`, and `1 ≤ K`. -/
theorem strictMonoOn_repairedStabilityBound {Mf B σ L c : ℝ}
    (hB : 0 < B) (hσ : 0 ≤ σ) (hc : 0 < c) (hL : 0 < L) {N n K T : ℕ} (hK : 1 ≤ K) :
    StrictMonoOn (repairedStabilityBound Mf B σ L c N n K T) (Set.Ioo 0 1) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hlt; have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hpref_pos : 0 < 2 * B * (σ + B) * (K : ℝ) / (c * L * (K : ℝ)) := by positivity
  have hC_lt := strictMonoOn_repairedStepConst hlam₁ hlam₂ hlt
  rw [repairedStabilityBound_apply, repairedStabilityBound_apply]
  have hdiff : B * (σ + B) * ((K : ℝ) * (c + 2 * repairedStepConst lam₂)) / (c * L * K) -
      B * (σ + B) * ((K : ℝ) * (c + 2 * repairedStepConst lam₁)) / (c * L * K) =
      (2 * B * (σ + B) * (K : ℝ) / (c * L * K)) *
        (repairedStepConst lam₂ - repairedStepConst lam₁) := by
    ring
  linarith [mul_pos hpref_pos (sub_pos.mpr hC_lt)]

end MainTheorem

end Papers.arxiv_2112_15486
