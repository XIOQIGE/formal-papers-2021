module

public import Papers.arxiv_2112_15486.ConvergenceConstants
public import Papers.arxiv_2112_15486.DFedAvgM
public import Papers.arxiv_2112_15486.MixingMatrix

/-!
# General Nonconvex Convergence of DFedAvgM

This module formalizes the general nonconvex stationarity rate and best-iterate bounds for
Decentralized Federated Averaging with Momentum (DFedAvgM) from Yifan Hua, Kevin Miller, Andrea L.
Bertozzi, Chen Qian, and Bao Wang, *"Efficient and Reliable Overlay Networks for Decentralized
Federated Learning"* (`arXiv:2112.15486v1`, `CC0 1.0`), `main.tex`
(Section 2.1 `\label{thm:gen-nonconvexity}`, lines 266–284, and Appendix A
`\label{thm:gen-nonconvexity-restate}`, lines 712–725), building on the rate constants in
`Papers.«arxiv-2112.15486».ConvergenceConstants`:

- **Main convergence theorems**: `dfedAvgM_nonconvex_convergence`,
  `dfedAvgM_nonconvex_convergence_iInf`, `dfedAvg_nonconvex_convergence`, and
  `dfedAvg_nonconvex_convergence_centralized` (all in `namespace Papers.«arxiv-2112.15486»`).
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2112_15486

/-! ### 1. Stochastic Noise Orthogonality and One-Round Smooth Descent -/

section SmoothDescent

private noncomputable def avgClientIter (T K : ℕ) {n : ℕ} [NeZero n] {V E Ξ : Type*} [Fintype V]
    [AddCommGroup E] [Module ℝ E] (M : Matrix V V ℝ) (η β : ℝ) (gradSample : E → Ξ → E)
    (D : V → Fin n → Ξ) (wInit : V → E) (ξ : SampleSpace T K V n) (t : ℕ) : E :=
  meanClientState (dfedAvgMRoundInit K M (fun _ ↦ η) β gradSample D wInit (sampleToSeq ξ) t)

private noncomputable def clientDriftSq (T K : ℕ) {n : ℕ} [NeZero n] {V E Ξ : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : Matrix V V ℝ) (η β : ℝ)
    (gradSample : E → Ξ → E) (D : V → Fin n → Ξ) (wInit : V → E) (t s : ℕ) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∫ ξ : SampleSpace T K V n,
    ‖dfedAvgMClientState K M (fun _ ↦ η) β gradSample D wInit (sampleToSeq ξ) t s i -
      avgClientIter T K M η β gradSample D wInit ξ t‖ ^ 2 ∂(uniformSampleMeasure T K V n)

private noncomputable def roundConsensusSq (T K : ℕ) {n : ℕ} [NeZero n] {V E Ξ : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : Matrix V V ℝ) (η β : ℝ)
    (gradSample : E → Ξ → E) (D : V → Fin n → Ξ) (wInit : V → E) (t : ℕ) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∫ ξ : SampleSpace T K V n,
    ‖dfedAvgMRoundInit K M (fun _ ↦ η) β gradSample D wInit (sampleToSeq ξ) t i -
      avgClientIter T K M η β gradSample D wInit ξ t‖ ^ 2 ∂(uniformSampleMeasure T K V n)

private lemma usmIntegral_add {T K n : ℕ} [NeZero n] {V : Type*} [Fintype V]
    (f g : SampleSpace T K V n → ℝ) : ∫ ξ, (f ξ + g ξ) ∂(uniformSampleMeasure T K V n) =
      (∫ ξ, f ξ ∂(uniformSampleMeasure T K V n)) + ∫ ξ, g ξ ∂(uniformSampleMeasure T K V n) := by
  simp only [integral_uniformSampleMeasure, Finset.sum_add_distrib, mul_add]

private lemma usmIntegral_sub {T K n : ℕ} [NeZero n] {V : Type*} [Fintype V]
    (f g : SampleSpace T K V n → ℝ) : ∫ ξ, (f ξ - g ξ) ∂(uniformSampleMeasure T K V n) =
      (∫ ξ, f ξ ∂(uniformSampleMeasure T K V n)) - ∫ ξ, g ξ ∂(uniformSampleMeasure T K V n) := by
  simp only [integral_uniformSampleMeasure, Finset.sum_sub_distrib, mul_sub]

private lemma usmIntegral_const_mul {T K n : ℕ} [NeZero n] {V : Type*} [Fintype V] (c : ℝ)
    (f : SampleSpace T K V n → ℝ) : ∫ ξ, c * f ξ ∂(uniformSampleMeasure T K V n) =
      c * ∫ ξ, f ξ ∂(uniformSampleMeasure T K V n) := by
  simp only [integral_uniformSampleMeasure, ← Finset.mul_sum]; ring

private lemma usmIntegral_sum {ι : Type*} {T K n : ℕ} [NeZero n] {V : Type*} [Fintype V]
    (s : Finset ι) (f : ι → SampleSpace T K V n → ℝ) :
    ∫ ξ, (∑ i ∈ s, f i ξ) ∂(uniformSampleMeasure T K V n) =
      ∑ i ∈ s, ∫ ξ, f i ξ ∂(uniformSampleMeasure T K V n) := by
  simp only [integral_uniformSampleMeasure, Finset.mul_sum]; rw [Finset.sum_comm]

private lemma usmIntegral_mono {T K n : ℕ} [NeZero n] {V : Type*} [Fintype V]
    {f g : SampleSpace T K V n → ℝ} (hfg : ∀ ξ, f ξ ≤ g ξ) :
    ∫ ξ, f ξ ∂(uniformSampleMeasure T K V n) ≤ ∫ ξ, g ξ ∂(uniformSampleMeasure T K V n) := by
  simp only [integral_uniformSampleMeasure]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ ↦ hfg ξ)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

private lemma norm_add_sq_le_two_mul {E : Type*} [NormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2; nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

private lemma norm_sum_four_sq_le {E : Type*} [NormedAddCommGroup E] (a b c d : E) :
    ‖a + b + c + d‖ ^ 2 ≤ 4 * ‖a‖ ^ 2 + 4 * ‖b‖ ^ 2 + 4 * ‖c‖ ^ 2 + 4 * ‖d‖ ^ 2 := by
  rw [show a + b + c + d = (a + b) + (c + d) by abel]
  linarith [norm_add_sq_le_two_mul (a + b) (c + d), norm_add_sq_le_two_mul a b,
    norm_add_sq_le_two_mul c d]

private lemma norm_sum_smul_sq_le_weighted {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (v : ι → E) :
    ‖∑ i ∈ s, w i • v i‖ ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * ‖v i‖ ^ 2 := by
  have htri : ‖∑ i ∈ s, w i • v i‖ ≤ ∑ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * ‖v i‖) :=
    (norm_sum_le s _).trans <| Finset.sum_le_sum fun i hi ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i hi), ← mul_assoc,
        Real.mul_self_sqrt (hw i hi)]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt s (fun i ↦ Real.sqrt (w i))
    (fun i ↦ Real.sqrt (w i) * ‖v i‖)
  have hsum1 : ∑ i ∈ s, Real.sqrt (w i) ^ 2 = ∑ i ∈ s, w i :=
    Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hw i hi)
  have hsum2 : ∑ i ∈ s, (Real.sqrt (w i) * ‖v i‖) ^ 2 = ∑ i ∈ s, w i * ‖v i‖ ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ by rw [mul_pow, Real.sq_sqrt (hw i hi)]
  have hle := htri.trans hcs; rw [hsum1, hsum2] at hle
  calc ‖∑ i ∈ s, w i • v i‖ ^ 2 ≤
        (Real.sqrt (∑ i ∈ s, w i) * Real.sqrt (∑ i ∈ s, w i * ‖v i‖ ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = (∑ i ∈ s, w i) * ∑ i ∈ s, w i * ‖v i‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg hw),
        Real.sq_sqrt (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (sq_nonneg _))]

private lemma norm_meanClientState_sq_le {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (X : V → E) :
    ‖meanClientState X‖ ^ 2 ≤ (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖X i‖ ^ 2 := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [meanClientState_apply]
  simpa [← Finset.smul_sum, hcard, ← Finset.mul_sum] using
    norm_sum_smul_sq_le_weighted Finset.univ (w := fun _ : V ↦ (Fintype.card V : ℝ)⁻¹)
      (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) X

private noncomputable def stochGradErr {T K n : ℕ} [NeZero n] {V E Ξ : Type*} [Fintype V]
    [AddCommGroup E] [Module ℝ E] (M : Matrix V V ℝ) (η : ℕ → ℝ) (β : ℝ) (gradF : V → E → E)
    (gradSample : E → Ξ → E) (D : V → Fin n → Ξ) (wInit : V → E) (ξ : SampleSpace T K V n)
    (t : Fin T) (s : Fin K) (i : V) : E :=
  gradSample (dfedAvgMClientState K M η β gradSample D wInit (sampleToSeq ξ) t.1 s.1 i)
    (D i (ξ t i s)) -
    gradF i (dfedAvgMClientState K M η β gradSample D wInit (sampleToSeq ξ) t.1 s.1 i)

private lemma integral_inner_stochGradErr_eq_zero_of_lt {T K n : ℕ} [NeZero n] {V E Ξ : Type*}
    [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : Matrix V V ℝ) (η : ℕ → ℝ)
    (β : ℝ) {gradF : V → E → E} {gradSample : E → Ξ → E} {D : V → Fin n → Ξ}
    (hunbiased : ∀ (i : V) (w : E), localEmpGrad gradSample (D i) w = gradF i w)
    (wInit : V → E) (t : Fin T) {s₁ s₂ : Fin K} (hs : s₁.1 < s₂.1) (i₁ i₂ : V) :
    ∫ ξ : SampleSpace T K V n,
      ⟪stochGradErr M η β gradF gradSample D wInit ξ t s₁ i₁,
        stochGradErr M η β gradF gradSample D wInit ξ t s₂ i₂⟫
      ∂(uniformSampleMeasure T K V n) = 0 := by
  classical
  rw [integral_uniformSampleMeasure_updateSample t i₂ s₂]
  have hpt : ∀ ξ : SampleSpace T K V n, (n : ℝ)⁻¹ * ∑ l : Fin n,
      ⟪stochGradErr M η β gradF gradSample D wInit (updateSample ξ t i₂ s₂ l) t s₁ i₁,
        stochGradErr M η β gradF gradSample D wInit (updateSample ξ t i₂ s₂ l) t s₂ i₂⟫ = 0 := by
    intro ξ
    have hleft : ∀ l : Fin n,
        stochGradErr M η β gradF gradSample D wInit (updateSample ξ t i₂ s₂ l) t s₁ i₁ =
          stochGradErr M η β gradF gradSample D wInit ξ t s₁ i₁ := fun l ↦ by
      have hw := congrFun (dfedAvgMClientState_congr (K := K) (M := M) (η := η) (β := β)
        (gradSample := gradSample) (D := D) (wInit := wInit)
        (ω := sampleToSeq (updateSample ξ t i₂ s₂ l)) (ω' := sampleToSeq ξ) (t := t.1) (k := s₁.1)
        (fun t' ht' i' r' hr' ↦ by
          congr 1
          rw [sampleToSeq_apply, sampleToSeq_apply]
          simp only [ht'.trans t.2, ↓reduceDIte, hr']
          rw [updateSample_apply]
          split_ifs with h
          · exact False.elim (ht'.ne (congrArg Fin.val h.1))
          · rfl)
        (fun i' r' hr' ↦ by
          congr 1
          rw [sampleToSeq_apply, sampleToSeq_apply]
          simp only [t.2, ↓reduceDIte, hr'.trans s₁.2]
          rw [updateSample_apply]
          split_ifs with h
          · exact False.elim ((hr'.trans hs).ne (congrArg Fin.val h.2.2))
          · rfl)) i₁
      have hcoord : updateSample ξ t i₂ s₂ l t i₁ s₁ = ξ t i₁ s₁ := by
        rw [updateSample_apply]; split_ifs with h
        · exact False.elim (hs.ne (congrArg Fin.val h.2.2))
        · rfl
      simp only [stochGradErr, hcoord]; rw [hw]
    have hright : ∀ l : Fin n,
        stochGradErr M η β gradF gradSample D wInit (updateSample ξ t i₂ s₂ l) t s₂ i₂ =
          gradSample (dfedAvgMClientState K M η β gradSample D wInit (sampleToSeq ξ) t.1 s₂.1 i₂)
            (D i₂ l) - gradF i₂
            (dfedAvgMClientState K M η β gradSample D wInit (sampleToSeq ξ) t.1 s₂.1 i₂) := by
      intro l; simp only [stochGradErr]
      rw [updateSample_apply_self, dfedAvgMClientState_sampleToSeq_updateSample]
    simp_rw [hleft, hright, ← inner_sum, ← real_inner_smul_right]
    rw [Finset.sum_sub_distrib, smul_sub, ← localEmpGrad_apply, hunbiased,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ n,
      smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)), one_smul, sub_self,
      inner_zero_right]
  simp_rw [hpt, MeasureTheory.integral_zero]

private lemma integral_inner_meanStochGradErr_eq_zero_of_ne {T K n : ℕ} [NeZero n]
    {V E Ξ : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : Matrix V V ℝ) (η : ℕ → ℝ) (β : ℝ)
    {gradF : V → E → E} {gradSample : E → Ξ → E} {D : V → Fin n → Ξ}
    (hunbiased : ∀ (i : V) (w : E), localEmpGrad gradSample (D i) w = gradF i w)
    (wInit : V → E) (t : Fin T) {s₁ s₂ : Fin K} (hne : s₁ ≠ s₂) :
    ∫ ξ : SampleSpace T K V n,
      ⟪meanClientState (stochGradErr M η β gradF gradSample D wInit ξ t s₁),
        meanClientState (stochGradErr M η β gradF gradSample D wInit ξ t s₂)⟫
      ∂(uniformSampleMeasure T K V n) = 0 := by
  have hval := Fin.val_ne_of_ne hne
  simp only [meanClientState_apply, real_inner_smul_left, real_inner_smul_right,
    sum_inner, inner_sum, Finset.mul_sum, usmIntegral_sum, usmIntegral_const_mul]
  refine Finset.sum_eq_zero fun i₂ _ ↦ Finset.sum_eq_zero fun i₁ _ ↦ ?_
  rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
  · rw [integral_inner_stochGradErr_eq_zero_of_lt M η β hunbiased wInit t hlt i₁ i₂,
      mul_zero, mul_zero]
  · have hcomm : ∀ (j₁ j₂ : V),
        ∫ ξ : SampleSpace T K V n,
          ⟪stochGradErr M η β gradF gradSample D wInit ξ t s₁ j₁,
            stochGradErr M η β gradF gradSample D wInit ξ t s₂ j₂⟫
          ∂(uniformSampleMeasure T K V n) =
        ∫ ξ : SampleSpace T K V n,
          ⟪stochGradErr M η β gradF gradSample D wInit ξ t s₂ j₂,
            stochGradErr M η β gradF gradSample D wInit ξ t s₁ j₁⟫
          ∂(uniformSampleMeasure T K V n) := fun j₁ j₂ ↦
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ real_inner_comm _ _)
    rw [hcomm, integral_inner_stochGradErr_eq_zero_of_lt M η β hunbiased wInit t hgt i₂ i₁,
      mul_zero, mul_zero]

private lemma integral_norm_sum_meanStochGradErr_sq_le {T K n : ℕ} [NeZero n]
    {V E Ξ : Type*} [Fintype V] [Nonempty V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : Matrix V V ℝ) (η : ℕ → ℝ) (β : ℝ)
    {σ : ℝ} {gradF : V → E → E} {gradSample : E → Ξ → E} {D : V → Fin n → Ξ}
    (hunbiased : ∀ (i : V) (w : E), localEmpGrad gradSample (D i) w = gradF i w)
    (hblgv : HasBoundedLocalGradVar σ gradF gradSample D) (wInit : V → E) (t : Fin T) :
    ∫ ξ : SampleSpace T K V n, ‖∑ s : Fin K, momentumWeight K β s.1 •
      meanClientState (stochGradErr M η β gradF gradSample D wInit ξ t s)‖ ^ 2
      ∂(uniformSampleMeasure T K V n) ≤
      (∑ s ∈ Finset.range K, momentumWeight K β s ^ 2) * σ ^ 2 := by
  let μ := uniformSampleMeasure T K V n
  let e : SampleSpace T K V n → Fin K → E := fun ξ s ↦
    meanClientState (stochGradErr M η β gradF gradSample D wInit ξ t s)
  have hexp : ∀ ξ, ‖∑ s : Fin K, momentumWeight K β s.1 • e ξ s‖ ^ 2 = ∑ s₁ : Fin K,
      ∑ s₂ : Fin K, (momentumWeight K β s₁.1 * momentumWeight K β s₂.1) * ⟪e ξ s₁, e ξ s₂⟫ := by
    intro ξ; rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_; rw [inner_sum]
    refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hexp), usmIntegral_sum]
  have hdiag : ∀ s₁ : Fin K,
      (∫ ξ, ∑ s₂ : Fin K, (momentumWeight K β s₁.1 * momentumWeight K β s₂.1) *
        ⟪e ξ s₁, e ξ s₂⟫ ∂μ) = momentumWeight K β s₁.1 ^ 2 * ∫ ξ, ‖e ξ s₁‖ ^ 2 ∂μ := fun s₁ ↦ by
    rw [usmIntegral_sum, Finset.sum_eq_single s₁]
    · have hself : ∀ ξ, (momentumWeight K β s₁.1 * momentumWeight K β s₁.1) *
          ⟪e ξ s₁, e ξ s₁⟫ = momentumWeight K β s₁.1 ^ 2 * ‖e ξ s₁‖ ^ 2 := fun ξ ↦ by
        rw [real_inner_self_eq_norm_sq]; ring
      rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hself),
        usmIntegral_const_mul]
    · intro s₂ _ hne; rw [usmIntegral_const_mul,
        integral_inner_meanStochGradErr_eq_zero_of_ne M η β hunbiased wInit t hne.symm, mul_zero]
    · intro hs₁; exact False.elim (hs₁ (Finset.mem_univ s₁))
  rw [show ∑ s₁ : Fin K, ∫ ξ, ∑ s₂ : Fin K, (momentumWeight K β s₁.1 * momentumWeight K β s₂.1) *
      ⟪e ξ s₁, e ξ s₂⟫ ∂(uniformSampleMeasure T K V n) =
    ∑ s₁ : Fin K, momentumWeight K β s₁.1 ^ 2 * ∫ ξ, ‖e ξ s₁‖ ^ 2 ∂μ from
    Finset.sum_congr rfl fun s₁ _ ↦ hdiag s₁]
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hvar_s : ∀ s : Fin K, ∫ ξ, ‖e ξ s‖ ^ 2 ∂μ ≤ σ ^ 2 := fun s ↦ by
    calc ∫ ξ, ‖e ξ s‖ ^ 2 ∂μ ≤
          ∫ ξ, (Fintype.card V : ℝ)⁻¹ *
            ∑ i : V, ‖stochGradErr M η β gradF gradSample D wInit ξ t s i‖ ^ 2 ∂μ :=
          usmIntegral_mono fun ξ ↦ norm_meanClientState_sq_le _
      _ = (Fintype.card V : ℝ)⁻¹ *
            ∑ i : V, ∫ ξ, ‖stochGradErr M η β gradF gradSample D wInit ξ t s i‖ ^ 2 ∂μ := by
          rw [usmIntegral_const_mul, usmIntegral_sum]
      _ ≤ (Fintype.card V : ℝ)⁻¹ * ∑ _i : V, σ ^ 2 := by
          gcongr with i _; exact integral_uniformSampleMeasure_grad_sq_le M η β hblgv wInit t i s
      _ = σ ^ 2 := by simp [hcard]
  calc ∑ s : Fin K, momentumWeight K β s.1 ^ 2 * ∫ ξ, ‖e ξ s‖ ^ 2 ∂μ ≤
        ∑ s : Fin K, momentumWeight K β s.1 ^ 2 * σ ^ 2 :=
      Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hvar_s s) (sq_nonneg _)
    _ = (∑ s ∈ Finset.range K, momentumWeight K β s ^ 2) * σ ^ 2 := by
      rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (f := fun s ↦ momentumWeight K β s ^ 2)]

private lemma one_round_smooth_descent {T K n : ℕ} [NeZero n] {V E Ξ : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : SimpleGraph V} {M : Matrix V V ℝ} (hM : IsMixingMatrix G M) {L σ η β : ℝ}
    {fLocal : V → E → ℝ} {gradF : V → E → E} {gradSample : E → Ξ → E} {D : V → Fin n → Ξ}
    (hsmooth : IsClientSmooth L fLocal gradF)
    (hunbiased : ∀ (i : V) (w : E), localEmpGrad gradSample (D i) w = gradF i w)
    (hblgv : HasBoundedLocalGradVar σ gradF gradSample D) (hβ₀ : 0 ≤ β) (hη₀ : 0 < η)
    (hLQη : L * cumulMomentumWeight K β * η ≤ 1 / 2) (wInit : V → E) (t : Fin T) :
    2 * (∫ ξ : SampleSpace T K V n,
          globalObj fLocal (avgClientIter T K M η β gradSample D wInit ξ (t.1 + 1))
          ∂(uniformSampleMeasure T K V n) -
        ∫ ξ : SampleSpace T K V n,
          globalObj fLocal (avgClientIter T K M η β gradSample D wInit ξ t.1)
          ∂(uniformSampleMeasure T K V n)) ≤
      -(η * cumulMomentumWeight K β) * ∫ ξ : SampleSpace T K V n,
          ‖globalGrad gradF (avgClientIter T K M η β gradSample D wInit ξ t.1)‖ ^ 2
          ∂(uniformSampleMeasure T K V n) +
      2 * L * η ^ 2 * (∑ s ∈ Finset.range K, momentumWeight K β s ^ 2) * σ ^ 2 +
      η * L ^ 2 * ∑ s : Fin K, momentumWeight K β s.1 *
        clientDriftSq T K M η β gradSample D wInit t.1 s.1 := by
  classical
  let μ := uniformSampleMeasure T K V n
  have hglobal_smooth := hasLipschitzGrad_globalObj_of_nonempty hsmooth
  let wCli : SampleSpace T K V n → Fin K → V → E := fun ξ s i ↦
    dfedAvgMClientState K M (fun _ ↦ η) β gradSample D wInit (sampleToSeq ξ) t.1 s.1 i
  let wBar := fun ξ ↦ avgClientIter T K M η β gradSample D wInit ξ t.1
  let wBarNext := fun ξ ↦ avgClientIter T K M η β gradSample D wInit ξ (t.1 + 1)
  let errVec : SampleSpace T K V n → Fin K → E := fun ξ s ↦
    meanClientState (stochGradErr M (fun _ ↦ η) β gradF gradSample D wInit ξ t s)
  let trueVec : SampleSpace T K V n → Fin K → E := fun ξ s ↦
    meanClientState fun i : V ↦ gradF i (wCli ξ s i)
  have hQ_eq : ∑ s : Fin K, momentumWeight K β s.1 = cumulMomentumWeight K β := by
    rw [Fin.sum_univ_eq_sum_range, cumulMomentumWeight_apply]
  have hstep_eq : ∀ ξ, wBarNext ξ - wBar ξ =
      -η • ∑ s : Fin K, momentumWeight K β s.1 • (errVec ξ s + trueVec ξ s) := fun ξ ↦ by
    have hsub := meanClientState_dfedAvgMRoundInit_succ_sub hM.isSymm hM.mulVec_one
      K (fun _ ↦ η) β gradSample D wInit (sampleToSeq ξ) t.1
    change wBarNext ξ - wBar ξ = _ at hsub
    rw [hsub]; simp_rw [← Fin.sum_univ_eq_sum_range]
    have hcomm : ∑ i : V, ∑ s : Fin K, momentumWeight K β s.1 •
          gradSample (wCli ξ s i) (D i (sampleToSeq ξ t.1 i s.1)) =
        ∑ s : Fin K, momentumWeight K β s.1 •
          ∑ i : V, gradSample (wCli ξ s i) (D i (ξ t i s)) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [sampleToSeq_fin]
    rw [hcomm, ← neg_mul, neg_smul, ← smul_smul, Finset.smul_sum, neg_smul]
    refine congrArg (fun x : E ↦ -(η • x)) (Finset.sum_congr rfl fun s _ ↦ ?_)
    rw [smul_comm, ← meanClientState_apply]; congr 1
    simp only [errVec, trueVec, wCli, ← meanClientState_add]; congr 1; ext i
    simp only [Pi.add_apply, stochGradErr]; abel
  have hlin_orth : ∀ s : Fin K, ∫ ξ, ⟪globalGrad gradF (wBar ξ), errVec ξ s⟫ ∂μ = 0 := fun s ↦ by
    simp_rw [errVec, meanClientState_apply, real_inner_smul_right, inner_sum]
    rw [usmIntegral_const_mul, usmIntegral_sum]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_)
    rw [integral_uniformSampleMeasure_updateSample t i s]
    have hinner : ∀ ξ, (n : ℝ)⁻¹ * ∑ l : Fin n,
        ⟪globalGrad gradF (wBar (updateSample ξ t i s l)),
          stochGradErr M (fun _ ↦ η) β gradF gradSample D wInit
            (updateSample ξ t i s l) t s i⟫ = 0 := fun ξ ↦ by
      have hwbar : ∀ l : Fin n, wBar (updateSample ξ t i s l) = wBar ξ := fun l ↦ by
        dsimp only [wBar, avgClientIter]; congr 1
        refine dfedAvgMRoundInit_congr fun t' ht' i' r' hr' ↦ ?_; congr 1
        rw [sampleToSeq_apply, sampleToSeq_apply]; simp only [ht'.trans t.2, ↓reduceDIte, hr']
        rw [updateSample_apply]; split_ifs with h
        · exact False.elim (ht'.ne (congrArg Fin.val h.1))
        · rfl
      have hst : ∀ l : Fin n,
          stochGradErr M (fun _ ↦ η) β gradF gradSample D wInit (updateSample ξ t i s l) t s i =
            gradSample (wCli ξ s i) (D i l) - gradF i (wCli ξ s i) := fun l ↦ by
        simp only [stochGradErr, wCli]
        rw [updateSample_apply_self, dfedAvgMClientState_sampleToSeq_updateSample]
      simp_rw [hwbar, hst, ← inner_sum, ← real_inner_smul_right]
      rw [Finset.sum_sub_distrib, smul_sub, ← localEmpGrad_apply, hunbiased,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ n,
        smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)), one_smul, sub_self,
        inner_zero_right]
    simp_rw [hinner, MeasureTheory.integral_zero]
  have hinner_id : ∀ (ξ : SampleSpace T K V n) (s : Fin K),
      -2 * ⟪globalGrad gradF (wBar ξ), trueVec ξ s⟫ ≤ -‖globalGrad gradF (wBar ξ)‖ ^ 2 -
        ‖trueVec ξ s‖ ^ 2 +
        L ^ 2 * (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖wCli ξ s i - wBar ξ‖ ^ 2 := by
    intro ξ s; have hid := norm_sub_sq_real (globalGrad gradF (wBar ξ)) (trueVec ξ s)
    have hdiff : globalGrad gradF (wBar ξ) - trueVec ξ s =
        meanClientState fun i : V ↦ gradF i (wBar ξ) - gradF i (wCli ξ s i) := by
      simp [globalGrad_apply, trueVec, meanClientState_apply, Finset.sum_sub_distrib, smul_sub]
    have hdiff_le : ‖globalGrad gradF (wBar ξ) - trueVec ξ s‖ ^ 2 ≤
        L ^ 2 * (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖wCli ξ s i - wBar ξ‖ ^ 2 := by
      rw [hdiff]
      calc ‖meanClientState fun i : V ↦ gradF i (wBar ξ) - gradF i (wCli ξ s i)‖ ^ 2 ≤
            (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖gradF i (wBar ξ) - gradF i (wCli ξ s i)‖ ^ 2 :=
            norm_meanClientState_sq_le _
        _ ≤ (Fintype.card V : ℝ)⁻¹ * ∑ i : V, (L * ‖wBar ξ - wCli ξ s i‖) ^ 2 := by
            gcongr with i _; exact (hsmooth i).lipschitz _ _
        _ = L ^ 2 * (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖wCli ξ s i - wBar ξ‖ ^ 2 := by
            simp_rw [mul_pow, norm_sub_rev (wBar ξ)]; rw [← Finset.mul_sum]; ring
    linarith
  have hquad_step : ∫ ξ, ‖wBarNext ξ - wBar ξ‖ ^ 2 ∂μ ≤
      2 * η ^ 2 * (∑ s ∈ Finset.range K, momentumWeight K β s ^ 2) * σ ^ 2 +
      2 * η ^ 2 * cumulMomentumWeight K β *
        ∑ s : Fin K, momentumWeight K β s.1 * ∫ ξ, ‖trueVec ξ s‖ ^ 2 ∂μ := by
    have hpt_sq : ∀ ξ, ‖wBarNext ξ - wBar ξ‖ ^ 2 ≤
        2 * η ^ 2 * ‖∑ s : Fin K, momentumWeight K β s.1 • errVec ξ s‖ ^ 2 +
        2 * η ^ 2 * cumulMomentumWeight K β *
          ∑ s : Fin K, momentumWeight K β s.1 * ‖trueVec ξ s‖ ^ 2 := fun ξ ↦ by
      rw [hstep_eq ξ, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hη₀.le, mul_pow,
        show ∑ s : Fin K, momentumWeight K β s.1 • (errVec ξ s + trueVec ξ s) =
          (∑ s : Fin K, momentumWeight K β s.1 • errVec ξ s) +
            (∑ s : Fin K, momentumWeight K β s.1 • trueVec ξ s) by
          simp_rw [smul_add, Finset.sum_add_distrib]]
      have h2 := norm_add_sq_le_two_mul (∑ s : Fin K, momentumWeight K β s.1 • errVec ξ s)
        (∑ s : Fin K, momentumWeight K β s.1 • trueVec ξ s)
      have hcs := norm_sum_smul_sq_le_weighted Finset.univ
        (fun s _ ↦ momentumWeight_nonneg hβ₀ K s.1) (trueVec ξ)
      rw [hQ_eq] at hcs; nlinarith [sq_nonneg η]
    calc ∫ ξ, ‖wBarNext ξ - wBar ξ‖ ^ 2 ∂μ ≤
          ∫ ξ, (2 * η ^ 2 * ‖∑ s : Fin K, momentumWeight K β s.1 • errVec ξ s‖ ^ 2 +
            2 * η ^ 2 * cumulMomentumWeight K β *
              ∑ s : Fin K, momentumWeight K β s.1 * ‖trueVec ξ s‖ ^ 2) ∂μ := usmIntegral_mono hpt_sq
      _ = 2 * η ^ 2 * (∫ ξ, ‖∑ s : Fin K, momentumWeight K β s.1 • errVec ξ s‖ ^ 2 ∂μ) +
          2 * η ^ 2 * cumulMomentumWeight K β *
            ∑ s : Fin K, momentumWeight K β s.1 * ∫ ξ, ‖trueVec ξ s‖ ^ 2 ∂μ := by
          rw [usmIntegral_add, usmIntegral_const_mul (2 * η ^ 2),
            usmIntegral_const_mul (2 * η ^ 2 * cumulMomentumWeight K β), usmIntegral_sum]
          congr 2; exact Finset.sum_congr rfl fun s _ ↦ usmIntegral_const_mul _ _
      _ ≤ 2 * η ^ 2 * (∑ s ∈ Finset.range K, momentumWeight K β s ^ 2) * σ ^ 2 +
          2 * η ^ 2 * cumulMomentumWeight K β *
            ∑ s : Fin K, momentumWeight K β s.1 * ∫ ξ, ‖trueVec ξ s‖ ^ 2 ∂μ := by
          have horth := integral_norm_sum_meanStochGradErr_sq_le (K := K) M (fun _ ↦ η) β
            hunbiased hblgv wInit t
          have hmul := mul_le_mul_of_nonneg_left horth (show 0 ≤ 2 * η ^ 2 by positivity)
          dsimp only [μ]
          exact (add_le_add hmul le_rfl).trans_eq (by ring)
  have hdesc_pt : ∀ ξ, 2 * (globalObj fLocal (wBarNext ξ) - globalObj fLocal (wBar ξ)) ≤
      -η * ∑ s : Fin K, momentumWeight K β s.1 *
        (2 * ⟪globalGrad gradF (wBar ξ), errVec ξ s⟫ +
          2 * ⟪globalGrad gradF (wBar ξ), trueVec ξ s⟫) +
      L * ‖wBarNext ξ - wBar ξ‖ ^ 2 := fun ξ ↦ by
    have hsm := hglobal_smooth.apply_le_add_inner_add_div_norm_sq (wBar ξ) (wBarNext ξ)
    have hlin_pt : ⟪globalGrad gradF (wBar ξ), wBarNext ξ - wBar ξ⟫ = -η * ∑ s : Fin K,
        momentumWeight K β s.1 *
          (⟪globalGrad gradF (wBar ξ), errVec ξ s⟫ + ⟪globalGrad gradF (wBar ξ), trueVec ξ s⟫) := by
      rw [hstep_eq ξ, real_inner_smul_right, inner_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [real_inner_smul_right, inner_add_right]
    have htwo_sum : ∑ s : Fin K, momentumWeight K β s.1 *
        (2 * ⟪globalGrad gradF (wBar ξ), errVec ξ s⟫ +
          2 * ⟪globalGrad gradF (wBar ξ), trueVec ξ s⟫) =
      2 * ∑ s : Fin K, momentumWeight K β s.1 *
        (⟪globalGrad gradF (wBar ξ), errVec ξ s⟫ + ⟪globalGrad gradF (wBar ξ), trueVec ξ s⟫) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
    calc 2 * (globalObj fLocal (wBarNext ξ) - globalObj fLocal (wBar ξ)) ≤
          2 * (⟪globalGrad gradF (wBar ξ), wBarNext ξ - wBar ξ⟫ +
            L / 2 * ‖wBarNext ξ - wBar ξ‖ ^ 2) := by linarith [hsm]
      _ = -η * ∑ s : Fin K, momentumWeight K β s.1 *
            (2 * ⟪globalGrad gradF (wBar ξ), errVec ξ s⟫ +
              2 * ⟪globalGrad gradF (wBar ξ), trueVec ξ s⟫) +
          L * ‖wBarNext ξ - wBar ξ‖ ^ 2 := by rw [hlin_pt, htwo_sum]; ring
  have hdesc_int : 2 * (∫ ξ, globalObj fLocal (wBarNext ξ) ∂μ - ∫ ξ, globalObj fLocal (wBar ξ) ∂μ) ≤
      -η * ∑ s : Fin K, momentumWeight K β s.1 *
        (2 * ∫ ξ, ⟪globalGrad gradF (wBar ξ), trueVec ξ s⟫ ∂μ) +
      L * ∫ ξ, ‖wBarNext ξ - wBar ξ‖ ^ 2 ∂μ := by
    rw [← usmIntegral_sub, ← usmIntegral_const_mul]
    calc ∫ ξ, 2 * (globalObj fLocal (wBarNext ξ) - globalObj fLocal (wBar ξ)) ∂μ ≤
          ∫ ξ, (-η * ∑ s : Fin K, momentumWeight K β s.1 *
            (2 * ⟪globalGrad gradF (wBar ξ), errVec ξ s⟫ +
              2 * ⟪globalGrad gradF (wBar ξ), trueVec ξ s⟫) +
            L * ‖wBarNext ξ - wBar ξ‖ ^ 2) ∂μ := usmIntegral_mono hdesc_pt
      _ = -η * ∑ s : Fin K, momentumWeight K β s.1 *
            (2 * ∫ ξ, ⟪globalGrad gradF (wBar ξ), trueVec ξ s⟫ ∂μ) +
          L * ∫ ξ, ‖wBarNext ξ - wBar ξ‖ ^ 2 ∂μ := by
          rw [usmIntegral_add, usmIntegral_const_mul, usmIntegral_const_mul, usmIntegral_sum]
          congr 2; refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [usmIntegral_const_mul, usmIntegral_add, usmIntegral_const_mul, usmIntegral_const_mul,
            hlin_orth s, mul_zero, zero_add]
  have husm_neg : ∀ f : SampleSpace T K V n → ℝ,
      ∫ ξ, -f ξ ∂(uniformSampleMeasure T K V n) = -∫ ξ, f ξ ∂(uniformSampleMeasure T K V n) :=
    fun f ↦ by simp only [integral_uniformSampleMeasure, Finset.sum_neg_distrib, mul_neg]
  have hsum_inner : -η * ∑ s : Fin K, momentumWeight K β s.1 *
        (2 * ∫ ξ, ⟪globalGrad gradF (wBar ξ), trueVec ξ s⟫ ∂μ) ≤
      -(η * cumulMomentumWeight K β) * ∫ ξ, ‖globalGrad gradF (wBar ξ)‖ ^ 2 ∂μ -
        η * ∑ s : Fin K, momentumWeight K β s.1 * ∫ ξ, ‖trueVec ξ s‖ ^ 2 ∂μ +
        η * L ^ 2 * ∑ s : Fin K, momentumWeight K β s.1 *
          clientDriftSq T K M η β gradSample D wInit t.1 s.1 := by
    rw [Finset.mul_sum]
    have hsum : ∑ s : Fin K, -η * (momentumWeight K β s.1 *
          (2 * ∫ ξ, ⟪globalGrad gradF (wBar ξ), trueVec ξ s⟫ ∂μ)) ≤
        ∑ s : Fin K, (-(η * momentumWeight K β s.1) * ∫ ξ, ‖globalGrad gradF (wBar ξ)‖ ^ 2 ∂μ -
          η * momentumWeight K β s.1 * ∫ ξ, ‖trueVec ξ s‖ ^ 2 ∂μ +
          η * L ^ 2 * (momentumWeight K β s.1 *
            clientDriftSq T K M η β gradSample D wInit t.1 s.1)) :=
      Finset.sum_le_sum fun (s : Fin K) _ ↦ by
        have hmono := usmIntegral_mono (T := T) (K := K) (V := V) (n := n) (fun ξ ↦ hinner_id ξ s)
        rw [usmIntegral_add, usmIntegral_sub, usmIntegral_const_mul (-2),
          usmIntegral_const_mul (L ^ 2 * (Fintype.card V : ℝ)⁻¹), usmIntegral_sum] at hmono
        have hmul := mul_le_mul_of_nonneg_left hmono
          (mul_nonneg hη₀.le (momentumWeight_nonneg hβ₀ K s.1))
        rw [husm_neg] at hmul
        calc -η * (momentumWeight K β s.1 *
                (2 * ∫ ξ, ⟪globalGrad gradF (wBar ξ), trueVec ξ s⟫ ∂μ)) =
              η * momentumWeight K β s.1 *
                (-2 * ∫ ξ, ⟪globalGrad gradF (wBar ξ), trueVec ξ s⟫ ∂μ) := by ring
          _ ≤ -(η * momentumWeight K β s.1) * ∫ ξ, ‖globalGrad gradF (wBar ξ)‖ ^ 2 ∂μ -
                η * momentumWeight K β s.1 * ∫ ξ, ‖trueVec ξ s‖ ^ 2 ∂μ +
                η * L ^ 2 * (momentumWeight K β s.1 *
                  clientDriftSq T K M η β gradSample D wInit t.1 s.1) := by
              dsimp only [clientDriftSq, wCli, wBar, μ] at hmul ⊢
              linarith [show η * momentumWeight K β s.1 *
                (-∫ ξ, ‖globalGrad gradF (avgClientIter T K M η β gradSample D wInit ξ t.1)‖ ^ 2
                  ∂uniformSampleMeasure T K V n -
                  ∫ ξ, ‖trueVec ξ s‖ ^ 2 ∂uniformSampleMeasure T K V n +
                  L ^ 2 * (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∫ ξ,
                    ‖dfedAvgMClientState K M (fun _ ↦ η) β gradSample D wInit (sampleToSeq ξ) t.1
                      s.1 i - avgClientIter T K M η β gradSample D wInit ξ t.1‖ ^ 2
                    ∂uniformSampleMeasure T K V n) =
                -(η * momentumWeight K β s.1) *
                  ∫ ξ, ‖globalGrad gradF (avgClientIter T K M η β gradSample D wInit ξ t.1)‖ ^ 2
                    ∂uniformSampleMeasure T K V n -
                  η * momentumWeight K β s.1 *
                    ∫ ξ, ‖trueVec ξ s‖ ^ 2 ∂uniformSampleMeasure T K V n +
                  η * L ^ 2 * (momentumWeight K β s.1 * ((Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∫ ξ,
                    ‖dfedAvgMClientState K M (fun _ ↦ η) β gradSample D wInit (sampleToSeq ξ) t.1
                      s.1 i - avgClientIter T K M η β gradSample D wInit ξ t.1‖ ^ 2
                    ∂uniformSampleMeasure T K V n)) by ring]
    simpa only [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc η, ← Finset.sum_mul,
      ← Finset.mul_sum, neg_mul, Finset.sum_neg_distrib, hQ_eq] using hsum
  have hcancel : L * (2 * η ^ 2 * cumulMomentumWeight K β) ≤ η := by
    rw [show L * (2 * η ^ 2 * cumulMomentumWeight K β) =
      (2 * (L * cumulMomentumWeight K β * η)) * η by ring]; nlinarith
  have htrue_nonneg : 0 ≤ ∑ s : Fin K, momentumWeight K β s.1 * ∫ ξ, ‖trueVec ξ s‖ ^ 2 ∂μ :=
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (momentumWeight_nonneg hβ₀ K s.1)
      (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)
  have hL_quad := mul_le_mul_of_nonneg_left hquad_step hglobal_smooth.nonneg
  rw [show L * (2 * η ^ 2 * (∑ s ∈ Finset.range K, momentumWeight K β s ^ 2) * σ ^ 2 +
      2 * η ^ 2 * cumulMomentumWeight K β *
        ∑ s : Fin K, momentumWeight K β s.1 * ∫ ξ, ‖trueVec ξ s‖ ^ 2 ∂μ) =
    2 * L * η ^ 2 * (∑ s ∈ Finset.range K, momentumWeight K β s ^ 2) * σ ^ 2 +
      (L * (2 * η ^ 2 * cumulMomentumWeight K β)) *
        ∑ s : Fin K, momentumWeight K β s.1 * ∫ ξ, ‖trueVec ξ s‖ ^ 2 ∂μ by ring] at hL_quad
  change 2 * (∫ ξ, globalObj fLocal (wBarNext ξ) ∂μ - ∫ ξ, globalObj fLocal (wBar ξ) ∂μ) ≤
    -(η * cumulMomentumWeight K β) * ∫ ξ, ‖globalGrad gradF (wBar ξ)‖ ^ 2 ∂μ +
    2 * L * η ^ 2 * (∑ s ∈ Finset.range K, momentumWeight K β s ^ 2) * σ ^ 2 +
    η * L ^ 2 * ∑ s : Fin K, momentumWeight K β s.1 *
      clientDriftSq T K M η β gradSample D wInit t.1 s.1
  nlinarith

end SmoothDescent

/-! ### 4. Local Client Drift and Spectral Consensus Contraction -/

section DriftAndConsensus

private lemma momentumWeight_le_of_le {β : ℝ} (hβ : 0 ≤ β) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) (s : ℕ) :
    momentumWeight K₁ β s ≤ momentumWeight K₂ β s := by
  simp only [momentumWeight_apply]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.sub_le_sub_right hK s)) (fun m _ _ ↦ pow_nonneg hβ m)

private lemma cumulMomentumWeight_mono {β : ℝ} (hβ : 0 ≤ β) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    cumulMomentumWeight K₁ β ≤ cumulMomentumWeight K₂ β := by
  simp only [cumulMomentumWeight_apply]
  exact (Finset.sum_le_sum fun s _ ↦ momentumWeight_le_of_le hβ hK s).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK)
      (fun s _ _ ↦ momentumWeight_nonneg hβ K₂ s))

private lemma integral_client_step_sub_init_sq_le {T K n : ℕ} [NeZero n] {V E Ξ : Type*}
    [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : Matrix V V ℝ) (η β : ℝ)
    (gradSample : E → Ξ → E) (D : V → Fin n → Ξ) (hβ₀ : 0 ≤ β) (hη₀ : 0 < η) (wInit : V → E)
    (t : Fin T) {s : ℕ} (hs : s ≤ K) (i : V) :
    ∫ ξ : SampleSpace T K V n,
      ‖dfedAvgMClientState K M (fun _ ↦ η) β gradSample D wInit (sampleToSeq ξ) t.1 s i -
        dfedAvgMRoundInit K M (fun _ ↦ η) β gradSample D wInit (sampleToSeq ξ) t.1 i‖ ^ 2
      ∂(uniformSampleMeasure T K V n) ≤
    η ^ 2 * cumulMomentumWeight K β * ∑ r : Fin K, momentumWeight K β r.1 *
      ∫ ξ : SampleSpace T K V n, ‖gradSample
        (dfedAvgMClientState K M (fun _ ↦ η) β gradSample D wInit (sampleToSeq ξ) t.1 r.1 i)
        (D i (ξ t i r))‖ ^ 2 ∂(uniformSampleMeasure T K V n) := by
  let μ := uniformSampleMeasure T K V n
  let g : SampleSpace T K V n → ℕ → E := fun ξ r ↦
    gradSample (dfedAvgMClientState K M (fun _ ↦ η) β gradSample D wInit (sampleToSeq ξ) t.1 r i)
      (D i (sampleToSeq ξ t.1 i r))
  have hQ_nonneg : 0 ≤ cumulMomentumWeight K β := cumulMomentumWeight_nonneg hβ₀ K
  have hpt : ∀ ξ,
      ‖dfedAvgMClientState K M (fun _ ↦ η) β gradSample D wInit (sampleToSeq ξ) t.1 s i -
        dfedAvgMRoundInit K M (fun _ ↦ η) β gradSample D wInit (sampleToSeq ξ) t.1 i‖ ^ 2 ≤
      η ^ 2 * cumulMomentumWeight K β *
        ∑ r : Fin K, momentumWeight K β r.1 * ‖g ξ r.1‖ ^ 2 := fun ξ ↦ by
    rw [dfedAvgMClientState_apply, dfedAvgMLocal_sub_init, norm_smul, Real.norm_eq_abs,
      abs_neg, abs_of_nonneg hη₀.le, mul_pow]
    have hcs := norm_sum_smul_sq_le_weighted (Finset.range s)
      (fun r _ ↦ momentumWeight_nonneg hβ₀ s r) (g ξ)
    have hQs_le : ∑ r ∈ Finset.range s, momentumWeight s β r ≤ cumulMomentumWeight K β := by
      rw [← cumulMomentumWeight_apply]; exact cumulMomentumWeight_mono hβ₀ hs
    have hsum_le : ∑ r ∈ Finset.range s, momentumWeight s β r * ‖g ξ r‖ ^ 2 ≤
        ∑ r : Fin K, momentumWeight K β r.1 * ‖g ξ r.1‖ ^ 2 := by
      rw [Fin.sum_univ_eq_sum_range (f := fun r ↦ momentumWeight K β r * ‖g ξ r‖ ^ 2)]
      exact (Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right
        (momentumWeight_le_of_le hβ₀ hs r) (sq_nonneg _)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hs)
          (fun r _ _ ↦ mul_nonneg (momentumWeight_nonneg hβ₀ K r) (sq_nonneg _)))
    have h1 := mul_le_mul hQs_le hsum_le (Finset.sum_nonneg fun r _ ↦
      mul_nonneg (momentumWeight_nonneg hβ₀ s r) (sq_nonneg _)) hQ_nonneg
    simp only [g, dfedAvgMClientState_apply] at hcs h1 ⊢; nlinarith [sq_nonneg η]
  calc ∫ ξ, ‖dfedAvgMClientState K M (fun _ ↦ η) β gradSample D wInit (sampleToSeq ξ) t.1 s i -
          dfedAvgMRoundInit K M (fun _ ↦ η) β gradSample D wInit (sampleToSeq ξ) t.1 i‖ ^ 2 ∂μ ≤
        ∫ ξ, η ^ 2 * cumulMomentumWeight K β *
          ∑ r : Fin K, momentumWeight K β r.1 * ‖g ξ r.1‖ ^ 2 ∂μ := usmIntegral_mono hpt
    _ = η ^ 2 * cumulMomentumWeight K β *
          ∑ r : Fin K, momentumWeight K β r.1 * ∫ ξ, ‖g ξ r.1‖ ^ 2 ∂μ := by
        rw [usmIntegral_const_mul, usmIntegral_sum]
        congr 1; exact Finset.sum_congr rfl fun (r : Fin K) _ ↦ usmIntegral_const_mul _ _
    _ = _ := by dsimp only [μ, g]; simp only [sampleToSeq_fin]

private lemma integral_client_stochGrad_norm_sq_le {T K n : ℕ} [NeZero n] {V E Ξ : Type*}
    [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : Matrix V V ℝ) (η : ℕ → ℝ)
    (β : ℝ) {σ B : ℝ} {gradF : V → E → E} {gradSample : E → Ξ → E} {D : V → Fin n → Ξ}
    (hblgv : HasBoundedLocalGradVar σ gradF gradSample D) (hblgn : HasBoundedLocalGradNorm B gradF)
    (wInit : V → E) (t : Fin T) (i : V) (s : Fin K) :
    ∫ ξ : SampleSpace T K V n,
      ‖gradSample (dfedAvgMClientState K M η β gradSample D wInit (sampleToSeq ξ) t.1 s.1 i)
        (D i (ξ t i s))‖ ^ 2 ∂(uniformSampleMeasure T K V n) ≤ 2 * σ ^ 2 + 2 * B ^ 2 := by
  let μ := uniformSampleMeasure T K V n
  have hpt : ∀ ξ : SampleSpace T K V n,
      ‖gradSample (dfedAvgMClientState K M η β gradSample D wInit (sampleToSeq ξ) t.1 s.1 i)
        (D i (ξ t i s))‖ ^ 2 ≤
      2 * ‖stochGradErr M η β gradF gradSample D wInit ξ t s i‖ ^ 2 + 2 * B ^ 2 := fun ξ ↦ by
    rw [show gradSample (dfedAvgMClientState K M η β gradSample D wInit (sampleToSeq ξ) t.1 s.1 i)
          (D i (ξ t i s)) = stochGradErr M η β gradF gradSample D wInit ξ t s i +
        gradF i (dfedAvgMClientState K M η β gradSample D wInit (sampleToSeq ξ) t.1 s.1 i) by
      simp [stochGradErr]]
    linarith [norm_add_sq_le_two_mul (stochGradErr M η β gradF gradSample D wInit ξ t s i)
      (gradF i (dfedAvgMClientState K M η β gradSample D wInit (sampleToSeq ξ) t.1 s.1 i)),
      pow_le_pow_left₀ (norm_nonneg _)
        (hblgn.2 i (dfedAvgMClientState K M η β gradSample D wInit (sampleToSeq ξ) t.1 s.1 i)) 2]
  calc ∫ ξ, ‖gradSample (dfedAvgMClientState K M η β gradSample D wInit (sampleToSeq ξ) t.1 s.1 i)
          (D i (ξ t i s))‖ ^ 2 ∂μ ≤
        ∫ ξ, (2 * ‖stochGradErr M η β gradF gradSample D wInit ξ t s i‖ ^ 2 + 2 * B ^ 2) ∂μ :=
      usmIntegral_mono hpt
    _ = 2 * ∫ ξ, ‖stochGradErr M η β gradF gradSample D wInit ξ t s i‖ ^ 2 ∂μ + 2 * B ^ 2 := by
      rw [usmIntegral_add, usmIntegral_const_mul, MeasureTheory.integral_const,
        MeasureTheory.probReal_univ, one_smul]
    _ ≤ 2 * σ ^ 2 + 2 * B ^ 2 := by
      dsimp only [μ, stochGradErr]
      linarith [integral_uniformSampleMeasure_grad_sq_le M η β hblgv wInit t i s]

private lemma integral_client_stochGrad_decomp_sq_le {T K n : ℕ} [NeZero n] {V E Ξ : Type*}
    [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : Matrix V V ℝ)
    (η : ℕ → ℝ) (β : ℝ) {L σ ζ : ℝ} {fLocal : V → E → ℝ} {gradF : V → E → E}
    {gradSample : E → Ξ → E} {D : V → Fin n → Ξ} (hsmooth : IsClientSmooth L fLocal gradF)
    (hblgv : HasBoundedLocalGradVar σ gradF gradSample D) (hbggv : HasBoundedGlobalGradVar ζ gradF)
    (wInit : V → E) (t : Fin T) (i : V) (s : Fin K) :
    ∫ ξ : SampleSpace T K V n,
      ‖gradSample (dfedAvgMClientState K M η β gradSample D wInit (sampleToSeq ξ) t.1 s.1 i)
        (D i (ξ t i s))‖ ^ 2 ∂(uniformSampleMeasure T K V n) ≤
    4 * σ ^ 2 + 4 * ζ ^ 2 + 4 * L ^ 2 * ∫ ξ : SampleSpace T K V n,
      ‖dfedAvgMClientState K M η β gradSample D wInit (sampleToSeq ξ) t.1 s.1 i -
        meanClientState (dfedAvgMRoundInit K M η β gradSample D wInit (sampleToSeq ξ) t.1)‖ ^ 2
      ∂(uniformSampleMeasure T K V n) +
    4 * ∫ ξ : SampleSpace T K V n, ‖globalGrad gradF (meanClientState
      (dfedAvgMRoundInit K M η β gradSample D wInit (sampleToSeq ξ) t.1))‖ ^ 2
      ∂(uniformSampleMeasure T K V n) := by
  let μ := uniformSampleMeasure T K V n
  let wBar : SampleSpace T K V n → E := fun ξ ↦
    meanClientState (dfedAvgMRoundInit K M η β gradSample D wInit (sampleToSeq ξ) t.1)
  have hpt : ∀ ξ : SampleSpace T K V n,
      ‖gradSample (dfedAvgMClientState K M η β gradSample D wInit (sampleToSeq ξ) t.1 s.1 i)
        (D i (ξ t i s))‖ ^ 2 ≤
      4 * ‖stochGradErr M η β gradF gradSample D wInit ξ t s i‖ ^ 2 +
      4 * L ^ 2 * ‖dfedAvgMClientState K M η β gradSample D wInit (sampleToSeq ξ) t.1 s.1 i -
        wBar ξ‖ ^ 2 + 4 * ζ ^ 2 + 4 * ‖globalGrad gradF (wBar ξ)‖ ^ 2 := fun ξ ↦ by
    let wCli := dfedAvgMClientState K M η β gradSample D wInit (sampleToSeq ξ) t.1 s.1 i
    rw [show gradSample wCli (D i (ξ t i s)) = stochGradErr M η β gradF gradSample D wInit ξ t s i +
        (gradF i wCli - gradF i (wBar ξ)) + (gradF i (wBar ξ) - globalGrad gradF (wBar ξ)) +
        globalGrad gradF (wBar ξ) by simp only [stochGradErr, wCli]; abel]
    have h4 := norm_sum_four_sq_le (stochGradErr M η β gradF gradSample D wInit ξ t s i)
      (gradF i wCli - gradF i (wBar ξ))
      (gradF i (wBar ξ) - globalGrad gradF (wBar ξ)) (globalGrad gradF (wBar ξ))
    have hlip : ‖gradF i wCli - gradF i (wBar ξ)‖ ^ 2 ≤ L ^ 2 * ‖wCli - wBar ξ‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) ((hsmooth i).lipschitz wCli (wBar ξ)) 2
      linarith [show (L * ‖wCli - wBar ξ‖) ^ 2 = L ^ 2 * ‖wCli - wBar ξ‖ ^ 2 by ring]
    linarith [hbggv.2 i (wBar ξ)]
  calc ∫ ξ, ‖gradSample (dfedAvgMClientState K M η β gradSample D wInit (sampleToSeq ξ) t.1 s.1 i)
          (D i (ξ t i s))‖ ^ 2 ∂μ ≤
        ∫ ξ, (4 * ‖stochGradErr M η β gradF gradSample D wInit ξ t s i‖ ^ 2 +
          4 * L ^ 2 * ‖dfedAvgMClientState K M η β gradSample D wInit (sampleToSeq ξ) t.1 s.1 i -
            wBar ξ‖ ^ 2 + 4 * ζ ^ 2 + 4 * ‖globalGrad gradF (wBar ξ)‖ ^ 2) ∂μ :=
      usmIntegral_mono hpt
    _ = 4 * ∫ ξ, ‖stochGradErr M η β gradF gradSample D wInit ξ t s i‖ ^ 2 ∂μ +
        4 * L ^ 2 * ∫ ξ, ‖dfedAvgMClientState K M η β gradSample D wInit (sampleToSeq ξ) t.1 s.1 i -
          wBar ξ‖ ^ 2 ∂μ + 4 * ζ ^ 2 + 4 * ∫ ξ, ‖globalGrad gradF (wBar ξ)‖ ^ 2 ∂μ := by
      rw [usmIntegral_add, usmIntegral_add, usmIntegral_add, usmIntegral_const_mul,
        usmIntegral_const_mul, usmIntegral_const_mul 4 (fun ξ ↦ ‖globalGrad gradF (wBar ξ)‖ ^ 2),
        MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
    _ ≤ 4 * σ ^ 2 + 4 * ζ ^ 2 +
        4 * L ^ 2 * ∫ ξ, ‖dfedAvgMClientState K M η β gradSample D wInit (sampleToSeq ξ) t.1 s.1 i -
          wBar ξ‖ ^ 2 ∂μ + 4 * ∫ ξ, ‖globalGrad gradF (wBar ξ)‖ ^ 2 ∂μ := by
      dsimp only [μ, stochGradErr]
      linarith [integral_uniformSampleMeasure_grad_sq_le M η β hblgv wInit t i s]

private lemma local_drift_weighted_sum_le {T K n : ℕ} [NeZero n]
    {V E Ξ : Type*} [Fintype V] [Nonempty V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : Matrix V V ℝ)
    {L σ ζ η β : ℝ} {fLocal : V → E → ℝ} {gradF : V → E → E}
    {gradSample : E → Ξ → E} {D : V → Fin n → Ξ}
    (hsmooth : IsClientSmooth L fLocal gradF)
    (hblgv : HasBoundedLocalGradVar σ gradF gradSample D) (hbggv : HasBoundedGlobalGradVar ζ gradF)
    (hβ₀ : 0 ≤ β) (hη₀ : 0 < η) (hLQη : L * cumulMomentumWeight K β * η ≤ 1 / 4)
    (wInit : V → E) (t : Fin T) :
    ∑ s : Fin K, momentumWeight K β s.1 * clientDriftSq T K M η β gradSample D wInit t.1 s.1 ≤
      16 * η ^ 2 * cumulMomentumWeight K β ^ 3 * (σ ^ 2 + ζ ^ 2 + ∫ ξ : SampleSpace T K V n,
        ‖globalGrad gradF (avgClientIter T K M η β gradSample D wInit ξ t.1)‖ ^ 2
        ∂(uniformSampleMeasure T K V n)) +
      4 * cumulMomentumWeight K β * roundConsensusSq T K M η β gradSample D wInit t.1 := by
  let μ := uniformSampleMeasure T K V n
  let wCli : SampleSpace T K V n → ℕ → V → E := fun ξ r i ↦
    dfedAvgMClientState K M (fun _ ↦ η) β gradSample D wInit (sampleToSeq ξ) t.1 r i
  let wInitR : SampleSpace T K V n → V → E := fun ξ i ↦
    dfedAvgMRoundInit K M (fun _ ↦ η) β gradSample D wInit (sampleToSeq ξ) t.1 i
  let wBar := fun ξ ↦ avgClientIter T K M η β gradSample D wInit ξ t.1
  have hL_nonneg : 0 ≤ L := (hsmooth (Classical.arbitrary V)).nonneg
  have hQ_nonneg : 0 ≤ cumulMomentumWeight K β := cumulMomentumWeight_nonneg hβ₀ K
  have hQ_eq : ∑ s : Fin K, momentumWeight K β s.1 = cumulMomentumWeight K β := by
    rw [Fin.sum_univ_eq_sum_range, cumulMomentumWeight_apply]
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard_mul : (Fintype.card V : ℝ)⁻¹ * (Fintype.card V : ℝ) = 1 := inv_mul_cancel₀ hcard
  let Dt : ℝ := ∑ s : Fin K, momentumWeight K β s.1 * (Fintype.card V : ℝ)⁻¹ *
    ∑ i : V, ∫ ξ, ‖wCli ξ s.1 i - wBar ξ‖ ^ 2 ∂μ
  let Ct : ℝ := (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∫ ξ, ‖wInitR ξ i - wBar ξ‖ ^ 2 ∂μ
  let Gt : ℝ := ∫ ξ, ‖globalGrad gradF (wBar ξ)‖ ^ 2 ∂μ
  have hgrad_avg : ∑ r : Fin K, momentumWeight K β r.1 * (Fintype.card V : ℝ)⁻¹ *
        ∑ i : V, ∫ ξ, ‖gradSample (wCli ξ r.1 i) (D i (ξ t i r))‖ ^ 2 ∂μ ≤
      4 * cumulMomentumWeight K β * (σ ^ 2 + ζ ^ 2 + Gt) + 4 * L ^ 2 * Dt := by
    calc _ ≤ ∑ r : Fin K, momentumWeight K β r.1 * (Fintype.card V : ℝ)⁻¹ *
            ∑ i : V, (4 * σ ^ 2 + 4 * ζ ^ 2 +
              4 * L ^ 2 * ∫ ξ, ‖wCli ξ r.1 i - wBar ξ‖ ^ 2 ∂μ + 4 * Gt) := by
          gcongr with r _ i _
          · exact mul_nonneg (momentumWeight_nonneg hβ₀ K r.1) (inv_nonneg.mpr (Nat.cast_nonneg _))
          · exact integral_client_stochGrad_decomp_sq_le M (fun _ ↦ η) β
              hsmooth hblgv hbggv wInit t i r
      _ = 4 * cumulMomentumWeight K β * (σ ^ 2 + ζ ^ 2 + Gt) + 4 * L ^ 2 * Dt := by
          have hDt_rew : 4 * L ^ 2 * Dt =
              4 * L ^ 2 * ∑ r : Fin K, ∑ i : V, momentumWeight K β r.1 * (Fintype.card V : ℝ)⁻¹ *
                ∫ ξ, ‖wCli ξ r.1 i - wBar ξ‖ ^ 2 ∂μ := by
            dsimp only [Dt]; simp only [Finset.mul_sum]
          rw [hDt_rew]
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
          have h12 : (∑ r : Fin K, momentumWeight K β r.1 * (Fintype.card V : ℝ)⁻¹ *
                ((Fintype.card V : ℝ) * (4 * σ ^ 2))) +
              (∑ r : Fin K, momentumWeight K β r.1 * (Fintype.card V : ℝ)⁻¹ *
                ((Fintype.card V : ℝ) * (4 * ζ ^ 2))) +
              (∑ r : Fin K, momentumWeight K β r.1 * (Fintype.card V : ℝ)⁻¹ *
                ((Fintype.card V : ℝ) * (4 * Gt))) =
              4 * cumulMomentumWeight K β * (σ ^ 2 + ζ ^ 2 + Gt) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            have hterm : ∀ r : Fin K,
                momentumWeight K β r.1 * (Fintype.card V : ℝ)⁻¹ *
                  ((Fintype.card V : ℝ) * (4 * σ ^ 2)) +
                momentumWeight K β r.1 * (Fintype.card V : ℝ)⁻¹ *
                  ((Fintype.card V : ℝ) * (4 * ζ ^ 2)) +
                momentumWeight K β r.1 * (Fintype.card V : ℝ)⁻¹ *
                  ((Fintype.card V : ℝ) * (4 * Gt)) =
                momentumWeight K β r.1 * (4 * σ ^ 2 + 4 * ζ ^ 2 + 4 * Gt) := fun r ↦ by
              linear_combination
                (momentumWeight K β r.1 * (4 * σ ^ 2 + 4 * ζ ^ 2 + 4 * Gt)) * hcard_mul
            simp only [hterm, ← Finset.sum_mul, hQ_eq]; ring
          have h3 : (∑ r : Fin K, ∑ i : V, momentumWeight K β r.1 * (Fintype.card V : ℝ)⁻¹ *
                (4 * L ^ 2 * ∫ ξ, ‖wCli ξ r.1 i - wBar ξ‖ ^ 2 ∂μ)) =
              ∑ r : Fin K, ∑ i : V, 4 * L ^ 2 *
                (momentumWeight K β r.1 * (Fintype.card V : ℝ)⁻¹ *
                  ∫ ξ, ‖wCli ξ r.1 i - wBar ξ‖ ^ 2 ∂μ) :=
            Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
          linarith
  have hDt1 : Dt ≤ 2 * ∑ s : Fin K, momentumWeight K β s.1 * (Fintype.card V : ℝ)⁻¹ *
      ∑ i : V, ∫ ξ, ‖wCli ξ s.1 i - wInitR ξ i‖ ^ 2 ∂μ + 2 * cumulMomentumWeight K β * Ct := by
    dsimp only [Dt, Ct]
    calc _ ≤ ∑ s : Fin K, momentumWeight K β s.1 * (Fintype.card V : ℝ)⁻¹ *
            ∑ i : V, (2 * ∫ ξ, ‖wCli ξ s.1 i - wInitR ξ i‖ ^ 2 ∂μ +
              2 * ∫ ξ, ‖wInitR ξ i - wBar ξ‖ ^ 2 ∂μ) := by
          gcongr with s _ i _
          · exact mul_nonneg (momentumWeight_nonneg hβ₀ K s.1) (inv_nonneg.mpr (Nat.cast_nonneg _))
          · rw [← usmIntegral_const_mul, ← usmIntegral_const_mul, ← usmIntegral_add]
            refine usmIntegral_mono fun ξ ↦ ?_
            rw [show wCli ξ s.1 i - wBar ξ =
              (wCli ξ s.1 i - wInitR ξ i) + (wInitR ξ i - wBar ξ) by abel]
            exact norm_add_sq_le_two_mul _ _
      _ = 2 * ∑ s : Fin K, momentumWeight K β s.1 * (Fintype.card V : ℝ)⁻¹ *
            ∑ i : V, ∫ ξ, ‖wCli ξ s.1 i - wInitR ξ i‖ ^ 2 ∂μ +
          2 * cumulMomentumWeight K β *
            ((Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∫ ξ, ‖wInitR ξ i - wBar ξ‖ ^ 2 ∂μ) := by
          simp only [mul_add, Finset.sum_add_distrib]; congr 1
          · simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
          · simp only [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            calc ∑ s : Fin K, momentumWeight K β s.1 * (Fintype.card V : ℝ)⁻¹ *
                    (2 * ∫ ξ, ‖wInitR ξ i - wBar ξ‖ ^ 2 ∂μ) =
                  (∑ s : Fin K, momentumWeight K β s.1) *
                    (2 * ((Fintype.card V : ℝ)⁻¹ * ∫ ξ, ‖wInitR ξ i - wBar ξ‖ ^ 2 ∂μ)) := by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ ↦ by ring
              _ = _ := by rw [hQ_eq]; ring
  have hDt2 : ∑ s : Fin K, momentumWeight K β s.1 * (Fintype.card V : ℝ)⁻¹ *
      ∑ i : V, ∫ ξ, ‖wCli ξ s.1 i - wInitR ξ i‖ ^ 2 ∂μ ≤ η ^ 2 * cumulMomentumWeight K β ^ 2 *
        (4 * cumulMomentumWeight K β * (σ ^ 2 + ζ ^ 2 + Gt) + 4 * L ^ 2 * Dt) := by
    calc _ ≤ ∑ s : Fin K, momentumWeight K β s.1 * (Fintype.card V : ℝ)⁻¹ *
            ∑ i : V, (η ^ 2 * cumulMomentumWeight K β * ∑ r : Fin K, momentumWeight K β r.1 *
              ∫ ξ, ‖gradSample (wCli ξ r.1 i) (D i (ξ t i r))‖ ^ 2 ∂μ) := by
          gcongr with s _ i _
          · exact mul_nonneg (momentumWeight_nonneg hβ₀ K s.1) (inv_nonneg.mpr (Nat.cast_nonneg _))
          · exact integral_client_step_sub_init_sq_le M η β gradSample D hβ₀ hη₀ wInit t s.2.le i
      _ = η ^ 2 * cumulMomentumWeight K β ^ 2 *
            ∑ r : Fin K, momentumWeight K β r.1 * (Fintype.card V : ℝ)⁻¹ *
              ∑ i : V, ∫ ξ, ‖gradSample (wCli ξ r.1 i) (D i (ξ t i r))‖ ^ 2 ∂μ := by
          have hswap : (∑ i : V, η ^ 2 * cumulMomentumWeight K β *
                ∑ r : Fin K, momentumWeight K β r.1 *
                  ∫ ξ, ‖gradSample (wCli ξ r.1 i) (D i (ξ t i r))‖ ^ 2 ∂μ) =
              η ^ 2 * cumulMomentumWeight K β * ∑ r : Fin K, momentumWeight K β r.1 *
                ∑ i : V, ∫ ξ, ‖gradSample (wCli ξ r.1 i) (D i (ξ t i r))‖ ^ 2 ∂μ := by
            simp only [Finset.mul_sum]; rw [Finset.sum_comm]
          simp_rw [hswap, ← Finset.sum_mul, hQ_eq, Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hgrad_avg (by positivity)
  have hDt_nonneg : 0 ≤ Dt := Finset.sum_nonneg fun s _ ↦ mul_nonneg
    (mul_nonneg (momentumWeight_nonneg hβ₀ K s.1) (inv_nonneg.mpr (Nat.cast_nonneg _)))
    (Finset.sum_nonneg fun i _ ↦ MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)
  have hsq_le : 8 * L ^ 2 * cumulMomentumWeight K β ^ 2 * η ^ 2 ≤ 1 / 2 := by
    have hpos : 0 ≤ L * cumulMomentumWeight K β * η := by positivity
    nlinarith
  have hDt_fin : Dt ≤ 16 * η ^ 2 * cumulMomentumWeight K β ^ 3 * (σ ^ 2 + ζ ^ 2 + Gt) +
      4 * cumulMomentumWeight K β * Ct := by nlinarith
  dsimp only [clientDriftSq, roundConsensusSq]
  simpa only [Dt, Ct, Gt, wCli, wInitR, wBar, μ, mul_assoc] using hDt_fin

private lemma consensus_error_sq_one_step {V E : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : SimpleGraph V} {M : Matrix V V ℝ} (hM : IsMixingMatrix G M) (X Δ : V → E) :
    (Fintype.card V : ℝ)⁻¹ * frobeniusNormSq (fun i ↦ ∑ l : V, M i l • (X l + Δ l) -
        meanClientState (fun j ↦ ∑ l : V, M j l • (X l + Δ l))) ≤
    mixingRate M * ((Fintype.card V : ℝ)⁻¹ * frobeniusNormSq (fun i ↦ X i - meanClientState X)) +
    (mixingRate M ^ 2 / (1 - mixingRate M)) * ((Fintype.card V : ℝ)⁻¹ * frobeniusNormSq Δ) := by
  let Xc : V → E := fun i ↦ X i - meanClientState X
  let Y1 : V → E := fun i ↦ ∑ l : V, (M - consensusProj V) l i • Xc l
  let Y2 : V → E := fun i ↦ ∑ l : V, (M - consensusProj V) l i • Δ l
  have hmean_comm : meanClientState (fun j ↦ ∑ l : V, M j l • (X l + Δ l)) =
      meanClientState X + meanClientState Δ := by
    rw [meanClientState_comm_step hM.isSymm hM.mulVec_one (fun l ↦ X l + Δ l),
      ← meanClientState_add]; rfl
  have hrow_one : ∀ i : V, ∑ l : V, M i l = 1 := fun i ↦ by
    simpa [Matrix.mulVec, dotProduct] using congr_fun hM.mulVec_one i
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hid : (fun i ↦ ∑ l : V, M i l • (X l + Δ l) -
      meanClientState (fun j ↦ ∑ l : V, M j l • (X l + Δ l))) = Y1 + Y2 := by
    ext i; rw [Pi.add_apply, hmean_comm]
    have hY1 : Y1 i = ∑ l : V, M i l • X l - meanClientState X := by
      simp only [Y1, Xc, Matrix.sub_apply, consensusProj_apply, hM.isSymm.apply i, sub_smul,
        smul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_smul, hrow_one i, one_smul, ← Finset.smul_sum, ← meanClientState_apply,
        Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        mul_inv_cancel₀ hcard, one_smul]; abel
    have hY2 : Y2 i = ∑ l : V, M i l • Δ l - meanClientState Δ := by
      simp only [Y2, Matrix.sub_apply, consensusProj_apply, hM.isSymm.apply i, sub_smul,
        Finset.sum_sub_distrib, ← Finset.smul_sum, meanClientState_apply]
    rw [hY1, hY2]; simp only [smul_add, Finset.sum_add_distrib]; abel
  have h1 : frobeniusNorm Y1 ≤ mixingRate M * frobeniusNorm Xc := by
    simpa only [pow_one, frobeniusNorm_apply, frobeniusNormSq_apply] using
      (hM.sqrt_sum_norm_sq_mulVec_pow_sub_proj_le Xc 1).trans_eq (mul_comm _ _)
  have h2 : frobeniusNorm Y2 ≤ mixingRate M * frobeniusNorm Δ := by
    simpa only [pow_one, frobeniusNorm_apply, frobeniusNormSq_apply] using
      (hM.sqrt_sum_norm_sq_mulVec_pow_sub_proj_le Δ 1).trans_eq (mul_comm _ _)
  have hsq_tri : frobeniusNormSq (Y1 + Y2) ≤
      (mixingRate M * frobeniusNorm Xc + mixingRate M * frobeniusNorm Δ) ^ 2 := by
    rw [← frobeniusNorm_sq]; exact pow_le_pow_left₀ (frobeniusNorm_nonneg _)
      ((frobeniusNorm_add_le Y1 Y2).trans (add_le_add h1 h2)) 2
  have hlam0 : 0 ≤ mixingRate M := mixingRate_nonneg M
  have hlam1 : mixingRate M < 1 := hM.mixingRate_lt_one.2
  have hyoung : (mixingRate M * frobeniusNorm Xc + mixingRate M * frobeniusNorm Δ) ^ 2 ≤
      mixingRate M * frobeniusNormSq Xc +
        (mixingRate M ^ 2 / (1 - mixingRate M)) * frobeniusNormSq Δ := by
    have hpos : 0 ≤ mixingRate M *
        ((1 - mixingRate M) * frobeniusNorm Xc - mixingRate M * frobeniusNorm Δ) ^ 2 :=
      mul_nonneg hlam0 (sq_nonneg _)
    have hmul1 : ((mixingRate M * frobeniusNorm Xc + mixingRate M * frobeniusNorm Δ) ^ 2 -
        mixingRate M * frobeniusNormSq Xc) * (1 - mixingRate M) ≤
        mixingRate M ^ 2 * frobeniusNormSq Δ := by
      rw [← frobeniusNorm_sq Xc, ← frobeniusNorm_sq Δ]; nlinarith
    have hdiv := (le_div_iff₀ (sub_pos.mpr hlam1)).mpr hmul1
    linarith [show (mixingRate M ^ 2 * frobeniusNormSq Δ) / (1 - mixingRate M) =
      (mixingRate M ^ 2 / (1 - mixingRate M)) * frobeniusNormSq Δ by ring]
  rw [hid]; exact (mul_le_mul_of_nonneg_left (hsq_tri.trans hyoung)
    (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (by ring)

private lemma roundConsensusSq_zero {T K n : ℕ} [NeZero n] {V E Ξ : Type*} [Fintype V]
    [Nonempty V] [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : Matrix V V ℝ) (η β : ℝ)
    (gradSample : E → Ξ → E) (D : V → Fin n → Ξ) (w0 : E) :
    roundConsensusSq T K M η β gradSample D (fun _ ↦ w0) 0 = 0 := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [roundConsensusSq, avgClientIter, meanClientState_apply, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, hcard]

private lemma roundConsensusSq_nonneg {T K n : ℕ} [NeZero n] {V E Ξ : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : Matrix V V ℝ) (η β : ℝ)
    (gradSample : E → Ξ → E) (D : V → Fin n → Ξ) (wInit : V → E) (t : ℕ) :
    0 ≤ roundConsensusSq T K M η β gradSample D wInit t :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)

private lemma one_step_consensus_integral_le {T K n : ℕ} [NeZero n] {V E Ξ : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : SimpleGraph V} {M : Matrix V V ℝ} (hM : IsMixingMatrix G M) (η β : ℝ)
    (gradSample : E → Ξ → E) (D : V → Fin n → Ξ) (wInit : V → E) (t : Fin T) :
    roundConsensusSq T K M η β gradSample D wInit (t.1 + 1) ≤
    mixingRate M * roundConsensusSq T K M η β gradSample D wInit t.1 +
    (mixingRate M ^ 2 / (1 - mixingRate M)) * ((Fintype.card V : ℝ)⁻¹ * ∑ i : V,
      ∫ ξ : SampleSpace T K V n,
        ‖dfedAvgMClientState K M (fun _ ↦ η) β gradSample D wInit (sampleToSeq ξ) t.1 K i -
          dfedAvgMRoundInit K M (fun _ ↦ η) β gradSample D wInit (sampleToSeq ξ) t.1 i‖ ^ 2
        ∂(uniformSampleMeasure T K V n)) := by
  dsimp only [roundConsensusSq, avgClientIter]
  have hpt : ∀ ξ : SampleSpace T K V n,
      (Fintype.card V : ℝ)⁻¹ * frobeniusNormSq (fun i ↦
        dfedAvgMRoundInit K M (fun _ ↦ η) β gradSample D wInit (sampleToSeq ξ) (t.1 + 1) i -
          meanClientState
            (dfedAvgMRoundInit K M (fun _ ↦ η) β gradSample D wInit (sampleToSeq ξ) (t.1 + 1))) ≤
      mixingRate M * ((Fintype.card V : ℝ)⁻¹ * frobeniusNormSq (fun i ↦
        dfedAvgMRoundInit K M (fun _ ↦ η) β gradSample D wInit (sampleToSeq ξ) t.1 i -
          meanClientState
            (dfedAvgMRoundInit K M (fun _ ↦ η) β gradSample D wInit (sampleToSeq ξ) t.1))) +
      (mixingRate M ^ 2 / (1 - mixingRate M)) * ((Fintype.card V : ℝ)⁻¹ * frobeniusNormSq (fun i ↦
        dfedAvgMClientState K M (fun _ ↦ η) β gradSample D wInit (sampleToSeq ξ) t.1 K i -
          dfedAvgMRoundInit K M (fun _ ↦ η) β gradSample D wInit (sampleToSeq ξ) t.1 i)) :=
    fun ξ ↦ by
      let X := dfedAvgMRoundInit K M (fun _ ↦ η) β gradSample D wInit (sampleToSeq ξ) t.1
      let Δ := fun i : V ↦
        dfedAvgMClientState K M (fun _ ↦ η) β gradSample D wInit (sampleToSeq ξ) t.1 K i - X i
      have hnext : dfedAvgMRoundInit K M (fun _ ↦ η) β gradSample D wInit
          (sampleToSeq ξ) (t.1 + 1) = fun i ↦ ∑ l : V, M i l • (X l + Δ l) := by
        ext i; rw [dfedAvgMRoundInit_succ]; exact Finset.sum_congr rfl fun l _ ↦ by simp [X, Δ]
      rw [hnext]; exact consensus_error_sq_one_step hM X Δ
  simpa only [frobeniusNormSq_apply, usmIntegral_add, usmIntegral_const_mul, usmIntegral_sum]
    using usmIntegral_mono hpt

private lemma sum_consensus_error_le {T K n : ℕ} [NeZero n] {V E Ξ : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : SimpleGraph V} {M : Matrix V V ℝ} (hM : IsMixingMatrix G M) {σ B η β : ℝ}
    {gradF : V → E → E} {gradSample : E → Ξ → E} {D : V → Fin n → Ξ}
    (hblgv : HasBoundedLocalGradVar σ gradF gradSample D) (hblgn : HasBoundedLocalGradNorm B gradF)
    (hβ₀ : 0 ≤ β) (hη₀ : 0 < η) (w0 : E) :
    ∑ t ∈ Finset.range T, roundConsensusSq T K M η β gradSample D (fun _ ↦ w0) t ≤
      (T : ℝ) * (2 * η ^ 2 * cumulMomentumWeight K β ^ 2 * (σ ^ 2 + B ^ 2)) *
        (mixingRate M ^ 2 / (1 - mixingRate M) ^ 2) := by
  let μ := uniformSampleMeasure T K V n
  let wInit : V → E := fun _ ↦ w0
  let C := roundConsensusSq T K (n := n) M η β gradSample D wInit
  let B0 : ℝ := 2 * η ^ 2 * cumulMomentumWeight K β ^ 2 * (σ ^ 2 + B ^ 2)
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hQ_eq : ∑ s : Fin K, momentumWeight K β s.1 = cumulMomentumWeight K β := by
    rw [Fin.sum_univ_eq_sum_range, cumulMomentumWeight_apply]
  have hQ_nonneg : 0 ≤ cumulMomentumWeight K β := cumulMomentumWeight_nonneg hβ₀ K
  have hstep_C : ∀ t : Fin T, C (t.1 + 1) ≤
      mixingRate M * C t.1 + (mixingRate M ^ 2 / (1 - mixingRate M)) * B0 := fun t ↦ by
    have hi : ∀ i : V, ∫ ξ, ‖dfedAvgMClientState K M (fun _ ↦ η) β gradSample D wInit
        (sampleToSeq ξ) t.1 K i - dfedAvgMRoundInit K M (fun _ ↦ η) β gradSample D wInit
        (sampleToSeq ξ) t.1 i‖ ^ 2 ∂μ ≤ B0 := fun i ↦ by
      calc _ ≤ η ^ 2 * cumulMomentumWeight K β * ∑ s : Fin K, momentumWeight K β s.1 *
              ∫ ξ, ‖gradSample
                (dfedAvgMClientState K M (fun _ ↦ η) β gradSample D wInit (sampleToSeq ξ) t.1 s.1 i)
                (D i (ξ t i s))‖ ^ 2 ∂μ :=
            integral_client_step_sub_init_sq_le M η β gradSample D hβ₀ hη₀ wInit t le_rfl i
        _ ≤ η ^ 2 * cumulMomentumWeight K β *
              ∑ s : Fin K, momentumWeight K β s.1 * (2 * σ ^ 2 + 2 * B ^ 2) := by
            gcongr with s _
            · exact momentumWeight_nonneg hβ₀ K s.1
            · exact integral_client_stochGrad_norm_sq_le M (fun _ ↦ η) β hblgv hblgn wInit t i s
        _ = B0 := by rw [← Finset.sum_mul, hQ_eq]; dsimp only [B0]; ring
    have hdelta : (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∫ ξ,
        ‖dfedAvgMClientState K M (fun _ ↦ η) β gradSample D wInit (sampleToSeq ξ) t.1 K i -
          dfedAvgMRoundInit K M (fun _ ↦ η) β gradSample D wInit (sampleToSeq ξ) t.1 i‖ ^ 2 ∂μ ≤
        B0 := (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hi i)
      (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (by simp [hcard])
    have h1 := one_step_consensus_integral_le (T := T) (K := K) hM η β gradSample D wInit t
    have hcoeff : 0 ≤ mixingRate M ^ 2 / (1 - mixingRate M) :=
      div_nonneg (sq_nonneg _) (sub_pos.mpr hM.mixingRate_lt_one.2).le
    change C (t.1 + 1) ≤ _; nlinarith
  have hsum_step : ∑ t ∈ Finset.range T, C (t + 1) ≤ mixingRate M * (∑ t ∈ Finset.range T, C t) +
      (T : ℝ) * ((mixingRate M ^ 2 / (1 - mixingRate M)) * B0) := by
    rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    exact (Finset.sum_le_sum fun t _ ↦ hstep_C t).trans_eq
      (by simp [Finset.sum_add_distrib, Finset.mul_sum])
  have htel : ∑ t ∈ Finset.range T, C t ≤ ∑ t ∈ Finset.range T, C (t + 1) := by
    linarith [Finset.sum_range_succ C T, Finset.sum_range_succ' C T,
      roundConsensusSq_zero (T := T) (K := K) M η β gradSample D w0,
      roundConsensusSq_nonneg (T := T) (K := K) M η β gradSample D wInit T]
  have h1m : 0 < 1 - mixingRate M := sub_pos.mpr hM.mixingRate_lt_one.2
  change ∑ t ∈ Finset.range T, C t ≤ (T : ℝ) * B0 * (mixingRate M ^ 2 / (1 - mixingRate M) ^ 2)
  rw [show (T : ℝ) * B0 * (mixingRate M ^ 2 / (1 - mixingRate M) ^ 2) =
    ((T : ℝ) * ((mixingRate M ^ 2 / (1 - mixingRate M)) * B0)) / (1 - mixingRate M) by
    field_simp [h1m.ne']]
  exact (le_div_iff₀ h1m).mpr (by linarith)

private lemma sum_consensus_error_le_of_mixingRate_zero {T K n : ℕ} [NeZero n] {V E Ξ : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : SimpleGraph V} {M : Matrix V V ℝ} (hM : IsMixingMatrix G M) (hM_zero : mixingRate M = 0)
    (η β : ℝ) (gradSample : E → Ξ → E) (D : V → Fin n → Ξ) (w0 : E) :
    ∑ t ∈ Finset.range T, roundConsensusSq T K M η β gradSample D (fun _ ↦ w0) t ≤ 0 := by
  let wInit : V → E := fun _ ↦ w0
  let C := roundConsensusSq T K (n := n) M η β gradSample D wInit
  have hC_fin : ∀ t : Fin T, C t.1 = 0 := fun t ↦ by
    rcases t with ⟨_ | k, hk⟩
    · exact roundConsensusSq_zero M η β gradSample D w0
    · have h1 := one_step_consensus_integral_le (T := T) (K := K) hM η β gradSample D wInit
        ⟨k, Nat.lt_of_succ_lt hk⟩
      change C (k + 1) ≤ _ at h1
      simp only [hM_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero, div_one, add_zero] at h1
      linarith [roundConsensusSq_nonneg (T := T) (K := K) M η β gradSample D wInit (k + 1)]
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_nonpos fun t _ ↦ (hC_fin t).le

end DriftAndConsensus

/-! ### 5. Main General Nonconvex Convergence Theorems -/

section MainConvergence

private lemma telescope_nonconvex_bound {T K n : ℕ} [NeZero n] {V E Ξ : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : SimpleGraph V} {M : Matrix V V ℝ} (hM : IsMixingMatrix G M) {L σ ζ η β fMin B0 XiTerm : ℝ}
    {fLocal : V → E → ℝ} {gradF : V → E → E} {gradSample : E → Ξ → E} {D : V → Fin n → Ξ}
    (hsmooth : IsClientSmooth L fLocal gradF)
    (hunbiased : ∀ (i : V) (w : E), localEmpGrad gradSample (D i) w = gradF i w)
    (hblgv : HasBoundedLocalGradVar σ gradF gradSample D) (hbggv : HasBoundedGlobalGradVar ζ gradF)
    (hfMin : ∀ w : E, fMin ≤ globalObj fLocal w) (hL : 0 < L) (hT : 1 ≤ T) (hK : 1 ≤ K)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hη₀ : 0 < η) (hη_step : η ≤ (1 - β) / (8 * L * (K : ℝ)))
    (w0 : E)
    (hC_sum : ∑ t ∈ Finset.range T, roundConsensusSq T K M η β gradSample D (fun _ ↦ w0) t ≤
      (T : ℝ) * B0 * (mixingRate M ^ 2 / (1 - mixingRate M) ^ 2))
    (hXi_bound :
      4 * η * L ^ 2 * cumulMomentumWeight K β * B0 ≤ repairedConvGamma L K η β * XiTerm) :
    (T : ℝ)⁻¹ * ∑ t : Fin T, ∫ ξ : SampleSpace T K V n,
      ‖globalGrad gradF (avgClientIter T K M η β gradSample D (fun _ ↦ w0) ξ t.1)‖ ^ 2
      ∂(uniformSampleMeasure T K V n) ≤
    2 * (globalObj fLocal w0 - fMin) / ((T : ℝ) * repairedConvGamma L K η β) +
      repairedConvAlpha L σ ζ K η β + XiTerm * mixingRate M ^ 2 / (1 - mixingRate M) ^ 2 := by
  let μ := uniformSampleMeasure T K V n; have h1mβ : 0 < 1 - β := sub_pos.mpr hβ₁
  have hQ_nonneg : 0 ≤ cumulMomentumWeight K β := cumulMomentumWeight_nonneg hβ₀ K
  have hLQη : L * cumulMomentumWeight K β * η ≤ 1 / 8 := by
    rw [le_div_iff₀ (by positivity)] at hη_step
    have h1 : L * cumulMomentumWeight K β * η ≤ L * ((K : ℝ) / (1 - β)) * η := by
      gcongr; exact cumulMomentumWeight_le_div hβ₀ hβ₁ K
    have h2 : L * ((K : ℝ) / (1 - β)) * η ≤ 1 / 8 := by
      rw [show L * ((K : ℝ) / (1 - β)) * η = (L * (K : ℝ) * η) / (1 - β) by ring,
        div_le_iff₀ h1mβ]; linarith
    exact h1.trans h2
  let wInit : V → E := fun _ ↦ w0
  let F : ℕ → ℝ := fun t ↦ ∫ ξ, globalObj fLocal (avgClientIter T K M η β gradSample D wInit ξ t) ∂μ
  let G : ℕ → ℝ := fun t ↦
    ∫ ξ, ‖globalGrad gradF (avgClientIter T K M η β gradSample D wInit ξ t)‖ ^ 2 ∂μ
  let C := roundConsensusSq T K (n := n) M η β gradSample D wInit
  have hround : ∀ t : Fin T, 2 * (F (t.1 + 1) - F t.1) ≤ -repairedConvGamma L K η β * G t.1 +
      (2 * L * η ^ 2 * (∑ s ∈ Finset.range K, momentumWeight K β s ^ 2) * σ ^ 2 +
        16 * L ^ 2 * cumulMomentumWeight K β ^ 3 * η ^ 3 * (σ ^ 2 + ζ ^ 2)) +
      4 * η * L ^ 2 * cumulMomentumWeight K β * C t.1 := fun t ↦ by
    have hdesc := one_round_smooth_descent (K := K) hM hsmooth hunbiased hblgv hβ₀ hη₀
      (by linarith) wInit t
    have hdrift := local_drift_weighted_sum_le (K := K) M hsmooth hblgv hbggv hβ₀ hη₀
      (by linarith) wInit t
    have hmul := mul_le_mul_of_nonneg_left hdrift (show 0 ≤ η * L ^ 2 by positivity)
    have hrew_g : -(η * cumulMomentumWeight K β) * G t.1 +
        η * L ^ 2 * (16 * η ^ 2 * cumulMomentumWeight K β ^ 3 * (σ ^ 2 + ζ ^ 2 + G t.1) +
          4 * cumulMomentumWeight K β * C t.1) = -repairedConvGamma L K η β * G t.1 +
        16 * L ^ 2 * cumulMomentumWeight K β ^ 3 * η ^ 3 * (σ ^ 2 + ζ ^ 2) +
        4 * η * L ^ 2 * cumulMomentumWeight K β * C t.1 := by rw [repairedConvGamma_apply]; ring
    linarith
  have hsum_rounds : 2 * (F T - F 0) ≤ -repairedConvGamma L K η β * (∑ t ∈ Finset.range T, G t) +
      (T : ℝ) * (2 * L * η ^ 2 * (∑ s ∈ Finset.range K, momentumWeight K β s ^ 2) * σ ^ 2 +
        16 * L ^ 2 * cumulMomentumWeight K β ^ 3 * η ^ 3 * (σ ^ 2 + ζ ^ 2)) +
      4 * η * L ^ 2 * cumulMomentumWeight K β * (∑ t ∈ Finset.range T, C t) := by
    rw [show 2 * (F T - F 0) = ∑ t ∈ Finset.range T, 2 * (F (t + 1) - F t) by
      rw [← Finset.mul_sum, Finset.sum_range_sub F T],
      ← Fin.sum_univ_eq_sum_range (f := fun t ↦ 2 * (F (t + 1) - F t)),
      ← Fin.sum_univ_eq_sum_range (f := G), ← Fin.sum_univ_eq_sum_range (f := C)]
    exact (Finset.sum_le_sum fun t _ ↦ hround t).trans_eq (by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Finset.mul_sum]; ring)
  have hC_term : 4 * η * L ^ 2 * cumulMomentumWeight K β * (∑ t ∈ Finset.range T, C t) ≤
      (T : ℝ) * (repairedConvGamma L K η β *
        (XiTerm * mixingRate M ^ 2 / (1 - mixingRate M) ^ 2)) := by
    have h1 := mul_le_mul_of_nonneg_left hC_sum
      (by positivity : 0 ≤ 4 * η * L ^ 2 * cumulMomentumWeight K β)
    have h3 := mul_le_mul_of_nonneg_left hXi_bound
      (by positivity : 0 ≤ (T : ℝ) * (mixingRate M ^ 2 / (1 - mixingRate M) ^ 2))
    dsimp only [C, wInit]; linarith [show (T : ℝ) * (mixingRate M ^ 2 / (1 - mixingRate M) ^ 2) *
      (4 * η * L ^ 2 * cumulMomentumWeight K β * B0) = 4 * η * L ^ 2 * cumulMomentumWeight K β *
      ((T : ℝ) * B0 * (mixingRate M ^ 2 / (1 - mixingRate M) ^ 2)) by ring,
      show (T : ℝ) * (mixingRate M ^ 2 / (1 - mixingRate M) ^ 2) *
      (repairedConvGamma L K η β * XiTerm) = (T : ℝ) * (repairedConvGamma L K η β *
      (XiTerm * mixingRate M ^ 2 / (1 - mixingRate M) ^ 2)) by ring]
  have hF0 : F 0 = globalObj fLocal w0 := by
    have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [F, avgClientIter, wInit, meanClientState_apply, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, hcard]
  have hFT : fMin ≤ F T := (show fMin = ∫ _ξ : SampleSpace T K V n, fMin ∂μ by simp).trans_le
    (usmIntegral_mono fun ξ ↦ hfMin _)
  have hγ_pos := repairedConvGamma_pos hL hK hβ₀ hβ₁ hη₀ hη_step
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hT)
  have hTγ_pos : 0 < (T : ℝ) * repairedConvGamma L K η β := mul_pos hT_pos hγ_pos
  have hα_rew : (T : ℝ) *
      (2 * L * η ^ 2 * (∑ s ∈ Finset.range K, momentumWeight K β s ^ 2) * σ ^ 2 +
        16 * L ^ 2 * cumulMomentumWeight K β ^ 3 * η ^ 3 * (σ ^ 2 + ζ ^ 2)) =
      (T : ℝ) * (repairedConvGamma L K η β * repairedConvAlpha L σ ζ K η β) := by
    rw [repairedConvAlpha_apply]; field_simp [hγ_pos.ne']
  change (T : ℝ)⁻¹ * (∑ t : Fin T, G t.1) ≤ _; rw [Fin.sum_univ_eq_sum_range]
  calc (T : ℝ)⁻¹ * (∑ t ∈ Finset.range T, G t) =
        (repairedConvGamma L K η β * (∑ t ∈ Finset.range T, G t)) /
          ((T : ℝ) * repairedConvGamma L K η β) := by field_simp [hT_pos.ne', hγ_pos.ne']
    _ ≤ (2 * (globalObj fLocal w0 - fMin) +
          (T : ℝ) * (repairedConvGamma L K η β * repairedConvAlpha L σ ζ K η β) +
          (T : ℝ) * (repairedConvGamma L K η β *
            (XiTerm * mixingRate M ^ 2 / (1 - mixingRate M) ^ 2))) /
          ((T : ℝ) * repairedConvGamma L K η β) :=
        (div_le_div_iff_of_pos_right hTγ_pos).mpr (by linarith)
    _ = _ := by field_simp [hT_pos.ne', hγ_pos.ne']

/-- **Theorem 2.2 (General Nonconvex Convergence of DFedAvgM, `arXiv:2112.15486v1`)**:
Under client-wise `L`-smoothness, unbiased local stochastic gradients with bounded variance `σ ^ 2`,
bounded global gradient heterogeneity `ζ ^ 2`, bounded local gradient norm `B`, and step size
`0 < η ≤ (1 - β) / (8 * L * K)` (`0 ≤ β < 1`), the round-averaged expected squared global gradient
norm along the client-averaged DFedAvgM iterates satisfies
$$\frac{1}{T} \sum_{t=0}^{T-1} \mathbb{E}\bigl[\|\nabla f(\bar{w}^t)\|^2\bigr]
  \le \frac{2 (f(w^0) - f_{\min})}{T \, \gamma_{\mathrm{rep}}}
      + \alpha_{\mathrm{rep}}
      + \frac{\Xi_{\mathrm{rep}}}{(1 - \lambda(M))^2}.$$ -/
theorem dfedAvgM_nonconvex_convergence {T K n : ℕ} [NeZero n] {V E Ξ : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : SimpleGraph V} {M : Matrix V V ℝ} (hM : IsMixingMatrix G M) {L σ ζ B η β fMin : ℝ}
    {fLocal : V → E → ℝ} {gradF : V → E → E} {gradSample : E → Ξ → E} {D : V → Fin n → Ξ}
    (hsmooth : IsClientSmooth L fLocal gradF)
    (hunbiased : ∀ (i : V) (w : E), localEmpGrad gradSample (D i) w = gradF i w)
    (hblgv : HasBoundedLocalGradVar σ gradF gradSample D) (hbggv : HasBoundedGlobalGradVar ζ gradF)
    (hblgn : HasBoundedLocalGradNorm B gradF) (hfMin : ∀ w : E, fMin ≤ globalObj fLocal w)
    (hL : 0 < L) (hT : 1 ≤ T) (hK : 1 ≤ K) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hη₀ : 0 < η)
    (hη_step : η ≤ (1 - β) / (8 * L * (K : ℝ))) (w0 : E) :
    (T : ℝ)⁻¹ * ∑ t : Fin T, ∫ ξ : SampleSpace T K V n, ‖globalGrad gradF (meanClientState
      (dfedAvgMRoundInit K M (fun _ ↦ η) β gradSample D (fun _ ↦ w0) (sampleToSeq ξ) t.1))‖ ^ 2
      ∂(uniformSampleMeasure T K V n) ≤
    2 * (globalObj fLocal w0 - fMin) / ((T : ℝ) * repairedConvGamma L K η β) +
      repairedConvAlpha L σ ζ K η β +
      repairedConvXiFull L σ ζ B K η β / (1 - mixingRate M) ^ 2 := by
  have hγ_ne := (repairedConvGamma_pos hL hK hβ₀ hβ₁ hη₀ hη_step).ne'
  have hXi_bound : 4 * η * L ^ 2 * cumulMomentumWeight K β *
      (2 * η ^ 2 * cumulMomentumWeight K β ^ 2 * (σ ^ 2 + B ^ 2)) ≤
      repairedConvGamma L K η β * repairedConvXiFull L σ ζ B K η β := by
    rw [repairedConvXiFull_apply, mul_div_cancel₀ _ hγ_ne]
    have hpos : 0 ≤ L ^ 2 * cumulMomentumWeight K β ^ 3 * η ^ 3 := by
      have := cumulMomentumWeight_nonneg hβ₀ K; positivity
    nlinarith [sq_nonneg σ, sq_nonneg ζ, sq_nonneg B]
  have htel := telescope_nonconvex_bound hM hsmooth hunbiased hblgv hbggv hfMin
    hL hT hK hβ₀ hβ₁ hη₀ hη_step w0 (sum_consensus_error_le hM hblgv hblgn hβ₀ hη₀ w0) hXi_bound
  dsimp only [avgClientIter] at htel
  have hconsensus : repairedConvXiFull L σ ζ B K η β * mixingRate M ^ 2 / (1 - mixingRate M) ^ 2 ≤
      repairedConvXiFull L σ ζ B K η β / (1 - mixingRate M) ^ 2 := by
    have hXi_nn := repairedConvXiFull_nonneg (σ := σ) (ζ := ζ) (B := B) hL hK hβ₀ hβ₁ hη₀ hη_step
    have hlam2 : mixingRate M ^ 2 ≤ 1 := by
      nlinarith [mixingRate_nonneg M, hM.mixingRate_lt_one.2]
    gcongr
    exact mul_le_of_le_one_right hXi_nn hlam2
  linarith

/-- **Best-iterate (infimum) corollary of Theorem 2.2 (Appendix A, `arXiv:2112.15486v1`)**:
Under the hypotheses of `dfedAvgM_nonconvex_convergence`, the minimum expected squared global
gradient norm over communication rounds `t : Fin T` satisfies the same upper bound. -/
theorem dfedAvgM_nonconvex_convergence_iInf {T K n : ℕ} [NeZero n] {V E Ξ : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : SimpleGraph V} {M : Matrix V V ℝ} (hM : IsMixingMatrix G M) {L σ ζ B η β fMin : ℝ}
    {fLocal : V → E → ℝ} {gradF : V → E → E} {gradSample : E → Ξ → E} {D : V → Fin n → Ξ}
    (hsmooth : IsClientSmooth L fLocal gradF)
    (hunbiased : ∀ (i : V) (w : E), localEmpGrad gradSample (D i) w = gradF i w)
    (hblgv : HasBoundedLocalGradVar σ gradF gradSample D) (hbggv : HasBoundedGlobalGradVar ζ gradF)
    (hblgn : HasBoundedLocalGradNorm B gradF) (hfMin : ∀ w : E, fMin ≤ globalObj fLocal w)
    (hL : 0 < L) (hT : 1 ≤ T) (hK : 1 ≤ K) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hη₀ : 0 < η)
    (hη_step : η ≤ (1 - β) / (8 * L * (K : ℝ))) (w0 : E) :
    (⨅ t : Fin T, ∫ ξ : SampleSpace T K V n, ‖globalGrad gradF (meanClientState
      (dfedAvgMRoundInit K M (fun _ ↦ η) β gradSample D (fun _ ↦ w0) (sampleToSeq ξ) t.1))‖ ^ 2
      ∂(uniformSampleMeasure T K V n)) ≤
    2 * (globalObj fLocal w0 - fMin) / ((T : ℝ) * repairedConvGamma L K η β) +
      repairedConvAlpha L σ ζ K η β +
      repairedConvXiFull L σ ζ B K η β / (1 - mixingRate M) ^ 2 := by
  let g : Fin T → ℝ := fun t ↦ ∫ ξ, ‖globalGrad gradF (meanClientState (dfedAvgMRoundInit K M
    (fun _ ↦ η) β gradSample D (fun _ ↦ w0) (sampleToSeq ξ) t.1))‖ ^ 2
    ∂(uniformSampleMeasure T K V n)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hT)
  have hinf_le : (⨅ t : Fin T, g t) ≤ (T : ℝ)⁻¹ * ∑ t : Fin T, g t := by
    rw [inv_mul_eq_div, le_div_iff₀ hT_pos]
    calc (⨅ t : Fin T, g t) * (T : ℝ) = ∑ _t : Fin T, ⨅ s : Fin T, g s := by simp [mul_comm]
      _ ≤ ∑ t : Fin T, g t :=
          Finset.sum_le_sum fun t _ ↦ ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) t
  exact hinf_le.trans (dfedAvgM_nonconvex_convergence hM hsmooth hunbiased hblgv hbggv hblgn hfMin
    hL hT hK hβ₀ hβ₁ hη₀ hη_step w0)

/-- **Zero-momentum specialization (`β = 0`, DFedAvg) of Theorem 2.2**:
Setting `β = 0` in `dfedAvgM_nonconvex_convergence` yields the general nonconvex convergence rate
of Decentralized Federated Averaging without momentum (`0 < η ≤ 1 / (8 * L * K)`). -/
theorem dfedAvg_nonconvex_convergence {T K n : ℕ} [NeZero n] {V E Ξ : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : SimpleGraph V} {M : Matrix V V ℝ} (hM : IsMixingMatrix G M) {L σ ζ B η fMin : ℝ}
    {fLocal : V → E → ℝ} {gradF : V → E → E} {gradSample : E → Ξ → E} {D : V → Fin n → Ξ}
    (hsmooth : IsClientSmooth L fLocal gradF)
    (hunbiased : ∀ (i : V) (w : E), localEmpGrad gradSample (D i) w = gradF i w)
    (hblgv : HasBoundedLocalGradVar σ gradF gradSample D) (hbggv : HasBoundedGlobalGradVar ζ gradF)
    (hblgn : HasBoundedLocalGradNorm B gradF) (hfMin : ∀ w : E, fMin ≤ globalObj fLocal w)
    (hL : 0 < L) (hT : 1 ≤ T) (hK : 1 ≤ K) (hη₀ : 0 < η) (hη_step : η ≤ 1 / (8 * L * (K : ℝ)))
    (w0 : E) :
    (T : ℝ)⁻¹ * ∑ t : Fin T, ∫ ξ : SampleSpace T K V n, ‖globalGrad gradF (meanClientState
      (dfedAvgMRoundInit K M (fun _ ↦ η) 0 gradSample D (fun _ ↦ w0) (sampleToSeq ξ) t.1))‖ ^ 2
      ∂(uniformSampleMeasure T K V n) ≤
    2 * (globalObj fLocal w0 - fMin) / ((T : ℝ) * repairedConvGamma L K η 0) +
      repairedConvAlpha L σ ζ K η 0 + repairedConvXiFull L σ ζ B K η 0 / (1 - mixingRate M) ^ 2 :=
  dfedAvgM_nonconvex_convergence hM hsmooth hunbiased hblgv hbggv hblgn hfMin
    hL hT hK le_rfl zero_lt_one hη₀ (by simpa using hη_step) w0

/-- **Centralized / complete-graph zero-momentum specialization (`β = 0`, `mixingRate M = 0`)**:
When `β = 0` and `mixingRate M = 0` (e.g., exact global averaging `M = consensusProj V` on the
complete graph), the consensus-coupling penalty vanishes identically and the initial suboptimality
term is bounded directly using the paper's `convGamma L K η 0`. -/
theorem dfedAvg_nonconvex_convergence_centralized {T K n : ℕ} [NeZero n] {V E Ξ : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : SimpleGraph V} {M : Matrix V V ℝ} (hM : IsMixingMatrix G M) (hM_zero : mixingRate M = 0)
    {L σ ζ η fMin : ℝ} {fLocal : V → E → ℝ} {gradF : V → E → E} {gradSample : E → Ξ → E}
    {D : V → Fin n → Ξ} (hsmooth : IsClientSmooth L fLocal gradF)
    (hunbiased : ∀ (i : V) (w : E), localEmpGrad gradSample (D i) w = gradF i w)
    (hblgv : HasBoundedLocalGradVar σ gradF gradSample D) (hbggv : HasBoundedGlobalGradVar ζ gradF)
    (hfMin : ∀ w : E, fMin ≤ globalObj fLocal w) (hL : 0 < L) (hT : 1 ≤ T) (hK : 1 ≤ K)
    (hη₀ : 0 < η) (hη_quad : 64 * L ^ 2 * (K : ℝ) ^ 2 * η ^ 2 + 64 * L * (K : ℝ) * η < 1)
    (w0 : E) :
    (T : ℝ)⁻¹ * ∑ t : Fin T, ∫ ξ : SampleSpace T K V n, ‖globalGrad gradF (meanClientState
      (dfedAvgMRoundInit K M (fun _ ↦ η) 0 gradSample D (fun _ ↦ w0) (sampleToSeq ξ) t.1))‖ ^ 2
      ∂(uniformSampleMeasure T K V n) ≤
    2 * (globalObj fLocal w0 - fMin) / ((T : ℝ) * convGamma L K η 0) +
      repairedConvAlpha L σ ζ K η 0 := by
  have hη_step : η ≤ (1 - 0) / (8 * L * (K : ℝ)) := by
    rw [sub_zero, le_div_iff₀ (by positivity)]
    linarith [show 0 ≤ 64 * L ^ 2 * (K : ℝ) ^ 2 * η ^ 2 by positivity]
  have hC0 : ∑ t ∈ Finset.range T, roundConsensusSq T K M η 0 gradSample D (fun _ ↦ w0) t ≤
      (T : ℝ) * 0 * (mixingRate M ^ 2 / (1 - mixingRate M) ^ 2) := by
    simpa only [mul_zero, zero_mul] using
      sum_consensus_error_le_of_mixingRate_zero (T := T) (K := K) hM hM_zero η 0 gradSample D w0
  have htel := telescope_nonconvex_bound (B0 := 0) (XiTerm := 0) hM hsmooth hunbiased
    hblgv hbggv hfMin hL hT hK le_rfl zero_lt_one hη₀ hη_step w0 hC0 (by simp)
  dsimp only [avgClientIter] at htel
  have hγ_orig_pos := convGamma_pos hL hK le_rfl zero_lt_one hη₀ hη_quad
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hT)
  have hgap : 0 ≤ 2 * (globalObj fLocal w0 - fMin) := by linarith [hfMin w0]
  have hγ_le := mul_le_mul_of_nonneg_left
    (convGamma_zero_beta_le_repaired (K := K) hL hη₀) hT_pos.le
  simp only [hM_zero, zero_mul, zero_div, add_zero] at htel
  exact htel.trans (by gcongr)

end MainConvergence

end Papers.arxiv_2112_15486

end
