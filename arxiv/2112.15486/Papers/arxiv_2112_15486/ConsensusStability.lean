module

public import Papers.arxiv_2112_15486.DFedAvgM
public import Papers.arxiv_2112_15486.MixingMatrix
public import Papers.arxiv_2112_15486.Generalization

/-!
# Consensus Deviation and Collision-Avoidance Splitting for DFedAvgM

Formalizes Lemmas A.1 and A.2 from Appendix A of Yifan Hua, Kevin Miller, Andrea L. Bertozzi,
Chen Qian, and Bao Wang, *"Efficient and Reliable Overlay Networks for Decentralized Federated
Learning"* (`arXiv:2112.15486v1`, `CC0 1.0`, `main.tex`, lines
924–976):

1. **Consensus deviation (Lemma A.1, `\label{lemma:for-stability}`)**:
   - `dfedAvgMRoundInit_sub_mean_eq_sum`: exact multi-round linear unrolling of the client
     consensus residual $w^{t,0}_i - \bar{w}^t$ under a symmetric mixing matrix $M$ and uniform
     initialization $w^{0,0}_i = w_0$.
   - `frobeniusNorm_dfedAvgMRoundInit_sub_mean_le`: deterministic Frobenius-norm consensus bound.
   - `expected_frobeniusNorm_dfedAvgMRoundInit_sub_mean_le` and
     `expected_frobeniusNorm_dfedAvgMRoundInit_sub_mean_zero_beta_le`: expected Frobenius-norm
     consensus deviation bound under `HasBoundedLocalGradVar` and `HasBoundedLocalGradNorm`.
2. **Collision-avoidance event and probability splitting (Lemma A.2, `\label{lemma:hardt}`)**:
   - `avoidEvent`: prefix avoidance event that client `iStar` never draws index `lStar` during
     rounds $0 \le t < t_0$.
   - `dfedAvgMRoundInit_eq_on_avoidEvent`: trajectory agreement on `avoidEvent` for neighboring
     datasets differing only at `(iStar, lStar)`.
   - `hardt_stability_splitting` and `hardt_stability_linear_splitting`: probability-splitting
     stability bounds.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace Matrix ENNReal

namespace Papers.arxiv_2112_15486

open MeasureTheory

/-! ### 1. Consensus Deviation and Lemma A.1 -/

section ConsensusDeviation

private lemma frobeniusNorm_smul_le {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (a : ℝ) (X : V → E) : frobeniusNorm (a • X) ≤ |a| * frobeniusNorm X := by
  rw [frobeniusNorm_apply, frobeniusNorm_apply, ← Real.sqrt_sq (abs_nonneg a),
    ← Real.sqrt_mul (sq_nonneg |a|)]
  refine Real.sqrt_le_sqrt ?_
  simp only [frobeniusNormSq_apply, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, Finset.mul_sum, le_rfl]

private lemma frobeniusNorm_sum_le {ι V E : Type*} [Fintype V] [NormedAddCommGroup E]
    (s : Finset ι) (f : ι → V → E) :
    frobeniusNorm (∑ j ∈ s, f j) ≤ ∑ j ∈ s, frobeniusNorm (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobeniusNorm_apply, frobeniusNormSq_apply]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (frobeniusNorm_add_le (f a) (∑ j ∈ s, f j)).trans (add_le_add_right ih _)

private lemma comm_sub_mean_eq_mul_sub_proj {V E : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup E] [Module ℝ E] {G : SimpleGraph V} {M : Matrix V V ℝ}
    (hM : IsMixingMatrix G M) (Y : V → E) (i : V) :
    (∑ l : V, M i l • Y l) - meanClientState (fun u ↦ ∑ l : V, M u l • Y l) =
      ∑ l : V, (M ^ 1 - consensusProj V) l i • Y l := by
  rw [meanClientState_comm_step hM.isSymm hM.mulVec_one Y, meanClientState_apply,
    Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [pow_one, Matrix.sub_apply, hM.isSymm.apply i l, consensusProj_apply, sub_smul]

private lemma comm_residual_eq_mul_pow_succ_sub_proj {V E : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup E] [Module ℝ E] {G : SimpleGraph V} {M : Matrix V V ℝ}
    (hM : IsMixingMatrix G M) (j : ℕ) (Y : V → E) (i : V) :
    ∑ l : V, M i l • ∑ u : V, (M ^ j - consensusProj V) u l • Y u =
      ∑ u : V, (M ^ (j + 1) - consensusProj V) u i • Y u := by
  calc ∑ l : V, M i l • ∑ u : V, (M ^ j - consensusProj V) u l • Y u
      = ∑ l : V, ∑ u : V, ((M ^ j - consensusProj V) u l * M l i) • Y u :=
        Finset.sum_congr rfl fun l _ ↦ by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun u _ ↦ by rw [smul_smul, hM.isSymm.apply i l, mul_comm]
    _ = ∑ u : V, (((M ^ j - consensusProj V) * M) u i) • Y u := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ ↦ by rw [← Finset.sum_smul, Matrix.mul_apply]
    _ = ∑ u : V, (M ^ (j + 1) - consensusProj V) u i • Y u :=
        Finset.sum_congr rfl fun u _ ↦ by rw [Matrix.sub_mul, ← pow_succ M j, hM.consensusProj_mul]

/-- Exact multi-round linear unrolling of the client consensus residual
`dfedAvgMRoundInit ... t i - meanClientState (dfedAvgMRoundInit ... t)` under a symmetric
mixing matrix `M` and uniform initialization `wInit = fun _ ↦ w0`. -/
theorem dfedAvgMRoundInit_sub_mean_eq_sum {V E Ξ : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup E] [Module ℝ E] {n : ℕ} {G : SimpleGraph V} {M : Matrix V V ℝ}
    (hM : IsMixingMatrix G M) (K : ℕ) (η : ℕ → ℝ) (β : ℝ) (gradSample : E → Ξ → E)
    (D : V → Fin n → Ξ) {wInit : V → E} {w0 : E} (hwInit : ∀ i : V, wInit i = w0)
    (ω : ℕ → V → ℕ → Fin n) (t : ℕ) (i : V) :
    dfedAvgMRoundInit K M η β gradSample D wInit ω t i -
        meanClientState (dfedAvgMRoundInit K M η β gradSample D wInit ω t) =
      ∑ j ∈ Finset.Icc 1 t, ∑ l : V, (M ^ j - consensusProj V) l i •
        (-(η (t - j)) • ∑ s ∈ Finset.range K, momentumWeight K β s •
          gradSample (dfedAvgMClientState K M η β gradSample D wInit ω (t - j) s l)
            (D l (ω (t - j) l s))) := by
  let Δ : ℕ → V → E := fun r l ↦ -(η r) • ∑ s ∈ Finset.range K, momentumWeight K β s •
    gradSample (dfedAvgMClientState K M η β gradSample D wInit ω r s l) (D l (ω r l s))
  change dfedAvgMRoundInit K M η β gradSample D wInit ω t i -
      meanClientState (dfedAvgMRoundInit K M η β gradSample D wInit ω t) =
    ∑ j ∈ Finset.Icc 1 t, ∑ l : V, (M ^ j - consensusProj V) l i • Δ (t - j) l
  induction t generalizing i with
  | zero =>
      simp only [dfedAvgMRoundInit_zero, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1),
        Finset.sum_empty, hwInit, meanClientState_apply, Finset.sum_const, Finset.card_univ]
      have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hne, one_smul, sub_self]
  | succ t ih =>
    let X : V → E := dfedAvgMRoundInit K M η β gradSample D wInit ω t
    have hsucc : dfedAvgMRoundInit K M η β gradSample D wInit ω (t + 1) =
        fun u ↦ ∑ l : V, M u l • (X l + Δ t l) := by
      ext u; rw [dfedAvgMRoundInit_succ]
      refine Finset.sum_congr rfl fun l _ ↦ congrArg (M u l • ·) ?_
      have h1 := dfedAvgMClientState_sub_roundInit K M η β gradSample D wInit ω t l
      dsimp only [X, Δ]; rw [← h1, add_sub_cancel]
    have hsplit : dfedAvgMRoundInit K M η β gradSample D wInit ω (t + 1) i -
        meanClientState (dfedAvgMRoundInit K M η β gradSample D wInit ω (t + 1)) =
        (∑ l : V, M i l • (X l - meanClientState X)) +
          ((∑ l : V, M i l • Δ t l) - meanClientState (fun u ↦ ∑ l : V, M u l • Δ t l)) := by
      rw [hsucc]; have hlin : (fun u ↦ ∑ l : V, M u l • (X l + Δ t l)) =
          (fun u ↦ ∑ l : V, M u l • X l) + (fun u ↦ ∑ l : V, M u l • Δ t l) := by
        ext u; simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
      rw [hlin, meanClientState_add, meanClientState_comm_step hM.isSymm hM.mulVec_one X]
      have hrow : ∑ l : V, M i l = 1 := by
        simpa [Matrix.mulVec, dotProduct] using congrFun hM.mulVec_one i
      have hconst : ∑ l : V, M i l • meanClientState X = meanClientState X := by
        rw [← Finset.sum_smul, hrow, one_smul]
      simp only [Pi.add_apply, smul_sub, Finset.sum_sub_distrib, hconst]; abel
    have hih_sum : ∑ l : V, M i l • (X l - meanClientState X) = ∑ j ∈ Finset.Icc 1 t,
          ∑ l : V, M i l • ∑ u : V, (M ^ j - consensusProj V) u l • Δ (t - j) u := by
      simp_rw [show ∀ l : V, X l - meanClientState X =
        ∑ j ∈ Finset.Icc 1 t, ∑ u : V, (M ^ j - consensusProj V) u l • Δ (t - j) u
          from fun l ↦ ih l, Finset.smul_sum]
      rw [Finset.sum_comm]
    rw [hsplit, hih_sum, comm_sub_mean_eq_mul_sub_proj hM (Δ t) i]
    have hshift : ∑ j ∈ Finset.Icc 1 t,
        ∑ l : V, M i l • ∑ u : V, (M ^ j - consensusProj V) u l • Δ (t - j) u =
        ∑ j ∈ Finset.Icc 2 (t + 1),
          ∑ u : V, (M ^ j - consensusProj V) u i • Δ ((t + 1) - j) u := by
      refine Finset.sum_nbij (fun j ↦ j + 1)
        (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
        (fun _ _ _ _ h ↦ Nat.add_right_cancel h)
        (fun j' hj' ↦ by
          simp only [Finset.mem_coe, Finset.mem_Icc] at hj'
          refine ⟨j' - 1, ?_, by dsimp only; omega⟩
          simp only [Finset.mem_coe, Finset.mem_Icc]; omega)
        (fun j _ ↦ by
          rw [comm_residual_eq_mul_pow_succ_sub_proj hM j (Δ (t - j)) i,
            show (t + 1) - (j + 1) = t - j by omega])
    have hIcc : Finset.Icc 1 (t + 1) = insert 1 (Finset.Icc 2 (t + 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hshift, hIcc, Finset.sum_insert (by simp), Nat.add_sub_cancel, add_comm]

/-- Deterministic Frobenius-norm consensus deviation bound across communication rounds. -/
theorem frobeniusNorm_dfedAvgMRoundInit_sub_mean_le {V E Ξ : Type*} [Fintype V] [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} {G : SimpleGraph V}
    {M : Matrix V V ℝ} (hM : IsMixingMatrix G M) (K : ℕ) {η : ℕ → ℝ} (hη : ∀ s : ℕ, 0 ≤ η s)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (gradSample : E → Ξ → E) (D : V → Fin n → Ξ)
    {wInit : V → E} {w0 : E} (hwInit : ∀ i : V, wInit i = w0) (ω : ℕ → V → ℕ → Fin n) (t : ℕ) :
    frobeniusNorm (fun i ↦ dfedAvgMRoundInit K M η β gradSample D wInit ω t i -
        meanClientState (dfedAvgMRoundInit K M η β gradSample D wInit ω t)) ≤
      (1 - β)⁻¹ * ∑ j ∈ Finset.Icc 1 t, η (t - j) * mixingRate M ^ j *
        ∑ s ∈ Finset.range K, frobeniusNorm (fun i ↦
          gradSample (dfedAvgMClientState K M η β gradSample D wInit ω (t - j) s i)
            (D i (ω (t - j) i s))) := by
  have h1β : 0 ≤ (1 - β)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hβ₁.le)
  let Gvec : ℕ → ℕ → V → E := fun r s l ↦
    gradSample (dfedAvgMClientState K M η β gradSample D wInit ω r s l) (D l (ω r l s))
  let step : ℕ → V → E := fun r l ↦ -(η r) • ∑ s ∈ Finset.range K, momentumWeight K β s • Gvec r s l
  have heq : (fun i ↦ dfedAvgMRoundInit K M η β gradSample D wInit ω t i -
        meanClientState (dfedAvgMRoundInit K M η β gradSample D wInit ω t)) =
      ∑ j ∈ Finset.Icc 1 t, fun i ↦ ∑ l : V, (M ^ j - consensusProj V) l i • step (t - j) l := by
    ext i; rw [Finset.sum_apply]
    exact dfedAvgMRoundInit_sub_mean_eq_sum hM K η β gradSample D hwInit ω t i
  rw [heq]
  calc frobeniusNorm (∑ j ∈ Finset.Icc 1 t, _)
      ≤ ∑ j ∈ Finset.Icc 1 t, frobeniusNorm (fun i ↦ ∑ l : V,
          (M ^ j - consensusProj V) l i • step (t - j) l) := frobeniusNorm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.Icc 1 t, frobeniusNorm (step (t - j)) * mixingRate M ^ j :=
        Finset.sum_le_sum fun j _ ↦ by
          simpa only [frobeniusNorm_apply, frobeniusNormSq_apply] using
            hM.sqrt_sum_norm_sq_mulVec_pow_sub_proj_le (step (t - j)) j
    _ ≤ ∑ j ∈ Finset.Icc 1 t, ((1 - β)⁻¹ * (η (t - j) * mixingRate M ^ j *
          ∑ s ∈ Finset.range K, frobeniusNorm (Gvec (t - j) s))) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hstep_eq : step (t - j) =
            -(η (t - j)) • ∑ s ∈ Finset.range K, momentumWeight K β s • Gvec (t - j) s := by
          ext l; simp only [step, Pi.smul_apply, Finset.sum_apply]
        have hstep : frobeniusNorm (step (t - j)) ≤
            η (t - j) * ((1 - β)⁻¹ * ∑ s ∈ Finset.range K, frobeniusNorm (Gvec (t - j) s)) := by
          rw [hstep_eq]; refine (frobeniusNorm_smul_le _ _).trans ?_
          rw [abs_neg, abs_of_nonneg (hη (t - j))]
          refine mul_le_mul_of_nonneg_left ((frobeniusNorm_sum_le _ _).trans ?_) (hη (t - j))
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s _ ↦ ?_
          exact (frobeniusNorm_smul_le _ _).trans (by
            rw [abs_of_nonneg (momentumWeight_nonneg hβ₀ K s)]; exact mul_le_mul_of_nonneg_right
              (momentumWeight_le_inv_one_sub hβ₀ hβ₁ K s) (frobeniusNorm_nonneg _))
        exact (mul_le_mul_of_nonneg_right hstep (pow_nonneg (mixingRate_nonneg M) j)).trans_eq
          (by ring)
    _ = _ := by rw [← Finset.mul_sum]

/-- Jensen/Cauchy–Schwarz inequality `𝔼[√g] ≤ √(𝔼[g])` under `uniformSampleMeasure` for
nonnegative `g : SampleSpace T K V n → ℝ`. -/
theorem integral_sqrt_le_sqrt_integral {T K n : ℕ} [NeZero n] {V : Type*} [Fintype V]
    {g : SampleSpace T K V n → ℝ} (hg : ∀ ξ, 0 ≤ g ξ) :
    ∫ ξ, Real.sqrt (g ξ) ∂(uniformSampleMeasure T K V n) ≤
      Real.sqrt (∫ ξ, g ξ ∂(uniformSampleMeasure T K V n)) := by
  rw [integral_uniformSampleMeasure, integral_uniformSampleMeasure]
  let m : ℝ := (Fintype.card (SampleSpace T K V n) : ℝ)
  have hm_pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hcs : ∑ ξ : SampleSpace T K V n, Real.sqrt (g ξ) ≤
      Real.sqrt m * Real.sqrt (∑ ξ : SampleSpace T K V n, g ξ) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun _ : SampleSpace T K V n ↦ (1 : ℝ)) (fun ξ ↦ Real.sqrt (g ξ))
    have h2 : Real.sqrt (∑ ξ : SampleSpace T K V n, Real.sqrt (g ξ) ^ 2) =
        Real.sqrt (∑ ξ : SampleSpace T K V n, g ξ) :=
      congrArg Real.sqrt (Finset.sum_congr rfl fun ξ _ ↦ Real.sq_sqrt (hg ξ))
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      h2] using h
  calc m⁻¹ * ∑ ξ : SampleSpace T K V n, Real.sqrt (g ξ)
      ≤ m⁻¹ * (Real.sqrt m * Real.sqrt (∑ ξ : SampleSpace T K V n, g ξ)) :=
        mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hm_pos.le)
    _ = Real.sqrt (m⁻¹ * ∑ ξ : SampleSpace T K V n, g ξ) := by
        rw [Real.sqrt_mul (inv_nonneg.mpr hm_pos.le), Real.sqrt_inv]
        have hrt_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
        field_simp [hm_pos.ne', hrt_ne]; rw [Real.sq_sqrt hm_pos.le]

/-- Expected Frobenius norm bound `√|V| · (σ + B)` for the client stochastic gradient vector at
round `r : Fin T` and local step `s : Fin K`. -/
theorem expected_frobeniusNorm_gradSample_le {T K n : ℕ} [NeZero n] {V E Ξ : Type*}
    [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : Matrix V V ℝ) (η : ℕ → ℝ)
    (β : ℝ) {σ B : ℝ} {gradF : V → E → E} {gradSample : E → Ξ → E} {D : V → Fin n → Ξ}
    (hvar : HasBoundedLocalGradVar σ gradF gradSample D) (hB : HasBoundedLocalGradNorm B gradF)
    (wInit : V → E) (r : Fin T) (s : Fin K) :
    ∫ ξ : SampleSpace T K V n, frobeniusNorm (fun i ↦ gradSample
        (dfedAvgMClientState K M η β gradSample D wInit (sampleToSeq ξ) r.1 s.1 i) (D i (ξ r i s)))
      ∂(uniformSampleMeasure T K V n) ≤ Real.sqrt (Fintype.card V) * (σ + B) := by
  let x : SampleSpace T K V n → V → E := fun ξ i ↦
    dfedAvgMClientState K M η β gradSample D wInit (sampleToSeq ξ) r.1 s.1 i
  let U : SampleSpace T K V n → V → E := fun ξ i ↦
    gradSample (x ξ i) (D i (ξ r i s)) - gradF i (x ξ i)
  let W : SampleSpace T K V n → V → E := fun ξ i ↦ gradF i (x ξ i)
  have hpt : ∀ ξ, frobeniusNorm (fun i ↦ gradSample (x ξ i) (D i (ξ r i s))) ≤
      frobeniusNorm (U ξ) + Real.sqrt (Fintype.card V) * B := by
    intro ξ
    have hdecomp : (fun i ↦ gradSample (x ξ i) (D i (ξ r i s))) = U ξ + W ξ := by ext i; simp [U, W]
    rw [hdecomp]; refine (frobeniusNorm_add_le (U ξ) (W ξ)).trans (add_le_add_right ?_ _)
    rw [frobeniusNorm_apply, ← Real.sqrt_sq hB.1, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact Real.sqrt_le_sqrt
      ((Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hB.2 i _) 2).trans_eq
        (by simp))
  have hU_exp : ∫ ξ, frobeniusNorm (U ξ) ∂(uniformSampleMeasure T K V n) ≤
      Real.sqrt (Fintype.card V) * σ := by
    calc ∫ ξ, frobeniusNorm (U ξ) ∂(uniformSampleMeasure T K V n)
        ≤ Real.sqrt (∫ ξ, frobeniusNormSq (U ξ) ∂(uniformSampleMeasure T K V n)) :=
          integral_sqrt_le_sqrt_integral fun ξ ↦ frobeniusNormSq_nonneg (U ξ)
      _ ≤ Real.sqrt ((Fintype.card V : ℝ) * σ ^ 2) := by
          refine Real.sqrt_le_sqrt ?_; simp only [frobeniusNormSq_apply]
          rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
          exact (Finset.sum_le_sum fun i _ ↦
            integral_uniformSampleMeasure_grad_sq_le M η β hvar wInit r i s).trans_eq (by simp)
      _ = Real.sqrt (Fintype.card V) * σ := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hvar.1]
  calc ∫ ξ, frobeniusNorm (fun i ↦ gradSample (x ξ i) (D i (ξ r i s)))
        ∂(uniformSampleMeasure T K V n)
      ≤ ∫ ξ, (frobeniusNorm (U ξ) + Real.sqrt (Fintype.card V) * B)
          ∂(uniformSampleMeasure T K V n) :=
        integral_mono Integrable.of_finite Integrable.of_finite hpt
    _ = (∫ ξ, frobeniusNorm (U ξ) ∂(uniformSampleMeasure T K V n)) +
          Real.sqrt (Fintype.card V) * B := by
        rw [integral_add Integrable.of_finite Integrable.of_finite]; simp
    _ ≤ _ := by linarith

/-- Expected Frobenius-norm consensus deviation bound (Lemma A.1) across rounds `t ≤ T` under
`HasBoundedLocalGradVar` and `HasBoundedLocalGradNorm`. -/
theorem expected_frobeniusNorm_dfedAvgMRoundInit_sub_mean_le {T K n : ℕ} [NeZero n]
    {V E Ξ : Type*} [Fintype V] [DecidableEq V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : SimpleGraph V} {M : Matrix V V ℝ} (hM : IsMixingMatrix G M)
    {η : ℕ → ℝ} (hη : ∀ s : ℕ, 0 ≤ η s) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {σ B : ℝ} {gradF : V → E → E} {gradSample : E → Ξ → E} {D : V → Fin n → Ξ}
    (hvar : HasBoundedLocalGradVar σ gradF gradSample D) (hB : HasBoundedLocalGradNorm B gradF)
    {wInit : V → E} {w0 : E} (hwInit : ∀ i : V, wInit i = w0) {t : ℕ} (ht : t ≤ T) :
    ∫ ξ : SampleSpace T K V n, frobeniusNorm (fun i ↦
        dfedAvgMRoundInit K M η β gradSample D wInit (sampleToSeq ξ) t i -
          meanClientState (dfedAvgMRoundInit K M η β gradSample D wInit (sampleToSeq ξ) t))
      ∂(uniformSampleMeasure T K V n) ≤
    (K : ℝ) * (1 - β)⁻¹ * Real.sqrt (Fintype.card V) * (σ + B) *
      ∑ j ∈ Finset.Icc 1 t, η (t - j) * mixingRate M ^ j := by
  have h1β : 0 ≤ (1 - β)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hβ₁.le)
  calc ∫ ξ, frobeniusNorm (fun i ↦
        dfedAvgMRoundInit K M η β gradSample D wInit (sampleToSeq ξ) t i -
          meanClientState (dfedAvgMRoundInit K M η β gradSample D wInit (sampleToSeq ξ) t))
        ∂(uniformSampleMeasure T K V n)
      ≤ ∫ ξ, ((1 - β)⁻¹ * ∑ j ∈ Finset.Icc 1 t, η (t - j) * mixingRate M ^ j *
          ∑ s ∈ Finset.range K, frobeniusNorm (fun i ↦
            gradSample (dfedAvgMClientState K M η β gradSample D wInit (sampleToSeq ξ) (t - j) s i)
              (D i (sampleToSeq ξ (t - j) i s))))
          ∂(uniformSampleMeasure T K V n) :=
        integral_mono Integrable.of_finite Integrable.of_finite fun ξ ↦
          frobeniusNorm_dfedAvgMRoundInit_sub_mean_le hM K hη hβ₀ hβ₁ gradSample D hwInit
            (sampleToSeq ξ) t
    _ = (1 - β)⁻¹ * ∑ j ∈ Finset.Icc 1 t, η (t - j) * mixingRate M ^ j *
          ∑ s ∈ Finset.range K, ∫ ξ, frobeniusNorm (fun i ↦
            gradSample (dfedAvgMClientState K M η β gradSample D wInit (sampleToSeq ξ) (t - j) s i)
              (D i (sampleToSeq ξ (t - j) i s))) ∂(uniformSampleMeasure T K V n) := by
        rw [integral_const_mul, integral_finsetSum (Finset.Icc 1 t) fun _ _ ↦ Integrable.of_finite]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_const_mul, integral_finsetSum (Finset.range K) fun _ _ ↦ Integrable.of_finite]
    _ ≤ (1 - β)⁻¹ * ∑ j ∈ Finset.Icc 1 t, η (t - j) * mixingRate M ^ j *
          ∑ _s ∈ Finset.range K, Real.sqrt (Fintype.card V) * (σ + B) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) h1β
        simp only [Finset.mem_Icc] at hj
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs ↦ ?_)
          (mul_nonneg (hη (t - j)) (pow_nonneg (mixingRate_nonneg M) j))
        have hr_lt : t - j < T := by omega
        have hs_lt : s < K := Finset.mem_range.mp hs
        simp_rw [show ∀ (ξ : SampleSpace T K V n) (i : V),
          sampleToSeq ξ (t - j) i s = ξ ⟨t - j, hr_lt⟩ i ⟨s, hs_lt⟩ from
          fun ξ i ↦ sampleToSeq_fin ξ ⟨t - j, hr_lt⟩ i ⟨s, hs_lt⟩]
        exact expected_frobeniusNorm_gradSample_le M η β hvar hB wInit ⟨t - j, hr_lt⟩ ⟨s, hs_lt⟩
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul]; ring

/-- Zero-momentum (`β = 0`) specialization of
`expected_frobeniusNorm_dfedAvgMRoundInit_sub_mean_le`. -/
theorem expected_frobeniusNorm_dfedAvgMRoundInit_sub_mean_zero_beta_le {T K n : ℕ} [NeZero n]
    {V E Ξ : Type*} [Fintype V] [DecidableEq V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : SimpleGraph V} {M : Matrix V V ℝ} (hM : IsMixingMatrix G M)
    {η : ℕ → ℝ} (hη : ∀ s : ℕ, 0 ≤ η s)
    {σ B : ℝ} {gradF : V → E → E} {gradSample : E → Ξ → E} {D : V → Fin n → Ξ}
    (hvar : HasBoundedLocalGradVar σ gradF gradSample D) (hB : HasBoundedLocalGradNorm B gradF)
    {wInit : V → E} {w0 : E} (hwInit : ∀ i : V, wInit i = w0) {t : ℕ} (ht : t ≤ T) :
    ∫ ξ : SampleSpace T K V n, frobeniusNorm (fun i ↦
        dfedAvgMRoundInit K M η 0 gradSample D wInit (sampleToSeq ξ) t i -
          meanClientState (dfedAvgMRoundInit K M η 0 gradSample D wInit (sampleToSeq ξ) t))
      ∂(uniformSampleMeasure T K V n) ≤
    (K : ℝ) * Real.sqrt (Fintype.card V) * (σ + B) *
      ∑ j ∈ Finset.Icc 1 t, η (t - j) * mixingRate M ^ j := by
  simpa using expected_frobeniusNorm_dfedAvgMRoundInit_sub_mean_le hM hη
    (le_rfl : (0 : ℝ) ≤ 0) (zero_lt_one : (0 : ℝ) < 1) hvar hB hwInit ht

end ConsensusDeviation

/-! ### 2. Collision-Avoidance Event and Lemma A.2 -/

section HardtSplitting

/-- Event on `SampleSpace T K V n` that client `iStar` never samples dataset index `lStar`
during the first `t₀` communication rounds (`t.1 < t₀`). -/
def avoidEvent {T K n : ℕ} {V : Type*} (t₀ : ℕ) (iStar : V) (lStar : Fin n) :
    Set (SampleSpace T K V n) :=
  {ξ | ∀ t : Fin T, t.1 < t₀ → ∀ k : Fin K, ξ t iStar k ≠ lStar}

/-- Definitional unfolding of `avoidEvent`. -/
theorem avoidEvent_def {T K n : ℕ} {V : Type*} (t₀ : ℕ) (iStar : V) (lStar : Fin n) :
    avoidEvent (T := T) (K := K) t₀ iStar lStar =
      {ξ | ∀ t : Fin T, t.1 < t₀ → ∀ k : Fin K, ξ t iStar k ≠ lStar} := rfl

/-- Membership characterization for `avoidEvent`. -/
@[simp, grind =]
theorem mem_avoidEvent_iff {T K n : ℕ} {V : Type*} {t₀ : ℕ} {iStar : V} {lStar : Fin n}
    {ξ : SampleSpace T K V n} :
    ξ ∈ avoidEvent t₀ iStar lStar ↔
      ∀ t : Fin T, t.1 < t₀ → ∀ k : Fin K, ξ t iStar k ≠ lStar := Iff.rfl

/-- On `avoidEvent t₀ iStar lStar` (`t₀ ≤ T`), two neighboring datasets differing only at
`(iStar, lStar)` produce identical `DFedAvgM` trajectories up to round `t₀`. -/
theorem dfedAvgMRoundInit_eq_on_avoidEvent {T K n : ℕ} [NeZero n]
    {V E Ξ : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (M : Matrix V V ℝ) (η : ℕ → ℝ) (β : ℝ) (gradSample : E → Ξ → E)
    {D D' : V → Fin n → Ξ} {iStar : V} {lStar : Fin n}
    (hdiff : ∀ (i : V) (l : Fin n), (i, l) ≠ (iStar, lStar) → D i l = D' i l)
    (wInit : V → E) {t₀ : ℕ} (ht₀ : t₀ ≤ T) {ξ : SampleSpace T K V n}
    (hξ : ξ ∈ avoidEvent t₀ iStar lStar) :
    dfedAvgMRoundInit K M η β gradSample D wInit (sampleToSeq ξ) t₀ =
      dfedAvgMRoundInit K M η β gradSample D' wInit (sampleToSeq ξ) t₀ := by
  refine dfedAvgMRoundInit_congr fun t' ht' i s hs ↦ ?_
  have htT : t' < T := lt_of_lt_of_le ht' ht₀; rw [sampleToSeq_fin ξ ⟨t', htT⟩ i ⟨s, hs⟩]
  refine hdiff i _ fun heq ↦ ?_
  have hi : i = iStar := congrArg Prod.fst heq
  have hl : ξ ⟨t', htT⟩ i ⟨s, hs⟩ = lStar := congrArg Prod.snd heq
  subst hi; exact hξ ⟨t', htT⟩ ht' ⟨s, hs⟩ hl

/-- Probability-splitting stability bound (Lemma A.2): for nonnegative `Mf`-bounded `B`-Lipschitz
per-sample loss and `t₀ ≤ T`, the expected loss discrepancy splits between hitting `(iStar, lStar)`
before round `t₀` and conditioning on `avoidEvent t₀ iStar lStar`. -/
theorem hardt_stability_splitting {T K n : ℕ} [NeZero n]
    {V E Ξ : Type*} [Fintype V] [NormedAddCommGroup E] [Module ℝ E]
    (M : Matrix V V ℝ) (η : ℕ → ℝ) (β : ℝ) {loss : E → Ξ → ℝ} {gradSample : E → Ξ → E} {B Mf : ℝ}
    (hLip : IsPerSampleLipschitz B loss) (hBd : IsPerSampleNonnegBounded Mf loss)
    (D D' : V → Fin n → Ξ) (iStar : V) (lStar : Fin n)
    (wInit : V → E) {t₀ : ℕ} (ht₀ : t₀ ≤ T) (z : Ξ) :
    ∫ ξ : SampleSpace T K V n,
      |loss (dfedAvgMOutput M η β gradSample D wInit ξ) z -
        loss (dfedAvgMOutput M η β gradSample D' wInit ξ) z| ∂(uniformSampleMeasure T K V n) ≤
    Mf * (1 - (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (t₀ * K)) + B * ∫ ξ in avoidEvent t₀ iStar lStar,
        ‖dfedAvgMOutput M η β gradSample D wInit ξ -
          dfedAvgMOutput M η β gradSample D' wInit ξ‖ ∂(uniformSampleMeasure T K V n) := by
  let μ := uniformSampleMeasure T K V n
  let E_avoid := avoidEvent (T := T) (K := K) t₀ iStar lStar
  rw [← integral_add_compl (Set.toFinite E_avoid).measurableSet Integrable.of_finite]
  have h_avoid : ∫ ξ in E_avoid,
      |loss (dfedAvgMOutput M η β gradSample D wInit ξ) z -
        loss (dfedAvgMOutput M η β gradSample D' wInit ξ) z| ∂μ ≤
      B * ∫ ξ in E_avoid, ‖dfedAvgMOutput M η β gradSample D wInit ξ -
          dfedAvgMOutput M η β gradSample D' wInit ξ‖ ∂μ := by
    rw [← integral_const_mul]
    exact setIntegral_mono Integrable.of_finite Integrable.of_finite fun ξ ↦ hLip.2 z _ _
  have h_hit : ∫ ξ in E_avoidᶜ,
      |loss (dfedAvgMOutput M η β gradSample D wInit ξ) z -
        loss (dfedAvgMOutput M η β gradSample D' wInit ξ) z| ∂μ ≤
      Mf * (1 - (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (t₀ * K)) := by
    calc ∫ ξ in E_avoidᶜ,
          |loss (dfedAvgMOutput M η β gradSample D wInit ξ) z -
            loss (dfedAvgMOutput M η β gradSample D' wInit ξ) z| ∂μ
        ≤ ∫ _ξ in E_avoidᶜ, Mf ∂μ :=
          setIntegral_mono Integrable.of_finite Integrable.of_finite fun ξ ↦ hBd.abs_sub_le z _ _
      _ = Mf * (μ E_avoidᶜ).toReal := by simp [measureReal_def, mul_comm]
      _ = Mf * (1 - (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (t₀ * K)) := by
          have hcompl : E_avoidᶜ = {ξ : SampleSpace T K V n |
              ∃ t : Fin T, t.1 < t₀ ∧ ∃ k : Fin K, ξ t iStar k = lStar} := by
            ext ξ; simp [E_avoid, avoidEvent]
          rw [hcompl]; exact congrArg (Mf * ·) (uniformSampleMeasure_hit_prefix ht₀ iStar lStar)
  linarith

/-- Linear-in-`t₀` collision-avoidance stability bound (Lemma A.2 linear form). -/
theorem hardt_stability_linear_splitting {T K n : ℕ} [NeZero n]
    {V E Ξ : Type*} [Fintype V] [NormedAddCommGroup E] [Module ℝ E]
    (M : Matrix V V ℝ) (η : ℕ → ℝ) (β : ℝ) {loss : E → Ξ → ℝ} {gradSample : E → Ξ → E} {B Mf : ℝ}
    (hLip : IsPerSampleLipschitz B loss) (hBd : IsPerSampleNonnegBounded Mf loss)
    (D D' : V → Fin n → Ξ) (iStar : V) (lStar : Fin n)
    (wInit : V → E) {t₀ : ℕ} (ht₀ : t₀ ≤ T) (z : Ξ) :
    ∫ ξ : SampleSpace T K V n,
      |loss (dfedAvgMOutput M η β gradSample D wInit ξ) z -
        loss (dfedAvgMOutput M η β gradSample D' wInit ξ) z| ∂(uniformSampleMeasure T K V n) ≤
    ((t₀ * K : ℝ) / (n : ℝ)) * Mf + B * ∫ ξ in avoidEvent t₀ iStar lStar,
        ‖dfedAvgMOutput M η β gradSample D wInit ξ -
          dfedAvgMOutput M η β gradSample D' wInit ξ‖ ∂(uniformSampleMeasure T K V n) := by
  refine (hardt_stability_splitting M η β hLip hBd D D' iStar lStar wInit ht₀ z).trans ?_
  have hcompl : 1 - (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (t₀ * K) ≤ (t₀ * K : ℝ) / (n : ℝ) := by
    rw [← uniformSampleMeasure_hit_prefix ht₀ iStar lStar]
    exact uniformSampleMeasure_hit_prefix_le ht₀ iStar lStar
  have hmul := mul_le_mul_of_nonneg_left hcompl hBd.1; linarith

end HardtSplitting

end Papers.arxiv_2112_15486

end
