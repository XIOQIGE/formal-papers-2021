module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Lindon Roberts, "Scalable
   Subspace Methods for Derivative-Free Nonlinear Least-Squares Optimization", arXiv:2102.12016,
   https://arxiv.org/abs/2102.12016, DOI: https://doi.org/10.1007/s10107-022-01836-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2102_12016.CertifiedComplexity
public import Papers.arxiv_2102_12016.ChernoffConcentration
public import Papers.arxiv_2102_12016.HashingJLT

import Mathlib.Analysis.Calculus.ContDiff.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# High-Dimensional Stochastic Intended-Domain Witness (`RSDFO-GN` & `RSDFO`)

Constructs a genuine, non-degenerate, high-dimensional (`1 ≤ p < n`) stochastic `RSDFO-GN` and
`RSDFO` trajectory on a countable infinite product probability space (`Measure.infinitePi`) using
the Kane–Nelson `$s$-hashing` JLT (`HashingJLT`), `Optimization.cauchyPoint`, and scaled
coordinate Gauss–Newton interpolation (`RSDFOGNTrajectories`), establishing joint consistency of
all hypotheses across Sections 2.3, 2.4, and 3.2 of Cartis and Roberts (`arXiv:2102.12016`).

## Main declarations

- `C4Const_eq`, `c2Const_eq`: invariance of `C4Const` and `c2Const` when `κH` varies.
- `exists_joint_intended_domain_stochastic_witness`: joint high-dimensional (`1 ≤ p < n`)
  stochastic witness satisfying all standing, smoothness, poisedness, measurability, and
  conditional sketching assumptions of `RSDFO-GN` and `RSDFO`.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2102_12016

/-! ### 1. Parameter Invariance and Non-Circular Dimension Selection -/

section ParameterSelection

/-- `C4Const P` depends only on `γdec, γinc, γincBar, γC, γF, βF` (independent of `κH`). -/
public theorem C4Const_eq {P Q : RSDFOParams} (hdec : P.γdec = Q.γdec) (hinc : P.γinc = Q.γinc)
    (hincBar : P.γincBar = Q.γincBar) (hC : P.γC = Q.γC) (hF : P.γF = Q.γF)
    (hβ : P.βF = Q.βF) : C4Const P = C4Const Q := by
  simp only [C4Const_def, C1Const_def, C3Const_def, RSDFOParams.γmax_def, RSDFOParams.γmin_def,
    hdec, hinc, hincBar, hC, hF, hβ]

/-- `c2Const P` depends only on the Cauchy decrease fraction `c₁`. -/
public theorem c2Const_eq {P Q : RSDFOParams} (hc₁ : P.c₁ = Q.c₁) : c2Const P = c2Const Q := by
  simp only [c2Const_def, hc₁]

private noncomputable def witnessBaseParams : RSDFOParams :=
  ⟨1, 2, 1 / 2, 32, 64, 1, 1, 1 / 2, 1 / 4, 1 / 2, 1 / 4, 1 / 2, 1, 1, 1, 1 / 2, 1 / 2⟩
private noncomputable def witnessParams (n : ℕ) : RSDFOParams :=
  { witnessBaseParams with κH := (n : ℝ) }
private noncomputable def witnessDeltaS : ℝ := 1 / (2 * (1 + 2 * C4Const witnessBaseParams))

private lemma witnessBaseParams_isAdmissible : witnessBaseParams.IsAdmissible := by
  rw [RSDFOParams.isAdmissible_iff]; dsimp [witnessBaseParams]; norm_num

private lemma witnessParams_isAdmissible {n : ℕ} (hn : 1 ≤ n) : (witnessParams n).IsAdmissible := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [RSDFOParams.isAdmissible_iff]; dsimp [witnessParams, witnessBaseParams]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hn',
    by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma witnessParams_βF_le_c2Const (n : ℕ) :
    (witnessParams n).βF ≤ c2Const (witnessParams n) := by
  have hsq : (5 / 4 : ℝ) ≤ √2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]; exact Real.sqrt_le_sqrt (by norm_num)
  rw [c2Const_eq (P := witnessParams n) (Q := witnessBaseParams) rfl,
    show (witnessParams n).βF = 1 / 4 from rfl]
  exact le_trans (by linarith) (sqrt_two_sub_one_le_c2Const witnessBaseParams_isAdmissible)

private lemma witnessParams_γmin_sq_inv_lt_γinc (n : ℕ) :
    ((witnessParams n).γmin ^ 2)⁻¹ < (witnessParams n).γinc := by
  rw [RSDFOParams.γmin_def]; dsimp [witnessParams, witnessBaseParams]; norm_num

private lemma witnessDeltaS_bounds (n : ℕ) :
    0 < witnessDeltaS ∧ witnessDeltaS < 1 / (1 + 2 * C4Const (witnessParams n)) ∧
      witnessDeltaS < 1 := by
  have hC4 : 0 < C4Const witnessBaseParams := C4Const_pos witnessBaseParams_isAdmissible
  have hden : 0 < 1 + 2 * C4Const witnessBaseParams := by linarith
  have hpos : 0 < witnessDeltaS := by dsimp [witnessDeltaS]; positivity
  have hC4_eq : C4Const (witnessParams n) = C4Const witnessBaseParams :=
    C4Const_eq rfl rfl rfl rfl rfl rfl
  have hlt_bound : witnessDeltaS < 1 / (1 + 2 * C4Const (witnessParams n)) := by
    rw [hC4_eq]; dsimp [witnessDeltaS]; exact one_div_lt_one_div_of_lt hden (by linarith)
  exact ⟨hpos, hlt_bound, hlt_bound.trans (by rw [hC4_eq, div_lt_one hden]; linarith)⟩

end ParameterSelection

/-! ### 2. Identity Least-Squares Objective and Scaled Coordinate Interpolation -/

section ObjectiveAndInterpolation

private noncomputable def witnessInit (n : ℕ) [NeZero n] : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single 0 1

private lemma gradient_lsObjective_id {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    gradient (lsObjective (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) y = y := by
  simpa [Matrix.toEuclideanLin] using
    gradient_lsObjective (hasFDerivAt_id y) 1 (by ext v i; simp [Matrix.toEuclideanLin])

private lemma smooth_properties_id (n : ℕ) [NeZero n] :
    let r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := id
    let x₀ := witnessInit n
    0 < lsObjective r x₀ ∧ gradient (lsObjective r) x₀ ≠ 0 ∧
      IsSmoothResidual r x₀ 2 0 ∧ LipschitzWith (Real.toNNReal 0) (fderiv ℝ r) ∧
      (∀ z ∈ extendedLevelSet (lsObjective r) x₀ 2, ‖r z‖ ≤ 3 ∧ ‖fderiv ℝ r z‖ ≤ 1) ∧
      IsSmoothObjective (lsObjective r) x₀ 2 0 1 := by
  intro r x₀
  have hnorm0 : ‖x₀‖ = 1 := by simp [x₀, witnessInit, PiLp.norm_single]
  have hf0 : lsObjective r x₀ = 1 / 2 := by
    rw [lsObjective_def]; dsimp only [r, id]; rw [hnorm0]; norm_num
  have hsub : extendedLevelSet (lsObjective r) x₀ 2 ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 3 := fun z hz ↦ by
    rcases (mem_extendedLevelSet_iff _ _ _ _).mp hz with ⟨y, hy, hzy⟩
    rw [hf0, lsObjective_def] at hy; dsimp only [r, id] at hy
    have hy1 : ‖y‖ ≤ 1 := by nlinarith [norm_nonneg y]
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_norm_sub_add z y).trans (by linarith)
  have hg_ne : gradient (lsObjective r) x₀ ≠ 0 := by
    rw [gradient_lsObjective_id]; intro h0; rw [h0, norm_zero] at hnorm0; norm_num at hnorm0
  have hfd : fderiv ℝ r = fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    ext x v; simp [r]
  have hJl : LipschitzWith (Real.toNNReal 0) (fderiv ℝ r) := by
    rw [hfd]; exact LipschitzWith.const' _
  have hJ_univ : ∀ z : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ r z‖ ≤ 1 := fun _ ↦ by
    rw [hfd]; exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
  have hbdd : ∀ z ∈ extendedLevelSet (lsObjective r) x₀ 2, ‖r z‖ ≤ 3 ∧ ‖fderiv ℝ r z‖ ≤ 1 :=
    fun z hz ↦ ⟨by simpa [r, Metric.mem_closedBall, dist_zero_right] using hsub hz, hJ_univ z⟩
  have hsobj : IsSmoothObjective (lsObjective r) x₀ 2 0 1 := by
    simpa using lsObjective_isSmoothObjective_of_convex_superset convex_univ (Set.subset_univ _)
      contDiff_id zero_le_one le_rfl (by norm_num : (0 : ℝ) < 1 ^ 2 + 3 * 0)
      (fun z hz ↦ (hbdd z hz).1) (fun z _ ↦ hJ_univ z) hJl.lipschitzOnWith
  exact ⟨by linarith, hg_ne, ⟨by norm_num, Metric.isBounded_closedBall.subset hsub, contDiff_id,
    le_rfl, hJl.lipschitzOnWith⟩, hJl, hbdd, hsobj⟩

private noncomputable def gnCoordNodes (p n : ℕ) (Δ : ℝ) (t : Fin p) : EuclideanSpace ℝ (Fin p) :=
  (Δ / √(n : ℝ)) • EuclideanSpace.single t 1

private lemma subspaceStepMatrix_gnCoordNodes (p n : ℕ) (Δ : ℝ) :
    subspaceStepMatrix (gnCoordNodes p n Δ) = (Δ / √(n : ℝ)) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  ext t j
  simp only [subspaceStepMatrix_apply, gnCoordNodes, PiLp.smul_apply, EuclideanSpace.single,
    smul_eq_mul, Matrix.smul_apply, Matrix.one_apply]
  by_cases h : t = j
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma isUnit_and_inv_subspaceStepMatrix_gnCoordNodes {p n : ℕ} (hn : 1 ≤ n)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    IsUnit (subspaceStepMatrix (gnCoordNodes p n Δ)) ∧
      (subspaceStepMatrix (gnCoordNodes p n Δ))⁻¹ =
        (√(n : ℝ) / Δ) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  let α : ℝ := Δ / √(n : ℝ)
  have hα : α ≠ 0 := (div_pos hΔ hsqrt_pos).ne'
  have hmul1 : (α • (1 : Matrix (Fin p) (Fin p) ℝ)) * (α⁻¹ • 1) = 1 := by
    rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hα, one_smul]
  have hmul2 : (α⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)) * (α • 1) = 1 := by
    rw [smul_mul_smul_comm, mul_one, inv_mul_cancel₀ hα, one_smul]
  rw [subspaceStepMatrix_gnCoordNodes]
  exact ⟨isUnit_iff_exists.mpr ⟨α⁻¹ • 1, hmul1, hmul2⟩,
    (Matrix.inv_eq_right_inv hmul1).trans (by rw [inv_div])⟩

private lemma isPoisedInBall_gnCoordNodes {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    {Q : Matrix (Fin n) (Fin p) ℝ} (hQ : ‖Q‖ ≤ √(n : ℝ)) {Δ : ℝ} (hΔ : 0 < Δ) :
    IsPoisedInBall Q (gnCoordNodes p n Δ) Δ (1 + (p : ℝ) * √(n : ℝ)) := by
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hp_one : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  obtain ⟨hW, hWinv⟩ := isUnit_and_inv_subspaceStepMatrix_gnCoordNodes (p := p) hn hΔ
  refine ⟨fun t ↦ ?_, hW, fun s hs ↦ ?_⟩
  · have hnode : ‖gnCoordNodes p n Δ t‖ = Δ / √(n : ℝ) := by
      rw [gnCoordNodes, norm_smul, PiLp.norm_single, norm_one, mul_one,
        Real.norm_of_nonneg (div_pos hΔ hsqrt_pos).le]
    exact (norm_toEuclideanLin_le Q _).trans (by
      rw [hnode]
      exact (mul_le_mul_of_nonneg_right hQ (div_pos hΔ hsqrt_pos).le).trans_eq
        (mul_div_cancel₀ Δ hsqrt_pos.ne'))
  · have hl_succ : ∀ t : Fin p, |lagrangePolySucc (gnCoordNodes p n Δ) t s| ≤ √(n : ℝ) := fun t ↦ by
      have heval : lagrangePolySucc (gnCoordNodes p n Δ) t s = (√(n : ℝ) / Δ) * s t := by
        rw [lagrangePolySucc_def, hWinv, PiLp.inner_apply]
        have hsum : (∑ i : Fin p, ⟪s.ofLp i,
            (WithLp.toLp 2 (((√(n : ℝ) / Δ) • (1 : Matrix (Fin p) (Fin p) ℝ)).col t)).ofLp i⟫_ℝ) =
            ∑ i : Fin p, if i = t then (√(n : ℝ) / Δ) * s i else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by
            simp only [RCLike.inner_apply, conj_trivial, Matrix.col_apply, Matrix.smul_apply,
              Matrix.one_apply, smul_eq_mul]
            split_ifs <;> ring
        rw [hsum, Finset.sum_ite_eq' Finset.univ t]; simp
      have hst : |s t| ≤ Δ := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le s t).trans hs
      rw [heval, abs_mul, abs_of_pos (div_pos hsqrt_pos hΔ)]
      exact (mul_le_mul_of_nonneg_left hst (div_pos hsqrt_pos hΔ).le).trans_eq
        (div_mul_cancel₀ _ hΔ.ne')
    refine ⟨?_, fun t ↦ (hl_succ t).trans (by nlinarith)⟩
    rw [lagrangePolyZero_def]
    have hsum_abs : |∑ t : Fin p, lagrangePolySucc (gnCoordNodes p n Δ) t s| ≤
        (p : ℝ) * √(n : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun t _ ↦ hl_succ t).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
    exact (abs_sub _ _).trans (by rw [abs_one]; linarith)

private lemma isQFullyLinear_gnReducedModel_id {p n : ℕ} (Q : Matrix (Fin n) (Fin p) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {Δ κef κeg : ℝ} (hΔ : 0 ≤ Δ) (hκef : 0 ≤ κef)
    (hκeg : 0 ≤ κeg) :
    IsQFullyLinear (lsObjective (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
      Q x Δ κef κeg (gnReducedModel id x Q) := fun s _ ↦
  ⟨by rw [gnReducedModel_eval_eq, lsObjective_def]; dsimp only [id]
      rw [sub_self, abs_zero]; exact mul_nonneg hκef (sq_nonneg Δ),
   by rw [gradient_lsObjective_id, gnReducedModel_gradHat_add_hessHat]; dsimp only [id]
      rw [sub_self, norm_zero]; exact mul_nonneg hκeg hΔ⟩

end ObjectiveAndInterpolation

/-! ### 3. Constructive Prefix-Adapted `RSDFO-GN` Trajectory -/

section ConstructiveTrajectory

private abbrev HashingCode (p n s : ℕ) : Type :=
  Fin n → Fin (hashingSubsets p s).card × (Fin p → Bool)

private noncomputable def witnessNextX {n p : ℕ} (P : RSDFOParams)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ)
    (Q : Matrix (Fin n) (Fin p) ℝ) (mHat : ReducedQuadModel p)
    (sHat : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin n) :=
  @ite _ (¬ (‖mHat.gradHat‖ < P.εC ∧ ‖mHat.gradHat‖ < P.μ⁻¹ * Δ) ∧ P.βF * Δ ≤ ‖sHat‖ ∧
      P.η₁ ≤ rsdfoRatio f Q x mHat sHat)
    (Classical.propDecidable _) (x + Q.toEuclideanLin sHat) x

private noncomputable def witnessNextDelta {n p : ℕ} (P : RSDFOParams)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ)
    (Q : Matrix (Fin n) (Fin p) ℝ) (mHat : ReducedQuadModel p)
    (sHat : EuclideanSpace ℝ (Fin p)) : ℝ :=
  let ρ := rsdfoRatio f Q x mHat sHat
  @ite _ (‖mHat.gradHat‖ < P.εC ∧ ‖mHat.gradHat‖ < P.μ⁻¹ * Δ) (Classical.propDecidable _)
    (P.γC * Δ)
    (@ite _ (‖sHat‖ < P.βF * Δ) (Classical.propDecidable _) (P.γF * Δ)
      (@ite _ (P.η₂ ≤ ρ) (Classical.propDecidable _)
        (min (max (P.γinc * Δ) (P.γincBar * ‖sHat‖)) P.Δmax)
        (@ite _ (P.η₁ ≤ ρ) (Classical.propDecidable _)
          (max (P.γdec * Δ) ‖sHat‖) (min (P.γdec * Δ) ‖sHat‖))))

private lemma witnessNextDelta_pos {n p : ℕ} {P : RSDFOParams} (hP : P.IsAdmissible)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) {Δ : ℝ} (hΔ : 0 < Δ)
    (Q : Matrix (Fin n) (Fin p) ℝ) (mHat : ReducedQuadModel p)
    (sHat : EuclideanSpace ℝ (Fin p)) : 0 < witnessNextDelta P f x Δ Q mHat sHat := by
  classical
  dsimp only [witnessNextDelta]; split_ifs with hcrit hsaf hρ₂ hρ₁
  · exact mul_pos hP.γC_pos hΔ
  · exact mul_pos hP.γF_pos hΔ
  · exact lt_min (lt_max_of_lt_left (mul_pos hP.γinc_pos hΔ)) hP.Δmax_pos
  · exact lt_max_of_lt_left (mul_pos hP.γdec_pos hΔ)
  · exact lt_min (mul_pos hP.γdec_pos hΔ)
      (lt_of_lt_of_le (mul_pos hP.βF_pos hΔ) (not_lt.mp hsaf))

private lemma isCertifiedRSDFOStep_of_witnessNext {n p : ℕ} {P : RSDFOParams}
    (hP : P.IsAdmissible) {f : EuclideanSpace ℝ (Fin n) → ℝ} {cert : Prop} (hcert : cert)
    {x : EuclideanSpace ℝ (Fin n)} {Δ : ℝ} {Q QNext : Matrix (Fin n) (Fin p) ℝ}
    {mHat mHatNext : ReducedQuadModel p} {sHat sHatNext : EuclideanSpace ℝ (Fin p)}
    (heval0 : mHat.eval 0 = f x) (hsym : mHat.hessHat.IsSymm) (hH : ‖mHat.hessHat‖ ≤ P.κH)
    (hcauchy : IsCauchyStep P mHat Δ sHat) :
    IsCertifiedRSDFOStep P f cert ⟨x, Δ, false, Q, mHat, sHat⟩
      ⟨witnessNextX P f x Δ Q mHat sHat, witnessNextDelta P f x Δ Q mHat sHat,
        false, QNext, mHatNext, sHatNext⟩ := by
  classical
  have hcrit_iff : IsCriticalityCondition P mHat Δ cert ↔
      ‖mHat.gradHat‖ < P.εC ∧ ‖mHat.gradHat‖ < P.μ⁻¹ * Δ := by
    simp [isCriticalityCondition_iff, hcert]
  set ρ := rsdfoRatio f Q x mHat sHat
  have hacc_iff : (P.η₂ ≤ ρ ∨ (P.η₁ ≤ ρ ∧ cert)) ↔ P.η₁ ≤ ρ :=
    ⟨fun h ↦ h.elim (le_trans hP.η₁_le_η₂) And.left, fun h ↦ Or.inr ⟨h, hcert⟩⟩
  refine ⟨heval0, hsym, hH, hcauchy, fun h ↦ absurd h Bool.false_ne_true,
    fun h ↦ absurd h Bool.false_ne_true, ?_, ?_, ?_⟩
  · intro hC; have hC' := hcrit_iff.mp hC
    dsimp only [witnessNextX, witnessNextDelta]
    rw [ite_eq_right (fun h ↦ h.1 hC'), ite_eq_left hC']; exact ⟨rfl, rfl, by simp [hcert]⟩
  · intro hnC hsaf
    have hnC' : ¬ (‖mHat.gradHat‖ < P.εC ∧ ‖mHat.gradHat‖ < P.μ⁻¹ * Δ) :=
      fun h ↦ hnC (hcrit_iff.mpr h)
    dsimp only [witnessNextX, witnessNextDelta]
    rw [ite_eq_right (fun h ↦ not_le_of_gt hsaf h.2.1), ite_eq_right hnC', ite_eq_left hsaf]
    exact ⟨rfl, rfl, by simp [hcert]⟩
  · intro hnC hnsaf
    have hnC' : ¬ (‖mHat.gradHat‖ < P.εC ∧ ‖mHat.gradHat‖ < P.μ⁻¹ * Δ) :=
      fun h ↦ hnC (hcrit_iff.mpr h)
    dsimp only [witnessNextX, witnessNextDelta]
    rw [ite_eq_right hnC', ite_eq_right (not_lt.mpr hnsaf)]
    refine ⟨fun hacc ↦ ite_eq_left ⟨hnC', hnsaf, hacc_iff.mp hacc⟩,
      fun hnacc ↦ ite_eq_right fun h ↦ hnacc (hacc_iff.mpr h.2.2), fun hρ₂ ↦ ite_eq_left hρ₂,
      fun hρ₁ hρ₂_lt _ ↦ by rw [ite_eq_right (not_le.mpr hρ₂_lt), ite_eq_left hρ₁],
      fun hnacc ↦ ?_, by simp [hcert]⟩
    have hnρ₁ : ¬ P.η₁ ≤ ρ := fun h ↦ hnacc (hacc_iff.mpr h)
    rw [ite_eq_right (fun h ↦ hnρ₁ (le_trans hP.η₁_le_η₂ h)), ite_eq_right hnρ₁]

private noncomputable def gnStateOfXDelta {p n s : ℕ} (hsp : s ≤ p)
    (xΔ : EuclideanSpace ℝ (Fin n) × ℝ) (c : HashingCode p n s) : RSDFOGNState n p where
  x := xΔ.1
  Δ := xΔ.2
  checkModel := false
  Q := (hashingMatrixOf hsp c)ᵀ
  sHatNodes := gnCoordNodes p n xΔ.2
  sHat :=
    let mHat := gnReducedModel (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      xΔ.1 (gnSubspaceJacobian id (hashingMatrixOf hsp c)ᵀ xΔ.1 (gnCoordNodes p n xΔ.2))
    Optimization.cauchyPoint (Matrix.toEuclideanCLM (𝕜 := ℝ) mHat.hessHat) mHat.gradHat xΔ.2

private noncomputable def gnPrefixXDelta {p n s : ℕ} [NeZero n] (hsp : s ≤ p) :
    (k : ℕ) → (Fin k → HashingCode p n s) → EuclideanSpace ℝ (Fin n) × ℝ
  | 0, _ => (witnessInit n, (witnessParams n).Δ₀)
  | k + 1, hist =>
      let st := gnStateOfXDelta hsp (gnPrefixXDelta hsp k (Fin.init hist)) (hist (Fin.last k))
      let f := lsObjective (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (witnessNextX (witnessParams n) f st.x st.Δ st.Q (st.model id) st.sHat,
        witnessNextDelta (witnessParams n) f st.x st.Δ st.Q (st.model id) st.sHat)

private lemma gnPrefixXDelta_delta_pos {p n s : ℕ} [NeZero n] (hn : 1 ≤ n) (hsp : s ≤ p) :
    ∀ (k : ℕ) (hist : Fin k → HashingCode p n s), 0 < (gnPrefixXDelta hsp k hist).2
  | 0, _ => (witnessParams_isAdmissible hn).Δ₀_pos
  | k + 1, hist =>
      witnessNextDelta_pos (witnessParams_isAdmissible hn) _ _
        (gnPrefixXDelta_delta_pos hn hsp k (Fin.init hist)) _ _ _

private def histPrefix {α : Type*} (k : ℕ) (ω : ℕ → α) : Fin k → α := fun i ↦ ω i.1
private noncomputable def stochGNTraj {p n s : ℕ} [NeZero n] (hsp : s ≤ p)
    (ω : ℕ → HashingCode p n s) (k : ℕ) : RSDFOGNState n p :=
  gnStateOfXDelta hsp (gnPrefixXDelta hsp k (histPrefix k ω)) (ω k)
private noncomputable def gnPrefixStates {p n s : ℕ} [NeZero n] (hsp : s ≤ p) (k : ℕ)
    (hist : Fin k → HashingCode p n s) (i : Fin k) : RSDFOGNState n p :=
  gnStateOfXDelta hsp
    (gnPrefixXDelta hsp i.1 (fun j : Fin i.1 ↦ hist ⟨j.1, j.2.trans i.2⟩)) (hist i)

private lemma stochGNTraj_opNorm_Q_le {p n s : ℕ} [NeZero n] (hsp : s ≤ p)
    (ω : ℕ → HashingCode p n s) (k : ℕ) : ‖(stochGNTraj hsp ω k).Q‖ ≤ √(n : ℝ) :=
  (isHashingMatrix_hashingMatrixOf hsp (ω k)).opNorm_transpose_le_sqrt

private lemma stochGNTraj_isPoisedInBall {p n s : ℕ} [NeZero n] (hp : 1 ≤ p) (hn : 1 ≤ n)
    (hsp : s ≤ p) (ω : ℕ → HashingCode p n s) (k : ℕ) :
    IsPoisedInBall (stochGNTraj hsp ω k).Q (stochGNTraj hsp ω k).sHatNodes
      (stochGNTraj hsp ω k).Δ (1 + (p : ℝ) * √(n : ℝ)) :=
  isPoisedInBall_gnCoordNodes hp hn (stochGNTraj_opNorm_Q_le hsp ω k)
    (gnPrefixXDelta_delta_pos hn hsp k (histPrefix k ω))

private lemma isRSDFOGNTrajectory_stochGNTraj {p n s : ℕ} [NeZero n] (hp : 1 ≤ p) (hn : 1 ≤ n)
    (hsp : s ≤ p) (ω : ℕ → HashingCode p n s) :
    IsRSDFOGNTrajectory (witnessParams n)
      (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (1 + (p : ℝ) * √(n : ℝ)) (witnessInit n) (stochGNTraj hsp ω) := by
  have hP := witnessParams_isAdmissible hn
  refine ⟨rfl, rfl, rfl, fun k ↦ ?_⟩
  let st := stochGNTraj hsp ω k
  have hΔ : 0 < st.Δ := gnPrefixXDelta_delta_pos hn hsp k (histPrefix k ω)
  have hpoised := stochGNTraj_isPoisedInBall hp hn hsp ω k
  have hJ : st.jacobian id = st.Q :=
    (gnSubspaceJacobian_eq_of_interp id st.Q st.x st.sHatNodes hpoised.2.isUnit fun _ ↦ rfl).symm
  have hm_eq : st.model id = gnReducedModel id st.x st.Q := by rw [RSDFOGNState.model_def, hJ]
  have heval0 : (st.model id).eval 0 = lsObjective id st.x := by
    rw [hm_eq, gnReducedModel_eval_eq]; simp [lsObjective_def]
  have hsym : (st.model id).hessHat.IsSymm := hm_eq ▸ gnReducedModel_hessHat_isSymm id st.x st.Q
  have hH : ‖(st.model id).hessHat‖ ≤ (witnessParams n).κH := by
    rw [hm_eq]
    exact (norm_gnReducedModel_hessHat_le id st.x st.Q).trans
      ((pow_le_pow_left₀ (norm_nonneg _) (stochGNTraj_opNorm_Q_le hsp ω k) 2).trans_eq
        (Real.sq_sqrt (Nat.cast_nonneg n)))
  have hcauchy : IsCauchyStep (witnessParams n) (st.model id) st.Δ st.sHat :=
    isCauchyStep_cauchyPoint hP.c₁_pos.le (by norm_num [witnessParams, witnessBaseParams])
      (st.model id) hΔ.le
  exact ⟨hpoised.2.isUnit, isCertifiedRSDFOStep_of_witnessNext hP hpoised heval0 hsym hH hcauchy⟩

private lemma isRSDFOTrajectory_stochGNTraj {p n s : ℕ} [NeZero n] (hp : 1 ≤ p) (hn : 1 ≤ n)
    (hsp : s ≤ p) (ω : ℕ → HashingCode p n s) :
    IsRSDFOTrajectory (witnessParams n)
      (lsObjective (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
      (witnessInit n) (fun k ↦ (stochGNTraj hsp ω k).toRSDFOState id) := by
  have hP := witnessParams_isAdmissible hn
  refine (isRSDFOGNTrajectory_stochGNTraj hp hn hsp ω).to_isRSDFOTrajectory_of_always_poised
    (stochGNTraj_isPoisedInBall hp hn hsp ω) fun k hpoised ↦ ?_
  have hΔ : 0 < (stochGNTraj hsp ω k).Δ := gnPrefixXDelta_delta_pos hn hsp k (histPrefix k ω)
  have hJ : (stochGNTraj hsp ω k).jacobian id = (stochGNTraj hsp ω k).Q :=
    (gnSubspaceJacobian_eq_of_interp id _ _ _ hpoised.2.isUnit fun _ ↦ rfl).symm
  rw [RSDFOGNState.model_def, hJ]
  exact isQFullyLinear_gnReducedModel_id _ _ hΔ.le hP.κef_pos.le hP.κeg_nonneg

end ConstructiveTrajectory

/-! ### 4. Product-Space Measurability, Sketching Independence, and Main Witness -/

section ProbabilityAndMainWitness

private noncomputable abbrev hashingCodeMeasure (p n s : ℕ) : Measure (HashingCode p n s) :=
  Measure.pi fun _ : Fin n ↦
    uniformOn (Set.univ : Set (Fin (hashingSubsets p s).card × (Fin p → Bool)))
private noncomputable abbrev hashingSampleMeasure (p n s : ℕ) : Measure (ℕ → HashingCode p n s) :=
  Measure.infinitePi fun _ : ℕ ↦ hashingCodeMeasure p n s

private lemma isProbabilityMeasure_hashingCodeMeasure {p n s : ℕ} (hsp : s ≤ p) :
    IsProbabilityMeasure (hashingCodeMeasure p n s) := by
  let _ : Nonempty (Fin (hashingSubsets p s).card) := ⟨⟨0, card_hashingSubsets_pos hsp⟩⟩
  let _ : IsProbabilityMeasure
      (uniformOn (Set.univ : Set (Fin (hashingSubsets p s).card × (Fin p → Bool)))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  infer_instance
private lemma isProbabilityMeasure_hashingSampleMeasure {p n s : ℕ} (hsp : s ≤ p) :
    IsProbabilityMeasure (hashingSampleMeasure p n s) := by
  let _ := isProbabilityMeasure_hashingCodeMeasure (n := n) hsp; infer_instance
private lemma measurable_stochGNTraj_x {p n s : ℕ} [NeZero n] (hsp : s ≤ p) (k : ℕ) :
    Measurable fun ω : ℕ → HashingCode p n s ↦ (stochGNTraj hsp ω k).x :=
  (measurable_of_finite (fun h : Fin k → HashingCode p n s ↦ (gnPrefixXDelta hsp k h).1)).comp
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
private lemma measurable_stochGNTraj_Q {p n s : ℕ} [NeZero n] (hsp : s ≤ p) (k : ℕ) :
    Measurable fun ω : ℕ → HashingCode p n s ↦ (stochGNTraj hsp ω k).Q :=
  (measurable_of_finite (fun c : HashingCode p n s ↦ (hashingMatrixOf hsp c)ᵀ)).comp
    (measurable_pi_apply k)

private lemma map_histPrefix_prod_eval {p n s : ℕ} (hsp : s ≤ p) (k : ℕ) :
    (hashingSampleMeasure p n s).map (fun ω ↦ (histPrefix k ω, ω k)) =
      ((hashingSampleMeasure p n s).map (histPrefix k)).prod (hashingCodeMeasure p n s) := by
  let _ := isProbabilityMeasure_hashingCodeMeasure (n := n) hsp
  let S : Set ℕ := {j | j < k}; let T : Set ℕ := {k}
  have hST : Disjoint S T := Set.disjoint_left.mpr fun j hj hjk ↦ by
    simp only [S, T, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hj hjk; omega
  have hind : IndepFun (histPrefix k) (fun ω : ℕ → HashingCode p n s ↦ ω k)
      (hashingSampleMeasure p n s) :=
    (TauCeti.Probability.indepFun_domRestrict_infinitePi
      (fun _ : ℕ ↦ hashingCodeMeasure p n s) hST).comp
      (measurable_pi_iff.mpr fun i : Fin k ↦ measurable_pi_apply (⟨i.1, i.2⟩ : S))
      (measurable_pi_apply (⟨k, rfl⟩ : T))
  rw [hind.map_prod_eq_prod_map_map
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).aemeasurable
    (measurable_pi_apply k).aemeasurable]
  exact congrArg _ (Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ hashingCodeMeasure p n s) k)

private lemma measurableSet_wellAligned_matrix {p n : ℕ} (αQ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    MeasurableSet {S : Matrix (Fin p) (Fin n) ℝ |
      IsWellAligned αQ (lsObjective (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
        Sᵀ x} := by
  have hgrad : Continuous
      (gradient (lsObjective (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))) := by
    rw [show gradient (lsObjective (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) =
      id by funext y; exact gradient_lsObjective_id y]
    exact continuous_id
  exact measurableSet_isWellAligned hgrad
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply)
    measurable_const

private lemma sketch_achieved_on_prefixPreimage {p n s : ℕ} [NeZero n] (hsp : s ≤ p)
    {δ_S : ℝ} (hδ₁ : δ_S < 1)
    (halign : ∀ v : EuclideanSpace ℝ (Fin n),
      1 - δ_S ≤ (hashingMatrixMeasure p n s hsp).real
        {S | (witnessParams n).αQ * ‖v‖ ≤ ‖Sᵀ.transpose.toEuclideanLin v‖})
    (k : ℕ) (A : Set (Fin k → HashingCode p n s)) :
    let Pμ := hashingSampleMeasure p n s
    let H := histPrefix k ⁻¹' A
    (1 - δ_S) * Pμ.real H ≤ Pμ.real (H ∩ {ω | IsWellAligned (witnessParams n).αQ
      (lsObjective (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
      (stochGNTraj hsp ω k).Q (stochGNTraj hsp ω k).x}) := by
  let _ : Nonempty (Fin (hashingSubsets p s).card) := ⟨⟨0, card_hashingSubsets_pos hsp⟩⟩
  let _ := isProbabilityMeasure_hashingCodeMeasure (n := n) hsp
  let _ := isProbabilityMeasure_hashingSampleMeasure (n := n) hsp
  let _ := isProbabilityMeasure_hashingMatrixMeasure p n s hsp
  intro Pμ H
  let r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := id
  let μC := hashingCodeMeasure p n s; let ν := Pμ.map (histPrefix k)
  have hmeas_pre : Measurable (histPrefix k : (ℕ → HashingCode p n s) → _) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hmeas_pair := hmeas_pre.prodMk (measurable_pi_apply k)
  let xOf : (Fin k → HashingCode p n s) → EuclideanSpace ℝ (Fin n) :=
    fun h ↦ (gnPrefixXDelta hsp k h).1
  let E : Set ((Fin k → HashingCode p n s) × HashingCode p n s) :=
    {q | q.1 ∈ A ∧
      IsWellAligned (witnessParams n).αQ (lsObjective r) (hashingMatrixOf hsp q.2)ᵀ (xOf q.1)}
  have hpre_E : (fun ω ↦ (histPrefix k ω, ω k)) ⁻¹' E = H ∩ {ω | IsWellAligned
      (witnessParams n).αQ (lsObjective r) (stochGNTraj hsp ω k).Q (stochGNTraj hsp ω k).x} := rfl
  have hprod_eq : Pμ (H ∩ {ω | IsWellAligned (witnessParams n).αQ (lsObjective r)
        (stochGNTraj hsp ω k).Q (stochGNTraj hsp ω k).x}) = ∫⁻ h, μC (Prod.mk h ⁻¹' E) ∂ν := by
    rw [← hpre_E, ← Measure.map_apply hmeas_pair .of_discrete, map_histPrefix_prod_eval hsp k,
      Measure.prod_apply .of_discrete]
  have hslice (h : Fin k → HashingCode p n s) :
      A.indicator (fun _ ↦ ENNReal.ofReal (1 - δ_S)) h ≤ μC (Prod.mk h ⁻¹' E) := by
    by_cases hh : h ∈ A
    · simp only [Set.indicator_of_mem hh]
      have hsec : Prod.mk h ⁻¹' E = hashingMatrixOf hsp ⁻¹'
          {S | IsWellAligned (witnessParams n).αQ (lsObjective r) Sᵀ (xOf h)} := by
        ext c; simp [E, hh]
      have hmS := measurableSet_wellAligned_matrix (p := p) (witnessParams n).αQ (xOf h)
      have hmap_eq : μC (Prod.mk h ⁻¹' E) = hashingMatrixMeasure p n s hsp
          {S | IsWellAligned (witnessParams n).αQ (lsObjective r) Sᵀ (xOf h)} := by
        rw [hsec, hashingMatrixMeasure_def]
        exact (Measure.map_apply (measurable_of_finite _) hmS).symm
      rw [hmap_eq, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal (halign (gradient (lsObjective r) (xOf h)))
    · simp [Set.indicator_of_notMem hh]
  have hH_eq : ν A = Pμ H := Measure.map_apply hmeas_pre .of_discrete
  have hlin : ENNReal.ofReal (1 - δ_S) * Pμ H ≤ Pμ (H ∩ {ω | IsWellAligned (witnessParams n).αQ
      (lsObjective r) (stochGNTraj hsp ω k).Q (stochGNTraj hsp ω k).x}) := by
    rw [hprod_eq, ← hH_eq, ← setLIntegral_const, ← lintegral_indicator .of_discrete]
    exact lintegral_mono hslice
  have htoReal := ENNReal.toReal_mono (measure_ne_top _ _) hlin
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hδ₁.le),
    ← measureReal_def, ← measureReal_def] at htoReal

/-- **High-dimensional stochastic intended-domain witness (`1 ≤ p < n`)**: there exist hashing
parameters `1 ≤ s ≤ p`, ambient dimension `n = p + 1` (`1 ≤ p < n`), countable product probability
measure `Pμ` on `ℕ → Code`, admissible `RSDFOParams` `P`, failure tolerance
`0 < δ_S < 1 / (1 + 2 * C4Const P)`, poisedness constant `1 < Λ`, smooth residual `r = id`,
non-stationary initial point `x₀`, and a constructive stochastic `RSDFO-GN` trajectory `trajGN`
jointly satisfying all deterministic, geometric, measurability, and conditional sketching
assumptions of Sections 2.3, 2.4, and 3.2. -/
public theorem exists_joint_intended_domain_stochastic_witness :
    ∃ (s p n : ℕ),
      let Code := Fin n → Fin (hashingSubsets p s).card × (Fin p → Bool)
      let Pμ : Measure (ℕ → Code) :=
        Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin n ↦ uniformOn Set.univ
      ∃ (P : RSDFOParams) (δ_S Λ : ℝ) (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (x₀ : EuclideanSpace ℝ (Fin n)) (trajGN : (ℕ → Code) → ℕ → RSDFOGNState n p),
        1 ≤ s ∧ s ≤ p ∧ 1 ≤ p ∧ p < n ∧ 1 < Λ ∧ IsProbabilityMeasure Pμ ∧
        P.IsAdmissible ∧ P.βF ≤ c2Const P ∧ (P.γmin ^ 2)⁻¹ < P.γinc ∧
        0 < δ_S ∧ δ_S < 1 / (1 + 2 * C4Const P) ∧
        0 < lsObjective r x₀ ∧ gradient (lsObjective r) x₀ ≠ 0 ∧
        IsSmoothResidual r x₀ P.Δmax 0 ∧ LipschitzWith (Real.toNNReal 0) (fderiv ℝ r) ∧
        (∀ z ∈ extendedLevelSet (lsObjective r) x₀ P.Δmax, ‖r z‖ ≤ 3 ∧ ‖fderiv ℝ r z‖ ≤ 1) ∧
        gnKappaEf p Λ 0 √(n : ℝ) 3 P.Δmax ≤ P.κef ∧
        gnKappaEg p Λ 0 √(n : ℝ) 3 1 P.Δmax ≤ P.κeg ∧
        IsSmoothObjective (lsObjective r) x₀ P.Δmax 0 1 ∧
        (∀ ω, IsRSDFOGNTrajectory P r Λ x₀ (trajGN ω)) ∧
        (∀ ω, IsRSDFOTrajectory P (lsObjective r) x₀ (fun k ↦ (trajGN ω k).toRSDFOState r)) ∧
        (∀ ω k, ‖(trajGN ω k).Q‖ ≤ √(n : ℝ)) ∧
        (∀ ω k, IsPoisedInBall (trajGN ω k).Q (trajGN ω k).sHatNodes (trajGN ω k).Δ Λ) ∧
        (∀ k, Measurable fun ω ↦ (trajGN ω k).x) ∧ (∀ k, Measurable fun ω ↦ (trajGN ω k).Q) ∧
        (∀ k, MeasurableSet {ω | (trajGN ω k).checkModel = false}) ∧
        (∀ k, Measurable fun ω ↦ rsdfognStepEvals P r Λ (trajGN ω k)) ∧
        (∀ k : ℕ, ∀ (S : Set (Fin k → RSDFOGNState n p)),
          let H := (fun ω (i : Fin k) ↦ trajGN ω i) ⁻¹' S
          H ⊆ {ω | (trajGN ω k).checkModel = false} → (1 - δ_S) * Pμ.real H ≤ Pμ.real
            (H ∩ {ω | IsWellAligned P.αQ (lsObjective r) (trajGN ω k).Q (trajGN ω k).x})) ∧
        (∀ k : ℕ, ∀ (S : Set (Fin k → RSDFOState n p)),
          let H := (fun ω (i : Fin k) ↦ (trajGN ω i).toRSDFOState r) ⁻¹' S
          H ⊆ {ω | ((trajGN ω k).toRSDFOState r).checkModel = false} →
            (1 - δ_S) * Pμ.real H ≤ Pμ.real (H ∩ {ω | IsWellAligned P.αQ (lsObjective r)
              ((trajGN ω k).toRSDFOState r).Q ((trajGN ω k).toRSDFOState r).x})) := by
  have hδ := witnessDeltaS_bounds 0
  obtain ⟨s, p, hsp, hs1, _, _, hsketch_all⟩ := exists_hashingMatrixMeasure_sketch_achieved
    (α_Q := 1 / 2) (by norm_num) (by norm_num) hδ.1 hδ.2.2
  let n : ℕ := p + 1; have hp1 : 1 ≤ p := hs1.trans hsp; have hn1 : 1 ≤ n := by omega
  let _ : NeZero n := ⟨by omega⟩; let P := witnessParams n; let Λ : ℝ := 1 + (p : ℝ) * √(n : ℝ)
  have hΛ : 1 < Λ := by
    dsimp [Λ]; linarith [mul_pos (Nat.cast_pos.mpr hp1 : (0 : ℝ) < p)
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1))]
  obtain ⟨hδ_pos, hδ_lt_bound, hδ_lt_one⟩ := witnessDeltaS_bounds n
  obtain ⟨hf_pos, hg_ne, hs_res, hJ_lip, hbdd, hs_obj⟩ := smooth_properties_id n
  have hev_meas : ∀ j : ℕ, Measurable fun ω : ℕ → HashingCode p n s ↦
      rsdfognStepEvals P id Λ (stochGNTraj hsp ω j) := fun j ↦ by
    let g : (Fin j → HashingCode p n s) × HashingCode p n s → ℕ :=
      fun q ↦ rsdfognStepEvals P id Λ (gnStateOfXDelta hsp (gnPrefixXDelta hsp j q.1) q.2)
    change Measurable (g ∘ fun ω : ℕ → HashingCode p n s ↦ (histPrefix j ω, ω j))
    exact (measurable_of_finite g).comp
      ((measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).prodMk (measurable_pi_apply j))
  refine ⟨s, p, n, P, witnessDeltaS, Λ, id, witnessInit n, stochGNTraj hsp,
    hs1, hsp, hp1, Nat.lt_succ_self p, hΛ, isProbabilityMeasure_hashingSampleMeasure hsp,
    witnessParams_isAdmissible hn1, witnessParams_βF_le_c2Const n,
    witnessParams_γmin_sq_inv_lt_γinc n, hδ_pos, hδ_lt_bound, hf_pos, hg_ne, hs_res, hJ_lip, hbdd,
    by rw [gnKappaEf_def]; dsimp [P, witnessParams, witnessBaseParams]; norm_num,
    by rw [gnKappaEg_def]; dsimp [P, witnessParams, witnessBaseParams]; norm_num,
    hs_obj, isRSDFOGNTrajectory_stochGNTraj hp1 hn1 hsp,
    isRSDFOTrajectory_stochGNTraj hp1 hn1 hsp, stochGNTraj_opNorm_Q_le hsp,
    stochGNTraj_isPoisedInBall hp1 hn1 hsp, measurable_stochGNTraj_x hsp,
    measurable_stochGNTraj_Q hsp, fun k ↦ ?_, hev_meas, fun k S _ ↦
      sketch_achieved_on_prefixPreimage hsp hδ_lt_one (hsketch_all n).2.1 k
        (gnPrefixStates hsp k ⁻¹' S),
    fun k S _ ↦ sketch_achieved_on_prefixPreimage hsp hδ_lt_one (hsketch_all n).2.1 k
      ((fun h i ↦ (gnPrefixStates hsp k h i).toRSDFOState id) ⁻¹' S)⟩
  rw [show {ω : ℕ → HashingCode p n s | (stochGNTraj hsp ω k).checkModel = false} = Set.univ by
    ext ω; simp [stochGNTraj, gnStateOfXDelta]]
  exact MeasurableSet.univ

end ProbabilityAndMainWitness

end Papers.arxiv_2102_12016
