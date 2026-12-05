module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Musa Furkan Keskin, Henk Wymeersch, Visa
   Koivunen, "MIMO-OFDM Joint Radar-Communications: Is ICI Friend or Foe?", arXiv:2103.15694
   (v1), https://arxiv.org/abs/2103.15694. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_15694.ApesEstimation
public import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Angle-Cell and Delay-Doppler GLRT Detection and Normalized CFO Spectrum

Formalization of the Step 2 (angle-cell) and Step 3 (angle-CFO-cell) generalized likelihood ratio
tests (GLRTs) and normalized CFO spectrum in `arXiv:2103.15694v1`:

1. **Sec. IV-A (Eqs. (37)–(49))**: `angleCellObsVec`, `angleCellMeanVec`, `angleCellGlrtRatio`,
   `angleCellLogGlrt`, and closed-form Capon-minus-APES identity
   `angleCellLogGlrt_eq_capon_sub_apes`.
2. **Footnote 5 & Eq. (65)**: `rangeProjScm`, `spatialCovMatrix_eq_nullSpaceScm_add_rangeProjScm`,
   `nullSpaceScm_le_spatialCovMatrix`, `caponQuadMetric`, `normalizedCfoSpectrum`,
   `caponQuadMetric_le_apesCfoMetric` (via `Matrix.PosDef.inv_le_inv`),
   `0 ≤ normalizedCfoSpectrum ≤ 1`, `0 ≤ angleCellLogGlrt`, and threshold equivalence
   `normalizedCfoSpectrum_le_iff_angleCellLogGlrt_le`.
3. **Sec. IV-C & Alg. 3 (Eqs. (58)–(61), Footnote 6)**: `freqSlowTimeChannel`, `step3LogGlrt`,
   `step3LogGlrt_eq_sup_correlation`, `cfoResolution`, `dopplerResolution`,
   `step3DelayDopplerRecover`, and `step3DelayDopplerRecover_exact`.

## Source correspondence & errata

- `arXiv:2103.15694v1`, Sec. IV-A (`\label{eq_hypotest}`–`\label{eq_glrt_single}`, Footnote 5),
  Sec. IV-C (`\label{eq_omp_step3}`–`\label{eq_glrt_step3_2}`, Footnote 6), and Sec. V.
- Errata: none in the GLRT derivations, Loewner bounds, or Algorithm 3 identities formalized here.
-/

public section

namespace Papers.arxiv_2103_15694

open Matrix Complex Real
open scoped Matrix MatrixOrder ComplexOrder

/-! ### Sec. IV-A: Angle-Cell Composite Hypothesis Test and GLRT -/

/-- Stacked beamformed observation vector `y = [Ȳ_0 w*; ...; Ȳ_{M-1} w*]` (Eq. (38a)). -/
noncomputable def angleCellObsVec {N M N_R : ℕ}
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (w : Fin N_R → ℂ) : Fin M × Fin N → ℂ :=
  fun p ↦ (Ybar p.1).mulVec (star w) p.2

lemma angleCellObsVec_def {N M N_R : ℕ} (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ)
    (w : Fin N_R → ℂ) : angleCellObsVec Ybar w = fun p ↦ (Ybar p.1).mulVec (star w) p.2 := by rfl

@[simp]
lemma angleCellObsVec_apply {N M N_R : ℕ} (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ)
    (w : Fin N_R → ℂ) (p : Fin M × Fin N) :
    angleCellObsVec Ybar w p = (Ybar p.1).mulVec (star w) p.2 := by rfl

/-- Stacked beamformed target mean vector `[D(ν) X̄_m h_m a_R^T(θ̂) w*]` (Eq. (38b)). -/
noncomputable def angleCellMeanVec {N M L N_R : ℕ} (wavelength spacing f_c T θ_hat : ℝ)
    (Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ) (w : Fin N_R → ℂ)
    (H : Matrix (Fin L) (Fin M) ℂ) (ν : ℝ) : Fin M × Fin N → ℂ :=
  fun p ↦ (ulaSteering N_R wavelength spacing θ_hat ⬝ᵥ star w) *
    ((iciMatrix N f_c T ν * Xbar p.1).mulVec (fun ℓ : Fin L ↦ H ℓ p.1) p.2)

lemma angleCellMeanVec_def {N M L N_R : ℕ} (wavelength spacing f_c T θ_hat : ℝ)
    (Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ) (w : Fin N_R → ℂ)
    (H : Matrix (Fin L) (Fin M) ℂ) (ν : ℝ) :
    angleCellMeanVec wavelength spacing f_c T θ_hat Xbar w H ν = fun p ↦
      (ulaSteering N_R wavelength spacing θ_hat ⬝ᵥ star w) *
        ((iciMatrix N f_c T ν * Xbar p.1).mulVec (fun ℓ : Fin L ↦ H ℓ p.1) p.2) := by rfl

@[simp]
lemma angleCellMeanVec_apply {N M L N_R : ℕ} (wavelength spacing f_c T θ_hat : ℝ)
    (Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ) (w : Fin N_R → ℂ)
    (H : Matrix (Fin L) (Fin M) ℂ) (ν : ℝ) (p : Fin M × Fin N) :
    angleCellMeanVec wavelength spacing f_c T θ_hat Xbar w H ν p =
      (ulaSteering N_R wavelength spacing θ_hat ⬝ᵥ star w) *
        ((iciMatrix N f_c T ν * Xbar p.1).mulVec (fun ℓ : Fin L ↦ H ℓ p.1) p.2) := by rfl

/-- Single-target stacked observation decomposition `y = μ(w, H, ν) + z` (Eqs. (37)–(38)). -/
theorem angleCellObsVec_singleTarget_eq {N M L N_R : ℕ} (wavelength spacing f_c T θ_hat : ℝ)
    (Ybar Zbar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ)
    (w : Fin N_R → ℂ) (H : Matrix (Fin L) (Fin M) ℂ) (ν : ℝ)
    (hY : ∀ m : Fin M, Ybar m = unconjOuterProd
      ((iciMatrix N f_c T ν * Xbar m).mulVec (fun ℓ : Fin L ↦ H ℓ m))
      (ulaSteering N_R wavelength spacing θ_hat) + Zbar m) :
    angleCellObsVec Ybar w =
      angleCellMeanVec wavelength spacing f_c T θ_hat Xbar w H ν + angleCellObsVec Zbar w := by
  ext ⟨m, n⟩; simp only [angleCellObsVec_apply, angleCellMeanVec_apply, Pi.add_apply, hY m,
    Matrix.add_mulVec, unconjOuterProd_mulVec, Pi.smul_apply, smul_eq_mul]

/-- Under `w ∈ steeringConstraintSet`, `a_R^T(θ̂) w* = 1`, reducing `angleCellMeanVec`. -/
theorem angleCellMeanVec_eq_of_mem_steeringConstraintSet {N M L N_R : ℕ}
    (wavelength spacing f_c T θ_hat : ℝ) (Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ)
    {w : Fin N_R → ℂ} (hw : w ∈ steeringConstraintSet N_R wavelength spacing θ_hat)
    (H : Matrix (Fin L) (Fin M) ℂ) (ν : ℝ) :
    angleCellMeanVec wavelength spacing f_c T θ_hat Xbar w H ν =
      fun p ↦ (iciMatrix N f_c T ν * Xbar p.1).mulVec (fun ℓ : Fin L ↦ H ℓ p.1) p.2 := by
  have hdot : ulaSteering N_R wavelength spacing θ_hat ⬝ᵥ star w = 1 := by
    rw [dotProduct_comm]
    exact (mem_steeringConstraintSet_iff N_R wavelength spacing θ_hat w).mp hw
  ext p; rw [angleCellMeanVec_apply, hdot, one_mul]

/-- Squared Euclidean norm of `angleCellObsVec Ybar w` equals `(wᵀ R w*).re`. -/
theorem vecNormSq_angleCellObsVec {N M N_R : ℕ}
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (w : Fin N_R → ℂ) :
    vecNormSq (angleCellObsVec Ybar w) =
      RCLike.re (w ⬝ᵥ (spatialCovMatrix Ybar).mulVec (star w)) := by
  rw [vecNormSq_def, Fintype.sum_prod_type]
  have hterm : ∀ m : Fin M, (∑ ℓ : Fin N, ‖angleCellObsVec Ybar w (m, ℓ)‖ ^ 2) =
      RCLike.re (w ⬝ᵥ ((Ybar m)ᴴ * Ybar m).mulVec (star w)) := fun m ↦ by
    simp_rw [angleCellObsVec_apply]
    rw [← vecNormSq_def ((Ybar m).mulVec (star w)), vecNormSq_eq_re_dotProduct,
      Matrix.star_mulVec, star_star, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]; rfl
  simp_rw [hterm]; rw [← map_sum, ← dotProduct_sum, ← Matrix.sum_mulVec, ← spatialCovMatrix_def]

/-- For `w ∈ steeringConstraintSet`, `‖y - μ(w, H, ν)‖²` equals `apesObjective`. -/
theorem vecNormSq_angleCellObsVec_sub_angleCellMeanVec_of_mem {N M L N_R : ℕ}
    (wavelength spacing f_c T θ_hat : ℝ) (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ)
    (Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ) {w : Fin N_R → ℂ}
    (hw : w ∈ steeringConstraintSet N_R wavelength spacing θ_hat)
    (H : Matrix (Fin L) (Fin M) ℂ) (ν : ℝ) :
    vecNormSq (angleCellObsVec Ybar w -
        angleCellMeanVec wavelength spacing f_c T θ_hat Xbar w H ν) =
      apesObjective f_c T Ybar Xbar w H ν := by
  rw [angleCellMeanVec_eq_of_mem_steeringConstraintSet wavelength spacing f_c T θ_hat Xbar hw H ν,
    vecNormSq_def, Fintype.sum_prod_type, apesObjective_def]
  exact Finset.sum_congr rfl fun m _ ↦ by simp [vecNormSq_def]

/-- Angle-cell composite GLRT ratio `L(y)` over `w ∈ steeringConstraintSet`, `H`, and `ν ∈ S`. -/
noncomputable def angleCellGlrtRatio {N M L N_R : ℕ} (wavelength spacing f_c T θ_hat σ_bar : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ)
    (S : Set ℝ) : ℝ :=
  sSup ((fun p : (Fin N_R → ℂ) × Matrix (Fin L) (Fin M) ℂ × ℝ ↦
      Real.exp (-vecNormSq (angleCellObsVec Ybar p.1 -
        angleCellMeanVec wavelength spacing f_c T θ_hat Xbar p.1 p.2.1 p.2.2) / σ_bar ^ 2)) ''
      (steeringConstraintSet N_R wavelength spacing θ_hat ×ˢ Set.univ ×ˢ S)) /
  sSup ((fun w : Fin N_R → ℂ ↦ Real.exp (-vecNormSq (angleCellObsVec Ybar w) / σ_bar ^ 2)) ''
      steeringConstraintSet N_R wavelength spacing θ_hat)

lemma angleCellGlrtRatio_def {N M L N_R : ℕ} (wavelength spacing f_c T θ_hat σ_bar : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ)
    (S : Set ℝ) : angleCellGlrtRatio wavelength spacing f_c T θ_hat σ_bar Ybar Xbar S =
      sSup ((fun p : (Fin N_R → ℂ) × Matrix (Fin L) (Fin M) ℂ × ℝ ↦
          Real.exp (-vecNormSq (angleCellObsVec Ybar p.1 -
            angleCellMeanVec wavelength spacing f_c T θ_hat Xbar p.1 p.2.1 p.2.2) /
            σ_bar ^ 2)) ''
          (steeringConstraintSet N_R wavelength spacing θ_hat ×ˢ Set.univ ×ˢ S)) /
      sSup ((fun w : Fin N_R → ℂ ↦ Real.exp (-vecNormSq (angleCellObsVec Ybar w) / σ_bar ^ 2)) ''
          steeringConstraintSet N_R wavelength spacing θ_hat) := by rfl

/-- Angle-cell composite log-GLRT statistic `L^log(y) = log L(y)`. -/
noncomputable def angleCellLogGlrt {N M L N_R : ℕ} (wavelength spacing f_c T θ_hat σ_bar : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ)
    (S : Set ℝ) : ℝ :=
  Real.log (angleCellGlrtRatio wavelength spacing f_c T θ_hat σ_bar Ybar Xbar S)

lemma angleCellLogGlrt_def {N M L N_R : ℕ} (wavelength spacing f_c T θ_hat σ_bar : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ)
    (S : Set ℝ) : angleCellLogGlrt wavelength spacing f_c T θ_hat σ_bar Ybar Xbar S =
      Real.log (angleCellGlrtRatio wavelength spacing f_c T θ_hat σ_bar Ybar Xbar S) := by rfl

private lemma sSup_exp_neg_div_eq_exp_neg_sInf_div {α : Type*} {A : Set α} (hA : A.Nonempty)
    {f : α → ℝ} (hf : ∀ x ∈ A, 0 ≤ f x) {c : ℝ} (hc : 0 < c) :
    sSup ((fun x ↦ Real.exp (-f x / c)) '' A) = Real.exp (-sInf (f '' A) / c) := by
  let E := (fun x ↦ Real.exp (-f x / c)) '' A; obtain ⟨x₀, hx₀⟩ := hA
  have hf_bdd : BddBelow (f '' A) := ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact hf x hx⟩
  have h_ub : ∀ y ∈ E, y ≤ Real.exp (-sInf (f '' A) / c) := by
    rintro _ ⟨x, hx, rfl⟩
    exact Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg (csInf_le hf_bdd ⟨x, hx, rfl⟩)) hc.le)
  have hE_bdd : BddAbove E := ⟨Real.exp (-sInf (f '' A) / c), h_ub⟩
  have hs_pos : 0 < sSup E := lt_of_lt_of_le (Real.exp_pos _) (le_csSup hE_bdd ⟨x₀, hx₀, rfl⟩)
  refine le_antisymm (csSup_le ⟨_, x₀, hx₀, rfl⟩ h_ub) ?_
  have hlog_le : -sInf (f '' A) / c ≤ Real.log (sSup E) := by
    have hm : -c * Real.log (sSup E) ≤ sInf (f '' A) := by
      refine le_csInf ⟨_, x₀, hx₀, rfl⟩ ?_; rintro _ ⟨x, hx, rfl⟩
      have hlog := Real.log_le_log (Real.exp_pos _) (le_csSup hE_bdd ⟨x, hx, rfl⟩)
      rw [Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hc.le; rw [mul_div_cancel₀ _ hc.ne'] at hmul
      linarith
    exact (div_le_iff₀ hc).mpr (by linarith)
  exact (Real.exp_le_exp.mpr hlog_le).trans_eq (Real.exp_log hs_pos)

private lemma sSup_const_mul_exp {α ι : Type*} [Fintype ι] {A : Set α} (hA : A.Nonempty)
    (g : α → ι → ℂ) {σ c : ℝ} (hc : 0 < c) :
    sSup ((fun x ↦ c * Real.exp (-vecNormSq (g x) / σ ^ 2)) '' A) =
      c * sSup ((fun x ↦ Real.exp (-vecNormSq (g x) / σ ^ 2)) '' A) := by
  obtain ⟨x₀, hx₀⟩ := hA
  have hle1 : ∀ x : α, Real.exp (-vecNormSq (g x) / σ ^ 2) ≤ 1 := fun x ↦
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (vecNormSq_nonneg _)) (sq_nonneg _))
  have hB : BddAbove ((fun x ↦ Real.exp (-vecNormSq (g x) / σ ^ 2)) '' A) :=
    ⟨1, fun _ ⟨x, _, hx⟩ ↦ hx ▸ hle1 x⟩
  have hcB : BddAbove ((fun x ↦ c * Real.exp (-vecNormSq (g x) / σ ^ 2)) '' A) :=
    ⟨c, fun _ ⟨x, _, hy⟩ ↦ hy ▸ (mul_le_of_le_one_right hc.le (hle1 x))⟩
  refine le_antisymm (csSup_le ⟨_, x₀, hx₀, rfl⟩ ?_)
    ((le_div_iff₀' hc).mp (csSup_le ⟨_, x₀, hx₀, rfl⟩ ?_))
  · rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul_of_nonneg_left (le_csSup hB ⟨x, hx, rfl⟩) hc.le
  · rintro _ ⟨x, hx, rfl⟩; exact (le_div_iff₀' hc).mpr (le_csSup hcB ⟨x, hx, rfl⟩)

/-- Equivalence between `angleCellGlrtRatio` and the normalized circular complex Gaussian
probability density ratio `max p(y | H₁) / max p(y | H₀)` (Eqs. (39)–(41)). -/
theorem angleCellGlrtRatio_eq_complexGaussian_ratio {N M L N_R : ℕ} [NeZero N_R]
    (wavelength spacing f_c T θ_hat σ_bar : ℝ) (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ)
    (Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ) {S : Set ℝ} (hS : S.Nonempty) (hσ : 0 < σ_bar) :
    angleCellGlrtRatio wavelength spacing f_c T θ_hat σ_bar Ybar Xbar S =
      sSup ((fun p : (Fin N_R → ℂ) × Matrix (Fin L) (Fin M) ℂ × ℝ ↦
          ((Real.pi * σ_bar ^ 2) ^ (M * N))⁻¹ * Real.exp (-vecNormSq (angleCellObsVec Ybar p.1 -
            angleCellMeanVec wavelength spacing f_c T θ_hat Xbar p.1 p.2.1 p.2.2) /
            σ_bar ^ 2)) ''
          (steeringConstraintSet N_R wavelength spacing θ_hat ×ˢ Set.univ ×ˢ S)) /
      sSup ((fun w : Fin N_R → ℂ ↦ ((Real.pi * σ_bar ^ 2) ^ (M * N))⁻¹ *
          Real.exp (-vecNormSq (angleCellObsVec Ybar w) / σ_bar ^ 2)) ''
          steeringConstraintSet N_R wavelength spacing θ_hat) := by
  let W := steeringConstraintSet N_R wavelength spacing θ_hat
  obtain ⟨w₀, hw₀⟩ := steeringConstraintSet_nonempty N_R wavelength spacing θ_hat
  obtain ⟨ν₀, hν₀⟩ := hS
  have hA : (W ×ˢ (Set.univ : Set (Matrix (Fin L) (Fin M) ℂ)) ×ˢ S).Nonempty :=
    ⟨(w₀, 0, ν₀), hw₀, Set.mem_univ _, hν₀⟩
  have hc : 0 < ((Real.pi * σ_bar ^ 2) ^ (M * N))⁻¹ :=
    inv_pos.mpr (pow_pos (mul_pos Real.pi_pos (sq_pos_of_pos hσ)) _)
  rw [sSup_const_mul_exp hA (fun p ↦ angleCellObsVec Ybar p.1 -
      angleCellMeanVec wavelength spacing f_c T θ_hat Xbar p.1 p.2.1 p.2.2) hc,
    sSup_const_mul_exp ⟨w₀, hw₀⟩ (fun w ↦ angleCellObsVec Ybar w) hc,
    mul_div_mul_left _ _ hc.ne', angleCellGlrtRatio_def]

/-- Exponential-infimum form of the angle-cell GLRT ratio (Eq. (41)). -/
theorem angleCellGlrtRatio_eq_exp_sub_sInf {N M L N_R : ℕ} [NeZero N_R]
    (wavelength spacing f_c T θ_hat σ_bar : ℝ) (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ)
    (Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ) {S : Set ℝ} (hS : S.Nonempty) (hσ : 0 < σ_bar) :
    angleCellGlrtRatio wavelength spacing f_c T θ_hat σ_bar Ybar Xbar S =
      Real.exp (-sInf ((fun p : (Fin N_R → ℂ) × Matrix (Fin L) (Fin M) ℂ × ℝ ↦
          apesObjective f_c T Ybar Xbar p.1 p.2.1 p.2.2) ''
          (steeringConstraintSet N_R wavelength spacing θ_hat ×ˢ Set.univ ×ˢ S)) / σ_bar ^ 2) /
      Real.exp (-sInf ((fun w : Fin N_R → ℂ ↦ vecNormSq (angleCellObsVec Ybar w)) ''
          steeringConstraintSet N_R wavelength spacing θ_hat) / σ_bar ^ 2) := by
  let W := steeringConstraintSet N_R wavelength spacing θ_hat
  obtain ⟨w₀, hw₀⟩ := steeringConstraintSet_nonempty N_R wavelength spacing θ_hat
  obtain ⟨ν₀, hν₀⟩ := hS
  have hA : (W ×ˢ (Set.univ : Set (Matrix (Fin L) (Fin M) ℂ)) ×ˢ S).Nonempty :=
    ⟨(w₀, 0, ν₀), hw₀, Set.mem_univ _, hν₀⟩
  have hσ2 : 0 < σ_bar ^ 2 := sq_pos_of_pos hσ
  have himg : (fun p : (Fin N_R → ℂ) × Matrix (Fin L) (Fin M) ℂ × ℝ ↦
        vecNormSq (angleCellObsVec Ybar p.1 -
          angleCellMeanVec wavelength spacing f_c T θ_hat Xbar p.1 p.2.1 p.2.2)) ''
        (W ×ˢ Set.univ ×ˢ S) = (fun p : (Fin N_R → ℂ) × Matrix (Fin L) (Fin M) ℂ × ℝ ↦
        apesObjective f_c T Ybar Xbar p.1 p.2.1 p.2.2) '' (W ×ˢ Set.univ ×ˢ S) := by
    ext r; constructor <;> rintro ⟨p, hp, rfl⟩ <;> refine ⟨p, hp, ?_⟩ <;> dsimp only
    · exact (vecNormSq_angleCellObsVec_sub_angleCellMeanVec_of_mem
        wavelength spacing f_c T θ_hat Ybar Xbar hp.1 p.2.1 p.2.2).symm
    · exact vecNormSq_angleCellObsVec_sub_angleCellMeanVec_of_mem
        wavelength spacing f_c T θ_hat Ybar Xbar hp.1 p.2.1 p.2.2
  rw [angleCellGlrtRatio_def,
    sSup_exp_neg_div_eq_exp_neg_sInf_div hA (fun _ _ ↦ vecNormSq_nonneg _) hσ2,
    sSup_exp_neg_div_eq_exp_neg_sInf_div ⟨w₀, hw₀⟩ (fun _ _ ↦ vecNormSq_nonneg _) hσ2, himg]

/-- Infimum-difference form of the angle-cell log-GLRT statistic (Eq. (42)). -/
theorem angleCellLogGlrt_eq_sInf_sub {N M L N_R : ℕ} [NeZero N_R]
    (wavelength spacing f_c T θ_hat σ_bar : ℝ) (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ)
    (Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ) {S : Set ℝ} (hS : S.Nonempty) (hσ : 0 < σ_bar) :
    angleCellLogGlrt wavelength spacing f_c T θ_hat σ_bar Ybar Xbar S =
      (1 / σ_bar ^ 2) * sInf ((fun w : Fin N_R → ℂ ↦ vecNormSq (angleCellObsVec Ybar w)) ''
          steeringConstraintSet N_R wavelength spacing θ_hat) -
      (1 / σ_bar ^ 2) * sInf ((fun p : (Fin N_R → ℂ) × Matrix (Fin L) (Fin M) ℂ × ℝ ↦
          apesObjective f_c T Ybar Xbar p.1 p.2.1 p.2.2) ''
          (steeringConstraintSet N_R wavelength spacing θ_hat ×ˢ Set.univ ×ˢ S)) := by
  rw [angleCellLogGlrt_def,
    angleCellGlrtRatio_eq_exp_sub_sInf wavelength spacing f_c T θ_hat σ_bar Ybar Xbar hS hσ,
    Real.log_div (Real.exp_ne_zero _) (Real.exp_ne_zero _), Real.log_exp, Real.log_exp]; ring

/-- Closed-form angle-cell log-GLRT statistic (Eq. (49)) expressed via Capon and APES metrics. -/
theorem angleCellLogGlrt_eq_capon_sub_apes {N M L N_R : ℕ} [NeZero N_R]
    (wavelength spacing f_c T θ_hat σ_bar : ℝ) (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ)
    {Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ} (hR : (spatialCovMatrix Ybar).PosDef)
    (hX : ∀ m : Fin M, IsUnit ((Xbar m)ᴴ * Xbar m))
    {S : Set ℝ} (hQ : ∀ ν ∈ S, (nullSpaceScm f_c T Ybar Xbar ν).PosDef)
    (hσ : 0 < σ_bar) {M_cfo : ℝ} (hMax : IsGreatest
      ((apesCfoMetric f_c T Ybar Xbar wavelength spacing θ_hat) '' S) M_cfo) :
    angleCellLogGlrt wavelength spacing f_c T θ_hat σ_bar Ybar Xbar S =
      (1 / σ_bar ^ 2) * (RCLike.re (star (ulaSteering N_R wavelength spacing θ_hat) ⬝ᵥ
        ((spatialCovMatrix Ybar)ᵀ)⁻¹.mulVec (ulaSteering N_R wavelength spacing θ_hat)))⁻¹ -
      (1 / σ_bar ^ 2) * M_cfo⁻¹ := by
  obtain ⟨ν₀, hν₀, hM_eq⟩ := hMax.1
  have hmax_le : ∀ ν ∈ S, apesCfoMetric f_c T Ybar Xbar wavelength spacing θ_hat ν ≤
      apesCfoMetric f_c T Ybar Xbar wavelength spacing θ_hat ν₀ := fun ν hν ↦
    hM_eq.symm ▸ hMax.2 ⟨ν, hν, rfl⟩
  let W := steeringConstraintSet N_R wavelength spacing θ_hat
  let a := ulaSteering N_R wavelength spacing θ_hat
  have h0_img : (fun w : Fin N_R → ℂ ↦ vecNormSq (angleCellObsVec Ybar w)) '' W =
      (fun w : Fin N_R → ℂ ↦ RCLike.re (w ⬝ᵥ (spatialCovMatrix Ybar).mulVec (star w))) '' W := by
    ext r; constructor <;> rintro ⟨w, hw, rfl⟩ <;> refine ⟨w, hw, ?_⟩ <;> dsimp only
    · exact (vecNormSq_angleCellObsVec Ybar w).symm
    · exact vecNormSq_angleCellObsVec Ybar w
  have h0_least : IsLeast ((fun w : Fin N_R → ℂ ↦ vecNormSq (angleCellObsVec Ybar w)) '' W)
      (RCLike.re (star a ⬝ᵥ ((spatialCovMatrix Ybar)ᵀ)⁻¹.mulVec a))⁻¹ := by
    rw [h0_img]; exact isLeast_caponQuadForm_steeringConstraintSet hR wavelength spacing θ_hat
  have h0_sInf : sInf ((fun w : Fin N_R → ℂ ↦ vecNormSq (angleCellObsVec Ybar w)) '' W) =
      (RCLike.re (star a ⬝ᵥ ((spatialCovMatrix Ybar)ᵀ)⁻¹.mulVec a))⁻¹ :=
    le_antisymm (csInf_le h0_least.bddBelow h0_least.1) (le_csInf h0_least.nonempty h0_least.2)
  let w₀ := caponBeamformer (nullSpaceScm f_c T Ybar Xbar ν₀) a
  let H₀ := apesClosedFormChannel f_c T Ybar Xbar wavelength spacing θ_hat ν₀
  have h1_val : apesObjective f_c T Ybar Xbar w₀ H₀ ν₀ = M_cfo⁻¹ := by
    rw [← hM_eq]; exact apesObjective_capon_eq_inv_apesCfoMetric f_c T Ybar hX wavelength
      spacing θ_hat ν₀ (hQ ν₀ hν₀)
  have h1_least : IsLeast ((fun p : (Fin N_R → ℂ) × Matrix (Fin L) (Fin M) ℂ × ℝ ↦
        apesObjective f_c T Ybar Xbar p.1 p.2.1 p.2.2) '' (W ×ˢ Set.univ ×ˢ S)) M_cfo⁻¹ := by
    refine ⟨⟨⟨w₀, H₀, ν₀⟩, ⟨caponBeamformer_mem_steeringConstraintSet (hQ ν₀ hν₀)
      wavelength spacing θ_hat, trivial, hν₀⟩, h1_val⟩, ?_⟩
    rintro _ ⟨⟨w, H, ν⟩, ⟨hw, _, hν⟩, rfl⟩; rw [← h1_val]
    exact (apesObjective_min_iff_apesCfoMetric_max f_c T Ybar hX wavelength spacing θ_hat
      hQ hν₀).mp hmax_le ν hν w hw H
  have h1_sInf : sInf ((fun p : (Fin N_R → ℂ) × Matrix (Fin L) (Fin M) ℂ × ℝ ↦
      apesObjective f_c T Ybar Xbar p.1 p.2.1 p.2.2) '' (W ×ˢ Set.univ ×ˢ S)) = M_cfo⁻¹ :=
    le_antisymm (csInf_le h1_least.bddBelow h1_least.1) (le_csInf h1_least.nonempty h1_least.2)
  rw [angleCellLogGlrt_eq_sInf_sub wavelength spacing f_c T θ_hat σ_bar Ybar Xbar ⟨ν₀, hν₀⟩ hσ,
    h0_sInf, h1_sInf]

/-! ### Footnote 5 and Eq. (65): Loewner Order Dominance and Normalized CFO Spectrum -/

/-- Pilot range-space sample covariance matrix `∑_m Ȳ_mᴴ D(ν) Π_{X̄_m} D(ν)ᴴ Ȳ_m`. -/
noncomputable def rangeProjScm {N M L N_R : ℕ} (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ)
    (ν : ℝ) : Matrix (Fin N_R) (Fin N_R) ℂ :=
  ∑ m : Fin M, (Ybar m)ᴴ * iciMatrix N f_c T ν * rangeProjector (Xbar m) *
    (iciMatrix N f_c T ν)ᴴ * Ybar m

lemma rangeProjScm_def {N M L N_R : ℕ} (f_c T : ℝ) (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ)
    (Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ) (ν : ℝ) : rangeProjScm f_c T Ybar Xbar ν =
      ∑ m : Fin M, (Ybar m)ᴴ * iciMatrix N f_c T ν * rangeProjector (Xbar m) *
        (iciMatrix N f_c T ν)ᴴ * Ybar m := by rfl

/-- Orthogonal decomposition `R = Q(ν) + rangeProjScm f_c T Ybar Xbar ν`. -/
theorem spatialCovMatrix_eq_nullSpaceScm_add_rangeProjScm {N M L N_R : ℕ} (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ)
    (ν : ℝ) :
    spatialCovMatrix Ybar = nullSpaceScm f_c T Ybar Xbar ν + rangeProjScm f_c T Ybar Xbar ν := by
  rw [spatialCovMatrix_def, nullSpaceScm_def, rangeProjScm_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hsum : nullProjector (Xbar m) + rangeProjector (Xbar m) = 1 := by
    rw [add_comm, rangeProjector_add_nullProjector]
  calc (Ybar m)ᴴ * Ybar m
      = (Ybar m)ᴴ * (iciMatrix N f_c T ν * (iciMatrix N f_c T ν)ᴴ) * Ybar m := by
          rw [iciMatrix_mul_conjTranspose_self, Matrix.mul_one]
    _ = (Ybar m)ᴴ * iciMatrix N f_c T ν * (1 : Matrix (Fin N) (Fin N) ℂ) *
          (iciMatrix N f_c T ν)ᴴ * Ybar m := by simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = (Ybar m)ᴴ * iciMatrix N f_c T ν * (nullProjector (Xbar m) + rangeProjector (Xbar m)) *
          (iciMatrix N f_c T ν)ᴴ * Ybar m := by rw [hsum]
    _ = _ := by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

/-- Positive semidefiniteness of `rangeProjScm` when every pilot Gram matrix is invertible. -/
theorem posSemidef_rangeProjScm {N M L N_R : ℕ} (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) {Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ}
    (hX : ∀ m : Fin M, IsUnit ((Xbar m)ᴴ * Xbar m)) (ν : ℝ) :
    (rangeProjScm f_c T Ybar Xbar ν).PosSemidef := by
  rw [rangeProjScm_def]
  refine Matrix.posSemidef_sum Finset.univ fun m _ ↦ ?_
  rw [show (Ybar m)ᴴ * iciMatrix N f_c T ν * rangeProjector (Xbar m) *
        (iciMatrix N f_c T ν)ᴴ * Ybar m =
      (rangeProjector (Xbar m) * (iciMatrix N f_c T ν)ᴴ * Ybar m)ᴴ *
        (rangeProjector (Xbar m) * (iciMatrix N f_c T ν)ᴴ * Ybar m) by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (isHermitian_rangeProjector (Xbar m)).eq]
    calc (Ybar m)ᴴ * iciMatrix N f_c T ν * rangeProjector (Xbar m) *
          (iciMatrix N f_c T ν)ᴴ * Ybar m
        = (Ybar m)ᴴ * iciMatrix N f_c T ν *
            (rangeProjector (Xbar m) * rangeProjector (Xbar m)) *
            (iciMatrix N f_c T ν)ᴴ * Ybar m := by rw [rangeProjector_mul_self (hX m)]
      _ = _ := by simp only [Matrix.mul_assoc]]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Loewner order dominance `Q(ν) ≤ R` (Footnote 5). -/
theorem nullSpaceScm_le_spatialCovMatrix {N M L N_R : ℕ} (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) {Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ}
    (hX : ∀ m : Fin M, IsUnit ((Xbar m)ᴴ * Xbar m)) (ν : ℝ) :
    nullSpaceScm f_c T Ybar Xbar ν ≤ spatialCovMatrix Ybar := by
  rw [Matrix.le_iff, spatialCovMatrix_eq_nullSpaceScm_add_rangeProjScm f_c T Ybar Xbar ν,
    add_sub_cancel_left]
  exact posSemidef_rangeProjScm f_c T Ybar hX ν

/-- Positive definiteness of `spatialCovMatrix Ybar` inherited from `Q(ν).PosDef`. -/
theorem posDef_spatialCovMatrix_of_posDef_nullSpaceScm {N M L N_R : ℕ} (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) {Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ}
    (hX : ∀ m : Fin M, IsUnit ((Xbar m)ᴴ * Xbar m)) {ν : ℝ}
    (hQ : (nullSpaceScm f_c T Ybar Xbar ν).PosDef) : (spatialCovMatrix Ybar).PosDef := by
  rw [spatialCovMatrix_eq_nullSpaceScm_add_rangeProjScm f_c T Ybar Xbar ν]
  exact hQ.add_posSemidef (posSemidef_rangeProjScm f_c T Ybar hX ν)

/-- Capon quadratic metric `(aᴴ (R*)⁻¹ a).re = (aᴴ (Rᵀ)⁻¹ a).re`. -/
noncomputable def caponQuadMetric {N_R : ℕ} (R : Matrix (Fin N_R) (Fin N_R) ℂ)
    (a : Fin N_R → ℂ) : ℝ := RCLike.re (star a ⬝ᵥ (Rᵀ)⁻¹.mulVec a)

lemma caponQuadMetric_def {N_R : ℕ} (R : Matrix (Fin N_R) (Fin N_R) ℂ) (a : Fin N_R → ℂ) :
    caponQuadMetric R a = RCLike.re (star a ⬝ᵥ (Rᵀ)⁻¹.mulVec a) := by rfl

/-- Strict positivity of `caponQuadMetric R a` when `R` is positive definite and `a ≠ 0`. -/
theorem caponQuadMetric_pos {N_R : ℕ} {R : Matrix (Fin N_R) (Fin N_R) ℂ} (hR : R.PosDef)
    {a : Fin N_R → ℂ} (ha : a ≠ 0) : 0 < caponQuadMetric R a :=
  hR.transpose.inv.re_dotProduct_pos ha

/-- Normalized angle-cell CFO spectrum (Eq. (65)). -/
noncomputable def normalizedCfoSpectrum {N M L N_R : ℕ} (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ)
    (wavelength spacing θ ν : ℝ) : ℝ :=
  1 - caponQuadMetric (spatialCovMatrix Ybar) (ulaSteering N_R wavelength spacing θ) /
    apesCfoMetric f_c T Ybar Xbar wavelength spacing θ ν

lemma normalizedCfoSpectrum_def {N M L N_R : ℕ} (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ)
    (wavelength spacing θ ν : ℝ) :
    normalizedCfoSpectrum f_c T Ybar Xbar wavelength spacing θ ν =
      1 - caponQuadMetric (spatialCovMatrix Ybar) (ulaSteering N_R wavelength spacing θ) /
        apesCfoMetric f_c T Ybar Xbar wavelength spacing θ ν := by rfl

/-- Capon-vs-APES quadratic dominance `0 < caponQuadMetric R a ≤ apesCfoMetric ... ν`, proved
from `Q(ν) ≤ R` via `Matrix.PosDef.inv_le_inv`. -/
theorem caponQuadMetric_le_apesCfoMetric {N M L N_R : ℕ} [NeZero N_R] (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) {Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ}
    (hX : ∀ m : Fin M, IsUnit ((Xbar m)ᴴ * Xbar m)) (wavelength spacing θ : ℝ) {ν : ℝ}
    (hQ : (nullSpaceScm f_c T Ybar Xbar ν).PosDef) :
    0 < caponQuadMetric (spatialCovMatrix Ybar) (ulaSteering N_R wavelength spacing θ) ∧
      caponQuadMetric (spatialCovMatrix Ybar) (ulaSteering N_R wavelength spacing θ) ≤
        apesCfoMetric f_c T Ybar Xbar wavelength spacing θ ν := by
  have hR := posDef_spatialCovMatrix_of_posDef_nullSpaceScm f_c T Ybar hX hQ
  have hpos := caponQuadMetric_pos hR (ulaSteering_ne_zero N_R wavelength spacing θ)
  have hle_t : (nullSpaceScm f_c T Ybar Xbar ν)ᵀ ≤ (spatialCovMatrix Ybar)ᵀ := by
    rw [Matrix.le_iff, ← Matrix.transpose_sub]
    exact (Matrix.le_iff.mp (nullSpaceScm_le_spatialCovMatrix f_c T Ybar hX ν)).transpose
  have hinv : ((spatialCovMatrix Ybar)ᵀ)⁻¹ ≤ ((nullSpaceScm f_c T Ybar Xbar ν)ᵀ)⁻¹ :=
    hQ.transpose.inv_le_inv hle_t
  have hdiff :=
    (Matrix.le_iff.mp hinv).re_dotProduct_nonneg (ulaSteering N_R wavelength spacing θ)
  rw [Matrix.sub_mulVec, dotProduct_sub, map_sub] at hdiff
  rw [caponQuadMetric_def, apesCfoMetric_def]
  exact ⟨hpos, sub_nonneg.mp hdiff⟩

/-- Lower bound `0 ≤ normalizedCfoSpectrum` (Eq. (65)). -/
theorem normalizedCfoSpectrum_nonneg {N M L N_R : ℕ} [NeZero N_R] (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) {Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ}
    (hX : ∀ m : Fin M, IsUnit ((Xbar m)ᴴ * Xbar m)) (wavelength spacing θ : ℝ) {ν : ℝ}
    (hQ : (nullSpaceScm f_c T Ybar Xbar ν).PosDef) :
    0 ≤ normalizedCfoSpectrum f_c T Ybar Xbar wavelength spacing θ ν := by
  rw [normalizedCfoSpectrum_def]
  exact sub_nonneg.mpr ((div_le_one
    (apesCfoMetric_pos f_c T Ybar Xbar wavelength spacing θ ν hQ)).mpr
    (caponQuadMetric_le_apesCfoMetric f_c T Ybar hX wavelength spacing θ hQ).2)

/-- Upper bound `normalizedCfoSpectrum ≤ 1` (Eq. (65)). -/
theorem normalizedCfoSpectrum_le_one {N M L N_R : ℕ} [NeZero N_R] (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) {Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ}
    (hX : ∀ m : Fin M, IsUnit ((Xbar m)ᴴ * Xbar m)) (wavelength spacing θ : ℝ) {ν : ℝ}
    (hQ : (nullSpaceScm f_c T Ybar Xbar ν).PosDef) :
    normalizedCfoSpectrum f_c T Ybar Xbar wavelength spacing θ ν ≤ 1 := by
  rw [normalizedCfoSpectrum_def]
  exact sub_le_self _ (div_nonneg
    (caponQuadMetric_le_apesCfoMetric f_c T Ybar hX wavelength spacing θ hQ).1.le
    (apesCfoMetric_pos f_c T Ybar Xbar wavelength spacing θ ν hQ).le)

/-- Nonnegativity of the angle-cell log-GLRT statistic. -/
theorem angleCellLogGlrt_nonneg {N M L N_R : ℕ} [NeZero N_R]
    (wavelength spacing f_c T θ_hat σ_bar : ℝ) (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ)
    {Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ} (hX : ∀ m : Fin M, IsUnit ((Xbar m)ᴴ * Xbar m))
    {S : Set ℝ} (hQ : ∀ ν ∈ S, (nullSpaceScm f_c T Ybar Xbar ν).PosDef) (hσ : 0 < σ_bar)
    {M_cfo : ℝ} (hMax : IsGreatest
      ((apesCfoMetric f_c T Ybar Xbar wavelength spacing θ_hat) '' S) M_cfo) :
    0 ≤ angleCellLogGlrt wavelength spacing f_c T θ_hat σ_bar Ybar Xbar S := by
  obtain ⟨ν₀, hν₀, hM_eq⟩ := hMax.1
  have hR := posDef_spatialCovMatrix_of_posDef_nullSpaceScm f_c T Ybar hX (hQ ν₀ hν₀)
  rw [angleCellLogGlrt_eq_capon_sub_apes wavelength spacing f_c T θ_hat σ_bar Ybar hR hX hQ hσ
    hMax]
  have hdom := caponQuadMetric_le_apesCfoMetric f_c T Ybar hX wavelength spacing θ_hat (hQ ν₀ hν₀)
  rw [caponQuadMetric_def, hM_eq] at hdom
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (inv_anti₀ hdom.1 hdom.2) (by positivity))

/-- Factorization relating `angleCellLogGlrt` to the peak `normalizedCfoSpectrum`. -/
theorem angleCellLogGlrt_eq_normalizedCfoSpectrum_mul {N M L N_R : ℕ} [NeZero N_R]
    (wavelength spacing f_c T θ_hat σ_bar : ℝ) (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ)
    {Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ} (hX : ∀ m : Fin M, IsUnit ((Xbar m)ᴴ * Xbar m))
    {S : Set ℝ} (hQ : ∀ ν ∈ S, (nullSpaceScm f_c T Ybar Xbar ν).PosDef) (hσ : 0 < σ_bar)
    {ν₀ : ℝ} (hν₀ : ν₀ ∈ S) (hmax : ∀ ν ∈ S,
      apesCfoMetric f_c T Ybar Xbar wavelength spacing θ_hat ν ≤
        apesCfoMetric f_c T Ybar Xbar wavelength spacing θ_hat ν₀) :
    angleCellLogGlrt wavelength spacing f_c T θ_hat σ_bar Ybar Xbar S =
      normalizedCfoSpectrum f_c T Ybar Xbar wavelength spacing θ_hat ν₀ /
        (σ_bar ^ 2 * caponQuadMetric (spatialCovMatrix Ybar)
          (ulaSteering N_R wavelength spacing θ_hat)) := by
  have hR := posDef_spatialCovMatrix_of_posDef_nullSpaceScm f_c T Ybar hX (hQ ν₀ hν₀)
  have hMax : IsGreatest ((apesCfoMetric f_c T Ybar Xbar wavelength spacing θ_hat) '' S)
      (apesCfoMetric f_c T Ybar Xbar wavelength spacing θ_hat ν₀) :=
    ⟨⟨ν₀, hν₀, rfl⟩, by rintro _ ⟨ν, hν, rfl⟩; exact hmax ν hν⟩
  rw [angleCellLogGlrt_eq_capon_sub_apes wavelength spacing f_c T θ_hat σ_bar Ybar hR hX hQ
    hσ hMax, normalizedCfoSpectrum_def, caponQuadMetric_def]
  have hc_pos := caponQuadMetric_pos hR (ulaSteering_ne_zero N_R wavelength spacing θ_hat)
  rw [caponQuadMetric_def] at hc_pos
  have hq_pos := apesCfoMetric_pos f_c T Ybar Xbar wavelength spacing θ_hat ν₀ (hQ ν₀ hν₀)
  field_simp [hσ.ne', hc_pos.ne', hq_pos.ne']

/-- Exact detection-threshold equivalence between `normalizedCfoSpectrum` at a maximizing CFO
and `angleCellLogGlrt`. -/
theorem normalizedCfoSpectrum_le_iff_angleCellLogGlrt_le {N M L N_R : ℕ} [NeZero N_R]
    (wavelength spacing f_c T θ_hat σ_bar : ℝ) (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ)
    {Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ} (hX : ∀ m : Fin M, IsUnit ((Xbar m)ᴴ * Xbar m))
    {S : Set ℝ} (hQ : ∀ ν ∈ S, (nullSpaceScm f_c T Ybar Xbar ν).PosDef) (hσ : 0 < σ_bar)
    {ν₀ : ℝ} (hν₀ : ν₀ ∈ S) (hmax : ∀ ν ∈ S,
      apesCfoMetric f_c T Ybar Xbar wavelength spacing θ_hat ν ≤
        apesCfoMetric f_c T Ybar Xbar wavelength spacing θ_hat ν₀) (η : ℝ) :
    normalizedCfoSpectrum f_c T Ybar Xbar wavelength spacing θ_hat ν₀ ≤ η ↔
      angleCellLogGlrt wavelength spacing f_c T θ_hat σ_bar Ybar Xbar S ≤
        η / (σ_bar ^ 2 * caponQuadMetric (spatialCovMatrix Ybar)
          (ulaSteering N_R wavelength spacing θ_hat)) := by
  have hR := posDef_spatialCovMatrix_of_posDef_nullSpaceScm f_c T Ybar hX (hQ ν₀ hν₀)
  have hden_pos : 0 < σ_bar ^ 2 * caponQuadMetric (spatialCovMatrix Ybar)
      (ulaSteering N_R wavelength spacing θ_hat) := mul_pos (sq_pos_of_pos hσ)
    (caponQuadMetric_pos hR (ulaSteering_ne_zero N_R wavelength spacing θ_hat))
  rw [angleCellLogGlrt_eq_normalizedCfoSpectrum_mul wavelength spacing f_c T θ_hat σ_bar Ybar
    hX hQ hσ hν₀ hmax, div_le_div_iff_of_pos_right hden_pos]

/-- Global spectrum threshold equivalence over `ν ∈ S`. -/
theorem forall_normalizedCfoSpectrum_le_iff_angleCellLogGlrt_le {N M L N_R : ℕ} [NeZero N_R]
    (wavelength spacing f_c T θ_hat σ_bar : ℝ) (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ)
    {Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ} (hX : ∀ m : Fin M, IsUnit ((Xbar m)ᴴ * Xbar m))
    {S : Set ℝ} (hQ : ∀ ν ∈ S, (nullSpaceScm f_c T Ybar Xbar ν).PosDef) (hσ : 0 < σ_bar)
    {M_cfo : ℝ} (hMax : IsGreatest
      ((apesCfoMetric f_c T Ybar Xbar wavelength spacing θ_hat) '' S) M_cfo) (η : ℝ) :
    (∀ ν ∈ S, normalizedCfoSpectrum f_c T Ybar Xbar wavelength spacing θ_hat ν ≤ η) ↔
      angleCellLogGlrt wavelength spacing f_c T θ_hat σ_bar Ybar Xbar S ≤
        η / (σ_bar ^ 2 * caponQuadMetric (spatialCovMatrix Ybar)
          (ulaSteering N_R wavelength spacing θ_hat)) := by
  obtain ⟨ν₀, hν₀, hM_eq⟩ := hMax.1
  have hmax : ∀ ν ∈ S, apesCfoMetric f_c T Ybar Xbar wavelength spacing θ_hat ν ≤
      apesCfoMetric f_c T Ybar Xbar wavelength spacing θ_hat ν₀ := fun ν hν ↦
    hM_eq.symm ▸ hMax.2 ⟨ν, hν, rfl⟩
  rw [← normalizedCfoSpectrum_le_iff_angleCellLogGlrt_le wavelength spacing f_c T θ_hat σ_bar Ybar
    hX hQ hσ hν₀ hmax η]
  refine ⟨fun h ↦ h ν₀ hν₀, fun h ν hν ↦ le_trans ?_ h⟩
  rw [normalizedCfoSpectrum_def, normalizedCfoSpectrum_def]
  have hc_pos := (caponQuadMetric_le_apesCfoMetric f_c T Ybar hX wavelength spacing θ_hat
    (hQ ν₀ hν₀)).1
  have hq_pos := apesCfoMetric_pos f_c T Ybar Xbar wavelength spacing θ_hat ν (hQ ν hν)
  linarith [div_le_div_of_nonneg_left hc_pos.le hq_pos (hmax ν hν)]

/-! ### Sec. IV-C: Step 3 Delay-Doppler GLRT, Footnote 6, and Algorithm 3 -/

/-- Frequency/slow-time channel estimate matrix `Ĥ_FS = F_{N,L} Ĥ ∈ ℂ^{N × M}` (Eq. (58)). -/
noncomputable def freqSlowTimeChannel {N M L : ℕ} (hL : L ≤ N)
    (H_hat : Matrix (Fin L) (Fin M) ℂ) : Matrix (Fin N) (Fin M) ℂ :=
  dftSubmatrix N L hL * H_hat

lemma freqSlowTimeChannel_def {N M L : ℕ} (hL : L ≤ N) (H_hat : Matrix (Fin L) (Fin M) ℂ) :
    freqSlowTimeChannel hL H_hat = dftSubmatrix N L hL * H_hat := by rfl

lemma freqSlowTimeChannel_apply {N M L : ℕ} (hL : L ≤ N) (H_hat : Matrix (Fin L) (Fin M) ℂ)
    (n : Fin N) (m : Fin M) : freqSlowTimeChannel hL H_hat n m =
      ∑ ℓ : Fin L, Matrix.dftMatrix N n (Fin.castLE hL ℓ) * H_hat ℓ m := by
  rw [freqSlowTimeChannel_def, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [dftSubmatrix_apply]

/-- Step 3 delay-Doppler log-GLRT statistic (Eq. (60)). -/
noncomputable def step3LogGlrt {N M : ℕ} (Δf f_c T_sym σ_tilde : ℝ)
    (H_FS : Matrix (Fin N) (Fin M) ℂ) (S : Set (ℝ × ℝ)) : ℝ :=
  (frobNormSq H_FS - sInf ((fun p : ℂ × ℝ × ℝ ↦
    delayDopplerLsObjective Δf f_c T_sym H_FS p.1 p.2.1 p.2.2) '' (Set.univ ×ˢ S))) / σ_tilde ^ 2

lemma step3LogGlrt_def {N M : ℕ} (Δf f_c T_sym σ_tilde : ℝ)
    (H_FS : Matrix (Fin N) (Fin M) ℂ) (S : Set (ℝ × ℝ)) :
    step3LogGlrt Δf f_c T_sym σ_tilde H_FS S =
      (frobNormSq H_FS - sInf ((fun p : ℂ × ℝ × ℝ ↦
        delayDopplerLsObjective Δf f_c T_sym H_FS p.1 p.2.1 p.2.2) '' (Set.univ ×ˢ S))) /
        σ_tilde ^ 2 := by rfl

/-- Closed-form Step 3 delay-Doppler log-GLRT (Eq. (61)): `M_corr² / (N M σ_tilde²)`. -/
theorem step3LogGlrt_eq_sup_correlation {N M : ℕ} [NeZero N] [NeZero M]
    (Δf f_c T_sym σ_tilde : ℝ) (H_FS : Matrix (Fin N) (Fin M) ℂ) {S : Set (ℝ × ℝ)}
    (hσ : 0 < σ_tilde) {M_corr : ℝ} (hMax : IsGreatest
      ((fun p : ℝ × ℝ ↦ ‖delayDopplerCorrelation Δf f_c T_sym H_FS p.1 p.2‖) '' S) M_corr) :
    step3LogGlrt Δf f_c T_sym σ_tilde H_FS S =
      M_corr ^ 2 / ((N : ℝ) * (M : ℝ) * σ_tilde ^ 2) := by
  obtain ⟨p₀, hp₀, hM_eq⟩ := hMax.1; dsimp only at hM_eq
  have hmax_le : ∀ p ∈ S, ‖delayDopplerCorrelation Δf f_c T_sym H_FS p.1 p.2‖ ≤
      ‖delayDopplerCorrelation Δf f_c T_sym H_FS p₀.1 p₀.2‖ := fun p hp ↦ by
    rw [hM_eq]; exact hMax.2 ⟨p, hp, rfl⟩
  let α₀ := delayDopplerGainEst Δf f_c T_sym H_FS p₀.1 p₀.2
  let m₀ := frobNormSq H_FS - M_corr ^ 2 / ((N : ℝ) * (M : ℝ))
  have hval : delayDopplerLsObjective Δf f_c T_sym H_FS α₀ p₀.1 p₀.2 = m₀ := by
    rw [delayDopplerLsObjective_def, frobNormSq_sub_smul_delayDoppler_outerProd]
    dsimp only [α₀, m₀]; rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, hM_eq]
  have hleast : IsLeast ((fun p : ℂ × ℝ × ℝ ↦
        delayDopplerLsObjective Δf f_c T_sym H_FS p.1 p.2.1 p.2.2) '' (Set.univ ×ˢ S)) m₀ := by
    refine ⟨⟨⟨α₀, p₀⟩, ⟨trivial, hp₀⟩, hval⟩, ?_⟩
    rintro _ ⟨⟨α, p⟩, ⟨_, hp⟩, rfl⟩; rw [← hval]
    exact (delayDopplerLsObjective_min_iff_correlation_max Δf f_c T_sym H_FS p₀).mp hmax_le p hp α
  have hsInf : sInf ((fun p : ℂ × ℝ × ℝ ↦
      delayDopplerLsObjective Δf f_c T_sym H_FS p.1 p.2.1 p.2.2) '' (Set.univ ×ˢ S)) = m₀ :=
    le_antisymm (csInf_le hleast.bddBelow hleast.1) (le_csInf hleast.nonempty hleast.2)
  rw [step3LogGlrt_def, hsInf]; dsimp only [m₀]
  rw [sub_sub_cancel]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  field_simp [hN, hM, hσ.ne']

/-- Nonnegativity of `step3LogGlrt` on any nonempty delay-Doppler search set `S`. -/
theorem step3LogGlrt_nonneg {N M : ℕ} (Δf f_c T_sym σ_tilde : ℝ)
    (H_FS : Matrix (Fin N) (Fin M) ℂ) {S : Set (ℝ × ℝ)} (hS : S.Nonempty) (hσ : 0 < σ_tilde) :
    0 ≤ step3LogGlrt Δf f_c T_sym σ_tilde H_FS S := by
  obtain ⟨q, hq⟩ := hS
  have hmem : frobNormSq H_FS ∈ (fun p : ℂ × ℝ × ℝ ↦
      delayDopplerLsObjective Δf f_c T_sym H_FS p.1 p.2.1 p.2.2) '' (Set.univ ×ˢ S) := by
    refine ⟨⟨0, q⟩, ⟨trivial, hq⟩, ?_⟩
    dsimp only; rw [delayDopplerLsObjective_def, zero_smul, sub_zero]
  have hbdd : BddBelow ((fun p : ℂ × ℝ × ℝ ↦
      delayDopplerLsObjective Δf f_c T_sym H_FS p.1 p.2.1 p.2.2) '' (Set.univ ×ˢ S)) :=
    ⟨0, by rintro _ ⟨p, _, rfl⟩; exact delayDopplerLsObjective_nonneg _ _ _ _ _ _ _⟩
  rw [step3LogGlrt_def]
  exact div_nonneg (sub_nonneg.mpr (csInf_le hbdd hmem)) (sq_pos_of_pos hσ).le

/-- Upper bound `step3LogGlrt ≤ frobNormSq H_FS / σ_tilde²`. -/
theorem step3LogGlrt_le_frobNormSq {N M : ℕ} (Δf f_c T_sym σ_tilde : ℝ)
    (H_FS : Matrix (Fin N) (Fin M) ℂ) {S : Set (ℝ × ℝ)} (hS : S.Nonempty) (hσ : 0 < σ_tilde) :
    step3LogGlrt Δf f_c T_sym σ_tilde H_FS S ≤ frobNormSq H_FS / σ_tilde ^ 2 := by
  obtain ⟨q, hq⟩ := hS
  have hne : ((fun p : ℂ × ℝ × ℝ ↦
      delayDopplerLsObjective Δf f_c T_sym H_FS p.1 p.2.1 p.2.2) '' (Set.univ ×ˢ S)).Nonempty :=
    ⟨_, ⟨⟨0, q⟩, ⟨trivial, hq⟩, rfl⟩⟩
  have hsInf_nn : 0 ≤ sInf ((fun p : ℂ × ℝ × ℝ ↦
      delayDopplerLsObjective Δf f_c T_sym H_FS p.1 p.2.1 p.2.2) '' (Set.univ ×ˢ S)) :=
    le_csInf hne (by rintro _ ⟨p, _, rfl⟩; exact delayDopplerLsObjective_nonneg _ _ _ _ _ _ _)
  rw [step3LogGlrt_def]
  exact div_le_div_of_nonneg_right (sub_le_self _ hsInf_nn) (sq_pos_of_pos hσ).le

/-- CFO resolution `1 / (f_c T)` induced by fast-time ICI matrix `D(ν)` (Footnote 6). -/
noncomputable def cfoResolution (f_c T : ℝ) : ℝ := 1 / (f_c * T)

lemma cfoResolution_def (f_c T : ℝ) : cfoResolution f_c T = 1 / (f_c * T) := by rfl

/-- Slow-time Doppler resolution `1 / (f_c M T_sym)` induced by `c(ν)` (Footnote 6). -/
noncomputable def dopplerResolution (M : ℕ) (f_c T_sym : ℝ) : ℝ := 1 / (f_c * (M : ℝ) * T_sym)

lemma dopplerResolution_def (M : ℕ) (f_c T_sym : ℝ) :
    dopplerResolution M f_c T_sym = 1 / (f_c * (M : ℝ) * T_sym) := by rfl

/-- Ratio `cfoResolution f_c T / dopplerResolution M f_c T_sym = M T_sym / T` (Footnote 6). -/
theorem cfoResolution_div_dopplerResolution (M : ℕ) [NeZero M] {f_c T T_sym : ℝ}
    (hfc : f_c ≠ 0) (hT : T ≠ 0) (hTsym : T_sym ≠ 0) :
    cfoResolution f_c T / dopplerResolution M f_c T_sym = (M : ℝ) * T_sym / T := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [cfoResolution_def, dopplerResolution_def]; field_simp [hfc, hT, hTsym, hM]

/-- Strict resolution advantage `dopplerResolution < cfoResolution` for `2 ≤ M`,
`0 < f_c`, `0 < T ≤ T_sym` (Footnote 6). -/
theorem dopplerResolution_lt_cfoResolution {M : ℕ} (hM : 2 ≤ M) {f_c T T_sym : ℝ}
    (hfc : 0 < f_c) (hT : 0 < T) (hTTsym : T ≤ T_sym) :
    dopplerResolution M f_c T_sym < cfoResolution f_c T := by
  rw [dopplerResolution_def, cfoResolution_def]
  have hM_gt : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
  have hfcT_pos : 0 < f_c * T := mul_pos hfc hT
  have hlt : f_c * T < f_c * (M : ℝ) * T_sym := calc
    f_c * T < f_c * T * (M : ℝ) := lt_mul_of_one_lt_right hfcT_pos hM_gt
    _ = f_c * (M : ℝ) * T := by ring
    _ ≤ f_c * (M : ℝ) * T_sym := mul_le_mul_of_nonneg_left hTTsym (mul_pos hfc (by linarith)).le
  exact one_div_lt_one_div_of_lt hfcT_pos hlt

/-- Algorithm 3 post-detection parameter recovery `(τ_hat, ν_resolved, α_bar_hat)`. -/
noncomputable def step3DelayDopplerRecover {N M L : ℕ} (hL : L ≤ N) (Δf f_c T_sym : ℝ)
    (H_hat : Matrix (Fin L) (Fin M) ℂ) (ν_cfo τ_hat ν_hat : ℝ) : ℝ × ℝ × ℂ :=
  (τ_hat, resolveDopplerAmbiguity f_c T_sym ν_hat ν_cfo,
    delayDopplerGainEst Δf f_c T_sym (freqSlowTimeChannel hL H_hat) τ_hat ν_hat)

lemma step3DelayDopplerRecover_def {N M L : ℕ} (hL : L ≤ N) (Δf f_c T_sym : ℝ)
    (H_hat : Matrix (Fin L) (Fin M) ℂ) (ν_cfo τ_hat ν_hat : ℝ) :
    step3DelayDopplerRecover hL Δf f_c T_sym H_hat ν_cfo τ_hat ν_hat =
      (τ_hat, resolveDopplerAmbiguity f_c T_sym ν_hat ν_cfo,
        delayDopplerGainEst Δf f_c T_sym (freqSlowTimeChannel hL H_hat) τ_hat ν_hat) := by rfl

private lemma freqSlowTimeChannel_singleTarget_gain {N M L : ℕ} [NeZero N] [NeZero M] (hL : L ≤ N)
    {Δf f_c T_sym : ℝ} (hfc : 0 < f_c) (hTsym : 0 < T_sym) (H_hat : Matrix (Fin L) (Fin M) ℂ)
    (α_bar : ℂ) {τ₀ ν₀ ν_fold : ℝ} {k : ℤ}
    (hH : dftSubmatrix N L hL * H_hat =
      α_bar • outerProd (delaySteering N Δf τ₀) (dopplerSteering M f_c T_sym ν₀))
    (hfold : ν₀ = ν_fold + 2 * maxUnambiguousDoppler f_c T_sym * (k : ℝ)) :
    delayDopplerGainEst Δf f_c T_sym (freqSlowTimeChannel hL H_hat) τ₀ ν_fold = α_bar := by
  have hdop : dopplerSteering M f_c T_sym ν₀ = dopplerSteering M f_c T_sym ν_fold := by
    rw [hfold, mul_right_comm]; exact dopplerSteering_add_int_period M hfc.ne' hTsym.ne' ν_fold k
  have hFS : freqSlowTimeChannel hL H_hat =
      α_bar • outerProd (delaySteering N Δf τ₀) (dopplerSteering M f_c T_sym ν_fold) := by
    rw [freqSlowTimeChannel_def, hH, hdop]
  rw [hFS]
  exact (singleTarget_delayDoppler_recovery (N := N) (M := M) Δf f_c T_sym α_bar τ₀ ν_fold).2.2.1

/-- Exact single-target recovery for Algorithm 3 under noiseless CFO `ν_cfo = ν₀` when
`ν₀ = ν_fold + 2 k ν_max` with `ν_fold ∈ [-ν_max, ν_max)`. -/
theorem step3DelayDopplerRecover_exact {N M L : ℕ} [NeZero N] [NeZero M] (hL : L ≤ N)
    {Δf f_c T_sym : ℝ} (hfc : 0 < f_c) (hTsym : 0 < T_sym) (H_hat : Matrix (Fin L) (Fin M) ℂ)
    (α_bar : ℂ) {τ₀ ν₀ ν_fold : ℝ} {k : ℤ}
    (hH : dftSubmatrix N L hL * H_hat =
      α_bar • outerProd (delaySteering N Δf τ₀) (dopplerSteering M f_c T_sym ν₀))
    (hfold : ν₀ = ν_fold + 2 * maxUnambiguousDoppler f_c T_sym * (k : ℝ))
    (hν_fold : ν_fold ∈ Set.Ico (-maxUnambiguousDoppler f_c T_sym)
      (maxUnambiguousDoppler f_c T_sym)) :
    step3DelayDopplerRecover hL Δf f_c T_sym H_hat ν₀ τ₀ ν_fold = (τ₀, ν₀, α_bar) := by
  rw [step3DelayDopplerRecover_def, resolveDopplerAmbiguity_exact hfc hTsym hν_fold hfold,
    freqSlowTimeChannel_singleTarget_gain hL hfc hTsym H_hat α_bar hH hfold]

/-- Exact single-target recovery for Algorithm 3 even with CFO error
`|ν_cfo - ν₀| < ν_max - |ν_fold|`. -/
theorem step3DelayDopplerRecover_exact_of_cfoError {N M L : ℕ} [NeZero N] [NeZero M] (hL : L ≤ N)
    {Δf f_c T_sym : ℝ} (hfc : 0 < f_c) (hTsym : 0 < T_sym) (H_hat : Matrix (Fin L) (Fin M) ℂ)
    (α_bar : ℂ) {τ₀ ν₀ ν_fold ν_cfo : ℝ} {k : ℤ}
    (hH : dftSubmatrix N L hL * H_hat =
      α_bar • outerProd (delaySteering N Δf τ₀) (dopplerSteering M f_c T_sym ν₀))
    (hfold : ν₀ = ν_fold + 2 * maxUnambiguousDoppler f_c T_sym * (k : ℝ))
    (herr : |ν_cfo - ν₀| < maxUnambiguousDoppler f_c T_sym - |ν_fold|) :
    step3DelayDopplerRecover hL Δf f_c T_sym H_hat ν_cfo τ₀ ν_fold = (τ₀, ν₀, α_bar) := by
  obtain ⟨hres, -⟩ := resolveDopplerAmbiguity_of_cfoError hfc hTsym (νhat := ν_fold) hfold herr
  rw [step3DelayDopplerRecover_def, hres, show ν_fold + 2 * maxUnambiguousDoppler f_c T_sym *
    (k : ℝ) = ν₀ from hfold.symm,
    freqSlowTimeChannel_singleTarget_gain hL hfc hTsym H_hat α_bar hH hfold]

/-- Peak Step 3 log-GLRT value for a noiseless single-target frequency/slow-time channel. -/
theorem step3LogGlrt_singleTarget_eq {N M L : ℕ} [NeZero N] [NeZero M] (hL : L ≤ N)
    (Δf f_c T_sym σ_tilde : ℝ) (H_hat : Matrix (Fin L) (Fin M) ℂ) (α_bar : ℂ) {τ₀ ν₀ : ℝ}
    (hH : dftSubmatrix N L hL * H_hat =
      α_bar • outerProd (delaySteering N Δf τ₀) (dopplerSteering M f_c T_sym ν₀))
    {S : Set (ℝ × ℝ)} (hp₀ : (τ₀, ν₀) ∈ S) (hσ : 0 < σ_tilde) :
    step3LogGlrt Δf f_c T_sym σ_tilde (freqSlowTimeChannel hL H_hat) S =
      ((N : ℝ) * (M : ℝ) * ‖α_bar‖) ^ 2 / ((N : ℝ) * (M : ℝ) * σ_tilde ^ 2) := by
  have hrec := singleTarget_delayDoppler_recovery (N := N) (M := M) Δf f_c T_sym α_bar τ₀ ν₀
  have hFS : freqSlowTimeChannel hL H_hat =
      α_bar • outerProd (delaySteering N Δf τ₀) (dopplerSteering M f_c T_sym ν₀) := by
    rw [freqSlowTimeChannel_def, hH]
  have hMax : IsGreatest ((fun p : ℝ × ℝ ↦
      ‖delayDopplerCorrelation Δf f_c T_sym (freqSlowTimeChannel hL H_hat) p.1 p.2‖) '' S)
      ((N : ℝ) * (M : ℝ) * ‖α_bar‖) := by
    refine ⟨⟨(τ₀, ν₀), hp₀, by rw [hFS]; exact hrec.2.1⟩, ?_⟩
    rintro _ ⟨p, _, rfl⟩; rw [hFS]; exact hrec.1 p.1 p.2
  exact step3LogGlrt_eq_sup_correlation Δf f_c T_sym σ_tilde (freqSlowTimeChannel hL H_hat)
    hσ hMax

end Papers.arxiv_2103_15694

end
