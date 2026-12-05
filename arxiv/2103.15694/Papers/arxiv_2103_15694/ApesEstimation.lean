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

public import Papers.arxiv_2103_15694.Defs
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Angle-Constrained APES Beamforming and Delay-Doppler Ambiguity Resolution

This module formalizes angle-constrained joint carrier-frequency-offset (CFO) and unstructured
time-domain channel estimation via amplitude and phase estimation (APES) spatial filtering,
linearly constrained minimum-variance (Capon) Hermitian quadratic optimization, rank-one
delay-Doppler least-squares recovery via two-dimensional discrete Fourier transforms, and
fast-time ICI Doppler ambiguity resolution.

## Main declarations

- `Papers.arxiv_2103_15694.steeringConstraintSet`, `apesObjective`, `apesChannelEstVec`,
  `nullSpaceScm`: angle-constrained spatial beamforming feasible set, joint APES least-squares
  cost, per-symbol channel concentrator, and null-space sample covariance matrix.
- `Papers.arxiv_2103_15694.apesObjective_eq_quadForm_add_channelError`,
  `isLeast_apesObjective_channel`: exact Pythagorean concentration of the unstructured channel
  estimate onto the null-space sample covariance quadratic form.
- `Papers.arxiv_2103_15694.caponBeamformer`, `caponQuadForm_eq_add_error`,
  `caponQuadForm_eq_inv_re_iff`: closed-form linearly constrained Hermitian quadratic minimizer
  and exact square-completion uniqueness identity.
- `Papers.arxiv_2103_15694.apesCfoMetric`, `apesClosedFormChannel`,
  `apesObjective_min_iff_apesCfoMetric_max`, `exists_zeroForcing_beamformer_apesRecovery`:
  closed-form APES CFO/channel estimators and noiseless multi-target spatial zero-forcing
  recovery.
- `Papers.arxiv_2103_15694.delayDopplerCorrelation`, `delayDopplerGainEst`,
  `delayDopplerLsObjective`, `frobNormSq_sub_smul_delayDoppler_outerProd`,
  `delayDopplerCorrelation_grid_eq_twoDimDft`, `singleTarget_delayDoppler_recovery`: rank-one
  delay-Doppler least-squares concentration, 2D-DFT grid equivalence, and single-target
  parameter recovery.
- `Papers.arxiv_2103_15694.maxUnambiguousCfo`, `maxUnambiguousDoppler`, `injOn_iciMatrix_Ioc`,
  `dopplerAliased_targets_resolvable_by_ici`, `resolveDopplerAmbiguity`,
  `resolveDopplerAmbiguity_eq_iff`, `resolveDopplerAmbiguity_exact`: slow-time vs. fast-time
  Doppler periodicity, unambiguous range expansion, 4D ICI target resolvability, and integer
  floor ambiguity resolution.

## Source correspondence

- `arXiv:2103.15694v1`, Section III-B, equations
  `\label{eq_apes}`, and Section IV-A.
- `arXiv:2103.15694v1`, Section III-C,
  equations `\label{eq_apes_step2}`, and
  `\label{eq_resolve_ambiguity_cfo}`.

## Formalization Notes

None in the optimization closed forms and periodicity identities formalized in this module.
-/

public section

namespace Papers.arxiv_2103_15694

open Matrix Complex Real
open scoped Matrix MatrixOrder ComplexOrder

/-! ### Spatial Beamforming Constraint and APES Channel Concentration -/

/-- Distortionless receive beamforming constraint set `{w | wᴴ a_R(θ) = 1}` toward angle `θ`. -/
def steeringConstraintSet (N_R : ℕ) (wavelength spacing θ : ℝ) : Set (Fin N_R → ℂ) :=
  {w : Fin N_R → ℂ | star w ⬝ᵥ ulaSteering N_R wavelength spacing θ = 1}

lemma steeringConstraintSet_def (N_R : ℕ) (wavelength spacing θ : ℝ) :
    steeringConstraintSet N_R wavelength spacing θ =
      {w : Fin N_R → ℂ | star w ⬝ᵥ ulaSteering N_R wavelength spacing θ = 1} := by rfl

@[simp]
lemma mem_steeringConstraintSet_iff (N_R : ℕ) (wavelength spacing θ : ℝ) (w : Fin N_R → ℂ) :
    w ∈ steeringConstraintSet N_R wavelength spacing θ ↔
      star w ⬝ᵥ ulaSteering N_R wavelength spacing θ = 1 := by rfl

/-- Normalized array steering vector `(1 / N_R) a_R(θ)` satisfies `wᴴ a_R(θ) = 1`. -/
theorem ulaSteering_div_mem_steeringConstraintSet (N_R : ℕ) [NeZero N_R]
    (wavelength spacing θ : ℝ) :
    ((1 / (N_R : ℂ)) • ulaSteering N_R wavelength spacing θ) ∈
      steeringConstraintSet N_R wavelength spacing θ := by
  rw [mem_steeringConstraintSet_iff, star_smul, smul_dotProduct, star_dotProduct_ulaSteering]
  change (starRingEnd ℂ) (1 / (N_R : ℂ)) * (N_R : ℂ) = 1
  simp [Nat.cast_ne_zero.mpr (NeZero.ne N_R)]

/-- Nonemptiness of the distortionless beamforming constraint set for a nonempty array. -/
theorem steeringConstraintSet_nonempty (N_R : ℕ) [NeZero N_R] (wavelength spacing θ : ℝ) :
    (steeringConstraintSet N_R wavelength spacing θ).Nonempty :=
  ⟨_, ulaSteering_div_mem_steeringConstraintSet N_R wavelength spacing θ⟩

/-- Joint APES least-squares objective `∑_m ‖Ȳ_m w* - D(ν) X̄_m h_m‖²` over beamformer `w`,
unstructured `L`-tap channel matrix `H`, and carrier frequency offset `ν`. -/
noncomputable def apesObjective {N M L N_R : ℕ} (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ)
    (w : Fin N_R → ℂ) (H : Matrix (Fin L) (Fin M) ℂ) (ν : ℝ) : ℝ :=
  ∑ m : Fin M, vecNormSq ((Ybar m).mulVec (star w) -
    (iciMatrix N f_c T ν * Xbar m).mulVec (fun ℓ : Fin L ↦ H ℓ m))

lemma apesObjective_def {N M L N_R : ℕ} (f_c T : ℝ) (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ)
    (Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ) (w : Fin N_R → ℂ) (H : Matrix (Fin L) (Fin M) ℂ)
    (ν : ℝ) : apesObjective f_c T Ybar Xbar w H ν = ∑ m : Fin M, vecNormSq
      ((Ybar m).mulVec (star w) - (iciMatrix N f_c T ν * Xbar m).mulVec (fun ℓ ↦ H ℓ m)) := by
  rfl

/-- Nonnegativity of the APES least-squares objective. -/
theorem apesObjective_nonneg {N M L N_R : ℕ} (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ)
    (w : Fin N_R → ℂ) (H : Matrix (Fin L) (Fin M) ℂ) (ν : ℝ) :
    0 ≤ apesObjective f_c T Ybar Xbar w H ν := by
  rw [apesObjective_def]; exact Finset.sum_nonneg fun _ _ ↦ vecNormSq_nonneg _

/-- Concentrated least-squares channel estimate `(X̄_mᴴ X̄_m)⁻¹ X̄_mᴴ D(ν)ᴴ Ȳ_m w*` for symbol `m`
at fixed beamformer `w` and CFO `ν`. -/
noncomputable def apesChannelEstVec {N M L N_R : ℕ} (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ)
    (m : Fin M) (w : Fin N_R → ℂ) (ν : ℝ) : Fin L → ℂ :=
  ((Xbar m)ᴴ * Xbar m)⁻¹.mulVec
    ((Xbar m)ᴴ.mulVec ((iciMatrix N f_c T ν)ᴴ.mulVec ((Ybar m).mulVec (star w))))

lemma apesChannelEstVec_def {N M L N_R : ℕ} (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ)
    (m : Fin M) (w : Fin N_R → ℂ) (ν : ℝ) :
    apesChannelEstVec f_c T Ybar Xbar m w ν = ((Xbar m)ᴴ * Xbar m)⁻¹.mulVec
      ((Xbar m)ᴴ.mulVec ((iciMatrix N f_c T ν)ᴴ.mulVec ((Ybar m).mulVec (star w)))) := by rfl

/-- Null-space sample covariance matrix `Q(ν) = ∑_m Ȳ_mᴴ D(ν) Π_{X̄_m}^⊥ D(ν)ᴴ Ȳ_m`. -/
noncomputable def nullSpaceScm {N M L N_R : ℕ} (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ)
    (ν : ℝ) : Matrix (Fin N_R) (Fin N_R) ℂ :=
  ∑ m : Fin M, (Ybar m)ᴴ * iciMatrix N f_c T ν * nullProjector (Xbar m) *
    (iciMatrix N f_c T ν)ᴴ * Ybar m

lemma nullSpaceScm_def {N M L N_R : ℕ} (f_c T : ℝ) (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ)
    (Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ) (ν : ℝ) :
    nullSpaceScm f_c T Ybar Xbar ν = ∑ m : Fin M, (Ybar m)ᴴ * iciMatrix N f_c T ν *
      nullProjector (Xbar m) * (iciMatrix N f_c T ν)ᴴ * Ybar m := by rfl

/-- Hermitian symmetry of the null-space sample covariance matrix `Q(ν)`. -/
theorem isHermitian_nullSpaceScm {N M L N_R : ℕ} (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ)
    (ν : ℝ) : (nullSpaceScm f_c T Ybar Xbar ν).IsHermitian := by
  rw [nullSpaceScm_def, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (isHermitian_nullProjector (Xbar m)).eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of `Q(ν)` when every pilot Gram matrix is invertible. -/
theorem posSemidef_nullSpaceScm {N M L N_R : ℕ} (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) {Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ}
    (hX : ∀ m : Fin M, IsUnit ((Xbar m)ᴴ * Xbar m)) (ν : ℝ) :
    (nullSpaceScm f_c T Ybar Xbar ν).PosSemidef := by
  rw [nullSpaceScm_def]
  refine Matrix.posSemidef_sum Finset.univ fun m _ ↦ ?_
  rw [show (Ybar m)ᴴ * iciMatrix N f_c T ν * nullProjector (Xbar m) *
        (iciMatrix N f_c T ν)ᴴ * Ybar m =
      (nullProjector (Xbar m) * (iciMatrix N f_c T ν)ᴴ * Ybar m)ᴴ *
        (nullProjector (Xbar m) * (iciMatrix N f_c T ν)ᴴ * Ybar m) by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (isHermitian_nullProjector (Xbar m)).eq]
    calc (Ybar m)ᴴ * iciMatrix N f_c T ν * nullProjector (Xbar m) *
          (iciMatrix N f_c T ν)ᴴ * Ybar m
        = (Ybar m)ᴴ * iciMatrix N f_c T ν * (nullProjector (Xbar m) * nullProjector (Xbar m)) *
            (iciMatrix N f_c T ν)ᴴ * Ybar m := by rw [nullProjector_mul_self (hX m)]
      _ = _ := by simp only [Matrix.mul_assoc]]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private lemma vecNormSq_sub_of_orthog {ι : Type*} [Fintype ι] {u v : ι → ℂ}
    (huv : star u ⬝ᵥ v = 0) : vecNormSq (u - v) = vecNormSq u + vecNormSq v := by
  have hvu : star v ⬝ᵥ u = 0 := by
    rw [show star v ⬝ᵥ u = star (star u ⬝ᵥ v) by simp [dotProduct, star_sum, mul_comm],
      huv, star_zero]
  have hdot : star (u - v) ⬝ᵥ (u - v) = star u ⬝ᵥ u + star v ⬝ᵥ v := by
    rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, huv, hvu]; ring
  simp only [vecNormSq_eq_re_dotProduct, hdot, Complex.add_re]

/-- Exact Pythagorean least-squares concentration decomposing the APES objective into
`(wᵀ Q(ν) w*).re` plus the squared channel estimation error around `apesChannelEstVec`. -/
theorem apesObjective_eq_quadForm_add_channelError {N M L N_R : ℕ} (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) {Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ}
    (hX : ∀ m : Fin M, IsUnit ((Xbar m)ᴴ * Xbar m))
    (w : Fin N_R → ℂ) (H : Matrix (Fin L) (Fin M) ℂ) (ν : ℝ) :
    apesObjective f_c T Ybar Xbar w H ν =
      RCLike.re (w ⬝ᵥ (nullSpaceScm f_c T Ybar Xbar ν).mulVec (star w)) +
        ∑ m : Fin M, vecNormSq ((iciMatrix N f_c T ν * Xbar m).mulVec
          ((fun ℓ : Fin L ↦ H ℓ m) - apesChannelEstVec f_c T Ybar Xbar m w ν)) := by
  rw [apesObjective_def, nullSpaceScm_def,
    show RCLike.re (w ⬝ᵥ (∑ m : Fin M, (Ybar m)ᴴ * iciMatrix N f_c T ν *
        nullProjector (Xbar m) * (iciMatrix N f_c T ν)ᴴ * Ybar m).mulVec (star w)) =
      ∑ m : Fin M, RCLike.re (w ⬝ᵥ ((Ybar m)ᴴ * iciMatrix N f_c T ν *
        nullProjector (Xbar m) * (iciMatrix N f_c T ν)ᴴ * Ybar m).mulVec (star w)) by
      simp only [Matrix.sum_mulVec, dotProduct_sum, map_sum], ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  set D := iciMatrix N f_c T ν; set X_m := Xbar m; set y_m := (Ybar m).mulVec (star w)
  have hproj : (D * X_m).mulVec (apesChannelEstVec f_c T Ybar Xbar m w ν) =
      (D * rangeProjector X_m * Dᴴ).mulVec y_m := by
    simp only [apesChannelEstVec_def, rangeProjector_def, y_m, D, X_m,
      Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hy_decomp : y_m =
      (D * rangeProjector X_m * Dᴴ).mulVec y_m + (D * nullProjector X_m * Dᴴ).mulVec y_m := by
    rw [← Matrix.add_mulVec, ← Matrix.add_mul, ← Matrix.mul_add,
      rangeProjector_add_nullProjector, Matrix.mul_one, iciMatrix_mul_conjTranspose_self,
      Matrix.one_mulVec]
  have hdiff : y_m - (D * X_m).mulVec (fun ℓ ↦ H ℓ m) =
      (D * nullProjector X_m * Dᴴ).mulVec y_m -
        (D * X_m).mulVec ((fun ℓ ↦ H ℓ m) - apesChannelEstVec f_c T Ybar Xbar m w ν) := by
    rw [Matrix.mulVec_sub, hproj]; nth_rw 1 [hy_decomp]; abel
  have horth : star ((D * nullProjector X_m * Dᴴ).mulVec y_m) ⬝ᵥ
      (D * X_m).mulVec ((fun ℓ ↦ H ℓ m) - apesChannelEstVec f_c T Ybar Xbar m w ν) = 0 := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      show (D * nullProjector X_m * Dᴴ)ᴴ * (D * X_m) = 0 by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          (isHermitian_nullProjector X_m).eq, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Dᴴ, conjTranspose_iciMatrix_mul_self, Matrix.one_mul,
          nullProjector_mul_matrix (hX m), Matrix.mul_zero], Matrix.vecMul_zero, zero_dotProduct]
  rw [hdiff, vecNormSq_sub_of_orthog horth]; congr 1
  set A := D * nullProjector X_m * Dᴴ * Ybar m
  have hAA : Aᴴ * A = (Ybar m)ᴴ * D * nullProjector X_m * Dᴴ * Ybar m := by
    simp only [A, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (isHermitian_nullProjector X_m).eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Dᴴ, conjTranspose_iciMatrix_mul_self, Matrix.one_mul,
      ← Matrix.mul_assoc (nullProjector X_m), nullProjector_mul_self (hX m)]
  rw [show (D * nullProjector X_m * Dᴴ).mulVec y_m = A.mulVec (star w) by
      simp only [A, y_m, Matrix.mulVec_mulVec], vecNormSq_eq_re_dotProduct, Matrix.star_mulVec,
    star_star, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hAA]; rfl

/-- Evaluating `apesObjective` at `apesChannelEstVec` yields the null-space SCM form. -/
theorem apesObjective_channelEst {N M L N_R : ℕ} (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) {Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ}
    (hX : ∀ m : Fin M, IsUnit ((Xbar m)ᴴ * Xbar m)) (w : Fin N_R → ℂ) (ν : ℝ) :
    apesObjective f_c T Ybar Xbar w
        (Matrix.of fun ℓ m ↦ apesChannelEstVec f_c T Ybar Xbar m w ν ℓ) ν =
      RCLike.re (w ⬝ᵥ (nullSpaceScm f_c T Ybar Xbar ν).mulVec (star w)) := by
  rw [apesObjective_eq_quadForm_add_channelError f_c T Ybar hX w _ ν]; simp

/-- Uniqueness of the channel minimizer `apesChannelEstVec` for fixed `w` and `ν`. -/
theorem apesObjective_eq_quadForm_iff {N M L N_R : ℕ} (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) {Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ}
    (hX : ∀ m : Fin M, IsUnit ((Xbar m)ᴴ * Xbar m))
    (w : Fin N_R → ℂ) (H : Matrix (Fin L) (Fin M) ℂ) (ν : ℝ) :
    apesObjective f_c T Ybar Xbar w H ν =
        RCLike.re (w ⬝ᵥ (nullSpaceScm f_c T Ybar Xbar ν).mulVec (star w)) ↔
      H = Matrix.of fun ℓ m ↦ apesChannelEstVec f_c T Ybar Xbar m w ν ℓ := by
  constructor
  · intro heq
    rw [apesObjective_eq_quadForm_add_channelError f_c T Ybar hX w H ν] at heq
    have hsum0 : ∑ m : Fin M, vecNormSq ((iciMatrix N f_c T ν * Xbar m).mulVec
        ((fun ℓ : Fin L ↦ H ℓ m) - apesChannelEstVec f_c T Ybar Xbar m w ν)) = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ vecNormSq_nonneg _)] at hsum0
    ext ℓ m; let d : Fin L → ℂ := (fun ℓ' ↦ H ℓ' m) - apesChannelEstVec f_c T Ybar Xbar m w ν
    have hm : (iciMatrix N f_c T ν * Xbar m).mulVec d = 0 :=
      vecNormSq_eq_zero_iff.mp (hsum0 m (Finset.mem_univ m))
    have hgram : ((Xbar m)ᴴ * Xbar m).mulVec d = 0 := by
      rw [← Matrix.mul_one (Xbar m)ᴴ, ← conjTranspose_iciMatrix_mul_self N f_c T ν,
        Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hm, Matrix.mulVec_zero, Matrix.mulVec_zero]
    exact sub_eq_zero.mp (congr_fun (Matrix.mulVec_injective_of_isUnit (hX m)
      (hgram.trans (Matrix.mulVec_zero _).symm)) ℓ)
  · rintro rfl; exact apesObjective_channelEst f_c T Ybar hX w ν

/-- For fixed `w` and `ν`, `H ↦ apesObjective ... w H ν` achieves its unique minimum
`(wᵀ Q(ν) w*).re` at the concentrated channel estimate `apesChannelEstVec`. -/
theorem isLeast_apesObjective_channel {N M L N_R : ℕ} (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) {Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ}
    (hX : ∀ m : Fin M, IsUnit ((Xbar m)ᴴ * Xbar m)) (w : Fin N_R → ℂ) (ν : ℝ) :
    IsLeast (Set.range fun H : Matrix (Fin L) (Fin M) ℂ ↦ apesObjective f_c T Ybar Xbar w H ν)
      (RCLike.re (w ⬝ᵥ (nullSpaceScm f_c T Ybar Xbar ν).mulVec (star w))) := by
  refine ⟨⟨Matrix.of fun ℓ m ↦ apesChannelEstVec f_c T Ybar Xbar m w ν ℓ,
    apesObjective_channelEst f_c T Ybar hX w ν⟩, ?_⟩
  rintro _ ⟨H, rfl⟩
  dsimp only; rw [apesObjective_eq_quadForm_add_channelError f_c T Ybar hX w H ν]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ vecNormSq_nonneg _)

/-! ### Capon / LCMV Closed-Form Beamformer -/

private lemma dotProduct_mulVec_star_eq {n : Type*} [Fintype n] (Q : Matrix n n ℂ)
    (w : n → ℂ) : w ⬝ᵥ Q.mulVec (star w) = star w ⬝ᵥ Qᵀ.mulVec w := by
  rw [Matrix.dotProduct_mulVec, dotProduct_comm, Matrix.mulVec_transpose]

/-- Closed-form Capon / LCMV receive beamformer `ŵ = (Q*)⁻¹ a / (aᴴ (Q*)⁻¹ a)`, using
`Q* = Qᵀ` for Hermitian matrices `Q`. -/
noncomputable def caponBeamformer {N_R : ℕ} (Q : Matrix (Fin N_R) (Fin N_R) ℂ)
    (a : Fin N_R → ℂ) : Fin N_R → ℂ :=
  (star a ⬝ᵥ (Qᵀ)⁻¹.mulVec a)⁻¹ • ((Qᵀ)⁻¹.mulVec a)

lemma caponBeamformer_def {N_R : ℕ} (Q : Matrix (Fin N_R) (Fin N_R) ℂ) (a : Fin N_R → ℂ) :
    caponBeamformer Q a = (star a ⬝ᵥ (Qᵀ)⁻¹.mulVec a)⁻¹ • ((Qᵀ)⁻¹.mulVec a) := by rfl

/-- The Capon beamformer satisfies `ŵᴴ a = 1` whenever `Q` is positive definite and `a ≠ 0`. -/
theorem star_caponBeamformer_dotProduct {N_R : ℕ} {Q : Matrix (Fin N_R) (Fin N_R) ℂ}
    (hQ : Q.PosDef) {a : Fin N_R → ℂ} (ha : a ≠ 0) : star (caponBeamformer Q a) ⬝ᵥ a = 1 := by
  have hQtInv : (Qᵀ)⁻¹.PosDef := hQ.transpose.inv
  set c : ℂ := star a ⬝ᵥ (Qᵀ)⁻¹.mulVec a
  have hc_pos : 0 < c := hQtInv.dotProduct_mulVec_pos ha
  have hc_im : c.im = 0 := (RCLike.pos_iff.mp hc_pos).2
  have hc_star : star c = c := Complex.ext rfl (by simp [hc_im])
  have hinner : star ((Qᵀ)⁻¹.mulVec a) ⬝ᵥ a = c := by
    rw [Matrix.star_mulVec, hQtInv.isHermitian.eq, ← Matrix.dotProduct_mulVec]
  rw [caponBeamformer_def, star_smul, smul_dotProduct, smul_eq_mul, hinner, star_inv₀, hc_star,
    inv_mul_cancel₀ hc_pos.ne']

/-- For positive definite `Q` and nonempty `N_R`, `caponBeamformer` satisfies the constraint. -/
theorem caponBeamformer_mem_steeringConstraintSet {N_R : ℕ} [NeZero N_R]
    {Q : Matrix (Fin N_R) (Fin N_R) ℂ} (hQ : Q.PosDef) (wavelength spacing θ : ℝ) :
    caponBeamformer Q (ulaSteering N_R wavelength spacing θ) ∈
      steeringConstraintSet N_R wavelength spacing θ :=
  star_caponBeamformer_dotProduct hQ (ulaSteering_ne_zero N_R wavelength spacing θ)

/-- Exact square-completion identity for `min_{wᴴ a = 1} wᵀ Q w*` at positive definite `Q`. -/
theorem caponQuadForm_eq_add_error {N_R : ℕ} {Q : Matrix (Fin N_R) (Fin N_R) ℂ}
    (hQ : Q.PosDef) {a : Fin N_R → ℂ} (ha : a ≠ 0) {w : Fin N_R → ℂ} (hw : star w ⬝ᵥ a = 1) :
    RCLike.re (w ⬝ᵥ Q.mulVec (star w)) = (RCLike.re (star a ⬝ᵥ (Qᵀ)⁻¹.mulVec a))⁻¹ +
      RCLike.re ((w - caponBeamformer Q a) ⬝ᵥ Q.mulVec (star (w - caponBeamformer Q a))) := by
  set M := Qᵀ; have hM : M.PosDef := hQ.transpose
  have hc_im : (star a ⬝ᵥ M⁻¹.mulVec a).im = 0 :=
    (RCLike.pos_iff.mp (hM.inv.dotProduct_mulVec_pos ha)).2
  have hw0 : star (caponBeamformer Q a) ⬝ᵥ a = 1 := star_caponBeamformer_dotProduct hQ ha
  have hM_inv : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit)
  have hMw0 : M.mulVec (caponBeamformer Q a) = (star a ⬝ᵥ M⁻¹.mulVec a)⁻¹ • a := by
    rw [caponBeamformer_def, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hM_inv, Matrix.one_mulVec]
  set u := w - caponBeamformer Q a
  have hua : star u ⬝ᵥ a = 0 := by rw [star_sub, sub_dotProduct, hw, hw0, sub_self]
  have hau : star a ⬝ᵥ u = 0 := by
    rw [show star a ⬝ᵥ u = star (star u ⬝ᵥ a) by simp [dotProduct, star_sum, mul_comm],
      hua, star_zero]
  have hquad : star w ⬝ᵥ M.mulVec w = (star a ⬝ᵥ M⁻¹.mulVec a)⁻¹ + star u ⬝ᵥ M.mulVec u := by
    conv_lhs => rw [(add_sub_cancel (caponBeamformer Q a) w).symm]
    rw [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      show star (caponBeamformer Q a) ⬝ᵥ M.mulVec (caponBeamformer Q a) =
        (star a ⬝ᵥ M⁻¹.mulVec a)⁻¹ by rw [hMw0, dotProduct_smul, smul_eq_mul, hw0, mul_one],
      show star (caponBeamformer Q a) ⬝ᵥ M.mulVec u = 0 by
        rw [Matrix.dotProduct_mulVec, ← Matrix.conjTranspose_conjTranspose M,
          ← Matrix.star_mulVec, hM.isHermitian.eq, hMw0, star_smul, smul_dotProduct,
          smul_eq_mul, hau, mul_zero],
      show star u ⬝ᵥ M.mulVec (caponBeamformer Q a) = 0 by
        rw [hMw0, dotProduct_smul, smul_eq_mul, hua, mul_zero]]
    ring
  rw [dotProduct_mulVec_star_eq Q w, dotProduct_mulVec_star_eq Q u, hquad, map_add]; congr 1
  rw [show (star a ⬝ᵥ M⁻¹.mulVec a) = ((RCLike.re (star a ⬝ᵥ M⁻¹.mulVec a) : ℝ) : ℂ) from
    Complex.ext rfl (by simp [hc_im]), ← Complex.ofReal_inv]; rfl

/-- Uniqueness of the Capon / LCMV minimizer `caponBeamformer Q a` under positive definite `Q`. -/
theorem caponQuadForm_eq_inv_re_iff {N_R : ℕ} {Q : Matrix (Fin N_R) (Fin N_R) ℂ}
    (hQ : Q.PosDef) {a : Fin N_R → ℂ} (ha : a ≠ 0) {w : Fin N_R → ℂ} (hw : star w ⬝ᵥ a = 1) :
    RCLike.re (w ⬝ᵥ Q.mulVec (star w)) = (RCLike.re (star a ⬝ᵥ (Qᵀ)⁻¹.mulVec a))⁻¹ ↔
      w = caponBeamformer Q a := by
  constructor
  · intro heq
    rw [caponQuadForm_eq_add_error hQ ha hw, dotProduct_mulVec_star_eq] at heq
    by_contra hne; linarith [hQ.transpose.re_dotProduct_pos (sub_ne_zero.mpr hne)]
  · rintro rfl; rw [caponQuadForm_eq_add_error hQ ha hw]; simp

/-- Global optimality of the Capon beamformer on `{w | wᴴ a = 1}` for positive definite `Q`. -/
theorem isLeast_caponQuadForm {N_R : ℕ} {Q : Matrix (Fin N_R) (Fin N_R) ℂ}
    (hQ : Q.PosDef) {a : Fin N_R → ℂ} (ha : a ≠ 0) :
    IsLeast ((fun w : Fin N_R → ℂ ↦ RCLike.re (w ⬝ᵥ Q.mulVec (star w))) ''
        {w : Fin N_R → ℂ | star w ⬝ᵥ a = 1})
      (RCLike.re (star a ⬝ᵥ (Qᵀ)⁻¹.mulVec a))⁻¹ := by
  refine ⟨⟨caponBeamformer Q a, star_caponBeamformer_dotProduct hQ ha,
    (caponQuadForm_eq_inv_re_iff hQ ha (star_caponBeamformer_dotProduct hQ ha)).mpr rfl⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩; dsimp only
  rw [caponQuadForm_eq_add_error hQ ha hw, dotProduct_mulVec_star_eq]
  exact le_add_of_nonneg_right (hQ.transpose.posSemidef.re_dotProduct_nonneg _)

/-- Specialization of `isLeast_caponQuadForm` to `steeringConstraintSet`. -/
theorem isLeast_caponQuadForm_steeringConstraintSet {N_R : ℕ} [NeZero N_R]
    {Q : Matrix (Fin N_R) (Fin N_R) ℂ} (hQ : Q.PosDef) (wavelength spacing θ : ℝ) :
    IsLeast
      ((fun w : Fin N_R → ℂ ↦ RCLike.re (w ⬝ᵥ Q.mulVec (star w))) ''
        steeringConstraintSet N_R wavelength spacing θ)
      (RCLike.re (star (ulaSteering N_R wavelength spacing θ) ⬝ᵥ
        (Qᵀ)⁻¹.mulVec (ulaSteering N_R wavelength spacing θ)))⁻¹ :=
  isLeast_caponQuadForm hQ (ulaSteering_ne_zero N_R wavelength spacing θ)

/-! ### APES CFO Metric, Closed-Form Channel, and Spatial Zero-Forcing -/

/-- Concentrated APES CFO spectrum metric `(a_R(θ)ᴴ (Q(ν)*)⁻¹ a_R(θ)).re`. -/
noncomputable def apesCfoMetric {N M L N_R : ℕ} (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ)
    (wavelength spacing θ ν : ℝ) : ℝ :=
  RCLike.re (star (ulaSteering N_R wavelength spacing θ) ⬝ᵥ
    ((nullSpaceScm f_c T Ybar Xbar ν)ᵀ)⁻¹.mulVec (ulaSteering N_R wavelength spacing θ))

lemma apesCfoMetric_def {N M L N_R : ℕ} (f_c T : ℝ) (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ)
    (Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ) (wavelength spacing θ ν : ℝ) :
    apesCfoMetric f_c T Ybar Xbar wavelength spacing θ ν =
      RCLike.re (star (ulaSteering N_R wavelength spacing θ) ⬝ᵥ
        ((nullSpaceScm f_c T Ybar Xbar ν)ᵀ)⁻¹.mulVec
          (ulaSteering N_R wavelength spacing θ)) := by rfl

/-- Strict positivity of `apesCfoMetric` when `Q(ν)` is positive definite and `N_R` nonzero. -/
theorem apesCfoMetric_pos {N M L N_R : ℕ} [NeZero N_R] (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ)
    (wavelength spacing θ ν : ℝ) (hQ : (nullSpaceScm f_c T Ybar Xbar ν).PosDef) :
    0 < apesCfoMetric f_c T Ybar Xbar wavelength spacing θ ν :=
  hQ.transpose.inv.re_dotProduct_pos (ulaSteering_ne_zero N_R wavelength spacing θ)

/-- Closed-form APES unstructured time-domain channel matrix `Ĥ` at angle `θ` and CFO `ν`. -/
noncomputable def apesClosedFormChannel {N M L N_R : ℕ} (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ)
    (wavelength spacing θ ν : ℝ) : Matrix (Fin L) (Fin M) ℂ :=
  let a := ulaSteering N_R wavelength spacing θ
  let Qinv := (nullSpaceScm f_c T Ybar Xbar ν)⁻¹
  Matrix.of fun ℓ m ↦ (((a ⬝ᵥ Qinv.mulVec (star a))⁻¹ • ((Xbar m)ᴴ * Xbar m)⁻¹.mulVec
    ((Xbar m)ᴴ.mulVec ((iciMatrix N f_c T ν)ᴴ.mulVec
      ((Ybar m).mulVec (Qinv.mulVec (star a)))))) ℓ)

lemma apesClosedFormChannel_def {N M L N_R : ℕ} (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ)
    (wavelength spacing θ ν : ℝ) :
    apesClosedFormChannel f_c T Ybar Xbar wavelength spacing θ ν = Matrix.of fun ℓ m ↦
      (((ulaSteering N_R wavelength spacing θ ⬝ᵥ (nullSpaceScm f_c T Ybar Xbar ν)⁻¹.mulVec
          (star (ulaSteering N_R wavelength spacing θ)))⁻¹ •
        ((Xbar m)ᴴ * Xbar m)⁻¹.mulVec ((Xbar m)ᴴ.mulVec ((iciMatrix N f_c T ν)ᴴ.mulVec
          ((Ybar m).mulVec ((nullSpaceScm f_c T Ybar Xbar ν)⁻¹.mulVec
            (star (ulaSteering N_R wavelength spacing θ)))))))) ℓ := by rfl

/-- Complex conjugation of the Capon beamformer for any Hermitian matrix `Q`. -/
lemma star_caponBeamformer_of_isHermitian {N_R : ℕ} {Q : Matrix (Fin N_R) (Fin N_R) ℂ}
    (hQ : Q.IsHermitian) (a : Fin N_R → ℂ) :
    star (caponBeamformer Q a) = (a ⬝ᵥ Q⁻¹.mulVec (star a))⁻¹ • (Q⁻¹.mulVec (star a)) := by
  have hQinv_vec : star ((Qᵀ)⁻¹.mulVec a) = Q⁻¹.mulVec (star a) := by
    rw [show Q⁻¹ = (((Qᵀ)⁻¹)ᵀ)ᴴ by
      rw [← Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
        Matrix.conjTranspose_nonsing_inv, hQ.eq]]
    ext i; simp [Matrix.mulVec, dotProduct, star_sum, mul_comm]
  rw [caponBeamformer_def, star_smul, star_inv₀,
    show star (star a ⬝ᵥ (Qᵀ)⁻¹.mulVec a) = a ⬝ᵥ Q⁻¹.mulVec (star a) by
      rw [← hQinv_vec]; simp [dotProduct, star_sum, mul_comm], hQinv_vec]

/-- Equivalence between `apesClosedFormChannel` and `apesChannelEstVec` at the Capon vector. -/
theorem apesClosedFormChannel_eq_apesChannelEstVec {N M L N_R : ℕ} (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ)
    (wavelength spacing θ ν : ℝ) (ℓ : Fin L) (m : Fin M) :
    apesClosedFormChannel f_c T Ybar Xbar wavelength spacing θ ν ℓ m =
      apesChannelEstVec f_c T Ybar Xbar m
        (caponBeamformer (nullSpaceScm f_c T Ybar Xbar ν)
          (ulaSteering N_R wavelength spacing θ)) ν ℓ := by
  rw [apesClosedFormChannel_def, Matrix.of_apply, apesChannelEstVec_def,
    star_caponBeamformer_of_isHermitian (isHermitian_nullSpaceScm f_c T Ybar Xbar ν)]
  simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

/-- Optimal value of `apesObjective` at the Capon beamformer equals `(apesCfoMetric ...)⁻¹`. -/
theorem apesObjective_capon_eq_inv_apesCfoMetric {N M L N_R : ℕ} [NeZero N_R] (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) {Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ}
    (hX : ∀ m : Fin M, IsUnit ((Xbar m)ᴴ * Xbar m)) (wavelength spacing θ ν : ℝ)
    (hQ : (nullSpaceScm f_c T Ybar Xbar ν).PosDef) :
    apesObjective f_c T Ybar Xbar
        (caponBeamformer (nullSpaceScm f_c T Ybar Xbar ν)
          (ulaSteering N_R wavelength spacing θ))
        (apesClosedFormChannel f_c T Ybar Xbar wavelength spacing θ ν) ν =
      (apesCfoMetric f_c T Ybar Xbar wavelength spacing θ ν)⁻¹ := by
  rw [show apesClosedFormChannel f_c T Ybar Xbar wavelength spacing θ ν = Matrix.of fun ℓ m ↦
      apesChannelEstVec f_c T Ybar Xbar m (caponBeamformer (nullSpaceScm f_c T Ybar Xbar ν)
        (ulaSteering N_R wavelength spacing θ)) ν ℓ from
      Matrix.ext fun ℓ m ↦ apesClosedFormChannel_eq_apesChannelEstVec f_c T Ybar Xbar _ _ _ _ ℓ m,
    apesObjective_channelEst f_c T Ybar hX, apesCfoMetric_def]
  exact (caponQuadForm_eq_inv_re_iff hQ (ulaSteering_ne_zero N_R wavelength spacing θ)
    (star_caponBeamformer_dotProduct hQ (ulaSteering_ne_zero N_R wavelength spacing θ))).mpr rfl

/-- Minimizing the concentrated APES objective over `ν ∈ S`, `w ∈ steeringConstraintSet`, and
`H` is equivalent to maximizing `apesCfoMetric` over `ν ∈ S`. -/
theorem apesObjective_min_iff_apesCfoMetric_max {N M L N_R : ℕ} [NeZero N_R] (f_c T : ℝ)
    (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) {Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ}
    (hX : ∀ m : Fin M, IsUnit ((Xbar m)ᴴ * Xbar m)) (wavelength spacing θ : ℝ) {S : Set ℝ}
    (hQ : ∀ ν ∈ S, (nullSpaceScm f_c T Ybar Xbar ν).PosDef) {ν₀ : ℝ} (hν₀ : ν₀ ∈ S) :
    (∀ ν ∈ S, apesCfoMetric f_c T Ybar Xbar wavelength spacing θ ν ≤
        apesCfoMetric f_c T Ybar Xbar wavelength spacing θ ν₀) ↔
      ∀ ν ∈ S, ∀ w ∈ steeringConstraintSet N_R wavelength spacing θ,
        ∀ H : Matrix (Fin L) (Fin M) ℂ,
          apesObjective f_c T Ybar Xbar
              (caponBeamformer (nullSpaceScm f_c T Ybar Xbar ν₀)
                (ulaSteering N_R wavelength spacing θ))
              (apesClosedFormChannel f_c T Ybar Xbar wavelength spacing θ ν₀) ν₀ ≤
            apesObjective f_c T Ybar Xbar w H ν := by
  have hval : ∀ ν ∈ S, apesObjective f_c T Ybar Xbar
      (caponBeamformer (nullSpaceScm f_c T Ybar Xbar ν) (ulaSteering N_R wavelength spacing θ))
      (apesClosedFormChannel f_c T Ybar Xbar wavelength spacing θ ν) ν =
      (apesCfoMetric f_c T Ybar Xbar wavelength spacing θ ν)⁻¹ := fun ν hν ↦
    apesObjective_capon_eq_inv_apesCfoMetric f_c T Ybar hX wavelength spacing θ ν (hQ ν hν)
  constructor
  · intro hmax ν hν w hw H; rw [hval ν₀ hν₀]
    exact (inv_anti₀ (apesCfoMetric_pos f_c T Ybar Xbar wavelength spacing θ ν (hQ ν hν))
      (hmax ν hν)).trans (((isLeast_caponQuadForm_steeringConstraintSet (hQ ν hν)
      wavelength spacing θ).2 ⟨w, hw, rfl⟩).trans
      ((isLeast_apesObjective_channel f_c T Ybar hX w ν).2 ⟨H, rfl⟩))
  · intro hmin ν hν
    have hopt := hmin ν hν
      (caponBeamformer (nullSpaceScm f_c T Ybar Xbar ν) (ulaSteering N_R wavelength spacing θ))
      (caponBeamformer_mem_steeringConstraintSet (hQ ν hν) wavelength spacing θ)
      (apesClosedFormChannel f_c T Ybar Xbar wavelength spacing θ ν)
    rw [hval ν₀ hν₀, hval ν hν] at hopt
    exact (inv_le_inv₀ (apesCfoMetric_pos f_c T Ybar Xbar wavelength spacing θ ν₀ (hQ ν₀ hν₀))
      (apesCfoMetric_pos f_c T Ybar Xbar wavelength spacing θ ν (hQ ν hν))).mp hopt

/-- Linear independence of `K ≤ N_R` ULA steering vectors whenever their complex phase factors
are pairwise distinct, proved via the Vandermonde determinant. -/
theorem linearIndependent_ulaSteering_of_phase_inj {N_R K : ℕ} (hK : K ≤ N_R)
    (wavelength spacing : ℝ) {θ : Fin K → ℝ}
    (hinj : Function.Injective fun k : Fin K ↦
      Complex.exp (Complex.I * ((2 * Real.pi / wavelength * spacing * Real.sin (θ k) : ℝ) : ℂ))) :
    LinearIndependent ℂ (fun k : Fin K ↦ ulaSteering N_R wavelength spacing (θ k)) := by
  let z : Fin K → ℂ := fun k ↦
    Complex.exp (Complex.I * ((2 * Real.pi / wavelength * spacing * Real.sin (θ k) : ℝ) : ℂ))
  have hunit : IsUnit (Matrix.vandermonde z)ᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr
    (by simpa [z, Matrix.det_transpose] using Matrix.det_vandermonde_ne_zero_iff.mpr hinj)
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmul : (Matrix.vandermonde z)ᵀ.mulVec c = 0 := by
    ext i; have hi := congr_fun hc (Fin.castLE hK i)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply] at hi ⊢
    refine Eq.trans ?_ hi
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm (z k ^ (i : ℕ)) (c k)]; congr 1
    rw [ulaSteering_apply, ← Complex.exp_nat_mul]; congr 1
    simp only [Fin.val_castLE]; push_cast; ring
  exact congr_fun (Matrix.mulVec_injective_of_isUnit hunit
    (hmul.trans (Matrix.mulVec_zero _).symm))

/-- For half-wavelength spacing `d = λ / 2`, distinct angles in `(-π/2, π/2)` yield linearly
independent ULA steering vectors whenever `K ≤ N_R`. -/
theorem linearIndependent_ulaSteering_halfWavelength {N_R K : ℕ} (hK : K ≤ N_R)
    {wavelength : ℝ} (hw : 0 < wavelength) {θ : Fin K → ℝ}
    (hθ_mem : ∀ k : Fin K, θ k ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hθ_inj : Function.Injective θ) :
    LinearIndependent ℂ (fun k : Fin K ↦ ulaSteering N_R wavelength (wavelength / 2) (θ k)) := by
  refine linearIndependent_ulaSteering_of_phase_inj hK wavelength (wavelength / 2) ?_
  intro k₁ k₂ heq
  have h1 : 2 * Real.pi / wavelength * (wavelength / 2) * Real.sin (θ k₁) =
      Real.pi * Real.sin (θ k₁) := by field_simp [hw.ne']
  have h2 : 2 * Real.pi / wavelength * (wavelength / 2) * Real.sin (θ k₂) =
      Real.pi * Real.sin (θ k₂) := by field_simp [hw.ne']
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (show Complex.exp (Complex.I * ((Real.pi * Real.sin (θ k₁) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((Real.pi * Real.sin (θ k₂) : ℝ) : ℂ)) by
      rw [← h1, ← h2]; exact heq)
  have him := congr_arg Complex.im hm
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, add_zero, zero_mul, one_mul, Complex.intCast_re,
    Complex.intCast_im, Complex.re_ofNat] at him
  have hpi : Real.pi * Real.sin (θ k₁) =
      Real.pi * Real.sin (θ k₂) + (m : ℝ) * (2 * Real.pi) := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using him
  have hsin_eq : Real.sin (θ k₁) - Real.sin (θ k₂) = 2 * (m : ℝ) :=
    mul_left_cancel₀ Real.pi_pos.ne' (by linarith)
  have hs_range : ∀ k : Fin K, Real.sin (θ k) ∈ Set.Ioo (-1 : ℝ) 1 := fun k ↦ by
    have hk := hθ_mem k; have hpi2 : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    exact ⟨by simpa using Real.strictMonoOn_sin ⟨le_rfl, hpi2⟩ ⟨hk.1.le, hk.2.le⟩ hk.1,
      by simpa using Real.strictMonoOn_sin ⟨hk.1.le, hk.2.le⟩ ⟨hpi2, le_rfl⟩ hk.2⟩
  have hm0 : m = 0 := by
    have : (-1 : ℤ) < m := by exact_mod_cast (by
      linarith [(hs_range k₁).1, (hs_range k₂).2, hsin_eq] : (-1 : ℝ) < m)
    have : m < (1 : ℤ) := by exact_mod_cast (by
      linarith [(hs_range k₁).2, (hs_range k₂).1, hsin_eq] : (m : ℝ) < 1)
    omega
  exact hθ_inj (Real.strictMonoOn_sin.injOn ⟨(hθ_mem k₁).1.le, (hθ_mem k₁).2.le⟩
    ⟨(hθ_mem k₂).1.le, (hθ_mem k₂).2.le⟩
    (by linarith [hsin_eq, show (m : ℝ) = 0 by exact_mod_cast hm0]))

/-- Existence of a zero-forcing distortionless beamformer steered to target `k₀` and orthogonal
to all interfering targets `k ≠ k₀` whenever ULA steering vectors are linearly independent. -/
theorem exists_zeroForcing_beamformer {N_R K : ℕ} (wavelength spacing : ℝ) {θ : Fin K → ℝ}
    (hli : LinearIndependent ℂ (fun k : Fin K ↦ ulaSteering N_R wavelength spacing (θ k)))
    (k₀ : Fin K) :
    ∃ w ∈ steeringConstraintSet N_R wavelength spacing (θ k₀),
      ∀ k : Fin K, k ≠ k₀ → star w ⬝ᵥ ulaSteering N_R wavelength spacing (θ k) = 0 := by
  let E := EuclideanSpace ℂ (Fin N_R)
  let v : Fin K → E := fun k ↦ WithLp.toLp 2 (ulaSteering N_R wavelength spacing (θ k))
  let S : Submodule ℂ E := Submodule.span ℂ (Set.range fun k : {k : Fin K // k ≠ k₀} ↦ v k.1)
  have hx0_notMem : v k₀ ∉ S := by
    intro hx0; rw [Submodule.mem_span_range_iff_exists_fun] at hx0; obtain ⟨f, hf⟩ := hx0
    let g : Fin K → ℂ := fun k ↦ if h : k = k₀ then -1 else f ⟨k, h⟩
    have hf_raw : (∑ j : {k : Fin K // k ≠ k₀}, f j •
          ulaSteering N_R wavelength spacing (θ j.1)) =
        ulaSteering N_R wavelength spacing (θ k₀) := by
      have hf' : ∑ j : {k : Fin K // k ≠ k₀}, f j • v j.1 = v k₀ := by
        simpa [Finsupp.sum_fintype] using hf
      simpa [v] using congr_arg (WithLp.linearEquiv 2 ℂ (Fin N_R → ℂ)) hf'
    have herase : ∑ k ∈ Finset.univ.erase k₀, g k • ulaSteering N_R wavelength spacing (θ k) =
        ∑ j : {k : Fin K // k ≠ k₀}, f j • ulaSteering N_R wavelength spacing (θ j.1) := by
      rw [Finset.sum_subtype (Finset.univ.erase k₀) (p := (· ≠ k₀)) (fun _ ↦ by simp)]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [g, j.2]
    have hsum : ∑ k : Fin K, g k • ulaSteering N_R wavelength spacing (θ k) = 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀), herase, hf_raw]; simp [g]
    have hzero := Fintype.linearIndependent_iff.mp hli g hsum k₀; simp [g] at hzero
  have : CompleteSpace S := FiniteDimensional.completeSpace ℂ S
  obtain ⟨p, hpS, hu_orth⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := S) (v k₀)
  set u : E := v k₀ - p
  have hu_raw_ne : u.ofLp ≠ 0 := fun h0 ↦ hx0_notMem <| by
    have : v k₀ = p := sub_eq_zero.mp (by ext i; exact congr_fun h0 i); simpa [this] using hpS
  have hnorm_ne : (vecNormSq u.ofLp : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mt vecNormSq_eq_zero_iff.mp hu_raw_ne)
  have hu_orth_mem : ∀ y ∈ S, inner ℂ u y = 0 := (Submodule.mem_orthogonal' S u).mp hu_orth
  have hinner_eq : ∀ k : Fin K,
      inner ℂ u (v k) = star u.ofLp ⬝ᵥ ulaSteering N_R wavelength spacing (θ k) := fun k ↦ by
    rw [dotProduct_comm]; simpa [v] using EuclideanSpace.inner_eq_star_dotProduct u (v k)
  have hu_inner_x0 : inner ℂ u (v k₀) = (vecNormSq u.ofLp : ℂ) := by
    conv_lhs => rw [(add_sub_cancel p (v k₀)).symm]
    rw [inner_add_right, hu_orth_mem p hpS, zero_add]
    calc inner ℂ u u = star u.ofLp ⬝ᵥ u.ofLp := by
          simpa [dotProduct_comm] using (EuclideanSpace.inner_eq_star_dotProduct u u)
      _ = (vecNormSq u.ofLp : ℂ) := star_dotProduct_self_eq_vecNormSq u.ofLp
  refine ⟨(vecNormSq u.ofLp : ℂ)⁻¹ • u.ofLp, ?_, ?_⟩
  · rw [mem_steeringConstraintSet_iff]
    simp only [star_smul, smul_dotProduct, smul_eq_mul, star_inv₀, Complex.star_def,
      Complex.conj_ofReal, ← hinner_eq k₀, hu_inner_x0, inv_mul_cancel₀ hnorm_ne]
  · intro k hk
    simp only [star_smul, smul_dotProduct, smul_eq_mul, ← hinner_eq k,
      hu_orth_mem (v k) (Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩), mul_zero]

/-- Exact noiseless multi-target APES recovery via spatial zero-forcing: for linearly independent
target steering vectors, a zero-forcing beamformer achieves `apesObjective = 0` at `ν k₀` and
recovers target `k₀`'s unstructured `L`-tap channel vector `h_m` on the nose. -/
theorem exists_zeroForcing_beamformer_apesRecovery {N M L N_T N_R K : ℕ} [NeZero N]
    (hL : L ≤ N) (wavelength spacing f_c Δf T T_sym : ℝ) (f_T : Fin N_T → ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (hx : ∀ n m, X n m ≠ 0) (α : Fin K → ℂ) (τ ν θ : Fin K → ℝ)
    (hli : LinearIndependent ℂ (fun k : Fin K ↦ ulaSteering N_R wavelength spacing (θ k)))
    (k₀ : Fin K) (H₀ : Matrix (Fin L) (Fin M) ℂ)
    (hH₀ : dftSubmatrix N L hL * H₀ =
      (α k₀ * (ulaSteering N_T wavelength spacing (θ k₀) ⬝ᵥ f_T)) •
        outerProd (delaySteering N Δf (τ k₀)) (dopplerSteering M f_c T_sym (ν k₀))) :
    let Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ :=
      fun m ↦ spaceFastTimeSlice wavelength spacing f_c Δf T T_sym f_T X α τ ν θ 0 m
    let Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ :=
      fun m ↦ transformedPilotMatrix N L hL (fun n : Fin N ↦ X n m)
    ∃ w ∈ steeringConstraintSet N_R wavelength spacing (θ k₀),
      (∀ k : Fin K, k ≠ k₀ → star w ⬝ᵥ ulaSteering N_R wavelength spacing (θ k) = 0) ∧
      apesObjective f_c T Ybar Xbar w H₀ (ν k₀) = 0 ∧
      (∀ m : Fin M, apesChannelEstVec f_c T Ybar Xbar m w (ν k₀) = fun ℓ : Fin L ↦ H₀ ℓ m) := by
  intro Ybar Xbar
  obtain ⟨w, hw_mem, hw_zf⟩ := exists_zeroForcing_beamformer wavelength spacing hli k₀
  have hXbar : ∀ m : Fin M, IsUnit ((Xbar m)ᴴ * Xbar m) := fun m ↦
    isUnit_conjTranspose_mul_transformedPilotMatrix hL (fun n ↦ hx n m)
  have hcol_eq : ∀ m : Fin M, (dftSubmatrix N L hL).mulVec (fun ℓ : Fin L ↦ H₀ ℓ m) =
      (α k₀ * (ulaSteering N_T wavelength spacing (θ k₀) ⬝ᵥ f_T) *
        star (dopplerSteering M f_c T_sym (ν k₀) m)) • delaySteering N Δf (τ k₀) := fun m ↦ by
    ext n; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, outerProd_apply, mul_assoc,
      mul_left_comm, mul_comm] using congr_fun (congr_fun hH₀ n) m
  have hy_eq : ∀ m : Fin M, (Ybar m).mulVec (star w) =
      (iciMatrix N f_c T (ν k₀) * Xbar m).mulVec (fun ℓ : Fin L ↦ H₀ ℓ m) := by
    intro m; rw [show Ybar m = spaceFastTimeSlice wavelength spacing f_c Δf T T_sym f_T X α τ ν θ
      0 m from rfl, spaceFastTimeSlice_def, Pi.zero_apply, add_zero, Matrix.sum_mulVec]
    have hterm : ∀ k : Fin K,
        ((α k * (ulaSteering N_T wavelength spacing (θ k) ⬝ᵥ f_T) *
          star (dopplerSteering M f_c T_sym (ν k) m)) • unconjOuterProd
            ((iciMatrix N f_c T (ν k) * (Matrix.dftMatrix N)ᴴ *
              Matrix.diagonal (fun n : Fin N ↦ X n m)).mulVec (delaySteering N Δf (τ k)))
            (ulaSteering N_R wavelength spacing (θ k))).mulVec (star w) =
        if k = k₀ then (iciMatrix N f_c T (ν k₀) * Xbar m).mulVec (fun ℓ : Fin L ↦ H₀ ℓ m)
        else 0 := fun k ↦ by
      rw [Matrix.smul_mulVec, unconjOuterProd_mulVec,
        dotProduct_comm (ulaSteering N_R wavelength spacing (θ k)) (star w)]
      by_cases hk : k = k₀
      · subst hk; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          (mem_steeringConstraintSet_iff _ _ _ _ _).mp hw_mem, one_smul]
        simp only [Xbar, transformedPilotMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
          hcol_eq m, Matrix.mulVec_smul, mul_assoc, mul_left_comm, mul_comm]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), hw_zf k hk, zero_smul, smul_zero]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine ⟨w, hw_mem, hw_zf, ?_, ?_⟩
  · rw [apesObjective_def]
    exact Finset.sum_eq_zero fun m _ ↦ by rw [hy_eq m, sub_self, vecNormSq_zero]
  · intro m; rw [apesChannelEstVec_def, hy_eq m]
    have hinv : ((Xbar m)ᴴ * Xbar m)⁻¹ * ((Xbar m)ᴴ * Xbar m) = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hXbar m))
    rw [show (iciMatrix N f_c T (ν k₀))ᴴ.mulVec
        ((iciMatrix N f_c T (ν k₀) * Xbar m).mulVec (fun ℓ ↦ H₀ ℓ m)) =
        (Xbar m).mulVec (fun ℓ ↦ H₀ ℓ m) by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, conjTranspose_iciMatrix_mul_self,
        Matrix.one_mul]]
    simp only [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]

/-! ### Step 3(a): Rank-One 2D-FFT Delay-Doppler Least-Squares Recovery -/

/-- Delay-Doppler matched-filter correlation `b(τ)ᴴ H_FS c(ν)` on `H_FS ∈ ℂ^{N × M}`. -/
noncomputable def delayDopplerCorrelation {N M : ℕ} (Δf f_c T_sym : ℝ)
    (H_FS : Matrix (Fin N) (Fin M) ℂ) (τ ν : ℝ) : ℂ :=
  star (delaySteering N Δf τ) ⬝ᵥ H_FS.mulVec (dopplerSteering M f_c T_sym ν)

lemma delayDopplerCorrelation_def {N M : ℕ} (Δf f_c T_sym : ℝ) (H_FS : Matrix (Fin N) (Fin M) ℂ)
    (τ ν : ℝ) : delayDopplerCorrelation Δf f_c T_sym H_FS τ ν =
      star (delaySteering N Δf τ) ⬝ᵥ H_FS.mulVec (dopplerSteering M f_c T_sym ν) := by rfl

/-- Closed-form least-squares complex channel gain estimator `b(τ)ᴴ H_FS c(ν) / (N M)`. -/
noncomputable def delayDopplerGainEst {N M : ℕ} (Δf f_c T_sym : ℝ)
    (H_FS : Matrix (Fin N) (Fin M) ℂ) (τ ν : ℝ) : ℂ :=
  delayDopplerCorrelation Δf f_c T_sym H_FS τ ν / ((N : ℂ) * (M : ℂ))

lemma delayDopplerGainEst_def {N M : ℕ} (Δf f_c T_sym : ℝ) (H_FS : Matrix (Fin N) (Fin M) ℂ)
    (τ ν : ℝ) : delayDopplerGainEst Δf f_c T_sym H_FS τ ν =
      delayDopplerCorrelation Δf f_c T_sym H_FS τ ν / ((N : ℂ) * (M : ℂ)) := by rfl

/-- Rank-one delay-Doppler least-squares objective `‖H_FS - ᾱ b(τ) c(ν)ᴴ‖_F²`. -/
noncomputable def delayDopplerLsObjective {N M : ℕ} (Δf f_c T_sym : ℝ)
    (H_FS : Matrix (Fin N) (Fin M) ℂ) (α_bar : ℂ) (τ ν : ℝ) : ℝ :=
  frobNormSq (H_FS - α_bar • outerProd (delaySteering N Δf τ) (dopplerSteering M f_c T_sym ν))

lemma delayDopplerLsObjective_def {N M : ℕ} (Δf f_c T_sym : ℝ) (H_FS : Matrix (Fin N) (Fin M) ℂ)
    (α_bar : ℂ) (τ ν : ℝ) : delayDopplerLsObjective Δf f_c T_sym H_FS α_bar τ ν = frobNormSq
      (H_FS - α_bar • outerProd (delaySteering N Δf τ) (dopplerSteering M f_c T_sym ν)) := by rfl

theorem delayDopplerLsObjective_nonneg {N M : ℕ} (Δf f_c T_sym : ℝ)
    (H_FS : Matrix (Fin N) (Fin M) ℂ) (α_bar : ℂ) (τ ν : ℝ) :
    0 ≤ delayDopplerLsObjective Δf f_c T_sym H_FS α_bar τ ν := frobNormSq_nonneg _

private lemma norm_sq_sub_complex (z₁ z₂ : ℂ) :
    ‖z₁ - z₂‖ ^ 2 = ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 - 2 * (star z₂ * z₁).re := by
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z ↦ by
    change _ = (z * (starRingEnd ℂ) z).re
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hsq (z₁ - z₂), hsq z₁, hsq z₂, star_sub, show (z₁ - z₂) * (star z₁ - star z₂) =
    z₁ * star z₁ + z₂ * star z₂ - (z₁ * star z₂ + z₂ * star z₁) by ring, Complex.sub_re,
    Complex.add_re, Complex.add_re, mul_comm z₁ (star z₂),
    show (z₂ * star z₁).re = (star z₂ * z₁).re by rw [← Complex.conj_re (z₂ * star z₁)]; simp]
  ring

/-- Exact Frobenius square-completion identity concentrating `delayDopplerLsObjective` around
`delayDopplerGainEst`. -/
theorem frobNormSq_sub_smul_delayDoppler_outerProd {N M : ℕ} [NeZero N] [NeZero M]
    (Δf f_c T_sym : ℝ) (H_FS : Matrix (Fin N) (Fin M) ℂ) (α_bar : ℂ) (τ ν : ℝ) :
    frobNormSq (H_FS - α_bar • outerProd (delaySteering N Δf τ) (dopplerSteering M f_c T_sym ν)) =
      frobNormSq H_FS -
        ‖delayDopplerCorrelation Δf f_c T_sym H_FS τ ν‖ ^ 2 / ((N : ℝ) * (M : ℝ)) +
        ((N : ℝ) * (M : ℝ)) *
          ‖α_bar - delayDopplerGainEst Δf f_c T_sym H_FS τ ν‖ ^ 2 := by
  set b := delaySteering N Δf τ; set c := dopplerSteering M f_c T_sym ν
  set s := delayDopplerCorrelation Δf f_c T_sym H_FS τ ν; set d : ℝ := (N : ℝ) * (M : ℝ)
  have hd_pos : 0 < d := mul_pos (Nat.cast_pos.mpr (NeZero.pos N))
    (Nat.cast_pos.mpr (NeZero.pos M))
  have hcorr : ∑ i : Fin N, ∑ j : Fin M, star (α_bar * (b i * star (c j))) * H_FS i j =
      star α_bar * s := by
    simp only [b, c, s, star_mul', star_star, delayDopplerCorrelation_def, dotProduct,
      Pi.star_apply, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hlhs : frobNormSq (H_FS - α_bar • outerProd b c) =
      frobNormSq H_FS + d * ‖α_bar‖ ^ 2 - 2 * (star α_bar * s).re := by
    simp only [frobNormSq_def, Matrix.sub_apply, Matrix.smul_apply, outerProd_apply, smul_eq_mul,
      norm_sq_sub_complex, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [show ∑ i : Fin N, ∑ j : Fin M, ‖α_bar * (b i * star (c j))‖ ^ 2 = d * ‖α_bar‖ ^ 2 by
        simp only [norm_mul, norm_star, b, c, norm_delaySteering_apply,
          norm_dopplerSteering_apply, mul_one, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, d]; ring,
      show ∑ i : Fin N, ∑ j : Fin M, 2 * (star (α_bar * (b i * star (c j))) * H_FS i j).re =
          2 * (star α_bar * s).re by simp only [← Finset.mul_sum, ← Complex.re_sum, hcorr]]
  have hrhs_term : d * ‖α_bar - s / (d : ℂ)‖ ^ 2 =
      d * ‖α_bar‖ ^ 2 + ‖s‖ ^ 2 / d - 2 * (star α_bar * s).re := by
    rw [norm_sq_sub_complex, show ‖s / (d : ℂ)‖ ^ 2 = ‖s‖ ^ 2 / d ^ 2 by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hd_pos.le, div_pow],
      show (star (s / (d : ℂ)) * α_bar).re = (star α_bar * s).re / d by simp; ring]
    field_simp [hd_pos.ne']
  rw [hlhs, delayDopplerGainEst_def, show ((N : ℂ) * (M : ℂ)) = (d : ℂ) by simp [d]]
  dsimp only [s, d] at hrhs_term ⊢; rw [hrhs_term]; ring

/-- For fixed `τ` and `ν`, `delayDopplerLsObjective` achieves its minimum at
`delayDopplerGainEst`. -/
theorem isLeast_delayDopplerLsObjective_gain {N M : ℕ} [NeZero N] [NeZero M]
    (Δf f_c T_sym : ℝ) (H_FS : Matrix (Fin N) (Fin M) ℂ) (τ ν : ℝ) :
    IsLeast
      (Set.range fun α_bar : ℂ ↦ delayDopplerLsObjective Δf f_c T_sym H_FS α_bar τ ν)
      (frobNormSq H_FS -
        ‖delayDopplerCorrelation Δf f_c T_sym H_FS τ ν‖ ^ 2 / ((N : ℝ) * (M : ℝ))) := by
  refine ⟨⟨delayDopplerGainEst Δf f_c T_sym H_FS τ ν, ?_⟩, ?_⟩
  · dsimp only; rw [delayDopplerLsObjective_def, frobNormSq_sub_smul_delayDoppler_outerProd]; simp
  · rintro _ ⟨α_bar, rfl⟩; dsimp only
    rw [delayDopplerLsObjective_def, frobNormSq_sub_smul_delayDoppler_outerProd]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _))

/-- Minimizing the rank-one delay-Doppler LS objective over `S ⊆ ℝ × ℝ` is equivalent to
maximizing `‖delayDopplerCorrelation‖` over `S`. -/
theorem delayDopplerLsObjective_min_iff_correlation_max {N M : ℕ} [NeZero N] [NeZero M]
    (Δf f_c T_sym : ℝ) (H_FS : Matrix (Fin N) (Fin M) ℂ) {S : Set (ℝ × ℝ)} (p₀ : ℝ × ℝ) :
    (∀ p ∈ S, ‖delayDopplerCorrelation Δf f_c T_sym H_FS p.1 p.2‖ ≤
        ‖delayDopplerCorrelation Δf f_c T_sym H_FS p₀.1 p₀.2‖) ↔
      ∀ p ∈ S, ∀ α_bar : ℂ,
        delayDopplerLsObjective Δf f_c T_sym H_FS
            (delayDopplerGainEst Δf f_c T_sym H_FS p₀.1 p₀.2) p₀.1 p₀.2 ≤
          delayDopplerLsObjective Δf f_c T_sym H_FS α_bar p.1 p.2 := by
  have hd_pos : (0 : ℝ) < (N : ℝ) * (M : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (NeZero.pos N)) (Nat.cast_pos.mpr (NeZero.pos M))
  have hopt_val : ∀ q : ℝ × ℝ, delayDopplerLsObjective Δf f_c T_sym H_FS
      (delayDopplerGainEst Δf f_c T_sym H_FS q.1 q.2) q.1 q.2 = frobNormSq H_FS -
      ‖delayDopplerCorrelation Δf f_c T_sym H_FS q.1 q.2‖ ^ 2 / ((N : ℝ) * (M : ℝ)) := fun q ↦ by
    rw [delayDopplerLsObjective_def, frobNormSq_sub_smul_delayDoppler_outerProd]; simp
  constructor
  · intro hmax p hp α_bar
    have hlow := (isLeast_delayDopplerLsObjective_gain Δf f_c T_sym H_FS p.1 p.2).2 ⟨α_bar, rfl⟩
    have hdiv := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hmax p hp) 2) hd_pos.le
    rw [hopt_val p₀]; linarith
  · intro hmin p hp
    have h1 := hmin p hp (delayDopplerGainEst Δf f_c T_sym H_FS p.1 p.2)
    rw [hopt_val p₀, hopt_val p] at h1
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((div_le_div_iff_of_pos_right hd_pos).mp (by linarith))

/-- On the uniform grid `τ_p = p / (N Δf)`, `ν_q = q / (M f_c T_sym)`, the correlation
`b(τ_p)ᴴ H_FS c(ν_q)` equals `√(N M) * (F_Nᴴ H_FS F_M)_{p,q}`. -/
theorem delayDopplerCorrelation_grid_eq_twoDimDft {N M : ℕ} [NeZero N] [NeZero M]
    {Δf f_c T_sym : ℝ} (hΔf : Δf ≠ 0) (hfc : f_c ≠ 0) (hTsym : T_sym ≠ 0)
    (H_FS : Matrix (Fin N) (Fin M) ℂ) (p : Fin N) (q : Fin M) :
    delayDopplerCorrelation Δf f_c T_sym H_FS
        ((p : ℝ) / ((N : ℝ) * Δf)) ((q : ℝ) / ((M : ℝ) * f_c * T_sym)) =
      (Real.sqrt ((N : ℝ) * (M : ℝ)) : ℂ) *
        (((Matrix.dftMatrix N)ᴴ * H_FS * Matrix.dftMatrix M) p q) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hN_sqrt : (Real.sqrt N : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.mpr hN_pos
  have hM_sqrt : (Real.sqrt M : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.mpr hM_pos
  have hb : ∀ n : Fin N, star (delaySteering N Δf ((p : ℝ) / ((N : ℝ) * Δf)) n) =
      (Real.sqrt N : ℂ) * ((Matrix.dftMatrix N)ᴴ p n) := fun n ↦ by
    rw [delaySteering_apply, Matrix.conjTranspose_apply, Matrix.dftMatrix_apply]
    change (starRingEnd ℂ) (Complex.exp (-Complex.I *
      ((2 * Real.pi * (n : ℝ) * Δf * ((p : ℝ) / ((N : ℝ) * Δf)) : ℝ) : ℂ))) =
      (Real.sqrt N : ℂ) * (starRingEnd ℂ) (((Real.sqrt N : ℂ)⁻¹) *
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (p : ℂ) / (N : ℂ)))
    rw [map_mul, map_inv₀, Complex.conj_ofReal, ← mul_assoc, mul_inv_cancel₀ hN_sqrt, one_mul,
      ← Complex.exp_conj, ← Complex.exp_conj]; congr 1
    simp only [map_neg, map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal,
      Complex.conj_natCast, map_ofNat]
    rw [show 2 * Real.pi * (n : ℝ) * Δf * ((p : ℝ) / ((N : ℝ) * Δf)) =
      2 * Real.pi * (n : ℝ) * (p : ℝ) / (N : ℝ) by field_simp [hΔf, hN_pos.ne']]
    push_cast; ring
  have hc : ∀ m : Fin M, dopplerSteering M f_c T_sym ((q : ℝ) / ((M : ℝ) * f_c * T_sym)) m =
      (Real.sqrt M : ℂ) * Matrix.dftMatrix M m q := fun m ↦ by
    rw [dopplerSteering_apply, Matrix.dftMatrix_apply, ← mul_assoc, mul_inv_cancel₀ hM_sqrt,
      one_mul]; congr 1
    rw [show 2 * Real.pi * f_c * (m : ℝ) * T_sym * ((q : ℝ) / ((M : ℝ) * f_c * T_sym)) =
      2 * Real.pi * (m : ℝ) * (q : ℝ) / (M : ℝ) by field_simp [hfc, hTsym, hM_pos.ne']]
    push_cast; ring
  rw [delayDopplerCorrelation_def, Real.sqrt_mul hN_pos.le, Complex.ofReal_mul]
  simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.mul_apply, hb, hc,
    Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring

/-- Single-target delay-Doppler correlation upper bound and exact recovery at `(τ₀, ν₀)` when
`H_FS = ᾱ b(τ₀) c(ν₀)ᴴ`. -/
theorem singleTarget_delayDoppler_recovery {N M : ℕ} [NeZero N] [NeZero M]
    (Δf f_c T_sym : ℝ) (α_bar : ℂ) (τ₀ ν₀ : ℝ) :
    let H_FS := α_bar • outerProd (delaySteering N Δf τ₀) (dopplerSteering M f_c T_sym ν₀)
    (∀ τ ν : ℝ, ‖delayDopplerCorrelation Δf f_c T_sym H_FS τ ν‖ ≤
        (N : ℝ) * (M : ℝ) * ‖α_bar‖) ∧
      ‖delayDopplerCorrelation Δf f_c T_sym H_FS τ₀ ν₀‖ = (N : ℝ) * (M : ℝ) * ‖α_bar‖ ∧
      delayDopplerGainEst Δf f_c T_sym H_FS τ₀ ν₀ = α_bar ∧
      delayDopplerLsObjective Δf f_c T_sym H_FS α_bar τ₀ ν₀ = 0 := by
  intro H_FS
  have hcorr : ∀ τ ν : ℝ, delayDopplerCorrelation Δf f_c T_sym H_FS τ ν =
      α_bar * (star (delaySteering N Δf τ) ⬝ᵥ delaySteering N Δf τ₀) *
        (star (dopplerSteering M f_c T_sym ν₀) ⬝ᵥ dopplerSteering M f_c T_sym ν) := fun τ ν ↦ by
    rw [delayDopplerCorrelation_def, Matrix.smul_mulVec, outerProd_mulVec, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  have hself : delayDopplerCorrelation Δf f_c T_sym H_FS τ₀ ν₀ =
      α_bar * ((N : ℂ) * (M : ℂ)) := by
    rw [hcorr τ₀ ν₀, star_dotProduct_delaySteering, star_dotProduct_dopplerSteering, mul_assoc]
  refine ⟨fun τ ν ↦ ?_, ?_, ?_, ?_⟩
  · rw [hcorr τ ν, norm_mul, norm_mul]
    have hb_le : ‖star (delaySteering N Δf τ) ⬝ᵥ delaySteering N Δf τ₀‖ ≤ (N : ℝ) :=
      (norm_sum_le _ _).trans_eq <| by simp only [norm_mul, Pi.star_apply, norm_star,
        norm_delaySteering_apply, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have hc_le : ‖star (dopplerSteering M f_c T_sym ν₀) ⬝ᵥ dopplerSteering M f_c T_sym ν‖ ≤
        (M : ℝ) := (norm_sum_le _ _).trans_eq <| by simp only [norm_mul, Pi.star_apply,
      norm_star, norm_dopplerSteering_apply, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    calc ‖α_bar‖ * ‖star (delaySteering N Δf τ) ⬝ᵥ delaySteering N Δf τ₀‖ *
            ‖star (dopplerSteering M f_c T_sym ν₀) ⬝ᵥ dopplerSteering M f_c T_sym ν‖
        ≤ ‖α_bar‖ * (N : ℝ) * (M : ℝ) := by gcongr
      _ = (N : ℝ) * (M : ℝ) * ‖α_bar‖ := by ring
  · rw [hself, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]; ring
  · rw [delayDopplerGainEst_def, hself, mul_div_cancel_right₀ _
      (mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N)) (Nat.cast_ne_zero.mpr (NeZero.ne M)))]
  · rw [delayDopplerLsObjective_def, sub_self, frobNormSq_def]; simp

/-! ### Step 3(b): Doppler Ambiguity Resolution and 4D ICI Resolvability -/

/-- Maximum unambiguous normalized CFO `ν_max^{cfo} = N / (2 f_c T)` resolvable via `D(ν)`. -/
noncomputable def maxUnambiguousCfo (N : ℕ) (f_c T : ℝ) : ℝ := (N : ℝ) / (2 * f_c * T)

lemma maxUnambiguousCfo_def (N : ℕ) (f_c T : ℝ) :
    maxUnambiguousCfo N f_c T = (N : ℝ) / (2 * f_c * T) := by rfl

/-- Maximum unambiguous slow-time normalized Doppler `ν_max = 1 / (2 f_c T_sym)` via `c(ν)`. -/
noncomputable def maxUnambiguousDoppler (f_c T_sym : ℝ) : ℝ := 1 / (2 * f_c * T_sym)

lemma maxUnambiguousDoppler_def (f_c T_sym : ℝ) :
    maxUnambiguousDoppler f_c T_sym = 1 / (2 * f_c * T_sym) := by rfl

/-- Expansion factor `ν_max^{cfo} / ν_max = N T_sym / T`. -/
theorem cfoRatio_eq (N : ℕ) {f_c T T_sym : ℝ} (hfc : f_c ≠ 0) (hT : T ≠ 0)
    (hTsym : T_sym ≠ 0) :
    maxUnambiguousCfo N f_c T / maxUnambiguousDoppler f_c T_sym = (N : ℝ) * (T_sym / T) := by
  rw [maxUnambiguousCfo_def, maxUnambiguousDoppler_def]; field_simp [hfc, hT, hTsym]

/-- Exact periodicity of `c(ν)` under integer multiples of `2 ν_max = 1 / (f_c T_sym)`. -/
theorem dopplerSteering_add_int_period (M : ℕ) {f_c T_sym : ℝ} (hfc : f_c ≠ 0)
    (hTsym : T_sym ≠ 0) (ν : ℝ) (k : ℤ) :
    dopplerSteering M f_c T_sym (ν + 2 * (k : ℝ) * maxUnambiguousDoppler f_c T_sym) =
      dopplerSteering M f_c T_sym ν := by
  ext m; rw [dopplerSteering_apply, dopplerSteering_apply, maxUnambiguousDoppler_def]
  rw [show -Complex.I * ((2 * Real.pi * f_c * (m : ℝ) * T_sym *
        (ν + 2 * (k : ℝ) * (1 / (2 * f_c * T_sym))) : ℝ) : ℂ) =
      -Complex.I * ((2 * Real.pi * f_c * (m : ℝ) * T_sym * ν : ℝ) : ℂ) +
        (((-(m : ℤ) * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) by
    rw [show 2 * Real.pi * f_c * (m : ℝ) * T_sym * (ν + 2 * (k : ℝ) * (1 / (2 * f_c * T_sym))) =
      2 * Real.pi * f_c * (m : ℝ) * T_sym * ν + (m : ℝ) * (k : ℝ) * (2 * Real.pi) by
        field_simp [hfc, hTsym]]; push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Exact characterization of slow-time Doppler aliasing when `2 ≤ M`. -/
theorem dopplerSteering_eq_iff_exists_int {M : ℕ} (hM : 2 ≤ M) {f_c T_sym : ℝ}
    (hfc : f_c ≠ 0) (hTsym : T_sym ≠ 0) (ν₁ ν₂ : ℝ) :
    dopplerSteering M f_c T_sym ν₁ = dopplerSteering M f_c T_sym ν₂ ↔
      ∃ k : ℤ, ν₁ = ν₂ + 2 * (k : ℝ) * maxUnambiguousDoppler f_c T_sym := by
  constructor
  · intro h; have hm1 := congr_fun h ⟨1, by omega⟩
    simp only [dopplerSteering_apply, Nat.cast_one, mul_one] at hm1
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hm1
    have him := congr_arg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.neg_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re,
      Complex.intCast_im, Complex.re_ofNat] at him
    have hdiff : -(2 * Real.pi * f_c * T_sym * ν₁) =
        -(2 * Real.pi * f_c * T_sym * ν₂) + (k : ℝ) * (2 * Real.pi) := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using him
    refine ⟨-k, ?_⟩; rw [maxUnambiguousDoppler_def]; push_cast; field_simp [hfc, hTsym]
    have hsub := mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_pos.ne')
      (show 2 * Real.pi * (f_c * T_sym * (ν₁ - ν₂)) = 2 * Real.pi * (-(k : ℝ)) by linarith)
    linarith
  · rintro ⟨k, rfl⟩; exact dopplerSteering_add_int_period M hfc hTsym ν₂ k

/-- Injectivity of `D(ν)` on `(-ν_max^{cfo}, ν_max^{cfo}]` for `2 ≤ N`, `0 < f_c`, `0 < T`. -/
theorem injOn_iciMatrix_Ioc {N : ℕ} (hN : 2 ≤ N) {f_c T : ℝ} (hfc : 0 < f_c) (hT : 0 < T) :
    Set.InjOn (iciMatrix N f_c T)
      (Set.Ioc (-maxUnambiguousCfo N f_c T) (maxUnambiguousCfo N f_c T)) := by
  intro ν₁ hν₁ ν₂ hν₂ heq
  have h11 := congr_fun (congr_fun heq ⟨1, by omega⟩) ⟨1, by omega⟩
  simp only [iciMatrix_apply_same, Nat.cast_one, mul_one] at h11
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h11
  have him := congr_arg Complex.im hk
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat] at him
  have heq_im : 2 * Real.pi * f_c * (T / (N : ℝ)) * ν₁ =
      2 * Real.pi * f_c * (T / (N : ℝ)) * ν₂ + (k : ℝ) * (2 * Real.pi) := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using him
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hk_eq : (k : ℝ) = (f_c * T / (N : ℝ)) * (ν₁ - ν₂) := by
    field_simp [Real.pi_pos.ne', hN_pos.ne'] at heq_im ⊢; linarith
  set c := maxUnambiguousCfo N f_c T; rw [Set.mem_Ioc] at hν₁ hν₂
  have hc_pos : 0 < f_c * T / (N : ℝ) := by positivity
  have hprod : (f_c * T / (N : ℝ)) * (2 * c) = 1 := by
    dsimp only [c]; rw [maxUnambiguousCfo_def]; field_simp [hfc.ne', hT.ne', hN_pos.ne']
  have hk0 : k = 0 := by
    have : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < k by
      rw [hk_eq, show (-1 : ℝ) = (f_c * T / (N : ℝ)) * (-(2 * c)) by linarith [hprod]]
      exact mul_lt_mul_of_pos_left (by linarith [hν₁.1, hν₂.2]) hc_pos)
    have : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by
      rw [hk_eq, ← hprod]; exact mul_lt_mul_of_pos_left (by linarith [hν₁.2, hν₂.1]) hc_pos)
    omega
  exact sub_eq_zero.mp ((mul_eq_zero.mp
    (show (f_c * T / (N : ℝ)) * (ν₁ - ν₂) = 0 by rw [← hk_eq, hk0, Int.cast_zero])).resolve_left
      hc_pos.ne')

/-- 4D ICI target resolvability: slow-time aliased Dopplers `ν₁ ≠ ν₂` (`c(ν₁) = c(ν₂)`) inside
`(-ν_max^{cfo}, ν_max^{cfo}]` are indistinguishable to ICI-free observations, yet satisfy
`D(ν₁) ≠ D(ν₂)` and `D(ν₁) X_m ≠ D(ν₂) X_m` for any invertible `X_m`. -/
theorem dopplerAliased_targets_resolvable_by_ici {N M : ℕ} (hN : 2 ≤ N)
    {f_c T : ℝ} (T_sym : ℝ) (hfc : 0 < f_c) (hT : 0 < T) {ν₁ ν₂ : ℝ}
    (hν₁ : ν₁ ∈ Set.Ioc (-maxUnambiguousCfo N f_c T) (maxUnambiguousCfo N f_c T))
    (hν₂ : ν₂ ∈ Set.Ioc (-maxUnambiguousCfo N f_c T) (maxUnambiguousCfo N f_c T))
    (hne : ν₁ ≠ ν₂)
    (halias : dopplerSteering M f_c T_sym ν₁ = dopplerSteering M f_c T_sym ν₂) :
    iciMatrix N f_c T ν₁ ≠ iciMatrix N f_c T ν₂ ∧
      (∀ X_m : Matrix (Fin N) (Fin N) ℂ, IsUnit X_m →
        iciMatrix N f_c T ν₁ * X_m ≠ iciMatrix N f_c T ν₂ * X_m) ∧
      (∀ {N_T N_R : ℕ} (wavelength spacing Δf : ℝ) (f_T : Fin N_T → ℂ)
          (X : Matrix (Fin N) (Fin M) ℂ) (α : ℂ) (τ θ : ℝ)
          (Z : Fin N_R → Matrix (Fin N) (Fin M) ℂ) (i : Fin N_R),
        iciFreeAntennaFrameObs wavelength spacing f_c Δf T_sym f_T X
            (fun _ : Fin 1 ↦ α) (fun _ ↦ τ) (fun _ ↦ ν₁) (fun _ ↦ θ) Z i =
          iciFreeAntennaFrameObs wavelength spacing f_c Δf T_sym f_T X
            (fun _ : Fin 1 ↦ α) (fun _ ↦ τ) (fun _ ↦ ν₂) (fun _ ↦ θ) Z i) := by
  have hD : iciMatrix N f_c T ν₁ ≠ iciMatrix N f_c T ν₂ := fun h ↦
    hne (injOn_iciMatrix_Ioc hN hfc hT hν₁ hν₂ h)
  refine ⟨hD, fun X_m hX heq ↦ hD ?_, fun wavelength spacing Δf f_T X α τ θ Z i ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := hX
    simpa [Matrix.mul_assoc] using congr_arg (· * (u⁻¹ : Matrix (Fin N) (Fin N) ℂ)) heq
  · simp only [iciFreeAntennaFrameObs_def, halias]

/-- Single-target 4D observation distinguishability in `spaceFastTimeSlice` when the
pilot-transformed delay steering vector is nonzero at fast-time tap `ℓ = 1`. -/
theorem dopplerAliased_singleTarget_obs_ne {N M N_T N_R : ℕ} [NeZero N_R] (hN : 2 ≤ N)
    {wavelength spacing f_c Δf T T_sym : ℝ} (hfc : 0 < f_c) (hT : 0 < T)
    (f_T : Fin N_T → ℂ) (X : Matrix (Fin N) (Fin M) ℂ) {α : ℂ} (hα : α ≠ 0)
    (τ θ : ℝ) (htx : ulaSteering N_T wavelength spacing θ ⬝ᵥ f_T ≠ 0) {m : Fin M}
    (hv1 : ((Matrix.dftMatrix N)ᴴ * Matrix.diagonal (fun n : Fin N ↦ X n m)).mulVec
      (delaySteering N Δf τ) ⟨1, by omega⟩ ≠ 0)
    {ν₁ ν₂ : ℝ}
    (hν₁ : ν₁ ∈ Set.Ioc (-maxUnambiguousCfo N f_c T) (maxUnambiguousCfo N f_c T))
    (hν₂ : ν₂ ∈ Set.Ioc (-maxUnambiguousCfo N f_c T) (maxUnambiguousCfo N f_c T))
    (hne : ν₁ ≠ ν₂)
    (halias : dopplerSteering M f_c T_sym ν₁ = dopplerSteering M f_c T_sym ν₂) :
    spaceFastTimeSlice (N_R := N_R) wavelength spacing f_c Δf T T_sym f_T X
        (fun _ : Fin 1 ↦ α) (fun _ ↦ τ) (fun _ ↦ ν₁) (fun _ ↦ θ) 0 m ≠
      spaceFastTimeSlice (N_R := N_R) wavelength spacing f_c Δf T T_sym f_T X
        (fun _ : Fin 1 ↦ α) (fun _ ↦ τ) (fun _ ↦ ν₂) (fun _ ↦ θ) 0 m := by
  intro heq
  have hentry := congr_fun (congr_fun heq ⟨1, by omega⟩) ⟨0, NeZero.pos N_R⟩
  have hdop : star (dopplerSteering M f_c T_sym ν₁ m) =
      star (dopplerSteering M f_c T_sym ν₂ m) := by rw [halias]
  have hdop_ne : star (dopplerSteering M f_c T_sym ν₂ m) ≠ 0 := by
    intro h0; have hn := norm_dopplerSteering_apply M f_c T_sym ν₂ m
    rw [← norm_star, h0, norm_zero] at hn; exact zero_ne_one hn
  simp only [spaceFastTimeSlice_def, Fin.sum_univ_one, Pi.zero_apply, add_zero, Matrix.smul_apply,
    unconjOuterProd_apply, smul_eq_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, iciMatrix_def,
    Matrix.mulVec_diagonal, hdop] at hentry
  have hdiag : Complex.exp (Complex.I * ((2 * Real.pi * f_c * (T * (1 : ℝ) / (N : ℝ)) *
        ν₁ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((2 * Real.pi * f_c * (T * (1 : ℝ) / (N : ℝ)) *
        ν₂ : ℝ) : ℂ)) :=
    mul_left_cancel₀ hv1 (mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hα htx) hdop_ne)
      (by simpa [mul_assoc] using hentry))
  have hD_eq : iciMatrix N f_c T ν₁ = iciMatrix N f_c T ν₂ := by
    ext a b; by_cases hab : a = b
    · subst hab; rw [iciMatrix_apply_same, iciMatrix_apply_same]
      have hp : ∀ ν : ℝ, Complex.exp (Complex.I * ((2 * Real.pi * f_c * (T * (a : ℝ) / (N : ℝ)) *
            ν : ℝ) : ℂ)) =
          (Complex.exp (Complex.I * ((2 * Real.pi * f_c * (T * (1 : ℝ) / (N : ℝ)) *
            ν : ℝ) : ℂ))) ^ (a : ℕ) := fun ν ↦ by
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [hp ν₁, hp ν₂, hdiag]
    · rw [iciMatrix_apply_ne _ _ _ _ hab, iciMatrix_apply_ne _ _ _ _ hab]
  exact hne (injOn_iciMatrix_Ioc hN hfc hT hν₁ hν₂ hD_eq)

/-- Fast-time CFO ambiguity resolution `ν̂ + 2 ν_max ⌊(ν̂_cfo + ν_max) / (2 ν_max)⌋`. -/
noncomputable def resolveDopplerAmbiguity (f_c T_sym νhat νhat_cfo : ℝ) : ℝ :=
  let νmax := maxUnambiguousDoppler f_c T_sym
  νhat + 2 * νmax * ⌊(νhat_cfo + νmax) / (2 * νmax)⌋

lemma resolveDopplerAmbiguity_def (f_c T_sym νhat νhat_cfo : ℝ) :
    resolveDopplerAmbiguity f_c T_sym νhat νhat_cfo = νhat + 2 * maxUnambiguousDoppler f_c T_sym *
      ⌊(νhat_cfo + maxUnambiguousDoppler f_c T_sym) /
        (2 * maxUnambiguousDoppler f_c T_sym)⌋ := by rfl

/-- Exact characterization of the integer folding band selected by `resolveDopplerAmbiguity`. -/
theorem resolveDopplerAmbiguity_eq_iff {f_c T_sym : ℝ} (hfc : 0 < f_c) (hTsym : 0 < T_sym)
    (νhat νhat_cfo : ℝ) (k : ℤ) :
    resolveDopplerAmbiguity f_c T_sym νhat νhat_cfo =
        νhat + 2 * maxUnambiguousDoppler f_c T_sym * (k : ℝ) ↔
      νhat_cfo ∈ Set.Ico
        (2 * (k : ℝ) * maxUnambiguousDoppler f_c T_sym - maxUnambiguousDoppler f_c T_sym)
        (2 * (k : ℝ) * maxUnambiguousDoppler f_c T_sym + maxUnambiguousDoppler f_c T_sym) := by
  set νmax := maxUnambiguousDoppler f_c T_sym
  have h2ν_pos : 0 < 2 * νmax := by dsimp only [νmax]; rw [maxUnambiguousDoppler_def]; positivity
  rw [resolveDopplerAmbiguity_def, add_left_cancel_iff, mul_left_cancel_iff_of_pos h2ν_pos,
    Int.cast_inj, Int.floor_eq_iff, Set.mem_Ico, le_div_iff₀ h2ν_pos, div_lt_iff₀ h2ν_pos]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Exact recovery under noiseless CFO `ν̂_cfo = ν` when `ν = ν̂ + 2 k ν_max` and
`ν̂ ∈ [-ν_max, ν_max)`. -/
theorem resolveDopplerAmbiguity_exact {f_c T_sym : ℝ} (hfc : 0 < f_c) (hTsym : 0 < T_sym)
    {ν νhat : ℝ} {k : ℤ}
    (hνhat : νhat ∈ Set.Ico (-maxUnambiguousDoppler f_c T_sym) (maxUnambiguousDoppler f_c T_sym))
    (hfold : ν = νhat + 2 * maxUnambiguousDoppler f_c T_sym * (k : ℝ)) :
    resolveDopplerAmbiguity f_c T_sym νhat ν = ν := by
  rw [Set.mem_Ico] at hνhat
  exact ((resolveDopplerAmbiguity_eq_iff hfc hTsym νhat ν k).mpr
    ⟨by linarith, by linarith⟩).trans hfold.symm

/-- Robustness of CFO-assisted ambiguity resolution: if `|ν̂_cfo - ν| < ν_max - |ν_fold|` for
`ν = ν_fold + 2 k ν_max`, `k` is recovered exactly and error equals `|ν̂ - ν_fold|`. -/
theorem resolveDopplerAmbiguity_of_cfoError {f_c T_sym : ℝ} (hfc : 0 < f_c) (hTsym : 0 < T_sym)
    {ν ν_fold νhat νhat_cfo : ℝ} {k : ℤ}
    (hfold : ν = ν_fold + 2 * maxUnambiguousDoppler f_c T_sym * (k : ℝ))
    (herr : |νhat_cfo - ν| < maxUnambiguousDoppler f_c T_sym - |ν_fold|) :
    resolveDopplerAmbiguity f_c T_sym νhat νhat_cfo =
        νhat + 2 * maxUnambiguousDoppler f_c T_sym * (k : ℝ) ∧
      |resolveDopplerAmbiguity f_c T_sym νhat νhat_cfo - ν| = |νhat - ν_fold| := by
  have habs := abs_lt.mp herr; have hf_abs := le_abs_self ν_fold; have hf_neg := neg_le_abs ν_fold
  have hres := (resolveDopplerAmbiguity_eq_iff hfc hTsym νhat νhat_cfo k).mpr
    ⟨by linarith, by linarith⟩
  refine ⟨hres, ?_⟩; rw [hres, hfold]; ring_nf

end Papers.arxiv_2103_15694

end
