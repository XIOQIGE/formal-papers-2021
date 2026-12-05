module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashkan Javaherian, Ben Cox, "Ray-based
   inversion accounting for scattering for biomedical ultrasound computed tomography",
   arXiv:2105.14098 (v2), https://arxiv.org/abs/2105.14098, DOI:
   https://doi.org/10.1088/1361-6420/ac28ed. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TestFunction
public import Papers.arxiv_2105_14098.GreensFunctions

/-!
# Forward Operator and Szabo Dispersion for Ultrasound Tomography

Mathematical formalization of Sections 2 and 3.1–3.2 of Ashkan Javaherian and Ben Cox,
*Ray-based inversion accounting for scattering for
biomedical ultrasound computed tomography* (`arXiv:2105.14098v2`,
`RayToWave_v3.tex`), re-exporting Section 3.3 Green's functions
from `Papers.arxiv_2105_14098.GreensFunctions`.

## Main declarations

* **Section 2 — Sound speed domain, Fourier pair, forward operator, and misfit objective**:
  - `Papers.arxiv_2105_14098.IsAdmissibleSoundSpeed`,
    `Papers.arxiv_2105_14098.soundSpeedOfTestFunction`,
    `Papers.arxiv_2105_14098.isAdmissibleSoundSpeed_soundSpeedOfTestFunction`,
    `Papers.arxiv_2105_14098.exists_nonconstant_admissibleSoundSpeed`: admissible positive
    sound-speed distributions `c` with `(c / c₀ - 1) ∈ C_c^∞(Ω)`, canonical bridge from `𝓓(Ω, ℝ)`,
    and non-constant bump witness on any nonempty open `Ω`.
  - `Papers.arxiv_2105_14098.emitterCosineArg`, `Papers.arxiv_2105_14098.measurementOperator`:
    directional transducer inner-product argument `(x - x_e) · n_e` and discrete-time sampling
    operator.
  - `Papers.arxiv_2105_14098.temporalFourierTransform`,
    `Papers.arxiv_2105_14098.temporalInverseFourierTransform`,
    `Papers.arxiv_2105_14098.temporalFourierTransform_sub_right`,
    `Papers.arxiv_2105_14098.temporalFourierTransform_eq_fourier`,
    `Papers.arxiv_2105_14098.temporalFourierTransform_eq_fourierIntegral`,
    `Papers.arxiv_2105_14098.temporalInverseFourierTransform_temporalFourierTransform`: angular
    frequency Fourier transform pair, time-shift modulation, bridge to Mathlib's `FourierTransform`
    and `Fourier.fourierIntegral`, and exact Fourier inversion.
  - `Papers.arxiv_2105_14098.forwardOperator`, `Papers.arxiv_2105_14098.forwardOperator_apply`,
    `Papers.arxiv_2105_14098.forwardOperator_add_source`,
    `Papers.arxiv_2105_14098.forwardOperator_smul_source`: frequency-domain forward operator
    `𝒜_{(ω, r; e)}[c]` (Definition 1) factoring Green's propagation with transducer filtering and
    discrete frequency sampling.
  - `Papers.arxiv_2105_14098.pressureResidual`, `Papers.arxiv_2105_14098.misfitObjective`,
    `Papers.arxiv_2105_14098.discreteMisfitObjective`,
    `Papers.arxiv_2105_14098.isMinOn_misfitObjective_self`: complex pressure residual,
    frequency-domain `L²` misfit objective, and global optimality at exact data `pHat = A cStar`.
* **Sections 3.1 & 3.2 — Lossy Helmholtz operator, attenuated plane waves, and Szabo dispersion**:
  - `Papers.arxiv_2105_14098.lossyHelmholtzOp`, `Papers.arxiv_2105_14098.phaseWavenumber`,
    `Papers.arxiv_2105_14098.imagWavevector`, `Papers.arxiv_2105_14098.complexWavevector`,
    `Papers.arxiv_2105_14098.spatialPlaneWave`, `Papers.arxiv_2105_14098.planeWave`,
    `Papers.arxiv_2105_14098.lossyHelmholtzOp_spatialPlaneWave_eq_zero`: lossy Helmholtz operator
    `(k̃(x)² + Δ) p`, complex wavevector decomposition, real attenuation times oscillatory phase
    factorization, and exact PDE annihilation of attenuated plane waves.
  - `Papers.arxiv_2105_14098.dispersionWavenumberField`,
    `Papers.arxiv_2105_14098.szaboAbsorption`, `Papers.arxiv_2105_14098.szaboDampingCoeff`,
    `Papers.arxiv_2105_14098.szaboRealWavenumber`,
    `Papers.arxiv_2105_14098.szaboComplexWavenumber`,
    `Papers.arxiv_2105_14098.szaboComplexWavenumber_eq_add_mul_tan_add_I`,
    `Papers.arxiv_2105_14098.szabo_freq_symbol_eq`,
    `Papers.arxiv_2105_14098.hasDerivAt_szaboRealWavenumber_soundSpeed`: Szabo power-law
    absorption, complex wavenumber dispersion law, frequency-domain symbol identity, lossless and
    `y = 2` dispersionless specializations, and sound-speed derivative `-ω / c²`.

## Source correspondence

* `RayToWave_v3.tex`, Section 2 (``,
  ``, lines 152–206):
  - Sound speed space `𝔻(Ω)` (lines 154, 187): `IsAdmissibleSoundSpeed`,
    `soundSpeedOfTestFunction`, `isAdmissibleSoundSpeed_soundSpeedOfTestFunction`,
    `exists_nonconstant_admissibleSoundSpeed`.
  - Directional transducer argument and `` (lines 161–172):
    `emitterCosineArg`, `measurementOperator`.
  - Temporal Fourier transform pair (lines 174–177): `temporalFourierTransform`,
    `temporalInverseFourierTransform`, `temporalFourierTransform_sub_right`,
    `temporalFourierTransform_eq_fourier`, `temporalFourierTransform_eq_fourierIntegral`,
    `temporalInverseFourierTransform_temporalFourierTransform`.
  - Definition 1, `` (lines 179–192): `forwardOperator`,
    `forwardOperator_apply`, `forwardOperator_zero_source`, `forwardOperator_add_source`,
    `forwardOperator_smul_source`.
  - ``, ``,
    ``, `` (lines 198–205, 398–405):
    `pressureResidual`, `misfitObjective`, `discreteMisfitObjective`,
    `misfitObjective_eq_pressureResidual`, `isMinOn_misfitObjective_self`.
* `RayToWave_v3.tex`, Sections 3.1–3.2 (``, ``,
  lines 208–252):
  - ``: `lossyHelmholtzOp`, `re_laplacian`, `im_laplacian`,
    `re_lossyHelmholtzOp`, `im_lossyHelmholtzOp`.
  - `` (lines 220–231): `phaseWavenumber`, `imagWavevector`,
    `complexWavevector`, `spatialPlaneWave`, `planeWave`, `norm_imagWavevector`,
    `spatialPlaneWave_eq_exp_attenuation_mul_phase`, `sum_sq_complexWavevector`,
    `lossyHelmholtzOp_spatialPlaneWave_eq_zero`.
  - ``, ``,
    `` (lines 236–252): `dispersionWavenumberField`,
    `szaboAbsorption`, `szaboDampingCoeff`, `szaboRealWavenumber`, `szaboComplexWavenumber`,
    `szaboComplexWavenumber_eq_add_mul_tan_add_I`, `szabo_freq_symbol_eq`,
    `szaboRealWavenumber_two`, `hasDerivAt_szaboRealWavenumber_soundSpeed`.

## Formalization notes

* On lines 183 and 187 (`Definition 1`), the source writes `\mathbb{R}^{N_\omega N_r N_e}` (and
  `\mathbb{R}^{N_\omega N_r N_s}`) for the codomain of the frequency-domain forward operator
  `\mathcal{A}`, while lines 187 and 197 explicitly specify that `P` and `\hat{p}_{(\omega, r; e)}`
  are vectors of measured *complex* pressure amplitudes produced by the complex Fourier transform.
  We model all frequency-domain pressure amplitudes faithfully in `ℂ`.
* Standard non-vanishing domain guards (`kVec ≠ 0`, `c ≠ 0`, `k₀ ≠ 0`, `0 < k₀`, `x ≠ x'`) are
  made explicit wherever division by `‖kVec‖`, `c`, `k₀`, or off-diagonal distance `‖x - x'‖` is
  differentiated or inverted.
-/

public section

open Filter Gradient InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped Distributions FourierTransform Real RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2105_14098

/-! ### Section 1: Admissible Sound Speeds, Fourier Transform Pair, and Misfit Objective -/

section AdmissibleSoundSpeed

open scoped ContDiff

/-- A spatial sound-speed distribution `c : EuclideanSpace ℝ (Fin d) → ℝ` lies in the admissible
space `𝔻(Ω)` with exterior water sound speed `c₀` if `0 < c₀`, `c` is everywhere strictly positive,
and the relative contrast `x ↦ c x / c₀ - 1` is smooth (`C^∞`) with compact support contained in
`Ω`. -/
def IsAdmissibleSoundSpeed {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (c₀ : ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < c₀ ∧ (∀ x, 0 < c x) ∧ ContDiff ℝ ∞ (fun x ↦ c x / c₀ - 1) ∧
    HasCompactSupport (fun x ↦ c x / c₀ - 1) ∧ tsupport (fun x ↦ c x / c₀ - 1) ⊆ Ω

theorem isAdmissibleSoundSpeed_iff {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (c₀ : ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsAdmissibleSoundSpeed Ω c₀ c ↔
      0 < c₀ ∧ (∀ x, 0 < c x) ∧ ContDiff ℝ ∞ (fun x ↦ c x / c₀ - 1) ∧
        HasCompactSupport (fun x ↦ c x / c₀ - 1) ∧ tsupport (fun x ↦ c x / c₀ - 1) ⊆ Ω :=
  by exact Iff.rfl

/-- Every admissible sound speed `c ∈ 𝔻(Ω)` is globally `C^∞` on `EuclideanSpace ℝ (Fin d)`. -/
theorem IsAdmissibleSoundSpeed.contDiff {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {c₀ : ℝ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ} (hc : IsAdmissibleSoundSpeed Ω c₀ c) :
    ContDiff ℝ ∞ c := by
  have hc₀ : c₀ ≠ 0 := hc.1.ne'
  have heq : c = fun x ↦ c₀ * ((c x / c₀ - 1) + 1) := by
    ext x; field_simp [hc₀]; ring
  rw [heq]
  exact contDiff_const.mul (hc.2.2.1.add contDiff_const)

/-- Every admissible sound speed `c ∈ 𝔻(Ω)` coincides with the background sound speed `c₀` outside
`Ω`. -/
theorem IsAdmissibleSoundSpeed.eq_background_of_notMem {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {c₀ : ℝ} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : IsAdmissibleSoundSpeed Ω c₀ c) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Ω) :
    c x = c₀ := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ c y / c₀ - 1
  have hnot : x ∉ tsupport g := fun hmem ↦ hx (hc.2.2.2.2 hmem)
  have hzero : g x = 0 := image_eq_zero_of_notMem_tsupport hnot
  exact (div_eq_one_iff_eq hc.1.ne').mp (sub_eq_zero.mp hzero)

/-- The homogeneous background sound speed `x ↦ c₀` belongs to `𝔻(Ω)` for every `0 < c₀`. -/
theorem isAdmissibleSoundSpeed_const {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) {c₀ : ℝ}
    (hc₀ : 0 < c₀) : IsAdmissibleSoundSpeed Ω c₀ (fun _ ↦ c₀) := by
  rw [isAdmissibleSoundSpeed_iff]
  have hzero : (fun _ : EuclideanSpace ℝ (Fin d) ↦ c₀ / c₀ - 1) = 0 := by
    ext _; rw [div_self hc₀.ne', sub_self]; rfl
  refine ⟨hc₀, fun _ ↦ hc₀, ?_, ?_, ?_⟩ <;> rw [hzero]
  · exact contDiff_const
  · exact HasCompactSupport.zero
  · simp

end AdmissibleSoundSpeed

/-- Sound-speed profile `c(x) = c₀ (1 + η(x))` induced by a smooth compactly supported relative
contrast test function `η : 𝓓(Ω, ℝ)`. -/
noncomputable def soundSpeedOfTestFunction {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (c₀ : ℝ)
    (η : 𝓓(Ω, ℝ)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  c₀ * (1 + η x)

theorem soundSpeedOfTestFunction_apply {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (c₀ : ℝ)
    (η : 𝓓(Ω, ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    soundSpeedOfTestFunction c₀ η x = c₀ * (1 + η x) :=
  by rfl

/-- Any test function `η : 𝓓(Ω, ℝ)` bounded strictly above `-1` yields an admissible sound speed
`soundSpeedOfTestFunction c₀ η ∈ 𝔻(Ω)` whenever `0 < c₀`. -/
theorem isAdmissibleSoundSpeed_soundSpeedOfTestFunction {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {c₀ : ℝ} (hc₀ : 0 < c₀) (η : 𝓓(Ω, ℝ))
    (hη : ∀ x, -1 < η x) :
    IsAdmissibleSoundSpeed Ω c₀ (soundSpeedOfTestFunction c₀ η) := by
  rw [isAdmissibleSoundSpeed_iff]
  have hrel : (fun x ↦ soundSpeedOfTestFunction c₀ η x / c₀ - 1) = η := by
    ext x
    rw [soundSpeedOfTestFunction_apply, mul_div_cancel_left₀ _ hc₀.ne', add_sub_cancel_left]
  refine ⟨hc₀, fun x ↦ mul_pos hc₀ (by linarith [hη x]), ?_, ?_, ?_⟩
  · rw [hrel]; exact η.contDiff
  · rw [hrel]; exact η.hasCompactSupport
  · rw [hrel]; exact η.tsupport_subset

/-- On every nonempty open subset `Ω` of positive-dimensional Euclidean space `ℝ^d`, there exists a
genuinely non-constant admissible sound speed `c ∈ 𝔻(Ω)` constructed from a smooth bump function. -/
theorem exists_nonconstant_admissibleSoundSpeed {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ c : EuclideanSpace ℝ (Fin d) → ℝ,
      IsAdmissibleSoundSpeed Ω c₀ c ∧ ∃ x ∈ Ω, ∃ y, c x ≠ c y := by
  obtain ⟨x₀, hx₀⟩ := hΩ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
  let b : ContDiffBump x₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hrout_lt : b.rOut < ε := by change ε / 2 < ε; linarith
  have htsupp : tsupport (b : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ Ω := by
    rw [b.tsupport_eq]
    exact (closedBall_subset_ball hrout_lt).trans hball
  let η : 𝓓(Ω, ℝ) := ⟨b, b.contDiff, b.hasCompactSupport, htsupp⟩
  let y₀ : EuclideanSpace ℝ (Fin d) := x₀ + ε • EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
  refine ⟨soundSpeedOfTestFunction c₀ η,
    isAdmissibleSoundSpeed_soundSpeedOfTestFunction hc₀ η
      (fun x ↦ lt_of_lt_of_le neg_one_lt_zero (b.nonneg' x)),
    x₀, hx₀, y₀, ?_⟩
  have hb_x₀ : b x₀ = 1 := b.one_of_mem_closedBall (mem_closedBall_self (by positivity))
  have hdist : b.rOut ≤ dist y₀ x₀ := by
    rw [dist_eq_norm, show y₀ - x₀ = ε • EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1 by
      simp [y₀], norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg hε.le]
    exact half_le_self hε.le
  have hb_out : b y₀ = 0 := b.zero_of_le_dist hdist
  have hη : ∀ z, η z = b z := fun _ ↦ rfl
  rw [soundSpeedOfTestFunction_apply, soundSpeedOfTestFunction_apply, hη, hη, hb_x₀, hb_out]
  linarith

/-- Directional transducer inner-product argument `(x - x_e) · n_e` determining the angular
response of an ultrasonic transducer at `x_e` with orientation vector `n_e`. -/
noncomputable def emitterCosineArg {d : ℕ} (x_e n_e x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪x - x_e, n_e⟫_ℝ

lemma emitterCosineArg_def {d : ℕ} (x_e n_e x : EuclideanSpace ℝ (Fin d)) :
    emitterCosineArg x_e n_e x = ⟪x - x_e, n_e⟫_ℝ :=
  by rfl

@[simp, grind =]
theorem emitterCosineArg_self {d : ℕ} (x_e n_e : EuclideanSpace ℝ (Fin d)) :
    emitterCosineArg x_e n_e x_e = 0 := by
  simp [emitterCosineArg_def]

@[simp, grind =]
theorem emitterCosineArg_zero_normal {d : ℕ} (x_e x : EuclideanSpace ℝ (Fin d)) :
    emitterCosineArg x_e 0 x = 0 := by
  simp [emitterCosineArg_def]

/-- Cauchy–Schwarz bound `|emitterCosineArg x_e n_e x| ≤ ‖x - x_e‖` for a unit normal `‖n_e‖ = 1`.
-/
theorem abs_emitterCosineArg_le_norm_sub {d : ℕ} {x_e n_e : EuclideanSpace ℝ (Fin d)}
    (hn : ‖n_e‖ = 1) (x : EuclideanSpace ℝ (Fin d)) :
    |emitterCosineArg x_e n_e x| ≤ ‖x - x_e‖ := by
  simpa [emitterCosineArg_def, hn] using abs_real_inner_le_norm (x - x_e) n_e

/-- Point-sampling measurement operator `𝓜_{(e, r)}` evaluating a space-time field `p` at receiver
position `x_r` across `N_t` discrete measurement times `tSample`. -/
def measurementOperator {d N_t : ℕ} {α : Type*} (tSample : Fin N_t → ℝ)
    (x_r : EuclideanSpace ℝ (Fin d)) (p : ℝ → EuclideanSpace ℝ (Fin d) → α) : Fin N_t → α :=
  fun k ↦ p (tSample k) x_r

theorem measurementOperator_apply {d N_t : ℕ} {α : Type*} (tSample : Fin N_t → ℝ)
    (x_r : EuclideanSpace ℝ (Fin d)) (p : ℝ → EuclideanSpace ℝ (Fin d) → α) (k : Fin N_t) :
    measurementOperator tSample x_r p k = p (tSample k) x_r :=
  by rfl

/-- Temporal forward Fourier transform `𝓕 p(ω) = ∫ p(t) exp(i ω t) dt` mapping time-domain signals
to angular-frequency complex amplitudes (physics `+i ω t` sign convention). -/
noncomputable def temporalFourierTransform (p : ℝ → ℂ) (ω : ℝ) : ℂ :=
  ∫ t : ℝ, p t * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))

lemma temporalFourierTransform_def (p : ℝ → ℂ) (ω : ℝ) :
    temporalFourierTransform p ω = ∫ t : ℝ, p t * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) :=
  by rfl

/-- Temporal inverse Fourier transform `𝓕⁻¹ P(t) = (1 / (2 π)) ∫ P(ω) exp(-i ω t) dω`. -/
noncomputable def temporalInverseFourierTransform (P : ℝ → ℂ) (t : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℝ) * ∫ ω : ℝ, P ω * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))

lemma temporalInverseFourierTransform_def (P : ℝ → ℂ) (t : ℝ) :
    temporalInverseFourierTransform P t =
      (1 / (2 * Real.pi) : ℝ) * ∫ ω : ℝ, P ω * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) :=
  by rfl

@[simp, grind =]
theorem temporalFourierTransform_zero (ω : ℝ) :
    temporalFourierTransform 0 ω = 0 := by
  simp [temporalFourierTransform_def]

@[simp, grind =]
theorem temporalInverseFourierTransform_zero (t : ℝ) :
    temporalInverseFourierTransform 0 t = 0 := by
  simp [temporalInverseFourierTransform_def]

@[simp, grind =]
theorem temporalFourierTransform_smul (c : ℂ) (p : ℝ → ℂ) (ω : ℝ) :
    temporalFourierTransform (c • p) ω = c * temporalFourierTransform p ω := by
  simp_rw [temporalFourierTransform_def, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

@[simp, grind =]
theorem temporalInverseFourierTransform_smul (c : ℂ) (P : ℝ → ℂ) (t : ℝ) :
    temporalInverseFourierTransform (c • P) t = c * temporalInverseFourierTransform P t := by
  simp_rw [temporalInverseFourierTransform_def, Pi.smul_apply, smul_eq_mul, mul_assoc,
    integral_const_mul]
  ring

private lemma norm_exp_I_mul_real_mul_real (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
  rw [show Complex.I * (a : ℂ) * (b : ℂ) = ((a * b : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma integrable_mul_exp_I_mul {p : ℝ → ℂ} (hp : Integrable p) (a : ℝ) :
    Integrable (fun t : ℝ ↦ p t * Complex.exp (Complex.I * (a : ℂ) * (t : ℂ))) := by
  refine hp.norm.mono'
    (hp.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))) ?_
  filter_upwards with t
  rw [norm_mul, norm_exp_I_mul_real_mul_real, mul_one]

/-- Additivity of `temporalFourierTransform` on integrable signals. -/
theorem temporalFourierTransform_add {p q : ℝ → ℂ} (hp : Integrable p) (hq : Integrable q)
    (ω : ℝ) :
    temporalFourierTransform (p + q) ω =
      temporalFourierTransform p ω + temporalFourierTransform q ω := by
  simp_rw [temporalFourierTransform_def, Pi.add_apply, add_mul]
  exact integral_add (integrable_mul_exp_I_mul hp ω) (integrable_mul_exp_I_mul hq ω)

/-- Additivity of `temporalInverseFourierTransform` on integrable spectra. -/
theorem temporalInverseFourierTransform_add {P Q : ℝ → ℂ} (hP : Integrable P) (hQ : Integrable Q)
    (t : ℝ) :
    temporalInverseFourierTransform (P + Q) t =
      temporalInverseFourierTransform P t + temporalInverseFourierTransform Q t := by
  have hexp : ∀ F : ℝ → ℂ, Integrable F →
      Integrable (fun ω : ℝ ↦ F ω * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))) :=
    fun F hF ↦ (integrable_mul_exp_I_mul hF (-t)).congr (.of_forall fun ω ↦ by
      dsimp only; congr 2; push_cast; ring)
  simp_rw [temporalInverseFourierTransform_def, Pi.add_apply, add_mul]
  rw [integral_add (hexp P hP) (hexp Q hQ), mul_add]

/-- Time-shift modulation identity: delaying a signal by `t₀` multiplies its temporal Fourier
transform by `exp(i ω t₀)`. -/
theorem temporalFourierTransform_sub_right (p : ℝ → ℂ) (t₀ ω : ℝ) :
    temporalFourierTransform (fun t ↦ p (t - t₀)) ω =
      Complex.exp (Complex.I * (ω : ℂ) * (t₀ : ℂ)) * temporalFourierTransform p ω := by
  rw [temporalFourierTransform_def, temporalFourierTransform_def, ← integral_const_mul]
  have hshift := integral_sub_right_eq_self (μ := volume)
    (fun u : ℝ ↦ p u * Complex.exp (Complex.I * (ω : ℂ) * ((u : ℂ) + (t₀ : ℂ)))) t₀
  refine (integral_congr_ae (.of_forall fun t ↦ ?_)).trans (hshift.trans
    (integral_congr_ae (.of_forall fun u ↦ ?_)))
  · congr 2
    push_cast
    ring
  · dsimp only
    rw [mul_add, Complex.exp_add]
    ring

/-- Bridge from `temporalFourierTransform` to Mathlib's `FourierTransform.fourier` (`𝓕`):
`temporalFourierTransform p ω = 𝓕 p (-ω / (2 π))`. -/
theorem temporalFourierTransform_eq_fourier (p : ℝ → ℂ) (ω : ℝ) :
    temporalFourierTransform p ω = 𝓕 p (-ω / (2 * Real.pi)) := by
  rw [temporalFourierTransform_def, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  have harg : ((-2 * Real.pi * t * (-ω / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I =
      Complex.I * (ω : ℂ) * (t : ℂ) := by
    have hreal : -2 * Real.pi * t * (-ω / (2 * Real.pi)) = ω * t := by
      field_simp [Real.pi_ne_zero]
    rw [hreal]; push_cast; ring
  rw [harg, smul_eq_mul, mul_comm]

/-- Bridge from `temporalFourierTransform` to Mathlib's `Fourier.fourierIntegral` with additive
character `Real.fourierChar`: `temporalFourierTransform p ω = Fourier.fourierIntegral 𝐞 volume p
(-ω / (2 π))`. -/
theorem temporalFourierTransform_eq_fourierIntegral (p : ℝ → ℂ) (ω : ℝ) :
    temporalFourierTransform p ω =
      Fourier.fourierIntegral Real.fourierChar volume p (-ω / (2 * Real.pi)) := by
  rw [temporalFourierTransform_eq_fourier, Real.fourier_real_eq, Fourier.fourierIntegral_def]

/-- Bridge from `temporalInverseFourierTransform` to Mathlib's `FourierTransform.fourierInv` (`𝓕⁻`)
via the frequency rescaling `ξ ↦ -2 π ξ`. -/
theorem temporalInverseFourierTransform_eq_fourierInv (P : ℝ → ℂ) (t : ℝ) :
    temporalInverseFourierTransform P t = 𝓕⁻ (fun ξ : ℝ ↦ P (-2 * Real.pi * ξ)) t := by
  rw [temporalInverseFourierTransform_def, Real.fourierInv_eq']
  have hchg := Measure.integral_comp_mul_left
    (fun ω : ℝ ↦ P ω * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))) (-2 * Real.pi)
  have habs : |(-2 * Real.pi)⁻¹| = 1 / (2 * Real.pi) := by
    rw [abs_inv, abs_mul, abs_neg, abs_two, abs_of_pos Real.pi_pos, one_div]
  rw [habs, Complex.real_smul] at hchg
  rw [← hchg]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
  rw [mul_comm (Complex.exp _) (P _)]
  congr 2
  push_cast
  ring

/-- **Fourier inversion formula** for `(temporalFourierTransform, temporalInverseFourierTransform)`:
if `p` and `temporalFourierTransform p` are integrable and `p` is continuous at `t`, then
`temporalInverseFourierTransform (temporalFourierTransform p) t = p t`. -/
theorem temporalInverseFourierTransform_temporalFourierTransform {p : ℝ → ℂ} (hp : Integrable p)
    (hFp : Integrable (temporalFourierTransform p)) {t : ℝ} (hc : ContinuousAt p t) :
    temporalInverseFourierTransform (temporalFourierTransform p) t = p t := by
  rw [temporalInverseFourierTransform_eq_fourierInv]
  have hfun : (fun ξ : ℝ ↦ temporalFourierTransform p (-2 * Real.pi * ξ)) = 𝓕 p := by
    ext ξ
    rw [temporalFourierTransform_eq_fourier]
    field_simp [Real.pi_ne_zero]
  rw [hfun]
  have hFp' : Integrable (𝓕 p) := by
    rw [← hfun]
    exact hFp.comp_mul_left' (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  exact hp.fourierInv_fourier_eq hFp' hc

/-- Frequency-domain forward operator `𝒜 : C → Fin N_ω → Rec → Emit → ℂ` (Definition 1,
`eq:forward-operator`), mapping a sound-speed model `c` to the discrete-frequency,
emitter–receiver stack of complex pressure amplitudes
`𝒜_{(ω_m, r; e)}[c] = H(ω_m, r, e) g_c(ω_m, x_r; x_e) s(ω_m, x_e)` factoring point-source
Green's propagation `pointSourcePressure` with transducer angular-frequency response filter `H`
and discrete frequency selector `ωSample`. -/
def forwardOperator {d N_ω : ℕ} {Emit Rec C : Type*}
    (g : C → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (H : ℝ → Rec → Emit → ℂ) (ωSample : Fin N_ω → ℝ)
    (xRec : Rec → EuclideanSpace ℝ (Fin d)) (xEmit : Emit → EuclideanSpace ℝ (Fin d))
    (s : ℝ → EuclideanSpace ℝ (Fin d) → ℂ) (c : C) : Fin N_ω → Rec → Emit → ℂ :=
  fun m r e ↦ H (ωSample m) r e * pointSourcePressure (g c) s (ωSample m) (xRec r) (xEmit e)

theorem forwardOperator_apply {d N_ω : ℕ} {Emit Rec C : Type*}
    (g : C → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (H : ℝ → Rec → Emit → ℂ) (ωSample : Fin N_ω → ℝ)
    (xRec : Rec → EuclideanSpace ℝ (Fin d)) (xEmit : Emit → EuclideanSpace ℝ (Fin d))
    (s : ℝ → EuclideanSpace ℝ (Fin d) → ℂ) (c : C) (m : Fin N_ω) (r : Rec) (e : Emit) :
    forwardOperator g H ωSample xRec xEmit s c m r e =
      H (ωSample m) r e * pointSourcePressure (g c) s (ωSample m) (xRec r) (xEmit e) :=
  by rfl

@[simp, grind =]
theorem forwardOperator_zero_source {d N_ω : ℕ} {Emit Rec C : Type*}
    (g : C → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (H : ℝ → Rec → Emit → ℂ) (ωSample : Fin N_ω → ℝ)
    (xRec : Rec → EuclideanSpace ℝ (Fin d)) (xEmit : Emit → EuclideanSpace ℝ (Fin d))
    (c : C) :
    forwardOperator g H ωSample xRec xEmit 0 c = 0 := by
  ext m r e
  simp [forwardOperator_apply]

theorem forwardOperator_add_source {d N_ω : ℕ} {Emit Rec C : Type*}
    (g : C → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (H : ℝ → Rec → Emit → ℂ) (ωSample : Fin N_ω → ℝ)
    (xRec : Rec → EuclideanSpace ℝ (Fin d)) (xEmit : Emit → EuclideanSpace ℝ (Fin d))
    (s₁ s₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℂ) (c : C) :
    forwardOperator g H ωSample xRec xEmit (s₁ + s₂) c =
      forwardOperator g H ωSample xRec xEmit s₁ c +
        forwardOperator g H ωSample xRec xEmit s₂ c := by
  ext m r e
  simp [forwardOperator_apply, pointSourcePressure_add_source, mul_add]

@[simp, grind =]
theorem forwardOperator_smul_source {d N_ω : ℕ} {Emit Rec C : Type*}
    (g : C → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (H : ℝ → Rec → Emit → ℂ) (ωSample : Fin N_ω → ℝ)
    (xRec : Rec → EuclideanSpace ℝ (Fin d)) (xEmit : Emit → EuclideanSpace ℝ (Fin d))
    (a : ℂ) (s : ℝ → EuclideanSpace ℝ (Fin d) → ℂ) (c : C) :
    forwardOperator g H ωSample xRec xEmit (a • s) c =
      a • forwardOperator g H ωSample xRec xEmit s c := by
  ext m r e
  simp [forwardOperator_apply]
  ring

/-- Complex pressure residual `δp_res(ω, r; e) = p(ω, r; e) - p̂(ω, r; e)` between modelled and
measured complex pressure amplitudes across emitter–receiver pairs. -/
def pressureResidual {Emit Rec : Type*} (p pHat : ℝ → Rec → Emit → ℂ) (ω : ℝ) (r : Rec)
    (e : Emit) : ℂ :=
  p ω r e - pHat ω r e

lemma pressureResidual_def {Emit Rec : Type*} (p pHat : ℝ → Rec → Emit → ℂ) (ω : ℝ) (r : Rec)
    (e : Emit) :
    pressureResidual p pHat ω r e = p ω r e - pHat ω r e :=
  by rfl

@[simp, grind =]
theorem pressureResidual_self {Emit Rec : Type*} (p : ℝ → Rec → Emit → ℂ) (ω : ℝ) (r : Rec)
    (e : Emit) :
    pressureResidual p p ω r e = 0 := by
  simp [pressureResidual_def]

/-- Continuous-frequency `L²` nonlinear least-squares misfit objective
`ℱ(c) = (1 / 2) ∫ ∑_{e, r} ‖𝒜_{(ω, r; e)}[c] - p̂_{(ω, r; e)}‖² dω`. -/
noncomputable def misfitObjective {Emit Rec : Type*} [Fintype Emit] [Fintype Rec] {C : Type*}
    (A : C → ℝ → Rec → Emit → ℂ) (pHat : ℝ → Rec → Emit → ℂ) (c : C) : ℝ :=
  (1 / 2 : ℝ) * ∫ ω : ℝ, ∑ e : Emit, ∑ r : Rec, ‖A c ω r e - pHat ω r e‖ ^ 2

lemma misfitObjective_def {Emit Rec : Type*} [Fintype Emit] [Fintype Rec] {C : Type*}
    (A : C → ℝ → Rec → Emit → ℂ) (pHat : ℝ → Rec → Emit → ℂ) (c : C) :
    misfitObjective A pHat c =
      (1 / 2 : ℝ) * ∫ ω : ℝ, ∑ e : Emit, ∑ r : Rec, ‖A c ω r e - pHat ω r e‖ ^ 2 :=
  by rfl

/-- Discrete-frequency `L²` nonlinear least-squares misfit objective summed over a finite set of
selected frequencies `freqs : Finset ℝ`. -/
noncomputable def discreteMisfitObjective {Emit Rec : Type*} [Fintype Emit] [Fintype Rec]
    {C : Type*}
    (freqs : Finset ℝ) (A : C → ℝ → Rec → Emit → ℂ) (pHat : ℝ → Rec → Emit → ℂ) (c : C) : ℝ :=
  (1 / 2 : ℝ) * ∑ ω ∈ freqs, ∑ e : Emit, ∑ r : Rec, ‖A c ω r e - pHat ω r e‖ ^ 2

lemma discreteMisfitObjective_def {Emit Rec : Type*} [Fintype Emit] [Fintype Rec] {C : Type*}
    (freqs : Finset ℝ) (A : C → ℝ → Rec → Emit → ℂ) (pHat : ℝ → Rec → Emit → ℂ) (c : C) :
    discreteMisfitObjective freqs A pHat c =
      (1 / 2 : ℝ) * ∑ ω ∈ freqs, ∑ e : Emit, ∑ r : Rec, ‖A c ω r e - pHat ω r e‖ ^ 2 :=
  by rfl

/-- Reformulation of `misfitObjective` in terms of `pressureResidual`. -/
theorem misfitObjective_eq_pressureResidual {Emit Rec : Type*} [Fintype Emit] [Fintype Rec]
    {C : Type*} (A : C → ℝ → Rec → Emit → ℂ) (pHat : ℝ → Rec → Emit → ℂ) (c : C) :
    misfitObjective A pHat c =
      (1 / 2 : ℝ) * ∫ ω : ℝ, ∑ e : Emit, ∑ r : Rec, ‖pressureResidual (A c) pHat ω r e‖ ^ 2 :=
  by rfl

/-- Nonnegativity `0 ≤ misfitObjective A pHat c` of the continuous-frequency misfit objective. -/
theorem misfitObjective_nonneg {Emit Rec : Type*} [Fintype Emit] [Fintype Rec] {C : Type*}
    (A : C → ℝ → Rec → Emit → ℂ) (pHat : ℝ → Rec → Emit → ℂ) (c : C) :
    0 ≤ misfitObjective A pHat c := by
  rw [misfitObjective_def]
  exact mul_nonneg (by positivity)
    (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Nonnegativity `0 ≤ discreteMisfitObjective freqs A pHat c` of the discrete-frequency misfit
objective. -/
theorem discreteMisfitObjective_nonneg {Emit Rec : Type*} [Fintype Emit] [Fintype Rec] {C : Type*}
    (freqs : Finset ℝ) (A : C → ℝ → Rec → Emit → ℂ) (pHat : ℝ → Rec → Emit → ℂ) (c : C) :
    0 ≤ discreteMisfitObjective freqs A pHat c := by
  rw [discreteMisfitObjective_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp, grind =]
theorem misfitObjective_self {Emit Rec : Type*} [Fintype Emit] [Fintype Rec] {C : Type*}
    (A : C → ℝ → Rec → Emit → ℂ) (c : C) :
    misfitObjective A (A c) c = 0 := by
  simp [misfitObjective_def]

@[simp, grind =]
theorem discreteMisfitObjective_self {Emit Rec : Type*} [Fintype Emit] [Fintype Rec] {C : Type*}
    (freqs : Finset ℝ) (A : C → ℝ → Rec → Emit → ℂ) (c : C) :
    discreteMisfitObjective freqs A (A c) c = 0 := by
  simp [discreteMisfitObjective_def]

@[simp, grind =]
theorem discreteMisfitObjective_empty {Emit Rec : Type*} [Fintype Emit] [Fintype Rec] {C : Type*}
    (A : C → ℝ → Rec → Emit → ℂ) (pHat : ℝ → Rec → Emit → ℂ) (c : C) :
    discreteMisfitObjective ∅ A pHat c = 0 := by
  simp [discreteMisfitObjective_def]

/-- Exact-data global optimality: when the measured data equals `A cStar`, `cStar` is a global
minimizer of `misfitObjective A (A cStar)` over any candidate set `S`. -/
theorem isMinOn_misfitObjective_self {Emit Rec : Type*} [Fintype Emit] [Fintype Rec] {C : Type*}
    (A : C → ℝ → Rec → Emit → ℂ) (S : Set C) (cStar : C) :
    IsMinOn (misfitObjective A (A cStar)) S cStar := by
  intro c _
  change misfitObjective A (A cStar) cStar ≤ misfitObjective A (A cStar) c
  rw [misfitObjective_self]
  exact misfitObjective_nonneg A (A cStar) c

/-- Exact zero-characterization of `discreteMisfitObjective`: the discrete misfit vanishes if and
only if the forward prediction matches `pHat` across all selected frequencies and transducer pairs.
-/
theorem discreteMisfitObjective_eq_zero_iff {Emit Rec : Type*} [Fintype Emit] [Fintype Rec]
    {C : Type*} (freqs : Finset ℝ) (A : C → ℝ → Rec → Emit → ℂ) (pHat : ℝ → Rec → Emit → ℂ)
    (c : C) :
    discreteMisfitObjective freqs A pHat c = 0 ↔
      ∀ ω ∈ freqs, ∀ (r : Rec) (e : Emit), A c ω r e = pHat ω r e := by
  rw [discreteMisfitObjective_def, mul_eq_zero,
    or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h ω hω r e ↦ ?_, fun h ω hω ↦ ?_⟩
  · have he := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp (h ω hω) e (Finset.mem_univ e)
    have hr := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp he r (Finset.mem_univ r)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hr))
  · refine Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
    simp [h ω hω r e]

/-! ### Section 2: Lossy Helmholtz Operator, Attenuated Plane Waves, and Szabo Dispersion -/

/-- Frequency-domain lossy Helmholtz differential operator `(k̃(x)² + Δ) p(x)` with spatially
varying complex wavenumber `kTilde : EuclideanSpace ℝ (Fin d) → ℂ`. -/
noncomputable def lossyHelmholtzOp {d : ℕ} (kTilde : EuclideanSpace ℝ (Fin d) → ℂ)
    (p : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  kTilde x ^ 2 * p x + Δ p x

lemma lossyHelmholtzOp_def {d : ℕ} (kTilde : EuclideanSpace ℝ (Fin d) → ℂ)
    (p : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    lossyHelmholtzOp kTilde p x = kTilde x ^ 2 * p x + Δ p x :=
  by rfl

@[simp, grind =]
theorem lossyHelmholtzOp_zero {d : ℕ} (kTilde : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    lossyHelmholtzOp kTilde 0 x = 0 := by
  change kTilde x ^ 2 * 0 + Δ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℂ)) x = 0
  simp

/-- Constant-wavenumber evaluation `(k₀² + Δ) p(x)` of `lossyHelmholtzOp`. -/
theorem lossyHelmholtzOp_const_wavenumber {d : ℕ} (k₀ : ℂ) (p : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    lossyHelmholtzOp (fun _ ↦ k₀) p x = k₀ ^ 2 * p x + Δ p x :=
  by rfl

/-- Additivity of `lossyHelmholtzOp` at `x` for `C²` complex pressure fields. -/
theorem lossyHelmholtzOp_add {d : ℕ} (kTilde : EuclideanSpace ℝ (Fin d) → ℂ)
    {p q : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hp : ContDiffAt ℝ 2 p x) (hq : ContDiffAt ℝ 2 q x) :
    lossyHelmholtzOp kTilde (p + q) x =
      lossyHelmholtzOp kTilde p x + lossyHelmholtzOp kTilde q x := by
  rw [lossyHelmholtzOp_def, lossyHelmholtzOp_def, lossyHelmholtzOp_def, hp.laplacian_add hq,
    Pi.add_apply]
  ring

/-- `ℂ`-linearity of `lossyHelmholtzOp` at `x` for a `C²` complex pressure field. -/
theorem lossyHelmholtzOp_smul {d : ℕ} (kTilde : EuclideanSpace ℝ (Fin d) → ℂ) (c : ℂ)
    {p : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hp : ContDiffAt ℝ 2 p x) :
    lossyHelmholtzOp kTilde (c • p) x = c * lossyHelmholtzOp kTilde p x := by
  rw [lossyHelmholtzOp_def, lossyHelmholtzOp_def, InnerProductSpace.laplacian_smul c hp,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- Real part `(Δ p x).re = Δ (fun y ↦ (p y).re) x` of the Laplacian of a `C²` complex field. -/
theorem re_laplacian {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hp : ContDiffAt ℝ 2 p x) :
    (Δ p x).re = Δ (fun y ↦ (p y).re) x :=
  by exact (hp.laplacian_CLM_comp_left (l := Complex.reCLM)).symm

/-- Imaginary part `(Δ p x).im = Δ (fun y ↦ (p y).im) x` of the Laplacian of a `C²` complex
field. -/
theorem im_laplacian {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hp : ContDiffAt ℝ 2 p x) :
    (Δ p x).im = Δ (fun y ↦ (p y).im) x :=
  by exact (hp.laplacian_CLM_comp_left (l := Complex.imCLM)).symm

/-- Real part of `lossyHelmholtzOp kTilde p x` for a `C²` complex pressure field `p`. -/
theorem re_lossyHelmholtzOp {d : ℕ} (kTilde : EuclideanSpace ℝ (Fin d) → ℂ)
    {p : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hp : ContDiffAt ℝ 2 p x) :
    (lossyHelmholtzOp kTilde p x).re =
      (kTilde x ^ 2 * p x).re + Δ (fun y ↦ (p y).re) x := by
  rw [lossyHelmholtzOp_def, Complex.add_re, re_laplacian hp]

/-- Imaginary part of `lossyHelmholtzOp kTilde p x` for a `C²` complex pressure field `p`. -/
theorem im_lossyHelmholtzOp {d : ℕ} (kTilde : EuclideanSpace ℝ (Fin d) → ℂ)
    {p : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hp : ContDiffAt ℝ 2 p x) :
    (lossyHelmholtzOp kTilde p x).im =
      (kTilde x ^ 2 * p x).im + Δ (fun y ↦ (p y).im) x := by
  rw [lossyHelmholtzOp_def, Complex.add_im, im_laplacian hp]

/-- Real wavenumber `k = ω / c_p` associated with angular frequency `ω` and phase speed `c_p`. -/
noncomputable def phaseWavenumber (ω c_p : ℝ) : ℝ :=
  ω / c_p

theorem phaseWavenumber_apply (ω c_p : ℝ) : phaseWavenumber ω c_p = ω / c_p := by rfl

/-- Imaginary part `k_i = α (k / ‖k‖)` of the complex wavevector aligned with the propagation
wavevector `kVec` and absorption coefficient `α`. -/
noncomputable def imagWavevector {d : ℕ} (kVec : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  (α / ‖kVec‖) • kVec

lemma imagWavevector_def {d : ℕ} (kVec : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    imagWavevector kVec α = (α / ‖kVec‖) • kVec :=
  by rfl

@[simp, grind =]
theorem imagWavevector_zero_absorption {d : ℕ} (kVec : EuclideanSpace ℝ (Fin d)) :
    imagWavevector kVec 0 = 0 := by
  simp [imagWavevector_def]

@[simp, grind =]
theorem imagWavevector_zero_vec {d : ℕ} (α : ℝ) :
    imagWavevector (0 : EuclideanSpace ℝ (Fin d)) α = 0 := by
  simp [imagWavevector_def]

/-- Norm identity `‖imagWavevector kVec α‖ = |α|` for any nonzero propagation wavevector
`kVec ≠ 0`. -/
theorem norm_imagWavevector {d : ℕ} {kVec : EuclideanSpace ℝ (Fin d)} (hk : kVec ≠ 0) (α : ℝ) :
    ‖imagWavevector kVec α‖ = |α| := by
  have hnorm : 0 < ‖kVec‖ := norm_pos_iff.mpr hk
  rw [imagWavevector_def, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hnorm,
    div_mul_cancel₀ _ hnorm.ne']

/-- `j`-th coordinate `k̃_j = k_j + i (k_i)_j` of the complex wavevector `k̃ = k + i k_i`. -/
noncomputable def complexWavevector {d : ℕ} (kVec : EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (j : Fin d) : ℂ :=
  (kVec j : ℂ) + Complex.I * (imagWavevector kVec α j : ℂ)

lemma complexWavevector_def {d : ℕ} (kVec : EuclideanSpace ℝ (Fin d)) (α : ℝ) (j : Fin d) :
    complexWavevector kVec α j = (kVec j : ℂ) + Complex.I * (imagWavevector kVec α j : ℂ) :=
  by rfl

@[simp, grind =]
theorem re_complexWavevector {d : ℕ} (kVec : EuclideanSpace ℝ (Fin d)) (α : ℝ) (j : Fin d) :
    (complexWavevector kVec α j).re = kVec j := by
  simp [complexWavevector_def]

@[simp, grind =]
theorem im_complexWavevector {d : ℕ} (kVec : EuclideanSpace ℝ (Fin d)) (α : ℝ) (j : Fin d) :
    (complexWavevector kVec α j).im = imagWavevector kVec α j := by
  simp [complexWavevector_def]

@[simp, grind =]
theorem complexWavevector_zero_absorption {d : ℕ} (kVec : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    complexWavevector kVec 0 j = kVec j := by
  simp [complexWavevector_def]

/-- Spatial attenuated plane wave `exp(i k̃ · x)` with complex wavevector `k̃ = k + i α (k / ‖k‖)`.
-/
noncomputable def spatialPlaneWave {d : ℕ} (kVec : EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (Complex.I * ∑ j : Fin d, complexWavevector kVec α j * (x j : ℂ))

lemma spatialPlaneWave_def {d : ℕ} (kVec : EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialPlaneWave kVec α x =
      Complex.exp (Complex.I * ∑ j : Fin d, complexWavevector kVec α j * (x j : ℂ)) :=
  by rfl

@[simp, grind =]
theorem spatialPlaneWave_zero {d : ℕ} (kVec : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    spatialPlaneWave kVec α 0 = 1 := by
  simp [spatialPlaneWave_def]

/-- Space-time attenuated plane wave `exp(i (k̃ · x - ω t))` factoring into `spatialPlaneWave` and
harmonic time dependence `exp(-i ω t)`. -/
noncomputable def planeWave {d : ℕ} (kVec : EuclideanSpace ℝ (Fin d)) (α ω : ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (t : ℝ) : ℂ :=
  spatialPlaneWave kVec α x * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))

lemma planeWave_def {d : ℕ} (kVec : EuclideanSpace ℝ (Fin d)) (α ω : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    planeWave kVec α ω x t =
      spatialPlaneWave kVec α x * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) :=
  by rfl

@[simp, grind =]
theorem planeWave_zero_time {d : ℕ} (kVec : EuclideanSpace ℝ (Fin d)) (α ω : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    planeWave kVec α ω x 0 = spatialPlaneWave kVec α x := by
  simp [planeWave_def]

@[grind =]
theorem planeWave_zero_zero {d : ℕ} (kVec : EuclideanSpace ℝ (Fin d)) (α ω : ℝ) :
    planeWave kVec α ω 0 0 = 1 := by
  simp [planeWave_def]

/-- Factorization of `spatialPlaneWave kVec α x` into real exponential attenuation
`exp(-α ⟪‖kVec‖⁻¹ • kVec, x⟫)` along the unit wavevector times oscillatory phase `exp(i ⟪kVec, x⟫)`.
-/
theorem spatialPlaneWave_eq_exp_attenuation_mul_phase {d : ℕ} (kVec : EuclideanSpace ℝ (Fin d))
    (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spatialPlaneWave kVec α x =
      (Real.exp (-α * ⟪‖kVec‖⁻¹ • kVec, x⟫_ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪kVec, x⟫_ℝ : ℂ)) := by
  rw [spatialPlaneWave_def, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  have hinner : ⟪kVec, x⟫_ℝ = ∑ j : Fin d, kVec j * x j := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm (x j) (kVec j)
  rw [real_inner_smul_left, hinner]
  simp_rw [complexWavevector_def, imagWavevector_def, PiLp.smul_apply, smul_eq_mul]
  push_cast
  simp_rw [div_eq_mul_inv, add_mul, Finset.sum_add_distrib, mul_add]
  have hsum : ∑ j : Fin d, Complex.I * ((α : ℂ) * (‖kVec‖ : ℂ)⁻¹ * (kVec j : ℂ)) * (x j : ℂ) =
      Complex.I * (α : ℂ) * (‖kVec‖ : ℂ)⁻¹ * ∑ j : Fin d, (kVec j : ℂ) * (x j : ℂ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Complex wavevector square-sum identity `∑ j, k̃_j² = (‖kVec‖ + i α)²` for `kVec ≠ 0`. -/
theorem sum_sq_complexWavevector {d : ℕ} {kVec : EuclideanSpace ℝ (Fin d)} (hk : kVec ≠ 0)
    (α : ℝ) :
    ∑ j : Fin d, complexWavevector kVec α j ^ 2 = ((‖kVec‖ : ℂ) + Complex.I * (α : ℂ)) ^ 2 := by
  have hnorm : (‖kVec‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hk).ne'
  have hfactor : ∀ j : Fin d, complexWavevector kVec α j ^ 2 =
      (1 + Complex.I * ((α : ℂ) / (‖kVec‖ : ℂ))) ^ 2 * (kVec j : ℂ) ^ 2 := fun j ↦ by
    rw [complexWavevector_def, imagWavevector_def, PiLp.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hsq : ∑ j : Fin d, (kVec j : ℂ) ^ 2 = (‖kVec‖ : ℂ) ^ 2 := by
    have hr : ‖kVec‖ ^ 2 = ∑ j : Fin d, kVec j ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦ (sq (kVec j)).symm
    exact_mod_cast hr.symm
  simp_rw [hfactor, ← Finset.mul_sum, hsq]
  field_simp [hnorm]

private lemma laplacian_cexp_linear {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Δ (fun y ↦ Complex.exp (L y)) x =
      (∑ j : Fin d, L (EuclideanSpace.basisFun (Fin d) ℝ j) ^ 2) * Complex.exp (L x) := by
  let f : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦ Complex.exp (L y)
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hfd1 : ∀ y, HasFDerivAt f (f y • L) y := fun y ↦ by
    have hexp : HasFDerivAt Complex.exp
        (f y • ContinuousLinearMap.id ℝ ℂ) (L y) := by
      refine HasFDerivAt.congr_fderiv
        ((Complex.hasDerivAt_exp (L y)).hasFDerivAt.restrictScalars ℝ) ?_
      ext z; simp [f, mul_comm]
    exact (hexp.comp y L.hasFDerivAt).congr_fderiv (by ext v; simp)
  have hf_eq : fderiv ℝ f = fun y ↦ f y • L := funext fun y ↦ (hfd1 y).fderiv
  have hf'_diff : DifferentiableAt ℝ (fderiv ℝ f) x := by
    rw [hf_eq]
    exact (hfd1 x).differentiableAt.smul (differentiableAt_const L)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hf'_diff]
  have hterm : ∀ j : Fin d,
      fderiv ℝ (fun y ↦ fderiv ℝ f y (b j)) x (b j) = L (b j) ^ 2 * f x := fun j ↦ by
    have hdir : (fun y ↦ fderiv ℝ f y (b j)) = fun y ↦ f y * L (b j) := by
      ext y; rw [hf_eq]; simp
    rw [hdir]
    have hd2 : HasFDerivAt (fun y ↦ f y * L (b j)) (L (b j) • (f x • L)) x := by
      simpa [mul_comm] using (hfd1 x).mul_const (L (b j))
    rw [hd2.fderiv]
    simp only [smul_apply, smul_eq_mul]
    ring
  simp_rw [hterm, ← Finset.sum_mul]
  rfl

/-- **Exact Lossy Helmholtz Plane-Wave Theorem**: for any nonzero real wavevector `kVec ≠ 0` and
absorption coefficient `α`, the spatial plane wave `spatialPlaneWave kVec α` satisfies the
homogeneous lossy Helmholtz PDE `((‖kVec‖ + i α)² + Δ) p = 0` everywhere on `ℝ^d`. -/
theorem lossyHelmholtzOp_spatialPlaneWave_eq_zero {d : ℕ} {kVec : EuclideanSpace ℝ (Fin d)}
    (hk : kVec ≠ 0) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    lossyHelmholtzOp (fun _ ↦ (‖kVec‖ : ℂ) + Complex.I * (α : ℂ)) (spatialPlaneWave kVec α) x =
      0 := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ :=
    ∑ j : Fin d, (Complex.I * complexWavevector kVec α j) •
      (Complex.ofRealCLM.comp (EuclideanSpace.proj j))
  have hL_apply : ∀ y : EuclideanSpace ℝ (Fin d),
      L y = Complex.I * ∑ j : Fin d, complexWavevector kVec α j * (y j : ℂ) := fun y ↦ by
    simp [L, Finset.mul_sum, mul_assoc]
  have hfun : spatialPlaneWave kVec α = fun y ↦ Complex.exp (L y) := by
    ext y; rw [spatialPlaneWave_def, hL_apply]
  have hLb : ∀ j : Fin d,
      L (EuclideanSpace.basisFun (Fin d) ℝ j) ^ 2 = -(complexWavevector kVec α j ^ 2) := fun j ↦ by
    have hcoord : ∀ m : Fin d,
        ((EuclideanSpace.basisFun (Fin d) ℝ j m : ℝ) : ℂ) = if m = j then 1 else 0 := fun m ↦ by
      simp only [EuclideanSpace.basisFun_apply, PiLp.single_apply]
      split_ifs <;> simp
    rw [hL_apply]
    simp_rw [hcoord, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring_nf; rw [Complex.I_sq]; ring
  rw [lossyHelmholtzOp_def, hfun, laplacian_cexp_linear L x]
  simp_rw [hLb, Finset.sum_neg_distrib, sum_sq_complexWavevector hk α]
  ring

/-- Spatially varying real wavenumber field `k(x) = ζ(ω, c(x), α(x))` induced by a general
dispersion relation `ζ`. -/
def dispersionWavenumberField {d : ℕ} (ζ : ℝ → ℝ → ℝ → ℝ) (ω : ℝ)
    (c α : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ζ ω (c x) (α x)

theorem dispersionWavenumberField_apply {d : ℕ} (ζ : ℝ → ℝ → ℝ → ℝ) (ω : ℝ)
    (c α : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dispersionWavenumberField ζ ω c α x = ζ ω (c x) (α x) :=
  by rfl

/-- Szabo frequency power-law absorption `α(ω) = α₀ ω^y`. -/
noncomputable def szaboAbsorption (α₀ y ω : ℝ) : ℝ :=
  α₀ * ω ^ y

lemma szaboAbsorption_def (α₀ y ω : ℝ) : szaboAbsorption α₀ y ω = α₀ * ω ^ y := by rfl

@[simp, grind =]
theorem szaboAbsorption_zero_coeff (y ω : ℝ) : szaboAbsorption 0 y ω = 0 := by
  simp [szaboAbsorption_def]

/-- Fractional time-derivative damping coefficient `2 α₀ / (c cos(π y / 2))` in Szabo's time-domain
absorbing wave equation. -/
noncomputable def szaboDampingCoeff (c α₀ y : ℝ) : ℝ :=
  2 * α₀ / (c * Real.cos (Real.pi * y / 2))

lemma szaboDampingCoeff_def (c α₀ y : ℝ) :
    szaboDampingCoeff c α₀ y = 2 * α₀ / (c * Real.cos (Real.pi * y / 2)) :=
  by rfl

@[simp, grind =]
theorem szaboDampingCoeff_zero_coeff (c y : ℝ) : szaboDampingCoeff c 0 y = 0 := by
  simp [szaboDampingCoeff_def]

/-- Real dispersive wavenumber `k = ω / c + α tan(π y / 2)` of the Szabo power-law absorption
model. -/
noncomputable def szaboRealWavenumber (c α y ω : ℝ) : ℝ :=
  ω / c + α * Real.tan (Real.pi * y / 2)

lemma szaboRealWavenumber_def (c α y ω : ℝ) :
    szaboRealWavenumber c α y ω = ω / c + α * Real.tan (Real.pi * y / 2) :=
  by rfl

/-- Complex wavenumber `k̃ = k + i α` of the Szabo power-law absorption model. -/
noncomputable def szaboComplexWavenumber (c α y ω : ℝ) : ℂ :=
  (szaboRealWavenumber c α y ω : ℂ) + Complex.I * (α : ℂ)

lemma szaboComplexWavenumber_def (c α y ω : ℝ) :
    szaboComplexWavenumber c α y ω = (szaboRealWavenumber c α y ω : ℂ) + Complex.I * (α : ℂ) :=
  by rfl

@[simp, grind =]
theorem re_szaboComplexWavenumber (c α y ω : ℝ) :
    (szaboComplexWavenumber c α y ω).re = szaboRealWavenumber c α y ω := by
  simp [szaboComplexWavenumber_def]

@[simp, grind =]
theorem im_szaboComplexWavenumber (c α y ω : ℝ) :
    (szaboComplexWavenumber c α y ω).im = α := by
  simp [szaboComplexWavenumber_def]

/-- Szabo complex dispersion equation `k̃ = ω / c + α (tan(π y / 2) + i)`. -/
theorem szaboComplexWavenumber_eq_add_mul_tan_add_I (c α y ω : ℝ) :
    szaboComplexWavenumber c α y ω =
      (ω / c : ℂ) + (α : ℂ) * ((Real.tan (Real.pi * y / 2) : ℂ) + Complex.I) := by
  rw [szaboComplexWavenumber_def, szaboRealWavenumber_def]
  push_cast
  ring

@[simp, grind =]
theorem szaboRealWavenumber_zero_absorption (c y ω : ℝ) :
    szaboRealWavenumber c 0 y ω = ω / c := by
  simp [szaboRealWavenumber_def]

@[simp, grind =]
theorem szaboComplexWavenumber_zero_absorption (c y ω : ℝ) :
    szaboComplexWavenumber c 0 y ω = (ω / c : ℂ) := by
  simp [szaboComplexWavenumber_def]

/-- At quadratic power-law exponent `y = 2`, `tan(π · 2 / 2) = tan π = 0`, so Szabo's dispersive
real wavenumber reduces to the dispersionless acoustic wavenumber `ω / c`. -/
@[simp, grind =]
theorem szaboRealWavenumber_two (c α ω : ℝ) :
    szaboRealWavenumber c α 2 ω = ω / c := by
  rw [szaboRealWavenumber_def, mul_div_cancel_right₀ Real.pi two_ne_zero, Real.tan_pi, mul_zero,
    add_zero]

/-- Derivative `∂k / ∂c = -ω / c²` of Szabo's real wavenumber with respect to sound speed `c ≠ 0`
(the dispersion term `α tan(π y / 2)` is independent of `c`). -/
theorem hasDerivAt_szaboRealWavenumber_soundSpeed {c : ℝ} (hc : c ≠ 0) (α y ω : ℝ) :
    HasDerivAt (fun c' ↦ szaboRealWavenumber c' α y ω) (-ω / c ^ 2) c := by
  have hd : HasDerivAt (fun c' : ℝ ↦ ω * c'⁻¹ + α * Real.tan (Real.pi * y / 2))
      (ω * -(c ^ 2)⁻¹) c :=
    (((hasDerivAt_inv hc).const_mul ω).add_const (α * Real.tan (Real.pi * y / 2)))
  refine (hd.congr_of_eventuallyEq (.of_forall fun c' ↦ ?_)).congr_deriv ?_
  · dsimp only; rw [szaboRealWavenumber_def, div_eq_mul_inv]
  · ring

/-- Pointwise sound-speed derivative `deriv (fun c' ↦ szaboRealWavenumber c' α y ω) c = -ω / c²`
for `c ≠ 0`. -/
theorem deriv_szaboRealWavenumber_soundSpeed {c : ℝ} (hc : c ≠ 0) (α y ω : ℝ) :
    deriv (fun c' ↦ szaboRealWavenumber c' α y ω) c = -ω / c ^ 2 :=
  by exact (hasDerivAt_szaboRealWavenumber_soundSpeed hc α y ω).deriv

/-- Frequency-domain Helmholtz symbol identity connecting Szabo's fractional-derivative wave
equation (`eq:second-order-lossy`) to the first-order expansion of the Szabo complex dispersion
relation (`eq:szabo_dispersion_equation`): for `0 < c`, `0 < ω`, and `cos(π y / 2) ≠ 0`,
`(ω / c)² - (2 α₀ / (c cos(π y / 2))) ω^{y+1} (-sin(π y / 2) - i cos(π y / 2))` equals
`(ω / c)² + 2 (ω / c) α(ω) (tan(π y / 2) + i)`. -/
theorem szabo_freq_symbol_eq {c α₀ y ω : ℝ} (hc : 0 < c) (hω : 0 < ω)
    (hcos : Real.cos (Real.pi * y / 2) ≠ 0) :
    (ω / c : ℂ) ^ 2 - (szaboDampingCoeff c α₀ y : ℂ) *
        ((ω ^ (y + 1) : ℝ) * (-(Real.sin (Real.pi * y / 2) : ℂ) -
          Complex.I * (Real.cos (Real.pi * y / 2) : ℂ))) =
      (ω / c : ℂ) ^ 2 + 2 * (ω / c : ℂ) * (szaboAbsorption α₀ y ω : ℂ) *
        ((Real.tan (Real.pi * y / 2) : ℂ) + Complex.I) := by
  have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hcosc : (Real.cos (Real.pi * y / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos
  rw [szaboDampingCoeff_def, szaboAbsorption_def, Real.rpow_add hω, Real.rpow_one,
    Real.tan_eq_sin_div_cos]
  push_cast at hcosc ⊢
  field_simp [hcc, hcosc]
  ring

/-- Quadratic expansion of `szaboComplexWavenumber c (szaboAbsorption α₀ y ω) y ω ^ 2` separating
the first-order `O(α)` symbol from the `O(α²)` term. -/
theorem szaboComplexWavenumber_sq_eq (c α₀ y ω : ℝ) :
    szaboComplexWavenumber c (szaboAbsorption α₀ y ω) y ω ^ 2 =
      ((ω / c : ℂ) ^ 2 + 2 * (ω / c : ℂ) * (szaboAbsorption α₀ y ω : ℂ) *
          ((Real.tan (Real.pi * y / 2) : ℂ) + Complex.I)) +
        ((szaboAbsorption α₀ y ω : ℂ) * ((Real.tan (Real.pi * y / 2) : ℂ) + Complex.I)) ^ 2 := by
  rw [szaboComplexWavenumber_eq_add_mul_tan_add_I]
  ring

/-- **Classical 2D Helmholtz PDE off the diagonal** written with `lossyHelmholtzOp`:
`(k₀² + Δ_y) g_{0, 2D}(y; x') = 0` at `y = x` for `0 < k₀` and `x ≠ x'`. -/
theorem lossyHelmholtzOp_greensHomog2D_eq_zero {k₀ : ℝ} (hk₀ : 0 < k₀)
    {x x' : EuclideanSpace ℝ (Fin 2)} (hxx' : x ≠ x') :
    lossyHelmholtzOp (fun _ ↦ (k₀ : ℂ)) (fun y ↦ greensHomog2D k₀ y x') x = 0 :=
  by exact helmholtz_greensHomog2D_eq_zero hk₀ hxx'

/-- **Classical 3D Helmholtz PDE off the diagonal** written with `lossyHelmholtzOp`:
`(k₀² + Δ_y) g_{0, 3D}(y; x') = 0` at `y = x` for `x ≠ x'`. -/
theorem lossyHelmholtzOp_greensHomog3D_eq_zero (k₀ : ℝ) {x x' : EuclideanSpace ℝ (Fin 3)}
    (hxx' : x ≠ x') :
    lossyHelmholtzOp (fun _ ↦ (k₀ : ℂ)) (fun y ↦ greensHomog3D k₀ y x') x = 0 :=
  by exact helmholtz_greensHomog3D_eq_zero k₀ hxx'

end Papers.arxiv_2105_14098
