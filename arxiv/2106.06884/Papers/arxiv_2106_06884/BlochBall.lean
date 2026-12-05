module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusef Maleki, "Stereographic Geometry of
   Coherence and Which-path Information", arXiv:2106.06884 (v1),
   https://arxiv.org/abs/2106.06884, DOI: https://doi.org/10.1364/OL.44.005513. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06884.ComplementaritySubspaces
public import PaperLib.InformationTheory.QuantumEntropy.BlochSphere
public import PaperLib.Analysis.Matrix.NumericalRangeTwo

/-!
# Bloch-Sphere Parametrization, Mixed-State Purity Law, and $B^3$ Stratification

Formalizes the reduced photon density matrix on product states, the Bloch-ball coordinate vector
`blochBallVec` with its canonical bridge to `Matrix.blochMap`, pure-qubit Bloch parametrization
`blochState` bridged to `QuantumInformation.blochState`, the mixed-state purity relation
$V^2 + D^2 = 2\mathrm{Tr}(\rho_{\mathrm{ph}}^2) - 1$, and the $B^3$ concentric-shell
stratification (Fig. 1) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2106_06884

open scoped Quaternion InnerProductSpace Kronecker Matrix OnePoint

/-! ### Section 1: Reduced Photon Density Matrix, Pure-Qubit Bloch Sphere, and Mixed-State Purity -/

/-- Tracing out a normalized second-qubit fiber `v` (`‖v‖ = 1`) from `u ⊗ v` recovers the pure
single-qubit density matrix `Matrix.pureStateDensity u`. -/
theorem rhoPhoton_tensorVec (u : EuclideanSpace ℂ (Fin 2))
    {v : EuclideanSpace ℂ (Fin 2)} (hv : ‖v‖ = 1) :
    rhoPhoton (tensorVec u v) = Matrix.pureStateDensity u := by
  rw [rhoPhoton_def]; dsimp only; rw [Matrix.pureStateDensity_def, Matrix.pureStateDensity_def]
  have h : (tensorVec u v).ofLp = fun p : Fin 2 × Fin 2 ↦ u.ofLp p.1 * v.ofLp p.2 :=
    funext (tensorVec_apply u v)
  rw [h]
  exact Matrix.partialTraceRight_pureVecDensity_prod v.ofLp
    (by rw [← EuclideanSpace.norm_sq_eq v, hv, one_pow])
/-- Stereographic coordinate `x₀` expressed solely via `rhoPhoton ψ`. -/
theorem stereoCoord_zero_eq_rhoPhoton (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    stereoCoord ψ 0 = (rhoPhoton ψ 0 0).re - (rhoPhoton ψ 1 1).re := by
  rw [stereoCoord_zero, rhoPhoton_apply_00, rhoPhoton_apply_11, Complex.ofReal_re,
    Complex.ofReal_re]
/-- Stereographic coordinate `x₁` expressed solely via `rhoPhoton ψ`. -/
theorem stereoCoord_one_eq_rhoPhoton (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    stereoCoord ψ 1 = 2 * (rhoPhoton ψ 0 1).re := by rw [stereoCoord_one, rhoPhoton_apply_01]
/-- Stereographic coordinate `x₂` expressed solely via `rhoPhoton ψ`. -/
theorem stereoCoord_two_eq_rhoPhoton (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    stereoCoord ψ 2 = 2 * (rhoPhoton ψ 0 1).im := by rw [stereoCoord_two, rhoPhoton_apply_01]

/-- Photon Bloch-ball coordinate vector `(x₀, x₁, x₂) ∈ ℝ³` extracted from `stereoCoord`. -/
noncomputable def blochBallVec
    (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[stereoCoord ψ 0, stereoCoord ψ 1, stereoCoord ψ 2]
/-- Definitional expansion of `blochBallVec`. -/
theorem blochBallVec_def : blochBallVec = fun ψ ↦
    !₂[stereoCoord ψ 0, stereoCoord ψ 1, stereoCoord ψ 2] := by rfl
/-- Coordinate evaluation of `blochBallVec`. -/
@[simp] theorem blochBallVec_apply (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) (i : Fin 3) :
    blochBallVec ψ i = ![stereoCoord ψ 0, stereoCoord ψ 1, stereoCoord ψ 2] i := by rfl
/-- Zeroth Bloch-ball coordinate `x₀`. -/
theorem blochBallVec_zero (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    blochBallVec ψ 0 = stereoCoord ψ 0 := by rfl
/-- First Bloch-ball coordinate `x₁`. -/
theorem blochBallVec_one (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    blochBallVec ψ 1 = stereoCoord ψ 1 := by rfl
/-- Second Bloch-ball coordinate `x₂`. -/
theorem blochBallVec_two (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    blochBallVec ψ 2 = stereoCoord ψ 2 := by rfl
/-- On product states `u ⊗ v` with `‖v‖ = 1`, `blochBallVec (tensorVec u v)` is independent of
the second-qubit $S^3$ fiber `v`. -/
theorem blochBallVec_tensorVec (u : EuclideanSpace ℂ (Fin 2))
    {v : EuclideanSpace ℂ (Fin 2)} (hv : ‖v‖ = 1) :
    blochBallVec (tensorVec u v) =
      !₂[‖u.ofLp 0‖ ^ 2 - ‖u.ofLp 1‖ ^ 2, 2 * (star (u.ofLp 1) * u.ofLp 0).re,
        2 * (star (u.ofLp 1) * u.ofLp 0).im] := by
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, blochBallVec_apply]
  · change stereoCoord (tensorVec u v) 0 = ‖u.ofLp 0‖ ^ 2 - ‖u.ofLp 1‖ ^ 2
    rw [stereoCoord_zero, q1NormSq_tensorVec, q2NormSq_tensorVec, hv, one_pow, mul_one, mul_one]
  · change stereoCoord (tensorVec u v) 1 = 2 * (star (u.ofLp 1) * u.ofLp 0).re
    rw [stereoCoord_one, pi1_tensorVec, hv, one_pow, Complex.ofReal_one, mul_one]
  · change stereoCoord (tensorVec u v) 2 = 2 * (star (u.ofLp 1) * u.ofLp 0).im
    rw [stereoCoord_two, pi1_tensorVec, hv, one_pow, Complex.ofReal_one, mul_one]
/-- Bridge between `blochBallVec (tensorVec u v)` and the canonical `Matrix.blochMap u` from
`PaperLib.Analysis.Matrix.NumericalRangeTwo`, accounting for the conjugate sign convention on
the imaginary coordinate. -/
theorem blochBallVec_tensorVec_eq_blochMap (u : EuclideanSpace ℂ (Fin 2))
    {v : EuclideanSpace ℂ (Fin 2)} (hv : ‖v‖ = 1) :
    blochBallVec (tensorVec u v) =
      !₂[Matrix.blochMap u 0, Matrix.blochMap u 1, -Matrix.blochMap u 2] := by
  rw [blochBallVec_tensorVec u hv]; ext i; fin_cases i
  · simp [Matrix.blochMap_def]
  · simp [Matrix.blochMap_def, Complex.mul_re]; ring
  · simp [Matrix.blochMap_def, Complex.mul_im]; ring

/-- Pure single-qubit state $\cos(\theta/2)|0\rangle + e^{i\varphi}\sin(\theta/2)|1\rangle$ on the
Bloch sphere. -/
noncomputable def blochState (θ φ : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  !₂[(Real.cos (θ / 2) : ℂ), Complex.exp (Complex.I * (φ : ℂ)) * Real.sin (θ / 2)]
/-- Definitional expansion of `blochState`. -/
theorem blochState_def : blochState = fun θ (φ : ℝ) ↦
    !₂[(Real.cos (θ / 2) : ℂ), Complex.exp (Complex.I * (φ : ℂ)) * Real.sin (θ / 2)] := by rfl
/-- Coordinatewise evaluation of `blochState`. -/
@[simp] theorem blochState_apply (θ φ : ℝ) (i : Fin 2) :
    (blochState θ φ).ofLp i =
      ![(Real.cos (θ / 2) : ℂ), Complex.exp (Complex.I * (φ : ℂ)) * Real.sin (θ / 2)] i := by rfl
private lemma norm_blochState_zero (θ φ : ℝ) :
    ‖(blochState θ φ).ofLp 0‖ = |Real.cos (θ / 2)| := by
  rw [blochState_apply, Matrix.cons_val_zero, Complex.norm_real, Real.norm_eq_abs]
private lemma norm_blochState_one (θ φ : ℝ) :
    ‖(blochState θ φ).ofLp 1‖ = |Real.sin (θ / 2)| := by
  rw [blochState_apply, Matrix.cons_val_one, Matrix.cons_val_zero, norm_mul,
    mul_comm (Complex.I : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
/-- Every `blochState θ φ` is normalized (`‖blochState θ φ‖ = 1`). -/
theorem norm_blochState (θ φ : ℝ) : ‖blochState θ φ‖ = 1 := by
  refine norm_of_sq_eq_one ?_
  rw [norm_fin2_sq, norm_blochState_zero, norm_blochState_one, sq_abs, sq_abs]
  exact Real.cos_sq_add_sin_sq (θ / 2)
/-- Visibility of `blochState θ φ ⊗ v` for any normalized fiber state `‖v‖ = 1`. -/
theorem visibility_tensorVec_blochState (θ φ : ℝ) {v : EuclideanSpace ℂ (Fin 2)}
    (hv : ‖v‖ = 1) :
    visibility (tensorVec (blochState θ φ) v) = 2 * |Real.sin (θ / 2) * Real.cos (θ / 2)| := by
  rw [visibility_eq_matrixVisibility_rhoPhoton, matrixVisibility_apply,
    rhoPhoton_tensorVec (blochState θ φ) hv, Matrix.pureStateDensity_apply, norm_mul, norm_star,
    norm_blochState_zero, norm_blochState_one, mul_comm |Real.cos (θ / 2)|, abs_mul]
/-- For $\theta \in [0, \pi]$, visibility of `blochState θ φ ⊗ v` simplifies to
$2 \sin(\theta/2)\cos(\theta/2)$. -/
theorem visibility_tensorVec_blochState_of_mem_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi)
    (φ : ℝ) {v : EuclideanSpace ℂ (Fin 2)} (hv : ‖v‖ = 1) :
    visibility (tensorVec (blochState θ φ) v) = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
  have hsin : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩
  have hcos : 0 ≤ Real.cos (θ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  rw [visibility_tensorVec_blochState θ φ hv, abs_of_nonneg (mul_nonneg hsin hcos), mul_assoc]
/-- Predictability of `blochState θ φ ⊗ v` for any normalized fiber state `‖v‖ = 1`. -/
theorem predictability_tensorVec_blochState (θ φ : ℝ) {v : EuclideanSpace ℂ (Fin 2)}
    (hv : ‖v‖ = 1) :
    predictability (tensorVec (blochState θ φ) v) =
      |Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2| := by
  rw [predictability_apply, q1NormSq_tensorVec, q2NormSq_tensorVec, hv, one_pow, mul_one, mul_one,
    norm_blochState_zero, norm_blochState_one, sq_abs, sq_abs]
/-- Pure-qubit duality identity $V^2 + D^2 = 1$ on `blochState θ φ ⊗ v` (`‖v‖ = 1`). -/
theorem visibility_sq_add_predictability_sq_blochState (θ φ : ℝ)
    {v : EuclideanSpace ℂ (Fin 2)} (hv : ‖v‖ = 1) :
    visibility (tensorVec (blochState θ φ) v) ^ 2 +
      predictability (tensorVec (blochState θ φ) v) ^ 2 = 1 := by
  rw [visibility_tensorVec_blochState θ φ hv, predictability_tensorVec_blochState θ φ hv,
    mul_pow, sq_abs, sq_abs]
  linear_combination (Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 + 1) *
    Real.cos_sq_add_sin_sq (θ / 2)
/-- Bridge identifying the reduced photon density matrix of `blochState θ φ ⊗ v` (`‖v‖ = 1`)
with the canonical Pauli Bloch state `QuantumInformation.blochState`. -/
theorem rhoPhoton_tensorVec_blochState (θ φ : ℝ) {v : EuclideanSpace ℂ (Fin 2)}
    (hv : ‖v‖ = 1) :
    rhoPhoton (tensorVec (blochState θ φ) v) =
      QuantumInformation.blochState ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ,
        Real.cos θ] := by
  have hcos : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    have h := Real.cos_two_mul (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at h
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h := Real.sin_two_mul (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at h
  have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  have hexp_pos : Complex.exp (Complex.I * (φ : ℂ)) =
      (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_ofReal_mul_I]
  have hexp_star : star (Complex.exp (Complex.I * (φ : ℂ))) =
      (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I := by
    rw [hexp_pos, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_I]
    ring
  have hphi : ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I) *
      ((Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I) = 1 := by
    calc
      ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I) *
          ((Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I)
          = (Real.cos φ : ℂ) ^ 2 - (Real.sin φ : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
      _ = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq φ
  rw [rhoPhoton_tensorVec (blochState θ φ) hv, QuantumInformation.blochState_def,
    QuantumInformation.blochMatrix_apply, hsin, hcos]
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one,
    Matrix.pureStateDensity_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply,
    smul_eq_mul, blochState_apply]
  · rw [Complex.star_def, Complex.conj_ofReal]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  · rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hexp_star]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  · rw [Complex.star_def, Complex.conj_ofReal, hexp_pos]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  · rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hexp_star, hexp_pos]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    linear_combination (Real.sin (θ / 2) : ℂ) ^ 2 * hphi + hcs

/-- Mixed-state purity relation $V(\rho)^2 + D(\rho)^2 = 2\mathrm{Tr}(\rho^2) - 1$ for any
`2 × 2` density matrix `ρ`. -/
theorem matrixVisibility_sq_add_matrixPredictability_sq {ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρ : ρ.IsDensityMatrix) :
    matrixVisibility ρ ^ 2 + matrixPredictability ρ ^ 2 = 2 * ρ.purity - 1 := by
  have hH := hρ.isHermitian
  have h10 : ρ 1 0 = star (ρ 0 1) := (hH.apply 1 0).symm
  have h00_im : (ρ 0 0).im = 0 := by
    have h := congrArg Complex.im (hH.apply 0 0); simp at h; linarith
  have h11_im : (ρ 1 1).im = 0 := by
    have h := congrArg Complex.im (hH.apply 1 1); simp at h; linarith
  have htr : (ρ 0 0).re + (ρ 1 1).re = 1 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using congrArg Complex.re hρ.trace
  rw [matrixVisibility_apply, matrixPredictability_apply, Matrix.purity_apply,
    RCLike.re_to_complex, sq_abs, mul_pow, Complex.sq_norm, Complex.normSq_apply, Matrix.trace,
    Fin.sum_univ_two]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, h10, Complex.add_re,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, h00_im, h11_im]
  linear_combination -((ρ 0 0).re + (ρ 1 1).re + 1) * htr
/-- The `2 × 2` maximally mixed state $\frac{1}{2} I$ has purity $\frac{1}{2}$. -/
theorem maximallyMixed_purity : ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).purity = 2⁻¹ := by
  simp
/-- The `2 × 2` maximally mixed state $\frac{1}{2} I$ has $V^2 + D^2 = 0$. -/
theorem maximallyMixed_visibility_predictability :
    matrixVisibility ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ^ 2 +
      matrixPredictability ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ^ 2 = 0 := by
  simp [matrixVisibility_apply, matrixPredictability_apply]
/-- For a unit two-qubit state `ψ ∈ S⁷`, $2\mathrm{Tr}(\rho_{\mathrm{ph}}^2) - 1 = 1 - C(\psi)^2$.
-/
theorem two_mul_purity_rhoPhoton_sub_one {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)}
    (hψ : ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1) :
    2 * (rhoPhoton ψ).purity - 1 = 1 - concurrence ψ ^ 2 := by
  rw [← matrixVisibility_sq_add_matrixPredictability_sq (isDensityMatrix_rhoPhoton hψ),
    ← visibility_eq_matrixVisibility_rhoPhoton,
    ← predictability_eq_matrixPredictability_rhoPhoton]
  linarith [duality_sum_eq_one hψ]
/-- Bloch-ball coordinates of `blochState θ φ ⊗ v` for any normalized fiber state `‖v‖ = 1`. The
third coordinate carries a minus sign because `stereoCoord ψ 2 = 2 * (pi1 ψ).im =
-Matrix.blochMap u 2` (`blochBallVec_tensorVec_eq_blochMap`). -/
theorem blochBallVec_tensorVec_blochState (θ φ : ℝ) {v : EuclideanSpace ℂ (Fin 2)}
    (hv : ‖v‖ = 1) :
    blochBallVec (tensorVec (blochState θ φ) v) =
      !₂[Real.cos θ, Real.sin θ * Real.cos φ, -(Real.sin θ * Real.sin φ)] := by
  apply PiLp.ext; intro i; fin_cases i
  · change blochBallVec (tensorVec (blochState θ φ) v) 0 = Real.cos θ
    rw [blochBallVec_zero, stereoCoord_zero_eq_rhoPhoton, rhoPhoton_tensorVec_blochState θ φ hv,
      QuantumInformation.blochState_def, QuantumInformation.blochMatrix_apply]
    simp [-Complex.ofReal_cos]; ring
  · change blochBallVec (tensorVec (blochState θ φ) v) 1 = Real.sin θ * Real.cos φ
    rw [blochBallVec_one, stereoCoord_one_eq_rhoPhoton, rhoPhoton_tensorVec_blochState θ φ hv,
      QuantumInformation.blochState_def, QuantumInformation.blochMatrix_apply]
    simp [-Complex.ofReal_sin, -Complex.ofReal_cos]
  · change blochBallVec (tensorVec (blochState θ φ) v) 2 = -(Real.sin θ * Real.sin φ)
    rw [blochBallVec_two, stereoCoord_two_eq_rhoPhoton, rhoPhoton_tensorVec_blochState θ φ hv,
      QuantumInformation.blochState_def, QuantumInformation.blochMatrix_apply]
    simp [-Complex.ofReal_sin]
/-- The `2 × 2` maximally mixed state $\frac{1}{2} I$ is a density matrix. -/
theorem isDensityMatrix_maximallyMixed :
    ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsDensityMatrix := by
  simpa using (Matrix.isDensityMatrix_inv_card_smul_one :
    ((Fintype.card (Fin 2) : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsDensityMatrix)
/-- Reduced-photon purity relation $V(\psi)^2 + D(\psi)^2 = 2\mathrm{Tr}(\rho_{\mathrm{ph}}^2) - 1$
for any unit two-qubit state `ψ ∈ S⁷`. -/
theorem visibility_sq_add_predictability_sq_rhoPhoton
    {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)}
    (hψ : ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1) :
    visibility ψ ^ 2 + predictability ψ ^ 2 = 2 * (rhoPhoton ψ).purity - 1 := by
  rw [visibility_eq_matrixVisibility_rhoPhoton, predictability_eq_matrixPredictability_rhoPhoton]
  exact matrixVisibility_sq_add_matrixPredictability_sq (isDensityMatrix_rhoPhoton hψ)

/-! ### Section 2: Bloch Ball $B^3$ Stratification and Fig. 1 -/

private lemma exists_orth_unit_fin2 (u : EuclideanSpace ℂ (Fin 2)) (hu : ‖u‖ = 1) :
    ∃ v : EuclideanSpace ℂ (Fin 2), ‖v‖ = 1 ∧ ⟪u, v⟫_ℂ = 0 := by
  refine ⟨!₂[-star (u.ofLp 1), star (u.ofLp 0)], norm_of_sq_eq_one ?_, ?_⟩
  · have hu_sq : ‖u.ofLp 0‖ ^ 2 + ‖u.ofLp 1‖ ^ 2 = 1 := by rw [← norm_fin2_sq, hu, one_pow]
    rw [norm_fin2_sq]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg, norm_star]
    linarith
  · rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply]; ring
private lemma schmidt_branch {χ₁ χ₂ : EuclideanSpace ℂ (Fin 2)} (h1 : χ₁ = 0) (hq2 : ‖χ₂‖ = 1) :
    ∃ e' f' : EuclideanSpace ℂ (Fin 2), ‖e'‖ = 1 ∧ ‖f'‖ = 1 ∧ ⟪e', f'⟫_ℂ = 0 ∧
      (‖χ₁‖ : ℂ) • e' = χ₁ ∧ (‖χ₂‖ : ℂ) • f' = χ₂ := by
  obtain ⟨e', he', he'f'⟩ := exists_orth_unit_fin2 χ₂ hq2
  exact ⟨e', χ₂, he', hq2, by rw [← inner_conj_symm, he'f', map_zero],
    by simp [h1], by simp [hq2]⟩
private lemma schmidt_exists_orthonormal {χ₁ χ₂ : EuclideanSpace ℂ (Fin 2)}
    (hsum : ‖χ₁‖ ^ 2 + ‖χ₂‖ ^ 2 = 1) (horth : ⟪χ₁, χ₂⟫_ℂ = 0) :
    ∃ e' f' : EuclideanSpace ℂ (Fin 2), ‖e'‖ = 1 ∧ ‖f'‖ = 1 ∧ ⟪e', f'⟫_ℂ = 0 ∧
      (‖χ₁‖ : ℂ) • e' = χ₁ ∧ (‖χ₂‖ : ℂ) • f' = χ₂ := by
  classical
  by_cases h1 : χ₁ = 0
  · exact schmidt_branch h1 (norm_of_sq_eq_one <| by
      rwa [h1, norm_zero, zero_pow two_ne_zero, zero_add] at hsum)
  · by_cases h2 : χ₂ = 0
    · obtain ⟨f', e', hf', he', hor, hcf, hce⟩ := schmidt_branch h2 (norm_of_sq_eq_one <| by
        rwa [h2, norm_zero, zero_pow two_ne_zero, add_zero] at hsum)
      exact ⟨e', f', he', hf', by rw [← inner_conj_symm, hor, map_zero], hce, hcf⟩
    · exact ⟨((‖χ₁‖⁻¹ : ℝ) : ℂ) • χ₁, ((‖χ₂‖⁻¹ : ℝ) : ℂ) • χ₂,
        mem_sphere_zero_iff_norm.mp (smul_inv_norm_eq (norm_ne_zero_iff.mpr h1)),
        mem_sphere_zero_iff_norm.mp (smul_inv_norm_eq (norm_ne_zero_iff.mpr h2)),
        by rw [inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero],
        real_smul_inv_mul_self (norm_ne_zero_iff.mpr h1),
        real_smul_inv_mul_self (norm_ne_zero_iff.mpr h2)⟩

/-- Squared Bloch-ball radius satisfies $\lVert r \rVert^2 = V^2 + D^2$. -/
theorem norm_sq_blochBallVec (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    ‖blochBallVec ψ‖ ^ 2 = visibility ψ ^ 2 + predictability ψ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, blochBallVec_zero, blochBallVec_one,
    blochBallVec_two]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [← predictability_sq_eq_stereoCoord_sq, add_assoc, ← visibility_sq_eq_stereoCoord_sq,
    add_comm]

section BlochBallUnitSphere

variable {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)}
  (hψ : ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1)
include hψ

/-- Squared Bloch-ball radius satisfies $\lVert r \rVert^2 = 1 - C^2$. -/
theorem norm_sq_blochBallVec_eq_one_sub_concurrence_sq :
    ‖blochBallVec ψ‖ ^ 2 = 1 - concurrence ψ ^ 2 := by
  rw [norm_sq_blochBallVec]; linarith [duality_sum_eq_one hψ]
/-- Every unit two-qubit state maps into the closed unit Bloch ball $B^3 \subseteq \mathbb{R}^3$.
-/
theorem blochBallVec_mem_closedBall :
    blochBallVec ψ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_closedBall_zero_iff]
  have hsq : ‖blochBallVec ψ‖ ^ 2 ≤ 1 := by
    rw [norm_sq_blochBallVec_eq_one_sub_concurrence_sq hψ]; linarith [sq_nonneg (concurrence ψ)]
  nlinarith [norm_nonneg (blochBallVec ψ)]
/-- Concentric-shell radius formula $r = \sqrt{1 - C^2}$ on $B^3$. -/
theorem norm_blochBallVec_eq_sqrt : ‖blochBallVec ψ‖ = Real.sqrt (1 - concurrence ψ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_blochBallVec_eq_one_sub_concurrence_sq hψ]
/-- Concurrence shell formula $C = \sqrt{1 - r^2}$ on $B^3$ (Fig. 1). -/
theorem concurrence_eq_sqrt_one_sub_norm_sq_blochBallVec :
    concurrence ψ = Real.sqrt (1 - ‖blochBallVec ψ‖ ^ 2) := by
  rw [← Real.sqrt_sq (concurrence_nonneg ψ), norm_sq_blochBallVec_eq_one_sub_concurrence_sq hψ,
    sub_sub_cancel]
/-- The boundary $S^2$ of $B^3$ characterizes product states. -/
theorem blochBallVec_mem_sphere_iff :
    blochBallVec ψ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔ isProductState ψ := by
  rw [mem_sphere_zero_iff_norm, isProductState_iff_concurrence_eq_zero]
  have hsq := norm_sq_blochBallVec_eq_one_sub_concurrence_sq hψ
  exact ⟨fun hr ↦ by rw [hr, one_pow] at hsq; nlinarith [sq_nonneg (concurrence ψ)],
    fun hC ↦ norm_of_sq_eq_one (by rw [hsq, hC, zero_pow two_ne_zero, sub_zero])⟩
/-- The boundary $S^2$ of $B^3$ is the locus $C = 0$. -/
theorem blochBallVec_mem_sphere_iff_concurrence :
    blochBallVec ψ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔ concurrence ψ = 0 :=
  (blochBallVec_mem_sphere_iff hψ).trans (isProductState_iff_concurrence_eq_zero ψ)
/-- The center `0 ∈ B^3` is the maximally entangled locus $C = 1$. -/
theorem blochBallVec_eq_zero_iff : blochBallVec ψ = 0 ↔ concurrence ψ = 1 := by
  rw [← norm_eq_zero]; have hsq := norm_sq_blochBallVec_eq_one_sub_concurrence_sq hψ
  exact ⟨fun hr ↦ by rw [hr, zero_pow two_ne_zero] at hsq; nlinarith [concurrence_nonneg ψ],
    fun hC1 ↦ by rw [hC1, one_pow, sub_self] at hsq; nlinarith [norm_nonneg (blochBallVec ψ)]⟩
/-- At the center `blochBallVec ψ = 0`, we have $V = 0$, $D = 0$, and $x_3^2 + x_4^2 = 1$. -/
theorem center_properties (h0 : blochBallVec ψ = 0) :
    visibility ψ = 0 ∧ predictability ψ = 0 ∧ stereoCoord ψ 3 ^ 2 + stereoCoord ψ 4 ^ 2 = 1 := by
  have hC := (blochBallVec_eq_zero_iff hψ).mp h0
  have hnorm0 : ‖blochBallVec ψ‖ ^ 2 = 0 := by rw [h0, norm_zero, zero_pow two_ne_zero]
  rw [norm_sq_blochBallVec] at hnorm0; rw [← concurrence_sq_eq_stereoCoord_sq, hC, one_pow]
  exact ⟨by nlinarith [sq_nonneg (visibility ψ), sq_nonneg (predictability ψ)],
    by nlinarith [sq_nonneg (visibility ψ), sq_nonneg (predictability ψ)], rfl⟩

private lemma blochBallVec_pole_iff {s : ℝ} (hs : s = 1 ∨ s = -1) :
    blochBallVec ψ = !₂[s, 0, 0] ↔ (s = 1 ∧ q2NormSq ψ = 0) ∨ (s = -1 ∧ q1NormSq ψ = 0) := by
  have hsum := q1_add_q2_eq_one hψ; refine ⟨fun hp ↦ ?_, ?_⟩
  · have h0 : q1NormSq ψ - q2NormSq ψ = s := by
      simpa [blochBallVec_zero, stereoCoord_zero] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) hp
    rcases hs with rfl | rfl
    · exact Or.inl ⟨rfl, by linarith⟩
    · exact Or.inr ⟨rfl, by linarith⟩
  · rintro (⟨rfl, hq2⟩ | ⟨rfl, hq1⟩)
    · have hq1 : q1NormSq ψ = 1 := by linarith
      have hpi1 := (pi1_pi2_zero_of_qNormSq_zero (Or.inr hq2)).1
      ext i; fin_cases i <;> simp [-q1NormSq_apply, -q2NormSq_apply, -pi1_apply, hq1, hq2, hpi1]
    · have hq2 : q2NormSq ψ = 1 := by linarith
      have hpi1 := (pi1_pi2_zero_of_qNormSq_zero (Or.inl hq1)).1
      ext i; fin_cases i <;> simp [-q1NormSq_apply, -q2NormSq_apply, -pi1_apply, hq1, hq2, hpi1]
private lemma pole_VDC_of_qNormSq_zero (hq : q1NormSq ψ = 0 ∨ q2NormSq ψ = 0) :
    predictability ψ = 1 ∧ visibility ψ = 0 ∧ concurrence ψ = 0 := by
  have hsum := q1_add_q2_eq_one hψ; obtain ⟨hpi1, hpi2⟩ := pi1_pi2_zero_of_qNormSq_zero hq
  refine ⟨?_, by rw [visibility_apply, hpi1, norm_zero, mul_zero],
    by rw [concurrence_eq, hpi2, norm_zero, mul_zero]⟩
  rcases hq with h0 | h0 <;> [rw [predictability_apply, h0, show q2NormSq ψ = 1 by linarith];
    rw [predictability_apply, h0, show q1NormSq ψ = 1 by linarith]] <;> norm_num

/-- North pole `(1, 0, 0) ∈ B^3` corresponds to `stereoProj ψ = ∞`. -/
theorem blochBallVec_eq_northPole_iff_stereoProj :
    blochBallVec ψ = !₂[1, 0, 0] ↔ stereoProj ψ = ∞ := by
  rw [blochBallVec_pole_iff hψ (Or.inl rfl), stereoProj_eq_infty_iff, q2_sq_eq_zero_iff]
  exact ⟨fun h ↦ h.elim And.right (fun ⟨h1, _⟩ ↦ by norm_num at h1), fun hq2 ↦ Or.inl ⟨rfl, hq2⟩⟩
/-- At the north pole `(1, 0, 0)`, $D = 1$, $V = 0$, $C = 0$, and the $|1\rangle$-amplitudes
vanish (`ψ (1, 0) = 0 ∧ ψ (1, 1) = 0`). -/
theorem northPole_properties (hn : blochBallVec ψ = !₂[1, 0, 0]) :
    predictability ψ = 1 ∧ visibility ψ = 0 ∧ concurrence ψ = 0 ∧
      ψ.ofLp (1, 0) = 0 ∧ ψ.ofLp (1, 1) = 0 := by
  have hq2 := q2_sq_eq_zero_iff.mp
    ((stereoProj_eq_infty_iff ψ).mp ((blochBallVec_eq_northPole_iff_stereoProj hψ).mp hn))
  obtain ⟨hD, hV, hC⟩ := pole_VDC_of_qNormSq_zero hψ (Or.inr hq2)
  rw [q2NormSq_apply, sq_add_sq_eq_zero_iff, norm_eq_zero, norm_eq_zero] at hq2
  exact ⟨hD, hV, hC, hq2⟩
/-- North-pole factorization (`main.tex:332`): at `blochBallVec ψ = !₂[1, 0, 0]`, `ψ` factors as
`|0⟩_{ph} ⊗ v` for some unit fiber state `v ∈ S³`. -/
theorem exists_tensorVec_of_blochBallVec_eq_northPole (hn : blochBallVec ψ = !₂[1, 0, 0]) :
    ∃ v : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, ψ = tensorVec !₂[1, 0] v.1 := by
  obtain ⟨_, _, _, h10, h11⟩ := northPole_properties hψ hn
  let v₀ : EuclideanSpace ℂ (Fin 2) := !₂[ψ.ofLp (0, 0), ψ.ofLp (0, 1)]
  have hq2 : q2NormSq ψ = 0 := by simp [q2NormSq_apply, h10, h11]
  have hv₀ : v₀ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm]; refine norm_of_sq_eq_one ?_
    have hq1 : q1NormSq ψ = 1 := by linarith [q1_add_q2_eq_one hψ]
    rw [norm_fin2_sq]; simpa [v₀, q1NormSq_apply] using hq1
  refine ⟨⟨v₀, hv₀⟩, ?_⟩
  ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [tensorVec_apply, v₀, h10, h11]
/-- South pole `(-1, 0, 0) ∈ B^3` corresponds to `q1NormSq ψ = 0`. -/
theorem blochBallVec_eq_southPole_iff_q1NormSq :
    blochBallVec ψ = !₂[-1, 0, 0] ↔ q1NormSq ψ = 0 := by
  rw [blochBallVec_pole_iff hψ (Or.inr rfl)]
  exact ⟨fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ by norm_num at h1) And.right, fun hq1 ↦ Or.inr ⟨rfl, hq1⟩⟩
/-- South pole `(-1, 0, 0) ∈ B^3` corresponds to `stereoProj ψ = 0`. -/
theorem blochBallVec_eq_southPole_iff_stereoProj :
    blochBallVec ψ = !₂[-1, 0, 0] ↔ stereoProj ψ = ((0 : ℍ) : OnePoint ℍ) :=
  (blochBallVec_eq_southPole_iff_q1NormSq hψ).trans
    ⟨stereoProj_zero_of_q1_eq_zero hψ, q1_eq_zero_of_stereoProj_zero⟩
/-- At the south pole `(-1, 0, 0)`, $D = 1$, $V = 0$, $C = 0$, and
`ψ (0, 0) = 0 ∧ ψ (0, 1) = 0`. -/
theorem southPole_properties (hs : blochBallVec ψ = !₂[-1, 0, 0]) :
    predictability ψ = 1 ∧ visibility ψ = 0 ∧ concurrence ψ = 0 ∧
      ψ.ofLp (0, 0) = 0 ∧ ψ.ofLp (0, 1) = 0 := by
  have hq1 := (blochBallVec_eq_southPole_iff_q1NormSq hψ).mp hs
  obtain ⟨hD, hV, hC⟩ := pole_VDC_of_qNormSq_zero hψ (Or.inl hq1)
  rw [q1NormSq_apply, sq_add_sq_eq_zero_iff, norm_eq_zero, norm_eq_zero] at hq1
  exact ⟨hD, hV, hC, hq1⟩
/-- South-pole factorization: at `blochBallVec ψ = !₂[-1, 0, 0]`, `ψ` factors as `|1⟩_{ph} ⊗ v`
for some unit fiber state `v ∈ S³`. -/
theorem exists_tensorVec_of_blochBallVec_eq_southPole (hs : blochBallVec ψ = !₂[-1, 0, 0]) :
    ∃ v : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, ψ = tensorVec !₂[0, 1] v.1 := by
  obtain ⟨_, _, _, h00, h01⟩ := southPole_properties hψ hs
  let v₀ : EuclideanSpace ℂ (Fin 2) := !₂[ψ.ofLp (1, 0), ψ.ofLp (1, 1)]
  have hq1 : q1NormSq ψ = 0 := by simp [q1NormSq_apply, h00, h01]
  have hv₀ : v₀ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm]; refine norm_of_sq_eq_one ?_
    have hq2 : q2NormSq ψ = 1 := by linarith [q1_add_q2_eq_one hψ]
    rw [norm_fin2_sq]; simpa [v₀, q2NormSq_apply] using hq2
  refine ⟨⟨v₀, hv₀⟩, ?_⟩
  ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [tensorVec_apply, v₀, h00, h01]
/-- Concurrence on the $x_0$-axis ($V = 0$) satisfies $C = \sqrt{1 - x_0^2}$. -/
theorem concurrence_eq_sqrt_of_visibility_eq_zero (hV : visibility ψ = 0) :
    concurrence ψ = Real.sqrt (1 - blochBallVec ψ 0 ^ 2) := by
  have hsum := duality_sum_eq_one hψ
  rw [hV, zero_pow two_ne_zero, zero_add, predictability_sq_eq_stereoCoord_sq] at hsum
  rw [← Real.sqrt_sq (concurrence_nonneg ψ), blochBallVec_zero]; congr 1; linarith
/-- Schmidt-form decomposition (`main.tex:333-334`) on the $x_0$-axis ($V = 0$):
$\psi = |q_1|\,|0\rangle|\tilde{e}\rangle + |q_2|\,|1\rangle|\tilde{f}\rangle$ with orthonormal
$|\tilde{e}\rangle, |\tilde{f}\rangle \in \mathbb{C}^2$. -/
theorem exists_schmidt_of_visibility_eq_zero (hV : visibility ψ = 0) :
    ∃ e' f' : EuclideanSpace ℂ (Fin 2), ‖e'‖ = 1 ∧ ‖f'‖ = 1 ∧ ⟪e', f'⟫_ℂ = 0 ∧
      ψ = (‖quaternify ψ 0‖ : ℂ) • tensorVec !₂[1, 0] e' +
        (‖quaternify ψ 1‖ : ℂ) • tensorVec !₂[0, 1] f' := by
  let χ₁ : EuclideanSpace ℂ (Fin 2) := !₂[ψ.ofLp (0, 0), ψ.ofLp (0, 1)]
  let χ₂ : EuclideanSpace ℂ (Fin 2) := !₂[ψ.ofLp (1, 0), ψ.ofLp (1, 1)]
  have hχ₁ : ‖χ₁‖ = ‖quaternify ψ 0‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    rw [norm_sq_quaternify_zero, q1NormSq_apply, norm_fin2_sq]; simp [χ₁]
  have hχ₂ : ‖χ₂‖ = ‖quaternify ψ 1‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    rw [norm_sq_quaternify_one, q2NormSq_apply, norm_fin2_sq]; simp [χ₂]
  obtain ⟨e', f', he', hf', hor, hce, hcf⟩ := schmidt_exists_orthonormal (χ₁ := χ₁) (χ₂ := χ₂)
    (by rw [hχ₁, hχ₂, norm_sq_quaternify_zero, norm_sq_quaternify_one, q1_add_q2_eq_one hψ])
    (by rw [← inner_conj_symm, PiLp.inner_apply, Fin.sum_univ_two]
        simpa [RCLike.inner_apply, χ₁, χ₂, pi1_apply, Complex.star_def, mul_comm] using
          congrArg star (pi1_eq_zero_of_V_zero hV))
  refine ⟨e', f', he', hf', hor, ?_⟩
  rw [← hχ₁, ← hχ₂]; ext ⟨i, j⟩
  have hc1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp j) hce
  have hc2 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp j) hcf
  fin_cases i <;> fin_cases j <;> simp [tensorVec_apply] at * <;>
    simpa [χ₁, χ₂] using (by first | exact hc1.symm | exact hc2.symm)
/-- Rim circle of the equatorial great disc ($x_0 = 0,\ x_1^2 + x_2^2 = 1$) characterizes $V = 1$.
-/
theorem blochBallVec_rim_iff_visibility_eq_one :
    (blochBallVec ψ 0 = 0 ∧ blochBallVec ψ 1 ^ 2 + blochBallVec ψ 2 ^ 2 = 1) ↔
      visibility ψ = 1 := by
  have hsum := duality_sum_eq_one hψ
  rw [blochBallVec_zero, blochBallVec_one, blochBallVec_two, ← visibility_sq_eq_stereoCoord_sq]
  refine ⟨fun ⟨_, hVsq⟩ ↦ by nlinarith [visibility_nonneg ψ], fun hV ↦ ?_⟩
  have hD : predictability ψ = 0 := by
    rw [hV, one_pow] at hsum; nlinarith [sq_nonneg (predictability ψ), sq_nonneg (concurrence ψ)]
  exact ⟨sq_eq_zero_iff.mp (by rw [← predictability_sq_eq_stereoCoord_sq, hD]; norm_num),
    by rw [hV, one_pow]⟩
/-- States with unit visibility ($V = 1$) satisfy $D = 0$ and $C = 0$. -/
theorem visibility_eq_one_properties (hV : visibility ψ = 1) :
    predictability ψ = 0 ∧ concurrence ψ = 0 := by
  have hsum := duality_sum_eq_one hψ; rw [hV, one_pow] at hsum
  exact ⟨by nlinarith [sq_nonneg (predictability ψ), sq_nonneg (concurrence ψ)],
    by nlinarith [sq_nonneg (predictability ψ), sq_nonneg (concurrence ψ)]⟩

end BlochBallUnitSphere

/-- Surjectivity of `blochBallVec : S⁷ → B³` onto the closed unit ball in $\mathbb{R}^3$. -/
theorem surjective_blochBallVec :
    ∀ r ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∃ ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1, blochBallVec ψ = r := by
  intro r hr
  have hrad : r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 ≤ 1 := by
    have hsq : ‖r‖ ^ 2 ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp hr, norm_nonneg r]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq
    simpa [Real.norm_eq_abs, sq_abs, add_assoc] using hsq
  let yVec : EuclideanSpace ℝ (Fin 5) :=
    !₂[r 0, r 1, r 2, Real.sqrt (1 - (r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2)), 0]
  obtain ⟨ψ, hψ⟩ := surjective_stereoSphere4 ⟨yVec, mem_sphere_zero_iff_norm.mpr <|
    norm_of_sq_eq_one <| by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_five]
      simp [yVec, Real.sq_sqrt (sub_nonneg.mpr hrad)]⟩
  refine ⟨ψ.1, ψ.2, ?_⟩
  ext i; have hc := coe_stereoSphere4_apply ψ (Fin.castAdd 2 i); rw [hψ] at hc
  fin_cases i <;> simpa [yVec] using hc.symm
/-- The $D = 1$ poles of $B^3$ are characterized by $|x_0| = 1$. -/
theorem abs_blochBallVec_zero_eq_one_iff (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    |blochBallVec ψ 0| = 1 ↔ predictability ψ = 1 := by
  rw [blochBallVec_zero, stereoCoord_zero, predictability_apply]
/-- The $x_0$-axis of $B^3$ (`x₁ = 0 ∧ x₂ = 0`) characterizes zero visibility ($V = 0$). -/
theorem blochBallVec_mem_x0Axis_iff_visibility_eq_zero (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    (blochBallVec ψ 1 = 0 ∧ blochBallVec ψ 2 = 0) ↔ visibility ψ = 0 := by
  rw [blochBallVec_one, blochBallVec_two]
  refine ⟨fun ⟨h1, h2⟩ ↦ by
      have hVsq : visibility ψ ^ 2 = 0 := by
        rw [visibility_sq_eq_stereoCoord_sq, h1, h2]; norm_num
      nlinarith [visibility_nonneg ψ],
    fun hV ↦ (sq_add_sq_eq_zero_iff _ _).mp <| by
      rw [← visibility_sq_eq_stereoCoord_sq, hV, zero_pow two_ne_zero]⟩
/-- The equatorial great disc (`x₀ = 0`) of $B^3$ characterizes zero predictability ($D = 0$). -/
theorem blochBallVec_zero_eq_zero_iff_predictability_eq_zero
    (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    blochBallVec ψ 0 = 0 ↔ predictability ψ = 0 := by
  rw [blochBallVec_zero, stereoCoord_zero, predictability_apply, abs_eq_zero]
private lemma exists_state_of_stereoCoord_norm_sq {y : Fin 5 → ℝ}
    (hy : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 = 1) :
    ∃ ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1,
      ∀ i : Fin 5, stereoCoord ψ i = y i := by
  let yVec : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 y
  have hy_mem : yVec ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    refine norm_of_sq_eq_one ?_
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_five]
    simpa [yVec, Real.norm_eq_abs, sq_abs, add_assoc] using hy
  obtain ⟨ψ, hψ⟩ := surjective_stereoSphere4 ⟨yVec, hy_mem⟩
  exact ⟨ψ.1, ψ.2, fun i ↦ by rw [← coe_stereoSphere4_apply ψ i, hψ]⟩
/-- Every point on the Bloch sphere $S^2 = \partial B^3$ is realized by a unit product state. -/
theorem surjective_blochBallVec_product :
    ∀ r ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∃ ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1,
        isProductState ψ ∧ blochBallVec ψ = r := by
  intro r hr
  obtain ⟨ψ, hψ, hbloch⟩ := surjective_blochBallVec r (Metric.sphere_subset_closedBall hr)
  exact ⟨ψ, hψ, (blochBallVec_mem_sphere_iff hψ).mp (hbloch.symm ▸ hr), hbloch⟩
/-- Every concentric shell $\lVert r \rVert^2 = 1 - C^2$ ($0 \le C \le 1$) on $B^3$ is realized by
a unit two-qubit state `ψ ∈ S⁷` with Bloch vector `r` and concurrence `C`. -/
theorem exists_state_of_blochBallVec_and_concurrence {C : ℝ} (hC0 : 0 ≤ C) (hC1 : C ≤ 1)
    {r : EuclideanSpace ℝ (Fin 3)} (hr : ‖r‖ ^ 2 = 1 - C ^ 2) :
    ∃ ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1,
      blochBallVec ψ = r ∧ concurrence ψ = C := by
  have hnonneg : 0 ≤ 1 - C ^ 2 := by
    rw [show (1 - C ^ 2 : ℝ) = (1 - C) * (1 + C) by ring]
    exact mul_nonneg (sub_nonneg.mpr hC1) (by linarith [hC0])
  have hr_norm : ‖r‖ = Real.sqrt (1 - C ^ 2) :=
    ((Real.sqrt_eq_iff_mul_self_eq hnonneg (norm_nonneg r)).mpr
      (by simpa [sq] using hr.symm)).symm
  have hr_ball : r ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_closedBall_zero_iff, hr_norm]
    exact Real.sqrt_le_one.mpr (by linarith [sq_nonneg C])
  obtain ⟨ψ, hψ, hbloch⟩ := surjective_blochBallVec r hr_ball
  refine ⟨ψ, hψ, hbloch, ?_⟩
  rw [concurrence_eq_sqrt_one_sub_norm_sq_blochBallVec hψ, hbloch, hr, sub_sub_cancel,
    Real.sqrt_sq hC0]
/-- Every point `(x₃, x₄)` on the unit circle $x_3^2 + x_4^2 = 1$ is realized at the center
`0 ∈ B^3` by a maximally entangled unit state `ψ ∈ S⁷`. -/
theorem exists_center_state_of_circle {x₃ x₄ : ℝ} (hcircle : x₃ ^ 2 + x₄ ^ 2 = 1) :
    ∃ ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1,
      blochBallVec ψ = 0 ∧ stereoCoord ψ 3 = x₃ ∧ stereoCoord ψ 4 = x₄ := by
  obtain ⟨ψ, hψ, hc⟩ := exists_state_of_stereoCoord_norm_sq (y := ![0, 0, 0, x₃, x₄])
    (by simpa using hcircle)
  refine ⟨ψ, hψ, ?_, hc 3, hc 4⟩
  apply PiLp.ext; intro i; fin_cases i
  · exact (blochBallVec_zero ψ).trans (hc 0)
  · exact (blochBallVec_one ψ).trans (hc 1)
  · exact (blochBallVec_two ψ).trans (hc 2)
/-- Every point `(x₀, 0, 0)` on the $x_0$-axis ($x_0 \in [-1, 1]$) is realized by a unit state
`ψ ∈ S⁷` with $V = 0$ and $C = \sqrt{1 - x_0^2}$. -/
theorem exists_state_on_x0Axis {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1,
      blochBallVec ψ = !₂[x₀, 0, 0] ∧ visibility ψ = 0 ∧
        concurrence ψ = Real.sqrt (1 - x₀ ^ 2) := by
  have hnonneg : 0 ≤ 1 - x₀ ^ 2 := by nlinarith [hx₀.1, hx₀.2]
  obtain ⟨ψ, hψ, hc⟩ := exists_state_of_stereoCoord_norm_sq
    (y := ![x₀, 0, 0, Real.sqrt (1 - x₀ ^ 2), 0])
    (by simp [Real.sq_sqrt hnonneg])
  have hbloch : blochBallVec ψ = !₂[x₀, 0, 0] := by
    apply PiLp.ext; intro i; fin_cases i
    · exact (blochBallVec_zero ψ).trans (hc 0)
    · exact (blochBallVec_one ψ).trans (hc 1)
    · exact (blochBallVec_two ψ).trans (hc 2)
  have hV : visibility ψ = 0 := (blochBallVec_mem_x0Axis_iff_visibility_eq_zero ψ).mp
    ⟨(blochBallVec_one ψ).trans (hc 1), (blochBallVec_two ψ).trans (hc 2)⟩
  refine ⟨ψ, hψ, hbloch, hV, ?_⟩
  rw [concurrence_eq_sqrt_of_visibility_eq_zero hψ hV, blochBallVec_zero, hc 0]; rfl
/-- Every point `(0, x₁, x₂)` in the equatorial great disc ($x_1^2 + x_2^2 \le 1$) is realized by
a unit state `ψ ∈ S⁷` with zero predictability ($D = 0$). -/
theorem exists_state_on_equatorialDisc {x₁ x₂ : ℝ} (hdisc : x₁ ^ 2 + x₂ ^ 2 ≤ 1) :
    ∃ ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1,
      blochBallVec ψ = !₂[0, x₁, x₂] ∧ predictability ψ = 0 := by
  have hr_ball : (!₂[0, x₁, x₂] : EuclideanSpace ℝ (Fin 3)) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖(!₂[0, x₁, x₂] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simpa [Real.norm_eq_abs, sq_abs] using hdisc
    nlinarith [norm_nonneg (!₂[0, x₁, x₂] : EuclideanSpace ℝ (Fin 3))]
  obtain ⟨ψ, hψ, hbloch⟩ := surjective_blochBallVec !₂[0, x₁, x₂] hr_ball
  refine ⟨ψ, hψ, hbloch, (blochBallVec_zero_eq_zero_iff_predictability_eq_zero ψ).mp ?_⟩
  rw [hbloch]; rfl
/-- Every point `(0, x₁, x₂)` on the equatorial rim ($x_1^2 + x_2^2 = 1$) is realized by a unit
state `ψ ∈ S⁷` with $V = 1$, $D = 0$, and $C = 0$. -/
theorem exists_state_on_equatorialRim {x₁ x₂ : ℝ} (hrim : x₁ ^ 2 + x₂ ^ 2 = 1) :
    ∃ ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1,
      blochBallVec ψ = !₂[0, x₁, x₂] ∧ visibility ψ = 1 ∧ predictability ψ = 0 ∧
        concurrence ψ = 0 := by
  obtain ⟨ψ, hψ, hbloch, hD⟩ := exists_state_on_equatorialDisc (le_of_eq hrim)
  have hV : visibility ψ = 1 := (blochBallVec_rim_iff_visibility_eq_one hψ).mp
    ⟨by rw [hbloch]; rfl, by
      have h1 : blochBallVec ψ 1 = x₁ := by rw [hbloch]; rfl
      have h2 : blochBallVec ψ 2 = x₂ := by rw [hbloch]; rfl
      rw [h1, h2, hrim]⟩
  exact ⟨ψ, hψ, hbloch, hV, hD, (visibility_eq_one_properties hψ hV).2⟩

end Papers.arxiv_2106_06884
