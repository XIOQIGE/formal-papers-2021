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

public import Papers.arxiv_2106_06884.StereographicHopf

/-!
# Source Discrepancy Counterexamples and Sharp Repairs

Formalizes normalized unit-sphere counterexamples on
`Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1` demonstrating three typographical/sign
discrepancies in `main.tex` (`arXiv:2106.06884v1`) and verifying
the sharp repaired identities under standard Lean axioms:

1. Second-subsystem visibility formula: `errataEnvWitness` refutes the mismatched index expression
   $2|\bar{\alpha}_1 \alpha_0 + \bar{\alpha}_2 \alpha_1|$ and verifies the repaired formula
   `envVisibility errataEnvWitness = matrixVisibility (rhoEnv errataEnvWitness) = 1` and the
   duality-entanglement identity $V_{\mathrm{env}}^2 + D_{\mathrm{env}}^2 + C^2 = 1$.
2. Pauli-$Y$ stereographic coordinate $x_2$: `errataPauliYWitness` satisfies $x_2 = -1$ while
   $\mathrm{Re}\langle \psi \mid (\sigma_y \otimes I) \mid \psi \rangle = 1$, confirming the
   sharp sign repair $x_2 = -\mathrm{Re}\langle \psi \mid (\sigma_y \otimes I) \mid \psi \rangle$.
3. Spin-flip stereographic coordinates $(x_3, x_4)$: `errataSpinFlipWitness` satisfies
   $(x_3, x_4) = (1, 0)$ while $\langle \psi^* \mid \sigma_y \otimes \sigma_y \mid \psi \rangle =
   1$ (so both the amplitude and its conjugate have imaginary part $0$ and real part $1$),
   refuting the swapped imaginary/real formulas under either antilinear bra convention and
   confirming $x_3 = \mathrm{Re}\langle \psi^* \mid \sigma_y \otimes \sigma_y \mid \psi \rangle$
   and $x_4 = \mathrm{Im}\langle \psi^* \mid \sigma_y \otimes \sigma_y \mid \psi \rangle$.
-/

public section

namespace Papers.arxiv_2106_06884

open QuantumInformation
open scoped InnerProductSpace Kronecker Matrix

private lemma two_mul_inv_sqrt_two_sq : 2 * ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) = 1 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-! ### Erratum 1: Second-Subsystem Visibility Formula -/

/-- Unit two-qubit product state $(|1\rangle(|e\rangle + |f\rangle))/\sqrt{2}$ with amplitudes
$(0, 0, 1/\sqrt{2}, 1/\sqrt{2})$, witnessing the second-subsystem visibility typo. -/
noncomputable def errataEnvWitness : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦
    ![![0, 0], ![((Real.sqrt 2)⁻¹ : ℂ), ((Real.sqrt 2)⁻¹ : ℂ)]] p.1 p.2

/-- Definitional expansion of `errataEnvWitness`. -/
theorem errataEnvWitness_def : errataEnvWitness =
    WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦
      ![![0, 0], ![((Real.sqrt 2)⁻¹ : ℂ), ((Real.sqrt 2)⁻¹ : ℂ)]] p.1 p.2 := by
  rfl

/-- Coordinatewise evaluation of `errataEnvWitness`. -/
@[simp] theorem errataEnvWitness_apply (p : Fin 2 × Fin 2) :
    errataEnvWitness.ofLp p =
      ![![0, 0], ![((Real.sqrt 2)⁻¹ : ℂ), ((Real.sqrt 2)⁻¹ : ℂ)]] p.1 p.2 := by
  rfl

/-- `errataEnvWitness` belongs to the two-qubit unit sphere $S^7$. -/
theorem errataEnvWitness_mem_sphere :
    errataEnvWitness ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hsq : ‖errataEnvWitness‖ ^ 2 = 1 := by
    rw [← q1NormSq_add_q2NormSq errataEnvWitness]
    simp
    norm_num
  nlinarith [norm_nonneg errataEnvWitness]

/-- `errataEnvWitness` refutes the mismatched second-subsystem visibility expression
$2|\bar{\alpha}_1 \alpha_0 + \bar{\alpha}_2 \alpha_1|$, which vanishes and violates the
complementarity-entanglement sum, while the repaired expression `envVisibility` equals `1` and
satisfies $V_{\mathrm{env}}^2 + D_{\mathrm{env}}^2 + C^2 = 1$. -/
theorem errataEnv_source_formula_counterexample :
    2 * ‖star (errataEnvWitness.ofLp (0, 1)) * errataEnvWitness.ofLp (0, 0) +
        star (errataEnvWitness.ofLp (1, 0)) * errataEnvWitness.ofLp (0, 1)‖ = 0 ∧
      envPredictability errataEnvWitness = 0 ∧
      concurrence errataEnvWitness = 0 ∧
      (2 * ‖star (errataEnvWitness.ofLp (0, 1)) * errataEnvWitness.ofLp (0, 0) +
          star (errataEnvWitness.ofLp (1, 0)) * errataEnvWitness.ofLp (0, 1)‖) ^ 2 +
        envPredictability errataEnvWitness ^ 2 + concurrence errataEnvWitness ^ 2 ≠ 1 ∧
      envVisibility errataEnvWitness = 1 ∧
      envVisibility errataEnvWitness ^ 2 + envPredictability errataEnvWitness ^ 2 +
        concurrence errataEnvWitness ^ 2 = 1 := by
  have hsrc : 2 * ‖star (errataEnvWitness.ofLp (0, 1)) * errataEnvWitness.ofLp (0, 0) +
      star (errataEnvWitness.ofLp (1, 0)) * errataEnvWitness.ofLp (0, 1)‖ = 0 := by
    simp
  have hD : envPredictability errataEnvWitness = 0 := by
    simp
  have hC : concurrence errataEnvWitness = 0 := by
    rw [concurrence_eq]
    simp
  have hV : envVisibility errataEnvWitness = 1 := by
    simp only [envVisibility_apply, envCoherence_apply, errataEnvWitness_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add, norm_mul, norm_star,
      norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact two_mul_inv_sqrt_two_sq
  have hsum : envVisibility errataEnvWitness ^ 2 + envPredictability errataEnvWitness ^ 2 +
      concurrence errataEnvWitness ^ 2 = 1 := by
    rw [env_duality_entanglement_identity_of_norm,
      mem_sphere_zero_iff_norm.mp errataEnvWitness_mem_sphere, one_pow]
  refine ⟨hsrc, hD, hC, ?_, hV, hsum⟩
  rw [hsrc, hD, hC]
  norm_num

/-- On `errataEnvWitness`, the repaired visibility `envVisibility` agrees with
`matrixVisibility (rhoEnv errataEnvWitness)` and equals `1`. -/
theorem errataEnv_repaired_matches_rhoEnv :
    envVisibility errataEnvWitness = matrixVisibility (rhoEnv errataEnvWitness) ∧
      matrixVisibility (rhoEnv errataEnvWitness) = 1 := by
  refine ⟨envVisibility_eq_matrixVisibility_rhoEnv errataEnvWitness, ?_⟩
  rw [← envVisibility_eq_matrixVisibility_rhoEnv]
  exact errataEnv_source_formula_counterexample.2.2.2.2.1

/-! ### Erratum 2: Sign of the Pauli-$Y$ Stereographic Coordinate -/

/-- Unit two-qubit product state $(|0e\rangle + i|1e\rangle)/\sqrt{2}$ with amplitudes
$(1/\sqrt{2}, 0, i/\sqrt{2}, 0)$, witnessing the sign error in the Pauli-$Y$ coordinate
formula. -/
noncomputable def errataPauliYWitness : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦
    ![![((Real.sqrt 2)⁻¹ : ℂ), 0], ![Complex.I * ((Real.sqrt 2)⁻¹ : ℂ), 0]] p.1 p.2

/-- Definitional expansion of `errataPauliYWitness`. -/
theorem errataPauliYWitness_def : errataPauliYWitness =
    WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦
      ![![((Real.sqrt 2)⁻¹ : ℂ), 0], ![Complex.I * ((Real.sqrt 2)⁻¹ : ℂ), 0]] p.1 p.2 := by
  rfl

/-- Coordinatewise evaluation of `errataPauliYWitness`. -/
@[simp] theorem errataPauliYWitness_apply (p : Fin 2 × Fin 2) :
    errataPauliYWitness.ofLp p =
      ![![((Real.sqrt 2)⁻¹ : ℂ), 0], ![Complex.I * ((Real.sqrt 2)⁻¹ : ℂ), 0]] p.1 p.2 := by
  rfl

/-- `errataPauliYWitness` belongs to the two-qubit unit sphere $S^7$. -/
theorem errataPauliYWitness_mem_sphere :
    errataPauliYWitness ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hsq : ‖errataPauliYWitness‖ ^ 2 = 1 := by
    rw [← q1NormSq_add_q2NormSq errataPauliYWitness]
    simp
    norm_num
  nlinarith [norm_nonneg errataPauliYWitness]

/-- `errataPauliYWitness` satisfies $x_2 = -1$ while
$\mathrm{Re}\langle \psi \mid (\sigma_y \otimes I) \mid \psi \rangle = 1$, refuting the positive
sign and confirming the sharp sign repair $x_2 = -\mathrm{Re}\langle \psi \mid (\sigma_y \otimes
I) \mid \psi \rangle$. -/
theorem errataPauliY_counterexample :
    (stereoSphere4 ⟨errataPauliYWitness, errataPauliYWitness_mem_sphere⟩ :
        EuclideanSpace ℝ (Fin 5)) 2 = -1 ∧
      (⟪errataPauliYWitness,
        (pauliYMatrix ⊗ₖ 1).toEuclideanLin errataPauliYWitness⟫_ℂ).re = 1 ∧
      (stereoSphere4 ⟨errataPauliYWitness, errataPauliYWitness_mem_sphere⟩ :
        EuclideanSpace ℝ (Fin 5)) 2 ≠
        (⟪errataPauliYWitness,
          (pauliYMatrix ⊗ₖ 1).toEuclideanLin errataPauliYWitness⟫_ℂ).re ∧
      (stereoSphere4 ⟨errataPauliYWitness, errataPauliYWitness_mem_sphere⟩ :
        EuclideanSpace ℝ (Fin 5)) 2 =
        -(⟪errataPauliYWitness,
          (pauliYMatrix ⊗ₖ 1).toEuclideanLin errataPauliYWitness⟫_ℂ).re := by
  have hx2 : (stereoSphere4 ⟨errataPauliYWitness, errataPauliYWitness_mem_sphere⟩ :
      EuclideanSpace ℝ (Fin 5)) 2 = -1 := by
    rw [coe_stereoSphere4_apply, stereoCoord_two]
    simp only [pi1_apply, errataPauliYWitness_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_zero, zero_mul, add_zero, star_mul, Complex.star_def, Complex.conj_I,
      ← Complex.ofReal_inv, Complex.conj_ofReal, neg_mul, mul_assoc, Complex.neg_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    linarith [two_mul_inv_sqrt_two_sq]
  have hrepair : (stereoSphere4 ⟨errataPauliYWitness, errataPauliYWitness_mem_sphere⟩ :
      EuclideanSpace ℝ (Fin 5)) 2 =
      -(⟪errataPauliYWitness,
        (pauliYMatrix ⊗ₖ 1).toEuclideanLin errataPauliYWitness⟫_ℂ).re := by
    rw [coe_stereoSphere4_apply, stereoCoord_two_eq_neg_pauliY]
  have hpauli : (⟪errataPauliYWitness,
      (pauliYMatrix ⊗ₖ 1).toEuclideanLin errataPauliYWitness⟫_ℂ).re = 1 := by
    linarith
  refine ⟨hx2, hpauli, ?_, hrepair⟩
  rw [hx2, hpauli]
  norm_num

/-- Sharp general identity on $S^7$ for coordinate $2$ of `stereoSphere4`. -/
theorem stereoSphere4_two_eq_neg_pauliY
    (ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1) :
    (stereoSphere4 ψ : EuclideanSpace ℝ (Fin 5)) 2 =
      -(⟪ψ.1, (pauliYMatrix ⊗ₖ 1).toEuclideanLin ψ.1⟫_ℂ).re := by
  rw [coe_stereoSphere4_apply, stereoCoord_two_eq_neg_pauliY]

/-- Direct algebraic identity refutation of Eq. (13) (`main.tex:268`) on
`errataPauliYWitness`, without projecting through `stereoSphere4`:
$\mathrm{Re}\langle \psi \mid (\sigma_y \otimes I) \mid \psi \rangle = 1$ whereas
$2\,\mathrm{Im}(\pi_1(\psi)) = -1$. -/
theorem errataPauliY_direct_counterexample :
    (⟪errataPauliYWitness, (pauliYMatrix ⊗ₖ 1).toEuclideanLin errataPauliYWitness⟫_ℂ).re = 1 ∧
      2 * (pi1 errataPauliYWitness).im = -1 ∧
      (⟪errataPauliYWitness, (pauliYMatrix ⊗ₖ 1).toEuclideanLin errataPauliYWitness⟫_ℂ).re ≠
        2 * (pi1 errataPauliYWitness).im ∧
      (⟪errataPauliYWitness, (pauliYMatrix ⊗ₖ 1).toEuclideanLin errataPauliYWitness⟫_ℂ).re =
        -(2 * (pi1 errataPauliYWitness).im) := by
  have hpi : 2 * (pi1 errataPauliYWitness).im = -1 := by
    rw [← stereoCoord_two, ← coe_stereoSphere4_apply ⟨errataPauliYWitness,
      errataPauliYWitness_mem_sphere⟩ 2]
    exact errataPauliY_counterexample.1
  have hpauli : (⟪errataPauliYWitness,
      (pauliYMatrix ⊗ₖ 1).toEuclideanLin errataPauliYWitness⟫_ℂ).re = 1 :=
    errataPauliY_counterexample.2.1
  refine ⟨hpauli, hpi, ?_, ?_⟩ <;> linarith

/-! ### Erratum 3: Swapped Real and Imaginary Parts in Spin-Flip Coordinates -/

/-- Unit two-qubit Bell state $(|0f\rangle + |1e\rangle)/\sqrt{2}$ with amplitudes
$(0, 1/\sqrt{2}, 1/\sqrt{2}, 0)$, witnessing the swapped real/imaginary parts in the spin-flip
stereographic coordinates. -/
noncomputable def errataSpinFlipWitness : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦
    ![![0, ((Real.sqrt 2)⁻¹ : ℂ)], ![((Real.sqrt 2)⁻¹ : ℂ), 0]] p.1 p.2

/-- Definitional expansion of `errataSpinFlipWitness`. -/
theorem errataSpinFlipWitness_def : errataSpinFlipWitness =
    WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦
      ![![0, ((Real.sqrt 2)⁻¹ : ℂ)], ![((Real.sqrt 2)⁻¹ : ℂ), 0]] p.1 p.2 := by
  rfl

/-- Coordinatewise evaluation of `errataSpinFlipWitness`. -/
@[simp] theorem errataSpinFlipWitness_apply (p : Fin 2 × Fin 2) :
    errataSpinFlipWitness.ofLp p =
      ![![0, ((Real.sqrt 2)⁻¹ : ℂ)], ![((Real.sqrt 2)⁻¹ : ℂ), 0]] p.1 p.2 := by
  rfl

/-- `errataSpinFlipWitness` belongs to the two-qubit unit sphere $S^7$. -/
theorem errataSpinFlipWitness_mem_sphere :
    errataSpinFlipWitness ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hsq : ‖errataSpinFlipWitness‖ ^ 2 = 1 := by
    rw [← q1NormSq_add_q2NormSq errataSpinFlipWitness]
    simp
    norm_num
  nlinarith [norm_nonneg errataSpinFlipWitness]

/-- `errataSpinFlipWitness` has $(x_3, x_4) = (1, 0)$ while
`spinFlipAmplitude errataSpinFlipWitness = 1` (so both `spinFlipAmplitude` and its conjugate
have imaginary part $0$ and real part $1$), refuting the swapped $\mathrm{Im}/\mathrm{Re}$
formulas under either antilinear bra convention and confirming the sharp repairs
$x_3 = \mathrm{Re}\langle \psi^* \mid \sigma_y \otimes \sigma_y \mid \psi \rangle$ and
$x_4 = \mathrm{Im}\langle \psi^* \mid \sigma_y \otimes \sigma_y \mid \psi \rangle$. -/
theorem errataSpinFlip_counterexample :
    (stereoSphere4 ⟨errataSpinFlipWitness, errataSpinFlipWitness_mem_sphere⟩ :
        EuclideanSpace ℝ (Fin 5)) 3 = 1 ∧
      (stereoSphere4 ⟨errataSpinFlipWitness, errataSpinFlipWitness_mem_sphere⟩ :
        EuclideanSpace ℝ (Fin 5)) 4 = 0 ∧
      (spinFlipAmplitude errataSpinFlipWitness).im = 0 ∧
      (star (spinFlipAmplitude errataSpinFlipWitness)).im = 0 ∧
      (spinFlipAmplitude errataSpinFlipWitness).re = 1 ∧
      (star (spinFlipAmplitude errataSpinFlipWitness)).re = 1 ∧
      (stereoSphere4 ⟨errataSpinFlipWitness, errataSpinFlipWitness_mem_sphere⟩ :
        EuclideanSpace ℝ (Fin 5)) 3 ≠ (spinFlipAmplitude errataSpinFlipWitness).im ∧
      (stereoSphere4 ⟨errataSpinFlipWitness, errataSpinFlipWitness_mem_sphere⟩ :
        EuclideanSpace ℝ (Fin 5)) 3 ≠
        (star (spinFlipAmplitude errataSpinFlipWitness)).im ∧
      (stereoSphere4 ⟨errataSpinFlipWitness, errataSpinFlipWitness_mem_sphere⟩ :
        EuclideanSpace ℝ (Fin 5)) 4 ≠ (spinFlipAmplitude errataSpinFlipWitness).re ∧
      (stereoSphere4 ⟨errataSpinFlipWitness, errataSpinFlipWitness_mem_sphere⟩ :
        EuclideanSpace ℝ (Fin 5)) 4 ≠
        (star (spinFlipAmplitude errataSpinFlipWitness)).re ∧
      (stereoSphere4 ⟨errataSpinFlipWitness, errataSpinFlipWitness_mem_sphere⟩ :
        EuclideanSpace ℝ (Fin 5)) 3 = (spinFlipAmplitude errataSpinFlipWitness).re ∧
      (stereoSphere4 ⟨errataSpinFlipWitness, errataSpinFlipWitness_mem_sphere⟩ :
        EuclideanSpace ℝ (Fin 5)) 4 = (spinFlipAmplitude errataSpinFlipWitness).im := by
  have hamp : spinFlipAmplitude errataSpinFlipWitness = 1 := by
    rw [spinFlipAmplitude_eq]
    simp only [pi2_apply, errataSpinFlipWitness_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, sub_zero, ← Complex.ofReal_inv]
    norm_cast
    exact two_mul_inv_sqrt_two_sq
  have him : (spinFlipAmplitude errataSpinFlipWitness).im = 0 := by rw [hamp]; simp
  have hstar_im : (star (spinFlipAmplitude errataSpinFlipWitness)).im = 0 := by rw [hamp]; simp
  have hre : (spinFlipAmplitude errataSpinFlipWitness).re = 1 := by rw [hamp]; simp
  have hstar_re : (star (spinFlipAmplitude errataSpinFlipWitness)).re = 1 := by rw [hamp]; simp
  have hx3_rep : (stereoSphere4 ⟨errataSpinFlipWitness, errataSpinFlipWitness_mem_sphere⟩ :
      EuclideanSpace ℝ (Fin 5)) 3 = (spinFlipAmplitude errataSpinFlipWitness).re := by
    rw [coe_stereoSphere4_apply, stereoCoord_three_eq_re_spinFlip]
  have hx4_rep : (stereoSphere4 ⟨errataSpinFlipWitness, errataSpinFlipWitness_mem_sphere⟩ :
      EuclideanSpace ℝ (Fin 5)) 4 = (spinFlipAmplitude errataSpinFlipWitness).im := by
    rw [coe_stereoSphere4_apply, stereoCoord_four_eq_im_spinFlip]
  have hx3 : (stereoSphere4 ⟨errataSpinFlipWitness, errataSpinFlipWitness_mem_sphere⟩ :
      EuclideanSpace ℝ (Fin 5)) 3 = 1 := by rw [hx3_rep, hre]
  have hx4 : (stereoSphere4 ⟨errataSpinFlipWitness, errataSpinFlipWitness_mem_sphere⟩ :
      EuclideanSpace ℝ (Fin 5)) 4 = 0 := by rw [hx4_rep, him]
  refine ⟨hx3, hx4, him, hstar_im, hre, hstar_re, ?_, ?_, ?_, ?_, hx3_rep, hx4_rep⟩
  · rw [hx3, him]; norm_num
  · rw [hx3, hstar_im]; norm_num
  · rw [hx4, hre]; norm_num
  · rw [hx4, hstar_re]; norm_num

/-- Sharp general identities on $S^7$ for coordinates $3$ and $4$ of `stereoSphere4`. -/
theorem stereoSphere4_three_four_eq_spinFlip
    (ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1) :
    (stereoSphere4 ψ : EuclideanSpace ℝ (Fin 5)) 3 = (spinFlipAmplitude ψ.1).re ∧
      (stereoSphere4 ψ : EuclideanSpace ℝ (Fin 5)) 4 = (spinFlipAmplitude ψ.1).im := by
  exact ⟨by rw [coe_stereoSphere4_apply, stereoCoord_three_eq_re_spinFlip],
    by rw [coe_stereoSphere4_apply, stereoCoord_four_eq_im_spinFlip]⟩

/-- Direct algebraic identity refutation of Eqs. (14)–(15) (`main.tex:271, 274`) on
`errataSpinFlipWitness`, without projecting through `stereoSphere4`. -/
theorem errataSpinFlip_direct_counterexample :
    (spinFlipAmplitude errataSpinFlipWitness).im ≠ 2 * (pi2 errataSpinFlipWitness).re ∧
      (spinFlipAmplitude errataSpinFlipWitness).re ≠ 2 * (pi2 errataSpinFlipWitness).im ∧
      (spinFlipAmplitude errataSpinFlipWitness).re = 2 * (pi2 errataSpinFlipWitness).re ∧
      (spinFlipAmplitude errataSpinFlipWitness).im = 2 * (pi2 errataSpinFlipWitness).im := by
  have hpi_re : 2 * (pi2 errataSpinFlipWitness).re = 1 := by
    rw [← stereoCoord_three, ← coe_stereoSphere4_apply ⟨errataSpinFlipWitness,
      errataSpinFlipWitness_mem_sphere⟩ 3]
    exact errataSpinFlip_counterexample.1
  have hpi_im : 2 * (pi2 errataSpinFlipWitness).im = 0 := by
    rw [← stereoCoord_four, ← coe_stereoSphere4_apply ⟨errataSpinFlipWitness,
      errataSpinFlipWitness_mem_sphere⟩ 4]
    exact errataSpinFlip_counterexample.2.1
  have him : (spinFlipAmplitude errataSpinFlipWitness).im = 0 :=
    errataSpinFlip_counterexample.2.2.1
  have hre : (spinFlipAmplitude errataSpinFlipWitness).re = 1 :=
    errataSpinFlip_counterexample.2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [him, hpi_re]; norm_num
  · rw [hre, hpi_im]; norm_num
  · rw [hre, hpi_re]
  · rw [him, hpi_im]

end Papers.arxiv_2106_06884
