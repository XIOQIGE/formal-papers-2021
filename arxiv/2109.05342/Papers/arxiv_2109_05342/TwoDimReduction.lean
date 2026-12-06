module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takehiro Kono, Masahiro Yukawa, Tomasz
   Piotrowski, "Relaxed Zero-Forcing Beamformer under Temporally-Correlated Interference",
   arXiv:2109.05342 (v1), https://arxiv.org/abs/2109.05342. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_05342.Beamformers

/-!
# Two-Dimensional Isometric Reduction for Single-Interference Beamforming

Isometric isomorphism between `span {h₀, h₁} ⊂ EuclideanSpace 𝕜 (Fin N)` and
`EuclideanSpace 𝕜 (Fin 2)` for unit steering vectors `h₀, h₁` with `‖⟪h₀, h₁⟫_𝕜‖ < 1`,
together with exact preservation of the RZF, MVDR, ZF, and MMSE-DR beamformers and their
distortionless MSEs from Kono, Yukawa, and Piotrowski, *Relaxed Zero-Forcing Beamformer under
Temporally-Correlated Interference* (`arXiv:2109.05342v1`), Section 4.1 (lines 830--839) and
Section 4.4 (Proofs of Theorems 1 and 3).

## Main declarations

- `canonicalTwoDir₀`, `canonicalTwoDir₁Real`, `canonicalTwoDir₁Complex` (with definitional lemmas
  `canonicalTwoDir₀_def`, `canonicalTwoDir₁Real_def`, `canonicalTwoDir₁Complex_def`): canonical
  2D unit steering vectors `[0, 1]ᵀ`, `[cos τ, sin τ]ᵀ`, and `[cos τ, sin τ * exp(i φ_z)]ᵀ`,
  with inner-product identities `inner_canonicalTwoDir₀_dir₁Real` and
  `inner_canonicalTwoDir₀_dir₁Complex`.
- `twoDimIso`: linear isometry `EuclideanSpace 𝕜 (Fin 2) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin N)` mapping
  `[0, 1]ᵀ ↦ h₀` and `[√(1 - ‖z‖²), z]ᵀ ↦ h₁` onto `Submodule.span 𝕜 {h₀, h₁}`.
- `twoDimSignalCovMatrix`, `twoDimDistortionlessMseMatrix`: induced `2 × 2` covariance matrices.
- `rzfBeamformerOfLambda_eq_twoDimIso`, `mvdrBeamformer_eq_twoDimIso`,
  `zfBeamformer_eq_twoDimIso`, `mmseDrBeamformer_eq_twoDimIso`: exact correspondence of all four
  beamformers under `twoDimIso`.
- `beamformerMSE_twoDimIso_eq`: equality of `N`-sensor and `2`-sensor distortionless MSEs.

## Source correspondence

Anchored to `yukawa_correctionSept11.tex`:
- Section 4.1 (lines 830--839) and Section 4.4.1 / 4.4.3: `twoDimIso`,
  `rzfBeamformerOfLambda_eq_twoDimIso`, `mvdrBeamformer_eq_twoDimIso`,
  `zfBeamformer_eq_twoDimIso`, `mmseDrBeamformer_eq_twoDimIso`, `beamformerMSE_twoDimIso_eq`.

## Formalization Notes

None.
-/

public section

open Set
open scoped InnerProductSpace Matrix ComplexOrder

namespace Papers.arxiv_2109_05342

section CanonicalVectors

/-- Canonical two-dimensional desired-signal steering vector `[0, 1]ᵀ`. -/
@[expose]
def canonicalTwoDir₀ (𝕜 : Type*) [RCLike 𝕜] : EuclideanSpace 𝕜 (Fin 2) :=
  WithLp.toLp 2 ![0, 1]

/-- Definitional equation for `canonicalTwoDir₀`. -/
theorem canonicalTwoDir₀_def (𝕜 : Type*) [RCLike 𝕜] :
    canonicalTwoDir₀ 𝕜 = WithLp.toLp 2 ![0, 1] :=
  rfl

@[simp]
theorem canonicalTwoDir₀_zero (𝕜 : Type*) [RCLike 𝕜] : canonicalTwoDir₀ 𝕜 0 = 0 :=
  rfl

@[simp]
theorem canonicalTwoDir₀_one (𝕜 : Type*) [RCLike 𝕜] : canonicalTwoDir₀ 𝕜 1 = 1 :=
  rfl

/-- Unit-norm property of `canonicalTwoDir₀`. -/
theorem norm_canonicalTwoDir₀ (𝕜 : Type*) [RCLike 𝕜] : ‖canonicalTwoDir₀ 𝕜‖ = 1 := by
  have hsq : ‖canonicalTwoDir₀ 𝕜‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [canonicalTwoDir₀]
  nlinarith [norm_nonneg (canonicalTwoDir₀ 𝕜)]

/-- Canonical two-dimensional real interference steering vector `[cos τ, sin τ]ᵀ`. -/
@[expose]
noncomputable def canonicalTwoDir₁Real (τ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos τ, Real.sin τ]

/-- Definitional equation for `canonicalTwoDir₁Real`. -/
theorem canonicalTwoDir₁Real_def (τ : ℝ) :
    canonicalTwoDir₁Real τ = WithLp.toLp 2 ![Real.cos τ, Real.sin τ] :=
  rfl

@[simp]
theorem canonicalTwoDir₁Real_zero (τ : ℝ) : canonicalTwoDir₁Real τ 0 = Real.cos τ :=
  rfl

@[simp]
theorem canonicalTwoDir₁Real_one (τ : ℝ) : canonicalTwoDir₁Real τ 1 = Real.sin τ :=
  rfl

/-- Unit-norm property of `canonicalTwoDir₁Real τ`. -/
theorem norm_canonicalTwoDir₁Real (τ : ℝ) : ‖canonicalTwoDir₁Real τ‖ = 1 := by
  have hsq : ‖canonicalTwoDir₁Real τ‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [canonicalTwoDir₁Real, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    exact Real.cos_sq_add_sin_sq τ
  nlinarith [norm_nonneg (canonicalTwoDir₁Real τ)]

/-- Inner product `⟪canonicalTwoDir₀ ℝ, canonicalTwoDir₁Real τ⟫_ℝ = sin τ`. -/
theorem inner_canonicalTwoDir₀_dir₁Real (τ : ℝ) :
    ⟪canonicalTwoDir₀ ℝ, canonicalTwoDir₁Real τ⟫_ℝ = Real.sin τ := by
  simp [PiLp.inner_apply, canonicalTwoDir₀, canonicalTwoDir₁Real]

/-- Canonical two-dimensional complex interference steering vector
`[cos τ, sin τ * exp(i φ_z)]ᵀ`. -/
@[expose]
noncomputable def canonicalTwoDir₁Complex (τ ϕz : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![(Real.cos τ : ℂ), (Real.sin τ : ℂ) * Complex.exp (Complex.I * (ϕz : ℂ))]

/-- Definitional equation for `canonicalTwoDir₁Complex`. -/
theorem canonicalTwoDir₁Complex_def (τ ϕz : ℝ) :
    canonicalTwoDir₁Complex τ ϕz =
      WithLp.toLp 2 ![(Real.cos τ : ℂ), (Real.sin τ : ℂ) * Complex.exp (Complex.I * (ϕz : ℂ))] :=
  rfl

@[simp]
theorem canonicalTwoDir₁Complex_zero (τ ϕz : ℝ) :
    canonicalTwoDir₁Complex τ ϕz 0 = (Real.cos τ : ℂ) :=
  rfl

@[simp]
theorem canonicalTwoDir₁Complex_one (τ ϕz : ℝ) :
    canonicalTwoDir₁Complex τ ϕz 1 = (Real.sin τ : ℂ) * Complex.exp (Complex.I * (ϕz : ℂ)) :=
  rfl

/-- Unit-norm property of `canonicalTwoDir₁Complex τ ϕz`. -/
theorem norm_canonicalTwoDir₁Complex (τ ϕz : ℝ) : ‖canonicalTwoDir₁Complex τ ϕz‖ = 1 := by
  have hexp : ‖Complex.exp (Complex.I * (ϕz : ℂ))‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I ϕz
  have hsq : ‖canonicalTwoDir₁Complex τ ϕz‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [canonicalTwoDir₁Complex, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, hexp, mul_one, sq_abs]
    exact Real.cos_sq_add_sin_sq τ
  nlinarith [norm_nonneg (canonicalTwoDir₁Complex τ ϕz)]

/-- Inner product `⟪canonicalTwoDir₀ ℂ, canonicalTwoDir₁Complex τ ϕz⟫_ℂ = sin τ * exp(i φ_z)`. -/
theorem inner_canonicalTwoDir₀_dir₁Complex (τ ϕz : ℝ) :
    ⟪canonicalTwoDir₀ ℂ, canonicalTwoDir₁Complex τ ϕz⟫_ℂ =
      (Real.sin τ : ℂ) * Complex.exp (Complex.I * (ϕz : ℂ)) := by
  simp [PiLp.inner_apply, canonicalTwoDir₀, canonicalTwoDir₁Complex]

end CanonicalVectors

section IsometricEmbedding

variable {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}

/-- Orthonormal complement vector to `h₀` in `span {h₀, h₁}`. -/
noncomputable def twoBasisZero (h₀ h₁ : EuclideanSpace 𝕜 (Fin N)) (z : 𝕜) :
    EuclideanSpace 𝕜 (Fin N) :=
  ((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : 𝕜)⁻¹ • (h₁ - z • h₀)

private lemma twoBasisZero_inner_h₀ {h₀ h₁ : EuclideanSpace 𝕜 (Fin N)} (hh₀ : ‖h₀‖ = 1)
    {z : 𝕜} (hz : ⟪h₀, h₁⟫_𝕜 = z) :
    ⟪twoBasisZero h₀ h₁ z, h₀⟫_𝕜 = 0 := by
  rw [twoBasisZero, inner_smul_left, inner_sub_left, inner_smul_left, ← inner_conj_symm h₁ h₀,
    hz, inner_self_eq_norm_sq_to_K (𝕜 := 𝕜), hh₀]
  simp

private lemma norm_twoBasisZero {h₀ h₁ : EuclideanSpace 𝕜 (Fin N)} (hh₀ : ‖h₀‖ = 1)
    (hh₁ : ‖h₁‖ = 1) {z : 𝕜} (hz : ⟪h₀, h₁⟫_𝕜 = z) (hzLt : ‖z‖ < 1) :
    ‖twoBasisZero h₀ h₁ z‖ = 1 := by
  have hc_pos : 0 < Real.sqrt (1 - ‖z‖ ^ 2) := by
    refine Real.sqrt_pos.mpr ?_
    nlinarith [norm_nonneg z]
  have hdiff_sq : ‖h₁ - z • h₀‖ ^ 2 = 1 - ‖z‖ ^ 2 := by
    have h1 : ((‖h₁ - z • h₀‖ ^ 2 : ℝ) : 𝕜) = ⟪h₁ - z • h₀, h₁ - z • h₀⟫_𝕜 := by
      push_cast
      exact (inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) (h₁ - z • h₀)).symm
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) h₁,
      inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) h₀, hh₁, hh₀, hz, ← inner_conj_symm h₁ h₀, hz] at h1
    have h1' : ((‖h₁ - z • h₀‖ ^ 2 : ℝ) : 𝕜) = ((1 - ‖z‖ ^ 2 : ℝ) : 𝕜) := by
      have hzz : starRingEnd 𝕜 z * z = ((‖z‖ ^ 2 : ℝ) : 𝕜) := by
        push_cast
        exact RCLike.conj_mul z
      calc
        ((‖h₁ - z • h₀‖ ^ 2 : ℝ) : 𝕜)
          = (1 : 𝕜) - z * starRingEnd 𝕜 z - starRingEnd 𝕜 z * z +
              starRingEnd 𝕜 z * (z * (1 : 𝕜)) := by simpa using h1
        _ = (1 : 𝕜) - starRingEnd 𝕜 z * z := by ring
        _ = ((1 - ‖z‖ ^ 2 : ℝ) : 𝕜) := by rw [hzz]; push_cast; ring
    exact_mod_cast h1'
  rw [twoBasisZero, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hc_pos]
  have hdiff : ‖h₁ - z • h₀‖ = Real.sqrt (1 - ‖z‖ ^ 2) := by
    nlinarith [norm_nonneg (h₁ - z • h₀),
      Real.sq_sqrt (show 0 ≤ 1 - ‖z‖ ^ 2 by nlinarith [norm_nonneg z])]
  rw [hdiff, inv_mul_cancel₀ hc_pos.ne']

/-- Linear isometry `EuclideanSpace 𝕜 (Fin 2) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin N)` generated by the
orthonormal pair `(twoBasisZero h₀ h₁ z, h₀)` for unit steering vectors `h₀, h₁` with
`⟪h₀, h₁⟫_𝕜 = z` and `‖z‖ < 1`. -/
noncomputable def twoDimIso {h₀ h₁ : EuclideanSpace 𝕜 (Fin N)} (hh₀ : ‖h₀‖ = 1)
    (hh₁ : ‖h₁‖ = 1) {z : 𝕜} (hz : ⟪h₀, h₁⟫_𝕜 = z) (hzLt : ‖z‖ < 1) :
    EuclideanSpace 𝕜 (Fin 2) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin N) where
  toFun u := u 0 • twoBasisZero h₀ h₁ z + u 1 • h₀
  map_add' u v := by
    simp only [PiLp.add_apply, add_smul]
    abel
  map_smul' c u := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply]
  norm_map' u := by
    let q₀ := twoBasisZero h₀ h₁ z
    have hq₀ : ‖q₀‖ = 1 := norm_twoBasisZero hh₀ hh₁ hz hzLt
    have horth : ⟪q₀, h₀⟫_𝕜 = 0 := twoBasisZero_inner_h₀ hh₀ hz
    have horth' : ⟪h₀, q₀⟫_𝕜 = 0 := by rw [← inner_conj_symm, horth, map_zero]
    have hsqK : ((‖u 0 • q₀ + u 1 • h₀‖ ^ 2 : ℝ) : 𝕜) =
        ((‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 : ℝ) : 𝕜) := by
      push_cast
      rw [← inner_self_eq_norm_sq_to_K (𝕜 := 𝕜), inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        horth, horth', inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) q₀,
        inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) h₀]
      simp only [hq₀, hh₀, RCLike.ofReal_one, one_pow, mul_one, mul_zero, add_zero, zero_add]
      rw [RCLike.conj_mul, RCLike.conj_mul]
    have hsq : ‖u 0 • q₀ + u 1 • h₀‖ ^ 2 = ‖u‖ ^ 2 := by
      have hsqR : ‖u 0 • q₀ + u 1 • h₀‖ ^ 2 = ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 := by exact_mod_cast hsqK
      rw [hsqR, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    change ‖u.ofLp 0 • q₀ + u.ofLp 1 • h₀‖ = ‖u‖
    nlinarith [norm_nonneg (u.ofLp 0 • q₀ + u.ofLp 1 • h₀), norm_nonneg u]

/-- `twoDimIso` preserves inner products. -/
theorem twoDimIso_inner {h₀ h₁ : EuclideanSpace 𝕜 (Fin N)} (hh₀ : ‖h₀‖ = 1)
    (hh₁ : ‖h₁‖ = 1) {z : 𝕜} (hz : ⟪h₀, h₁⟫_𝕜 = z) (hzLt : ‖z‖ < 1)
    (u v : EuclideanSpace 𝕜 (Fin 2)) :
    ⟪twoDimIso hh₀ hh₁ hz hzLt u, twoDimIso hh₀ hh₁ hz hzLt v⟫_𝕜 = ⟪u, v⟫_𝕜 :=
  (twoDimIso hh₀ hh₁ hz hzLt).inner_map_map u v

/-- `twoDimIso` maps `canonicalTwoDir₀ 𝕜` to `h₀`. -/
theorem twoDimIso_canonicalTwoDir₀ {h₀ h₁ : EuclideanSpace 𝕜 (Fin N)} (hh₀ : ‖h₀‖ = 1)
    (hh₁ : ‖h₁‖ = 1) {z : 𝕜} (hz : ⟪h₀, h₁⟫_𝕜 = z) (hzLt : ‖z‖ < 1) :
    twoDimIso hh₀ hh₁ hz hzLt (canonicalTwoDir₀ 𝕜) = h₀ := by
  simp [twoDimIso, canonicalTwoDir₀]

/-- `twoDimIso` maps `[√(1 - ‖z‖²), z]ᵀ` to `h₁`. -/
theorem twoDimIso_dir₁ {h₀ h₁ : EuclideanSpace 𝕜 (Fin N)} (hh₀ : ‖h₀‖ = 1)
    (hh₁ : ‖h₁‖ = 1) {z : 𝕜} (hz : ⟪h₀, h₁⟫_𝕜 = z) (hzLt : ‖z‖ < 1) :
    twoDimIso hh₀ hh₁ hz hzLt
      (WithLp.toLp 2 ![((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : 𝕜), z]) = h₁ := by
  have hc_pos : 0 < Real.sqrt (1 - ‖z‖ ^ 2) := by
    refine Real.sqrt_pos.mpr ?_
    nlinarith [norm_nonneg z]
  have hcK : ((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast hc_pos.ne'
  simp only [twoDimIso, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  change (((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : 𝕜)) • twoBasisZero h₀ h₁ z + z • h₀ = h₁
  simp only [twoBasisZero, smul_smul, mul_inv_cancel₀ hcK, one_smul, sub_add_cancel]

/-- Range of `twoDimIso` equals `Submodule.span 𝕜 {h₀, h₁}`. -/
theorem range_twoDimIso_eq_span {h₀ h₁ : EuclideanSpace 𝕜 (Fin N)} (hh₀ : ‖h₀‖ = 1)
    (hh₁ : ‖h₁‖ = 1) {z : 𝕜} (hz : ⟪h₀, h₁⟫_𝕜 = z) (hzLt : ‖z‖ < 1) :
    LinearMap.range (twoDimIso hh₀ hh₁ hz hzLt).toLinearMap =
      Submodule.span 𝕜 ({h₀, h₁} : Set (EuclideanSpace 𝕜 (Fin N))) := by
  let h₁' : EuclideanSpace 𝕜 (Fin 2) :=
    WithLp.toLp 2 ![((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : 𝕜), z]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨u, rfl⟩
    rw [LinearIsometry.coe_toLinearMap]
    simp only [twoDimIso, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    change u 0 • twoBasisZero h₀ h₁ z + u 1 • h₀ ∈ Submodule.span 𝕜 {h₀, h₁}
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · unfold twoBasisZero
      exact Submodule.smul_mem _ _
        (Submodule.sub_mem _ (Submodule.subset_span (by simp))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
    · exact Submodule.subset_span (by simp)
  · rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · exact ⟨canonicalTwoDir₀ 𝕜, twoDimIso_canonicalTwoDir₀ hh₀ hh₁ hz hzLt⟩
    · exact ⟨h₁', twoDimIso_dir₁ hh₀ hh₁ hz hzLt⟩

/-- Injectivity of `channelMatrix h₀ (fun _ : Fin 1 => h₁)` when `‖⟪h₀, h₁⟫_𝕜‖ < 1`. -/
theorem injective_channelMatrix_two {h₀ h₁ : EuclideanSpace 𝕜 (Fin N)} (hh₀ : ‖h₀‖ = 1)
    (hh₁ : ‖h₁‖ = 1) {z : 𝕜} (hz : ⟪h₀, h₁⟫_𝕜 = z) (hzLt : ‖z‖ < 1) :
    Function.Injective (channelMatrix h₀ (fun _ : Fin 1 => h₁)).mulVec := by
  intro v w hvw
  have hsub : (channelMatrix h₀ (fun _ : Fin 1 => h₁)).mulVec (v - w) = 0 := by
    rw [Matrix.mulVec_sub, hvw, sub_self]
  suffices hzero : v - w = 0 from sub_eq_zero.mp hzero
  set u := v - w
  have hv₀ : u 0 • h₀ + u 1 • h₁ = 0 := by
    refine WithLp.ofLp_injective 2 (funext fun i => ?_)
    have hi := congrFun hsub i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
      Fin.succ_zero_eq_one, Pi.zero_apply, add_zero] at hi
    change h₀ i * u 0 + h₁ i * u 1 = 0 at hi
    simpa [mul_comm] using hi
  have h1 : u 0 + u 1 * z = 0 := by
    have hinner := congrArg (fun x => ⟪h₀, x⟫_𝕜) hv₀
    rw [inner_add_right, inner_smul_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K (𝕜 := 𝕜), hh₀, hz, inner_zero_right] at hinner
    simpa using hinner
  have h2 : u 0 * star z + u 1 = 0 := by
    have hinner := congrArg (fun x => ⟪h₁, x⟫_𝕜) hv₀
    rw [inner_add_right, inner_smul_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K (𝕜 := 𝕜), hh₁, ← inner_conj_symm h₁ h₀, hz,
      inner_zero_right] at hinner
    simpa using hinner
  have hdet : (1 : 𝕜) - z * star z ≠ 0 := by
    have hzz : z * star z = ((‖z‖ ^ 2 : ℝ) : 𝕜) := by
      rw [mul_comm, ← starRingEnd_apply, RCLike.conj_mul]
      norm_cast
    rw [hzz]
    have hne : (1 - ‖z‖ ^ 2 : ℝ) ≠ 0 := by nlinarith [norm_nonneg z]
    exact_mod_cast hne
  have hv1 : u 1 = 0 := by
    have hcomb : ((1 : 𝕜) - z * star z) * u 1 = 0 := by
      linear_combination h2 - star z * h1
    exact (mul_eq_zero.mp hcomb).resolve_left hdet
  have hv0 : u 0 = 0 := by linear_combination h1 - z * hv1
  ext a
  fin_cases a <;> simp [hv0, hv1]

end IsometricEmbedding

section BeamformerReduction

variable {𝕜 : Type*} [RCLike 𝕜] {Ω : Type*} [MeasureTheory.MeasureSpace Ω] {N : ℕ}

/-- Two-dimensional received signal covariance matrix associated with a single-interference model.
-/
@[expose]
def twoDimSignalCovMatrix (σ₀Sq σnSq : ℝ) (c₁ : 𝕜) (C_I : Matrix (Fin 1) (Fin 1) 𝕜)
    (h₀' h₁' : EuclideanSpace 𝕜 (Fin 2)) : Matrix (Fin 2) (Fin 2) 𝕜 :=
  (σnSq : 𝕜) • 1 +
    channelMatrix h₀' (fun _ : Fin 1 => h₁') *
      sourceCovMatrix σ₀Sq (fun _ : Fin 1 => c₁) C_I *
      (channelMatrix h₀' (fun _ : Fin 1 => h₁'))ᴴ

/-- Definitional equation for `twoDimSignalCovMatrix`. -/
theorem twoDimSignalCovMatrix_def (σ₀Sq σnSq : ℝ) (c₁ : 𝕜) (C_I : Matrix (Fin 1) (Fin 1) 𝕜)
    (h₀' h₁' : EuclideanSpace 𝕜 (Fin 2)) :
    twoDimSignalCovMatrix σ₀Sq σnSq c₁ C_I h₀' h₁' =
      (σnSq : 𝕜) • 1 +
        channelMatrix h₀' (fun _ : Fin 1 => h₁') *
          sourceCovMatrix σ₀Sq (fun _ : Fin 1 => c₁) C_I *
          (channelMatrix h₀' (fun _ : Fin 1 => h₁'))ᴴ :=
  rfl

/-- Two-dimensional distortionless MSE matrix associated with a single-interference model. -/
@[expose]
def twoDimDistortionlessMseMatrix (σnSq : ℝ) (h₁' : EuclideanSpace 𝕜 (Fin 2))
    (C_I : Matrix (Fin 1) (Fin 1) 𝕜) : Matrix (Fin 2) (Fin 2) 𝕜 :=
  distortionlessMseMatrix σnSq (fun _ : Fin 1 => h₁') C_I

/-- Definitional equation for `twoDimDistortionlessMseMatrix`. -/
theorem twoDimDistortionlessMseMatrix_def (σnSq : ℝ) (h₁' : EuclideanSpace 𝕜 (Fin 2))
    (C_I : Matrix (Fin 1) (Fin 1) 𝕜) :
    twoDimDistortionlessMseMatrix σnSq h₁' C_I =
      distortionlessMseMatrix σnSq (fun _ : Fin 1 => h₁') C_I :=
  rfl

private lemma inner_eq_sum_star_mul_two {M : ℕ} (u v : EuclideanSpace 𝕜 (Fin M)) :
    ⟪u, v⟫_𝕜 = ∑ i : Fin M, star (u i) * v i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply]
  refine Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma signalCovMatrix_mul_twoDimIso (m : CorrelatedSignalModel 𝕜 Ω N 1)
    {z : 𝕜} (hz : ⟪m.h₀, m.hI 0⟫_𝕜 = z) (hzLt : ‖z‖ < 1) (w₂ : EuclideanSpace 𝕜 (Fin 2)) :
    let Φ := twoDimIso m.h₀_norm (m.hI_norm 0) hz hzLt
    let h₀' := canonicalTwoDir₀ 𝕜
    let h₁' : EuclideanSpace 𝕜 (Fin 2) :=
      WithLp.toLp 2 ![((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : 𝕜), z]
    (signalCovMatrix m).toEuclideanLin (Φ w₂) =
      Φ ((twoDimSignalCovMatrix m.σ₀Sq m.σnSq (m.c 0) m.cI h₀' h₁').toEuclideanLin w₂) := by
  intro Φ h₀' h₁'
  have hh₀ : Φ h₀' = m.h₀ := twoDimIso_canonicalTwoDir₀ m.h₀_norm (m.hI_norm 0) hz hzLt
  have hh₁ : Φ h₁' = m.hI 0 := twoDimIso_dir₁ m.h₀_norm (m.hI_norm 0) hz hzLt
  have hi₀ : ⟪m.h₀, Φ w₂⟫_𝕜 = ⟪h₀', w₂⟫_𝕜 := by
    rw [← hh₀, twoDimIso_inner]
  have hi₁ : ⟪m.hI 0, Φ w₂⟫_𝕜 = ⟪h₁', w₂⟫_𝕜 := by
    rw [← hh₁, twoDimIso_inner]
  have hcolN0 : WithLp.toLp 2 ((channelMatrix m.h₀ m.hI).col 0) = m.h₀ := by ext i; rfl
  have hcolN1 : WithLp.toLp 2 ((channelMatrix m.h₀ m.hI).col 1) = m.hI 0 := by ext i; rfl
  have hcol20 : WithLp.toLp 2 ((channelMatrix h₀' (fun _ : Fin 1 => h₁')).col 0) = h₀' := by
    ext i; rfl
  have hcol21 : WithLp.toLp 2 ((channelMatrix h₀' (fun _ : Fin 1 => h₁')).col 1) = h₁' := by
    ext i; rfl
  have hcol_eq : ∀ a : Fin 2,
      ⟪WithLp.toLp 2 ((channelMatrix m.h₀ m.hI).col a), Φ w₂⟫_𝕜 =
      ⟪WithLp.toLp 2 ((channelMatrix h₀' (fun _ : Fin 1 => h₁')).col a), w₂⟫_𝕜 := by
    intro a
    match a with
    | 0 => rw [hcolN0, hcol20, hi₀]
    | 1 => rw [hcolN1, hcol21, hi₁]
  have hsum_N : (signalCovMatrix m).toEuclideanLin (Φ w₂) =
      (m.σnSq : 𝕜) • Φ w₂ +
        ∑ a : Fin 2, ∑ b : Fin 2,
          (sourceCovMatrix m.σ₀Sq m.c m.cI a b *
            ⟪WithLp.toLp 2 ((channelMatrix m.h₀ m.hI).col b), Φ w₂⟫_𝕜) •
            WithLp.toLp 2 ((channelMatrix m.h₀ m.hI).col a) := by
    refine WithLp.ofLp_injective 2 (funext fun i => ?_)
    rw [signalCovMatrix_def]
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sum,
      WithLp.ofLp_toLp, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.col_apply,
      inner_eq_sum_star_mul_two, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun a _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i' _ => ?_
    ring
  have hsum_2 : (twoDimSignalCovMatrix m.σ₀Sq m.σnSq (m.c 0) m.cI h₀' h₁').toEuclideanLin w₂ =
      (m.σnSq : 𝕜) • w₂ +
        ∑ a : Fin 2, ∑ b : Fin 2,
          (sourceCovMatrix m.σ₀Sq (fun _ : Fin 1 => m.c 0) m.cI a b *
            ⟪WithLp.toLp 2 ((channelMatrix h₀' (fun _ : Fin 1 => h₁')).col b), w₂⟫_𝕜) •
            WithLp.toLp 2 ((channelMatrix h₀' (fun _ : Fin 1 => h₁')).col a) := by
    refine WithLp.ofLp_injective 2 (funext fun i => ?_)
    rw [twoDimSignalCovMatrix]
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sum,
      WithLp.ofLp_toLp, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.col_apply,
      inner_eq_sum_star_mul_two, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun a _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i' _ => ?_
    ring
  have hc_fun : m.c = fun _ : Fin 1 => m.c 0 := funext fun j => by fin_cases j; rfl
  rw [hsum_N, hsum_2, map_add, map_smul, map_sum]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun a _ => ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, hc_fun, hcol_eq b]
  congr 1
  match a with
  | 0 => rw [hcolN0, hcol20, hh₀]
  | 1 => rw [hcolN1, hcol21, hh₁]

private lemma rzfRegMatrix_mul_twoDimIso (m : CorrelatedSignalModel 𝕜 Ω N 1)
    {z : 𝕜} (hz : ⟪m.h₀, m.hI 0⟫_𝕜 = z) (hzLt : ‖z‖ < 1) (lam : ℝ)
    (w₂ : EuclideanSpace 𝕜 (Fin 2)) :
    let Φ := twoDimIso m.h₀_norm (m.hI_norm 0) hz hzLt
    let h₀' := canonicalTwoDir₀ 𝕜
    let h₁' : EuclideanSpace 𝕜 (Fin 2) :=
      WithLp.toLp 2 ![((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : 𝕜), z]
    (rzfRegMatrix (signalCovMatrix m) (interferenceMatrix m.hI) lam).toEuclideanLin (Φ w₂) =
      Φ ((rzfRegMatrix (twoDimSignalCovMatrix m.σ₀Sq m.σnSq (m.c 0) m.cI h₀' h₁')
        (interferenceMatrix (fun _ : Fin 1 => h₁')) lam).toEuclideanLin w₂) := by
  intro Φ h₀' h₁'
  have hh₁ : Φ h₁' = m.hI 0 := twoDimIso_dir₁ m.h₀_norm (m.hI_norm 0) hz hzLt
  have hi₁ : ⟪m.hI 0, Φ w₂⟫_𝕜 = ⟪h₁', w₂⟫_𝕜 := by rw [← hh₁, twoDimIso_inner]
  have hHH_N : ((interferenceMatrix m.hI) * (interferenceMatrix m.hI)ᴴ).toEuclideanLin (Φ w₂) =
      ⟪h₁', w₂⟫_𝕜 • m.hI 0 := by
    ext i
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.conjTranspose_apply, interferenceMatrix_apply, Fin.sum_univ_one, PiLp.smul_apply,
      smul_eq_mul, ← hi₁, inner_eq_sum_star_mul_two]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => by ring
  have hHH_2 : ((interferenceMatrix (fun _ : Fin 1 => h₁')) *
      (interferenceMatrix (fun _ : Fin 1 => h₁'))ᴴ).toEuclideanLin w₂ = ⟪h₁', w₂⟫_𝕜 • h₁' := by
    ext i
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.conjTranspose_apply, interferenceMatrix_apply, Fin.sum_univ_one, PiLp.smul_apply,
      smul_eq_mul, inner_eq_sum_star_mul_two]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => by ring
  have hlin_add : ∀ A B : Matrix (Fin N) (Fin N) 𝕜,
      (A + B).toEuclideanLin = A.toEuclideanLin + B.toEuclideanLin := fun A B => by
    ext x i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hlin_smul : ∀ (c : 𝕜) (A : Matrix (Fin N) (Fin N) 𝕜),
      (c • A).toEuclideanLin = c • A.toEuclideanLin := fun c A => by
    ext x i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hlin_add2 : ∀ A B : Matrix (Fin 2) (Fin 2) 𝕜,
      (A + B).toEuclideanLin = A.toEuclideanLin + B.toEuclideanLin := fun A B => by
    ext x i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hlin_smul2 : ∀ (c : 𝕜) (A : Matrix (Fin 2) (Fin 2) 𝕜),
      (c • A).toEuclideanLin = c • A.toEuclideanLin := fun c A => by
    ext x i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [rzfRegMatrix_def, rzfRegMatrix_def, hlin_add, hlin_smul, hlin_add2, hlin_smul2,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    map_add, map_smul, signalCovMatrix_mul_twoDimIso m hz hzLt w₂, hHH_N, hHH_2, map_smul, hh₁]

/-- Exact `2D` isometric representation of `rzfBeamformerOfLambda` for `J = 1`. -/
theorem rzfBeamformerOfLambda_eq_twoDimIso (m : CorrelatedSignalModel 𝕜 Ω N 1)
    {z : 𝕜} (hz : ⟪m.h₀, m.hI 0⟫_𝕜 = z) (hzLt : ‖z‖ < 1) {lam : ℝ} (hlam : 0 ≤ lam)
    {R₂ : Matrix (Fin 2) (Fin 2) 𝕜} (hR₂ : R₂.PosDef)
    (hR₂_eq : R₂ = twoDimSignalCovMatrix m.σ₀Sq m.σnSq (m.c 0) m.cI (canonicalTwoDir₀ 𝕜)
      (WithLp.toLp 2 ![((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : 𝕜), z])) :
    let Φ := twoDimIso m.h₀_norm (m.hI_norm 0) hz hzLt
    let h₀' := canonicalTwoDir₀ 𝕜
    let h₁' : EuclideanSpace 𝕜 (Fin 2) :=
      WithLp.toLp 2 ![((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : 𝕜), z]
    rzfBeamformerOfLambda (signalCovMatrix m) m.h₀ (interferenceMatrix m.hI) lam =
      Φ (rzfBeamformerOfLambda R₂ h₀' (interferenceMatrix (fun _ : Fin 1 => h₁')) lam) := by
  intro Φ h₀' h₁'
  have hh₀ : m.h₀ ≠ 0 := fun h0 => by
    have h := m.h₀_norm; rw [h0, norm_zero] at h; exact zero_ne_one h
  have hh₀' : h₀' ≠ 0 := fun h0 => by
    have h := norm_canonicalTwoDir₀ 𝕜; rw [show canonicalTwoDir₀ 𝕜 = 0 from h0, norm_zero] at h
    exact zero_ne_one h
  let w₂ := rzfBeamformerOfLambda R₂ h₀' (interferenceMatrix (fun _ : Fin 1 => h₁')) lam
  let M_N := rzfRegMatrix (signalCovMatrix m) (interferenceMatrix m.hI) lam
  let M_2 := rzfRegMatrix R₂ (interferenceMatrix (fun _ : Fin 1 => h₁')) lam
  have hMN : M_N.PosDef := rzfRegMatrix_posDef (signalCovMatrix_posDef m) _ hlam
  have hM2 : M_2.PosDef := rzfRegMatrix_posDef hR₂ _ hlam
  have hw₂_mem : w₂ ∈ DistortionlessSet h₀' :=
    (posDef_distortionless_isUniqueMinOn hM2 hh₀').1
  have hΦw₂_mem : Φ w₂ ∈ DistortionlessSet m.h₀ := by
    rw [mem_distortionlessSet_iff, ← twoDimIso_canonicalTwoDir₀ m.h₀_norm (m.hI_norm 0) hz hzLt,
      twoDimIso_inner]
    exact (mem_distortionlessSet_iff h₀' w₂).mp hw₂_mem
  have horth : ∀ w ∈ DistortionlessSet m.h₀, ⟪w - Φ w₂, M_N.toEuclideanLin (Φ w₂)⟫_𝕜 = 0 := by
    intro w hw
    have hmul : M_N.toEuclideanLin (Φ w₂) = Φ (M_2.toEuclideanLin w₂) := by
      dsimp only [M_N, M_2]
      rw [hR₂_eq]
      exact rzfRegMatrix_mul_twoDimIso m hz hzLt lam w₂
    have hM2w₂ : M_2.toEuclideanLin w₂ =
        (⟪h₀', M_2⁻¹.toEuclideanLin h₀'⟫_𝕜)⁻¹ • h₀' := by
      dsimp only [w₂]
      exact posDef_distortionless_mul_eq hM2 h₀'
    rw [hmul, hM2w₂, map_smul,
      twoDimIso_canonicalTwoDir₀ m.h₀_norm (m.hI_norm 0) hz hzLt, inner_smul_right,
      inner_sub_left, (mem_distortionlessSet_iff m.h₀ w).mp hw,
      (mem_distortionlessSet_iff m.h₀ (Φ w₂)).mp hΦw₂_mem, sub_self, mul_zero]
  obtain ⟨_, hmin₁, _⟩ := posDef_distortionless_isUniqueMinOn hMN hh₀
  obtain ⟨_, huniq₂⟩ := posDef_quad_isUniqueMinOn hMN hΦw₂_mem horth
  exact huniq₂ _ (posDef_distortionless_isUniqueMinOn hMN hh₀).1 (hmin₁ hΦw₂_mem)

/-- Exact `2D` isometric representation of `mvdrBeamformer` for `J = 1`. -/
theorem mvdrBeamformer_eq_twoDimIso (m : CorrelatedSignalModel 𝕜 Ω N 1)
    {z : 𝕜} (hz : ⟪m.h₀, m.hI 0⟫_𝕜 = z) (hzLt : ‖z‖ < 1)
    {R₂ : Matrix (Fin 2) (Fin 2) 𝕜} (hR₂ : R₂.PosDef)
    (hR₂_eq : R₂ = twoDimSignalCovMatrix m.σ₀Sq m.σnSq (m.c 0) m.cI (canonicalTwoDir₀ 𝕜)
      (WithLp.toLp 2 ![((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : 𝕜), z])) :
    let Φ := twoDimIso m.h₀_norm (m.hI_norm 0) hz hzLt
    mvdrBeamformer (signalCovMatrix m) m.h₀ = Φ (mvdrBeamformer R₂ (canonicalTwoDir₀ 𝕜)) := by
  have h0 := rzfBeamformerOfLambda_eq_twoDimIso m hz hzLt le_rfl hR₂ hR₂_eq
  simpa only [rzfBeamformerOfLambda_zero] using h0

/-- Exact `2D` isometric representation of `zfBeamformer` for `J = 1`. -/
theorem zfBeamformer_eq_twoDimIso (m : CorrelatedSignalModel 𝕜 Ω N 1)
    {z : 𝕜} (hz : ⟪m.h₀, m.hI 0⟫_𝕜 = z) (hzLt : ‖z‖ < 1)
    {R₂ : Matrix (Fin 2) (Fin 2) 𝕜} (hR₂ : R₂.PosDef)
    (hR₂_eq : R₂ = twoDimSignalCovMatrix m.σ₀Sq m.σnSq (m.c 0) m.cI (canonicalTwoDir₀ 𝕜)
      (WithLp.toLp 2 ![((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : 𝕜), z])) :
    let Φ := twoDimIso m.h₀_norm (m.hI_norm 0) hz hzLt
    let h₀' := canonicalTwoDir₀ 𝕜
    let h₁' : EuclideanSpace 𝕜 (Fin 2) :=
      WithLp.toLp 2 ![((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : 𝕜), z]
    zfBeamformer (signalCovMatrix m) m.h₀ (interferenceMatrix m.hI) =
      Φ (zfBeamformer R₂ h₀' (interferenceMatrix (fun _ : Fin 1 => h₁'))) := by
  intro Φ h₀' h₁'
  have hc_pos : 0 < Real.sqrt (1 - ‖z‖ ^ 2) := by
    refine Real.sqrt_pos.mpr ?_; nlinarith [norm_nonneg z]
  have hh₁'_norm : ‖h₁'‖ = 1 := by
    have hsq : ‖h₁'‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [h₁', Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.norm_ofReal,
        abs_of_pos hc_pos, Real.sq_sqrt (show 0 ≤ 1 - ‖z‖ ^ 2 by nlinarith [norm_nonneg z])]
      ring
    nlinarith [norm_nonneg h₁']
  have hz' : ⟪h₀', h₁'⟫_𝕜 = z := by
    simp [h₀', h₁', PiLp.inner_apply, canonicalTwoDir₀]
  have hH_N : Function.Injective
      (augChannelMatrix m.h₀ (interferenceMatrix m.hI)).mulVec := by
    have hsub : m.hI = fun _ : Fin 1 => m.hI 0 := funext fun j => by fin_cases j; rfl
    rw [augChannelMatrix_interferenceMatrix, hsub]
    exact injective_channelMatrix_two m.h₀_norm (m.hI_norm 0) hz hzLt
  have hH_2 : Function.Injective
      (augChannelMatrix h₀' (interferenceMatrix (fun _ : Fin 1 => h₁'))).mulVec := by
    rw [augChannelMatrix_interferenceMatrix]
    exact injective_channelMatrix_two (norm_canonicalTwoDir₀ 𝕜) hh₁'_norm hz' hzLt
  let w₂ := zfBeamformer R₂ h₀' (interferenceMatrix (fun _ : Fin 1 => h₁'))
  obtain ⟨hw₂_mem, _, _⟩ := zfBeamformer_isUniqueMinOn hR₂ hH_2
  have hΦw₂_mem : Φ w₂ ∈
      {w ∈ DistortionlessSet m.h₀ |
        ‖WithLp.toLp 2 ((interferenceMatrix m.hI)ᴴ *ᵥ w.ofLp)‖ ^ 2 ≤ 0} := by
    refine ⟨?_, ?_⟩
    · rw [mem_distortionlessSet_iff, ← twoDimIso_canonicalTwoDir₀ m.h₀_norm (m.hI_norm 0) hz hzLt,
        twoDimIso_inner]
      exact (mem_distortionlessSet_iff h₀' w₂).mp hw₂_mem.1
    · have hleak : ‖WithLp.toLp 2 ((interferenceMatrix m.hI)ᴴ *ᵥ (Φ w₂).ofLp)‖ ^ 2 =
          ‖WithLp.toLp 2 ((interferenceMatrix (fun _ : Fin 1 => h₁'))ᴴ *ᵥ w₂.ofLp)‖ ^ 2 := by
        rw [← interferenceLeakageSq_eq_norm_sq, ← interferenceLeakageSq_eq_norm_sq,
          interferenceLeakageSq_def, interferenceLeakageSq_def, Fin.sum_univ_one, Fin.sum_univ_one,
          ← twoDimIso_dir₁ m.h₀_norm (m.hI_norm 0) hz hzLt, twoDimIso_inner]
      rw [hleak]
      exact hw₂_mem.2
  obtain ⟨_, hmin₁, _⟩ := zfBeamformer_isUniqueMinOn (signalCovMatrix_posDef m) hH_N
  have horth : ∀ w ∈
      {w ∈ DistortionlessSet m.h₀ | ‖WithLp.toLp 2 ((interferenceMatrix m.hI)ᴴ *ᵥ w.ofLp)‖ ^ 2 ≤ 0},
      ⟪w - Φ w₂, (signalCovMatrix m).toEuclideanLin (Φ w₂)⟫_𝕜 = 0 := by
    intro w hw
    have hmul : (signalCovMatrix m).toEuclideanLin (Φ w₂) = Φ (R₂.toEuclideanLin w₂) := by
      rw [hR₂_eq]
      exact signalCovMatrix_mul_twoDimIso m hz hzLt w₂
    let H₂ := augChannelMatrix h₀' (interferenceMatrix (fun _ : Fin 1 => h₁'))
    let c₀ : Fin 2 → 𝕜 := Fin.cases 1 (fun _ => 0)
    have hR₂w₂ : R₂.toEuclideanLin w₂ =
        WithLp.toLp 2 (H₂ *ᵥ ((H₂ᴴ * R₂⁻¹ * H₂)⁻¹ *ᵥ c₀)) := by
      refine WithLp.ofLp_injective 2 (funext fun i => ?_)
      change (R₂ *ᵥ ((R₂⁻¹ * H₂ * (H₂ᴴ * R₂⁻¹ * H₂)⁻¹) *ᵥ c₀)) i =
        (H₂ *ᵥ ((H₂ᴴ * R₂⁻¹ * H₂)⁻¹ *ᵥ c₀)) i
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc R₂ (R₂⁻¹ * H₂), ← Matrix.mul_assoc R₂ R₂⁻¹ H₂,
        Matrix.mul_nonsing_inv R₂ hR₂.det_pos.ne'.isUnit, Matrix.one_mul, Matrix.mulVec_mulVec]
    set u := (H₂ᴴ * R₂⁻¹ * H₂)⁻¹ *ᵥ c₀
    have hR₂w₂_span : R₂.toEuclideanLin w₂ = u 0 • h₀' + u 1 • h₁' := by
      refine WithLp.ofLp_injective 2 (funext fun i => ?_)
      rw [hR₂w₂]
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
        Fin.succ_zero_eq_one, add_zero]
      change h₀' i * u 0 + h₁' i * u 1 = u 0 * h₀' i + u 1 * h₁' i
      ring
    have hΦR₂w₂ : Φ (R₂.toEuclideanLin w₂) = u 0 • m.h₀ + u 1 • m.hI 0 := by
      rw [hR₂w₂_span, map_add, map_smul, map_smul,
        twoDimIso_canonicalTwoDir₀ m.h₀_norm (m.hI_norm 0) hz hzLt,
        twoDimIso_dir₁ m.h₀_norm (m.hI_norm 0) hz hzLt]
    have hw_h₀ : ⟪w - Φ w₂, m.h₀⟫_𝕜 = 0 := by
      rw [inner_sub_left, (mem_distortionlessSet_iff m.h₀ w).mp hw.1,
        (mem_distortionlessSet_iff m.h₀ (Φ w₂)).mp hΦw₂_mem.1, sub_self]
    have hw_hI : ∀ v ∈
        {w ∈ DistortionlessSet m.h₀ |
          ‖WithLp.toLp 2 ((interferenceMatrix m.hI)ᴴ *ᵥ w.ofLp)‖ ^ 2 ≤ 0},
        ⟪v, m.hI 0⟫_𝕜 = 0 := by
      intro v hv
      have h0 : ‖WithLp.toLp 2 ((interferenceMatrix m.hI)ᴴ *ᵥ v.ofLp)‖ ^ 2 ≤ 0 := hv.2
      rw [← interferenceLeakageSq_eq_norm_sq, interferenceLeakageSq_def, Fin.sum_univ_one] at h0
      have hnorm0 : ‖⟪v, m.hI 0⟫_𝕜‖ = 0 := by nlinarith [norm_nonneg ⟪v, m.hI 0⟫_𝕜]
      exact norm_eq_zero.mp hnorm0
    rw [hmul, hΦR₂w₂, inner_add_right, inner_smul_right, inner_smul_right, hw_h₀,
      inner_sub_left, hw_hI w hw, hw_hI (Φ w₂) hΦw₂_mem, sub_self, mul_zero, mul_zero, add_zero]
  obtain ⟨_, huniq₂⟩ := posDef_quad_isUniqueMinOn (signalCovMatrix_posDef m) hΦw₂_mem horth
  exact huniq₂ _ (zfBeamformer_isUniqueMinOn (signalCovMatrix_posDef m) hH_N).1
    (hmin₁ hΦw₂_mem)

/-- Exact `2D` isometric representation of `mmseDrBeamformer` for `J = 1`. -/
theorem mmseDrBeamformer_eq_twoDimIso (m : CorrelatedSignalModel 𝕜 Ω N 1)
    {z : 𝕜} (hz : ⟪m.h₀, m.hI 0⟫_𝕜 = z) (hzLt : ‖z‖ < 1)
    {Rtilde₂ : Matrix (Fin 2) (Fin 2) 𝕜} (hRtilde₂ : Rtilde₂.PosDef)
    (hRtilde₂_eq : Rtilde₂ = twoDimDistortionlessMseMatrix m.σnSq
      (WithLp.toLp 2 ![((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : 𝕜), z]) m.cI) :
    let Φ := twoDimIso m.h₀_norm (m.hI_norm 0) hz hzLt
    mmseDrBeamformer (distortionlessMseMatrix m.σnSq m.hI m.cI) m.h₀ =
      Φ (mmseDrBeamformer Rtilde₂ (canonicalTwoDir₀ 𝕜)) := by
  intro Φ
  let h₀' := canonicalTwoDir₀ 𝕜
  let h₁' : EuclideanSpace 𝕜 (Fin 2) :=
    WithLp.toLp 2 ![((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : 𝕜), z]
  have hh₀ : m.h₀ ≠ 0 := fun h0 => by
    have h := m.h₀_norm; rw [h0, norm_zero] at h; exact zero_ne_one h
  have hh₀' : h₀' ≠ 0 := fun h0 => by
    have h := norm_canonicalTwoDir₀ 𝕜; rw [show canonicalTwoDir₀ 𝕜 = 0 from h0, norm_zero] at h
    exact zero_ne_one h
  have hh₁ : Φ h₁' = m.hI 0 := twoDimIso_dir₁ m.h₀_norm (m.hI_norm 0) hz hzLt
  let w₂ := mmseDrBeamformer Rtilde₂ h₀'
  have hw₂_mem : w₂ ∈ DistortionlessSet h₀' :=
    (posDef_distortionless_isUniqueMinOn hRtilde₂ hh₀').1
  have hΦw₂_mem : Φ w₂ ∈ DistortionlessSet m.h₀ := by
    rw [mem_distortionlessSet_iff, ← twoDimIso_canonicalTwoDir₀ m.h₀_norm (m.hI_norm 0) hz hzLt,
      twoDimIso_inner]
    exact (mem_distortionlessSet_iff h₀' w₂).mp hw₂_mem
  have hmul : (distortionlessMseMatrix m.σnSq m.hI m.cI).toEuclideanLin (Φ w₂) =
      Φ (Rtilde₂.toEuclideanLin w₂) := by
    rw [hRtilde₂_eq, twoDimDistortionlessMseMatrix]
    have hi₁ : ⟪m.hI 0, Φ w₂⟫_𝕜 = ⟪h₁', w₂⟫_𝕜 := by rw [← hh₁, twoDimIso_inner]
    have hN : (distortionlessMseMatrix m.σnSq m.hI m.cI).toEuclideanLin (Φ w₂) =
        (m.σnSq : 𝕜) • Φ w₂ + (m.cI 0 0 * ⟪m.hI 0, Φ w₂⟫_𝕜) • m.hI 0 := by
      refine WithLp.ofLp_injective 2 (funext fun i => ?_)
      rw [distortionlessMseMatrix_def]
      simp only [Matrix.toLpLin_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, inner_eq_sum_star_mul_two, Matrix.add_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.conjTranspose_apply, interferenceMatrix_apply,
        Fin.sum_univ_one]
      refine congrArg₂ (· + ·) rfl ?_
      rw [mul_comm _ ((m.hI 0).ofLp i), ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have h2 : (distortionlessMseMatrix m.σnSq (fun _ : Fin 1 => h₁') m.cI).toEuclideanLin w₂ =
        (m.σnSq : 𝕜) • w₂ + (m.cI 0 0 * ⟪h₁', w₂⟫_𝕜) • h₁' := by
      refine WithLp.ofLp_injective 2 (funext fun i => ?_)
      rw [distortionlessMseMatrix_def]
      simp only [Matrix.toLpLin_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, inner_eq_sum_star_mul_two, Matrix.add_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.conjTranspose_apply, interferenceMatrix_apply,
        Fin.sum_univ_one]
      refine congrArg₂ (· + ·) rfl ?_
      rw [mul_comm _ (h₁'.ofLp i), ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hN, h2, map_add, map_smul, map_smul, hh₁, hi₁]
  have horth : ∀ w ∈ DistortionlessSet m.h₀,
      ⟪w - Φ w₂, (distortionlessMseMatrix m.σnSq m.hI m.cI).toEuclideanLin (Φ w₂)⟫_𝕜 = 0 := by
    intro w hw
    have hRtildew₂ : Rtilde₂.toEuclideanLin w₂ =
        (⟪h₀', Rtilde₂⁻¹.toEuclideanLin h₀'⟫_𝕜)⁻¹ • h₀' := by
      dsimp only [w₂]
      exact posDef_distortionless_mul_eq hRtilde₂ h₀'
    rw [hmul, hRtildew₂, map_smul,
      twoDimIso_canonicalTwoDir₀ m.h₀_norm (m.hI_norm 0) hz hzLt, inner_smul_right,
      inner_sub_left, (mem_distortionlessSet_iff m.h₀ w).mp hw,
      (mem_distortionlessSet_iff m.h₀ (Φ w₂)).mp hΦw₂_mem, sub_self, mul_zero]
  obtain ⟨_, hmin₁, _⟩ :=
    posDef_distortionless_isUniqueMinOn (distortionlessMseMatrix_posDef m) hh₀
  obtain ⟨_, huniq₂⟩ :=
    posDef_quad_isUniqueMinOn (distortionlessMseMatrix_posDef m) hΦw₂_mem horth
  exact huniq₂ _ (posDef_distortionless_isUniqueMinOn (distortionlessMseMatrix_posDef m) hh₀).1
    (hmin₁ hΦw₂_mem)

/-- Equality of `N`-dimensional and `2`-dimensional distortionless MSE functionals under
`twoDimIso`. -/
theorem beamformerMSE_twoDimIso_eq (m : CorrelatedSignalModel 𝕜 Ω N 1)
    {z : 𝕜} (hz : ⟪m.h₀, m.hI 0⟫_𝕜 = z) (hzLt : ‖z‖ < 1) (w₂ : EuclideanSpace 𝕜 (Fin 2)) :
    let Φ := twoDimIso m.h₀_norm (m.hI_norm 0) hz hzLt
    let h₁' : EuclideanSpace 𝕜 (Fin 2) :=
      WithLp.toLp 2 ![((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : 𝕜), z]
    beamformerMSE m.σnSq m.hI m.cI (Φ w₂) =
      beamformerMSE m.σnSq (fun _ : Fin 1 => h₁') m.cI w₂ := by
  intro Φ h₁'
  have hh₁ : Φ h₁' = m.hI 0 := twoDimIso_dir₁ m.h₀_norm (m.hI_norm 0) hz hzLt
  have hnorm : ‖Φ w₂‖ = ‖w₂‖ := Φ.norm_map w₂
  have hi₁ : ⟪m.hI 0, Φ w₂⟫_𝕜 = ⟪h₁', w₂⟫_𝕜 := by rw [← hh₁, twoDimIso_inner]
  have hi₂ : ⟪Φ w₂, m.hI 0⟫_𝕜 = ⟪w₂, h₁'⟫_𝕜 := by rw [← hh₁, twoDimIso_inner]
  simp only [beamformerMSE_def, Fin.sum_univ_one, hnorm, hi₁, hi₂]

end BeamformerReduction

end Papers.arxiv_2109_05342
