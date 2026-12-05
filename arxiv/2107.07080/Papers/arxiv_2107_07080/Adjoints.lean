module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Leng, Xiaochuan Tian, Leszek Demkowicz,
   Hector Gomez, John T. Foster, "A Petrov-Galerkin method for nonlocal convection-dominated
   diffusion problems", arXiv:2107.07080v1, https://arxiv.org/abs/2107.07080v1, DOI:
   https://doi.org/10.1016/j.jcp.2021.110919. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07080.Operators

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Nonlocal Product-Space Representations and $L^2(\Omega)$ Adjoint Identities

This module establishes the product-measure Fubini representations and $L^2(\Omega)$
integration-by-parts identities for the nonlocal convection, divergence, and diffusion operators
on `NonlocalPDE.NonlocalEnergySpace`:

1. **Product-weight integrability and representations**: `integrable_convWeight_mul` and the
   product-space identities `nlConvectInner_eq_prod`, `nlDivProdInner_eq_prod`, and
   `nlDivergence_inner_sq_eq_prod` on $\widetilde{\Omega}_\delta \times \widetilde{\Omega}_\delta$.
2. **Nonlocal gradient-divergence skew-adjointness**:
   `nlConvectInner_eq_neg_nlDivProd`, proving
   $(\mathbf{b} \cdot \mathcal{G}_\delta u, v)_{L^2(\Omega)} =
   -(u, \mathcal{D}_\delta(\mathbf{b} v))_{L^2(\Omega)}$ via coordinate swap on the product measure.
3. **Nonlocal diffusion energy representation and self-adjointness**:
   `nonlocalEnergyForm_eq_neg_nlDiffusion`, proving
   $\mathcal{E}_{\delta, \gamma}(u, v) = (-\mathcal{L}_\delta u, v)_{L^2(\Omega)}$, and its
   consequence `nlDiffusion_selfAdjoint`.

## Main declarations

* `Papers.arxiv_2107_07080.integrable_convWeight_mul`.
* `Papers.arxiv_2107_07080.nlConvectInner_eq_prod`,
  `Papers.arxiv_2107_07080.nlDivProdInner_eq_prod`,
  `Papers.arxiv_2107_07080.nlDivergence_inner_sq_eq_prod`.
* `Papers.arxiv_2107_07080.nlConvectInner_eq_neg_nlDivProd`.
* `Papers.arxiv_2107_07080.nonlocalEnergyForm_eq_neg_nlDiffusion`,
  `Papers.arxiv_2107_07080.nlDiffusion_selfAdjoint`.

## Source correspondence

* `main.tex` (`arXiv:2107.07080v1`, Section 3.1, lines 280–369):
  - Equation (21): `nlConvectInner_eq_prod`, `nlDivProdInner_eq_prod`,
    `nlConvectInner_eq_neg_nlDivProd`.
  - Equation (26): `nlDivergence_inner_sq_eq_prod`.
  - Equation (22): `nonlocalEnergyForm_eq_neg_nlDiffusion`,
    `nlDiffusion_selfAdjoint`.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_07080

open _root_.MeasureTheory Set NonlocalPDE ContinuousLinearMap Module
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Product-Measure Integrability and Pairing Representations -/

section ProductRepresentations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Integrability of any product of a bounded measurable weight `W` with two `NonlocalEnergySpace`
traces on `extendedDomain Ω δ`. -/
lemma integrable_convWeight_mul {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    {γ_diff : ℝ → ℝ} (hγd : IsNonlocalDiffKernel E γ_diff) {b : E → E} {W : E × E → ℝ}
    (hW_meas : AEStronglyMeasurable W
      ((volume.restrict (extendedDomain Ω δ)).prod (volume.restrict (extendedDomain Ω δ))))
    (hW_bdd : ∀ᵐ z ∂((volume.restrict (extendedDomain Ω δ)).prod
      (volume.restrict (extendedDomain Ω δ))),
      |W z| ≤ (1 / η) * (1 / δ ^ (Module.finrank ℝ E + 1)) * γ_diff 0 * essSupBound b)
    (u v : NonlocalEnergySpace E Ω δ γ_diff) (sel₁ sel₂ : E × E → E)
    (hsel₁ : sel₁ = Prod.fst ∨ sel₁ = Prod.snd) (hsel₂ : sel₂ = Prod.fst ∨ sel₂ = Prod.snd) :
    Integrable (fun z : E × E ↦ W z * Ω.indicator u.toLp (sel₁ z) * Ω.indicator v.toLp (sel₂ z))
      ((volume.restrict (extendedDomain Ω δ)).prod (volume.restrict (extendedDomain Ω δ))) := by
  let μ_ext : Measure E := volume.restrict (extendedDomain Ω δ)
  let ν : Measure (E × E) := μ_ext.prod μ_ext
  have _ : IsFiniteMeasure μ_ext :=
    isFiniteMeasure_restrict.mpr (isBounded_extendedDomain hΩ_bdd δ).measure_lt_top.ne
  have hmeas_sel : ∀ (w : NonlocalEnergySpace E Ω δ γ_diff) (s : E × E → E),
      s = Prod.fst ∨ s = Prod.snd →
      AEStronglyMeasurable (fun z : E × E ↦ Ω.indicator w.toLp (s z)) ν ∧
      Integrable (fun z : E × E ↦ (Ω.indicator w.toLp (s z)) ^ 2) ν := fun w s hs ↦ by
    rcases hs with rfl | rfl
    · exact ⟨(indicator_aestronglyMeasurable hΩ_meas w).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst,
        (integrable_indicator_sq_toLp hΩ_meas w).comp_fst μ_ext⟩
    · exact ⟨(indicator_aestronglyMeasurable hΩ_meas w).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd,
        (integrable_indicator_sq_toLp hΩ_meas w).comp_snd μ_ext⟩
  obtain ⟨hm1, hi1⟩ := hmeas_sel u sel₁ hsel₁
  obtain ⟨hm2, hi2⟩ := hmeas_sel v sel₂ hsel₂
  let C_W : ℝ := (1 / η) * (1 / δ ^ (Module.finrank ℝ E + 1)) * γ_diff 0 * essSupBound b
  have hC_nn : 0 ≤ C_W := mul_nonneg (mul_nonneg (mul_nonneg (one_div_nonneg.mpr hη.le)
    (one_div_nonneg.mpr (pow_nonneg hδ.le _))) (hγd.nonneg 0)) (essSupBound_nonneg b)
  refine Integrable.mono' ((hi1.add hi2).const_mul C_W) ((hW_meas.mul hm1).mul hm2) ?_
  filter_upwards [hW_bdd] with z hWz
  have halg : |Ω.indicator u.toLp (sel₁ z)| * |Ω.indicator v.toLp (sel₂ z)| ≤
      (Ω.indicator u.toLp (sel₁ z)) ^ 2 + (Ω.indicator v.toLp (sel₂ z)) ^ 2 := by
    nlinarith [sq_nonneg (|Ω.indicator u.toLp (sel₁ z)| - |Ω.indicator v.toLp (sel₂ z)|),
      sq_abs (Ω.indicator u.toLp (sel₁ z)), sq_abs (Ω.indicator v.toLp (sel₂ z))]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc]
  exact mul_le_mul hWz halg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hC_nn

/-- Product-space identity for $(\mathbf{b} \cdot \mathcal{G}_\delta u, v)_{L^2(\Omega)}$. -/
theorem nlConvectInner_eq_prod {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    {γ_conv γ_diff : ℝ → ℝ} (hγd : IsNonlocalDiffKernel E γ_diff)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r) {H : E → Set E}
    (hH : IsInfluenceRegion δ H) {b : E → E} (hb : MemLp b ⊤ volume)
    (u v : NonlocalEnergySpace E Ω δ γ_diff) :
    (∫ x in Ω, nlConvectField γ_conv δ H b u.toLp x * v.toLp x) =
      ∫ z : E × E, convWeightL γ_conv δ H b z * Ω.indicator u.toLp z.2 * Ω.indicator v.toLp z.1 -
        convWeightL γ_conv δ H b z * Ω.indicator u.toLp z.1 * Ω.indicator v.toLp z.1
        ∂((volume.restrict (extendedDomain Ω δ)).prod (volume.restrict (extendedDomain Ω δ))) := by
  obtain ⟨hH_sub, hH_meas, _, _⟩ := isInfluenceRegion_iff.mp hH
  let μ_ext : Measure E := volume.restrict (extendedDomain Ω δ)
  let u₀ := Ω.indicator u.toLp
  let v₀ := Ω.indicator v.toLp
  obtain ⟨hW1_m, _, hW_bdd⟩ := convWeights_meas_and_bdd (Ω := Ω) hδ hη hγd hrel hH hb
  have hA₁_int := integrable_convWeight_mul hΩ_meas hΩ_bdd hδ hη hγd hW1_m
    (hW_bdd.mono fun _ h ↦ h.1) u v Prod.snd Prod.fst (Or.inr rfl) (Or.inl rfl)
  have hA₂_int := integrable_convWeight_mul hΩ_meas hΩ_bdd hδ hη hγd hW1_m
    (hW_bdd.mono fun _ h ↦ h.1) u v Prod.fst Prod.fst (Or.inl rfl) (Or.inl rfl)
  have hΦ_int : Integrable (fun z : E × E ↦ convWeightL γ_conv δ H b z * u₀ z.2 * v₀ z.1 -
      convWeightL γ_conv δ H b z * u₀ z.1 * v₀ z.1)
      (μ_ext.prod μ_ext) := hA₁_int.sub hA₂_int
  rw [integral_prod _ hΦ_int, integral_ext_omega_eq hΩ_meas hΦ_int.integral_prod_left fun x hx ↦ by
    have heq : (fun y ↦ convWeightL γ_conv δ H b (x, y) * u₀ y * v₀ x -
        convWeightL γ_conv δ H b (x, y) * u₀ x * v₀ x) = fun _ ↦ 0 := by
      ext y; simp [u₀, v₀, Set.indicator_of_notMem hx]
    rw [heq, integral_zero]]
  refine setIntegral_congr_fun hΩ_meas fun x hx ↦ ?_
  rw [nlConvectField_eq_H_integral hΩ_meas hΩ_bdd hδ hη hγd hrel hH b u hx, ← integral_mul_const]
  have hG : (fun y ↦ convWeightL γ_conv δ H b (x, y) * u₀ y * v₀ x -
        convWeightL γ_conv δ H b (x, y) * u₀ x * v₀ x) =
      (H x).indicator (fun y ↦ ⟪b x, unitVec (y - x)⟫_ℝ *
        nonlocalConvKernelScaled E γ_conv δ ‖y - x‖ * (u₀ y - u₀ x) * v.toLp x) := by
    ext y
    by_cases hy : y ∈ H x
    · simp only [convWeightL_def, Set.indicator_of_mem hy, v₀, Set.indicator_of_mem hx]; ring
    · simp [convWeightL_def, Set.indicator_of_notMem hy]
  have hHx_null : NullMeasurableSet (H x) μ_ext :=
    (hH_meas x).mono_ac Measure.restrict_le_self.absolutelyContinuous
  change _ = ∫ y, _ ∂μ_ext
  rw [hG, integral_indicator₀ hHx_null, Measure.restrict_restrict₀ hHx_null,
    Set.inter_eq_left.mpr ((hH_sub x).trans (ball_subset_extendedDomain hx))]

/-- Product-space identity for $(u, \mathcal{D}_\delta(\mathbf{b} v))_{L^2(\Omega)}$. -/
theorem nlDivProdInner_eq_prod {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    {γ_conv γ_diff : ℝ → ℝ} (hγd : IsNonlocalDiffKernel E γ_diff)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r) {H : E → Set E}
    (hH : IsInfluenceRegion δ H) {b : E → E} (hb : MemLp b ⊤ volume)
    (u v : NonlocalEnergySpace E Ω δ γ_diff) :
    (∫ x in Ω, u.toLp x * nlDivProd γ_conv δ H b v.toLp x) =
      ∫ z : E × E, convWeightL γ_conv δ H b z * Ω.indicator u.toLp z.1 * Ω.indicator v.toLp z.1 +
        convWeightR γ_conv δ H b z * Ω.indicator u.toLp z.1 * Ω.indicator v.toLp z.2
        ∂((volume.restrict (extendedDomain Ω δ)).prod (volume.restrict (extendedDomain Ω δ))) := by
  obtain ⟨hH_sub, _, _, _⟩ := isInfluenceRegion_iff.mp hH
  let μ_ext : Measure E := volume.restrict (extendedDomain Ω δ)
  let u₀ := Ω.indicator u.toLp
  let v₀ := Ω.indicator v.toLp
  obtain ⟨hW1_m, hW2_m, hW_bdd⟩ := convWeights_meas_and_bdd (Ω := Ω) hδ hη hγd hrel hH hb
  have hA₂_int := integrable_convWeight_mul hΩ_meas hΩ_bdd hδ hη hγd hW1_m
    (hW_bdd.mono fun _ h ↦ h.1) u v Prod.fst Prod.fst (Or.inl rfl) (Or.inl rfl)
  have hB₂_int := integrable_convWeight_mul hΩ_meas hΩ_bdd hδ hη hγd hW2_m
    (hW_bdd.mono fun _ h ↦ h.2) u v Prod.fst Prod.snd (Or.inl rfl) (Or.inr rfl)
  have hΨ_int : Integrable (fun z : E × E ↦ convWeightL γ_conv δ H b z * u₀ z.1 * v₀ z.1 +
      convWeightR γ_conv δ H b z * u₀ z.1 * v₀ z.2) (μ_ext.prod μ_ext) := hA₂_int.add hB₂_int
  rw [integral_prod _ hΨ_int, integral_ext_omega_eq hΩ_meas hΨ_int.integral_prod_left fun x hx ↦ by
    have heq : (fun y ↦ convWeightL γ_conv δ H b (x, y) * u₀ x * v₀ x +
        convWeightR γ_conv δ H b (x, y) * u₀ x * v₀ y) = fun _ ↦ 0 := by
      ext y; simp [u₀, v₀, Set.indicator_of_notMem hx]
    rw [heq, integral_zero]]
  refine setIntegral_congr_fun hΩ_meas fun x hx ↦ ?_
  rw [nlDivProd_indicator_eq hΩ_meas hH_sub b v hx, nlDivProd_apply, nlDivergence_def]
  let g : E → ℝ := fun y ↦ ⟪(H x).indicator (fun _ ↦ v₀ x • b x) y +
      (H y).indicator (fun _ ↦ v₀ y • b y) x, unitVec (y - x)⟫_ℝ *
    nonlocalConvKernelScaled E γ_conv δ ‖y - x‖
  have hsupport : ∀ y, y ∉ extendedDomain Ω δ → g y = 0 := fun y hy ↦ by
    have hyb : y ∉ Metric.ball x δ := fun h ↦ hy (ball_subset_extendedDomain hx h)
    have hy1 : y ∉ H x := fun h ↦ hyb (hH_sub x h)
    have hy2 : x ∉ H y := fun h ↦
      hyb (by simpa [Metric.mem_ball, dist_comm] using hH_sub y h)
    simp [g, Set.indicator_of_notMem hy1, Set.indicator_of_notMem hy2]
  have hΨ_eq : (fun y ↦ convWeightL γ_conv δ H b (x, y) * u₀ x * v₀ x +
      convWeightR γ_conv δ H b (x, y) * u₀ x * v₀ y) = fun y ↦ u.toLp x * g y := by
    ext y; dsimp only [g]
    rw [convWeightL_def, convWeightR_def, show u₀ x = u.toLp x from Set.indicator_of_mem hx _]
    by_cases h1 : y ∈ H x <;> by_cases h2 : x ∈ H y <;>
      simp only [Set.indicator_of_mem, Set.indicator_of_notMem, h1, h2, not_false_eq_true,
        inner_add_left, real_inner_smul_left, inner_zero_left, add_zero, zero_add] <;> ring
  rw [hΨ_eq, integral_const_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupport]

/-- Product-space identity for $\int_\Omega v(x)^2 \mathcal{D}_\delta(\mathbf{b})(x) \, dx$. -/
theorem nlDivergence_inner_sq_eq_prod {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    {γ_conv γ_diff : ℝ → ℝ} (hγd : IsNonlocalDiffKernel E γ_diff)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r) {H : E → Set E}
    (hH : IsInfluenceRegion δ H) {b : E → E} (hb : MemLp b ⊤ volume)
    (v : NonlocalEnergySpace E Ω δ γ_diff) :
    (∫ x in Ω, (v.toLp x) ^ 2 * nlDivergence γ_conv δ H b x) =
      ∫ z : E × E, (Ω.indicator v.toLp z.1) ^ 2 *
        (convWeightL γ_conv δ H b z + convWeightR γ_conv δ H b z)
        ∂((volume.restrict (extendedDomain Ω δ)).prod (volume.restrict (extendedDomain Ω δ))) := by
  obtain ⟨hH_sub, _, _, _⟩ := isInfluenceRegion_iff.mp hH
  let μ_ext : Measure E := volume.restrict (extendedDomain Ω δ)
  let ν : Measure (E × E) := μ_ext.prod μ_ext
  let v₀ := Ω.indicator v.toLp
  obtain ⟨hW1_m, hW2_m, hW_bdd⟩ := convWeights_meas_and_bdd (Ω := Ω) hδ hη hγd hrel hH hb
  have hI1 := integrable_convWeight_mul hΩ_meas hΩ_bdd hδ hη hγd hW1_m
    (hW_bdd.mono fun _ h ↦ h.1) v v Prod.fst Prod.fst (Or.inl rfl) (Or.inl rfl)
  have hI2 := integrable_convWeight_mul hΩ_meas hΩ_bdd hδ hη hγd hW2_m
    (hW_bdd.mono fun _ h ↦ h.2) v v Prod.fst Prod.fst (Or.inl rfl) (Or.inl rfl)
  have hInt : Integrable (fun z : E × E ↦ (v₀ z.1) ^ 2 *
      (convWeightL γ_conv δ H b z + convWeightR γ_conv δ H b z)) ν :=
    (hI1.add hI2).congr (Filter.Eventually.of_forall fun z ↦ by simp only [Pi.add_apply, v₀]; ring)
  rw [integral_prod _ hInt, integral_ext_omega_eq hΩ_meas hInt.integral_prod_left fun x hx ↦ by
    have heq : (fun y ↦ (v₀ x) ^ 2 * (convWeightL γ_conv δ H b (x, y) +
        convWeightR γ_conv δ H b (x, y))) = fun _ ↦ 0 := by
      ext y; simp [v₀, Set.indicator_of_notMem hx]
    rw [heq, integral_zero]]
  refine setIntegral_congr_fun hΩ_meas fun x hx ↦ ?_
  rw [nlDivergence_def]
  let g : E → ℝ := fun y ↦ ⟪(H x).indicator (fun _ ↦ b x) y +
      (H y).indicator (fun _ ↦ b y) x, unitVec (y - x)⟫_ℝ *
    nonlocalConvKernelScaled E γ_conv δ ‖y - x‖
  have hsupport : ∀ y, y ∉ extendedDomain Ω δ → g y = 0 := fun y hy ↦ by
    have hyb : y ∉ Metric.ball x δ := fun h ↦ hy (ball_subset_extendedDomain hx h)
    have hy1 : y ∉ H x := fun h ↦ hyb (hH_sub x h)
    have hy2 : x ∉ H y := fun h ↦
      hyb (by simpa [Metric.mem_ball, dist_comm] using hH_sub y h)
    simp [g, Set.indicator_of_notMem hy1, Set.indicator_of_notMem hy2]
  have hcongr : (fun y ↦ (v₀ x) ^ 2 * (convWeightL γ_conv δ H b (x, y) +
      convWeightR γ_conv δ H b (x, y))) = fun y ↦ (v.toLp x) ^ 2 * g y := by
    ext y; dsimp only [g, v₀]; rw [Set.indicator_of_mem hx, convWeightL_def, convWeightR_def]
    by_cases h1 : y ∈ H x <;> by_cases h2 : x ∈ H y <;>
      simp only [Set.indicator_of_mem, Set.indicator_of_notMem, h1, h2, not_false_eq_true,
        inner_add_left, inner_zero_left, add_zero, zero_add] <;> ring
  rw [hcongr, integral_const_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupport]

end ProductRepresentations

/-! ### 2. Skew-Adjointness and Self-Adjointness Identities -/

section AdjointsAndSelfAdjoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Skew-adjointness pairing $(\mathbf{b} \cdot \mathcal{G}_\delta u, v)_{L^2(\Omega)} =
-(u, \mathcal{D}_\delta(\mathbf{b} v))_{L^2(\Omega)}$ for all $u, v \in S_\delta(\Omega)$. -/
theorem nlConvectInner_eq_neg_nlDivProd {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    {γ_conv γ_diff : ℝ → ℝ} (hγd : IsNonlocalDiffKernel E γ_diff)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r) {H : E → Set E}
    (hH : IsInfluenceRegion δ H) {b : E → E} (hb : MemLp b ⊤ volume)
    (u v : NonlocalEnergySpace E Ω δ γ_diff) :
    (∫ x in Ω, nlConvectField γ_conv δ H b u.toLp x * v.toLp x) =
      -(∫ x in Ω, u.toLp x * nlDivProd γ_conv δ H b v.toLp x) := by
  let ν := (volume.restrict (extendedDomain Ω δ)).prod (volume.restrict (extendedDomain Ω δ))
  obtain ⟨hW1_m, hW2_m, hW_bdd⟩ := convWeights_meas_and_bdd (Ω := Ω) hδ hη hγd hrel hH hb
  have hA₁_int := integrable_convWeight_mul hΩ_meas hΩ_bdd hδ hη hγd hW1_m
    (hW_bdd.mono fun _ h ↦ h.1) u v Prod.snd Prod.fst (Or.inr rfl) (Or.inl rfl)
  have hA₂_int := integrable_convWeight_mul hΩ_meas hΩ_bdd hδ hη hγd hW1_m
    (hW_bdd.mono fun _ h ↦ h.1) u v Prod.fst Prod.fst (Or.inl rfl) (Or.inl rfl)
  have hB₂_int := integrable_convWeight_mul hΩ_meas hΩ_bdd hδ hη hγd hW2_m
    (hW_bdd.mono fun _ h ↦ h.2) u v Prod.fst Prod.snd (Or.inl rfl) (Or.inr rfl)
  have hswap : (∫ z : E × E, convWeightL γ_conv δ H b z * Ω.indicator u.toLp z.2 *
        Ω.indicator v.toLp z.1 ∂ν) =
      -(∫ z : E × E, convWeightR γ_conv δ H b z * Ω.indicator u.toLp z.1 *
        Ω.indicator v.toLp z.2 ∂ν) := by
    rw [← integral_prod_swap (fun z : E × E ↦ convWeightL γ_conv δ H b z *
      Ω.indicator u.toLp z.2 * Ω.indicator v.toLp z.1), ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only; rw [Prod.fst_swap, Prod.snd_swap, (convWeight_swap γ_conv δ H b z).1]; ring
  rw [nlConvectInner_eq_prod hΩ_meas hΩ_bdd hδ hη hγd hrel hH hb u v,
    nlDivProdInner_eq_prod hΩ_meas hΩ_bdd hδ hη hγd hrel hH hb u v,
    integral_sub hA₁_int hA₂_int, integral_add hA₂_int hB₂_int, hswap]
  ring

/-- Energy form representation $\mathcal{E}_{\delta, \gamma}(u, v) =
(-\mathcal{L}_\delta u, v)_{L^2(\Omega)}$ for all $u, v \in S_\delta(\Omega)$. -/
theorem nonlocalEnergyForm_eq_neg_nlDiffusion [Nontrivial E] {Ω : Set E}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) {δ : ℝ} (hδ : 0 < δ)
    {γ_diff : ℝ → ℝ} (hγd : IsNonlocalDiffKernel E γ_diff)
    (u v : NonlocalEnergySpace E Ω δ γ_diff) :
    nonlocalEnergyForm u v = -(∫ x in Ω, nlDiffusion γ_diff δ u.toLp x * v.toLp x) := by
  let μ_ext : Measure E := volume.restrict (extendedDomain Ω δ)
  let ν : Measure (E × E) := μ_ext.prod μ_ext
  let u₀ := Ω.indicator u.toLp
  let v₀ := Ω.indicator v.toLp
  let Kd : E × E → ℝ := fun z ↦ nonlocalDiffKernelScaled E γ_diff δ ‖z.2 - z.1‖
  have _ : IsFiniteMeasure μ_ext :=
    isFiniteMeasure_restrict.mpr (isBounded_extendedDomain hΩ_bdd δ).measure_lt_top.ne
  have hKd_meas : Measurable Kd := hγd.measurable_comp_norm_sub hδ
  have hu_m := indicator_aestronglyMeasurable hΩ_meas u
  have hv_m := indicator_aestronglyMeasurable hΩ_meas v
  have hu1 := (integrable_indicator_sq_toLp hΩ_meas u).comp_fst μ_ext
  have hu2 := (integrable_indicator_sq_toLp hΩ_meas u).comp_snd μ_ext
  let C_d : ℝ := (1 / δ ^ (Module.finrank ℝ E + 2)) * γ_diff 0
  have hC_nn : 0 ≤ C_d := mul_nonneg (one_div_nonneg.mpr (pow_nonneg hδ.le _)) (hγd.nonneg 0)
  have hint_side : ∀ (sel : E × E → E)
      (hsel : AEStronglyMeasurable (fun z : E × E ↦ v₀ (sel z)) ν)
      (hv_sq : Integrable (fun z : E × E ↦ (v₀ (sel z)) ^ 2) ν),
      Integrable (fun z : E × E ↦ Kd z * (u₀ z.2 - u₀ z.1) * v₀ (sel z)) ν :=
    fun sel hsel hv_sq ↦ by
      refine Integrable.mono' (((hu2.add hu1).add hv_sq).const_mul C_d)
        ((hKd_meas.aestronglyMeasurable.mul
          ((hu_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).sub
            (hu_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst))).mul hsel)
        (Filter.Eventually.of_forall fun z ↦ ?_)
      have hsub := abs_sub (u₀ z.2) (u₀ z.1)
      have halg : |u₀ z.2 - u₀ z.1| * |v₀ (sel z)| ≤
          (u₀ z.2) ^ 2 + (u₀ z.1) ^ 2 + (v₀ (sel z)) ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right hsub (abs_nonneg (v₀ (sel z))),
          sq_nonneg (|u₀ z.2| - |v₀ (sel z)|), sq_nonneg (|u₀ z.1| - |v₀ (sel z)|),
          sq_abs (u₀ z.2), sq_abs (u₀ z.1), sq_abs (v₀ (sel z))]
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (nonlocalDiffKernelScaled_nonneg E hγd.nonneg δ _), mul_assoc]
      exact mul_le_mul (nonlocalDiffKernelScaled_le_const hγd hδ (norm_nonneg _)) halg
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hC_nn
  have hint_1 := hint_side Prod.fst
    (hv_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
    ((integrable_indicator_sq_toLp hΩ_meas v).comp_fst μ_ext)
  have hint_2 := hint_side Prod.snd
    (hv_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    ((integrable_indicator_sq_toLp hΩ_meas v).comp_snd μ_ext)
  have hae_form : (fun z : E × E ↦ nonlocalDiffKernelScaled E γ_diff δ ‖z.2 - z.1‖ *
        (u.toLp z.2 - u.toLp z.1) * (v.toLp z.2 - v.toLp z.1)) =ᵐ[ν]
      fun z : E × E ↦ Kd z * (u₀ z.2 - u₀ z.1) * v₀ z.2 - Kd z * (u₀ z.2 - u₀ z.1) * v₀ z.1 := by
    have hu_ae := indicator_ae_eq_toLp hΩ_meas u
    have hv_ae := indicator_ae_eq_toLp hΩ_meas v
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu_ae,
      Measure.quasiMeasurePreserving_snd.ae hu_ae,
      Measure.quasiMeasurePreserving_fst.ae hv_ae,
      Measure.quasiMeasurePreserving_snd.ae hv_ae] with z hu1' hu2' hv1' hv2'
    dsimp only [Kd, u₀, v₀]; rw [← hu1', ← hu2', ← hv1', ← hv2']; ring
  have hswap : (∫ z : E × E, Kd z * (u₀ z.2 - u₀ z.1) * v₀ z.2 ∂ν) =
      -(∫ z : E × E, Kd z * (u₀ z.2 - u₀ z.1) * v₀ z.1 ∂ν) := by
    rw [← integral_prod_swap (fun z : E × E ↦ Kd z * (u₀ z.2 - u₀ z.1) * v₀ z.2), ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [Kd]; rw [Prod.fst_swap, Prod.snd_swap, norm_sub_rev]; ring
  rw [nonlocalEnergyForm_def, integral_congr_ae hae_form, integral_sub hint_2 hint_1, hswap,
    show -(∫ z : E × E, Kd z * (u₀ z.2 - u₀ z.1) * v₀ z.1 ∂ν) -
      ∫ z : E × E, Kd z * (u₀ z.2 - u₀ z.1) * v₀ z.1 ∂ν =
      -2 * ∫ z : E × E, Kd z * (u₀ z.2 - u₀ z.1) * v₀ z.1 ∂ν by ring,
    integral_prod _ hint_1, integral_ext_omega_eq hΩ_meas hint_1.integral_prod_left
      fun x hx ↦ by
        have heq : (fun y ↦ Kd (x, y) * (u₀ y - u₀ x) * v₀ x) = fun _ ↦ 0 := by
          ext y; simp [v₀, Set.indicator_of_notMem hx]
        rw [heq, integral_zero],
    show -2 * ∫ x in Ω, ∫ y, Kd (x, y) * (u₀ y - u₀ x) * v₀ x ∂μ_ext =
      -(∫ x in Ω, 2 * ∫ y, Kd (x, y) * (u₀ y - u₀ x) * v₀ x ∂μ_ext) by
        rw [integral_const_mul]; ring]
  congr 1; refine setIntegral_congr_fun hΩ_meas fun x hx ↦ ?_
  rw [nlDiffusion_indicator_eq hΩ_meas u hx, nlDiffusion_def]
  have hmul : (∫ y, Kd (x, y) * (u₀ y - u₀ x) * v₀ x ∂μ_ext) =
      (∫ y, Kd (x, y) * (u₀ y - u₀ x) ∂μ_ext) * v.toLp x := by
    dsimp only [v₀]; rw [Set.indicator_of_mem hx, ← integral_mul_const]
  rw [hmul, ← mul_assoc]; congr 2
  have hnot_sphere : ∀ᵐ y ∂volume, y ∉ Metric.sphere x δ := by
    rw [ae_iff]
    have heq : {y : E | ¬ y ∉ Metric.sphere x δ} = Metric.sphere x δ := by ext y; simp
    rw [heq]; exact Measure.addHaar_sphere volume x δ
  have hcongr_ind : (fun y ↦ Kd (x, y) * (u₀ y - u₀ x)) =ᵐ[μ_ext]
      (Metric.ball x δ).indicator (fun y ↦ Kd (x, y) * (u₀ y - u₀ x)) := by
    filter_upwards [ae_mono Measure.restrict_le_self hnot_sphere] with y hy_not
    by_cases hyb : y ∈ Metric.ball x δ
    · rw [Set.indicator_of_mem hyb]
    · have hle : δ ≤ ‖y - x‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hyb
      have hne : ‖y - x‖ ≠ δ := fun h ↦
        hy_not (by simpa [Metric.mem_sphere, dist_eq_norm] using h)
      rw [Set.indicator_of_notMem hyb, show Kd (x, y) = 0 from
        nonlocalDiffKernelScaled_apply_of_gt E γ_diff (lt_of_le_of_ne hle hne.symm), zero_mul]
  rw [integral_congr_ae hcongr_ind, setIntegral_indicator Metric.isOpen_ball.measurableSet,
    Set.inter_eq_right.mpr (ball_subset_extendedDomain hx)]

/-- Self-adjointness of the nonlocal diffusion operator:
$(\mathcal{L}_\delta u, v)_{L^2(\Omega)} = (u, \mathcal{L}_\delta v)_{L^2(\Omega)}$ for all
$u, v \in S_\delta(\Omega)$. -/
theorem nlDiffusion_selfAdjoint [Nontrivial E] {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {δ : ℝ} (hδ : 0 < δ) {γ_diff : ℝ → ℝ}
    (hγd : IsNonlocalDiffKernel E γ_diff) (u v : NonlocalEnergySpace E Ω δ γ_diff) :
    (∫ x in Ω, nlDiffusion γ_diff δ u.toLp x * v.toLp x) =
      ∫ x in Ω, u.toLp x * nlDiffusion γ_diff δ v.toLp x := by
  have h1 := nonlocalEnergyForm_eq_neg_nlDiffusion hΩ_meas hΩ_bdd hδ hγd u v
  have h2 := nonlocalEnergyForm_eq_neg_nlDiffusion hΩ_meas hΩ_bdd hδ hγd v u
  rw [nonlocalEnergyForm_comm] at h1
  have h3 : ∫ x in Ω, nlDiffusion γ_diff δ v.toLp x * u.toLp x =
      ∫ x in Ω, u.toLp x * nlDiffusion γ_diff δ v.toLp x :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  linarith

end AdjointsAndSelfAdjoint

end Papers.arxiv_2107_07080

end
