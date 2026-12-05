module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Kohl, Eduardo Corona, Vani Cheruvu,
   Shravan Veerapaneni, "Fast and accurate solvers for simulating Janus particle suspensions in
   Stokes flow", arXiv:2104.14068 (v1), https://arxiv.org/abs/2104.14068. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14068.NormalJumps
public import Papers.arxiv_2104_14068.SpectralTheorems

/-!
# General-Sphere and Multi-Particle Boundary Jump Relations & Dirichlet BIE

Extends the unit-sphere layer jump theorems (`SurfaceJumps`, `NormalJumps`) and Appendix C
scaling (`SphericalBessel`) to arbitrary centers/radii, complex layer potentials, and disjoint
multi-particle suspensions `Γ = ⋃ i, S(c i, r i)` (`arXiv:2104.14068v1`).

## Main declarations

* `sphereSLC_scaling`, `sphereDLC_scaling`, `sphereSL'C_scaling`, `sphereDL'C_scaling`,
  `sphereSLC_paperHarmonic_outer`, `sphereDLC_paperHarmonic_outer`: complex Appendix C
  scaling laws (`lemma:scaling`).
* `sphereSL_eq_unitSL`, `sphereDL_eq_unitDL`, `sphereSL'_eq_unitSL'`, `sphereDL'_eq_unitDL'`,
  `sphereSL_translate`, `sphereDL_translate`, `sphereSL'_translate`, `sphereDL'_translate`:
  exact translation and scaling reductions of general-sphere layer operators.
* `tendsto_sphereSL_of_notMem`, `tendsto_sphereDL_of_notMem`, `tendsto_sphereSL'_of_notMem`,
  `tendsto_sphereDL'_of_notMem`: off-surface continuity of layer potentials and normal derivatives.
* `tendsto_particlesSL_nhds`, `tendsto_particlesDL_nhdsGT`, `tendsto_particlesDL_nhdsLT`,
  `tendsto_particlesSL'_nhdsGT`, `tendsto_particlesSL'_nhdsLT`, `tendsto_particlesDL'_nhds_eq`:
  multi-particle layer jump relations across `Γ_k`.
* `particlesHadDL'`: Hadamard finite-part / normal-derivative trace of `particlesDL` across `Γ_k`.
* `IsDirichletBIE`, `isDirichletBIE_solves_exterior_problem`,
  `tendsto_fderiv_particlesSL_add_DL_nhdsGT`, `tendsto_fderiv_particlesSL_add_DL_nhdsLT`:
  exterior Dirichlet BIE (`eq:DirichletBd`) and normal-derivative traces
  (`Discretization.tex:78-84`).

## Source correspondence

* `background.tex:121-132` (``), `Discretization.tex:78-84`,
  `Appendix.tex:128-147` (``).
-/

public section

noncomputable section

namespace Papers.arxiv_2104_14068

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti
open scoped ContDiff Real RealInnerProductSpace Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### Complex Appendix C Scaling Laws (`lemma:scaling`) -/

section ComplexScaling

private lemma particleNormal_zero_smul_bj {r : ℝ} (hr : r ≠ 0) (z : ℝ³) :
    particleNormal 0 r (r • z) = z := by
  rw [particleNormal_def, sub_zero, smul_smul, inv_mul_cancel₀ hr, one_smul]

private lemma particleNormal_zero_one_bj (z : ℝ³) : particleNormal 0 1 z = z := by
  rw [particleNormal_def, sub_zero, inv_one, one_smul]

private lemma exp_norm_sub_smul_bj (lam : ℝ) {r : ℝ} (hr : 0 < r) (x z : ℝ³) :
    x - r • z = r • (r⁻¹ • x - z) ∧ ‖x - r • z‖ = r * ‖r⁻¹ • x - z‖ ∧
      Real.exp (-lam * (r * ‖r⁻¹ • x - z‖)) = Real.exp (-(lam * r) * ‖r⁻¹ • x - z‖) := by
  have hsub : x - r • z = r • (r⁻¹ • x - z) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  exact ⟨hsub, by rw [hsub, norm_smul, Real.norm_of_nonneg hr.le], by congr 1; ring⟩

private lemma sphereIntegral_zero_scale_C (r : ℝ) (c : ℂ) (f g : ℝ³ → ℂ)
    (hfg : ∀ z : S², f (r • (z : ℝ³)) = c * g (z : ℝ³)) :
    sphereIntegral 0 r f = ((r ^ 2 : ℝ) : ℂ) * c * sphereIntegral 0 1 g := by
  rw [sphereIntegral_def, sphereIntegral_def]
  simp only [zero_add, one_smul, one_pow, Complex.real_smul]
  have heq : (∫ z : S², f (r • (z : ℝ³)) ∂(volume : Measure ℝ³).toSphere) =
      c * ∫ z : S², g (z : ℝ³) ∂(volume : Measure ℝ³).toSphere := by
    rw [← integral_const_mul]; congr 1; ext z; exact hfg z
  rw [heq]; ring

/-- Complex single-layer potential scaling law (`lemma:scaling`, item 1). -/
theorem sphereSLC_scaling (lam : ℝ) {r : ℝ} (hr : 0 < r) (σ : ℝ³ → ℂ) (x : ℝ³) :
    sphereSLC lam 0 r σ x =
      (r : ℂ) * unitSLC (lam * r) (fun z ↦ σ (r • z)) (r⁻¹ • x) := by
  rw [sphereSLC_def, unitSLC_def, sphereSLC_def]
  have hsc := sphereIntegral_zero_scale_C r ((r⁻¹ : ℝ) : ℂ)
    (fun y ↦ (screenedGreen lam x y : ℂ) * σ y)
    (fun z ↦ (screenedGreen (lam * r) (r⁻¹ • x) z : ℂ) * σ (r • z)) fun z ↦ by
      obtain ⟨_, hnorm, hexp⟩ := exp_norm_sub_smul_bj lam hr x (z : ℝ³)
      have hG : screenedGreen lam x (r • (z : ℝ³)) =
          r⁻¹ * screenedGreen (lam * r) (r⁻¹ • x) (z : ℝ³) := by
        rw [screenedGreen_def, screenedGreen_def, hnorm, hexp]
        by_cases hd : ‖r⁻¹ • x - (z : ℝ³)‖ = 0 <;> [simp [hd]; field_simp [hr.ne', hd]]
      rw [hG]; push_cast; ring
  rw [hsc]
  congr 1
  norm_cast
  field_simp [hr.ne']

/-- Complex double-layer potential scaling law (`lemma:scaling`, item 2). -/
theorem sphereDLC_scaling (lam : ℝ) {r : ℝ} (hr : 0 < r) (μ : ℝ³ → ℂ) (x : ℝ³) :
    sphereDLC lam 0 r μ x = unitDLC (lam * r) (fun z ↦ μ (r • z)) (r⁻¹ • x) := by
  rw [sphereDLC_def, unitDLC_def, sphereDLC_def]
  have hsc := sphereIntegral_zero_scale_C r (((r ^ 2)⁻¹ : ℝ) : ℂ)
    (fun y ↦ (screenedDLKernel lam x y (particleNormal 0 r y) : ℂ) * μ y)
    (fun z ↦ (screenedDLKernel (lam * r) (r⁻¹ • x) z (particleNormal 0 1 z) : ℂ) * μ (r • z))
    fun z ↦ by
      obtain ⟨hsub, hnorm, hexp⟩ := exp_norm_sub_smul_bj lam hr x (z : ℝ³)
      have hK : screenedDLKernel lam x (r • (z : ℝ³)) (particleNormal 0 r (r • (z : ℝ³))) =
          (r ^ 2)⁻¹ *
            screenedDLKernel (lam * r) (r⁻¹ • x) (z : ℝ³) (particleNormal 0 1 (z : ℝ³)) := by
        rw [particleNormal_zero_smul_bj hr.ne', particleNormal_zero_one_bj,
          screenedDLKernel_def, screenedDLKernel_def, hnorm, hsub, hexp, real_inner_smul_right]
        by_cases hd : ‖r⁻¹ • x - (z : ℝ³)‖ = 0 <;> [simp [hd]; field_simp [hr.ne', hd]]
      rw [hK]; push_cast; ring
  rw [hsc]
  have hid : ((r ^ 2 : ℝ) : ℂ) * (((r ^ 2)⁻¹ : ℝ) : ℂ) = 1 := by
    norm_cast; field_simp [hr.ne']
  rw [hid, one_mul]

/-- Complex normal-derivative single-layer scaling law (`lemma:scaling`, item 3). -/
theorem sphereSL'C_scaling (lam : ℝ) {r : ℝ} (hr : 0 < r) (σ : ℝ³ → ℂ) (x νx : ℝ³) :
    sphereSL'C lam 0 r σ x νx =
      unitSL'C (lam * r) (fun z ↦ σ (r • z)) (r⁻¹ • x) νx := by
  rw [sphereSL'C_def, unitSL'C_def, sphereSL'C_def]
  have hsc := sphereIntegral_zero_scale_C r (((r ^ 2)⁻¹ : ℝ) : ℂ)
    (fun y ↦ (screenedSL'Kernel lam x y νx : ℂ) * σ y)
    (fun z ↦ (screenedSL'Kernel (lam * r) (r⁻¹ • x) z νx : ℂ) * σ (r • z)) fun z ↦ by
      obtain ⟨hsub, hnorm, hexp⟩ := exp_norm_sub_smul_bj lam hr x (z : ℝ³)
      have hK : screenedSL'Kernel lam x (r • (z : ℝ³)) νx =
          (r ^ 2)⁻¹ * screenedSL'Kernel (lam * r) (r⁻¹ • x) (z : ℝ³) νx := by
        rw [screenedSL'Kernel_def, screenedSL'Kernel_def, hnorm, hsub, hexp, real_inner_smul_right]
        by_cases hd : ‖r⁻¹ • x - (z : ℝ³)‖ = 0 <;> [simp [hd]; field_simp [hr.ne', hd]]
      rw [hK]; push_cast; ring
  rw [hsc]
  have hid : ((r ^ 2 : ℝ) : ℂ) * (((r ^ 2)⁻¹ : ℝ) : ℂ) = 1 := by
    norm_cast; field_simp [hr.ne']
  rw [hid, one_mul]

/-- Complex normal-derivative double-layer scaling law (`lemma:scaling`, item 4). -/
theorem sphereDL'C_scaling (lam : ℝ) {r : ℝ} (hr : 0 < r) (μ : ℝ³ → ℂ) (x νx : ℝ³) :
    sphereDL'C lam 0 r μ x νx =
      ((r⁻¹ : ℝ) : ℂ) * unitDL'C (lam * r) (fun z ↦ μ (r • z)) (r⁻¹ • x) νx := by
  rw [sphereDL'C_def, unitDL'C_def, sphereDL'C_def]
  have hsc := sphereIntegral_zero_scale_C r (((r ^ 3)⁻¹ : ℝ) : ℂ)
    (fun y ↦ (screenedDL'Kernel lam x y νx (particleNormal 0 r y) : ℂ) * μ y)
    (fun z ↦ (screenedDL'Kernel (lam * r) (r⁻¹ • x) z νx (particleNormal 0 1 z) : ℂ) *
      μ (r • z)) fun z ↦ by
      obtain ⟨hsub, hnorm, hexp⟩ := exp_norm_sub_smul_bj lam hr x (z : ℝ³)
      have hK : screenedDL'Kernel lam x (r • (z : ℝ³)) νx
          (particleNormal 0 r (r • (z : ℝ³))) =
          (r ^ 3)⁻¹ * screenedDL'Kernel (lam * r) (r⁻¹ • x) (z : ℝ³) νx
            (particleNormal 0 1 (z : ℝ³)) := by
        rw [particleNormal_zero_smul_bj hr.ne', particleNormal_zero_one_bj,
          screenedDL'Kernel_def, screenedDL'Kernel_def, hnorm, hsub, hexp,
          real_inner_smul_right, real_inner_smul_right]
        by_cases hd : ‖r⁻¹ • x - (z : ℝ³)‖ = 0 <;> [simp [hd]; field_simp [hr.ne', hd]]
      rw [hK]; push_cast; ring
  rw [hsc]
  congr 1
  norm_cast
  field_simp [hr.ne']

/-- Scaled-sphere exterior `SL_λ` evaluation on spherical harmonics (`Appendix.tex:128-147`). -/
theorem sphereSLC_paperHarmonic_outer (n : ℕ) (m : ℤ) {lam r₀ ρ : ℝ}
    (hlam : 0 < lam) (hr₀ : 0 < r₀) (hρ : 1 < ρ) {σ : ℝ³ → ℂ}
    (hσ : ∀ y : S², σ (r₀ • (y : ℝ³)) = paperHarmonicOnSphere n m y) (u : S²) :
    sphereSLC lam 0 r₀ σ ((r₀ * ρ) • (u : ℝ³)) =
      ((2 * lam * r₀ ^ 2 * modSphBesselI n (lam * r₀) / Real.pi *
          modSphBesselK n (lam * (r₀ * ρ)) : ℝ) : ℂ) * paperHarmonicOnSphere n m u := by
  have hsc : r₀⁻¹ • ((r₀ * ρ) • (u : ℝ³)) = ρ • (u : ℝ³) := by
    rw [smul_smul, show r₀⁻¹ * (r₀ * ρ) = ρ by field_simp [hr₀.ne']]
  rw [sphereSLC_scaling lam hr₀, hsc,
    unitSLC_paperHarmonic_eq n m (mul_pos hlam hr₀).le (zero_lt_one.trans hρ).le hσ u,
    slRad_eq_outer n (mul_pos hlam hr₀) hρ]
  push_cast
  rw [show (lam * r₀) * ρ = lam * (r₀ * ρ) by ring]
  ring

/-- Scaled-sphere exterior `DL_λ` evaluation on spherical harmonics (`Appendix.tex:128-147`). -/
theorem sphereDLC_paperHarmonic_outer (n : ℕ) (m : ℤ) {lam r₀ ρ : ℝ}
    (hlam : 0 < lam) (hr₀ : 0 < r₀) (hρ : 1 < ρ) {μ : ℝ³ → ℂ}
    (hμ : ∀ y : S², μ (r₀ • (y : ℝ³)) = paperHarmonicOnSphere n m y) (u : S²) :
    sphereDLC lam 0 r₀ μ ((r₀ * ρ) • (u : ℝ³)) =
      ((2 * (lam * r₀) ^ 2 * deriv (modSphBesselI n) (lam * r₀) / Real.pi *
          modSphBesselK n (lam * (r₀ * ρ)) : ℝ) : ℂ) * paperHarmonicOnSphere n m u := by
  have hsc : r₀⁻¹ • ((r₀ * ρ) • (u : ℝ³)) = ρ • (u : ℝ³) := by
    rw [smul_smul, show r₀⁻¹ * (r₀ * ρ) = ρ by field_simp [hr₀.ne']]
  rw [sphereDLC_scaling lam hr₀, hsc,
    unitDLC_paperHarmonic_eq n m (mul_pos hlam hr₀).le (zero_lt_one.trans hρ).le hμ u,
    dlRad_eq_outer n (mul_pos hlam hr₀) hρ]
  push_cast
  rw [show (lam * r₀) * ρ = lam * (r₀ * ρ) by ring]

/-- Scaled-sphere exterior `SL'_λ` evaluation on spherical harmonics (`Appendix.tex:128-147`). -/
theorem sphereSL'C_paperHarmonic_outer (n : ℕ) (m : ℤ) {lam r₀ ρ : ℝ}
    (hlam : 0 < lam) (hr₀ : 0 < r₀) (hρ : 1 < ρ) {σ : ℝ³ → ℂ}
    (hσ : ∀ y : S², σ (r₀ • (y : ℝ³)) = paperHarmonicOnSphere n m y) (u : S²) :
    sphereSL'C lam 0 r₀ σ ((r₀ * ρ) • (u : ℝ³)) (u : ℝ³) =
      ((2 * (lam * r₀) ^ 2 * modSphBesselI n (lam * r₀) / Real.pi *
          deriv (modSphBesselK n) (lam * (r₀ * ρ)) : ℝ) : ℂ) * paperHarmonicOnSphere n m u := by
  have hsc : r₀⁻¹ • ((r₀ * ρ) • (u : ℝ³)) = ρ • (u : ℝ³) := by
    rw [smul_smul, show r₀⁻¹ * (r₀ * ρ) = ρ by field_simp [hr₀.ne']]
  rw [sphereSL'C_scaling lam hr₀, hsc,
    unitSL'C_paperHarmonic_outer n m (mul_pos hlam hr₀) hρ hσ u]
  rw [show (lam * r₀) * ρ = lam * (r₀ * ρ) by ring]

/-- Scaled-sphere exterior `DL'_λ` evaluation on spherical harmonics (`Appendix.tex:128-147`). -/
theorem sphereDL'C_paperHarmonic_outer (n : ℕ) (m : ℤ) {lam r₀ ρ : ℝ}
    (hlam : 0 < lam) (hr₀ : 0 < r₀) (hρ : 1 < ρ) {μ : ℝ³ → ℂ}
    (hμ : ∀ y : S², μ (r₀ • (y : ℝ³)) = paperHarmonicOnSphere n m y) (u : S²) :
    sphereDL'C lam 0 r₀ μ ((r₀ * ρ) • (u : ℝ³)) (u : ℝ³) =
      ((2 * r₀⁻¹ * (lam * r₀) ^ 3 * deriv (modSphBesselI n) (lam * r₀) / Real.pi *
          deriv (modSphBesselK n) (lam * (r₀ * ρ)) : ℝ) : ℂ) * paperHarmonicOnSphere n m u := by
  have hsc : r₀⁻¹ • ((r₀ * ρ) • (u : ℝ³)) = ρ • (u : ℝ³) := by
    rw [smul_smul, show r₀⁻¹ * (r₀ * ρ) = ρ by field_simp [hr₀.ne']]
  rw [sphereDL'C_scaling lam hr₀, hsc,
    unitDL'C_paperHarmonic_outer n m (mul_pos hlam hr₀) hρ hμ u]
  push_cast
  rw [show (lam * r₀) * ρ = lam * (r₀ * ρ) by ring]
  ring

end ComplexScaling

/-! ### Translation, General-Sphere Reductions, and Off-Sphere Continuity -/

section TranslationAndScaling

/-- Translation invariance of `sphereSL`. -/
theorem sphereSL_translate (lam : ℝ) (c₀ v : ℝ³) (r₀ : ℝ) (σ : ℝ³ → ℝ) (x : ℝ³) :
    sphereSL lam (c₀ + v) r₀ σ (x + v) = sphereSL lam c₀ r₀ (fun z ↦ σ (z + v)) x := by
  simp only [sphereSL_def, sphereIntegral_def, smul_eq_mul]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_); dsimp only
  have h1 : (x + v) - (c₀ + v + r₀ • (z : ℝ³)) = x - (c₀ + r₀ • (z : ℝ³)) := by abel
  have h2 : c₀ + v + r₀ • (z : ℝ³) = c₀ + r₀ • (z : ℝ³) + v := by abel
  rw [screenedGreen_def, screenedGreen_def, h1, h2]

/-- Translation invariance of `sphereDL`. -/
theorem sphereDL_translate (lam : ℝ) (c₀ v : ℝ³) (r₀ : ℝ) (μ : ℝ³ → ℝ) (x : ℝ³) :
    sphereDL lam (c₀ + v) r₀ μ (x + v) = sphereDL lam c₀ r₀ (fun z ↦ μ (z + v)) x := by
  simp only [sphereDL_def, sphereIntegral_def, smul_eq_mul]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_); dsimp only
  have h1 : (x + v) - (c₀ + v + r₀ • (z : ℝ³)) = x - (c₀ + r₀ • (z : ℝ³)) := by abel
  have h2 : c₀ + v + r₀ • (z : ℝ³) = c₀ + r₀ • (z : ℝ³) + v := by abel
  have hn : particleNormal (c₀ + v) r₀ (c₀ + v + r₀ • (z : ℝ³)) =
      particleNormal c₀ r₀ (c₀ + r₀ • (z : ℝ³)) := by
    simp only [particleNormal_def, add_sub_cancel_left]
  rw [hn, screenedDLKernel_def, screenedDLKernel_def, h1, h2]

/-- Translation invariance of `sphereSL'`. -/
theorem sphereSL'_translate (lam : ℝ) (c₀ v : ℝ³) (r₀ : ℝ) (σ : ℝ³ → ℝ) (x νx : ℝ³) :
    sphereSL' lam (c₀ + v) r₀ σ (x + v) νx = sphereSL' lam c₀ r₀ (fun z ↦ σ (z + v)) x νx := by
  simp only [sphereSL'_def, sphereIntegral_def, smul_eq_mul]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_); dsimp only
  have h1 : (x + v) - (c₀ + v + r₀ • (z : ℝ³)) = x - (c₀ + r₀ • (z : ℝ³)) := by abel
  have h2 : c₀ + v + r₀ • (z : ℝ³) = c₀ + r₀ • (z : ℝ³) + v := by abel
  rw [screenedSL'Kernel_def, screenedSL'Kernel_def, h1, h2]

/-- Translation invariance of `sphereDL'`. -/
theorem sphereDL'_translate (lam : ℝ) (c₀ v : ℝ³) (r₀ : ℝ) (μ : ℝ³ → ℝ) (x νx : ℝ³) :
    sphereDL' lam (c₀ + v) r₀ μ (x + v) νx = sphereDL' lam c₀ r₀ (fun z ↦ μ (z + v)) x νx := by
  simp only [sphereDL'_def, sphereIntegral_def, smul_eq_mul]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_); dsimp only
  have h1 : (x + v) - (c₀ + v + r₀ • (z : ℝ³)) = x - (c₀ + r₀ • (z : ℝ³)) := by abel
  have h2 : c₀ + v + r₀ • (z : ℝ³) = c₀ + r₀ • (z : ℝ³) + v := by abel
  have hn : particleNormal (c₀ + v) r₀ (c₀ + v + r₀ • (z : ℝ³)) =
      particleNormal c₀ r₀ (c₀ + r₀ • (z : ℝ³)) := by
    simp only [particleNormal_def, add_sub_cancel_left]
  rw [hn, screenedDL'Kernel_def, screenedDL'Kernel_def, h1, h2]

/-- Reduction of `sphereSL` on `S(c₀, r₀)` (`r₀ > 0`) to `unitSL`. -/
theorem sphereSL_eq_unitSL (lam : ℝ) (c₀ : ℝ³) {r₀ : ℝ} (hr₀ : 0 < r₀) (σ : ℝ³ → ℝ) (x : ℝ³) :
    sphereSL lam c₀ r₀ σ x =
      r₀ * unitSL (lam * r₀) (fun z ↦ σ (c₀ + r₀ • z)) (r₀⁻¹ • (x - c₀)) := by
  have h := sphereSL_translate lam 0 c₀ r₀ σ (x - c₀)
  rw [zero_add, sub_add_cancel] at h
  rw [h, sphereSL_scaling lam hr₀]
  congr 2; ext z; rw [add_comm c₀ (r₀ • z)]

/-- Reduction of `sphereDL` on `S(c₀, r₀)` (`r₀ > 0`) to `unitDL`. -/
theorem sphereDL_eq_unitDL (lam : ℝ) (c₀ : ℝ³) {r₀ : ℝ} (hr₀ : 0 < r₀) (μ : ℝ³ → ℝ) (x : ℝ³) :
    sphereDL lam c₀ r₀ μ x =
      unitDL (lam * r₀) (fun z ↦ μ (c₀ + r₀ • z)) (r₀⁻¹ • (x - c₀)) := by
  have h := sphereDL_translate lam 0 c₀ r₀ μ (x - c₀)
  rw [zero_add, sub_add_cancel] at h
  rw [h, sphereDL_scaling lam hr₀]
  congr 1; ext z; rw [add_comm c₀ (r₀ • z)]

/-- Reduction of `sphereSL'` on `S(c₀, r₀)` (`r₀ > 0`) to `unitSL'`. -/
theorem sphereSL'_eq_unitSL' (lam : ℝ) (c₀ : ℝ³) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (σ : ℝ³ → ℝ) (x νx : ℝ³) :
    sphereSL' lam c₀ r₀ σ x νx =
      unitSL' (lam * r₀) (fun z ↦ σ (c₀ + r₀ • z)) (r₀⁻¹ • (x - c₀)) νx := by
  have h := sphereSL'_translate lam 0 c₀ r₀ σ (x - c₀) νx
  rw [zero_add, sub_add_cancel] at h
  rw [h, sphereSL'_scaling lam hr₀]
  congr 1; ext z; rw [add_comm c₀ (r₀ • z)]

/-- Reduction of `sphereDL'` on `S(c₀, r₀)` (`r₀ > 0`) to `unitDL'`. -/
theorem sphereDL'_eq_unitDL' (lam : ℝ) (c₀ : ℝ³) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (μ : ℝ³ → ℝ) (x νx : ℝ³) :
    sphereDL' lam c₀ r₀ μ x νx =
      r₀⁻¹ * unitDL' (lam * r₀) (fun z ↦ μ (c₀ + r₀ • z)) (r₀⁻¹ • (x - c₀)) νx := by
  have h := sphereDL'_translate lam 0 c₀ r₀ μ (x - c₀) νx
  rw [zero_add, sub_add_cancel] at h
  rw [h, sphereDL'_scaling lam hr₀]
  congr 2; ext z; rw [add_comm c₀ (r₀ • z)]

/-- Off-surface continuity of `sphereSL`. -/
theorem tendsto_sphereSL_of_notMem (lam : ℝ) (c₀ : ℝ³) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) {σ : ℝ³ → ℝ}
    (hσ : ContinuousOn σ (Metric.sphere c₀ r₀)) {x₀ : ℝ³} (hx₀ : x₀ ∉ Metric.sphere c₀ r₀) :
    Tendsto (sphereSL lam c₀ r₀ σ) (𝓝 x₀) (𝓝 (sphereSL lam c₀ r₀ σ x₀)) :=
  (((contDiffOn_sphereSL lam c₀ hr₀ hσ).continuousOn).continuousAt
    (isClosed_sphere.isOpen_compl.mem_nhds hx₀)).tendsto

/-- Off-surface continuity of `sphereDL`. -/
theorem tendsto_sphereDL_of_notMem (lam : ℝ) (c₀ : ℝ³) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) {μ : ℝ³ → ℝ}
    (hμ : ContinuousOn μ (Metric.sphere c₀ r₀)) {x₀ : ℝ³} (hx₀ : x₀ ∉ Metric.sphere c₀ r₀) :
    Tendsto (sphereDL lam c₀ r₀ μ) (𝓝 x₀) (𝓝 (sphereDL lam c₀ r₀ μ x₀)) :=
  (((contDiffOn_sphereDL lam c₀ hr₀ hμ).continuousOn).continuousAt
    (isClosed_sphere.isOpen_compl.mem_nhds hx₀)).tendsto

/-- Off-surface continuity of `sphereSL'`. -/
theorem tendsto_sphereSL'_of_notMem (lam : ℝ) (c₀ : ℝ³) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) {σ : ℝ³ → ℝ}
    (hσ : ContinuousOn σ (Metric.sphere c₀ r₀)) {x₀ : ℝ³} (hx₀ : x₀ ∉ Metric.sphere c₀ r₀)
    (νx : ℝ³) :
    Tendsto (fun x : ℝ³ ↦ sphereSL' lam c₀ r₀ σ x νx) (𝓝 x₀)
      (𝓝 (sphereSL' lam c₀ r₀ σ x₀ νx)) := by
  have hcd := (contDiffOn_sphereSL lam c₀ hr₀ hσ).continuousOn_fderiv_of_isOpen
    isClosed_sphere.isOpen_compl (by norm_num)
  have hca : ContinuousAt (fun x : ℝ³ ↦ fderiv ℝ (sphereSL lam c₀ r₀ σ) x νx) x₀ :=
    (ContinuousLinearMap.apply ℝ ℝ νx).continuous.continuousAt.comp
      (hcd.continuousAt (isClosed_sphere.isOpen_compl.mem_nhds hx₀))
  have hev : (fun x : ℝ³ ↦ fderiv ℝ (sphereSL lam c₀ r₀ σ) x νx) =ᶠ[𝓝 x₀]
      fun x ↦ sphereSL' lam c₀ r₀ σ x νx := by
    filter_upwards [isClosed_sphere.isOpen_compl.mem_nhds hx₀] with x hx
    exact (fderiv_sphereSL lam c₀ hr₀ hσ hx νx).2
  simpa only [(fderiv_sphereSL lam c₀ hr₀ hσ hx₀ νx).2] using hca.tendsto.congr' hev

/-- Off-surface continuity of `sphereDL'`. -/
theorem tendsto_sphereDL'_of_notMem (lam : ℝ) (c₀ : ℝ³) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) {μ : ℝ³ → ℝ}
    (hμ : ContinuousOn μ (Metric.sphere c₀ r₀)) {x₀ : ℝ³} (hx₀ : x₀ ∉ Metric.sphere c₀ r₀)
    (νx : ℝ³) :
    Tendsto (fun x : ℝ³ ↦ sphereDL' lam c₀ r₀ μ x νx) (𝓝 x₀)
      (𝓝 (sphereDL' lam c₀ r₀ μ x₀ νx)) := by
  have hcd := (contDiffOn_sphereDL lam c₀ hr₀ hμ).continuousOn_fderiv_of_isOpen
    isClosed_sphere.isOpen_compl (by norm_num)
  have hca : ContinuousAt (fun x : ℝ³ ↦ fderiv ℝ (sphereDL lam c₀ r₀ μ) x νx) x₀ :=
    (ContinuousLinearMap.apply ℝ ℝ νx).continuous.continuousAt.comp
      (hcd.continuousAt (isClosed_sphere.isOpen_compl.mem_nhds hx₀))
  have hev : (fun x : ℝ³ ↦ fderiv ℝ (sphereDL lam c₀ r₀ μ) x νx) =ᶠ[𝓝 x₀]
      fun x ↦ sphereDL' lam c₀ r₀ μ x νx := by
    filter_upwards [isClosed_sphere.isOpen_compl.mem_nhds hx₀] with x hx
    exact (fderiv_sphereDL lam c₀ hr₀ hμ hx νx).2
  simpa only [(fderiv_sphereDL lam c₀ hr₀ hμ hx₀ νx).2] using hca.tendsto.congr' hev

private lemma ray_scale_cancel (c₀ : ℝ³) {r₀ : ℝ} (hr₀ : r₀ ≠ 0) (t : ℝ) (u : ℝ³) :
    r₀⁻¹ • ((c₀ + (t * r₀) • u) - c₀) = t • u := by
  rw [add_sub_cancel_left, smul_smul, mul_comm t r₀, ← mul_assoc, inv_mul_cancel₀ hr₀, one_mul]

private lemma continuousOn_rescaled_unitSphere (c₀ : ℝ³) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) {f : ℝ³ → ℝ}
    (hf : ContinuousOn f (Metric.sphere c₀ r₀)) :
    ContinuousOn (fun z : ℝ³ ↦ f (c₀ + r₀ • z)) (Metric.sphere (0 : ℝ³) 1) :=
  hf.comp (continuous_const.add (continuous_id.const_smul r₀)).continuousOn fun z hz ↦ by
    rw [Metric.mem_sphere, dist_zero_right] at hz
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr₀, hz, mul_one]

/-- Scaled-sphere continuity of `sphereSL` across `S(c₀, r₀)`. -/
theorem tendsto_sphereSL_nhds {lam : ℝ} (hlam : 0 ≤ lam) (c₀ : ℝ³) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {σ : ℝ³ → ℝ} (hσ : ContinuousOn σ (Metric.sphere c₀ r₀)) (u : S²) :
    Tendsto (fun t : ℝ ↦ sphereSL lam c₀ r₀ σ (c₀ + (t * r₀) • (u : ℝ³))) (𝓝 1)
      (𝓝 (sphereSL lam c₀ r₀ σ (c₀ + r₀ • (u : ℝ³)))) := by
  have hlim := (tendsto_unitSL_nhds (mul_nonneg hlam hr₀.le)
    (continuousOn_rescaled_unitSphere c₀ hr₀.le hσ) u).const_mul r₀
  have hev : (fun t : ℝ ↦ r₀ * unitSL (lam * r₀) (fun z ↦ σ (c₀ + r₀ • z)) (t • (u : ℝ³))) =
      fun t : ℝ ↦ sphereSL lam c₀ r₀ σ (c₀ + (t * r₀) • (u : ℝ³)) := by
    ext t
    rw [← ray_scale_cancel c₀ hr₀.ne' t (u : ℝ³), ← sphereSL_eq_unitSL lam c₀ hr₀]
  have h1 : r₀ * unitSL (lam * r₀) (fun z ↦ σ (c₀ + r₀ • z)) (u : ℝ³) =
      sphereSL lam c₀ r₀ σ (c₀ + r₀ • (u : ℝ³)) := by
    simpa only [one_smul, one_mul] using congrFun hev 1
  rwa [hev, h1] at hlim

/-- Scaled-sphere exterior jump limit of `sphereDL` across `S(c₀, r₀)` (`DL⁺_λ`). -/
theorem tendsto_sphereDL_nhdsGT {lam : ℝ} (hlam : 0 ≤ lam) (c₀ : ℝ³) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {μ : ℝ³ → ℝ} (hμ : ContinuousOn μ (Metric.sphere c₀ r₀)) (u : S²) :
    Tendsto (fun t : ℝ ↦ sphereDL lam c₀ r₀ μ (c₀ + (t * r₀) • (u : ℝ³))) (𝓝[>] 1)
      (𝓝 (sphereDL lam c₀ r₀ μ (c₀ + r₀ • (u : ℝ³)) + μ (c₀ + r₀ • (u : ℝ³)) / 2)) := by
  have hlim := tendsto_unitDL_nhdsGT (mul_nonneg hlam hr₀.le)
    (continuousOn_rescaled_unitSphere c₀ hr₀.le hμ) u
  have hev : (fun t : ℝ ↦ unitDL (lam * r₀) (fun z ↦ μ (c₀ + r₀ • z)) (t • (u : ℝ³))) =
      fun t : ℝ ↦ sphereDL lam c₀ r₀ μ (c₀ + (t * r₀) • (u : ℝ³)) := by
    ext t
    rw [← ray_scale_cancel c₀ hr₀.ne' t (u : ℝ³), ← sphereDL_eq_unitDL lam c₀ hr₀]
  have h1 : unitDL (lam * r₀) (fun z ↦ μ (c₀ + r₀ • z)) (u : ℝ³) =
      sphereDL lam c₀ r₀ μ (c₀ + r₀ • (u : ℝ³)) := by
    simpa only [one_smul, one_mul] using congrFun hev 1
  rwa [hev, h1] at hlim

/-- Scaled-sphere interior jump limit of `sphereDL` across `S(c₀, r₀)` (`DL⁻_λ`). -/
theorem tendsto_sphereDL_nhdsLT {lam : ℝ} (hlam : 0 ≤ lam) (c₀ : ℝ³) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {μ : ℝ³ → ℝ} (hμ : ContinuousOn μ (Metric.sphere c₀ r₀)) (u : S²) :
    Tendsto (fun t : ℝ ↦ sphereDL lam c₀ r₀ μ (c₀ + (t * r₀) • (u : ℝ³))) (𝓝[<] 1)
      (𝓝 (sphereDL lam c₀ r₀ μ (c₀ + r₀ • (u : ℝ³)) - μ (c₀ + r₀ • (u : ℝ³)) / 2)) := by
  have hlim := tendsto_unitDL_nhdsLT (mul_nonneg hlam hr₀.le)
    (continuousOn_rescaled_unitSphere c₀ hr₀.le hμ) u
  have hev : (fun t : ℝ ↦ unitDL (lam * r₀) (fun z ↦ μ (c₀ + r₀ • z)) (t • (u : ℝ³))) =
      fun t : ℝ ↦ sphereDL lam c₀ r₀ μ (c₀ + (t * r₀) • (u : ℝ³)) := by
    ext t
    rw [← ray_scale_cancel c₀ hr₀.ne' t (u : ℝ³), ← sphereDL_eq_unitDL lam c₀ hr₀]
  have h1 : unitDL (lam * r₀) (fun z ↦ μ (c₀ + r₀ • z)) (u : ℝ³) =
      sphereDL lam c₀ r₀ μ (c₀ + r₀ • (u : ℝ³)) := by
    simpa only [one_smul, one_mul] using congrFun hev 1
  rwa [hev, h1] at hlim

/-- Scaled-sphere exterior jump limit of `sphereSL'` across `S(c₀, r₀)` (`SL'⁺_λ`). -/
theorem tendsto_sphereSL'_nhdsGT {lam : ℝ} (hlam : 0 ≤ lam) (c₀ : ℝ³) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {σ : ℝ³ → ℝ} (hσ : ContinuousOn σ (Metric.sphere c₀ r₀)) (u : S²) :
    Tendsto (fun t : ℝ ↦ sphereSL' lam c₀ r₀ σ (c₀ + (t * r₀) • (u : ℝ³)) (u : ℝ³)) (𝓝[>] 1)
      (𝓝 (sphereSL' lam c₀ r₀ σ (c₀ + r₀ • (u : ℝ³)) (u : ℝ³) -
        σ (c₀ + r₀ • (u : ℝ³)) / 2)) := by
  have hlim := tendsto_unitSL'_nhdsGT (mul_nonneg hlam hr₀.le)
    (continuousOn_rescaled_unitSphere c₀ hr₀.le hσ) u
  have hev : (fun t : ℝ ↦
      unitSL' (lam * r₀) (fun z ↦ σ (c₀ + r₀ • z)) (t • (u : ℝ³)) (u : ℝ³)) =
      fun t : ℝ ↦ sphereSL' lam c₀ r₀ σ (c₀ + (t * r₀) • (u : ℝ³)) (u : ℝ³) := by
    ext t
    rw [← ray_scale_cancel c₀ hr₀.ne' t (u : ℝ³), ← sphereSL'_eq_unitSL' lam c₀ hr₀]
  have h1 : unitSL' (lam * r₀) (fun z ↦ σ (c₀ + r₀ • z)) (u : ℝ³) (u : ℝ³) =
      sphereSL' lam c₀ r₀ σ (c₀ + r₀ • (u : ℝ³)) (u : ℝ³) := by
    simpa only [one_smul, one_mul] using congrFun hev 1
  rwa [hev, h1] at hlim

/-- Scaled-sphere interior jump limit of `sphereSL'` across `S(c₀, r₀)` (`SL'⁻_λ`). -/
theorem tendsto_sphereSL'_nhdsLT {lam : ℝ} (hlam : 0 ≤ lam) (c₀ : ℝ³) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {σ : ℝ³ → ℝ} (hσ : ContinuousOn σ (Metric.sphere c₀ r₀)) (u : S²) :
    Tendsto (fun t : ℝ ↦ sphereSL' lam c₀ r₀ σ (c₀ + (t * r₀) • (u : ℝ³)) (u : ℝ³)) (𝓝[<] 1)
      (𝓝 (sphereSL' lam c₀ r₀ σ (c₀ + r₀ • (u : ℝ³)) (u : ℝ³) +
        σ (c₀ + r₀ • (u : ℝ³)) / 2)) := by
  have hlim := tendsto_unitSL'_nhdsLT (mul_nonneg hlam hr₀.le)
    (continuousOn_rescaled_unitSphere c₀ hr₀.le hσ) u
  have hev : (fun t : ℝ ↦
      unitSL' (lam * r₀) (fun z ↦ σ (c₀ + r₀ • z)) (t • (u : ℝ³)) (u : ℝ³)) =
      fun t : ℝ ↦ sphereSL' lam c₀ r₀ σ (c₀ + (t * r₀) • (u : ℝ³)) (u : ℝ³) := by
    ext t
    rw [← ray_scale_cancel c₀ hr₀.ne' t (u : ℝ³), ← sphereSL'_eq_unitSL' lam c₀ hr₀]
  have h1 : unitSL' (lam * r₀) (fun z ↦ σ (c₀ + r₀ • z)) (u : ℝ³) (u : ℝ³) =
      sphereSL' lam c₀ r₀ σ (c₀ + r₀ • (u : ℝ³)) (u : ℝ³) := by
    simpa only [one_smul, one_mul] using congrFun hev 1
  rwa [hev, h1] at hlim

/-- Scaled-sphere jump-free continuity of `sphereDL'` across `S(c₀, r₀)` for `C²` densities. -/
theorem tendsto_sphereDL'_nhds_eq {lam : ℝ} (hlam : 0 ≤ lam) (c₀ : ℝ³) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {μ : ℝ³ → ℝ} (hμ : ContinuousOn μ (Metric.sphere c₀ r₀)) {u : S²}
    (hμ_cd : ContDiffAt ℝ 2 μ (c₀ + r₀ • (u : ℝ³))) :
    ∃ L : ℝ,
      Tendsto (fun t : ℝ ↦ sphereDL' lam c₀ r₀ μ (c₀ + (t * r₀) • (u : ℝ³)) (u : ℝ³))
        (𝓝[>] 1) (𝓝 L) ∧
      Tendsto (fun t : ℝ ↦ sphereDL' lam c₀ r₀ μ (c₀ + (t * r₀) • (u : ℝ³)) (u : ℝ³))
        (𝓝[<] 1) (𝓝 L) := by
  have hg : ContDiff ℝ 2 (fun z : ℝ³ ↦ c₀ + r₀ • z) :=
    contDiff_const.add (contDiff_id.const_smul r₀)
  obtain ⟨L₀, hgt, hlt⟩ := tendsto_unitDL'_nhds_eq (mul_nonneg hlam hr₀.le)
    (continuousOn_rescaled_unitSphere c₀ hr₀.le hμ) (hμ_cd.comp (u : ℝ³) hg.contDiffAt)
  have hev : (fun t : ℝ ↦
      r₀⁻¹ * unitDL' (lam * r₀) (fun z ↦ μ (c₀ + r₀ • z)) (t • (u : ℝ³)) (u : ℝ³)) =
      fun t : ℝ ↦ sphereDL' lam c₀ r₀ μ (c₀ + (t * r₀) • (u : ℝ³)) (u : ℝ³) := by
    ext t
    rw [← ray_scale_cancel c₀ hr₀.ne' t (u : ℝ³), ← sphereDL'_eq_unitDL' lam c₀ hr₀]
  refine ⟨r₀⁻¹ * L₀, ?_, ?_⟩
  · have h := hgt.const_mul r₀⁻¹
    rwa [hev] at h
  · have h := hlt.const_mul r₀⁻¹
    rwa [hev] at h

end TranslationAndScaling

/-! ### Multi-Particle Jump Relations, Hadamard `DL'`, and Dirichlet BIE -/

section MultiParticleJumps

private lemma notMem_sphere_of_isDisjoint {M : ℕ} {c : Fin M → ℝ³} {r : Fin M → ℝ}
    (hdisj : IsDisjointParticles c r) {i k : Fin M} (hik : i ≠ k) (u : S²) :
    c k + r k • (u : ℝ³) ∉ Metric.sphere (c i) (r i) := by
  intro hmem
  rw [Metric.mem_sphere, dist_eq_norm] at hmem
  have h1 := (isDisjointParticles_iff.mp hdisj).2 hik
  have htri : ‖c k - c i‖ ≤ ‖c k + r k • (u : ℝ³) - c i‖ + ‖-(r k • (u : ℝ³))‖ := by
    simpa [sub_eq_add_neg, add_assoc] using
      norm_add_le (c k + r k • (u : ℝ³) - c i) (-(r k • (u : ℝ³)))
  rw [norm_neg, norm_smul, Real.norm_of_nonneg ((isDisjointParticles_iff.mp hdisj).1 k).le,
    norm_eq_of_mem_sphere u, mul_one, hmem, norm_sub_rev] at htri
  linarith

private lemma ray_notMem_other_spheres {M : ℕ} {c : Fin M → ℝ³} {r : Fin M → ℝ}
    (hdisj : IsDisjointParticles c r) (k : Fin M) (u : S²) :
    ∀ᶠ t : ℝ in 𝓝 1, ∀ i : Fin M, i ≠ k →
      c k + (t * r k) • (u : ℝ³) ∉ Metric.sphere (c i) (r i) := by
  rw [eventually_all]
  intro i
  by_cases hik : i = k
  · exact Eventually.of_forall fun _ h ↦ absurd hik h
  · have hc : ContinuousAt (fun t : ℝ ↦ c k + (t * r k) • (u : ℝ³)) 1 :=
      (continuous_const.add
        ((continuous_id.mul continuous_const).smul continuous_const)).continuousAt
    have ho := (isClosed_sphere (x := c i) (ε := r i)).isOpen_compl.mem_nhds
      (notMem_sphere_of_isDisjoint hdisj hik u)
    filter_upwards [hc.preimage_mem_nhds (by simpa only [one_mul] using ho)] with t ht _
    exact ht

private lemma ray_notMem_unionSurfaces_ne {M : ℕ} {c : Fin M → ℝ³} {r : Fin M → ℝ}
    (hdisj : IsDisjointParticles c r) (k : Fin M) (u : S²) :
    ∀ᶠ t : ℝ in 𝓝[≠] 1,
      c k + (t * r k) • (u : ℝ³) ∉ unionSurfaces c r := by
  have hother : ∀ᶠ t : ℝ in 𝓝[≠] 1, ∀ i : Fin M, i ≠ k →
      c k + (t * r k) • (u : ℝ³) ∉ Metric.sphere (c i) (r i) :=
    (ray_notMem_other_spheres hdisj k u).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ t : ℝ in 𝓝[≠] (1 : ℝ), 0 < t :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hne : ∀ᶠ t : ℝ in 𝓝[≠] (1 : ℝ), t ≠ 1 := self_mem_nhdsWithin
  filter_upwards [hother, hpos, hne] with t ho ht0 ht1 hmem
  rw [unionSurfaces_def, Set.mem_iUnion] at hmem
  obtain ⟨i, hi⟩ := hmem
  rw [particleSurface_def] at hi
  by_cases hik : i = k
  · subst hik
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_mul,
      Real.norm_of_nonneg ht0.le, Real.norm_of_nonneg ((isDisjointParticles_iff.mp hdisj).1 i).le,
      norm_eq_of_mem_sphere u, mul_one] at hi
    have hrk : r i ≠ 0 := ((isDisjointParticles_iff.mp hdisj).1 i).ne'
    have ht1' : t = 1 := mul_right_cancel₀ hrk (by simpa only [one_mul] using hi)
    exact ht1 ht1'
  · exact ho i hik hi

private lemma ray_cont_comp {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) (k : Fin M) (u : S²) :
    Continuous (fun t : ℝ ↦ c k + (t * r k) • (u : ℝ³)) :=
  continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)

private lemma continuousOn_sphere_of_particleSurface (c₀ : ℝ³) (r₀ : ℝ) {f : ℝ³ → ℝ}
    (hf : ContinuousOn f (particleSurface c₀ r₀)) :
    ContinuousOn f (Metric.sphere c₀ r₀) := by
  simpa only [particleSurface_def] using hf

private lemma tendsto_finset_sum_real {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ}
    {l : Filter α} {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (fun x ↦ f i x) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_fin_ray_sum {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) (k : Fin M)
    (u : S²) (F : Fin M → ℝ³ → ℝ) {l : Filter ℝ} (hl : l ≤ 𝓝 1) {jump : ℝ}
    (hk : Tendsto (fun t : ℝ ↦ F k (c k + (t * r k) • (u : ℝ³))) l
      (𝓝 (F k (c k + r k • (u : ℝ³)) + jump)))
    (hother : ∀ i, i ≠ k →
      Tendsto (F i) (𝓝 (c k + r k • (u : ℝ³))) (𝓝 (F i (c k + r k • (u : ℝ³))))) :
    Tendsto (fun t : ℝ ↦ ∑ i : Fin M, F i (c k + (t * r k) • (u : ℝ³))) l
      (𝓝 ((∑ i : Fin M, F i (c k + r k • (u : ℝ³))) + jump)) := by
  have hrest := tendsto_finset_sum_real (Finset.univ.erase k) fun i hi ↦
    ((hother i (Finset.ne_of_mem_erase hi)).comp (by
      simpa only [one_mul] using
        ((ray_cont_comp c r k u).continuousAt (x := (1 : ℝ))).tendsto)).mono_left hl
  have hfun : (fun t : ℝ ↦ F k (c k + (t * r k) • (u : ℝ³)) +
      ∑ i ∈ Finset.univ.erase k, F i (c k + (t * r k) • (u : ℝ³))) =
      fun t : ℝ ↦ ∑ i : Fin M, F i (c k + (t * r k) • (u : ℝ³)) :=
    funext fun t ↦ Finset.add_sum_erase Finset.univ
      (fun i ↦ F i (c k + (t * r k) • (u : ℝ³))) (Finset.mem_univ k)
  have hsum := Finset.add_sum_erase Finset.univ (fun i ↦ F i (c k + r k • (u : ℝ³)))
    (Finset.mem_univ k)
  have hlim : (F k (c k + r k • (u : ℝ³)) + jump) +
      ∑ i ∈ Finset.univ.erase k, F i (c k + r k • (u : ℝ³)) =
      (∑ i : Fin M, F i (c k + r k • (u : ℝ³))) + jump := by linarith
  have hcomb := hk.add hrest
  dsimp only [Function.comp_def] at hcomb
  rwa [hfun, hlim] at hcomb

/-- Multi-particle continuity of `particlesSL` across `Γ_k` (`0 ≤ lam`). -/
theorem tendsto_particlesSL_nhds {M : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) {c : Fin M → ℝ³}
    {r : Fin M → ℝ} (hdisj : IsDisjointParticles c r) {σ : ℝ³ → ℝ}
    (hσ : ∀ i, ContinuousOn σ (particleSurface (c i) (r i))) (k : Fin M) (u : S²) :
    Tendsto (fun t : ℝ ↦ particlesSL lam c r σ (c k + (t * r k) • (u : ℝ³))) (𝓝 1)
      (𝓝 (particlesSL lam c r σ (c k + r k • (u : ℝ³)))) := by
  have hk := tendsto_sphereSL_nhds hlam (c k) ((isDisjointParticles_iff.mp hdisj).1 k)
    (continuousOn_sphere_of_particleSurface _ _ (hσ k)) u
  simpa only [particlesSL_def, add_zero] using tendsto_fin_ray_sum c r k u
    (fun i x ↦ sphereSL lam (c i) (r i) σ x) le_rfl (jump := 0) (by simpa only [add_zero] using hk)
    fun i hik ↦ tendsto_sphereSL_of_notMem lam (c i) ((isDisjointParticles_iff.mp hdisj).1 i).le
      (continuousOn_sphere_of_particleSurface _ _ (hσ i)) (notMem_sphere_of_isDisjoint hdisj hik u)

/-- Multi-particle exterior jump of `particlesDL` across `Γ_k` (`DL⁺_λ`). -/
theorem tendsto_particlesDL_nhdsGT {M : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) {c : Fin M → ℝ³}
    {r : Fin M → ℝ} (hdisj : IsDisjointParticles c r) {μ : ℝ³ → ℝ}
    (hμ : ∀ i, ContinuousOn μ (particleSurface (c i) (r i))) (k : Fin M) (u : S²) :
    Tendsto (fun t : ℝ ↦ particlesDL lam c r μ (c k + (t * r k) • (u : ℝ³))) (𝓝[>] 1)
      (𝓝 (particlesDL lam c r μ (c k + r k • (u : ℝ³)) + μ (c k + r k • (u : ℝ³)) / 2)) := by
  simpa only [particlesDL_def] using tendsto_fin_ray_sum c r k u
    (fun i x ↦ sphereDL lam (c i) (r i) μ x) nhdsWithin_le_nhds
    (tendsto_sphereDL_nhdsGT hlam (c k) ((isDisjointParticles_iff.mp hdisj).1 k)
      (continuousOn_sphere_of_particleSurface _ _ (hμ k)) u)
    fun i hik ↦ tendsto_sphereDL_of_notMem lam (c i) ((isDisjointParticles_iff.mp hdisj).1 i).le
      (continuousOn_sphere_of_particleSurface _ _ (hμ i)) (notMem_sphere_of_isDisjoint hdisj hik u)

/-- Multi-particle interior jump of `particlesDL` across `Γ_k` (`DL⁻_λ`). -/
theorem tendsto_particlesDL_nhdsLT {M : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) {c : Fin M → ℝ³}
    {r : Fin M → ℝ} (hdisj : IsDisjointParticles c r) {μ : ℝ³ → ℝ}
    (hμ : ∀ i, ContinuousOn μ (particleSurface (c i) (r i))) (k : Fin M) (u : S²) :
    Tendsto (fun t : ℝ ↦ particlesDL lam c r μ (c k + (t * r k) • (u : ℝ³))) (𝓝[<] 1)
      (𝓝 (particlesDL lam c r μ (c k + r k • (u : ℝ³)) - μ (c k + r k • (u : ℝ³)) / 2)) := by
  have hk := tendsto_sphereDL_nhdsLT hlam (c k) ((isDisjointParticles_iff.mp hdisj).1 k)
    (continuousOn_sphere_of_particleSurface _ _ (hμ k)) u
  rw [sub_eq_add_neg] at hk
  simp_rw [particlesDL_def]; rw [sub_eq_add_neg]
  exact tendsto_fin_ray_sum c r k u (fun i x ↦ sphereDL lam (c i) (r i) μ x)
    nhdsWithin_le_nhds hk fun i hik ↦
    tendsto_sphereDL_of_notMem lam (c i) ((isDisjointParticles_iff.mp hdisj).1 i).le
      (continuousOn_sphere_of_particleSurface _ _ (hμ i)) (notMem_sphere_of_isDisjoint hdisj hik u)

/-- Multi-particle exterior jump of `particlesSL'` across `Γ_k` (`SL'⁺_λ`). -/
theorem tendsto_particlesSL'_nhdsGT {M : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) {c : Fin M → ℝ³}
    {r : Fin M → ℝ} (hdisj : IsDisjointParticles c r) {σ : ℝ³ → ℝ}
    (hσ : ∀ i, ContinuousOn σ (particleSurface (c i) (r i))) (k : Fin M) (u : S²) :
    Tendsto (fun t : ℝ ↦ particlesSL' lam c r σ (c k + (t * r k) • (u : ℝ³)) (u : ℝ³))
        (𝓝[>] 1)
      (𝓝 (particlesSL' lam c r σ (c k + r k • (u : ℝ³)) (u : ℝ³) -
        σ (c k + r k • (u : ℝ³)) / 2)) := by
  have hk := tendsto_sphereSL'_nhdsGT hlam (c k) ((isDisjointParticles_iff.mp hdisj).1 k)
    (continuousOn_sphere_of_particleSurface _ _ (hσ k)) u
  rw [sub_eq_add_neg] at hk
  simp_rw [particlesSL'_def]; rw [sub_eq_add_neg]
  exact tendsto_fin_ray_sum c r k u (fun i x ↦ sphereSL' lam (c i) (r i) σ x (u : ℝ³))
    nhdsWithin_le_nhds hk fun i hik ↦
    tendsto_sphereSL'_of_notMem lam (c i) ((isDisjointParticles_iff.mp hdisj).1 i).le
      (continuousOn_sphere_of_particleSurface _ _ (hσ i)) (notMem_sphere_of_isDisjoint hdisj hik u)
      (u : ℝ³)

/-- Multi-particle interior jump of `particlesSL'` across `Γ_k` (`SL'⁻_λ`). -/
theorem tendsto_particlesSL'_nhdsLT {M : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) {c : Fin M → ℝ³}
    {r : Fin M → ℝ} (hdisj : IsDisjointParticles c r) {σ : ℝ³ → ℝ}
    (hσ : ∀ i, ContinuousOn σ (particleSurface (c i) (r i))) (k : Fin M) (u : S²) :
    Tendsto (fun t : ℝ ↦ particlesSL' lam c r σ (c k + (t * r k) • (u : ℝ³)) (u : ℝ³))
        (𝓝[<] 1)
      (𝓝 (particlesSL' lam c r σ (c k + r k • (u : ℝ³)) (u : ℝ³) +
        σ (c k + r k • (u : ℝ³)) / 2)) := by
  simpa only [particlesSL'_def] using tendsto_fin_ray_sum c r k u
    (fun i x ↦ sphereSL' lam (c i) (r i) σ x (u : ℝ³)) nhdsWithin_le_nhds
    (tendsto_sphereSL'_nhdsLT hlam (c k) ((isDisjointParticles_iff.mp hdisj).1 k)
      (continuousOn_sphere_of_particleSurface _ _ (hσ k)) u)
    fun i hik ↦ tendsto_sphereSL'_of_notMem lam (c i) ((isDisjointParticles_iff.mp hdisj).1 i).le
      (continuousOn_sphere_of_particleSurface _ _ (hσ i)) (notMem_sphere_of_isDisjoint hdisj hik u)
      (u : ℝ³)

/-- Multi-particle jump-free continuity of `particlesDL'` across `Γ_k` (`[∂_ν DL_λ] = 0`). -/
theorem tendsto_particlesDL'_nhds_eq {M : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) {c : Fin M → ℝ³}
    {r : Fin M → ℝ} (hdisj : IsDisjointParticles c r) {μ : ℝ³ → ℝ}
    (hμ : ∀ i, ContinuousOn μ (particleSurface (c i) (r i))) (k : Fin M) (u : S²)
    (hμ_cd : ContDiffAt ℝ 2 μ (c k + r k • (u : ℝ³))) :
    ∃ L : ℝ,
      Tendsto (fun t : ℝ ↦ particlesDL' lam c r μ (c k + (t * r k) • (u : ℝ³)) (u : ℝ³))
        (𝓝[>] 1) (𝓝 L) ∧
      Tendsto (fun t : ℝ ↦ particlesDL' lam c r μ (c k + (t * r k) • (u : ℝ³)) (u : ℝ³))
        (𝓝[<] 1) (𝓝 L) := by
  obtain ⟨Lk, hk_gt, hk_lt⟩ := tendsto_sphereDL'_nhds_eq hlam (c k)
    ((isDisjointParticles_iff.mp hdisj).1 k) (continuousOn_sphere_of_particleSurface _ _ (hμ k))
    hμ_cd
  have hother : ∀ i : Fin M, i ≠ k →
      Tendsto (fun t : ℝ ↦ sphereDL' lam (c i) (r i) μ (c k + (t * r k) • (u : ℝ³)) (u : ℝ³))
        (𝓝 1) (𝓝 (sphereDL' lam (c i) (r i) μ (c k + r k • (u : ℝ³)) (u : ℝ³))) :=
    fun i hik ↦ by
      have ht := tendsto_sphereDL'_of_notMem lam (c i) ((isDisjointParticles_iff.mp hdisj).1 i).le
        (continuousOn_sphere_of_particleSurface _ _ (hμ i))
        (notMem_sphere_of_isDisjoint hdisj hik u) (u : ℝ³)
      exact ht.comp (by
        simpa only [one_mul] using ((ray_cont_comp c r k u).continuousAt (x := (1 : ℝ))).tendsto)
  have hrest_gt : Tendsto (fun t : ℝ ↦
      ∑ i ∈ Finset.univ.erase k, sphereDL' lam (c i) (r i) μ (c k + (t * r k) • (u : ℝ³)) (u : ℝ³))
      (𝓝[>] 1) (𝓝 (∑ i ∈ Finset.univ.erase k,
        sphereDL' lam (c i) (r i) μ (c k + r k • (u : ℝ³)) (u : ℝ³))) :=
    (tendsto_finset_sum_real (Finset.univ.erase k) fun i hi ↦
      hother i (Finset.ne_of_mem_erase hi)).mono_left nhdsWithin_le_nhds
  have hrest_lt : Tendsto (fun t : ℝ ↦
      ∑ i ∈ Finset.univ.erase k, sphereDL' lam (c i) (r i) μ (c k + (t * r k) • (u : ℝ³)) (u : ℝ³))
      (𝓝[<] 1) (𝓝 (∑ i ∈ Finset.univ.erase k,
        sphereDL' lam (c i) (r i) μ (c k + r k • (u : ℝ³)) (u : ℝ³))) :=
    (tendsto_finset_sum_real (Finset.univ.erase k) fun i hi ↦
      hother i (Finset.ne_of_mem_erase hi)).mono_left nhdsWithin_le_nhds
  have hfun : (fun t : ℝ ↦
      sphereDL' lam (c k) (r k) μ (c k + (t * r k) • (u : ℝ³)) (u : ℝ³) +
        ∑ i ∈ Finset.univ.erase k,
          sphereDL' lam (c i) (r i) μ (c k + (t * r k) • (u : ℝ³)) (u : ℝ³)) =
      fun t : ℝ ↦ particlesDL' lam c r μ (c k + (t * r k) • (u : ℝ³)) (u : ℝ³) :=
    funext fun t ↦ (Finset.add_sum_erase Finset.univ
      (fun i ↦ sphereDL' lam (c i) (r i) μ (c k + (t * r k) • (u : ℝ³)) (u : ℝ³))
      (Finset.mem_univ k)).trans (particlesDL'_def _ _ _ _ _ _).symm
  refine ⟨Lk + ∑ i ∈ Finset.univ.erase k,
      sphereDL' lam (c i) (r i) μ (c k + r k • (u : ℝ³)) (u : ℝ³), ?_, ?_⟩
  · have hcomb := hk_gt.add hrest_gt
    rwa [hfun] at hcomb
  · have hcomb := hk_lt.add hrest_lt
    rwa [hfun] at hcomb

/-- Hadamard finite-part / normal-derivative trace of `particlesDL` across `Γ_k`, defined as
the common normal limit `lim_{t → 1⁺} ∂_ν DL_λ[μ](c_k + t (x - c_k))` at `x ∈ Γ_k`. -/
def particlesHadDL' {M : ℕ} (lam : ℝ) (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (μ : ℝ³ → ℝ) (k : Fin M) (x : ℝ³) : ℝ :=
  Filter.limUnder (𝓝[>] (1 : ℝ)) fun t : ℝ ↦
    particlesDL' lam c r μ (c k + t • (x - c k)) (particleNormal (c k) (r k) x)

theorem particlesHadDL'_def {M : ℕ} (lam : ℝ) (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (μ : ℝ³ → ℝ) (k : Fin M) (x : ℝ³) :
    particlesHadDL' lam c r μ k x = Filter.limUnder (𝓝[>] (1 : ℝ)) fun t : ℝ ↦
      particlesDL' lam c r μ (c k + t • (x - c k)) (particleNormal (c k) (r k) x) := by
  rw [particlesHadDL']

/-- Exterior normal-derivative limit of `particlesDL` at `c_k + r_k u ∈ Γ_k` equals
`particlesHadDL'`. -/
theorem tendsto_particlesDL'_nhdsGT_hadDL' {M : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) {c : Fin M → ℝ³}
    {r : Fin M → ℝ} (hdisj : IsDisjointParticles c r) {μ : ℝ³ → ℝ}
    (hμ : ∀ i, ContinuousOn μ (particleSurface (c i) (r i))) (k : Fin M) (u : S²)
    (hμ_cd : ContDiffAt ℝ 2 μ (c k + r k • (u : ℝ³))) :
    Tendsto (fun t : ℝ ↦ particlesDL' lam c r μ (c k + (t * r k) • (u : ℝ³)) (u : ℝ³))
      (𝓝[>] 1) (𝓝 (particlesHadDL' lam c r μ k (c k + r k • (u : ℝ³)))) := by
  obtain ⟨L, hgt, _⟩ := tendsto_particlesDL'_nhds_eq hlam hdisj hμ k u hμ_cd
  have hrk : r k ≠ 0 := ((isDisjointParticles_iff.mp hdisj).1 k).ne'
  have hfun : (fun t : ℝ ↦ particlesDL' lam c r μ (c k + t • ((c k + r k • (u : ℝ³)) - c k))
      (particleNormal (c k) (r k) (c k + r k • (u : ℝ³)))) =
      fun t : ℝ ↦ particlesDL' lam c r μ (c k + (t * r k) • (u : ℝ³)) (u : ℝ³) := by
    ext t
    rw [add_sub_cancel_left, smul_smul, particleNormal_def, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ hrk, one_smul]
  rw [particlesHadDL'_def, hfun, hgt.limUnder_eq]
  exact hgt

/-- Interior normal-derivative limit of `particlesDL` at `c_k + r_k u ∈ Γ_k` equals
`particlesHadDL'` (`[∂_ν DL_λ] = 0`). -/
theorem tendsto_particlesDL'_nhdsLT_hadDL' {M : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) {c : Fin M → ℝ³}
    {r : Fin M → ℝ} (hdisj : IsDisjointParticles c r) {μ : ℝ³ → ℝ}
    (hμ : ∀ i, ContinuousOn μ (particleSurface (c i) (r i))) (k : Fin M) (u : S²)
    (hμ_cd : ContDiffAt ℝ 2 μ (c k + r k • (u : ℝ³))) :
    Tendsto (fun t : ℝ ↦ particlesDL' lam c r μ (c k + (t * r k) • (u : ℝ³)) (u : ℝ³))
      (𝓝[<] 1) (𝓝 (particlesHadDL' lam c r μ k (c k + r k • (u : ℝ³)))) := by
  obtain ⟨L, hgt, hlt⟩ := tendsto_particlesDL'_nhds_eq hlam hdisj hμ k u hμ_cd
  have hrk : r k ≠ 0 := ((isDisjointParticles_iff.mp hdisj).1 k).ne'
  have hfun : (fun t : ℝ ↦ particlesDL' lam c r μ (c k + t • ((c k + r k • (u : ℝ³)) - c k))
      (particleNormal (c k) (r k) (c k + r k • (u : ℝ³)))) =
      fun t : ℝ ↦ particlesDL' lam c r μ (c k + (t * r k) • (u : ℝ³)) (u : ℝ³) := by
    ext t
    rw [add_sub_cancel_left, smul_smul, particleNormal_def, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ hrk, one_smul]
  rw [particlesHadDL'_def, hfun, hgt.limUnder_eq]
  exact hlt

/-- Exterior screened Laplace Dirichlet BIE (`eq:DirichletBd`, `background.tex:130-132`):
`(1/2) μ x + (SL_λ + DL_λ)[μ](x) = g(x)` for all `x ∈ Γ`. -/
def IsDirichletBIE {M : ℕ} (lam : ℝ) (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (g μ : ℝ³ → ℝ) : Prop :=
  ∀ x ∈ unionSurfaces c r,
    (1 / 2 : ℝ) * μ x + (particlesSL lam c r μ x + particlesDL lam c r μ x) = g x

theorem isDirichletBIE_def {M : ℕ} (lam : ℝ) (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (g μ : ℝ³ → ℝ) :
    IsDirichletBIE lam c r g μ =
      (∀ x ∈ unionSurfaces c r,
        (1 / 2 : ℝ) * μ x + (particlesSL lam c r μ x + particlesDL lam c r μ x) = g x) := by
  rw [IsDirichletBIE]

@[simp]
theorem isDirichletBIE_iff {M : ℕ} {lam : ℝ} {c : Fin M → ℝ³} {r : Fin M → ℝ}
    {g μ : ℝ³ → ℝ} :
    IsDirichletBIE lam c r g μ ↔ ∀ x ∈ unionSurfaces c r,
      (1 / 2 : ℝ) * μ x + (particlesSL lam c r μ x + particlesDL lam c r μ x) = g x := by
  rw [isDirichletBIE_def]

/-- **Exterior Dirichlet BIE Solvability Theorem (`background.tex:123-132`)**:
for any density `μ` continuous on `Γ` solving `IsDirichletBIE lam c r g μ`, the potential
`φ = (SL_λ + DL_λ)[μ]` is `C^∞` on `Ω_∞`, solves `(Δ - λ²) φ = 0` on `Ω_∞`, decays to `0` at `∞`,
and achieves exterior normal boundary trace `g` on every `Γ_k`. -/
theorem isDirichletBIE_solves_exterior_problem {M : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {c : Fin M → ℝ³} {r : Fin M → ℝ} (hdisj : IsDisjointParticles c r) {g μ : ℝ³ → ℝ}
    (hμ : ∀ i, ContinuousOn μ (particleSurface (c i) (r i)))
    (hbie : IsDirichletBIE lam c r g μ) :
    let φ : ℝ³ → ℝ := fun x ↦ particlesSL lam c r μ x + particlesDL lam c r μ x
    ContDiffOn ℝ ∞ φ (exteriorDomain c r none) ∧
      (∀ x ∈ exteriorDomain c r none, Δ φ x = lam ^ 2 * φ x) ∧
      Tendsto φ (Filter.cocompact ℝ³) (𝓝 0) ∧
      ∀ k (u : S²), Tendsto (fun t : ℝ ↦ φ (c k + (t * r k) • (u : ℝ³))) (𝓝[>] 1)
        (𝓝 (g (c k + r k • (u : ℝ³)))) := by
  intro φ
  have hr : ∀ i, 0 ≤ r i := fun i ↦ ((isDisjointParticles_iff.mp hdisj).1 i).le
  have hsub := exteriorDomain_subset_compl_unionSurfaces c r none
  have hsl_cd := (contDiffOn_particlesSL lam c hr hμ).mono hsub
  have hdl_cd := (contDiffOn_particlesDL lam c hr hμ).mono hsub
  refine ⟨hsl_cd.add hdl_cd, fun x hx ↦ ?_, ?_, fun k u ↦ ?_⟩
  · have hopen := isOpen_exteriorDomain c r none
    have hsl_at : ContDiffAt ℝ 2 (particlesSL lam c r μ) x :=
      (hsl_cd.contDiffAt (hopen.mem_nhds hx)).of_le (by simp)
    have hdl_at : ContDiffAt ℝ 2 (particlesDL lam c r μ) x :=
      (hdl_cd.contDiffAt (hopen.mem_nhds hx)).of_le (by simp)
    have hnot : x ∉ unionSurfaces c r := hsub hx
    rw [show φ = particlesSL lam c r μ + particlesDL lam c r μ from rfl,
      hsl_at.laplacian_add hdl_at, laplacian_particlesSL lam c hr hμ hnot,
      laplacian_particlesDL lam c hr hμ hnot]
    dsimp [φ]; ring
  · simpa only [add_zero] using
      (tendsto_particlesSL_cocompact hlam c hr hμ).add
        (tendsto_particlesDL_cocompact hlam c hr hμ)
  · have hx0 : c k + r k • (u : ℝ³) ∈ unionSurfaces c r := by
      rw [unionSurfaces_def]
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      rw [particleSurface_def, Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (hr k), norm_eq_of_mem_sphere u, mul_one]
    have hlim := ((tendsto_particlesSL_nhds hlam hdisj hμ k u).mono_left nhdsWithin_le_nhds).add
      (tendsto_particlesDL_nhdsGT hlam hdisj hμ k u)
    have hlim_eq : particlesSL lam c r μ (c k + r k • (u : ℝ³)) +
        (particlesDL lam c r μ (c k + r k • (u : ℝ³)) + μ (c k + r k • (u : ℝ³)) / 2) =
        g (c k + r k • (u : ℝ³)) := by
      have hb := isDirichletBIE_iff.mp hbie (c k + r k • (u : ℝ³)) hx0
      linarith
    rwa [hlim_eq] at hlim

/-- Off-surface normal derivative formula for `SL_λ[σ] + DL_λ[μ]` (`Discretization.tex:78`). -/
theorem fderiv_particlesSL_add_DL_offSurface {M : ℕ} (lam : ℝ) (c : Fin M → ℝ³)
    {r : Fin M → ℝ} (hr : ∀ i, 0 ≤ r i) {σ μ : ℝ³ → ℝ}
    (hσ : ∀ i, ContinuousOn σ (particleSurface (c i) (r i)))
    (hμ : ∀ i, ContinuousOn μ (particleSurface (c i) (r i)))
    {x : ℝ³} (hx : x ∉ unionSurfaces c r) (νx : ℝ³) :
    fderiv ℝ (fun y ↦ particlesSL lam c r σ y + particlesDL lam c r μ y) x νx =
      particlesSL' lam c r σ x νx + particlesDL' lam c r μ x νx := by
  have hsl := fderiv_particlesSL lam c hr hσ hx νx
  have hdl := fderiv_particlesDL lam c hr hμ hx νx
  rw [show (fun y ↦ particlesSL lam c r σ y + particlesDL lam c r μ y) =
      particlesSL lam c r σ + particlesDL lam c r μ from rfl,
    fderiv_add hsl.1 hdl.1, add_apply, hsl.2, hdl.2]

/-- Exterior normal-derivative jump trace of `SL_λ[σ] + DL_λ[μ]` across `Γ_k`
(`Discretization.tex:82`): `(SL'_λ[σ] + HadDL'_λ[μ]) - (1/2) σ`. -/
theorem tendsto_fderiv_particlesSL_add_DL_nhdsGT {M : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {c : Fin M → ℝ³} {r : Fin M → ℝ} (hdisj : IsDisjointParticles c r) {σ μ : ℝ³ → ℝ}
    (hσ : ∀ i, ContinuousOn σ (particleSurface (c i) (r i)))
    (hμ : ∀ i, ContinuousOn μ (particleSurface (c i) (r i))) (k : Fin M) (u : S²)
    (hμ_cd : ContDiffAt ℝ 2 μ (c k + r k • (u : ℝ³))) :
    Tendsto (fun t : ℝ ↦ fderiv ℝ (fun y ↦ particlesSL lam c r σ y + particlesDL lam c r μ y)
        (c k + (t * r k) • (u : ℝ³)) (u : ℝ³)) (𝓝[>] 1)
      (𝓝 (particlesSL' lam c r σ (c k + r k • (u : ℝ³)) (u : ℝ³) +
        particlesHadDL' lam c r μ k (c k + r k • (u : ℝ³)) - σ (c k + r k • (u : ℝ³)) / 2)) := by
  have hr : ∀ i, 0 ≤ r i := fun i ↦ ((isDisjointParticles_iff.mp hdisj).1 i).le
  have hlim := (tendsto_particlesSL'_nhdsGT hlam hdisj hσ k u).add
    (tendsto_particlesDL'_nhdsGT_hadDL' hlam hdisj hμ k u hμ_cd)
  have hev : (fun t : ℝ ↦ fderiv ℝ (fun y ↦ particlesSL lam c r σ y + particlesDL lam c r μ y)
      (c k + (t * r k) • (u : ℝ³)) (u : ℝ³)) =ᶠ[𝓝[>] 1] fun t : ℝ ↦
      particlesSL' lam c r σ (c k + (t * r k) • (u : ℝ³)) (u : ℝ³) +
        particlesDL' lam c r μ (c k + (t * r k) • (u : ℝ³)) (u : ℝ³) := by
    have hnot : ∀ᶠ t : ℝ in 𝓝[>] 1,
        c k + (t * r k) • (u : ℝ³) ∉ unionSurfaces c r :=
      (ray_notMem_unionSurfaces_ne hdisj k u).filter_mono
        (nhdsWithin_mono 1 fun _ ht ↦ ne_of_gt ht)
    filter_upwards [hnot] with t ht
    exact fderiv_particlesSL_add_DL_offSurface lam c hr hσ hμ ht (u : ℝ³)
  have heq : (particlesSL' lam c r σ (c k + r k • (u : ℝ³)) (u : ℝ³) -
        σ (c k + r k • (u : ℝ³)) / 2) +
      particlesHadDL' lam c r μ k (c k + r k • (u : ℝ³)) =
      particlesSL' lam c r σ (c k + r k • (u : ℝ³)) (u : ℝ³) +
        particlesHadDL' lam c r μ k (c k + r k • (u : ℝ³)) - σ (c k + r k • (u : ℝ³)) / 2 := by
    ring
  rw [← heq]
  exact hlim.congr' hev.symm

/-- Interior normal-derivative jump trace of `SL_λ[σ] + DL_λ[μ]` across `Γ_k`
(`Bipolar.tex:74`): `(SL'_λ[σ] + HadDL'_λ[μ]) + (1/2) σ`. -/
theorem tendsto_fderiv_particlesSL_add_DL_nhdsLT {M : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {c : Fin M → ℝ³} {r : Fin M → ℝ} (hdisj : IsDisjointParticles c r) {σ μ : ℝ³ → ℝ}
    (hσ : ∀ i, ContinuousOn σ (particleSurface (c i) (r i)))
    (hμ : ∀ i, ContinuousOn μ (particleSurface (c i) (r i))) (k : Fin M) (u : S²)
    (hμ_cd : ContDiffAt ℝ 2 μ (c k + r k • (u : ℝ³))) :
    Tendsto (fun t : ℝ ↦ fderiv ℝ (fun y ↦ particlesSL lam c r σ y + particlesDL lam c r μ y)
        (c k + (t * r k) • (u : ℝ³)) (u : ℝ³)) (𝓝[<] 1)
      (𝓝 (particlesSL' lam c r σ (c k + r k • (u : ℝ³)) (u : ℝ³) +
        particlesHadDL' lam c r μ k (c k + r k • (u : ℝ³)) + σ (c k + r k • (u : ℝ³)) / 2)) := by
  have hr : ∀ i, 0 ≤ r i := fun i ↦ ((isDisjointParticles_iff.mp hdisj).1 i).le
  have hlim := (tendsto_particlesSL'_nhdsLT hlam hdisj hσ k u).add
    (tendsto_particlesDL'_nhdsLT_hadDL' hlam hdisj hμ k u hμ_cd)
  have hev : (fun t : ℝ ↦ fderiv ℝ (fun y ↦ particlesSL lam c r σ y + particlesDL lam c r μ y)
      (c k + (t * r k) • (u : ℝ³)) (u : ℝ³)) =ᶠ[𝓝[<] 1] fun t : ℝ ↦
      particlesSL' lam c r σ (c k + (t * r k) • (u : ℝ³)) (u : ℝ³) +
        particlesDL' lam c r μ (c k + (t * r k) • (u : ℝ³)) (u : ℝ³) := by
    have hnot : ∀ᶠ t : ℝ in 𝓝[<] 1,
        c k + (t * r k) • (u : ℝ³) ∉ unionSurfaces c r :=
      (ray_notMem_unionSurfaces_ne hdisj k u).filter_mono
        (nhdsWithin_mono 1 fun _ ht ↦ ne_of_lt ht)
    filter_upwards [hnot] with t ht
    exact fderiv_particlesSL_add_DL_offSurface lam c hr hσ hμ ht (u : ℝ³)
  have heq : (particlesSL' lam c r σ (c k + r k • (u : ℝ³)) (u : ℝ³) +
        σ (c k + r k • (u : ℝ³)) / 2) +
      particlesHadDL' lam c r μ k (c k + r k • (u : ℝ³)) =
      particlesSL' lam c r σ (c k + r k • (u : ℝ³)) (u : ℝ³) +
        particlesHadDL' lam c r μ k (c k + r k • (u : ℝ³)) + σ (c k + r k • (u : ℝ³)) / 2 := by
    ring
  rw [← heq]
  exact hlim.congr' hev.symm

end MultiParticleJumps

end Papers.arxiv_2104_14068

end
