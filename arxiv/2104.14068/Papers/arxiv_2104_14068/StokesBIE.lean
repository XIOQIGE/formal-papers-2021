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

public import Papers.arxiv_2104_14068.StokesEnclosing

/-!
# Soundness of the Phoretic Stokes Second-Kind Boundary Integral System

Proves Power–Miranda elimination of the shell completion flux
(`shellCompletionV_eq_zero_of_phoreticStokesBIEOp`), enclosing-sphere separation geometry
(`exists_enclosing_sphere_radius`), and full PDE, boundary-trace, and enclosing-sphere
force/torque soundness of `StokesBIEsystem_Phoretic` (`stokesBIEsystem_Phoretic_solves_interior`,
`stokesBIEsystem_Phoretic_solves_interior_of_phoreticSlip`) for `arXiv:2104.14068v1`, Section 6.2
(`eq:governing`, `eq:Phoretic_u`, `StokesBIEsystem_Phoretic`).
-/

public section

noncomputable section

namespace Papers.arxiv_2104_14068

open Filter InnerProductGeometry InnerProductSpace MeasureTheory Metric Set TauCeti TauCeti.PDE
open scoped ContDiff Real RealInnerProductSpace Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private lemma integrable_toSphere_of_continuous_sb {F : Type*} [NormedAddCommGroup F]
    {f : S² → F} (hf : Continuous f) : Integrable f (volume : Measure ℝ³).toSphere :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma continuous_on_sphere_param_sb {F : Type*} [TopologicalSpace F] (c : ℝ³)
    {r : ℝ} (hr : 0 ≤ r) {f : ℝ³ → F} (hf : ContinuousOn f (Metric.sphere c r)) :
    Continuous (fun z : S² ↦ f (c + r • (z : ℝ³))) :=
  hf.comp_continuous (continuous_const.add (continuous_subtype_val.const_smul r)) fun z ↦ by
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr, norm_eq_of_mem_sphere z, mul_one]

private def sbSphereMap (c : ℝ³) (r : ℝ) (z : S²) : ℝ³ := c + r • (z : ℝ³)

private lemma sbSphereMap_mem_sphere (c : ℝ³) {r : ℝ} (hr : 0 ≤ r) (z : S²) :
    sbSphereMap c r z ∈ Metric.sphere c r := by
  rw [Metric.mem_sphere, dist_eq_norm, sbSphereMap, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hr, norm_eq_of_mem_sphere z, mul_one]

private lemma integrable_and_integral_finset_sum_sb {α ι F : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) {f : ι → α → F}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨ih_int, ih_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_int := hf a (Finset.mem_insert_self a s)
    simp only [Finset.sum_insert ha]
    exact ⟨ha_int.add ih_int, by rw [integral_add ha_int ih_int, ih_eq]⟩

private lemma integral_finset_sum_sb {α ι F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) {f : ι → α → F}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ :=
  (integrable_and_integral_finset_sum_sb s hf).2

private lemma tendsto_finset_sum_sb {ι α F : Type*} [AddCommMonoid F] [TopologicalSpace F]
    [ContinuousAdd F] (s : Finset ι) {f : ι → α → F} {l : Filter α} {b : ι → F}
    (hf : ∀ i ∈ s, Tendsto (fun x ↦ f i x) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma cauchyStress_add_sb {u₁ u₂ : ℝ³ → ℝ³} {p₁ p₂ : ℝ³ → ℝ} {x : ℝ³}
    (hu₁ : DifferentiableAt ℝ u₁ x) (hu₂ : DifferentiableAt ℝ u₂ x) :
    cauchyStress 1 (u₁ + u₂) (p₁ + p₂) x = cauchyStress 1 u₁ p₁ x + cauchyStress 1 u₂ p₂ x := by
  ext v i
  simp only [add_apply, cauchyStress_apply, one_smul, Pi.add_apply, fderiv_add hu₁ hu₂,
    map_add, add_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  ring

private lemma isHomogeneousStokesOn_finset_sum_sb {ι : Type*} (s : Finset ι) {Ω : Set ℝ³}
    (hΩ : IsOpen Ω) {ν : ℝ} {u : ι → ℝ³ → ℝ³} {p : ι → ℝ³ → ℝ}
    (hst : ∀ i ∈ s, IsHomogeneousStokesOn Ω ν (u i) (p i)) :
    IsHomogeneousStokesOn Ω ν (fun x ↦ ∑ i ∈ s, u i x) (fun x ↦ ∑ i ∈ s, p i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using TauCeti.PDE.isHomogeneousStokesOn_const Ω ν 0 0
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have h1 := hst a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hst i (Finset.mem_insert_of_mem hi)
    have had := (isHomogeneousStokesOn_iff.mp h1).add hΩ (isHomogeneousStokesOn_iff.mp h2)
    rw [add_zero] at had
    exact isHomogeneousStokesOn_iff.mpr had

/-! ### Power–Miranda Completion Elimination and Phoretic Stokes BIE Soundness -/

section PhoreticBIESoundness

private lemma integrable_unitStokesDL_inner_sb {μ : ℝ³ → ℝ³}
    (hμ : ContinuousOn μ (Metric.sphere (0 : ℝ³) 1)) :
    Integrable (fun x : S² ↦ ⟪sphereStokesDL 0 1 μ (x : ℝ³), (x : ℝ³)⟫_ℝ)
      (volume : Measure ℝ³).toSphere := by
  have hμc : Continuous fun y : S² ↦ μ (y : ℝ³) :=
    continuousOn_iff_continuous_domRestrict.mp hμ
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hμc.continuousOn
  let K : S² → S² → ℝ := fun x y ↦
    (3 / (16 * Real.pi)) * (‖(x : ℝ³) - (y : ℝ³)‖⁻¹ * ⟪(x : ℝ³) - (y : ℝ³), μ (y : ℝ³)⟫_ℝ)
  have hker : ∀ x y : S²,
      ⟪stressletKernel (x : ℝ³) (y : ℝ³) (particleNormal 0 1 (y : ℝ³)) (μ (y : ℝ³)),
          (x : ℝ³)⟫_ℝ = K x y := fun x y ↦ by
    rw [stressletKernel_def, particleNormal_def, sub_zero, inv_one, one_smul, real_inner_smul_left]
    by_cases hxy : (x : ℝ³) = (y : ℝ³)
    · simp [hxy, K]
    · have hdp : 0 < ‖(x : ℝ³) - (y : ℝ³)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hq := norm_sub_sq_real (x : ℝ³) (y : ℝ³)
      rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y] at hq
      have hix : ⟪(x : ℝ³) - (y : ℝ³), (x : ℝ³)⟫_ℝ = (1 / 2 : ℝ) * ‖(x : ℝ³) - (y : ℝ³)‖ ^ 2 := by
        rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x]
        linarith [real_inner_comm (x : ℝ³) (y : ℝ³)]
      have hiy : ⟪(x : ℝ³) - (y : ℝ³), (y : ℝ³)⟫_ℝ = -(1 / 2 : ℝ) * ‖(x : ℝ³) - (y : ℝ³)‖ ^ 2 := by
        rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere y]; linarith
      have hrp : ‖(x : ℝ³) - (y : ℝ³)‖ ^ (-5 : ℝ) * ‖(x : ℝ³) - (y : ℝ³)‖ ^ 2 *
          ‖(x : ℝ³) - (y : ℝ³)‖ ^ 2 = ‖(x : ℝ³) - (y : ℝ³)‖⁻¹ := by
        rw [Real.rpow_neg hdp.le, Real.rpow_ofNat]; field_simp [hdp.ne']
      dsimp only [K]; rw [hiy, hix]
      calc -(3 / (4 * Real.pi)) * ‖(x : ℝ³) - (y : ℝ³)‖ ^ (-5 : ℝ) *
              (-(1 / 2 : ℝ) * ‖(x : ℝ³) - (y : ℝ³)‖ ^ 2) * ⟪(x : ℝ³) - (y : ℝ³), μ (y : ℝ³)⟫_ℝ *
              ((1 / 2 : ℝ) * ‖(x : ℝ³) - (y : ℝ³)‖ ^ 2)
          = (3 / (16 * Real.pi)) * ((‖(x : ℝ³) - (y : ℝ³)‖ ^ (-5 : ℝ) *
              ‖(x : ℝ³) - (y : ℝ³)‖ ^ 2 * ‖(x : ℝ³) - (y : ℝ³)‖ ^ 2) *
              ⟪(x : ℝ³) - (y : ℝ³), μ (y : ℝ³)⟫_ℝ) := by ring
        _ = (3 / (16 * Real.pi)) * (‖(x : ℝ³) - (y : ℝ³)‖⁻¹ *
              ⟪(x : ℝ³) - (y : ℝ³), μ (y : ℝ³)⟫_ℝ) := by rw [hrp]
  have hK_int : Integrable (Function.uncurry K)
      (((volume : Measure ℝ³).toSphere).prod ((volume : Measure ℝ³).toSphere)) := by
    have hm : Measurable (Function.uncurry K) := by
      have hsub : Measurable (fun p : S² × S² ↦ (p.1 : ℝ³) - (p.2 : ℝ³)) :=
        ((continuous_subtype_val.comp continuous_fst).sub
          (continuous_subtype_val.comp continuous_snd)).measurable
      have hinv : Measurable (fun p : S² × S² ↦ ‖(p.1 : ℝ³) - (p.2 : ℝ³)‖⁻¹) :=
        (hsub.norm).inv
      have hin : Measurable (fun p : S² × S² ↦ ⟪(p.1 : ℝ³) - (p.2 : ℝ³), μ (p.2 : ℝ³)⟫_ℝ) :=
        (((continuous_subtype_val.comp continuous_fst).sub
          (continuous_subtype_val.comp continuous_snd)).inner
          (hμc.comp continuous_snd)).measurable
      exact measurable_const.mul (hinv.mul hin)
    refine Integrable.of_bound hm.aestronglyMeasurable ((3 / (16 * Real.pi)) * max B 0)
      (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry, K]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 / (16 * Real.pi)),
      abs_mul, abs_inv, abs_norm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases hd : ‖(p.1 : ℝ³) - (p.2 : ℝ³)‖ = 0
    · simp [hd]
    · have hdp : 0 < ‖(p.1 : ℝ³) - (p.2 : ℝ³)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd)
      have hμ_bd : ‖μ (p.2 : ℝ³)‖ ≤ max B 0 := (hB p.2 (mem_univ _)).trans (le_max_left _ _)
      calc ‖(p.1 : ℝ³) - (p.2 : ℝ³)‖⁻¹ * |⟪(p.1 : ℝ³) - (p.2 : ℝ³), μ (p.2 : ℝ³)⟫_ℝ|
          ≤ ‖(p.1 : ℝ³) - (p.2 : ℝ³)‖⁻¹ * (‖(p.1 : ℝ³) - (p.2 : ℝ³)‖ * max B 0) :=
            mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left hμ_bd (norm_nonneg _))) (by positivity)
        _ = max B 0 := by field_simp [hdp.ne']
  have heq : (fun x : S² ↦ ⟪sphereStokesDL 0 1 μ (x : ℝ³), (x : ℝ³)⟫_ℝ) =
      fun x : S² ↦ ∫ y : S², K x y ∂(volume : Measure ℝ³).toSphere := by
    refine funext fun x ↦ ?_
    rw [sphereStokesDL_def, sphereIntegral_def, one_pow, one_smul]
    simp only [zero_add, one_smul]
    have hint := integrable_unitStokesDL_of_continuous hμ (x : ℝ³)
    have hcomm := ((innerSL ℝ (x : ℝ³)).integral_comp_comm hint).symm
    simp only [innerSL_apply_apply] at hcomm
    rw [real_inner_comm, hcomm]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [real_inner_comm]; exact hker x y
  rw [heq]; exact hK_int.integral_prod_left

private lemma integrable_sphereStokesDL_inner_normal (c₀ : ℝ³) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {μ : ℝ³ → ℝ³} (hμ : ContinuousOn μ (Metric.sphere c₀ r₀)) :
    Integrable (fun z : S² ↦ ⟪sphereStokesDL c₀ r₀ μ (c₀ + r₀ • (z : ℝ³)),
        particleNormal c₀ r₀ (c₀ + r₀ • (z : ℝ³))⟫_ℝ)
      (volume : Measure ℝ³).toSphere := by
  have hμc : ContinuousOn (fun z : ℝ³ ↦ μ (c₀ + r₀ • z)) (Metric.sphere (0 : ℝ³) 1) :=
    hμ.comp (continuous_const.add (continuous_id.const_smul r₀)).continuousOn fun z hz ↦ by
      rw [Metric.mem_sphere, dist_zero_right] at hz
      rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr₀.le, hz, mul_one]
  have heq : (fun z : S² ↦ ⟪sphereStokesDL c₀ r₀ μ (c₀ + r₀ • (z : ℝ³)),
      particleNormal c₀ r₀ (c₀ + r₀ • (z : ℝ³))⟫_ℝ) =
      fun z : S² ↦ ⟪sphereStokesDL 0 1 (fun w ↦ μ (c₀ + r₀ • w)) (z : ℝ³), (z : ℝ³)⟫_ℝ :=
    funext fun z ↦ by
      rw [sphereStokesDL_eq_unit c₀ hr₀, add_sub_cancel_left, smul_smul,
        inv_mul_cancel₀ hr₀.ne', one_smul, particleNormal_def, add_sub_cancel_left, smul_smul,
        inv_mul_cancel₀ hr₀.ne', one_smul]
  rw [heq]; exact integrable_unitStokesDL_inner_sb hμc

private lemma shellCompletionV_eq_zero_of_flux_zero {RInf : ℝ} (hRInf : 0 < RInf) {μInf : ℝ³ → ℝ³}
    (hS0 : sphereIntegral 0 RInf (fun y ↦ ⟪μInf y, particleNormal 0 RInf y⟫_ℝ) = 0) (x : ℝ³) :
    shellCompletionV RInf μInf x = 0 := by
  have heq : sphereIntegral 0 RInf (fun y ↦ ⟪μInf y, ‖y‖⁻¹ • y⟫_ℝ) =
      sphereIntegral 0 RInf (fun y ↦ ⟪μInf y, particleNormal 0 RInf y⟫_ℝ) := by
    rw [sphereIntegral_def, sphereIntegral_def]; congr 1
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    have hnorm : ‖(0 : ℝ³) + RInf • (z : ℝ³)‖ = RInf := by
      rw [zero_add, norm_smul, Real.norm_of_nonneg hRInf.le, norm_eq_of_mem_sphere z, mul_one]
    dsimp only; rw [hnorm, particleNormal_def, sub_zero]
  rw [shellCompletionV_def, heq, hS0, zero_smul, smul_zero]

/-- **Power–Miranda shell completion elimination (`phoretic.tex:88, 107-116`)**:
for any density pair `(μInf, μRB)` satisfying rows 1 and 2 of `StokesBIEsystem_Phoretic` where
every particle slip velocity has zero normal flux `∫_{Γ_k} u_slip · ν_k = 0`, the shell normal
flux `∫_{Γ_∞} μ_∞ · ν_∞` vanishes and `shellCompletionV RInf μInf = 0` identically. -/
theorem shellCompletionV_eq_zero_of_phoreticStokesBIEOp {M : ℕ} {c : Fin M → ℝ³} {r : Fin M → ℝ}
    {RInf : ℝ} (hS : IsParticleSuspension c r (some RInf)) {u_slip : Fin M → ℝ³ → ℝ³}
    {μInf μRB : ℝ³ → ℝ³} {v angVel : Fin M → ℝ³}
    (hμInf : ContinuousOn μInf (confiningShell (some RInf)))
    (hμRB : ∀ i, ContinuousOn μRB (particleSurface (c i) (r i)))
    (hrow1 : ∀ x ∈ confiningShell (some RInf),
      (phoreticStokesBIEOp c r RInf μInf μRB v angVel).1 x = 0)
    (hrow2 : ∀ k x, x ∈ particleSurface (c k) (r k) →
      (phoreticStokesBIEOp c r RInf μInf μRB v angVel).2.1 k x = u_slip k x)
    (hu_slip : ∀ k,
      sphereIntegral (c k) (r k) (fun x ↦ ⟪u_slip k x, particleNormal (c k) (r k) x⟫_ℝ) = 0) :
    sphereIntegral 0 RInf (fun y ↦ ⟪μInf y, particleNormal 0 RInf y⟫_ℝ) = 0 ∧
      ∀ x : ℝ³, shellCompletionV RInf μInf x = 0 := by
  have hS_unp := isParticleSuspension_iff.mp hS
  have hr : ∀ i, 0 < r i := (isDisjointParticles_iff.mp hS_unp.1).1
  have hpair := (isDisjointParticles_iff.mp hS_unp.1).2
  obtain ⟨hRInf, hconf⟩ := (isConfinedParticles_some c r RInf).mp hS_unp.2
  have hμInf' : ContinuousOn μInf (Metric.sphere (0 : ℝ³) RInf) := by
    simpa [confiningShell_some] using hμInf
  have hμRB' : ∀ i, ContinuousOn μRB (Metric.sphere (c i) (r i)) := fun i ↦ by
    simpa [particleSurface_def] using hμRB i
  have hsh_cd : ContDiffOn ℝ ∞ (shellStokesDL RInf μInf) (Metric.sphere (0 : ℝ³) RInf)ᶜ := by
    have heq : shellStokesDL RInf μInf = sphereStokesDL 0 RInf μInf :=
      funext (shellStokesDL_eq_sphereStokesDL RInf μInf)
    rw [heq]; exact contDiffOn_sphereStokesDL 0 hRInf.le hμInf'
  have hsh_st : IsHomogeneousStokesOn (Metric.sphere (0 : ℝ³) RInf)ᶜ 1
      (shellStokesDL RInf μInf) (shellStokesDLPress RInf μInf) := by
    have hu : shellStokesDL RInf μInf = sphereStokesDL 0 RInf μInf :=
      funext (shellStokesDL_eq_sphereStokesDL RInf μInf)
    have hp : shellStokesDLPress RInf μInf = sphereStokesDLPress 0 RInf μInf :=
      funext (shellStokesDLPress_def RInf μInf)
    rw [hu, hp]; exact isHomogeneousStokesOn_sphereStokesDL 0 hRInf.le hμInf'
  have hIk : ∀ k : Fin M,
      sphereIntegral (c k) (r k) (fun y ↦ ⟪μRB y, particleNormal (c k) (r k) y⟫_ℝ) = 0 := by
    intro k
    let νk : ℝ³ → ℝ³ := particleNormal (c k) (r k)
    have hνk_cont : Continuous fun z : S² ↦ νk (c k + r k • (z : ℝ³)) := by
      have heq : (fun z : S² ↦ νk (c k + r k • (z : ℝ³))) = fun z : S² ↦ (z : ℝ³) :=
        funext fun z ↦ by
          simp [νk, particleNormal_def, add_sub_cancel_left, smul_smul,
            inv_mul_cancel₀ (hr k).ne']
      rw [heq]; exact continuous_subtype_val
    have hball_shell : Metric.closedBall (c k) (r k) ⊆ (Metric.sphere (0 : ℝ³) RInf)ᶜ :=
      fun x hx hmem ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm] at hx
        rw [Metric.mem_sphere, dist_zero_right] at hmem
        have hle : ‖x‖ ≤ ‖c k‖ + r k := by
          calc ‖x‖ = ‖(x - c k) + c k‖ := by abel_nf
            _ ≤ ‖x - c k‖ + ‖c k‖ := norm_add_le _ _
            _ ≤ r k + ‖c k‖ := add_le_add hx le_rfl
            _ = ‖c k‖ + r k := add_comm _ _
        linarith [hconf k]
    have hball_part : ∀ {j : Fin M}, j ≠ k →
        Metric.closedBall (c k) (r k) ⊆ (Metric.sphere (c j) (r j))ᶜ := fun {j} hjk x hx hm ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm] at hx
      rw [Metric.mem_sphere, dist_eq_norm] at hm
      have htri : ‖c j - c k‖ ≤ ‖x - c j‖ + ‖x - c k‖ := by
        have h := norm_sub_le_norm_sub_add_norm_sub (c j) x (c k)
        rwa [norm_sub_rev (c j) x] at h
      linarith [hpair hjk]
    have hball_cen : ∀ {j : Fin M}, j ≠ k →
        Metric.closedBall (c k) (r k) ⊆ ({c j}ᶜ : Set ℝ³) := fun {j} hjk x hx hm ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm] at hx
      rw [Set.mem_singleton_iff] at hm
      rw [hm] at hx
      linarith [hpair hjk, hr j]
    have ht1 : sphereIntegral (c k) (r k) (fun x ↦ ⟪shellStokesDL RInf μInf x, νk x⟫_ℝ) = 0 :=
      isHomogeneousStokesOn_ball_flux_eq_zero (hr k) isClosed_sphere.isOpen_compl hball_shell
        hsh_st
    have ht_dl_j : ∀ j : Fin M,
        sphereIntegral (c k) (r k) (fun x ↦ ⟪sphereStokesDL (c j) (r j) μRB x, νk x⟫_ℝ) =
          if j = k then
            -(1 / 2 : ℝ) * sphereIntegral (c k) (r k) (fun y ↦ ⟪μRB y, νk y⟫_ℝ)
          else 0 := fun j ↦ by
      by_cases hjk : j = k
      · subst hjk
        rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        exact sphereIntegral_sphereStokesDL_inner_normal (c j) (hr j) (hμRB' j)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hjk)]
        exact isHomogeneousStokesOn_ball_flux_eq_zero (hr k) isClosed_sphere.isOpen_compl
          (hball_part hjk) (isHomogeneousStokesOn_sphereStokesDL (c j) (hr j).le (hμRB' j))
    have ht_comp_j : ∀ j : Fin M,
        sphereIntegral (c k) (r k) (fun x ↦ ⟪particleCompletionV (c j) (r j) μRB x, νk x⟫_ℝ) =
          0 := fun j ↦ by
      by_cases hjk : j = k
      · subst hjk; exact sphereIntegral_particleCompletionV_inner_normal (c j) (r j) μRB (hr j)
      · exact isHomogeneousStokesOn_ball_flux_eq_zero (hr k) isOpen_ne (hball_cen hjk)
          (isHomogeneousStokesOn_particleCompletionV (c j) (r j) μRB)
    have ht_G : sphereIntegral (c k) (r k)
        (fun x ↦ ⟪stokesBIE_G c v angVel k x, νk x⟫_ℝ) = 0 := by
      have hpt : ∀ z : S²,
          ⟪stokesBIE_G c v angVel k (c k + r k • (z : ℝ³)), νk (c k + r k • (z : ℝ³))⟫_ℝ =
            ⟪v k, νk (c k + r k • (z : ℝ³))⟫_ℝ := fun z ↦ by
        rw [stokesBIE_G_def, inner_add_left, add_sub_cancel_left]
        have hν : νk (c k + r k • (z : ℝ³)) = (z : ℝ³) := by
          simp [νk, particleNormal_def, add_sub_cancel_left, smul_smul,
            inv_mul_cancel₀ (hr k).ne']
        rw [hν, InnerProductGeometry.cross3_smul_right, real_inner_smul_left,
          InnerProductGeometry.inner_cross3_right_self, mul_zero, add_zero]
      rw [sphereIntegral_def]
      simp_rw [hpt]
      have hid := sphereIntegral_inner_const_eq_zero (c k) (r k) (v k)
      rw [sphereIntegral_def] at hid
      exact hid
    have hi_sh : Integrable (fun z : S² ↦
        ⟪shellStokesDL RInf μInf (c k + r k • (z : ℝ³)), νk (c k + r k • (z : ℝ³))⟫_ℝ)
        (volume : Measure ℝ³).toSphere :=
      integrable_toSphere_of_continuous_sb ((continuous_on_sphere_param_sb (c k) (hr k).le
        (hsh_cd.continuousOn.mono fun x hx ↦
          hball_shell (Metric.sphere_subset_closedBall hx))).inner hνk_cont)
    have hi_μ : Integrable (fun z : S² ↦
        ⟪(-(1 / 2 : ℝ)) • μRB (c k + r k • (z : ℝ³)), νk (c k + r k • (z : ℝ³))⟫_ℝ)
        (volume : Measure ℝ³).toSphere :=
      integrable_toSphere_of_continuous_sb (((continuous_on_sphere_param_sb (c k) (hr k).le
        (hμRB' k)).const_smul (-(1 / 2 : ℝ))).inner hνk_cont)
    have hi_dl_j : ∀ j : Fin M, Integrable (fun z : S² ↦
        ⟪sphereStokesDL (c j) (r j) μRB (c k + r k • (z : ℝ³)),
          νk (c k + r k • (z : ℝ³))⟫_ℝ) (volume : Measure ℝ³).toSphere := fun j ↦ by
      by_cases hjk : j = k
      · subst hjk; exact integrable_sphereStokesDL_inner_normal (c j) (hr j) (hμRB' j)
      · exact integrable_toSphere_of_continuous_sb ((continuous_on_sphere_param_sb (c k) (hr k).le
          ((contDiffOn_sphereStokesDL (c j) (hr j).le (hμRB' j)).continuousOn.mono fun x hx ↦
            hball_part hjk (Metric.sphere_subset_closedBall hx))).inner hνk_cont)
    have hi_comp_j : ∀ j : Fin M, Integrable (fun z : S² ↦
        ⟪particleCompletionV (c j) (r j) μRB (c k + r k • (z : ℝ³)),
          νk (c k + r k • (z : ℝ³))⟫_ℝ) (volume : Measure ℝ³).toSphere := fun j ↦ by
      refine integrable_toSphere_of_continuous_sb ((continuous_on_sphere_param_sb (c k) (hr k).le
        ((contDiffOn_particleCompletionV (c j) (r j) μRB).continuousOn.mono fun x hx hm ↦ ?_)).inner
        hνk_cont)
      rw [Metric.mem_sphere, dist_eq_norm] at hx
      rw [Set.mem_singleton_iff] at hm
      by_cases hjk : j = k
      · subst hjk; rw [hm, sub_self, norm_zero] at hx; linarith [hr j]
      · exact hball_cen hjk (Metric.sphere_subset_closedBall hx) hm
    have hi_G : Integrable (fun z : S² ↦
        ⟪stokesBIE_G c v angVel k (c k + r k • (z : ℝ³)),
          νk (c k + r k • (z : ℝ³))⟫_ℝ) (volume : Measure ℝ³).toSphere := by
      refine integrable_toSphere_of_continuous_sb ?_
      have hcG : Continuous fun z : S² ↦
          stokesBIE_G c v angVel k (c k + r k • (z : ℝ³)) := by
        have heq : (fun z : S² ↦ stokesBIE_G c v angVel k (c k + r k • (z : ℝ³))) =
            fun z : S² ↦ v k + r k •
              WithLp.toLp 2 (crossProduct (angVel k).ofLp (z : ℝ³).ofLp) :=
          funext fun z ↦ by
            rw [stokesBIE_G_def, add_sub_cancel_left, InnerProductGeometry.cross3_smul_right,
              InnerProductGeometry.cross3_def]
        rw [heq]; fun_prop
      exact hcG.inner hνk_cont
    have hi_dl : Integrable (fun z : S² ↦
        ⟪stokesDL c r μRB (c k + r k • (z : ℝ³)), νk (c k + r k • (z : ℝ³))⟫_ℝ)
        (volume : Measure ℝ³).toSphere := by
      have heq : (fun z : S² ↦
          ⟪stokesDL c r μRB (c k + r k • (z : ℝ³)), νk (c k + r k • (z : ℝ³))⟫_ℝ) =
          fun z : S² ↦ ∑ j : Fin M,
            ⟪sphereStokesDL (c j) (r j) μRB (c k + r k • (z : ℝ³)),
              νk (c k + r k • (z : ℝ³))⟫_ℝ :=
        funext fun z ↦ by rw [stokesDL_eq_sum_sphereStokesDL, sum_inner]
      rw [heq]
      exact (integrable_and_integral_finset_sum_sb Finset.univ fun j _ ↦ hi_dl_j j).1
    have hi_comp : Integrable (fun z : S² ↦
        ⟪∑ j : Fin M, particleCompletionV (c j) (r j) μRB (c k + r k • (z : ℝ³)),
          νk (c k + r k • (z : ℝ³))⟫_ℝ) (volume : Measure ℝ³).toSphere := by
      have heq : (fun z : S² ↦
          ⟪∑ j : Fin M, particleCompletionV (c j) (r j) μRB (c k + r k • (z : ℝ³)),
            νk (c k + r k • (z : ℝ³))⟫_ℝ) =
          fun z : S² ↦ ∑ j : Fin M,
            ⟪particleCompletionV (c j) (r j) μRB (c k + r k • (z : ℝ³)),
              νk (c k + r k • (z : ℝ³))⟫_ℝ :=
        funext fun z ↦ by rw [sum_inner]
      rw [heq]
      exact (integrable_and_integral_finset_sum_sb Finset.univ fun j _ ↦ hi_comp_j j).1
    have hpt_row : ∀ z : S²,
        ⟪u_slip k (c k + r k • (z : ℝ³)), νk (c k + r k • (z : ℝ³))⟫_ℝ =
          (⟪shellStokesDL RInf μInf (c k + r k • (z : ℝ³)), νk (c k + r k • (z : ℝ³))⟫_ℝ +
            ⟪(-(1 / 2 : ℝ)) • μRB (c k + r k • (z : ℝ³)), νk (c k + r k • (z : ℝ³))⟫_ℝ +
            ⟪stokesDL c r μRB (c k + r k • (z : ℝ³)), νk (c k + r k • (z : ℝ³))⟫_ℝ +
            ⟪∑ j : Fin M, particleCompletionV (c j) (r j) μRB (c k + r k • (z : ℝ³)),
              νk (c k + r k • (z : ℝ³))⟫_ℝ) -
          ⟪stokesBIE_G c v angVel k (c k + r k • (z : ℝ³)),
            νk (c k + r k • (z : ℝ³))⟫_ℝ := fun z ↦ by
      have hm : c k + r k • (z : ℝ³) ∈ particleSurface (c k) (r k) := by
        rw [particleSurface_def]; exact sbSphereMap_mem_sphere (c k) (hr k).le z
      have h2 := hrow2 k _ hm
      rw [phoreticStokesBIEOp_def] at h2
      dsimp only at h2
      rw [← h2, sub_eq_add_neg (b := stokesBIE_G _ _ _ _ _),
        sub_eq_add_neg (b := (1 / 2 : ℝ) • μRB _)]
      simp only [inner_add_left, inner_neg_left, neg_smul, sub_eq_add_neg]
    have hsum_int :
        sphereIntegral (c k) (r k) (fun x ↦ ⟪u_slip k x, νk x⟫_ℝ) =
          (sphereIntegral (c k) (r k) (fun x ↦ ⟪shellStokesDL RInf μInf x, νk x⟫_ℝ) +
            sphereIntegral (c k) (r k) (fun x ↦ ⟪(-(1 / 2 : ℝ)) • μRB x, νk x⟫_ℝ) +
            sphereIntegral (c k) (r k) (fun x ↦ ⟪stokesDL c r μRB x, νk x⟫_ℝ) +
            sphereIntegral (c k) (r k)
              (fun x ↦ ⟪∑ j : Fin M, particleCompletionV (c j) (r j) μRB x, νk x⟫_ℝ)) -
          sphereIntegral (c k) (r k) (fun x ↦ ⟪stokesBIE_G c v angVel k x, νk x⟫_ℝ) := by
      have hi12 : Integrable (fun z : S² ↦
          ⟪shellStokesDL RInf μInf (c k + r k • (z : ℝ³)), νk (c k + r k • (z : ℝ³))⟫_ℝ +
          ⟪(-(1 / 2 : ℝ)) • μRB (c k + r k • (z : ℝ³)), νk (c k + r k • (z : ℝ³))⟫_ℝ)
          (volume : Measure ℝ³).toSphere := hi_sh.add hi_μ
      have hi123 : Integrable (fun z : S² ↦
          (⟪shellStokesDL RInf μInf (c k + r k • (z : ℝ³)), νk (c k + r k • (z : ℝ³))⟫_ℝ +
            ⟪(-(1 / 2 : ℝ)) • μRB (c k + r k • (z : ℝ³)), νk (c k + r k • (z : ℝ³))⟫_ℝ) +
          ⟪stokesDL c r μRB (c k + r k • (z : ℝ³)), νk (c k + r k • (z : ℝ³))⟫_ℝ)
          (volume : Measure ℝ³).toSphere := hi12.add hi_dl
      have hi1234 : Integrable (fun z : S² ↦
          ((⟪shellStokesDL RInf μInf (c k + r k • (z : ℝ³)), νk (c k + r k • (z : ℝ³))⟫_ℝ +
            ⟪(-(1 / 2 : ℝ)) • μRB (c k + r k • (z : ℝ³)), νk (c k + r k • (z : ℝ³))⟫_ℝ) +
            ⟪stokesDL c r μRB (c k + r k • (z : ℝ³)), νk (c k + r k • (z : ℝ³))⟫_ℝ) +
          ⟪∑ j : Fin M, particleCompletionV (c j) (r j) μRB (c k + r k • (z : ℝ³)),
            νk (c k + r k • (z : ℝ³))⟫_ℝ) (volume : Measure ℝ³).toSphere := hi123.add hi_comp
      have hint : ∫ z : S², ⟪u_slip k (c k + r k • (z : ℝ³)), νk (c k + r k • (z : ℝ³))⟫_ℝ
          ∂(volume : Measure ℝ³).toSphere =
          ((∫ z : S², ⟪shellStokesDL RInf μInf (c k + r k • (z : ℝ³)),
              νk (c k + r k • (z : ℝ³))⟫_ℝ ∂(volume : Measure ℝ³).toSphere +
            ∫ z : S², ⟪(-(1 / 2 : ℝ)) • μRB (c k + r k • (z : ℝ³)),
              νk (c k + r k • (z : ℝ³))⟫_ℝ ∂(volume : Measure ℝ³).toSphere) +
            ∫ z : S², ⟪stokesDL c r μRB (c k + r k • (z : ℝ³)),
              νk (c k + r k • (z : ℝ³))⟫_ℝ ∂(volume : Measure ℝ³).toSphere +
            ∫ z : S², ⟪∑ j : Fin M, particleCompletionV (c j) (r j) μRB (c k + r k • (z : ℝ³)),
              νk (c k + r k • (z : ℝ³))⟫_ℝ ∂(volume : Measure ℝ³).toSphere) -
            ∫ z : S², ⟪stokesBIE_G c v angVel k (c k + r k • (z : ℝ³)),
              νk (c k + r k • (z : ℝ³))⟫_ℝ ∂(volume : Measure ℝ³).toSphere := by
        simp_rw [hpt_row]
        exact (integral_sub hi1234 hi_G).trans (by
          rw [integral_add hi123 hi_comp, integral_add hi12 hi_dl, integral_add hi_sh hi_μ])
      simp only [sphereIntegral_def, smul_eq_mul, hint]; ring
    have hμ_int : sphereIntegral (c k) (r k) (fun x ↦ ⟪(-(1 / 2 : ℝ)) • μRB x, νk x⟫_ℝ) =
        -(1 / 2 : ℝ) * sphereIntegral (c k) (r k) (fun y ↦ ⟪μRB y, νk y⟫_ℝ) := by
      simp only [sphereIntegral_def, real_inner_smul_left, integral_const_mul, smul_eq_mul]; ring
    have hdl_sum : sphereIntegral (c k) (r k) (fun x ↦ ⟪stokesDL c r μRB x, νk x⟫_ℝ) =
        -(1 / 2 : ℝ) * sphereIntegral (c k) (r k) (fun y ↦ ⟪μRB y, νk y⟫_ℝ) := by
      have heq : (fun z : S² ↦
          ⟪stokesDL c r μRB (c k + r k • (z : ℝ³)), νk (c k + r k • (z : ℝ³))⟫_ℝ) =
          fun z : S² ↦ ∑ j : Fin M,
            ⟪sphereStokesDL (c j) (r j) μRB (c k + r k • (z : ℝ³)),
              νk (c k + r k • (z : ℝ³))⟫_ℝ :=
        funext fun z ↦ by rw [stokesDL_eq_sum_sphereStokesDL, sum_inner]
      rw [sphereIntegral_def, heq,
        integral_finset_sum_sb Finset.univ fun j _ ↦ hi_dl_j j, smul_eq_mul, Finset.mul_sum]
      have hterm : ∀ j : Fin M,
          r k ^ 2 * ∫ z : S²,
            ⟪sphereStokesDL (c j) (r j) μRB (c k + r k • (z : ℝ³)),
              νk (c k + r k • (z : ℝ³))⟫_ℝ ∂(volume : Measure ℝ³).toSphere =
            if j = k then -(1 / 2 : ℝ) * sphereIntegral (c k) (r k) (fun y ↦ ⟪μRB y, νk y⟫_ℝ)
            else 0 := fun j ↦ by
        rw [← smul_eq_mul]
        have hid := ht_dl_j j
        rw [sphereIntegral_def] at hid
        exact hid
      simp_rw [hterm]; simp
    have hcomp_sum : sphereIntegral (c k) (r k)
          (fun x ↦ ⟪∑ j : Fin M, particleCompletionV (c j) (r j) μRB x, νk x⟫_ℝ) = 0 := by
      have heq : (fun z : S² ↦
          ⟪∑ j : Fin M, particleCompletionV (c j) (r j) μRB (c k + r k • (z : ℝ³)),
            νk (c k + r k • (z : ℝ³))⟫_ℝ) =
          fun z : S² ↦ ∑ j : Fin M,
            ⟪particleCompletionV (c j) (r j) μRB (c k + r k • (z : ℝ³)),
              νk (c k + r k • (z : ℝ³))⟫_ℝ :=
        funext fun z ↦ by rw [sum_inner]
      rw [sphereIntegral_def, heq,
        integral_finset_sum_sb Finset.univ fun j _ ↦ hi_comp_j j, smul_eq_mul, Finset.mul_sum]
      have hterm : ∀ j : Fin M,
          r k ^ 2 * ∫ z : S²,
            ⟪particleCompletionV (c j) (r j) μRB (c k + r k • (z : ℝ³)),
              νk (c k + r k • (z : ℝ³))⟫_ℝ ∂(volume : Measure ℝ³).toSphere = 0 := fun j ↦ by
        rw [← smul_eq_mul]
        have hid := ht_comp_j j
        rw [sphereIntegral_def] at hid
        exact hid
      simp_rw [hterm]; simp
    rw [hu_slip k, ht1, hμ_int, hdl_sum, hcomp_sum, ht_G] at hsum_int
    linarith
  let νInf : ℝ³ → ℝ³ := particleNormal 0 RInf
  have hνInf_cont : Continuous fun z : S² ↦ νInf (0 + RInf • (z : ℝ³)) := by
    have heq : (fun z : S² ↦ νInf (0 + RInf • (z : ℝ³))) = fun z : S² ↦ (z : ℝ³) :=
      funext fun z ↦ by
        simp [νInf, particleNormal_def, smul_smul, inv_mul_cancel₀ hRInf.ne']
    rw [heq]; exact continuous_subtype_val
  have hi1 : Integrable (fun z : S² ↦
      ⟪(1 / 2 : ℝ) • μInf (0 + RInf • (z : ℝ³)), νInf (0 + RInf • (z : ℝ³))⟫_ℝ)
      (volume : Measure ℝ³).toSphere :=
    integrable_toSphere_of_continuous_sb (((continuous_on_sphere_param_sb 0 hRInf.le
      hμInf').const_smul (1 / 2 : ℝ)).inner hνInf_cont)
  have hi2 : Integrable (fun z : S² ↦
      ⟪shellStokesDL RInf μInf (0 + RInf • (z : ℝ³)), νInf (0 + RInf • (z : ℝ³))⟫_ℝ)
      (volume : Measure ℝ³).toSphere := by
    have heq : (fun z : S² ↦
        ⟪shellStokesDL RInf μInf (0 + RInf • (z : ℝ³)), νInf (0 + RInf • (z : ℝ³))⟫_ℝ) =
        fun z : S² ↦ ⟪sphereStokesDL 0 RInf μInf (0 + RInf • (z : ℝ³)),
          particleNormal 0 RInf (0 + RInf • (z : ℝ³))⟫_ℝ :=
      funext fun z ↦ by rw [shellStokesDL_eq_sphereStokesDL]
    rw [heq]; exact integrable_sphereStokesDL_inner_normal 0 hRInf hμInf'
  have hi3 : Integrable (fun z : S² ↦
      ⟪shellCompletionV RInf μInf (0 + RInf • (z : ℝ³)), νInf (0 + RInf • (z : ℝ³))⟫_ℝ)
      (volume : Measure ℝ³).toSphere := by
    have heq : (fun z : S² ↦
        ⟪shellCompletionV RInf μInf (0 + RInf • (z : ℝ³)), νInf (0 + RInf • (z : ℝ³))⟫_ℝ) =
        fun _ ↦ (4 * Real.pi)⁻¹ * sphereIntegral 0 RInf (fun y ↦ ⟪μInf y, ‖y‖⁻¹ • y⟫_ℝ) :=
      funext fun z ↦ by
        have hnorm : ‖(0 : ℝ³) + RInf • (z : ℝ³)‖ = RInf := by
          rw [zero_add, norm_smul, Real.norm_of_nonneg hRInf.le, norm_eq_of_mem_sphere z, mul_one]
        have hν : νInf (RInf • (z : ℝ³)) = (z : ℝ³) := by
          simp [νInf, particleNormal_def, smul_smul, inv_mul_cancel₀ hRInf.ne']
        have hunit : RInf⁻¹ • (RInf • (z : ℝ³)) = (z : ℝ³) := by
          rw [smul_smul, inv_mul_cancel₀ hRInf.ne', one_smul]
        rw [shellCompletionV_def, hnorm, zero_add, hunit, hν, real_inner_smul_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere z, one_pow,
          mul_one]
    rw [heq]; exact integrable_toSphere_of_continuous_sb continuous_const
  have hi_dl_k : ∀ k : Fin M, Integrable (fun z : S² ↦
      ⟪sphereStokesDL (c k) (r k) μRB (0 + RInf • (z : ℝ³)),
        νInf (0 + RInf • (z : ℝ³))⟫_ℝ) (volume : Measure ℝ³).toSphere := fun k ↦ by
    refine integrable_toSphere_of_continuous_sb ((continuous_on_sphere_param_sb 0 hRInf.le
      ((contDiffOn_sphereStokesDL (c k) (hr k).le (hμRB' k)).continuousOn.mono
        fun x hx hm ↦ ?_)).inner hνInf_cont)
    rw [Metric.mem_sphere, dist_zero_right] at hx
    rw [Metric.mem_sphere, dist_eq_norm] at hm
    have htri : ‖x‖ ≤ ‖x - c k‖ + ‖c k‖ := by
      calc ‖x‖ = ‖(x - c k) + c k‖ := by abel_nf
        _ ≤ ‖x - c k‖ + ‖c k‖ := norm_add_le _ _
    linarith [hconf k]
  have hi4 : Integrable (fun z : S² ↦
      ⟪stokesDL c r μRB (0 + RInf • (z : ℝ³)), νInf (0 + RInf • (z : ℝ³))⟫_ℝ)
      (volume : Measure ℝ³).toSphere := by
    have heq : (fun z : S² ↦
        ⟪stokesDL c r μRB (0 + RInf • (z : ℝ³)), νInf (0 + RInf • (z : ℝ³))⟫_ℝ) =
        fun z : S² ↦ ∑ k : Fin M,
          ⟪sphereStokesDL (c k) (r k) μRB (0 + RInf • (z : ℝ³)),
            νInf (0 + RInf • (z : ℝ³))⟫_ℝ :=
      funext fun z ↦ by rw [stokesDL_eq_sum_sphereStokesDL, sum_inner]
    rw [heq]; exact (integrable_and_integral_finset_sum_sb Finset.univ fun k _ ↦ hi_dl_k k).1
  have hi_comp_k : ∀ k : Fin M, Integrable (fun z : S² ↦
      ⟪particleCompletionV (c k) (r k) μRB (0 + RInf • (z : ℝ³)),
        νInf (0 + RInf • (z : ℝ³))⟫_ℝ) (volume : Measure ℝ³).toSphere := fun k ↦ by
    refine integrable_toSphere_of_continuous_sb ((continuous_on_sphere_param_sb 0 hRInf.le
      ((contDiffOn_particleCompletionV (c k) (r k) μRB).continuousOn.mono fun x hx hm ↦ ?_)).inner
      hνInf_cont)
    rw [Metric.mem_sphere, dist_zero_right] at hx
    rw [Set.mem_singleton_iff] at hm
    rw [hm] at hx; linarith [hconf k, hr k]
  have hi5 : Integrable (fun z : S² ↦
      ⟪∑ k : Fin M, particleCompletionV (c k) (r k) μRB (0 + RInf • (z : ℝ³)),
        νInf (0 + RInf • (z : ℝ³))⟫_ℝ) (volume : Measure ℝ³).toSphere := by
    have heq : (fun z : S² ↦
        ⟪∑ k : Fin M, particleCompletionV (c k) (r k) μRB (0 + RInf • (z : ℝ³)),
          νInf (0 + RInf • (z : ℝ³))⟫_ℝ) =
        fun z : S² ↦ ∑ k : Fin M,
          ⟪particleCompletionV (c k) (r k) μRB (0 + RInf • (z : ℝ³)),
            νInf (0 + RInf • (z : ℝ³))⟫_ℝ :=
      funext fun z ↦ by rw [sum_inner]
    rw [heq]; exact (integrable_and_integral_finset_sum_sb Finset.univ fun k _ ↦ hi_comp_k k).1
  have hrow1_pt : ∀ z : S²,
      ⟪(1 / 2 : ℝ) • μInf (0 + RInf • (z : ℝ³)), νInf (0 + RInf • (z : ℝ³))⟫_ℝ +
        ⟪shellStokesDL RInf μInf (0 + RInf • (z : ℝ³)), νInf (0 + RInf • (z : ℝ³))⟫_ℝ +
        ⟪shellCompletionV RInf μInf (0 + RInf • (z : ℝ³)), νInf (0 + RInf • (z : ℝ³))⟫_ℝ +
        ⟪stokesDL c r μRB (0 + RInf • (z : ℝ³)), νInf (0 + RInf • (z : ℝ³))⟫_ℝ +
        ⟪∑ k : Fin M, particleCompletionV (c k) (r k) μRB (0 + RInf • (z : ℝ³)),
          νInf (0 + RInf • (z : ℝ³))⟫_ℝ = 0 := fun z ↦ by
    have hm : 0 + RInf • (z : ℝ³) ∈ confiningShell (some RInf) := by
      rw [confiningShell_some]; exact sbSphereMap_mem_sphere 0 hRInf.le z
    have h1 := hrow1 _ hm
    rw [phoreticStokesBIEOp_def] at h1
    dsimp only at h1
    have h2 := congrArg (fun u ↦ ⟪u, νInf (0 + RInf • (z : ℝ³))⟫_ℝ) h1
    simpa only [inner_add_left, inner_zero_left] using h2
  have hsum1 :
      sphereIntegral 0 RInf (fun x ↦ ⟪(1 / 2 : ℝ) • μInf x, νInf x⟫_ℝ) +
        sphereIntegral 0 RInf (fun x ↦ ⟪shellStokesDL RInf μInf x, νInf x⟫_ℝ) +
        sphereIntegral 0 RInf (fun x ↦ ⟪shellCompletionV RInf μInf x, νInf x⟫_ℝ) +
        sphereIntegral 0 RInf (fun x ↦ ⟪stokesDL c r μRB x, νInf x⟫_ℝ) +
        sphereIntegral 0 RInf
          (fun x ↦ ⟪∑ k : Fin M, particleCompletionV (c k) (r k) μRB x, νInf x⟫_ℝ) = 0 := by
    have hi12 : Integrable (fun z : S² ↦
        ⟪(1 / 2 : ℝ) • μInf (0 + RInf • (z : ℝ³)), νInf (0 + RInf • (z : ℝ³))⟫_ℝ +
          ⟪shellStokesDL RInf μInf (0 + RInf • (z : ℝ³)), νInf (0 + RInf • (z : ℝ³))⟫_ℝ)
        (volume : Measure ℝ³).toSphere := hi1.add hi2
    have hi123 : Integrable (fun z : S² ↦
        (⟪(1 / 2 : ℝ) • μInf (0 + RInf • (z : ℝ³)), νInf (0 + RInf • (z : ℝ³))⟫_ℝ +
          ⟪shellStokesDL RInf μInf (0 + RInf • (z : ℝ³)), νInf (0 + RInf • (z : ℝ³))⟫_ℝ) +
          ⟪shellCompletionV RInf μInf (0 + RInf • (z : ℝ³)), νInf (0 + RInf • (z : ℝ³))⟫_ℝ)
        (volume : Measure ℝ³).toSphere := hi12.add hi3
    have hi1234 : Integrable (fun z : S² ↦
        ((⟪(1 / 2 : ℝ) • μInf (0 + RInf • (z : ℝ³)), νInf (0 + RInf • (z : ℝ³))⟫_ℝ +
          ⟪shellStokesDL RInf μInf (0 + RInf • (z : ℝ³)), νInf (0 + RInf • (z : ℝ³))⟫_ℝ) +
          ⟪shellCompletionV RInf μInf (0 + RInf • (z : ℝ³)), νInf (0 + RInf • (z : ℝ³))⟫_ℝ) +
          ⟪stokesDL c r μRB (0 + RInf • (z : ℝ³)), νInf (0 + RInf • (z : ℝ³))⟫_ℝ)
        (volume : Measure ℝ³).toSphere := hi123.add hi4
    have hz : ∫ z : S²,
        ((((⟪(1 / 2 : ℝ) • μInf (0 + RInf • (z : ℝ³)), νInf (0 + RInf • (z : ℝ³))⟫_ℝ +
          ⟪shellStokesDL RInf μInf (0 + RInf • (z : ℝ³)), νInf (0 + RInf • (z : ℝ³))⟫_ℝ) +
          ⟪shellCompletionV RInf μInf (0 + RInf • (z : ℝ³)), νInf (0 + RInf • (z : ℝ³))⟫_ℝ) +
          ⟪stokesDL c r μRB (0 + RInf • (z : ℝ³)), νInf (0 + RInf • (z : ℝ³))⟫_ℝ) +
          ⟪∑ k : Fin M, particleCompletionV (c k) (r k) μRB (0 + RInf • (z : ℝ³)),
            νInf (0 + RInf • (z : ℝ³))⟫_ℝ) ∂(volume : Measure ℝ³).toSphere = 0 := by
      simp_rw [hrow1_pt, integral_zero]
    rw [integral_add hi1234 hi5, integral_add hi123 hi4, integral_add hi12 hi3,
      integral_add hi1 hi2] at hz
    simp only [sphereIntegral_def, smul_eq_mul, ← mul_add, hz, mul_zero]
  set S : ℝ := sphereIntegral 0 RInf (fun y ↦ ⟪μInf y, νInf y⟫_ℝ)
  have ht1_val : sphereIntegral 0 RInf (fun x ↦ ⟪(1 / 2 : ℝ) • μInf x, νInf x⟫_ℝ) =
      (1 / 2 : ℝ) * S := by
    simp only [S, sphereIntegral_def, real_inner_smul_left, integral_const_mul, smul_eq_mul]; ring
  have ht2_val : sphereIntegral 0 RInf (fun x ↦ ⟪shellStokesDL RInf μInf x, νInf x⟫_ℝ) =
      -(1 / 2 : ℝ) * S := by
    have hsh := sphereIntegral_shellStokesDL_inner_normal hRInf hμInf
    have heq1 : sphereIntegral 0 RInf (fun x ↦ ⟪shellStokesDL RInf μInf x, νInf x⟫_ℝ) =
        sphereIntegral 0 RInf (fun x ↦ ⟪shellStokesDL RInf μInf x, RInf⁻¹ • x⟫_ℝ) := by
      simp [νInf, particleNormal_def, sub_zero]
    have heq2 : S = sphereIntegral 0 RInf (fun y ↦ ⟪μInf y, RInf⁻¹ • y⟫_ℝ) := by
      simp [S, νInf, particleNormal_def, sub_zero]
    rw [heq1, heq2, hsh]
  have ht3_val : sphereIntegral 0 RInf (fun x ↦ ⟪shellCompletionV RInf μInf x, νInf x⟫_ℝ) =
      RInf ^ 2 * S := by
    have hnorm_eq : sphereIntegral 0 RInf (fun y ↦ ⟪μInf y, ‖y‖⁻¹ • y⟫_ℝ) = S := by
      dsimp only [S]; rw [sphereIntegral_def, sphereIntegral_def]; congr 1
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      have hnorm : ‖(0 : ℝ³) + RInf • (z : ℝ³)‖ = RInf := by
        rw [zero_add, norm_smul, Real.norm_of_nonneg hRInf.le, norm_eq_of_mem_sphere z, mul_one]
      dsimp only [νInf]; rw [hnorm, particleNormal_def, sub_zero]
    have hpt : ∀ z : S²,
        ⟪shellCompletionV RInf μInf (0 + RInf • (z : ℝ³)), νInf (0 + RInf • (z : ℝ³))⟫_ℝ =
          (4 * Real.pi)⁻¹ * S := fun z ↦ by
      have hnorm : ‖(0 : ℝ³) + RInf • (z : ℝ³)‖ = RInf := by
        rw [zero_add, norm_smul, Real.norm_of_nonneg hRInf.le, norm_eq_of_mem_sphere z, mul_one]
      have hν : νInf (RInf • (z : ℝ³)) = (z : ℝ³) := by
        simp [νInf, particleNormal_def, smul_smul, inv_mul_cancel₀ hRInf.ne']
      have hunit : RInf⁻¹ • (RInf • (z : ℝ³)) = (z : ℝ³) := by
        rw [smul_smul, inv_mul_cancel₀ hRInf.ne', one_smul]
      rw [shellCompletionV_def, hnorm_eq, hnorm, zero_add, hunit, hν, real_inner_smul_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere z, one_pow,
        mul_one]
    rw [sphereIntegral_def]
    simp_rw [hpt, integral_const, Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin,
      ← TauCeti.PDE.unitSphereArea_def, TauCeti.PDE.unitSphereArea_three, smul_eq_mul]
    field_simp [Real.pi_ne_zero]
  have ht4_val : sphereIntegral 0 RInf (fun x ↦ ⟪stokesDL c r μRB x, νInf x⟫_ℝ) = 0 := by
    have heq : (fun z : S² ↦
        ⟪stokesDL c r μRB (0 + RInf • (z : ℝ³)), νInf (0 + RInf • (z : ℝ³))⟫_ℝ) =
        fun z : S² ↦ ∑ k : Fin M,
          ⟪sphereStokesDL (c k) (r k) μRB (0 + RInf • (z : ℝ³)),
            νInf (0 + RInf • (z : ℝ³))⟫_ℝ :=
      funext fun z ↦ by rw [stokesDL_eq_sum_sphereStokesDL, sum_inner]
    rw [sphereIntegral_def, heq, integral_finset_sum_sb Finset.univ fun k _ ↦ hi_dl_k k,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← smul_eq_mul]
    have hsep : ‖c k - 0‖ + r k < RInf := by simpa [sub_zero] using hconf k
    have hid := sphereIntegral_sphereStokesDL_enclosing_normal (c k) 0 (hr k) hsep (hμRB' k)
    rw [hIk k, neg_zero, sphereIntegral_def] at hid
    exact hid
  have ht5_val : sphereIntegral 0 RInf
      (fun x ↦ ⟪∑ k : Fin M, particleCompletionV (c k) (r k) μRB x, νInf x⟫_ℝ) = 0 := by
    have heq : (fun z : S² ↦
        ⟪∑ k : Fin M, particleCompletionV (c k) (r k) μRB (0 + RInf • (z : ℝ³)),
          νInf (0 + RInf • (z : ℝ³))⟫_ℝ) =
        fun z : S² ↦ ∑ k : Fin M,
          ⟪particleCompletionV (c k) (r k) μRB (0 + RInf • (z : ℝ³)),
            νInf (0 + RInf • (z : ℝ³))⟫_ℝ :=
      funext fun z ↦ by rw [sum_inner]
    rw [sphereIntegral_def, heq, integral_finset_sum_sb Finset.univ fun k _ ↦ hi_comp_k k,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← smul_eq_mul]
    have hsep : ‖c k - 0‖ + r k < RInf := by simpa [sub_zero] using hconf k
    have hsub : closure (eccentricAnnulus (c k) (r k) 0 RInf) ⊆ ({c k}ᶜ : Set ℝ³) :=
      fun x hx hm ↦ by
        rw [closure_eccentricAnnulus (hr k) hsep, Set.mem_ofPred_eq, hm, sub_self, norm_zero] at hx
        linarith [hr k]
    have hid := (isHomogeneousStokesOn_eccentricAnnulus_flux_eq (hr k) hsep isOpen_ne hsub
      (isHomogeneousStokesOn_particleCompletionV (c k) (r k) μRB)).trans
      (sphereIntegral_particleCompletionV_inner_normal (c k) (r k) μRB (hr k))
    rw [sphereIntegral_def] at hid
    exact hid
  rw [ht1_val, ht2_val, ht3_val, ht4_val, ht5_val] at hsum1
  have hR2S : RInf ^ 2 * S = 0 := by linarith
  have hS0 : S = 0 := (mul_eq_zero.mp hR2S).resolve_left (pow_ne_zero 2 hRInf.ne')
  exact ⟨hS0, fun x ↦ shellCompletionV_eq_zero_of_flux_zero hRInf hS0 x⟩

/-- Exists an enclosing radius `R_max > r k` such that every concentric sphere `S(c k, R')` with
`r k < R' < R_max` lies strictly inside `exteriorDomain c r (some RInf)` and strictly separates
particle `k` from all other particles and from `Γ_∞`. -/
theorem exists_enclosing_sphere_radius {M : ℕ} {c : Fin M → ℝ³} {r : Fin M → ℝ} {RInf : ℝ}
    (hS : IsParticleSuspension c r (some RInf)) (k : Fin M) :
    ∃ R_max : ℝ, r k < R_max ∧ ∀ R' ∈ Set.Ioo (r k) R_max,
      ‖c k‖ + R' < RInf ∧ (∀ j : Fin M, j ≠ k → r j + R' < ‖c j - c k‖) ∧
        Metric.sphere (c k) R' ⊆ exteriorDomain c r (some RInf) := by
  have hS_unp := isParticleSuspension_iff.mp hS
  have hpair := (isDisjointParticles_iff.mp hS_unp.1).2
  obtain ⟨_, hconf⟩ := (isConfinedParticles_some c r RInf).mp hS_unp.2
  let d : Fin M → ℝ := fun j ↦ if j = k then RInf - ‖c k‖ else ‖c j - c k‖ - r j
  have hd_gt : ∀ j : Fin M, r k < d j := fun j ↦ by
    by_cases hjk : j = k
    · subst hjk; dsimp [d]; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]; linarith [hconf j]
    · dsimp [d]; rw [ite_eq_right_of_eq_false _ _ (eq_false hjk)]; linarith [hpair hjk]
  let R_max : ℝ := Finset.univ.inf' ⟨k, Finset.mem_univ k⟩ d
  refine ⟨R_max, (Finset.lt_inf'_iff _).mpr fun j _ ↦ hd_gt j, fun R' hR' ↦ ?_⟩
  have hle : ∀ j : Fin M, R' < d j := fun j ↦
    lt_of_lt_of_le hR'.2 (Finset.inf'_le d (Finset.mem_univ j))
  have hc_inf : ‖c k‖ + R' < RInf := by
    have hdk := hle k; dsimp [d] at hdk; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hdk
    linarith
  have hc_other : ∀ j : Fin M, j ≠ k → r j + R' < ‖c j - c k‖ := fun j hjk ↦ by
    have hdj := hle j; dsimp [d] at hdj; rw [ite_eq_right_of_eq_false _ _ (eq_false hjk)] at hdj
    linarith
  refine ⟨hc_inf, hc_other, fun x hx ↦ ?_⟩
  rw [Metric.mem_sphere, dist_eq_norm] at hx
  rw [exteriorDomain_def, shellInterior_some, Set.mem_sdiff, Metric.mem_ball, dist_zero_right,
    Set.mem_iUnion]
  refine ⟨?_, ?_⟩
  · calc ‖x‖ = ‖(x - c k) + c k‖ := by abel_nf
      _ ≤ ‖x - c k‖ + ‖c k‖ := norm_add_le _ _
      _ = R' + ‖c k‖ := by rw [hx]
      _ < RInf := by linarith
  · rintro ⟨j, hj⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hj
    by_cases hjk : j = k
    · subst hjk; linarith [hR'.1]
    · have htri : ‖c j - c k‖ ≤ ‖x - c j‖ + ‖x - c k‖ := by
        have h := norm_sub_le_norm_sub_add_norm_sub (c j) x (c k)
        rwa [norm_sub_rev (c j) x] at h
      linarith [hc_other j hjk]

/-- **Phoretic Stokes BIE Soundness Theorem (`phoretic.tex:27-40, 79-119`,
`StokesBIEsystem_Phoretic`)**: for any continuous boundary densities `(μInf, μRB)` and rigid-body
kinematics `(v, angVel)` solving `StokesBIEsystem_Phoretic` where each slip datum has zero
normal flux `∫_{Γ_k} u_slip · ν_k = 0`, the velocity–pressure pair `(phoreticStokesAnsatz,
phoreticStokesAnsatzPress)` solves:
1. the homogeneous classical Stokes PDE on `exteriorDomain c r (some RInf)`,
2. the interior normal shell limit `0` on `Γ_∞` (`𝓝[<] 1`),
3. the exterior normal particle limit `u_slip k + v k + angVel k × (x - c k)` on `Γ_k` (`𝓝[>] 1`),
4. the exact hydrodynamic force `-(F k)` and torque `-(T k)` balances across every sufficiently
   close enclosing sphere `S(c k, R')` (`R' ∈ Ioo (r k) R_max`, and hence as `R' → (r k)⁺`). -/
theorem stokesBIEsystem_Phoretic_solves_interior {M : ℕ} {c : Fin M → ℝ³} {r : Fin M → ℝ}
    {RInf : ℝ} (hS : IsParticleSuspension c r (some RInf)) {u_slip : Fin M → ℝ³ → ℝ³}
    {F T : Fin M → ℝ³} {μInf μRB : ℝ³ → ℝ³} {v angVel : Fin M → ℝ³}
    (hμInf : ContinuousOn μInf (confiningShell (some RInf)))
    (hμRB : ∀ i, ContinuousOn μRB (particleSurface (c i) (r i)))
    (hu_slip : ∀ k,
      sphereIntegral (c k) (r k) (fun x ↦ ⟪u_slip k x, particleNormal (c k) (r k) x⟫_ℝ) = 0)
    (hbie : StokesBIEsystem_Phoretic c r RInf u_slip F T μInf μRB v angVel) :
    let u : ℝ³ → ℝ³ := phoreticStokesAnsatz c r RInf μInf μRB
    let p : ℝ³ → ℝ := phoreticStokesAnsatzPress c r RInf μInf μRB
    TauCeti.PDE.IsHomogeneousStokesOn (exteriorDomain c r (some RInf)) 1 u p ∧
      (∀ z : S², Tendsto (fun t : ℝ ↦ u ((t * RInf) • (z : ℝ³))) (𝓝[<] 1) (𝓝 0)) ∧
      (∀ k (z : S²),
        Tendsto (fun t : ℝ ↦ u (c k + (t * r k) • (z : ℝ³))) (𝓝[>] 1)
          (𝓝 (u_slip k (c k + r k • (z : ℝ³)) + v k +
            cross3 (angVel k) (r k • (z : ℝ³))))) ∧
      (∀ k : Fin M, ∃ R_max : ℝ, r k < R_max ∧ ∀ R' ∈ Set.Ioo (r k) R_max,
        Metric.sphere (c k) R' ⊆ exteriorDomain c r (some RInf) ∧
          netForce (cauchyStress 1 u p) (c k) R' = -(F k) ∧
          netTorque (cauchyStress 1 u p) (c k) R' = -(T k)) := by
  intro u p
  have hS_unp := isParticleSuspension_iff.mp hS
  have hdisj := hS_unp.1
  have hr : ∀ i, 0 < r i := (isDisjointParticles_iff.mp hdisj).1
  have hpair := (isDisjointParticles_iff.mp hdisj).2
  obtain ⟨hRInf, hconf⟩ := (isConfinedParticles_some c r RInf).mp hS_unp.2
  rw [stokesBIEsystem_Phoretic_def] at hbie
  obtain ⟨_, hshellV0⟩ :=
    shellCompletionV_eq_zero_of_phoreticStokesBIEOp hS hμInf hμRB hbie.1 hbie.2.1 hu_slip
  refine ⟨isHomogeneousStokesOn_phoreticStokesAnsatz hS hμInf hμRB, ?_, ?_, ?_⟩
  · intro z
    let x : ℝ³ := RInf • (z : ℝ³)
    have hx_mem : x ∈ confiningShell (some RInf) := by
      rw [confiningShell_some, Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg hRInf.le, norm_eq_of_mem_sphere z, mul_one]
    have hx_not : x ∉ unionSurfaces c r := fun hm ↦ by
      rw [unionSurfaces_def, Set.mem_iUnion] at hm
      obtain ⟨k, hk⟩ := hm
      rw [particleSurface_def, Metric.mem_sphere, dist_eq_norm] at hk
      have hxnorm : ‖x‖ = RInf := by
        dsimp [x]; rw [norm_smul, Real.norm_of_nonneg hRInf.le, norm_eq_of_mem_sphere z, mul_one]
      have hle : ‖x‖ ≤ ‖x - c k‖ + ‖c k‖ := by
        calc ‖x‖ = ‖(x - c k) + c k‖ := by abel_nf
          _ ≤ ‖x - c k‖ + ‖c k‖ := norm_add_le _ _
      linarith [hconf k]
    have hx_ne : ∀ k : Fin M, x ≠ c k := fun k hxk ↦ by
      have hxnorm : ‖x‖ = RInf := by
        dsimp [x]; rw [norm_smul, Real.norm_of_nonneg hRInf.le, norm_eq_of_mem_sphere z, mul_one]
      rw [hxk] at hxnorm
      linarith [hconf k, hr k]
    have hcont_ray : ContinuousAt (fun t : ℝ ↦ (t * RInf) • (z : ℝ³)) 1 :=
      ((continuous_id.mul continuous_const).smul continuous_const).continuousAt
    have hray : Tendsto (fun t : ℝ ↦ (t * RInf) • (z : ℝ³)) (𝓝 1) (𝓝 x) := by
      simpa only [one_mul] using hcont_ray.tendsto
    have h1 := tendsto_shellStokesDL_nhdsLT hRInf hμInf z
    have h2 : Tendsto (fun t : ℝ ↦ stokesDL c r μRB ((t * RInf) • (z : ℝ³))) (𝓝[<] 1)
        (𝓝 (stokesDL c r μRB x)) :=
      ((tendsto_stokesDL_of_notMem (fun i ↦ (hr i).le) hμRB hx_not).comp hray).mono_left
        (nhdsWithin_le_nhds (s := Set.Iio 1))
    have h3 : Tendsto (fun t : ℝ ↦
          ∑ k : Fin M, particleCompletionV (c k) (r k) μRB ((t * RInf) • (z : ℝ³))) (𝓝[<] 1)
        (𝓝 (∑ k : Fin M, particleCompletionV (c k) (r k) μRB x)) :=
      tendsto_finset_sum_sb Finset.univ fun k _ ↦
        ((tendsto_particleCompletionV_of_ne (c k) (r k) μRB (hx_ne k)).comp hray).mono_left
          nhdsWithin_le_nhds
    have hcomb := (h1.add h2).add h3
    have hrow1 := hbie.1 x hx_mem
    rw [phoreticStokesBIEOp_def] at hrow1
    dsimp only at hrow1
    rw [hshellV0 x, add_zero] at hrow1
    have hlim_eq : (shellStokesDL RInf μInf x + (1 / 2 : ℝ) • μInf x) + stokesDL c r μRB x +
        ∑ k : Fin M, particleCompletionV (c k) (r k) μRB x = 0 := by
      simpa only [← add_assoc, add_comm (shellStokesDL RInf μInf x)] using hrow1
    have hfun : (fun t : ℝ ↦ shellStokesDL RInf μInf ((t * RInf) • (z : ℝ³)) +
        stokesDL c r μRB ((t * RInf) • (z : ℝ³)) +
        ∑ k : Fin M, particleCompletionV (c k) (r k) μRB ((t * RInf) • (z : ℝ³))) =
        fun t ↦ u ((t * RInf) • (z : ℝ³)) := funext fun t ↦
      (phoreticStokesAnsatz_def c r RInf μInf μRB ((t * RInf) • (z : ℝ³))).symm
    rwa [hlim_eq, hfun] at hcomb
  · intro k z
    let x : ℝ³ := c k + r k • (z : ℝ³)
    have hx_mem : x ∈ particleSurface (c k) (r k) := by
      rw [particleSurface_def]; exact sbSphereMap_mem_sphere (c k) (hr k).le z
    have hx_not_sh : x ∉ confiningShell (some RInf) := fun hm ↦ by
      rw [confiningShell_some, Metric.mem_sphere, dist_zero_right] at hm
      have hxnorm : ‖x‖ ≤ ‖c k‖ + r k := by
        dsimp [x]
        calc ‖c k + r k • (z : ℝ³)‖ ≤ ‖c k‖ + ‖r k • (z : ℝ³)‖ := norm_add_le _ _
          _ = ‖c k‖ + r k := by
              rw [norm_smul, Real.norm_of_nonneg (hr k).le, norm_eq_of_mem_sphere z, mul_one]
      linarith [hconf k]
    have hx_ne : ∀ j : Fin M, x ≠ c j := fun j hxj ↦ by
      by_cases hjk : j = k
      · subst hjk
        have h0 : r j • (z : ℝ³) = 0 := by dsimp [x] at hxj; exact add_eq_left.mp hxj
        have hn := congrArg norm h0
        rw [norm_smul, Real.norm_of_nonneg (hr j).le, norm_eq_of_mem_sphere z, mul_one,
          norm_zero] at hn
        exact (hr j).ne' hn
      · have h1 := congrArg (fun q ↦ ‖q - c k‖) hxj
        dsimp only [x] at h1
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hr k).le,
          norm_eq_of_mem_sphere z, mul_one, norm_sub_rev] at h1
        rw [norm_sub_rev] at h1
        linarith [hpair hjk, hr j]
    have hcont_ray : ContinuousAt (fun t : ℝ ↦ c k + (t * r k) • (z : ℝ³)) 1 :=
      (continuous_const.add
        ((continuous_id.mul continuous_const).smul continuous_const)).continuousAt
    have hray : Tendsto (fun t : ℝ ↦ c k + (t * r k) • (z : ℝ³)) (𝓝 1) (𝓝 x) := by
      simpa only [one_mul] using hcont_ray.tendsto
    have h1 : Tendsto (fun t : ℝ ↦ shellStokesDL RInf μInf (c k + (t * r k) • (z : ℝ³))) (𝓝[>] 1)
        (𝓝 (shellStokesDL RInf μInf x)) :=
      ((tendsto_shellStokesDL_of_notMem hRInf.le hμInf hx_not_sh).comp hray).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 1))
    have h2 := tendsto_stokesDL_nhdsGT hdisj hμRB k z
    have h3 : Tendsto (fun t : ℝ ↦
          ∑ j : Fin M, particleCompletionV (c j) (r j) μRB (c k + (t * r k) • (z : ℝ³))) (𝓝[>] 1)
        (𝓝 (∑ j : Fin M, particleCompletionV (c j) (r j) μRB x)) :=
      tendsto_finset_sum_sb Finset.univ fun j _ ↦
        ((tendsto_particleCompletionV_of_ne (c j) (r j) μRB (hx_ne j)).comp hray).mono_left
          nhdsWithin_le_nhds
    have hcomb := (h1.add h2).add h3
    have hrow2 := hbie.2.1 k x hx_mem
    rw [phoreticStokesBIEOp_def] at hrow2
    dsimp only at hrow2
    rw [stokesBIE_G_def] at hrow2
    have hlim_eq : shellStokesDL RInf μInf x +
        (stokesDL c r μRB (c k + r k • (z : ℝ³)) - (1 / 2 : ℝ) • μRB (c k + r k • (z : ℝ³))) +
        ∑ j : Fin M, particleCompletionV (c j) (r j) μRB x =
        u_slip k (c k + r k • (z : ℝ³)) + v k + cross3 (angVel k) (r k • (z : ℝ³)) := by
      have hxsub : x - c k = r k • (z : ℝ³) := add_sub_cancel_left _ _
      rw [hxsub] at hrow2
      change _ = u_slip k x + v k + cross3 (angVel k) (r k • (z : ℝ³))
      rw [← hrow2]; change (shellStokesDL RInf μInf x + (stokesDL c r μRB x - (1 / 2 : ℝ) • μRB x) +
        ∑ j : Fin M, particleCompletionV (c j) (r j) μRB x) = _; abel
    have hfun : (fun t : ℝ ↦ shellStokesDL RInf μInf (c k + (t * r k) • (z : ℝ³)) +
        stokesDL c r μRB (c k + (t * r k) • (z : ℝ³)) +
        ∑ j : Fin M, particleCompletionV (c j) (r j) μRB (c k + (t * r k) • (z : ℝ³))) =
        fun t ↦ u (c k + (t * r k) • (z : ℝ³)) := funext fun t ↦
      (phoreticStokesAnsatz_def c r RInf μInf μRB (c k + (t * r k) • (z : ℝ³))).symm
    rwa [hlim_eq, hfun] at hcomb
  · intro k
    obtain ⟨R_max, hR_max, hprop⟩ := exists_enclosing_sphere_radius hS k
    refine ⟨R_max, hR_max, fun R' hR' ↦ ?_⟩
    obtain ⟨h_inf, h_other, h_sub⟩ := hprop R' hR'
    have hR'pos : 0 < R' := (hr k).trans hR'.1
    have hμInf' : ContinuousOn μInf (Metric.sphere (0 : ℝ³) RInf) := by
      simpa [confiningShell_some] using hμInf
    have hμRB' : ∀ i, ContinuousOn μRB (Metric.sphere (c i) (r i)) := fun i ↦ by
      simpa [particleSurface_def] using hμRB i
    let otherU : ℝ³ → ℝ³ := fun x ↦ shellStokesDL RInf μInf x +
      (∑ j ∈ Finset.univ.erase k, sphereStokesDL (c j) (r j) μRB x) +
      ∑ j ∈ Finset.univ.erase k, particleCompletionV (c j) (r j) μRB x
    let otherP : ℝ³ → ℝ := fun x ↦ shellStokesDLPress RInf μInf x +
      (∑ j ∈ Finset.univ.erase k, sphereStokesDLPress (c j) (r j) μRB x) +
      ∑ j ∈ Finset.univ.erase k, particleCompletionPress (c j) (r j) μRB x
    let W : Set ℝ³ := Metric.ball (0 : ℝ³) RInf ∩
      ⋂ j ∈ Finset.univ.erase k, (Metric.closedBall (c j) (r j))ᶜ
    have hW_open : IsOpen W :=
      Metric.isOpen_ball.inter
        (isOpen_biInter_finset fun _ _ ↦ Metric.isClosed_closedBall.isOpen_compl)
    have hW_ball : Metric.closedBall (c k) R' ⊆ W := fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm] at hx
      refine ⟨?_, Set.mem_iInter₂.mpr fun j hj hm ↦ ?_⟩
      · rw [Metric.mem_ball, dist_zero_right]
        calc ‖x‖ = ‖(x - c k) + c k‖ := by abel_nf
          _ ≤ ‖x - c k‖ + ‖c k‖ := norm_add_le _ _
          _ ≤ R' + ‖c k‖ := add_le_add hx le_rfl
          _ < RInf := by linarith
      · rw [Metric.mem_closedBall, dist_eq_norm] at hm
        have htri : ‖c j - c k‖ ≤ ‖x - c j‖ + ‖x - c k‖ := by
          have h := norm_sub_le_norm_sub_add_norm_sub (c j) x (c k)
          rwa [norm_sub_rev (c j) x] at h
        linarith [h_other j (Finset.ne_of_mem_erase hj)]
    have hW_sh : W ⊆ (Metric.sphere (0 : ℝ³) RInf)ᶜ := fun x hx hm ↦ by
      dsimp only [W] at hx
      rw [Set.mem_inter_iff, Metric.mem_ball, dist_zero_right] at hx
      rw [Metric.mem_sphere, dist_zero_right] at hm
      linarith [hx.1]
    have hW_part : ∀ {j : Fin M}, j ∈ Finset.univ.erase k →
        W ⊆ (Metric.sphere (c j) (r j))ᶜ := fun {j} hj x hx hm ↦
      (Set.mem_iInter₂.mp hx.2 j hj) (Metric.sphere_subset_closedBall hm)
    have hW_cen : ∀ {j : Fin M}, j ∈ Finset.univ.erase k → W ⊆ ({c j}ᶜ : Set ℝ³) :=
      fun {j} hj x hx hm ↦ (Set.mem_iInter₂.mp hx.2 j hj)
        (by rw [Set.mem_singleton_iff] at hm
            rw [Metric.mem_closedBall, dist_eq_norm, hm, sub_self, norm_zero]; exact (hr j).le)
    have hsh_st :
        IsHomogeneousStokesOn W 1 (shellStokesDL RInf μInf) (shellStokesDLPress RInf μInf) := by
      have hu : shellStokesDL RInf μInf = sphereStokesDL 0 RInf μInf :=
        funext (shellStokesDL_eq_sphereStokesDL RInf μInf)
      have hp : shellStokesDLPress RInf μInf = sphereStokesDLPress 0 RInf μInf :=
        funext (shellStokesDLPress_def RInf μInf)
      rw [hu, hp]
      exact (isHomogeneousStokesOn_sphereStokesDL 0 hRInf.le hμInf').mono hW_sh
    have hdl_st : IsHomogeneousStokesOn W 1
        (fun x ↦ ∑ j ∈ Finset.univ.erase k, sphereStokesDL (c j) (r j) μRB x)
        (fun x ↦ ∑ j ∈ Finset.univ.erase k, sphereStokesDLPress (c j) (r j) μRB x) :=
      isHomogeneousStokesOn_finset_sum_sb _ hW_open fun j hj ↦
        (isHomogeneousStokesOn_sphereStokesDL (c j) (hr j).le (hμRB' j)).mono (hW_part hj)
    have hcp_st : IsHomogeneousStokesOn W 1
        (fun x ↦ ∑ j ∈ Finset.univ.erase k, particleCompletionV (c j) (r j) μRB x)
        (fun x ↦ ∑ j ∈ Finset.univ.erase k, particleCompletionPress (c j) (r j) μRB x) :=
      isHomogeneousStokesOn_finset_sum_sb _ hW_open fun j hj ↦
        (isHomogeneousStokesOn_particleCompletionV (c j) (r j) μRB).mono (hW_cen hj)
    have hother_st : IsHomogeneousStokesOn W 1 otherU otherP := by
      have hcomb := ((isHomogeneousStokesOn_iff.mp hsh_st).add hW_open
        (isHomogeneousStokesOn_iff.mp hdl_st)).add hW_open (isHomogeneousStokesOn_iff.mp hcp_st)
      rw [add_zero, add_zero] at hcomb
      exact isHomogeneousStokesOn_iff.mpr hcomb
    have hu_split : u = sphereStokesDL (c k) (r k) μRB +
        (otherU + particleCompletionV (c k) (r k) μRB) := by
      ext x i
      rw [Pi.add_apply, Pi.add_apply, PiLp.add_apply, PiLp.add_apply]
      dsimp only [u, otherU]
      rw [phoreticStokesAnsatz_def, stokesDL_eq_sum_sphereStokesDL,
        ← Finset.add_sum_erase Finset.univ (fun j ↦ sphereStokesDL (c j) (r j) μRB x)
          (Finset.mem_univ k),
        ← Finset.add_sum_erase Finset.univ (fun j ↦ particleCompletionV (c j) (r j) μRB x)
          (Finset.mem_univ k)]
      simp only [PiLp.add_apply]; ring
    have hp_split : p = sphereStokesDLPress (c k) (r k) μRB +
        (otherP + particleCompletionPress (c k) (r k) μRB) := by
      ext x
      rw [Pi.add_apply, Pi.add_apply]
      dsimp only [p, otherP]
      rw [phoreticStokesAnsatzPress_def, stokesDLPress_def,
        ← Finset.add_sum_erase Finset.univ (fun j ↦ sphereStokesDLPress (c j) (r j) μRB x)
          (Finset.mem_univ k),
        ← Finset.add_sum_erase Finset.univ (fun j ↦ particleCompletionPress (c j) (r j) μRB x)
          (Finset.mem_univ k)]
      ring
    have hsep_kk : ‖c k - c k‖ + r k < R' := by simpa [sub_self, norm_zero] using hR'.1
    have hdl_st_k := isHomogeneousStokesOn_sphereStokesDL (c k) (hr k).le (hμRB' k)
    have hcp_st_k := isHomogeneousStokesOn_particleCompletionV (c k) (r k) μRB
    have hσ_split : ∀ x ∈ Metric.sphere (c k) R',
        cauchyStress 1 u p x =
          cauchyStress 1 (sphereStokesDL (c k) (r k) μRB) (sphereStokesDLPress (c k) (r k) μRB) x +
            (cauchyStress 1 otherU otherP x +
              cauchyStress 1 (particleCompletionV (c k) (r k) μRB)
                (particleCompletionPress (c k) (r k) μRB) x) := fun x hx ↦ by
      rw [Metric.mem_sphere, dist_eq_norm] at hx
      have hd1 : DifferentiableAt ℝ (sphereStokesDL (c k) (r k) μRB) x :=
        ((isHomogeneousStokesOn_iff.mp hdl_st_k).contDiffOn_vel.differentiableOn
          (by simp)).differentiableAt (isClosed_sphere.isOpen_compl.mem_nhds fun hm ↦ by
            rw [Metric.mem_sphere, dist_eq_norm, hx] at hm; linarith [hR'.1])
      have hd2 : DifferentiableAt ℝ otherU x :=
        ((isHomogeneousStokesOn_iff.mp hother_st).contDiffOn_vel.differentiableOn
          (by simp)).differentiableAt (hW_open.mem_nhds (hW_ball (Metric.sphere_subset_closedBall
            (by simpa [Metric.mem_sphere, dist_eq_norm] using hx))))
      have hd3 : DifferentiableAt ℝ (particleCompletionV (c k) (r k) μRB) x :=
        ((isHomogeneousStokesOn_iff.mp hcp_st_k).contDiffOn_vel.differentiableOn
          (by simp)).differentiableAt (isOpen_ne.mem_nhds fun h0 ↦ by
            rw [h0, sub_self, norm_zero] at hx; exact hR'pos.ne' hx.symm)
      rw [hu_split, hp_split, cauchyStress_add_sb hd1 (hd2.add hd3), cauchyStress_add_sb hd2 hd3]
    have hσ_cont_dl : Continuous fun z : S² ↦
        cauchyStress 1 (sphereStokesDL (c k) (r k) μRB) (sphereStokesDLPress (c k) (r k) μRB)
          (c k + R' • (z : ℝ³)) (particleNormal (c k) R' (c k + R' • (z : ℝ³))) := by
      have hcd := contDiffOn_cauchyStress_op isClosed_sphere.isOpen_compl hdl_st_k
      exact (continuous_on_sphere_param_sb (c k) hR'pos.le
        (hcd.continuousOn.mono fun x hx hm ↦ by
          rw [Metric.mem_sphere, dist_eq_norm] at hx hm; linarith [hR'.1])).clm_apply (by
        simp_rw [particleNormal_def, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hR'pos.ne',
          one_smul]; exact continuous_subtype_val)
    have hσ_cont_other : Continuous fun z : S² ↦
        cauchyStress 1 otherU otherP (c k + R' • (z : ℝ³))
          (particleNormal (c k) R' (c k + R' • (z : ℝ³))) := by
      have hcd := contDiffOn_cauchyStress_op hW_open hother_st
      exact (continuous_on_sphere_param_sb (c k) hR'pos.le
        (hcd.continuousOn.mono fun x hx ↦ hW_ball (Metric.sphere_subset_closedBall hx))).clm_apply
        (by
          simp_rw [particleNormal_def, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hR'pos.ne',
            one_smul]; exact continuous_subtype_val)
    have hσ_cont_cp : Continuous fun z : S² ↦
        cauchyStress 1 (particleCompletionV (c k) (r k) μRB)
          (particleCompletionPress (c k) (r k) μRB) (c k + R' • (z : ℝ³))
          (particleNormal (c k) R' (c k + R' • (z : ℝ³))) := by
      have hcd := contDiffOn_cauchyStress_op isOpen_ne hcp_st_k
      exact (continuous_on_sphere_param_sb (c k) hR'pos.le
        (hcd.continuousOn.mono fun x hx hm ↦ by
          rw [Metric.mem_sphere, dist_eq_norm] at hx
          rw [hm, sub_self, norm_zero] at hx; linarith [hR'pos])).clm_apply (by
        simp_rw [particleNormal_def, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hR'pos.ne',
          one_smul]; exact continuous_subtype_val)
    have hrow3 := hbie.2.2 k
    rw [phoreticStokesBIEOp_def] at hrow3
    dsimp only at hrow3
    rw [stokesBIE_H_def] at hrow3
    have hFk : sphereIntegral (c k) (r k) μRB = F k := congrArg Prod.fst hrow3
    have hTk : sphereIntegral (c k) (r k) (fun x ↦ cross3 (x - c k) (μRB x)) = T k :=
      congrArg Prod.snd hrow3
    refine ⟨h_sub, ?_, ?_⟩
    · rw [netForce_def, sphereIntegral_def]
      have hpt : ∀ z : S²,
          cauchyStress 1 u p (c k + R' • (z : ℝ³))
              (particleNormal (c k) R' (c k + R' • (z : ℝ³))) =
            cauchyStress 1 (sphereStokesDL (c k) (r k) μRB)
                (sphereStokesDLPress (c k) (r k) μRB) (c k + R' • (z : ℝ³))
                (particleNormal (c k) R' (c k + R' • (z : ℝ³))) +
              (cauchyStress 1 otherU otherP (c k + R' • (z : ℝ³))
                  (particleNormal (c k) R' (c k + R' • (z : ℝ³))) +
                cauchyStress 1 (particleCompletionV (c k) (r k) μRB)
                  (particleCompletionPress (c k) (r k) μRB) (c k + R' • (z : ℝ³))
                  (particleNormal (c k) R' (c k + R' • (z : ℝ³)))) := fun z ↦ by
        have hmem : c k + R' • (z : ℝ³) ∈ Metric.sphere (c k) R' :=
          sbSphereMap_mem_sphere (c k) hR'pos.le z
        rw [hσ_split _ hmem, add_apply, add_apply]
      simp_rw [hpt]
      have i1 := integrable_toSphere_of_continuous_sb hσ_cont_dl
      have i2 := integrable_toSphere_of_continuous_sb hσ_cont_other
      have i3 := integrable_toSphere_of_continuous_sb hσ_cont_cp
      have i23 : Integrable (fun z : S² ↦
          cauchyStress 1 otherU otherP (c k + R' • (z : ℝ³))
              (particleNormal (c k) R' (c k + R' • (z : ℝ³))) +
            cauchyStress 1 (particleCompletionV (c k) (r k) μRB)
              (particleCompletionPress (c k) (r k) μRB) (c k + R' • (z : ℝ³))
              (particleNormal (c k) R' (c k + R' • (z : ℝ³))))
          (volume : Measure ℝ³).toSphere := i2.add i3
      have h1 := netForce_sphereStokesDL_enclosing_sphere (c k) (c k) (hr k) hsep_kk (hμRB' k)
      rw [netForce_def, sphereIntegral_def] at h1
      have h2 := netForce_eq_zero_of_ball hR'pos hW_open hW_ball hother_st
      rw [netForce_def, sphereIntegral_def] at h2
      have h3 := netForce_particleCompletionV_sphere (c k) (r k) μRB hR'pos
      rw [netForce_def, sphereIntegral_def] at h3
      rw [integral_add i1 i23, integral_add i2 i3, smul_add, smul_add, h1, h2, h3, hFk,
        zero_add, zero_add]
    · rw [netTorque_def, sphereIntegral_def]
      have hcross_cont : ∀ {g : S² → ℝ³}, Continuous g →
          Continuous fun z : S² ↦ cross3 ((c k + R' • (z : ℝ³)) - c k) (g z) := fun {g} hg ↦ by
        have heq : (fun z : S² ↦ cross3 ((c k + R' • (z : ℝ³)) - c k) (g z)) =
            fun z : S² ↦ WithLp.toLp 2 (crossProduct (R' • (z : ℝ³)).ofLp (g z).ofLp) :=
          funext fun z ↦ by rw [add_sub_cancel_left, InnerProductGeometry.cross3_def]
        have hfst : Continuous fun z : S² ↦ R' • (z : ℝ³) := continuous_subtype_val.const_smul R'
        rw [heq]; fun_prop
      have hpt : ∀ z : S²,
          cross3 ((c k + R' • (z : ℝ³)) - c k) (cauchyStress 1 u p (c k + R' • (z : ℝ³))
              (particleNormal (c k) R' (c k + R' • (z : ℝ³)))) =
            cross3 ((c k + R' • (z : ℝ³)) - c k) (cauchyStress 1
                (sphereStokesDL (c k) (r k) μRB) (sphereStokesDLPress (c k) (r k) μRB)
                (c k + R' • (z : ℝ³)) (particleNormal (c k) R' (c k + R' • (z : ℝ³)))) +
              (cross3 ((c k + R' • (z : ℝ³)) - c k) (cauchyStress 1 otherU otherP
                  (c k + R' • (z : ℝ³)) (particleNormal (c k) R' (c k + R' • (z : ℝ³)))) +
                cross3 ((c k + R' • (z : ℝ³)) - c k) (cauchyStress 1
                  (particleCompletionV (c k) (r k) μRB)
                  (particleCompletionPress (c k) (r k) μRB) (c k + R' • (z : ℝ³))
                  (particleNormal (c k) R' (c k + R' • (z : ℝ³))))) := fun z ↦ by
        have hmem : c k + R' • (z : ℝ³) ∈ Metric.sphere (c k) R' :=
          sbSphereMap_mem_sphere (c k) hR'pos.le z
        rw [hσ_split _ hmem, add_apply, add_apply,
          InnerProductGeometry.cross3_add_right, InnerProductGeometry.cross3_add_right]
      simp_rw [hpt]
      have i1 := integrable_toSphere_of_continuous_sb (hcross_cont hσ_cont_dl)
      have i2 := integrable_toSphere_of_continuous_sb (hcross_cont hσ_cont_other)
      have i3 := integrable_toSphere_of_continuous_sb (hcross_cont hσ_cont_cp)
      have i23 : Integrable (fun z : S² ↦
          cross3 ((c k + R' • (z : ℝ³)) - c k) (cauchyStress 1 otherU otherP
              (c k + R' • (z : ℝ³)) (particleNormal (c k) R' (c k + R' • (z : ℝ³)))) +
            cross3 ((c k + R' • (z : ℝ³)) - c k) (cauchyStress 1
              (particleCompletionV (c k) (r k) μRB)
              (particleCompletionPress (c k) (r k) μRB) (c k + R' • (z : ℝ³))
              (particleNormal (c k) R' (c k + R' • (z : ℝ³)))))
          (volume : Measure ℝ³).toSphere := i2.add i3
      have h1 := netTorque_sphereStokesDL_enclosing_sphere (c k) (c k) (hr k) hsep_kk (hμRB' k)
      rw [netTorque_def, sphereIntegral_def] at h1
      have h2 := netTorque_eq_zero_of_ball hR'pos hW_open hW_ball hother_st
      rw [netTorque_def, sphereIntegral_def] at h2
      have h3 := netTorque_particleCompletionV_sphere (c k) (r k) μRB hR'pos
      rw [netTorque_def, sphereIntegral_def] at h3
      rw [integral_add i1 i23, integral_add i2 i3, smul_add, smul_add, h1, h2, h3, hTk,
        zero_add, zero_add]

/-- Specialization of `stokesBIEsystem_Phoretic_solves_interior` to phoretic tangential slip
`u_slip k x = phoreticSlipVelocity (Mk k) (particleNormal (c k) (r k)) C x`, automatically
discharging the zero-normal-flux hypothesis via `inner_phoreticSlipVelocity_normal_eq_zero`. -/
theorem stokesBIEsystem_Phoretic_solves_interior_of_phoreticSlip {M : ℕ} {c : Fin M → ℝ³}
    {r : Fin M → ℝ} {RInf : ℝ} (hS : IsParticleSuspension c r (some RInf))
    (Mk : Fin M → ℝ³ → ℝ) (C : ℝ³ → ℝ) (F T : Fin M → ℝ³) (μInf μRB : ℝ³ → ℝ³)
    (v angVel : Fin M → ℝ³) (hμInf : ContinuousOn μInf (confiningShell (some RInf)))
    (hμRB : ∀ i, ContinuousOn μRB (particleSurface (c i) (r i)))
    (hbie : StokesBIEsystem_Phoretic c r RInf
      (fun k x ↦ phoreticSlipVelocity (Mk k) (particleNormal (c k) (r k)) C x)
      F T μInf μRB v angVel) :
    let u : ℝ³ → ℝ³ := phoreticStokesAnsatz c r RInf μInf μRB
    let p : ℝ³ → ℝ := phoreticStokesAnsatzPress c r RInf μInf μRB
    TauCeti.PDE.IsHomogeneousStokesOn (exteriorDomain c r (some RInf)) 1 u p ∧
      (∀ z : S², Tendsto (fun t : ℝ ↦ u ((t * RInf) • (z : ℝ³))) (𝓝[<] 1) (𝓝 0)) ∧
      (∀ k (z : S²),
        Tendsto (fun t : ℝ ↦ u (c k + (t * r k) • (z : ℝ³))) (𝓝[>] 1)
          (𝓝 (phoreticSlipVelocity (Mk k) (particleNormal (c k) (r k)) C (c k + r k • (z : ℝ³)) +
            v k + cross3 (angVel k) (r k • (z : ℝ³))))) ∧
      (∀ k : Fin M, ∃ R_max : ℝ, r k < R_max ∧ ∀ R' ∈ Set.Ioo (r k) R_max,
        Metric.sphere (c k) R' ⊆ exteriorDomain c r (some RInf) ∧
          netForce (cauchyStress 1 u p) (c k) R' = -(F k) ∧
          netTorque (cauchyStress 1 u p) (c k) R' = -(T k)) :=
  stokesBIEsystem_Phoretic_solves_interior hS hμInf hμRB (fun k ↦ by
    simp only [inner_phoreticSlipVelocity_normal_eq_zero, sphereIntegral_def, integral_zero,
      smul_zero]) hbie

end PhoreticBIESoundness

end Papers.arxiv_2104_14068

end
