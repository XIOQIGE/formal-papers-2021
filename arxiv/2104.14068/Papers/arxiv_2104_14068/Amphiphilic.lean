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

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainGreen
public import Papers.arxiv_2104_14068.Defs

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Amphiphilic Janus Particle Model, Stress Tensor, and Nondimensionalization

Formalizes Section 4 (`amphiphillic.tex`) and Appendix D.1 (`Appendix.tex`) of
`arXiv:2104.14068v1` under standard Lean axioms: hydrophobic energy & Green's identities
(`hydrophobicEnergyOn`, `hydrophobicEnergyOn_exteriorDomain_some`), Euler–Lagrange stationarity,
minimality & uniqueness (`firstVariation_eq_zero_iff_screenedLaplace`,
`hydrophobicEnergyOn_le_of_screenedLaplace`, `eqOn_of_screenedLaplace_eq_frontier`), shifted
cosine BIE (`hydrophobicShiftedCosine`, `IsAmphiphilicDirichletBIE`), divergence-free stress
tensor (`amphiphilicStressTensor`, `divVec_amphiphilicStressTensor_eq_zero`), and
nondimensionalization (`amphiphilicStressTensor_nondim`, `screenedLaplace_nondim`).

## Formalization Notes
* `amphiphillic.tex:12`: writes `+ ∫_Γ φ ∂_ν φ dΓ` with particle-outward `ν`; on
  `B(0, R) \ ⋃ Ω_i`, Green's identity gives `∫_{S(0, R)} φ ∂_{r⁻¹ x} φ - ∑_i ∫_{Γ_i} φ ∂_{ν_i} φ`.
* `Appendix.tex:157`: omits `1/2` and `I` inside `2(‖∇φ‖² - ∇φ ⊗ ∇φ)` vs. `eqn:Amphi_Tensor`.
-/

public section
noncomputable section
namespace Papers.arxiv_2104_14068

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti TauCeti.PDE
open scoped ContDiff Gradient Manifold Real RealInnerProductSpace Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private lemma continuous_grad {φ : ℝ³ → ℝ} (hφ : ContDiff ℝ 1 φ) : Continuous (∇ φ) :=
  (InnerProductSpace.toDual ℝ ℝ³).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)

private lemma integrableOn_of_continuous {D : Set ℝ³} (hD : IsSmoothBoundedDomain D)
    {f : ℝ³ → ℝ} (hf : Continuous f) : IntegrableOn f D :=
  (hf.continuousOn.integrableOn_compact hD.isCompact_closure).mono_set subset_closure

/-! ### Hydrophobic Energy Functional and Green's Identity -/
section HydrophobicEnergy

/-- Hydrophobic energy functional `E_U[φ] = ∫_U (‖∇φ‖² + ρ⁻² φ²) dV` (`eq:Ifunc`). -/
def hydrophobicEnergyOn (U : Set ℝ³) (ρ : ℝ) (φ : ℝ³ → ℝ) : ℝ :=
  ∫ x in U, (‖∇ φ x‖ ^ 2 + (ρ ^ 2)⁻¹ * (φ x) ^ 2)

theorem hydrophobicEnergyOn_def (U : Set ℝ³) (ρ : ℝ) (φ : ℝ³ → ℝ) :
    hydrophobicEnergyOn U ρ φ = ∫ x in U, (‖∇ φ x‖ ^ 2 + (ρ ^ 2)⁻¹ * (φ x) ^ 2) := by
  rw [hydrophobicEnergyOn]

/-- The hydrophobic energy functional is everywhere nonnegative. -/
theorem hydrophobicEnergyOn_nonneg (U : Set ℝ³) (ρ : ℝ) (φ : ℝ³ → ℝ) :
    0 ≤ hydrophobicEnergyOn U ρ φ := by
  rw [hydrophobicEnergyOn_def]; exact integral_nonneg fun x ↦ by positivity

/-- Smooth-domain Green's identity for `hydrophobicEnergyOn` (`eq:Ifunc`). -/
theorem hydrophobicEnergyOn_eq_surfaceIntegral_of_definingFunction
    {D : Set ℝ³} (hD : IsSmoothBoundedDomain D) {dFun : ℝ³ → ℝ} (hd_cd : ContDiff ℝ ∞ dFun)
    (hd_pos : ∀ x ∈ D, 0 < dFun x) (hd_zero : ∀ x ∈ frontier D, dFun x = 0)
    (hd_norm : ∀ x ∈ frontier D, ‖∇ dFun x‖ = 1) {ρ : ℝ} (hρ : ρ ≠ 0) {φ : ℝ³ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hpde : ∀ x ∈ D, -(ρ ^ 2) * Laplacian.laplacian φ x + φ x = 0) :
    hydrophobicEnergyOn D ρ φ =
      ∫ x, φ x * ⟪∇ φ x, -(∇ dFun x)⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure D) := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hgreen := TauCeti.PDE.greenFirstIdentity (by norm_num : 2 ≤ 3) hD hd_cd hd_pos
    hd_zero hd_norm hφ hφ1
  have h1 : IntegrableOn (fun x ↦ ‖∇ φ x‖ ^ 2) D :=
    integrableOn_of_continuous hD ((continuous_grad hφ1).norm.pow 2)
  have h2 : IntegrableOn (fun x ↦ (ρ ^ 2)⁻¹ * (φ x) ^ 2) D :=
    integrableOn_of_continuous hD (continuous_const.mul (hφ.continuous.pow 2))
  have hpde_eq : ∫ x in D, (ρ ^ 2)⁻¹ * (φ x) ^ 2 = ∫ x in D, Laplacian.laplacian φ x * φ x :=
    setIntegral_congr_fun hD.isOpen.measurableSet fun x hx ↦ by
      have hlap : Laplacian.laplacian φ x = (ρ ^ 2)⁻¹ * φ x := by
        have := hpde x hx; field_simp [pow_ne_zero 2 hρ]; linarith
      rw [hlap]; ring
  have hsurf : ∫ x, φ x * ⟪∇ φ x, -(∇ dFun x)⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure D) =
      -(∫ x, φ x * ⟪∇ φ x, ∇ dFun x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure D)) := by
    rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp)
  have hnorm_in : (∫ x in D, ⟪∇ φ x, ∇ φ x⟫_ℝ) = ∫ x in D, ‖∇ φ x‖ ^ 2 :=
    setIntegral_congr_fun hD.isOpen.measurableSet fun x _ ↦ real_inner_self_eq_norm_sq _
  rw [hydrophobicEnergyOn_def, integral_add h1 h2, hpde_eq, hgreen, hnorm_in, hsurf]; ring

/-- Bridge between `(μHE[2] : Measure ℝ³).restrict (Metric.sphere c₀ r₀)` and `sphereIntegral`. -/
theorem integral_restrict_sphere_eq_sphereIntegral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (c₀ : ℝ³) {r₀ : ℝ} (hr₀ : 0 < r₀) (f : ℝ³ → F) :
    ∫ y in Metric.sphere c₀ r₀, f y ∂(μHE[2] : Measure ℝ³) = sphereIntegral c₀ r₀ f := by
  rw [TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one 2 c₀ hr₀ f,
    sphereIntegral_def]; congr 1
  have hmeas : (μHE[2] : Measure ℝ³).restrict (Metric.sphere 0 1) =
      (volume : Measure ℝ³).toSphere.map (↑) := by
    simpa [show Module.finrank ℝ ℝ³ - 1 = 2 by rw [finrank_euclideanSpace_fin]] using
      (TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := ℝ³))
  rw [hmeas, (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).integral_map]

/-- Congruence of `sphereIntegral c₀ r₀` for functions agreeing on `Metric.sphere c₀ r₀`. -/
theorem sphereIntegral_congr_sphere {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c₀ : ℝ³} {r₀ : ℝ} (hr₀ : 0 ≤ r₀) {f₁ f₂ : ℝ³ → F}
    (hf : ∀ x ∈ Metric.sphere c₀ r₀, f₁ x = f₂ x) :
    sphereIntegral c₀ r₀ f₁ = sphereIntegral c₀ r₀ f₂ := by
  rw [sphereIntegral_def, sphereIntegral_def]; congr 1
  refine integral_congr_ae (Eventually.of_forall fun z ↦ hf _ ?_)
  rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr₀]
  simp

private lemma unpack_suspension_some {M : ℕ} {c : Fin M → ℝ³} {r : Fin M → ℝ} {R : ℝ}
    (hS : IsParticleSuspension c r (some R)) : (∀ i, 0 < r i) ∧
      (Pairwise fun i j ↦ r i + r j < ‖c i - c j‖) ∧ 0 < R ∧ (∀ i, ‖c i‖ + r i < R) := by
  rw [isParticleSuspension_iff, isDisjointParticles_iff, isConfinedParticles_some] at hS
  exact ⟨hS.1.1, hS.1.2, hS.2.1, hS.2.2⟩

private lemma exists_pos_lt_fin : ∀ {M : ℕ} (f : Fin M → ℝ), (∀ i, 0 < f i) →
    ∃ δ > 0, ∀ i, δ < f i
  | 0, _, _ => ⟨1, zero_lt_one, fun i ↦ Fin.elim0 i⟩
  | _ + 1, f, hf => by
    obtain ⟨δ, hδ, h⟩ := exists_pos_lt_fin (fun i ↦ f i.castSucc) fun i ↦ hf i.castSucc
    refine ⟨min δ (f (Fin.last _) / 2), lt_min hδ (half_pos (hf _)), Fin.lastCases
      ((min_le_right _ _).trans_lt (half_lt_self (hf _))) fun i ↦ (min_le_left _ _).trans_lt (h i)⟩

private lemma exists_gap_to_shell {M : ℕ} {c : Fin M → ℝ³} {r : Fin M → ℝ} {R : ℝ}
    (hconf : ∀ i, ‖c i‖ + r i < R) : ∃ δ > 0, ∀ i, ‖c i‖ + r i + δ < R :=
  let ⟨δ, hδ, h⟩ := exists_pos_lt_fin (fun i ↦ R - (‖c i‖ + r i)) fun i ↦ sub_pos.mpr (hconf i)
  ⟨δ, hδ, fun i ↦ by linarith [h i]⟩

private lemma exists_gap_particle {M : ℕ} {c : Fin M → ℝ³} {r : Fin M → ℝ} {R : ℝ}
    (hpair : Pairwise fun i j ↦ r i + r j < ‖c i - c j‖)
    (hconf : ∀ i, ‖c i‖ + r i < R) (i : Fin M) :
    ∃ δ > 0, ‖c i‖ + r i + δ < R ∧ ∀ j, j ≠ i → r i + r j + δ < ‖c i - c j‖ := by
  classical
  let f : Fin M → ℝ := fun j ↦ if j = i then R - (‖c i‖ + r i) else ‖c i - c j‖ - (r i + r j)
  obtain ⟨δ, hδ, h⟩ := exists_pos_lt_fin f fun j ↦ by
    by_cases hji : j = i <;> simp only [f, hji, ↓reduceIte, sub_pos]
    · exact hconf i
    · exact hpair (Ne.symm hji)
  exact ⟨δ, hδ, by have := h i; simp only [f, ↓reduceIte] at this; linarith, fun j hji ↦ by
    have := h j; simp only [f, hji, ↓reduceIte] at this; linarith⟩

private lemma two_smul_ne_zero {w : ℝ³} {a : ℝ} (ha : 0 < a) (hw : ‖w‖ = a) : (2 : ℝ) • w ≠ 0 :=
  fun h0 ↦ by simpa [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2), hw, ha.ne']
    using congrArg norm h0

private lemma grad_shell_eq (R : ℝ) (y : ℝ³) :
    gradient (fun z : ℝ³ ↦ ‖z‖ ^ 2 - R ^ 2) y = (2 : ℝ) • y := by
  simpa using (hasGradientAt_iff_hasFDerivAt.mpr ((hasGradientAt_iff_hasFDerivAt.mp
    (TauCeti.hasGradientAt_norm_sq_sub 0 y)).sub_const (R ^ 2))).gradient

private lemma grad_part_eq (c₀ : ℝ³) (a : ℝ) (y : ℝ³) :
    gradient (fun z : ℝ³ ↦ a - ‖z - c₀‖ ^ 2) y = -((2 : ℝ) • (y - c₀)) := by
  have hg := hasGradientAt_iff_hasFDerivAt.mp (TauCeti.hasGradientAt_norm_sq_sub c₀ y)
  exact (hasGradientAt_iff_hasFDerivAt.mpr (by rw [map_neg]; exact
    ((hasFDerivAt_const (𝕜 := ℝ) a y).sub hg).congr_fderiv (by rw [zero_sub]))).gradient

private lemma shellChart_eq {M : ℕ} {c : Fin M → ℝ³} {r : Fin M → ℝ} {R δ : ℝ}
    (hR : 0 < R) (hδR : ∀ i, ‖c i‖ + r i + δ < R) :
    {y : ℝ³ | R - δ < ‖y‖} ∩ exteriorDomain c r (some R) =
      {y : ℝ³ | R - δ < ‖y‖} ∩ {y : ℝ³ | ‖y‖ ^ 2 - R ^ 2 < 0} := by
  ext y; simp only [exteriorDomain_def, shellInterior_some, mem_inter_iff, Set.mem_sdiff,
    Metric.mem_ball, mem_iUnion, Metric.mem_closedBall, dist_eq_norm, sub_zero, mem_ofPred]
  exact ⟨fun ⟨hV, _, _⟩ ↦ ⟨hV, by nlinarith [norm_nonneg y, hR]⟩, fun ⟨hV, _⟩ ↦ ⟨hV,
    by nlinarith [norm_nonneg y, hR],
    fun ⟨i, _⟩ ↦ by linarith [norm_le_norm_sub_add y (c i), hδR i]⟩⟩

private lemma particleChart_eq {M : ℕ} {c : Fin M → ℝ³} {r : Fin M → ℝ} {R δ : ℝ} (i : Fin M)
    (hr : 0 < r i) (hδR : ‖c i‖ + r i + δ < R)
    (hδpair : ∀ j, j ≠ i → r i + r j + δ < ‖c i - c j‖) :
    Metric.ball (c i) (r i + δ) ∩ exteriorDomain c r (some R) =
      Metric.ball (c i) (r i + δ) ∩ {y : ℝ³ | (r i) ^ 2 - ‖y - c i‖ ^ 2 < 0} := by
  ext y; simp only [exteriorDomain_def, shellInterior_some, mem_inter_iff, Set.mem_sdiff,
    Metric.mem_ball, mem_iUnion, Metric.mem_closedBall, dist_eq_norm, sub_zero, mem_ofPred]
  refine ⟨fun ⟨hV, _, hu⟩ ↦ ⟨hV, by
    have : ¬ ‖y - c i‖ ≤ r i := fun h ↦ hu ⟨i, h⟩
    nlinarith [norm_nonneg (y - c i), hr]⟩, fun ⟨hV, _⟩ ↦ ⟨hV, ?_, fun ⟨j, _⟩ ↦ ?_⟩⟩
  · linarith [norm_le_norm_sub_add y (c i)]
  · by_cases hji : j = i
    · subst hji; nlinarith [norm_nonneg (y - c j), hr]
    · have htri := norm_sub_le_norm_sub_add_norm_sub (c i) y (c j)
      rw [norm_sub_rev (c i) y] at htri; linarith [hδpair j hji]

private lemma frontier_exteriorDomain_some {M : ℕ} {c : Fin M → ℝ³} {r : Fin M → ℝ} {R : ℝ}
    (hS : IsParticleSuspension c r (some R)) : frontier (exteriorDomain c r (some R)) =
      Metric.sphere (0 : ℝ³) R ∪ ⋃ i : Fin M, Metric.sphere (c i) (r i) := by
  obtain ⟨hr_pos, hpair, hR_pos, hconfR⟩ := unpack_suspension_some hS
  have hcl_sub : closure (exteriorDomain c r (some R)) ⊆
      Metric.closedBall (0 : ℝ³) R \ ⋃ i : Fin M, Metric.ball (c i) (r i) := by
    refine closure_minimal (fun x hx ↦ ?_)
      (Metric.isClosed_closedBall.sdiff (isOpen_iUnion fun _ ↦ Metric.isOpen_ball))
    rw [exteriorDomain_def, shellInterior_some] at hx
    refine ⟨Metric.ball_subset_closedBall hx.1, fun hxu ↦ hx.2 ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxu; exact mem_iUnion.mpr ⟨i, Metric.ball_subset_closedBall hi⟩
  refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · have hxK := hcl_sub hx.1; have hnx := hx.2
    rw [(isOpen_exteriorDomain c r (some R)).interior_eq, exteriorDomain_def, shellInterior_some,
      Set.mem_sdiff, not_and, not_not] at hnx
    simp only [Set.mem_sdiff, Metric.mem_closedBall, mem_iUnion, Metric.mem_ball, dist_eq_norm,
      sub_zero, not_exists, not_lt] at hxK
    by_cases hlt : ‖x‖ < R
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hnx (by simpa [Metric.mem_ball, dist_zero_right]))
      have hi' : ‖x - c i‖ ≤ r i := by simpa [Metric.mem_closedBall, dist_eq_norm] using hi
      exact Or.inr (mem_iUnion.mpr ⟨i, by
        rw [Metric.mem_sphere, dist_eq_norm]; exact le_antisymm hi' (hxK.2 i)⟩)
    · exact Or.inl (by
        rw [Metric.mem_sphere, dist_zero_right]; exact le_antisymm hxK.1 (not_lt.mp hlt))
  · rcases hx with hxR | hxu
    · have hx_norm : ‖x‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hxR
      let u : ℝ³ := R⁻¹ • x
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), hx_norm,
          inv_mul_cancel₀ hR_pos.ne']
      refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, fun hx_in ↦ ?_⟩
      · obtain ⟨δ, hδ, hδR⟩ := exists_gap_to_shell hconfR
        let t : ℝ := min (ε / 2) (min δ (R / 2))
        have ht : 0 < t := lt_min (half_pos hε) (lt_min hδ (half_pos hR_pos))
        have hy_norm : ‖x - t • u‖ = R - t := by
          rw [show x - t • u = (R - t) • u by
            rw [sub_smul]; congr 1; simp [u, smul_smul, mul_inv_cancel₀ hR_pos.ne'],
            norm_smul, Real.norm_of_nonneg (by
              linarith [min_le_right (ε / 2) (min δ (R / 2)), min_le_right δ (R / 2)]), hu, mul_one]
        refine ⟨x - t • u, ?_, ?_⟩
        · rw [exteriorDomain_def, shellInterior_some]
          refine ⟨by rw [Metric.mem_ball, dist_zero_right, hy_norm]; linarith, fun h ↦ ?_⟩
          obtain ⟨i, hi⟩ := mem_iUnion.mp h; rw [Metric.mem_closedBall, dist_eq_norm] at hi
          linarith [norm_le_norm_sub_add (x - t • u) (c i), hδR i,
            (min_le_right (ε / 2) (min δ (R / 2))).trans (min_le_left δ (R / 2))]
        · rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg ht.le, hu, mul_one]
          linarith [min_le_left (ε / 2) (min δ (R / 2))]
      · rw [(isOpen_exteriorDomain c r (some R)).interior_eq, exteriorDomain_def,
          shellInterior_some] at hx_in
        have := hx_in.1; rw [Metric.mem_ball, dist_zero_right, hx_norm] at this; linarith
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp hxu
      have hx_norm : ‖x - c i‖ = r i := by simpa [Metric.mem_sphere, dist_eq_norm] using hxi
      let u : ℝ³ := (r i)⁻¹ • (x - c i)
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr_pos i).le), hx_norm,
          inv_mul_cancel₀ (hr_pos i).ne']
      refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, fun hx_in ↦ ?_⟩
      · obtain ⟨δ, hδ, hδR, hδpair⟩ := exists_gap_particle hpair hconfR i
        let t : ℝ := min (ε / 2) δ; have ht : 0 < t := lt_min (half_pos hε) hδ
        have hy_norm : ‖(x + t • u) - c i‖ = r i + t := by
          rw [show (x + t • u) - c i = (r i + t) • u by
            rw [add_sub_right_comm, add_smul]; congr 1
            simp [u, smul_smul, mul_inv_cancel₀ (hr_pos i).ne'],
            norm_smul, Real.norm_of_nonneg (by linarith [hr_pos i]), hu, mul_one]
        refine ⟨x + t • u, ?_, ?_⟩
        · rw [exteriorDomain_def, shellInterior_some]; refine ⟨?_, fun h ↦ ?_⟩
          · rw [Metric.mem_ball, dist_zero_right]
            have htri0 : ‖x + t • u‖ ≤ ‖c i‖ + ‖(x + t • u) - c i‖ := by
              simpa [add_sub_cancel] using norm_add_le (c i) ((x + t • u) - c i)
            linarith [htri0, min_le_right (ε / 2) δ]
          · obtain ⟨j, hj⟩ := mem_iUnion.mp h; rw [Metric.mem_closedBall, dist_eq_norm] at hj
            by_cases hji : j = i
            · subst hji; linarith
            · have htri := norm_sub_le_norm_sub_add_norm_sub (c i) (x + t • u) (c j)
              rw [norm_sub_rev (c i) (x + t • u)] at htri
              linarith [hδpair j hji, min_le_right (ε / 2) δ]
        · rw [dist_eq_norm, show x - (x + t • u) = -(t • u) by abel, norm_neg, norm_smul,
            Real.norm_of_nonneg ht.le, hu, mul_one]; linarith [min_le_left (ε / 2) δ]
      · rw [(isOpen_exteriorDomain c r (some R)).interior_eq, exteriorDomain_def,
          shellInterior_some] at hx_in
        exact hx_in.2 (mem_iUnion.mpr ⟨i, by simp [Metric.mem_closedBall, dist_eq_norm, hx_norm]⟩)

/-- For an admissible confined particle suspension `IsParticleSuspension c r (some R)`,
`exteriorDomain c r (some R)` is a smooth bounded domain. -/
theorem isSmoothBoundedDomain_exteriorDomain_some {M : ℕ} {c : Fin M → ℝ³} {r : Fin M → ℝ}
    {R : ℝ} (hS : IsParticleSuspension c r (some R)) :
    IsSmoothBoundedDomain (exteriorDomain c r (some R)) := by
  obtain ⟨hr_pos, hpair, hR_pos, hconfR⟩ := unpack_suspension_some hS
  refine isSmoothBoundedDomain_iff.mpr ⟨isOpen_exteriorDomain c r (some R), ?_, fun x hx ↦ ?_⟩
  · rw [exteriorDomain_def, shellInterior_some]; exact Metric.isBounded_ball.subset Set.sdiff_subset
  · rw [frontier_exteriorDomain_some hS] at hx; rcases hx with hxR | hxu
    · have heq : ‖x‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hxR
      obtain ⟨δ, _, hδR⟩ := exists_gap_to_shell hconfR
      exact ⟨{y | R - δ < ‖y‖}, fun y ↦ ‖y‖ ^ 2 - R ^ 2, isOpen_lt continuous_const continuous_norm,
        by simp only [mem_ofPred, heq]; linarith, (contDiff_norm_sq ℝ).sub contDiff_const,
        by simp [heq], by rw [grad_shell_eq]; exact two_smul_ne_zero hR_pos heq,
        shellChart_eq hR_pos hδR⟩
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp hxu
      have heq : ‖x - c i‖ = r i := by simpa [Metric.mem_sphere, dist_eq_norm] using hxi
      obtain ⟨δ, hδ, hδR, hδpair⟩ := exists_gap_particle hpair hconfR i
      exact ⟨Metric.ball (c i) (r i + δ), fun y ↦ (r i) ^ 2 - ‖y - c i‖ ^ 2, Metric.isOpen_ball,
        by simp [Metric.mem_ball, dist_eq_norm, heq, hδ],
        contDiff_const.sub ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)),
        by simp [heq], by rw [grad_part_eq, neg_ne_zero]; exact two_smul_ne_zero (hr_pos i) heq,
        particleChart_eq i (hr_pos i) hδR hδpair⟩

private lemma integral_restrict_biUnion_spheres {M : ℕ} {c : Fin M → ℝ³} {r : Fin M → ℝ}
    (hpair : Pairwise fun i j ↦ r i + r j < ‖c i - c j‖) {g : ℝ³ → ℝ} (s : Finset (Fin M))
    (hg : Integrable g ((μHE[2] : Measure ℝ³).restrict (⋃ i ∈ s, Metric.sphere (c i) (r i)))) :
    ∫ x, g x ∂((μHE[2] : Measure ℝ³).restrict (⋃ i ∈ s, Metric.sphere (c i) (r i))) =
      ∑ i ∈ s, ∫ x in Metric.sphere (c i) (r i), g x ∂(μHE[2] : Measure ℝ³) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdisj : Disjoint (Metric.sphere (c a) (r a)) (⋃ i ∈ s, Metric.sphere (c i) (r i)) := by
      rw [Set.disjoint_left]; intro x hxa hxs; obtain ⟨j, hjs, hxj⟩ := mem_iUnion₂.mp hxs
      have ha_eq : ‖x - c a‖ = r a := by simpa [Metric.mem_sphere, dist_eq_norm] using hxa
      have hj_eq : ‖x - c j‖ = r j := by simpa [Metric.mem_sphere, dist_eq_norm] using hxj
      have htri := norm_sub_le_norm_sub_add_norm_sub (c a) x (c j)
      rw [norm_sub_rev (c a) x] at htri; linarith [hpair (show a ≠ j by rintro rfl; exact ha hjs)]
    have hrest : (μHE[2] : Measure ℝ³).restrict (⋃ i ∈ insert a s, Metric.sphere (c i) (r i)) =
        (μHE[2] : Measure ℝ³).restrict (Metric.sphere (c a) (r a)) +
          (μHE[2] : Measure ℝ³).restrict (⋃ i ∈ s, Metric.sphere (c i) (r i)) := by
      rw [show (⋃ i ∈ insert a s, Metric.sphere (c i) (r i)) = Metric.sphere (c a) (r a) ∪
        (⋃ i ∈ s, Metric.sphere (c i) (r i)) by ext x; simp [Finset.mem_insert]]
      exact Measure.restrict_union hdisj
        (Finset.measurableSet_biUnion s fun _ _ ↦ isClosed_sphere.measurableSet)
    rw [hrest, integral_add_measure (hg.mono_measure (hrest ▸ Measure.le_add_right le_rfl))
        (hg.mono_measure (hrest ▸ Measure.le_add_left le_rfl)),
      ih (hg.mono_measure (hrest ▸ Measure.le_add_left le_rfl)), Finset.sum_insert ha]

/-- **Truncated-Domain Hydrophobic Energy Identity**: on `D = exteriorDomain c r (some R)` for
an admissible confined suspension `IsParticleSuspension c r (some R)`, any `C²` solution `φ` to
`-ρ² Δφ + φ = 0` gives `E_D[φ] = ∫_{S(0, R)} φ ∂_{r⁻¹ x} φ - ∑ i, ∫_{Γ_i} φ ∂_{ν_i} φ`. -/
theorem hydrophobicEnergyOn_exteriorDomain_some {M : ℕ} {c : Fin M → ℝ³} {r : Fin M → ℝ}
    {R : ℝ} (hS : IsParticleSuspension c r (some R))
    {W : Set ℝ³} (hW : IsOpen W) (hsub : closure (exteriorDomain c r (some R)) ⊆ W)
    {ρ : ℝ} (hρ : ρ ≠ 0) {φ : ℝ³ → ℝ} (hφ : ContDiffOn ℝ 2 φ W)
    (hpde : ∀ x ∈ exteriorDomain c r (some R), -(ρ ^ 2) * Laplacian.laplacian φ x + φ x = 0) :
    hydrophobicEnergyOn (exteriorDomain c r (some R)) ρ φ =
      sphereIntegral 0 R (fun x ↦ φ x * ⟪∇ φ x, R⁻¹ • x⟫_ℝ) -
        ∑ i : Fin M, sphereIntegral (c i) (r i)
          (fun x ↦ φ x * ⟪∇ φ x, particleNormal (c i) (r i) x⟫_ℝ) := by
  obtain ⟨hr_pos, hpair, hR_pos, hconfR⟩ := unpack_suspension_some hS
  have hD := isSmoothBoundedDomain_exteriorDomain_some hS; let D := exteriorDomain c r (some R)
  obtain ⟨dFun, hd_cd, hd_pos, hd_zero, _, hd_grad⟩ :=
    TauCeti.PDE.exists_globalSmoothDefiningFunction (by norm_num : 2 ≤ 3) hD
  obtain ⟨U, hU_open, hDU, hclU⟩ :=
    normal_exists_closure_subset hD.isCompact_closure.isClosed hW hsub
  obtain ⟨χ, hχ0, hχ1, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, ℝ³)
    hU_open.isClosed_compl hD.isCompact_closure.isClosed
    (disjoint_compl_left_iff_subset.mpr hDU) (n := (⊤ : ℕ∞))
  let F : ℝ³ → ℝ³ := fun x ↦ φ x • ∇ φ x; let F' : ℝ³ → ℝ³ := fun x ↦ χ x • F x
  have hφ_grad : ContDiffOn ℝ 1 (∇ φ) W := hW.contDiffOn_iff.mpr fun x hxW ↦
    (hφ.contDiffAt (hW.mem_nhds hxW)).gradient_right (m := 1) le_rfl
  have hF'_cd : ContDiff ℝ 1 F' := contDiff_iff_contDiffAt.mpr fun x ↦ by
    by_cases hxW : x ∈ W
    · exact ((χ.contMDiff.contDiff.of_le (by simp)).contDiffAt).smul
        (((hφ.of_le (by norm_num)).smul hφ_grad).contDiffAt (hW.mem_nhds hxW))
    · have hev : F' =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_closure.isOpen_compl).mem_nhds fun h ↦ hxW (hclU h)] with y hy
        simp [F', hχ0.self_of_nhdsSet _ fun h ↦ hy (subset_closure h)]
      exact (contDiffAt_const (c := (0 : ℝ³))).congr_of_eventuallyEq hev
  have hvol : hydrophobicEnergyOn D ρ φ = ∫ x in D, divVec F' x := by
    rw [hydrophobicEnergyOn_def]; refine setIntegral_congr_fun hD.isOpen.measurableSet fun x hx ↦ ?_
    have hev : F' =ᶠ[𝓝 x] F := by
      filter_upwards [mem_nhdsSet_iff_forall.mp hχ1 x (subset_closure hx)] with y hy; simp [F', hy]
    have hdiv : divVec F' x = divVec F x := by
      rw [divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin 3) ℝ),
        divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin 3) ℝ), hev.fderiv_eq]
    have hxW := hsub (subset_closure hx); have hφat := hφ.contDiffAt (hW.mem_nhds hxW)
    rw [hdiv, divVec_smul_fun (hφat.differentiableAt (by norm_num))
        ((hφ_grad.contDiffAt (hW.mem_nhds hxW)).differentiableAt one_ne_zero),
      divVec_gradient_eq_laplacian hφat, real_inner_self_eq_norm_sq]
    have hlap : Laplacian.laplacian φ x = (ρ ^ 2)⁻¹ * φ x := by
      have := hpde x hx; field_simp [pow_ne_zero 2 hρ]; linarith
    rw [hlap]; ring
  let g : ℝ³ → ℝ := fun x ↦ -(⟪F' x, ∇ dFun x⟫_ℝ)
  have hdisj_shell : Disjoint (Metric.sphere (0 : ℝ³) R)
      (⋃ i ∈ (Finset.univ : Finset (Fin M)), Metric.sphere (c i) (r i)) := by
    rw [Set.disjoint_left]; intro x hxR hxu; obtain ⟨i, _, hxi⟩ := mem_iUnion₂.mp hxu
    have : ‖x‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hxR
    have : ‖x - c i‖ = r i := by simpa [Metric.mem_sphere, dist_eq_norm] using hxi
    linarith [norm_le_norm_sub_add x (c i), hconfR i]
  have hsurf_eq : TauCeti.PDE.surfaceMeasure D =
      (μHE[2] : Measure ℝ³).restrict (Metric.sphere (0 : ℝ³) R) +
        (μHE[2] : Measure ℝ³).restrict
          (⋃ i ∈ (Finset.univ : Finset (Fin M)), Metric.sphere (c i) (r i)) := by
    rw [TauCeti.PDE.surfaceMeasure_def, frontier_exteriorDomain_some hS,
      show Metric.sphere (0 : ℝ³) R ∪ ⋃ i : Fin M, Metric.sphere (c i) (r i) =
        Metric.sphere (0 : ℝ³) R ∪
          ⋃ i ∈ (Finset.univ : Finset (Fin M)), Metric.sphere (c i) (r i) by simp]
    exact Measure.restrict_union hdisj_shell
      (Finset.measurableSet_biUnion _ fun _ _ ↦ isClosed_sphere.measurableSet)
  have hg_int : Integrable g (TauCeti.PDE.surfaceMeasure D) := by
    have : IsFiniteMeasure (TauCeti.PDE.surfaceMeasure D) :=
      TauCeti.PDE.isFiniteMeasure_surfaceMeasure (by norm_num : 2 ≤ 3) hD
    have hg_cont : Continuous g := (hF'_cd.continuous.inner
      ((InnerProductSpace.toDual ℝ ℝ³).symm.continuous.comp
        (hd_cd.continuous_fderiv (by simp)))).neg
    obtain ⟨C, hC⟩ := (hD.isCompact_closure.of_isClosed_subset isClosed_frontier
      frontier_subset_closure).exists_bound_of_continuousOn hg_cont.continuousOn
    exact Integrable.of_bound hg_cont.aestronglyMeasurable C
      (by filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier D] with x hx; exact hC x hx)
  rw [hvol, TauCeti.PDE.gaussGreen_smoothDomain (by norm_num : 2 ≤ 3) hD hd_cd hd_pos hd_zero
    (fun x hx ↦ (hd_grad x hx).1) hF'_cd, ← integral_neg]
  change ∫ x, g x ∂TauCeti.PDE.surfaceMeasure D = _
  rw [hsurf_eq, integral_add_measure (hg_int.mono_measure (hsurf_eq ▸ Measure.le_add_right le_rfl))
      (hg_int.mono_measure (hsurf_eq ▸ Measure.le_add_left le_rfl)),
    integral_restrict_biUnion_spheres hpair _
      (hg_int.mono_measure (hsurf_eq ▸ Measure.le_add_left le_rfl)),
    integral_restrict_sphere_eq_sphereIntegral 0 hR_pos g]
  simp_rw [fun i : Fin M ↦ integral_restrict_sphere_eq_sphereIntegral (c i) (hr_pos i) g]
  have houter : sphereIntegral 0 R g = sphereIntegral 0 R (fun x ↦ φ x * ⟪∇ φ x, R⁻¹ • x⟫_ℝ) :=
    sphereIntegral_congr_sphere hR_pos.le fun x hx ↦ by
      have hxfr : x ∈ frontier D := by rw [frontier_exteriorDomain_some hS]; exact Or.inl hx
      have hxnorm : ‖x‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hx
      obtain ⟨δ, _, hδR⟩ := exists_gap_to_shell hconfR
      have hin := (hasInwardUnitNormalAt_iff_of_definingFunction (by norm_num : 2 ≤ 3) hD.isOpen
        (isOpen_lt continuous_const continuous_norm) (by simp only [mem_ofPred, hxnorm]; linarith)
        hxfr ((contDiff_norm_sq ℝ).sub contDiff_const)
        (by rw [grad_shell_eq]; exact two_smul_ne_zero hR_pos hxnorm)
        (shellChart_eq hR_pos hδR) (∇ dFun x)).mp (((hd_grad x hxfr).2 _).mpr rfl)
      have hgrad_d : ∇ dFun x = -(R⁻¹ • x) := by
        rw [hin, grad_shell_eq, norm_smul, Real.norm_of_nonneg (by positivity), hxnorm, mul_inv_rev,
          smul_smul]; congr 2; field_simp [hR_pos.ne']
      dsimp only [g, F', F]; rw [hχ1.self_of_nhdsSet _ (frontier_subset_closure hxfr), one_smul,
        hgrad_d, inner_neg_right, neg_neg, real_inner_smul_left]
  have hinner : ∀ i : Fin M, sphereIntegral (c i) (r i) g =
      -(sphereIntegral (c i) (r i)
        (fun x ↦ φ x * ⟪∇ φ x, particleNormal (c i) (r i) x⟫_ℝ)) := fun i ↦ by
    have hneg := sphereIntegral_congr_sphere (hr_pos i).le (f₁ := g)
      (f₂ := fun x ↦ -(φ x * ⟪∇ φ x, particleNormal (c i) (r i) x⟫_ℝ)) fun x hx ↦ by
        have hxfr : x ∈ frontier D := by
          rw [frontier_exteriorDomain_some hS]; exact Or.inr (mem_iUnion.mpr ⟨i, hx⟩)
        have hxnorm : ‖x - c i‖ = r i := by simpa [Metric.mem_sphere, dist_eq_norm] using hx
        obtain ⟨δ, hδ, hδR, hδpair⟩ := exists_gap_particle hpair hconfR i
        let ψ : ℝ³ → ℝ := fun y ↦ (r i) ^ 2 - ‖y - c i‖ ^ 2
        have hψ : ContDiff ℝ ∞ ψ :=
          contDiff_const.sub ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))
        have hin := (hasInwardUnitNormalAt_iff_of_definingFunction (by norm_num : 2 ≤ 3) hD.isOpen
          Metric.isOpen_ball (by simp [Metric.mem_ball, dist_eq_norm, hxnorm, hδ]) hxfr hψ
          (by rw [grad_part_eq, neg_ne_zero]; exact two_smul_ne_zero (hr_pos i) hxnorm)
          (particleChart_eq i (hr_pos i) hδR hδpair) (∇ dFun x)).mp
          (((hd_grad x hxfr).2 _).mpr rfl)
        have hgrad_d : ∇ dFun x = particleNormal (c i) (r i) x := by
          rw [hin, grad_part_eq, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), hxnorm,
            smul_neg, neg_neg, mul_inv_rev, smul_smul, particleNormal_def]
          congr 1; field_simp [(hr_pos i).ne']
        dsimp only [g, F', F]; rw [hχ1.self_of_nhdsSet _ (frontier_subset_closure hxfr), one_smul,
          hgrad_d, real_inner_smul_left]
    rw [hneg, sphereIntegral_def, sphereIntegral_def, integral_neg, smul_neg]
  rw [houter]; simp_rw [hinner, Finset.sum_neg_distrib, sub_eq_add_neg]

end HydrophobicEnergy

/-! ### Euler–Lagrange Stationarity, Minimality, Uniqueness, and Hydrophobic BIE -/
section VariationalAndBIE

/-- Exact quadratic expansion of `hydrophobicEnergyOn D ρ (φ + t ψ)` for `C¹` fields. -/
theorem hydrophobicEnergyOn_add_smul {D : Set ℝ³} (hD : IsSmoothBoundedDomain D) (ρ : ℝ)
    {φ ψ : ℝ³ → ℝ} (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ) (t : ℝ) :
    hydrophobicEnergyOn D ρ (fun x ↦ φ x + t * ψ x) = hydrophobicEnergyOn D ρ φ +
      (2 * ∫ x in D, (⟪∇ φ x, ∇ ψ x⟫_ℝ + (ρ ^ 2)⁻¹ * φ x * ψ x)) * t +
      hydrophobicEnergyOn D ρ ψ * t ^ 2 := by
  let A : ℝ³ → ℝ := fun x ↦ ‖∇ φ x‖ ^ 2 + (ρ ^ 2)⁻¹ * (φ x) ^ 2
  let B : ℝ³ → ℝ := fun x ↦ (2 * t) * (⟪∇ φ x, ∇ ψ x⟫_ℝ + (ρ ^ 2)⁻¹ * φ x * ψ x)
  let C : ℝ³ → ℝ := fun x ↦ t ^ 2 * (‖∇ ψ x‖ ^ 2 + (ρ ^ 2)⁻¹ * (ψ x) ^ 2)
  have hpt : ∀ x, ‖∇ (fun y ↦ φ y + t * ψ y) x‖ ^ 2 + (ρ ^ 2)⁻¹ * (φ x + t * ψ x) ^ 2 =
      (A x + B x) + C x := fun x ↦ by
    have hgs : ∇ (fun y ↦ φ y + t * ψ y) x = ∇ φ x + t • ∇ ψ x := by
      rw [show (fun y ↦ φ y + t * ψ y) = φ + t • ψ from rfl,
        TauCeti.gradient_add (hφ.differentiable one_ne_zero x)
          ((hψ.differentiable one_ne_zero x).const_smul t),
        TauCeti.gradient_const_smul, conj_trivial]
    rw [hgs, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    dsimp only [A, B, C]; rw [real_inner_comm (∇ φ x) (∇ ψ x)]; ring
  have h1 : IntegrableOn A D := integrableOn_of_continuous hD
    (((continuous_grad hφ).norm.pow 2).add (continuous_const.mul (hφ.continuous.pow 2)))
  have h2 : IntegrableOn B D := integrableOn_of_continuous hD (continuous_const.mul
    (((continuous_grad hφ).inner (continuous_grad hψ)).add
      ((continuous_const.mul hφ.continuous).mul hψ.continuous)))
  have h3 : IntegrableOn C D := integrableOn_of_continuous hD (continuous_const.mul
    (((continuous_grad hψ).norm.pow 2).add (continuous_const.mul (hψ.continuous.pow 2))))
  rw [hydrophobicEnergyOn_def, hydrophobicEnergyOn_def, hydrophobicEnergyOn_def]; simp_rw [hpt]
  change ∫ x in D, (A + B) x + C x = _
  rw [integral_add (h1.add h2) h3]
  change (∫ a in D, A a + B a) + ∫ a in D, C a = _
  rw [integral_add h1 h2]
  dsimp only [A, B, C]; rw [integral_const_mul, integral_const_mul]; ring

/-- First variation of `hydrophobicEnergyOn` at `t = 0`. -/
theorem hasDerivAt_hydrophobicEnergyOn {D : Set ℝ³} (hD : IsSmoothBoundedDomain D) (ρ : ℝ)
    {φ ψ : ℝ³ → ℝ} (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ) :
    HasDerivAt (fun t ↦ hydrophobicEnergyOn D ρ (fun x ↦ φ x + t * ψ x))
      (2 * ∫ x in D, (⟪∇ φ x, ∇ ψ x⟫_ℝ + (ρ ^ 2)⁻¹ * φ x * ψ x)) 0 := by
  rw [funext (hydrophobicEnergyOn_add_smul hD ρ hφ hψ)]
  simpa using ((hasDerivAt_const (0 : ℝ) (hydrophobicEnergyOn D ρ φ)).fun_add
    ((hasDerivAt_id (0 : ℝ)).const_mul
      (2 * ∫ x in D, (⟪∇ φ x, ∇ ψ x⟫_ℝ + (ρ ^ 2)⁻¹ * φ x * ψ x)))).fun_add
    (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (hydrophobicEnergyOn D ρ ψ))

/-- Integration by parts for the first variation when `ψ = 0` on `frontier D`. -/
theorem firstVariation_eq_integral_laplacian {D : Set ℝ³} (hD : IsSmoothBoundedDomain D) (ρ : ℝ)
    {φ ψ : ℝ³ → ℝ} (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 1 ψ)
    (hψ_bdry : ∀ x ∈ frontier D, ψ x = 0) :
    ∫ x in D, (⟪∇ φ x, ∇ ψ x⟫_ℝ + (ρ ^ 2)⁻¹ * φ x * ψ x) =
      ∫ x in D, (-Laplacian.laplacian φ x + (ρ ^ 2)⁻¹ * φ x) * ψ x := by
  obtain ⟨dFun, hd_cd, hd_pos, hd_zero, _, hd_grad⟩ :=
    TauCeti.PDE.exists_globalSmoothDefiningFunction (by norm_num : 2 ≤ 3) hD
  have hgreen := TauCeti.PDE.greenFirstIdentity (by norm_num : 2 ≤ 3) hD hd_cd hd_pos hd_zero
    (fun x hx ↦ (hd_grad x hx).1) hφ hψ
  have hsurf0 : ∫ x, ψ x * ⟪∇ φ x, ∇ dFun x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure D) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier D] with x hx
    simp [hψ_bdry x hx]
  rw [hsurf0, sub_zero] at hgreen
  have h1 : IntegrableOn (fun x ↦ ⟪∇ φ x, ∇ ψ x⟫_ℝ) D := integrableOn_of_continuous hD
    ((continuous_grad (hφ.of_le (by norm_num))).inner (continuous_grad hψ))
  have h2 : IntegrableOn (fun x ↦ (ρ ^ 2)⁻¹ * φ x * ψ x) D := integrableOn_of_continuous hD
    ((continuous_const.mul hφ.continuous).mul hψ.continuous)
  have h3 : IntegrableOn (fun x ↦ -(Laplacian.laplacian φ x * ψ x)) D :=
    integrableOn_of_continuous hD (hφ.continuous_laplacian.mul hψ.continuous).neg
  have hibp : ∫ x in D, ⟪∇ φ x, ∇ ψ x⟫_ℝ = ∫ x in D, -(Laplacian.laplacian φ x * ψ x) := by
    rw [integral_neg]; linarith
  rw [integral_add h1 h2, hibp, ← integral_add h3 h2]
  exact setIntegral_congr_fun hD.isOpen.measurableSet fun x _ ↦ by ring

/-- Corollary of `firstVariation_eq_integral_laplacian` for `ψ` compactly supported in `D`. -/
theorem firstVariation_eq_integral_laplacian_of_tsupport_subset {D : Set ℝ³}
    (hD : IsSmoothBoundedDomain D) (ρ : ℝ) {φ ψ : ℝ³ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hψ : ContDiff ℝ 1 ψ) (hsupp : tsupport ψ ⊆ D) :
    ∫ x in D, (⟪∇ φ x, ∇ ψ x⟫_ℝ + (ρ ^ 2)⁻¹ * φ x * ψ x) =
      ∫ x in D, (-Laplacian.laplacian φ x + (ρ ^ 2)⁻¹ * φ x) * ψ x :=
  firstVariation_eq_integral_laplacian hD ρ hφ hψ fun _ hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx.2 (hD.isOpen.interior_eq.symm ▸ hsupp h)

private lemma eq_zero_of_continuous_nonneg_setIntegral_eq_zero {D : Set ℝ³}
    (hD : IsSmoothBoundedDomain D) {f : ℝ³ → ℝ} (hf_cont : Continuous f)
    (hf_nn : ∀ x, 0 ≤ f x) (hint : ∫ x in D, f x = 0) : ∀ x ∈ D, f x = 0 := by
  intro x₀ hx₀; by_contra hne
  have hc₀ : 0 < f x₀ / 2 := half_pos (lt_of_le_of_ne (hf_nn x₀) (Ne.symm hne))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
    (hD.isOpen.inter (isOpen_lt (continuous_const : Continuous fun _ : ℝ³ ↦ f x₀ / 2) hf_cont))
    x₀ ⟨hx₀, show f x₀ / 2 < f x₀ by linarith⟩
  have hf_int := integrableOn_of_continuous hD hf_cont
  have hlow : ∫ _ in Metric.ball x₀ ε, f x₀ / 2 ≤ ∫ x in D, f x :=
    (setIntegral_mono_on (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne)
      (hf_int.mono_set fun x hx ↦ (hball hx).1) Metric.isOpen_ball.measurableSet
      fun x hx ↦ (hball hx).2.le).trans (setIntegral_mono_set hf_int
      (Eventually.of_forall hf_nn) (Eventually.of_forall fun x hx ↦ (hball hx).1))
  rw [hint, setIntegral_const, smul_eq_mul, Measure.real_def] at hlow
  have hvol_pos : 0 < (volume (Metric.ball x₀ ε)).toReal := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume x₀ hε).ne' Metric.isBounded_ball.measure_lt_top.ne
  nlinarith

/-- **Euler–Lagrange Characterization** (`eq:hydrophilic_dirichlet`, `amphiphillic.tex:18`). -/
theorem firstVariation_eq_zero_iff_screenedLaplace {D : Set ℝ³} (hD : IsSmoothBoundedDomain D)
    {ρ : ℝ} (hρ : ρ ≠ 0) {φ : ℝ³ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    (∀ ψ : ℝ³ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ D →
        deriv (fun t ↦ hydrophobicEnergyOn D ρ (fun x ↦ φ x + t * ψ x)) 0 = 0) ↔
      ∀ x ∈ D, -(ρ ^ 2) * Laplacian.laplacian φ x + φ x = 0 := by
  have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ; constructor
  · intro hstat x₀ hx₀; by_contra hpde_ne
    let g : ℝ³ → ℝ := fun x ↦ -Laplacian.laplacian φ x + (ρ ^ 2)⁻¹ * φ x
    have hg0 : g x₀ ≠ 0 := fun hz ↦ hpde_ne <| by
      have : -(ρ ^ 2) * Laplacian.laplacian φ x₀ + φ x₀ = ρ ^ 2 * g x₀ := by
        dsimp only [g]; field_simp [hρ2]
      rw [this, hz, mul_zero]
    have hg_cont : Continuous g :=
      hφ.continuous_laplacian.neg.add (continuous_const.mul hφ.continuous)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
      (hD.isOpen.inter (isOpen_lt (continuous_const : Continuous fun _ : ℝ³ ↦ (0 : ℝ))
        ((continuous_const : Continuous fun _ : ℝ³ ↦ g x₀).mul hg_cont)))
      x₀ ⟨hx₀, mul_self_pos.mpr hg0⟩
    let r : ℝ := ε / 2; have hr_pos : 0 < r := half_pos hε
    let bump : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
    let ψ : ℝ³ → ℝ := fun x ↦ g x₀ * bump x
    have hψ_cd : ContDiff ℝ ∞ ψ := contDiff_const.mul bump.contDiff
    have hψ_supp : tsupport ψ ⊆ D :=
      (closure_minimal ((Function.support_subset_iff'.mpr fun x hx ↦ by
        simp [ψ, bump.zero_of_le_dist (not_lt.mp (Metric.mem_ball.not.mp hx))]).trans
        Metric.ball_subset_closedBall) Metric.isClosed_closedBall).trans fun x hx ↦ (hball (by
          rw [Metric.mem_ball]; linarith [show r = ε / 2 from rfl, Metric.mem_closedBall.mp hx])).1
    have hderiv0 := hstat ψ hψ_cd bump.hasCompactSupport.mul_left hψ_supp
    have hd := hasDerivAt_hydrophobicEnergyOn hD ρ (hφ.of_le (by norm_num)) (hψ_cd.of_le (by simp))
    rw [hd.deriv, firstVariation_eq_integral_laplacian_of_tsupport_subset hD ρ hφ
      (hψ_cd.of_le (by simp)) hψ_supp] at hderiv0
    have hhint : ∫ x in D, g x * ψ x = 0 := by
      have h0 : ∫ x in D, (-Laplacian.laplacian φ x + (ρ ^ 2)⁻¹ * φ x) * ψ x = 0 := by linarith
      exact h0
    have hnonneg : ∀ x, 0 ≤ g x * ψ x := fun x ↦ by
      by_cases hx : x ∈ Metric.ball x₀ r
      · rw [show g x * ψ x = bump x * (g x₀ * g x) by simp [ψ]; ring]
        exact mul_nonneg bump.nonneg
          (hball (Metric.ball_subset_ball (by dsimp only [r]; linarith) hx)).2.le
      · simp [ψ, bump.zero_of_le_dist (not_lt.mp (Metric.mem_ball.not.mp hx))]
    have hx_zero : g x₀ * ψ x₀ = 0 := eq_zero_of_continuous_nonneg_setIntegral_eq_zero hD
      (hg_cont.mul hψ_cd.continuous) hnonneg hhint x₀ hx₀
    dsimp only [ψ] at hx_zero
    rw [bump.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr_pos).le),
      mul_one] at hx_zero
    exact hg0 (mul_self_eq_zero.mp hx_zero)
  · intro hpde ψ hψ_cd _ hψ_supp
    have hd := hasDerivAt_hydrophobicEnergyOn hD ρ (hφ.of_le (by norm_num)) (hψ_cd.of_le (by simp))
    rw [hd.deriv, firstVariation_eq_integral_laplacian_of_tsupport_subset hD ρ hφ
      (hψ_cd.of_le (by simp)) hψ_supp, setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        have hlap : -Laplacian.laplacian φ x + (ρ ^ 2)⁻¹ * φ x = 0 := by
          have := hpde x hx; field_simp [hρ2]; linarith
        rw [hlap, zero_mul], mul_zero]

/-- **Minimality of the Screened Laplace Solution**: if `φ ∈ C²` solves `-ρ² Δφ + φ = 0` on
`D` and `w ∈ C¹` agrees with `φ` on `frontier D`, then `E_D[φ] ≤ E_D[w]`. -/
theorem hydrophobicEnergyOn_le_of_screenedLaplace {D : Set ℝ³} (hD : IsSmoothBoundedDomain D)
    {ρ : ℝ} (hρ : ρ ≠ 0) {φ w : ℝ³ → ℝ} (hφ : ContDiff ℝ 2 φ) (hw : ContDiff ℝ 1 w)
    (hpde : ∀ x ∈ D, -(ρ ^ 2) * Laplacian.laplacian φ x + φ x = 0)
    (hbdry : ∀ x ∈ frontier D, w x = φ x) :
    hydrophobicEnergyOn D ρ φ ≤ hydrophobicEnergyOn D ρ w := by
  let ψ : ℝ³ → ℝ := fun x ↦ w x - φ x; have hψ : ContDiff ℝ 1 ψ := hw.sub (hφ.of_le (by norm_num))
  have hexp := hydrophobicEnergyOn_add_smul hD ρ (hφ.of_le (by norm_num)) hψ 1
  rw [← show w = fun x ↦ φ x + 1 * ψ x from funext fun x ↦ by simp [ψ]] at hexp
  have hcross0 : ∫ x in D, (⟪∇ φ x, ∇ ψ x⟫_ℝ + (ρ ^ 2)⁻¹ * φ x * ψ x) = 0 := by
    rw [firstVariation_eq_integral_laplacian hD ρ hφ hψ fun x hx ↦ sub_eq_zero.mpr (hbdry x hx)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hlap : -Laplacian.laplacian φ x + (ρ ^ 2)⁻¹ * φ x = 0 := by
      have := hpde x hx; field_simp [pow_ne_zero 2 hρ]; linarith
    rw [hlap, zero_mul]
  rw [hexp, hcross0, mul_zero, zero_mul, add_zero, one_pow, mul_one]
  exact le_add_of_nonneg_right (hydrophobicEnergyOn_nonneg D ρ ψ)

/-- **Uniqueness for the Screened Laplace Dirichlet Problem** (`eq:hydrophilic_dirichlet`). -/
theorem eqOn_of_screenedLaplace_eq_frontier {D : Set ℝ³} (hD : IsSmoothBoundedDomain D)
    {ρ : ℝ} (hρ : ρ ≠ 0) {φ₁ φ₂ : ℝ³ → ℝ} (hφ₁ : ContDiff ℝ 2 φ₁) (hφ₂ : ContDiff ℝ 2 φ₂)
    (hpde₁ : ∀ x ∈ D, -(ρ ^ 2) * Laplacian.laplacian φ₁ x + φ₁ x = 0)
    (hpde₂ : ∀ x ∈ D, -(ρ ^ 2) * Laplacian.laplacian φ₂ x + φ₂ x = 0)
    (hbdry : ∀ x ∈ frontier D, φ₁ x = φ₂ x) : Set.EqOn φ₁ φ₂ D := by
  let u : ℝ³ → ℝ := fun x ↦ φ₁ x - φ₂ x; have hu : ContDiff ℝ 2 u := hφ₁.sub hφ₂
  have hpde_u : ∀ x ∈ D, -(ρ ^ 2) * Laplacian.laplacian u x + u x = 0 := fun x hx ↦ by
    rw [show u = φ₁ - φ₂ from rfl, hφ₁.contDiffAt.laplacian_sub hφ₂.contDiffAt]
    dsimp only [Pi.sub_apply]; linarith [hpde₁ x hx, hpde₂ x hx]
  obtain ⟨dFun, hd_cd, hd_pos, hd_zero, _, hd_grad⟩ :=
    TauCeti.PDE.exists_globalSmoothDefiningFunction (by norm_num : 2 ≤ 3) hD
  have hE0 : hydrophobicEnergyOn D ρ u = 0 := by
    rw [hydrophobicEnergyOn_eq_surfaceIntegral_of_definingFunction hD hd_cd hd_pos hd_zero
      (fun x hx ↦ (hd_grad x hx).1) hρ hu hpde_u]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier D] with x hx
    simp [u, hbdry x hx]
  let f : ℝ³ → ℝ := fun x ↦ ‖∇ u x‖ ^ 2 + (ρ ^ 2)⁻¹ * (u x) ^ 2
  have hf0 := eq_zero_of_continuous_nonneg_setIntegral_eq_zero hD
    (((continuous_grad (hu.of_le (by norm_num))).norm.pow 2).add
      (continuous_const.mul (hu.continuous.pow 2)))
    (fun x ↦ by positivity : ∀ x, 0 ≤ f x) (hydrophobicEnergyOn_def D ρ u ▸ hE0)
  intro x hx
  have hfx : ‖∇ u x‖ ^ 2 + (ρ ^ 2)⁻¹ * (u x) ^ 2 = 0 := by
    simpa [f, Pi.add_apply, Pi.mul_apply, Pi.pow_apply] using hf0 x hx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by
    nlinarith [hfx, sq_nonneg ‖∇ u x‖, sq_nonneg (u x), inv_pos.mpr (sq_pos_of_ne_zero hρ)]))

/-- Shifted cosine boundary data `f(θ) = (cos θ + 1) / 2` (`amphiphillic.tex:28`). -/
def hydrophobicShiftedCosine (θ : ℝ) : ℝ := (Real.cos θ + 1) / 2

theorem hydrophobicShiftedCosine_def (θ : ℝ) :
    hydrophobicShiftedCosine θ = (Real.cos θ + 1) / 2 := by rw [hydrophobicShiftedCosine]

theorem hydrophobicShiftedCosine_mem_Icc (θ : ℝ) :
    hydrophobicShiftedCosine θ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [hydrophobicShiftedCosine_def]
  exact ⟨by linarith [Real.neg_one_le_cos θ], by linarith [Real.cos_le_one θ]⟩

theorem hydrophobicShiftedCosine_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    hydrophobicShiftedCosine θ ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [hydrophobicShiftedCosine_def]
  have h1 : Real.cos θ < Real.cos 0 :=
    Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hθ.1.le, hθ.2.le⟩ hθ.1
  have h2 : Real.cos Real.pi < Real.cos θ :=
    Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩ (Set.right_mem_Icc.mpr Real.pi_pos.le) hθ.2
  rw [Real.cos_zero] at h1; rw [Real.cos_pi] at h2; exact ⟨by linarith, by linarith⟩

/-- Exterior hydrophobic Dirichlet BIE with `λ = ρ⁻¹` (`amphiphillic.tex:45`). -/
def IsAmphiphilicDirichletBIE {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) (ρ : ℝ)
    (f μ : ℝ³ → ℝ) : Prop :=
  ∀ x ∈ unionSurfaces c r,
    f x = (1 / 2 : ℝ) * μ x + particlesSL ρ⁻¹ c r μ x + particlesDL ρ⁻¹ c r μ x

theorem IsAmphiphilicDirichletBIE_def {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) (ρ : ℝ)
    (f μ : ℝ³ → ℝ) : IsAmphiphilicDirichletBIE c r ρ f μ = (∀ x ∈ unionSurfaces c r,
      f x = (1 / 2 : ℝ) * μ x + particlesSL ρ⁻¹ c r μ x + particlesDL ρ⁻¹ c r μ x) := by
  rw [IsAmphiphilicDirichletBIE]

@[simp]
theorem IsAmphiphilicDirichletBIE_iff {M : ℕ} {c : Fin M → ℝ³} {r : Fin M → ℝ} {ρ : ℝ}
    {f μ : ℝ³ → ℝ} : IsAmphiphilicDirichletBIE c r ρ f μ ↔ ∀ x ∈ unionSurfaces c r,
      f x = (1 / 2 : ℝ) * μ x + particlesSL ρ⁻¹ c r μ x + particlesDL ρ⁻¹ c r μ x := by
  rw [IsAmphiphilicDirichletBIE_def]

end VariationalAndBIE

/-! ### Amphiphilic Stress Tensor `T_J` and Divergence-Free Identity -/
section StressTensor

/-- Amphiphilic stress tensor (`eqn:Amphi_Tensor`, `amphiphillic.tex:52`). -/
def amphiphilicStressTensor (η ρ : ℝ) (φ : ℝ³ → ℝ) (x : ℝ³) : ℝ³ →L[ℝ] ℝ³ :=
  η • (((ρ ^ 2)⁻¹ * (φ x) ^ 2 + ‖∇ φ x‖ ^ 2) • ContinuousLinearMap.id ℝ ℝ³ -
    (2 : ℝ) • InnerProductSpace.rankOne ℝ (∇ φ x) (∇ φ x))

theorem amphiphilicStressTensor_def (η ρ : ℝ) (φ : ℝ³ → ℝ) (x : ℝ³) :
    amphiphilicStressTensor η ρ φ x =
      η • (((ρ ^ 2)⁻¹ * (φ x) ^ 2 + ‖∇ φ x‖ ^ 2) • ContinuousLinearMap.id ℝ ℝ³ -
        (2 : ℝ) • InnerProductSpace.rankOne ℝ (∇ φ x) (∇ φ x)) := by
  rw [amphiphilicStressTensor]

@[simp]
theorem amphiphilicStressTensor_apply (η ρ : ℝ) (φ : ℝ³ → ℝ) (x v : ℝ³) :
    amphiphilicStressTensor η ρ φ x v = η • (((ρ ^ 2)⁻¹ * (φ x) ^ 2 + ‖∇ φ x‖ ^ 2) • v -
      ((2 : ℝ) * ⟪∇ φ x, v⟫_ℝ) • ∇ φ x) := by
  rw [amphiphilicStressTensor_def]; simp only [smul_apply, sub_apply,
    ContinuousLinearMap.id_apply, InnerProductSpace.rankOne_apply, smul_smul]

/-- Exact match to `eqn:Amphi_Tensor`: `η ((φ² / ρ²) I + 2 ((1/2) ‖∇φ‖² I - ∇φ ⊗ ∇φ))`. -/
theorem amphiphilicStressTensor_eq_paper_form (η ρ : ℝ) (φ : ℝ³ → ℝ) (x : ℝ³) :
    amphiphilicStressTensor η ρ φ x =
      η • (((φ x) ^ 2 / ρ ^ 2) • ContinuousLinearMap.id ℝ ℝ³ +
        (2 : ℝ) • (((1 / 2 : ℝ) * ‖∇ φ x‖ ^ 2) • ContinuousLinearMap.id ℝ ℝ³ -
          InnerProductSpace.rankOne ℝ (∇ φ x) (∇ φ x))) := by
  ext v i; simp only [amphiphilicStressTensor_apply, smul_apply, add_apply, sub_apply,
    ContinuousLinearMap.id_apply, InnerProductSpace.rankOne_apply, PiLp.smul_apply,
    PiLp.add_apply, PiLp.sub_apply, smul_eq_mul, div_eq_inv_mul]; ring

/-- Relationship to `maxwellStress`: `T_J = η (ρ⁻² φ² I - 2 T_Max(1, φ))`. -/
theorem amphiphilicStressTensor_eq_sub_two_maxwellStress (η ρ : ℝ) (φ : ℝ³ → ℝ) (x : ℝ³) :
    amphiphilicStressTensor η ρ φ x =
      η • (((ρ ^ 2)⁻¹ * (φ x) ^ 2) • ContinuousLinearMap.id ℝ ℝ³ -
        (2 : ℝ) • maxwellStress 1 φ x) := by
  ext v i; simp only [amphiphilicStressTensor_apply, smul_apply, sub_apply,
    ContinuousLinearMap.id_apply, maxwellStress_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul]; ring

/-- Pointwise symmetry of `amphiphilicStressTensor`: `⟪T_J v, w⟫ = ⟪v, T_J w⟫`. -/
theorem amphiphilicStressTensor_isSymmetric (η ρ : ℝ) (φ : ℝ³ → ℝ) (x v w : ℝ³) :
    ⟪amphiphilicStressTensor η ρ φ x v, w⟫_ℝ = ⟪v, amphiphilicStressTensor η ρ φ x w⟫_ℝ := by
  simp only [amphiphilicStressTensor_apply, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, inner_sub_right]; rw [real_inner_comm (∇ φ x) v]; ring

/-- Coordinate-free divergence of `amphiphilicStressTensor` at any `C²` point `x`. -/
theorem divVec_amphiphilicStressTensor_eq (η ρ : ℝ) {φ : ℝ³ → ℝ} {x : ℝ³}
    (hφ : ContDiffAt ℝ 2 φ x) (v : ℝ³) :
    TauCeti.PDE.divVec (fun y ↦ amphiphilicStressTensor η ρ φ y v) x =
      2 * η * ⟪∇ φ x, v⟫_ℝ * ((ρ ^ 2)⁻¹ * φ x - Laplacian.laplacian φ x) := by
  let a : ℝ³ → ℝ := fun y ↦ η * ((ρ ^ 2)⁻¹ * (φ y) ^ 2 + ‖∇ φ y‖ ^ 2)
  let b : ℝ³ → ℝ := fun y ↦ -(2 * η) * ⟪∇ φ y, v⟫_ℝ
  have hrew : (fun y ↦ amphiphilicStressTensor η ρ φ y v) = fun y ↦ a y • v + b y • ∇ φ y :=
    funext fun y ↦ by
      simp [a, b, amphiphilicStressTensor_apply, smul_smul, sub_eq_add_neg]; ring_nf
  have hφ_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ φ y :=
    ((hφ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by simp)).mono
      fun _ hy ↦ hy.differentiableAt one_ne_zero
  have hφd : DifferentiableAt ℝ φ x := hφ.differentiableAt (by norm_num)
  have hgd : DifferentiableAt ℝ (∇ φ) x :=
    (hφ.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  let H : ℝ³ →L[ℝ] ℝ³ := fderiv ℝ (∇ φ) x
  have hsymm : ∀ u w : ℝ³, ⟪H u, w⟫_ℝ = ⟪u, H w⟫_ℝ := fun u w ↦
    TauCeti.isSymmetric_of_hasFDerivAt_gradient hφ_nhds hgd.hasFDerivAt u w
  have ha_grad : HasGradientAt a
      (η • ((2 * (ρ ^ 2)⁻¹ * φ x) • ∇ φ x + (2 : ℝ) • H (∇ φ x))) x := by
    have hsq : HasGradientAt (fun y ↦ (φ y) ^ 2) ((2 * φ x) • ∇ φ x) x := by
      change HasGradientAt ((fun z : ℝ ↦ z ^ 2) ∘ φ) ((2 * φ x) • ∇ φ x) x
      simpa using (hasDerivAt_pow 2 (φ x)).comp_hasGradientAt hφd.hasGradientAt
    have hnsq : HasGradientAt (fun y ↦ ‖∇ φ y‖ ^ 2) ((2 : ℝ) • H (∇ φ x)) x :=
      hasGradientAt_iff_hasFDerivAt.mpr (hgd.hasFDerivAt.norm_sq.congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ by
          simp only [InnerProductSpace.toDual_apply_apply, smul_apply,
            ContinuousLinearMap.comp_apply, innerSL_apply_apply, nsmul_eq_mul,
            Nat.cast_ofNat, real_inner_smul_left]
          change 2 * ⟪∇ φ x, H w⟫_ℝ = 2 * ⟪H (∇ φ x), w⟫_ℝ; rw [hsymm]))
    rw [hasGradientAt_iff_hasFDerivAt] at hsq hnsq ⊢
    exact (((hsq.const_mul (ρ ^ 2)⁻¹).add hnsq).const_mul η).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ by
        simp only [smul_apply, add_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
          real_inner_smul_left, inner_add_left]
        ring)
  have hb_grad : HasGradientAt b (-(2 * η) • H v) x := by
    have hinner : HasFDerivAt (fun y ↦ ⟪∇ φ y, v⟫_ℝ) ((innerSL ℝ v).comp H) x := by
      rw [show (fun y ↦ ⟪∇ φ y, v⟫_ℝ) = fun y ↦ (innerSL ℝ v) (∇ φ y) from
        funext fun y ↦ by rw [innerSL_apply_apply, real_inner_comm]]
      exact (innerSL ℝ v).hasFDerivAt.comp x hgd.hasFDerivAt
    exact hasGradientAt_iff_hasFDerivAt.mpr ((hinner.const_mul (-(2 * η))).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ by
        simp only [InnerProductSpace.toDual_apply_apply, smul_apply, ContinuousLinearMap.comp_apply,
          innerSL_apply_apply, smul_eq_mul, real_inner_smul_left]
        change -(2 * η) * ⟪v, H w⟫_ℝ = -(2 * η) * ⟪H v, w⟫_ℝ; rw [hsymm]))
  have hfun : (fun y ↦ amphiphilicStressTensor η ρ φ y v) =
      fun y ↦ (a • fun _ : ℝ³ ↦ v) y + (b • ∇ φ) y := hrew
  have hdiv_add := TauCeti.PDE.divVec_add
    (ha_grad.differentiableAt.smul (differentiableAt_const v))
    (hb_grad.differentiableAt.smul hgd)
  rw [hfun, hdiv_add]
  change divVec (fun y ↦ a y • v) x + divVec (fun y ↦ b y • ∇ φ y) x = _
  rw [TauCeti.PDE.divVec_smul_fun ha_grad.differentiableAt (differentiableAt_const v),
    TauCeti.PDE.divVec_smul_fun hb_grad.differentiableAt hgd, ha_grad.gradient, hb_grad.gradient,
    TauCeti.PDE.divVec_gradient_eq_laplacian hφ]
  have hdiv_v0 : TauCeti.PDE.divVec (fun _ : ℝ³ ↦ v) x = 0 := by
    rw [TauCeti.PDE.divVec_eq_sum_single (differentiableAt_const v)]; simp
  simp only [hdiv_v0, mul_zero, add_zero, b, inner_add_left, real_inner_smul_left,
    hsymm v (∇ φ x)]
  rw [real_inner_comm v (H (∇ φ x))]; ring

/-- **Divergence-Free Identity**: `divVec (y ↦ T_J(y) v) x = 0` for `C²` solutions of
`-ρ² Δφ + φ = 0` (`ρ ≠ 0`). -/
theorem divVec_amphiphilicStressTensor_eq_zero (η : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) {φ : ℝ³ → ℝ}
    {x : ℝ³} (hφ : ContDiffAt ℝ 2 φ x)
    (hpde : -(ρ ^ 2) * Laplacian.laplacian φ x + φ x = 0) (v : ℝ³) :
    TauCeti.PDE.divVec (fun y ↦ amphiphilicStressTensor η ρ φ y v) x = 0 := by
  rw [divVec_amphiphilicStressTensor_eq η ρ hφ v]
  have hlap : (ρ ^ 2)⁻¹ * φ x - Laplacian.laplacian φ x = 0 := by
    field_simp [pow_ne_zero 2 hρ]; linarith
  rw [hlap, mul_zero]

/-- Coordinate divergence-free identity along every standard basis vector. -/
theorem divVec_amphiphilicStressTensor_single_eq_zero (η : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    {φ : ℝ³ → ℝ} {x : ℝ³} (hφ : ContDiffAt ℝ 2 φ x)
    (hpde : -(ρ ^ 2) * Laplacian.laplacian φ x + φ x = 0) (i : Fin 3) :
    TauCeti.PDE.divVec (fun y ↦ amphiphilicStressTensor η ρ φ y (EuclideanSpace.single i 1)) x =
      0 :=
  divVec_amphiphilicStressTensor_eq_zero η hρ hφ hpde (EuclideanSpace.single i 1)

end StressTensor

/-! ### Appendix D.1: Amphiphilic Nondimensionalization -/
section Nondimensionalization

/-- Gradient scaling under `φ(x) = φ_c φ'(L⁻¹ x)`. -/
theorem gradient_comp_inv_smul {φ_c L : ℝ} (hL : L ≠ 0) {φ' : ℝ³ → ℝ} {x' : ℝ³}
    (hφ' : DifferentiableAt ℝ φ' x') :
    ∇ (fun y ↦ φ_c * φ' (L⁻¹ • y)) (L • x') = (φ_c * L⁻¹) • ∇ φ' x' := by
  have hinv : L⁻¹ • (L • x') = x' := inv_smul_smul₀ hL x'
  have hφ'_at : HasFDerivAt φ' (fderiv ℝ φ' x') (L⁻¹ • (L • x')) := by
    rw [hinv]; exact hφ'.hasFDerivAt
  have hcomp := hφ'_at.comp (L • x') ((hasFDerivAt_id (L • x')).const_smul L⁻¹)
  refine (hasGradientAt_iff_hasFDerivAt.mpr
    ((hcomp.const_mul φ_c).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_))).gradient
  have hfd : fderiv ℝ φ' x' w = ⟪∇ φ' x', w⟫_ℝ := by
    rw [← InnerProductSpace.toDual_apply_apply]
    exact congrArg (fun M : ℝ³ →L[ℝ] ℝ ↦ M w)
      (hasGradientAt_iff_hasFDerivAt.mp hφ'.hasGradientAt).fderiv
  rw [InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_apply,
    ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    map_smul, smul_eq_mul, hfd]; ring

/-- **Appendix D.1 Stress Tensor Nondimensionalization** (`Appendix.tex:153-163`). -/
theorem amphiphilicStressTensor_nondim {lam L φ_c : ℝ} (hL : L ≠ 0) (hL_eq : L = lam⁻¹)
    {φ φ' : ℝ³ → ℝ} (hφ : φ = fun y ↦ φ_c * φ' (L⁻¹ • y)) {x' : ℝ³}
    (hφ' : DifferentiableAt ℝ φ' x') :
    amphiphilicStressTensor 1 (1 / lam) φ (L • x') =
      (φ_c ^ 2 / L ^ 2) • amphiphilicStressTensor 1 1 φ' x' := by
  subst hφ; have hgrad := gradient_comp_inv_smul (φ_c := φ_c) hL hφ'
  have hinv : L⁻¹ • (L • x') = x' := inv_smul_smul₀ hL x'
  have hlam : 1 / lam = L := by rw [one_div, hL_eq]
  ext v i; simp only [amphiphilicStressTensor_apply, smul_apply, hgrad, hinv, hlam, one_pow,
    inv_one, one_mul, real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; field_simp [hL]

/-- Scaling of `-L² Δφ + φ` under `φ(y) = φ_c φ'(L⁻¹ y)`. -/
theorem screenedLaplace_nondim {L φ_c : ℝ} (hL : L ≠ 0) {φ' : ℝ³ → ℝ} {x' : ℝ³}
    (hφ' : ContDiffAt ℝ 2 φ' x') :
    -(L ^ 2) * Laplacian.laplacian (fun y ↦ φ_c * φ' (L⁻¹ • y)) (L • x') +
        φ_c * φ' (L⁻¹ • (L • x')) = φ_c * (-Laplacian.laplacian φ' x' + φ' x') := by
  have hinv : L⁻¹ • (L • x') = x' := inv_smul_smul₀ hL x'
  have hsmul_lap : Laplacian.laplacian (fun y ↦ φ_c * φ' (L⁻¹ • y)) (L • x') =
      φ_c * Laplacian.laplacian (fun y ↦ φ' (L⁻¹ • y)) (L • x') :=
    InnerProductSpace.laplacian_smul φ_c ((hinv ▸ hφ').comp (L • x')
      ((contDiff_id : ContDiff ℝ 2 (id : ℝ³ → ℝ³)).const_smul L⁻¹).contDiffAt)
  rw [hsmul_lap, TauCeti.laplacian_comp_smul_right L⁻¹ φ']
  simp only [smul_eq_mul, hinv]; field_simp [hL]

/-- Viscous vs. amphiphilic stress balance (`Appendix.tex:161-172`). -/
theorem stress_pressure_ratio_iff {φ_c L μ_v u_c : ℝ} (hpi_v : μ_v * u_c / L ≠ 0)
    (T'_S T'_H : ℝ³ →L[ℝ] ℝ³) : (μ_v * u_c / L) • T'_S = (φ_c ^ 2 / L ^ 2) • T'_H ↔
      T'_S = ((φ_c ^ 2 / L ^ 2) / (μ_v * u_c / L)) • T'_H := by
  constructor
  · intro h
    calc T'_S = (μ_v * u_c / L)⁻¹ • ((μ_v * u_c / L) • T'_S) := by
          rw [smul_smul, inv_mul_cancel₀ hpi_v, one_smul]
      _ = (μ_v * u_c / L)⁻¹ • ((φ_c ^ 2 / L ^ 2) • T'_H) := by rw [h]
      _ = ((φ_c ^ 2 / L ^ 2) / (μ_v * u_c / L)) • T'_H := by rw [smul_smul]; congr 1; field_simp
  · intro h; rw [h, smul_smul, mul_div_cancel₀ _ hpi_v]

end Nondimensionalization
end Papers.arxiv_2104_14068
end
