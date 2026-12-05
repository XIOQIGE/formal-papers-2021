module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengwu Guo, Andrea Manzoni, Maurice Amendt,
   Paolo Conti, Jan S. Hesthaven, "Multi-fidelity regression using artificial neural networks:
   efficient approximation of parameter-dependent output quantities", arXiv:2102.13403 (v1),
   https://arxiv.org/abs/2102.13403, DOI: https://doi.org/10.1016/j.cma.2021.114378. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ConvexPolyhedronSobolev.ComplexHelmholtz
public import PaperLib.Analysis.Sobolev.ComplexW12.Basic
public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.ComplexBabuska
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier

import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Acoustic Horn Parametrized Helmholtz PDE, Sobolev Trace, and Weak Formulation

Formalization of Section 5 (`Numerical results (II): application to parametrized PDEs`, Eqs.
(15)–(16) and Sections 5.1–5.2) and the continuous weak formulation in Appendix B (`HF and LF
models for the acoustic horn problem`, Eqs. (17)–(18)) of Mengwu Guo, Andrea Manzoni, Maurice
Amendt, Paolo Conti, and Jan S. Hesthaven, *Multi-fidelity regression using artificial neural
networks: efficient approximation of parameter-dependent output quantities* (`arXiv:2102.13403v1`),
proved under standard Lean axioms.

## Main declarations

* `AcousticHorn.hornSoundSpeed`, `AcousticHorn.hornFarFieldRadius`,
  `AcousticHorn.hornInletAmplitude`, `AcousticHorn.hornAngularFreq`, `AcousticHorn.hornWaveNumber`,
  `AcousticHorn.hornOneParamDomain`, `AcousticHorn.hornFiveParamDomain`,
  `AcousticHorn.mem_hornFiveParamDomain_zero_of_mem_Icc`: acoustic horn physical constants,
  wave-number dispersion relation, and $p = 1$ and $p = 5$ parameter domains.
* `AcousticHorn.rbfGramMatrix`, `AcousticHorn.rbfVerticalDeformation`,
  `AcousticHorn.rbfVerticalDeformation_zero`, `AcousticHorn.rbfVerticalDeformation_controlPoint`,
  `AcousticHorn.rbfVerticalDeformation_injective_of_lipschitz`, `AcousticHorn.deformedDomain`:
  radial-basis-function vertical control-point shape parametrization and homeomorphic deformed
  domain $\Omega(\boldsymbol{\mu}_g)$.
* `AcousticHorn.acousticPressure`, `AcousticHorn.realAcousticPressure`,
  `AcousticHorn.realAcousticPressure_wave_eq`: time-harmonic acoustic pressure representation
  $P(\mathbf{x}, t) = \mathrm{Re}(p(\mathbf{x}) e^{i \omega t})$ and implication from the
  steady-state Helmholtz equation to the acoustic wave equation.
* `AcousticHorn.w12FrontierTrace`, `AcousticHorn.w12BoundaryTrace`,
  `AcousticHorn.polyhedronBoundaryTrace`: canonical complex $W^{1,2}(\Omega; \mathbb{C})$ boundary
  trace operators on bounded Lipschitz domains and bounded convex polyhedra.
* `AcousticHorn.acousticHornHelmholtzForm`, `AcousticHorn.acousticHornLoadForm`,
  `AcousticHorn.re_acousticHornHelmholtzForm_self`,
  `AcousticHorn.im_acousticHornHelmholtzForm_self`,
  `AcousticHorn.garding_acousticHornHelmholtzForm`,
  `AcousticHorn.boundaryTrace_eq_zero_of_acousticHornHelmholtzForm_self_eq_zero`,
  `AcousticHorn.acousticHorn_galerkin_orthog`, `AcousticHorn.acousticHorn_cea_quasi_optimality`:
  continuous sesquilinear Helmholtz form and conjugate-linear inlet load functional (Eqs.
  (17)–(18)), energy and radiation-dissipation identities, Gårding inequality, Galerkin
  orthogonality, and Babuška–Céa quasi-optimality.

## Source correspondence

From `main.tex` (`arXiv:2102.13403v1`):

* Section 5 (`\label{eq: Helmholtz_system}`, `\label{fig:geom_horn}`, lines 507–543):
  `hornSoundSpeed`, `hornFarFieldRadius`, `hornInletAmplitude`, `hornAngularFreq`,
  `hornWaveNumber`, `rbfGramMatrix`, `rbfVerticalDeformation`, `rbfVerticalDeformation_zero`,
  `rbfVerticalDeformation_controlPoint`, `rbfVerticalDeformation_injective_of_lipschitz`,
  `deformedDomain`, `acousticPressure`, `realAcousticPressure`, `realAcousticPressure_wave_eq`.
* Sections 5.1–5.2 (`\label{tab: Comp_det_1}`, `\label{tab: Comp_det_5}`, lines 546–656):
  `hornOneParamDomain`, `hornFiveParamDomain`, `mem_hornFiveParamDomain_zero_of_mem_Icc`.
* Appendix B (`\label{eq: weak_form}`, lines 746–757): `w12FrontierTrace`, `w12BoundaryTrace`,
  `polyhedronBoundaryTrace`, `acousticHornHelmholtzForm`, `acousticHornLoadForm`,
  `re_acousticHornHelmholtzForm_self`, `im_acousticHornHelmholtzForm_self`,
  `garding_acousticHornHelmholtzForm`,
  `boundaryTrace_eq_zero_of_acousticHornHelmholtzForm_self_eq_zero`,
  `acousticHorn_galerkin_orthog`, `acousticHorn_cea_quasi_optimality`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2102_13403

namespace AcousticHorn

open scoped Matrix ComplexConjugate ENNReal InnerProductSpace NNReal Topology
open Finset Laplacian MeasureTheory Metric Module Set TopologicalSpace TauCeti

/-! ### Section 5: Physical Constants and Parameter Domains -/

section AcousticParameters

/-- Speed of sound $c = 340\text{ cm s}^{-1}$ in the acoustic horn waveguide. -/
@[expose] def hornSoundSpeed : ℝ := 340

theorem hornSoundSpeed_def : hornSoundSpeed = 340 := rfl

/-- Far-field absorbing boundary radius $R = 1$. -/
@[expose] def hornFarFieldRadius : ℝ := 1

theorem hornFarFieldRadius_def : hornFarFieldRadius = 1 := rfl

/-- Incoming planar-wave amplitude $A = 1$ on the inlet boundary $\Gamma_i$. -/
@[expose] def hornInletAmplitude : ℝ := 1

theorem hornInletAmplitude_def : hornInletAmplitude = 1 := rfl

/-- Angular frequency $\omega = 2\pi f$ associated with frequency $f$. -/
@[expose] noncomputable def hornAngularFreq (f : ℝ) : ℝ := 2 * Real.pi * f

theorem hornAngularFreq_def (f : ℝ) : hornAngularFreq f = 2 * Real.pi * f := rfl

/-- Positivity of `hornAngularFreq f` when `0 < f`. -/
theorem hornAngularFreq_pos {f : ℝ} (hf : 0 < f) : 0 < hornAngularFreq f :=
  mul_pos (mul_pos two_pos Real.pi_pos) hf

/-- Wave number $k = \omega / c = 2\pi f / c$. -/
@[expose] noncomputable def hornWaveNumber (f c : ℝ) : ℝ := hornAngularFreq f / c

theorem hornWaveNumber_def (f c : ℝ) : hornWaveNumber f c = hornAngularFreq f / c := rfl

/-- Positivity of `hornWaveNumber f c` when `0 < f` and `0 < c`. -/
theorem hornWaveNumber_pos {f c : ℝ} (hf : 0 < f) (hc : 0 < c) : 0 < hornWaveNumber f c :=
  div_pos (hornAngularFreq_pos hf) hc

/-- One-parameter frequency domain $\mathcal{D}_1 = [10, 1800]$ (Section 5.1). -/
@[expose] def hornOneParamDomain : Set ℝ := Set.Icc 10 1800

theorem hornOneParamDomain_def : hornOneParamDomain = Set.Icc 10 1800 := rfl

/-- Five-parameter frequency-and-shape domain
$\mathcal{D}_5 = [50, 1000] \times [-0.03, 0.03]^4$ (Section 5.2). -/
@[expose] def hornFiveParamDomain : Set (ℝ × (Fin 4 → ℝ)) :=
  {μ | μ.1 ∈ Set.Icc 50 1000 ∧ ∀ j : Fin 4, μ.2 j ∈ Set.Icc (-0.03) 0.03}

theorem hornFiveParamDomain_def :
    hornFiveParamDomain =
      {μ | μ.1 ∈ Set.Icc 50 1000 ∧ ∀ j : Fin 4, μ.2 j ∈ Set.Icc (-0.03) 0.03} := rfl

/-- Every frequency $f \in [50, 1000] \subset \mathcal{D}_1$ embeds into $\mathcal{D}_5$ at zero
geometric displacement $\boldsymbol{\mu}_g = 0$. -/
theorem mem_hornFiveParamDomain_zero_of_mem_Icc {f : ℝ} (hf : f ∈ Set.Icc (50 : ℝ) 1000) :
    f ∈ hornOneParamDomain ∧ (f, (0 : Fin 4 → ℝ)) ∈ hornFiveParamDomain := by
  refine ⟨⟨by linarith [hf.1], by linarith [hf.2]⟩, hf, fun _ ↦ ?_⟩
  simp only [Pi.zero_apply, Set.mem_Icc]
  constructor <;> norm_num

end AcousticParameters

/-! ### Section 5: RBF Vertical Control-Point Shape Deformation -/

section RBFShapeDeformation

/-- Radial-basis-function Gram matrix $G_{ij} = \varphi(\|\mathbf{c}_i - \mathbf{c}_j\|)$ at the
four control points $\mathbf{c}_0, \ldots, \mathbf{c}_3$. -/
@[expose] noncomputable def rbfGramMatrix {F : Type*} [SeminormedAddCommGroup F]
    (φ : ℝ → ℝ) (c : Fin 4 → F) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ φ ‖c i - c j‖

theorem rbfGramMatrix_def {F : Type*} [SeminormedAddCommGroup F]
    (φ : ℝ → ℝ) (c : Fin 4 → F) :
    rbfGramMatrix φ c = Matrix.of fun i j ↦ φ ‖c i - c j‖ := rfl

@[simp, grind =]
theorem rbfGramMatrix_apply {F : Type*} [SeminormedAddCommGroup F]
    (φ : ℝ → ℝ) (c : Fin 4 → F) (i j : Fin 4) :
    rbfGramMatrix φ c i j = φ ‖c i - c j‖ := rfl

/-- Radial-basis-function vertical control-point deformation mapping
$\mathbf{T}(\mathbf{x}; \boldsymbol{\mu}_g) = \mathbf{x} +
\left(\sum_{j=0}^{3} (G^{-1}\boldsymbol{\mu}_g)_j \varphi(\|\mathbf{x} - \mathbf{c}_j\|)\right)
\mathbf{e}_{\mathrm{vert}}$ interpolating vertical displacements $\boldsymbol{\mu}_g \in
\mathbb{R}^4$ at the four control points $\mathbf{c}_0, \ldots, \mathbf{c}_3$. -/
@[expose] noncomputable def rbfVerticalDeformation {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (φ : ℝ → ℝ) (c : Fin 4 → F) (eVert : F) (μg : Fin 4 → ℝ) (x : F) : F :=
  x + (∑ j : Fin 4, ((rbfGramMatrix φ c)⁻¹ *ᵥ μg) j * φ ‖x - c j‖) • eVert

theorem rbfVerticalDeformation_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : ℝ → ℝ) (c : Fin 4 → F) (eVert : F) (μg : Fin 4 → ℝ) (x : F) :
    rbfVerticalDeformation φ c eVert μg x =
      x + (∑ j : Fin 4, ((rbfGramMatrix φ c)⁻¹ *ᵥ μg) j * φ ‖x - c j‖) • eVert := rfl

theorem rbfVerticalDeformation_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : ℝ → ℝ) (c : Fin 4 → F) (eVert : F) (μg : Fin 4 → ℝ) (x : F) :
    rbfVerticalDeformation φ c eVert μg x =
      x + (∑ j : Fin 4, ((rbfGramMatrix φ c)⁻¹ *ᵥ μg) j * φ ‖x - c j‖) • eVert := rfl

/-- At zero control-point displacements $\boldsymbol{\mu}_g = 0$, `rbfVerticalDeformation`
reduces to the identity mapping on the reference domain. -/
@[simp, grind =]
theorem rbfVerticalDeformation_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : ℝ → ℝ) (c : Fin 4 → F) (eVert : F) (x : F) :
    rbfVerticalDeformation φ c eVert 0 x = x := by
  simp [rbfVerticalDeformation_def]

/-- Exact control-point interpolation: when `IsUnit (rbfGramMatrix φ c).det`,
$\mathbf{T}(\mathbf{c}_i; \boldsymbol{\mu}_g) = \mathbf{c}_i + \mu_{g,i}
\mathbf{e}_{\mathrm{vert}}$ for every control point $i \in \{0, 1, 2, 3\}$. -/
theorem rbfVerticalDeformation_controlPoint {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (φ : ℝ → ℝ) (c : Fin 4 → F) (eVert : F)
    (hG : IsUnit (rbfGramMatrix φ c).det) (μg : Fin 4 → ℝ) (i : Fin 4) :
    rbfVerticalDeformation φ c eVert μg (c i) = c i + μg i • eVert := by
  rw [rbfVerticalDeformation_def]
  congr 2
  have hsum : (∑ j : Fin 4, ((rbfGramMatrix φ c)⁻¹ *ᵥ μg) j * φ ‖c i - c j‖) =
      ((rbfGramMatrix φ c * (rbfGramMatrix φ c)⁻¹) *ᵥ μg) i := by
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [rbfGramMatrix_apply, mul_comm]
  rw [hsum, Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec]

/-- Global injectivity of `rbfVerticalDeformation` when the vertical displacement field has
Lipschitz constant $K < 1$. -/
theorem rbfVerticalDeformation_injective_of_lipschitz {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {φ : ℝ → ℝ} {c : Fin 4 → F} {eVert : F} {μg : Fin 4 → ℝ}
    {K : ℝ≥0} (hLip : LipschitzWith K
      (fun x ↦ (∑ j : Fin 4, ((rbfGramMatrix φ c)⁻¹ *ᵥ μg) j * φ ‖x - c j‖) • eVert))
    (hK : (K : ℝ) < 1) :
    Function.Injective (rbfVerticalDeformation φ c eVert μg) := by
  intro x y hxy
  have hsub : x - y =
      ((∑ j : Fin 4, ((rbfGramMatrix φ c)⁻¹ *ᵥ μg) j * φ ‖y - c j‖) • eVert) -
      ((∑ j : Fin 4, ((rbfGramMatrix φ c)⁻¹ *ᵥ μg) j * φ ‖x - c j‖) • eVert) := by
    have h1 : x + (∑ j : Fin 4, ((rbfGramMatrix φ c)⁻¹ *ᵥ μg) j * φ ‖x - c j‖) • eVert =
        y + (∑ j : Fin 4, ((rbfGramMatrix φ c)⁻¹ *ᵥ μg) j * φ ‖y - c j‖) • eVert := hxy
    exact sub_eq_sub_iff_add_eq_add.mpr (h1.trans (add_comm y _))
  have hnorm : ‖x - y‖ ≤ (K : ℝ) * ‖x - y‖ := by
    calc ‖x - y‖
        = dist ((∑ j : Fin 4, ((rbfGramMatrix φ c)⁻¹ *ᵥ μg) j * φ ‖y - c j‖) • eVert)
            ((∑ j : Fin 4, ((rbfGramMatrix φ c)⁻¹ *ᵥ μg) j * φ ‖x - c j‖) • eVert) := by
          rw [hsub, dist_eq_norm]
      _ ≤ (K : ℝ) * dist y x := hLip.dist_le_mul y x
      _ = (K : ℝ) * ‖x - y‖ := by rw [dist_comm, dist_eq_norm]
  have hzero : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Explicit Lipschitz constant bound for the RBF displacement field from `LipschitzWith L φ`. -/
theorem lipschitzWith_rbfVerticalDisplacement {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {φ : ℝ → ℝ} {L : ℝ≥0} (hφ : LipschitzWith L φ)
    (c : Fin 4 → F) (eVert : F) (μg : Fin 4 → ℝ) :
    LipschitzWith
      ⟨(∑ j : Fin 4, |((rbfGramMatrix φ c)⁻¹ *ᵥ μg) j|) * (L : ℝ) * ‖eVert‖, by positivity⟩
      (fun x ↦ (∑ j : Fin 4, ((rbfGramMatrix φ c)⁻¹ *ᵥ μg) j * φ ‖x - c j‖) • eVert) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, ← Finset.sum_sub_distrib]
  have hsum :
      |∑ j : Fin 4, (((rbfGramMatrix φ c)⁻¹ *ᵥ μg) j * φ ‖x - c j‖ -
        ((rbfGramMatrix φ c)⁻¹ *ᵥ μg) j * φ ‖y - c j‖)| ≤
      (∑ j : Fin 4, |((rbfGramMatrix φ c)⁻¹ *ᵥ μg) j|) * (L : ℝ) * ‖x - y‖ := by
    calc |∑ j : Fin 4, (((rbfGramMatrix φ c)⁻¹ *ᵥ μg) j * φ ‖x - c j‖ -
            ((rbfGramMatrix φ c)⁻¹ *ᵥ μg) j * φ ‖y - c j‖)|
        ≤ ∑ j : Fin 4, |((rbfGramMatrix φ c)⁻¹ *ᵥ μg) j * φ ‖x - c j‖ -
            ((rbfGramMatrix φ c)⁻¹ *ᵥ μg) j * φ ‖y - c j‖| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin 4, |((rbfGramMatrix φ c)⁻¹ *ᵥ μg) j| * |φ ‖x - c j‖ - φ ‖y - c j‖| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← mul_sub, abs_mul]
      _ ≤ ∑ j : Fin 4, |((rbfGramMatrix φ c)⁻¹ *ᵥ μg) j| * ((L : ℝ) * ‖x - y‖) := by
          refine Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have h1 : |φ ‖x - c j‖ - φ ‖y - c j‖| ≤ (L : ℝ) * |‖x - c j‖ - ‖y - c j‖| := by
            simpa [Real.dist_eq] using hφ.dist_le_mul ‖x - c j‖ ‖y - c j‖
          have h2 : |‖x - c j‖ - ‖y - c j‖| ≤ ‖x - y‖ := by
            simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x - c j) (y - c j)
          exact h1.trans (mul_le_mul_of_nonneg_left h2 L.coe_nonneg)
      _ = (∑ j : Fin 4, |((rbfGramMatrix φ c)⁻¹ *ᵥ μg) j|) * (L : ℝ) * ‖x - y‖ := by
          rw [← Finset.sum_mul, mul_assoc]
  calc |∑ j : Fin 4, (((rbfGramMatrix φ c)⁻¹ *ᵥ μg) j * φ ‖x - c j‖ -
          ((rbfGramMatrix φ c)⁻¹ *ᵥ μg) j * φ ‖y - c j‖)| * ‖eVert‖
      ≤ ((∑ j : Fin 4, |((rbfGramMatrix φ c)⁻¹ *ᵥ μg) j|) * (L : ℝ) * ‖x - y‖) * ‖eVert‖ :=
        mul_le_mul_of_nonneg_right hsum (norm_nonneg eVert)
    _ = ((∑ j : Fin 4, |((rbfGramMatrix φ c)⁻¹ *ᵥ μg) j|) * (L : ℝ) * ‖eVert‖) *
          dist x y := by
        rw [dist_eq_norm]; ring

/-- Deformed open domain $\Omega(\boldsymbol{\mu}_g) = \mathbf{T}(\Omega; \boldsymbol{\mu}_g)$
under a contractive RBF vertical control-point displacement field. -/
noncomputable def deformedDomain {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (φ : ℝ → ℝ) (c : Fin 4 → F) (eVert : F) (μg : Fin 4 → ℝ)
    (Ω : Opens F) {K : ℝ≥0}
    (hLip : LipschitzWith K
      (fun x ↦ (∑ j : Fin 4, ((rbfGramMatrix φ c)⁻¹ *ᵥ μg) j * φ ‖x - c j‖) • eVert))
    (hK : (K : ℝ) < 1) : Opens F :=
  ⟨rbfVerticalDeformation φ c eVert μg '' (Ω : Set F), by
    classical
    let disp : F → F :=
      fun x ↦ (∑ j : Fin 4, ((rbfGramMatrix φ c)⁻¹ *ᵥ μg) j * φ ‖x - c j‖) • eVert
    have hcont : ∀ y : F, ContractingWith K (fun x ↦ y - disp x) := fun y ↦
      ⟨hK, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
        simpa [dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev] using
          hLip.dist_le_mul x₁ x₂⟩
    let invFun : F → F :=
      fun y ↦ ((hcont y).exists_fixedPoint 0 (edist_lt_top _ _).ne).choose
    have hfix : ∀ y : F, invFun y + disp (invFun y) = y := fun y ↦ by
      have hf : Function.IsFixedPt (fun x ↦ y - disp x) (invFun y) :=
        ((hcont y).exists_fixedPoint 0 (edist_lt_top _ _).ne).choose_spec.1
      change y - disp (invFun y) = invFun y at hf
      exact (sub_eq_iff_eq_add.mp hf).symm
    have hinv_lip : ∀ y₁ y₂ : F, (1 - (K : ℝ)) * ‖invFun y₁ - invFun y₂‖ ≤ ‖y₁ - y₂‖ := by
      intro y₁ y₂
      have h1 : y₁ - y₂ = (invFun y₁ - invFun y₂) + (disp (invFun y₁) - disp (invFun y₂)) := by
        conv_lhs => rw [← hfix y₁, ← hfix y₂]
        abel
      have h2 : ‖invFun y₁ - invFun y₂‖ ≤
          ‖y₁ - y₂‖ + ‖disp (invFun y₁) - disp (invFun y₂)‖ := by
        have : invFun y₁ - invFun y₂ = (y₁ - y₂) - (disp (invFun y₁) - disp (invFun y₂)) :=
          eq_sub_of_add_eq h1.symm
        rw [this]
        exact norm_sub_le _ _
      have h3 : ‖disp (invFun y₁) - disp (invFun y₂)‖ ≤
          (K : ℝ) * ‖invFun y₁ - invFun y₂‖ := by
        simpa [dist_eq_norm] using hLip.dist_le_mul (invFun y₁) (invFun y₂)
      linarith
    let homeo : F ≃ₜ F :=
      { toFun := rbfVerticalDeformation φ c eVert μg
        invFun := invFun
        left_inv := fun x ↦
          rbfVerticalDeformation_injective_of_lipschitz hLip hK (hfix _)
        right_inv := hfix
        continuous_toFun := continuous_id.add hLip.continuous
        continuous_invFun := by
          rw [Metric.continuous_iff]
          intro y ε hε
          refine ⟨(1 - (K : ℝ)) * ε, mul_pos (sub_pos.mpr hK) hε, fun y' hy' ↦ ?_⟩
          rw [dist_eq_norm] at hy' ⊢
          have hle := hinv_lip y' y
          have h1K : 0 < 1 - (K : ℝ) := sub_pos.mpr hK
          nlinarith }
    exact homeo.isOpenMap _ Ω.isOpen⟩

theorem coe_deformedDomain {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (φ : ℝ → ℝ) (c : Fin 4 → F) (eVert : F) (μg : Fin 4 → ℝ)
    (Ω : Opens F) {K : ℝ≥0}
    (hLip : LipschitzWith K
      (fun x ↦ (∑ j : Fin 4, ((rbfGramMatrix φ c)⁻¹ *ᵥ μg) j * φ ‖x - c j‖) • eVert))
    (hK : (K : ℝ) < 1) :
    (deformedDomain φ c eVert μg Ω hLip hK : Set F) =
      rbfVerticalDeformation φ c eVert μg '' (Ω : Set F) := by
  rfl

/-- Boundedness of `deformedDomain` whenever `Ω` is bounded. -/
theorem isBounded_deformedDomain {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (φ : ℝ → ℝ) (c : Fin 4 → F) (eVert : F) (μg : Fin 4 → ℝ)
    (Ω : Opens F) {K : ℝ≥0}
    (hLip : LipschitzWith K
      (fun x ↦ (∑ j : Fin 4, ((rbfGramMatrix φ c)⁻¹ *ᵥ μg) j * φ ‖x - c j‖) • eVert))
    (hK : (K : ℝ) < 1) (hb : Bornology.IsBounded (Ω : Set F)) :
    Bornology.IsBounded (deformedDomain φ c eVert μg Ω hLip hK : Set F) := by
  have hTLip : LipschitzWith (1 + K) (rbfVerticalDeformation φ c eVert μg) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, rbfVerticalDeformation_def, rbfVerticalDeformation_def,
      add_sub_add_comm]
    calc ‖(x - y) + ((∑ j : Fin 4, ((rbfGramMatrix φ c)⁻¹ *ᵥ μg) j * φ ‖x - c j‖) • eVert -
            (∑ j : Fin 4, ((rbfGramMatrix φ c)⁻¹ *ᵥ μg) j * φ ‖y - c j‖) • eVert)‖
        ≤ ‖x - y‖ + ‖(∑ j : Fin 4, ((rbfGramMatrix φ c)⁻¹ *ᵥ μg) j * φ ‖x - c j‖) • eVert -
            (∑ j : Fin 4, ((rbfGramMatrix φ c)⁻¹ *ᵥ μg) j * φ ‖y - c j‖) • eVert‖ :=
          norm_add_le _ _
      _ ≤ ‖x - y‖ + (K : ℝ) * ‖x - y‖ := by
          gcongr; simpa [dist_eq_norm] using hLip.dist_le_mul x y
      _ = ((1 + K : ℝ≥0) : ℝ) * dist x y := by
          rw [dist_eq_norm, NNReal.coe_add, NNReal.coe_one]; ring
  exact hTLip.isBounded_image hb

/-- Invertibility of the Gaussian RBF Gram matrix `rbfGramMatrix (fun r ↦ Real.exp (-t * r ^ 2)) c`
for any `t > 0` and any 4 distinct control points `c : Fin 4 → F`. -/
theorem isUnit_rbfGramMatrix_gaussian {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {t : ℝ} (ht : 0 < t)
    {c : Fin 4 → F} (hc : Function.Injective c) :
    IsUnit (rbfGramMatrix (fun r ↦ Real.exp (-t * r ^ 2)) c).det := by
  have hcpd := (Matrix.isStrictlyCPD_iff.mp
    (RadialBasis.isStrictlyCPD_bot_gaussianKernel (V := F) ht)).2
  have hposdef : (rbfGramMatrix (fun r ↦ Real.exp (-t * r ^ 2)) c).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun w hw ↦ ?_
    · ext i j
      simp [rbfGramMatrix_apply, norm_sub_rev]
    · have hsum := hcpd 3 c hc w hw (by simp)
      simpa [dotProduct, Matrix.mulVec, rbfGramMatrix_apply,
        RadialBasis.gaussianKernel_def, mul_assoc, mul_comm, mul_left_comm, Finset.mul_sum]
        using hsum
  exact hposdef.det_pos.ne'.isUnit

end RBFShapeDeformation

/-! ### Section 5: Time-Harmonic Acoustic Pressure and Wave Equation -/

section TimeHarmonicWave

/-- Complex time-harmonic pressure field $P_{\mathbb{C}}(\mathbf{x}, t) =
p(\mathbf{x}) e^{i \omega t}$ (`main.tex`, line 511). -/
@[expose] noncomputable def acousticPressure {F : Type*} (p : F → ℂ) (ω : ℝ) (x : F) (t : ℝ) : ℂ :=
  p x * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))

theorem acousticPressure_def {F : Type*} (p : F → ℂ) (ω : ℝ) (x : F) (t : ℝ) :
    acousticPressure p ω x t = p x * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) := rfl

/-- Physical real acoustic pressure $P(\mathbf{x}, t) = \mathrm{Re}(p(\mathbf{x})
e^{i \omega t})$ (`main.tex`, line 511). -/
@[expose] noncomputable def realAcousticPressure {F : Type*} (p : F → ℂ) (ω : ℝ) (x : F) (t : ℝ) :
    ℝ :=
  (acousticPressure p ω x t).re

theorem realAcousticPressure_def {F : Type*} (p : F → ℂ) (ω : ℝ) (x : F) (t : ℝ) :
    realAcousticPressure p ω x t = (acousticPressure p ω x t).re := rfl

private lemma realAcousticPressure_eq_cos_sin {F : Type*} (p : F → ℂ) (ω : ℝ) (x : F) (t : ℝ) :
    realAcousticPressure p ω x t =
      (p x).re * Real.cos (ω * t) - (p x).im * Real.sin (ω * t) := by
  rw [realAcousticPressure_def, acousticPressure_def]
  have hexp : Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) =
      (Real.cos (ω * t) : ℂ) + (Real.sin (ω * t) : ℂ) * Complex.I := by
    rw [show Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hexp]
  simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, sub_zero, mul_one, zero_add, add_zero]

/-- Second time derivative of `realAcousticPressure`:
$\frac{\partial^2 P}{\partial t^2}(\mathbf{x}, t) = -\omega^2 P(\mathbf{x}, t)$. -/
theorem deriv_deriv_realAcousticPressure {F : Type*} (p : F → ℂ) (ω : ℝ) (x : F) (t : ℝ) :
    deriv (deriv (fun s ↦ realAcousticPressure p ω x s)) t =
      -(ω ^ 2) * realAcousticPressure p ω x t := by
  have hd1 : ∀ s : ℝ, HasDerivAt (fun r ↦ realAcousticPressure p ω x r)
      ((p x).re * (-Real.sin (ω * s) * ω) - (p x).im * (Real.cos (ω * s) * ω)) s := by
    intro s
    simp_rw [realAcousticPressure_eq_cos_sin]
    have hm : HasDerivAt (fun r : ℝ ↦ ω * r) ω s := by
      simpa using (hasDerivAt_id s).const_mul ω
    exact ((hm.cos.const_mul (p x).re).sub (hm.sin.const_mul (p x).im))
  have hfun1 : deriv (fun s ↦ realAcousticPressure p ω x s) =
      fun s ↦ (p x).re * (-Real.sin (ω * s) * ω) - (p x).im * (Real.cos (ω * s) * ω) :=
    funext fun s ↦ (hd1 s).deriv
  rw [hfun1]
  have hm : HasDerivAt (fun r : ℝ ↦ ω * r) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hd2 : HasDerivAt
      (fun s ↦ (p x).re * (-Real.sin (ω * s) * ω) - (p x).im * (Real.cos (ω * s) * ω))
      ((p x).re * (-(Real.cos (ω * t) * ω) * ω) - (p x).im * ((-Real.sin (ω * t) * ω) * ω))
      t :=
    (((hm.sin.neg.mul_const ω).const_mul (p x).re).sub
      ((hm.cos.mul_const ω).const_mul (p x).im))
  rw [hd2.deriv, realAcousticPressure_eq_cos_sin]
  ring

/-- Spatial Laplacian of `realAcousticPressure`:
$\Delta P(\mathbf{x}, t) = \mathrm{Re}(\Delta_{\mathbb{C}} p(\mathbf{x}) e^{i \omega t})$. -/
theorem laplacian_realAcousticPressure {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {p : F → ℂ} {ω : ℝ} {x : F} {t : ℝ} (hp : ContDiffAt ℝ 2 p x) :
    Δ (fun y ↦ realAcousticPressure p ω y t) x =
      (Helmholtz.complexLaplacian p x * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))).re := by
  let z : ℂ := Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
  let L : ℂ →L[ℝ] ℝ := Complex.reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ).flip z)
  have hcomp : (fun y ↦ realAcousticPressure p ω y t) = L ∘ p := by
    ext y
    simp [L, realAcousticPressure_def, acousticPressure_def, z, mul_comm]
  have hL : Δ (L ∘ p) x = L (Δ p x) := hp.laplacian_CLM_comp_left
  have hre : (Δ p x).re = Δ (fun y ↦ (p y).re) x := by
    simpa [Function.comp_def] using (hp.laplacian_CLM_comp_left (l := Complex.reCLM)).symm
  have him : (Δ p x).im = Δ (fun y ↦ (p y).im) x := by
    simpa [Function.comp_def] using (hp.laplacian_CLM_comp_left (l := Complex.imCLM)).symm
  have hlap : Δ p x = Helmholtz.complexLaplacian p x := by
    apply Complex.ext
    · rw [hre, Helmholtz.complexLaplacian_re]
    · rw [him, Helmholtz.complexLaplacian_im]
  rw [hcomp, hL, hlap]
  rfl

/-- **Time-harmonic equivalence (`main.tex`, lines 511–513)**: if the complex amplitude $p$ solves
the steady-state Helmholtz equation $\Delta_{\mathbb{C}} p + k^2 p = 0$ with $k = \omega / c$
($c \ne 0$), then $P(\mathbf{x}, t) = \mathrm{Re}(p(\mathbf{x}) e^{i \omega t})$ solves the
acoustic wave equation $\frac{1}{c^2} \frac{\partial^2 P}{\partial t^2} - \Delta P = 0$. -/
theorem realAcousticPressure_wave_eq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {p : F → ℂ} {ω c k : ℝ} {x : F} {t : ℝ}
    (hp_reg : ContDiffAt ℝ 2 p x) (hk : k = ω / c) (hc : c ≠ 0)
    (hhelm : Helmholtz.complexLaplacian p x + (k ^ 2 : ℂ) * p x = 0) :
    (1 / c ^ 2) * deriv (deriv (fun s ↦ realAcousticPressure p ω x s)) t -
      Δ (fun y ↦ realAcousticPressure p ω y t) x = 0 := by
  have hlap_eq : Helmholtz.complexLaplacian p x = -((k ^ 2 : ℝ) : ℂ) * p x := by
    have h1 := eq_neg_of_add_eq_zero_left hhelm
    rw [h1, neg_mul]
    push_cast
    rfl
  rw [deriv_deriv_realAcousticPressure, laplacian_realAcousticPressure hp_reg, hlap_eq]
  have hre : (-((k ^ 2 : ℝ) : ℂ) * p x * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))).re =
      -(k ^ 2) * realAcousticPressure p ω x t := by
    rw [mul_assoc, ← acousticPressure_def, ← Complex.ofReal_neg]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, realAcousticPressure_def]
  rw [hre, hk]
  field_simp
  ring

end TimeHarmonicWave

/-! ### Canonical Complex Sobolev Boundary Traces on Lipschitz Domains & Polyhedra -/

section BoundaryTraces

private lemma complex_smul_re_im (c : ℂ) (a b : ℝ) :
    ((c.re * a - c.im * b : ℝ) : ℂ) + Complex.I * ((c.im * a + c.re * b : ℝ) : ℂ) =
      c * ((a : ℂ) + Complex.I * (b : ℂ)) := by
  apply Complex.ext <;> simp; ring

private noncomputable def liftW1pToComplexRealL {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Omega : Opens F} {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (T : W1p volume Omega 2 →L[ℝ] Lp ℝ 2 μ) : W12Complex volume Omega →L[ℝ] Lp ℂ 2 μ :=
  (Complex.ofRealCLM.compLpL 2 μ).comp (T.comp W12Complex.reL) +
    (((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLpL 2 μ).comp
      (T.comp W12Complex.imL)

private lemma liftW1pToComplexRealL_apply_eq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Omega : Opens F} {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (T : W1p volume Omega 2 →L[ℝ] Lp ℝ 2 μ) (u : W12Complex volume Omega) :
    liftW1pToComplexRealL T u = Complex.ofRealCLM.compLpL 2 μ (T u.re) +
      ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLpL 2 μ (T u.im) := by
  simp [liftW1pToComplexRealL]

private lemma liftW1pToComplexRealL_apply_ae {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Omega : Opens F} {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (T : W1p volume Omega 2 →L[ℝ] Lp ℝ 2 μ) (u : W12Complex volume Omega) :
    ∀ᵐ x ∂μ, liftW1pToComplexRealL T u x = (T u.re x : ℂ) + Complex.I * (T u.im x : ℂ) := by
  rw [liftW1pToComplexRealL_apply_eq]
  filter_upwards [Lp.coeFn_add (Complex.ofRealCLM.compLpL 2 μ (T u.re))
      (((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLpL 2 μ (T u.im)),
    Complex.ofRealCLM.coeFn_compLpL (p := 2) (μ := μ) (T u.re),
    ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).coeFn_compLpL (p := 2) (μ := μ)
      (T u.im)] with x hadd h1 h2
  rw [hadd, Pi.add_apply, h1]
  change (T u.re x : ℂ) +
    (((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLpL 2 μ (T u.im)) x = _
  rw [h2]; simp [Complex.real_smul, mul_comm]

private noncomputable def liftW1pToComplexLpL {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Omega : Opens F} {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (T : W1p volume Omega 2 →L[ℝ] Lp ℝ 2 μ) : W12Complex volume Omega →L[ℂ] Lp ℂ 2 μ where
  toFun := liftW1pToComplexRealL T
  map_add' := (liftW1pToComplexRealL T).map_add
  map_smul' c u := by
    apply Lp.ext
    have hae_re : ⇑(T (c • u).re) =ᵐ[μ] fun x ↦ c.re * T u.re x - c.im * T u.im x := by
      rw [W12Complex.re_smul, map_sub, map_smul, map_smul]
      filter_upwards [Lp.coeFn_sub (c.re • T u.re) (c.im • T u.im),
        Lp.coeFn_smul c.re (T u.re), Lp.coeFn_smul c.im (T u.im)] with x hs h1 h2
      rw [hs, Pi.sub_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have hae_im : ⇑(T (c • u).im) =ᵐ[μ] fun x ↦ c.im * T u.re x + c.re * T u.im x := by
      rw [W12Complex.im_smul, map_add, map_smul, map_smul]
      filter_upwards [Lp.coeFn_add (c.im • T u.re) (c.re • T u.im),
        Lp.coeFn_smul c.im (T u.re), Lp.coeFn_smul c.re (T u.im)] with x ha h1 h2
      rw [ha, Pi.add_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    filter_upwards [liftW1pToComplexRealL_apply_ae T (c • u),
      Lp.coeFn_smul c (liftW1pToComplexRealL T u),
      liftW1pToComplexRealL_apply_ae T u, hae_re, hae_im] with x hcu hsm hu hr hi
    change liftW1pToComplexRealL T (c • u) x = (c • liftW1pToComplexRealL T u) x
    rw [hcu, hr, hi, hsm, Pi.smul_apply, smul_eq_mul, hu]
    exact complex_smul_re_im c (T u.re x) (T u.im x)
  cont := (liftW1pToComplexRealL T).continuous

/-- Canonical complex frontier trace operator
$T_{\partial\Omega} : W^{1,2}(\Omega; \mathbb{C}) \to_L L^2(\partial\Omega,
\mu_{\mathrm{HE}}^{d-1})$
on any bounded Lipschitz domain $\Omega \subset \mathbb{R} \times E$, lifted from
`TauCeti.W1p.frontierTrace`. -/
noncomputable def w12FrontierTrace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {L : ℝ≥0} {Ω : Opens (WithLp 2 (ℝ × E))}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    W12Complex volume Ω →L[ℂ]
      Lp ℂ 2 ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))) :=
  liftW1pToComplexLpL (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb)

theorem w12FrontierTrace_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {L : ℝ≥0} {Ω : Opens (WithLp 2 (ℝ × E))}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (u : W12Complex volume Ω) :
    w12FrontierTrace hΩ hb u =
      Complex.ofRealCLM.compLpL 2
          ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
            (frontier (Ω : Set (WithLp 2 (ℝ × E)))))
          (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u.re) +
        ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLpL 2
          ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
            (frontier (Ω : Set (WithLp 2 (ℝ × E)))))
          (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u.im) :=
  liftW1pToComplexRealL_apply_eq _ u

/-- Real-and-imaginary a.e. decomposition of `w12FrontierTrace`. -/
theorem w12FrontierTrace_apply_ae {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {L : ℝ≥0} {Ω : Opens (WithLp 2 (ℝ × E))}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (u : W12Complex volume Ω) :
    ∀ᵐ x ∂(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E)))),
      w12FrontierTrace hΩ hb u x =
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u.re x : ℂ) +
          Complex.I * (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u.im x : ℂ) :=
  liftW1pToComplexRealL_apply_ae _ u

/-- Classical boundary consistency of `w12FrontierTrace`: if $u \in W^{1,2}(\Omega; \mathbb{C})$
agrees a.e. on $\Omega$ with $f \in C^0(\overline{\Omega}; \mathbb{C})$, then
$T_{\partial\Omega} u = f$ almost everywhere on $\partial\Omega$. -/
theorem w12FrontierTrace_ae_eq_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {L : ℝ≥0} {Ω : Opens (WithLp 2 (ℝ × E))}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {u : W12Complex volume Ω} {f : WithLp 2 (ℝ × E) → ℂ}
    (hf : ContinuousOn f (closure (Ω : Set (WithLp 2 (ℝ × E)))))
    (hu : W12Complex.value u =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] f) :
    w12FrontierTrace hΩ hb u =ᵐ[
      (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))] f := by
  have hre : W1p.value u.re =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
      fun x ↦ (f x).re := by
    filter_upwards [W12Complex.re_value_apply_ae u, hu] with x h1 h2
    rw [← h1, h2]
  have him : W1p.value u.im =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
      fun x ↦ (f x).im := by
    filter_upwards [W12Complex.im_value_apply_ae u, hu] with x h1 h2
    rw [← h1, h2]
  filter_upwards [w12FrontierTrace_apply_ae hΩ hb u,
    W1p.frontierTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top hΩ hb
      (Complex.continuous_re.comp_continuousOn hf) hre,
    W1p.frontierTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top hΩ hb
      (Complex.continuous_im.comp_continuousOn hf) him] with x hx hr hi
  rw [hx, hr, hi]; apply Complex.ext <;> simp

/-- Zero-trace characterization of $W^{1,2}_0(\Omega; \mathbb{C})$ on bounded Lipschitz domains. -/
theorem mem_w12ZeroSubmodule_iff_w12FrontierTrace_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {L : ℝ≥0} {Ω : Opens (WithLp 2 (ℝ × E))}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (u : W12Complex volume Ω) :
    u ∈ w12ZeroSubmodule volume Ω ↔ w12FrontierTrace hΩ hb u = 0 := by
  rw [mem_w12ZeroSubmodule_iff,
    W1p.mem_w1p0Submodule_iff_frontierTrace_eq_zero ENNReal.ofNat_ne_top hΩ hb u.re,
    W1p.mem_w1p0Submodule_iff_frontierTrace_eq_zero ENNReal.ofNat_ne_top hΩ hb u.im]
  refine ⟨fun ⟨hr, hi⟩ ↦ by
      rw [w12FrontierTrace_def, hr, hi, map_zero, map_zero, add_zero],
    fun h0 ↦ ⟨Lp.eq_zero_iff_ae_eq_zero.2 ?_, Lp.eq_zero_iff_ae_eq_zero.2 ?_⟩⟩
  · filter_upwards [w12FrontierTrace_apply_ae hΩ hb u,
      Lp.eq_zero_iff_ae_eq_zero.1 h0] with x hx hzx
    simpa using congrArg Complex.re (hx.symm.trans hzx)
  · filter_upwards [w12FrontierTrace_apply_ae hΩ hb u,
      Lp.eq_zero_iff_ae_eq_zero.1 h0] with x hx hzx
    simpa using congrArg Complex.im (hx.symm.trans hzx)

/-- Canonical boundary-subset trace operator
$T_\Gamma : W^{1,2}(\Omega; \mathbb{C}) \to_L L^2(\partial\Omega \cap \Gamma)$ on any bounded
Lipschitz domain $\Omega$ and boundary subset $\Gamma$. -/
noncomputable def w12BoundaryTrace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {L : ℝ≥0} {Ω : Opens (WithLp 2 (ℝ × E))}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (Γ : Set (WithLp 2 (ℝ × E))) :
    W12Complex volume Ω →L[ℂ]
      Lp ℂ 2 (((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))).restrict Γ) :=
  (LpToLpRestrictCLM (WithLp 2 (ℝ × E)) ℂ ℂ
    ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))) 2 Γ).comp
    (w12FrontierTrace hΩ hb)

theorem w12BoundaryTrace_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {L : ℝ≥0} {Ω : Opens (WithLp 2 (ℝ × E))}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (Γ : Set (WithLp 2 (ℝ × E))) (u : W12Complex volume Ω) :
    w12BoundaryTrace hΩ hb Γ u =
      LpToLpRestrictCLM (WithLp 2 (ℝ × E)) ℂ ℂ
        ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
          (frontier (Ω : Set (WithLp 2 (ℝ × E))))) 2 Γ
        (w12FrontierTrace hΩ hb u) := by
  rfl

/-- Almost everywhere agreement of `w12BoundaryTrace` with `w12FrontierTrace`. -/
theorem w12BoundaryTrace_ae_eq_w12FrontierTrace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {L : ℝ≥0} {Ω : Opens (WithLp 2 (ℝ × E))}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (Γ : Set (WithLp 2 (ℝ × E))) (u : W12Complex volume Ω) :
    w12BoundaryTrace hΩ hb Γ u =ᵐ[
      ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))).restrict Γ]
      w12FrontierTrace hΩ hb u :=
  LpToLpRestrictCLM_coeFn ℂ Γ (w12FrontierTrace hΩ hb u)

private lemma ae_eq_of_measure_eq {α β : Type*} [MeasurableSpace α] {m₁ m₂ : Measure α}
    {f g : α → β} (hm : m₁ = m₂) (h : f =ᵐ[m₁] g) : f =ᵐ[m₂] g := by
  subst hm; exact h

/-- Classical boundary consistency of `w12BoundaryTrace` on any measurable boundary subset
$\Gamma \subseteq \partial\Omega$. -/
theorem w12BoundaryTrace_ae_eq_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {L : ℝ≥0} {Ω : Opens (WithLp 2 (ℝ × E))}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {Γ : Set (WithLp 2 (ℝ × E))}
    (hΓ : Γ ⊆ frontier (Ω : Set (WithLp 2 (ℝ × E)))) (hΓm : MeasurableSet Γ)
    {u : W12Complex volume Ω} {f : WithLp 2 (ℝ × E) → ℂ}
    (hf : ContinuousOn f (closure (Ω : Set (WithLp 2 (ℝ × E)))))
    (hu : W12Complex.value u =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] f) :
    w12BoundaryTrace hΩ hb Γ u =ᵐ[
      (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict Γ] f := by
  have hmeas_eq :
      ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))).restrict Γ =
      (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict Γ := by
    rw [Measure.restrict_restrict hΓm, inter_eq_left.mpr hΓ]
  exact (ae_eq_of_measure_eq hmeas_eq (w12BoundaryTrace_ae_eq_w12FrontierTrace hΩ hb Γ u)).trans
    (ae_restrict_of_ae_restrict_of_subset hΓ (w12FrontierTrace_ae_eq_of_continuousOn hΩ hb hf hu))

/-- Boundedness of `w12BoundaryTrace` by `w12FrontierTrace`: `‖T_Γ u‖ ≤ ‖T_{∂Ω} u‖`. -/
theorem norm_w12BoundaryTrace_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {L : ℝ≥0} {Ω : Opens (WithLp 2 (ℝ × E))}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (Γ : Set (WithLp 2 (ℝ × E))) (u : W12Complex volume Ω) :
    ‖w12BoundaryTrace hΩ hb Γ u‖ ≤ ‖w12FrontierTrace hΩ hb u‖ := by
  rw [w12BoundaryTrace_def, Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_ae (LpToLpRestrictCLM_coeFn ℂ Γ (w12FrontierTrace hΩ hb u))]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
    (eLpNorm_mono_measure _ Measure.restrict_le_self)

/-- Finiteness of the $(d-1)$-dimensional Hausdorff measure of the frontier of any bounded
Lipschitz domain. -/
theorem euclideanHausdorffMeasure_frontier_lt_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {L : ℝ≥0} {Ω : Opens (WithLp 2 (ℝ × E))}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    μHE[finrank ℝ E] (frontier (Ω : Set (WithLp 2 (ℝ × E)))) < ⊤ := by
  obtain ⟨t, e, φ, a, b, hchart, hcover⟩ := hΩ.exists_finset_isLipschitzChartWith_cover hb
  have hsub : frontier (Ω : Set (WithLp 2 (ℝ × E))) ⊆
      ⋃ x ∈ t, frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ e x ⁻¹' normalCylinder (a x) (b x) := by
    intro y hy
    obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.mp (hcover hy)
    exact mem_iUnion₂.mpr ⟨x, hxt, hy, hyx⟩
  refine lt_of_le_of_lt (measure_mono hsub) (measure_biUnion_lt_top t.finite_toSet fun x hx ↦ ?_)
  have hc := (hchart x hx).2.2
  have hle := hc.euclideanHausdorffMeasure_frontier_inter_le
  have hball : normalGraphEmbedding (φ x) ⁻¹' normalCylinder (a x) (b x) ⊆
      Metric.ball (0 : E) (b x) := by
    intro y hy
    rw [Set.mem_preimage, mem_normalCylinder] at hy
    simpa [mem_ball, dist_zero_right] using hy.2.2
  have hvol : volume (normalGraphEmbedding (φ x) ⁻¹' normalCylinder (a x) (b x)) < ⊤ :=
    lt_of_le_of_lt (measure_mono hball) measure_ball_lt_top
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hvol)

/-- Finiteness of the surface measure restricted to `frontier Ω` for any bounded Lipschitz
domain. -/
theorem isFiniteMeasure_frontierRestrict {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {L : ℝ≥0} {Ω : Opens (WithLp 2 (ℝ × E))}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    IsFiniteMeasure ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact euclideanHausdorffMeasure_frontier_lt_top hΩ hb⟩

/-- Finiteness of the surface measure restricted to `frontier Ω ∩ Γ` for any bounded Lipschitz
domain `Ω` and boundary subset `Γ`. -/
theorem isFiniteMeasure_boundaryRestrict {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {L : ℝ≥0} {Ω : Opens (WithLp 2 (ℝ × E))}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (Γ : Set (WithLp 2 (ℝ × E))) :
    IsFiniteMeasure (((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))).restrict Γ) :=
  have : IsFiniteMeasure ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))) := isFiniteMeasure_frontierRestrict hΩ hb
  inferInstance

/-- Canonical polyhedral boundary-subset trace operator on any bounded open convex polyhedron
`openPolyhedronOpens ν c` in a finite-dimensional real inner product space `F`. -/
noncomputable def polyhedronBoundaryTrace {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [Nontrivial F] {ι : Type*} [Finite ι] {ν : ι → F} {c : ι → ℝ}
    (hbdd : Bornology.IsBounded (openPolyhedron ν c)) (Γ : Set F) :
    W12Complex volume (openPolyhedronOpens ν c) →L[ℂ]
      Lp ℂ 2 (((μHE[finrank ℝ F - 1] : Measure F).restrict
        (frontier (openPolyhedron ν c))).restrict Γ) :=
  (LpToLpRestrictCLM F ℂ ℂ
    ((μHE[finrank ℝ F - 1] : Measure F).restrict
      (frontier (openPolyhedron ν c))) 2 Γ).comp
    (W12Complex.polyhedronFrontierTrace hbdd)

theorem polyhedronBoundaryTrace_def {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [Nontrivial F] {ι : Type*} [Finite ι] {ν : ι → F} {c : ι → ℝ}
    (hbdd : Bornology.IsBounded (openPolyhedron ν c)) (Γ : Set F)
    (u : W12Complex volume (openPolyhedronOpens ν c)) :
    polyhedronBoundaryTrace hbdd Γ u =
      LpToLpRestrictCLM F ℂ ℂ
        ((μHE[finrank ℝ F - 1] : Measure F).restrict
          (frontier (openPolyhedron ν c))) 2 Γ
        (W12Complex.polyhedronFrontierTrace hbdd u) := by
  rfl

/-- Every bounded open convex polyhedron in `WithLp 2 (ℝ × E)` is a Lipschitz domain with
uniform Lipschitz constant `L : ℝ≥0`. -/
theorem exists_isLipschitzDomainWith_openPolyhedron {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} [Finite ι]
    {ν : ι → WithLp 2 (ℝ × E)} {c : ι → ℝ}
    (hbdd : Bornology.IsBounded (openPolyhedron ν c)) :
    ∃ L : ℝ≥0, (openPolyhedronOpens ν c : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L := by
  have hex := (convex_openPolyhedron ν c).exists_isLipschitzDomainWith_image_of_isBounded
    (isOpen_openPolyhedron ν c) hbdd (AffineIsometryEquiv.refl ℝ (WithLp 2 (ℝ × E)))
  simpa using hex

/-- On a bounded open convex polyhedron in `WithLp 2 (ℝ × ℝ)`, `w12FrontierTrace` coincides with
`W12Complex.polyhedronFrontierTrace` almost everywhere on `frontier (openPolyhedron ν c)`. -/
theorem w12FrontierTrace_openPolyhedron_ae_eq {ι : Type*} [Finite ι]
    {ν : ι → WithLp 2 (ℝ × ℝ)} {c : ι → ℝ}
    {L : ℝ≥0} (hΩ : (openPolyhedronOpens ν c : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L)
    (hbdd : Bornology.IsBounded (openPolyhedron ν c))
    (u : W12Complex volume (openPolyhedronOpens ν c)) :
    w12FrontierTrace hΩ hbdd u =ᵐ[
      (μHE[1] : Measure (WithLp 2 (ℝ × ℝ))).restrict (frontier (openPolyhedron ν c))]
      W12Complex.polyhedronFrontierTrace hbdd u := by
  have hdim1 : finrank ℝ ℝ = 1 := finrank_self ℝ
  have hdim2 : finrank ℝ (WithLp 2 (ℝ × ℝ)) - 1 = 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq, finrank_prod, finrank_self]
  have hcoe_open : (openPolyhedronOpens ν c : Set (WithLp 2 (ℝ × ℝ))) = openPolyhedron ν c :=
    coe_openPolyhedronOpens ν c
  have hle12 :
      (μHE[finrank ℝ (WithLp 2 (ℝ × ℝ)) - 1] : Measure (WithLp 2 (ℝ × ℝ))).restrict
        (frontier (openPolyhedron ν c)) ≤
      (1 : ℝ≥0∞) • ((μHE[finrank ℝ ℝ] : Measure (WithLp 2 (ℝ × ℝ))).restrict
        (frontier (openPolyhedronOpens ν c : Set (WithLp 2 (ℝ × ℝ))))) := by
    rw [one_smul, hdim1, hdim2, hcoe_open]
  have hμ21 :
      (μHE[finrank ℝ ℝ] : Measure (WithLp 2 (ℝ × ℝ))).restrict
        (frontier (openPolyhedronOpens ν c : Set (WithLp 2 (ℝ × ℝ)))) =
      (μHE[finrank ℝ (WithLp 2 (ℝ × ℝ)) - 1] : Measure (WithLp 2 (ℝ × ℝ))).restrict
        (frontier (openPolyhedron ν c)) := by
    rw [hdim1, hdim2, hcoe_open]
  have hμ_f1 :
      (μHE[finrank ℝ ℝ] : Measure (WithLp 2 (ℝ × ℝ))).restrict
        (frontier (openPolyhedronOpens ν c : Set (WithLp 2 (ℝ × ℝ)))) =
      (μHE[1] : Measure (WithLp 2 (ℝ × ℝ))).restrict (frontier (openPolyhedron ν c)) := by
    rw [hdim1, hcoe_open]
  have hμ_f2 :
      (μHE[finrank ℝ (WithLp 2 (ℝ × ℝ)) - 1] : Measure (WithLp 2 (ℝ × ℝ))).restrict
        (frontier (openPolyhedron ν c)) =
      (μHE[1] : Measure (WithLp 2 (ℝ × ℝ))).restrict (frontier (openPolyhedron ν c)) := by
    rw [hdim2]
  have hreal : ∀ w : W1p volume (openPolyhedronOpens ν c) 2,
      (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hbdd w : WithLp 2 (ℝ × ℝ) → ℝ) =ᵐ[
        (μHE[1] : Measure (WithLp 2 (ℝ × ℝ))).restrict (frontier (openPolyhedron ν c))]
      (W1p.polyhedronFrontierTrace (p := 2) ENNReal.ofNat_ne_top hbdd w :
        WithLp 2 (ℝ × ℝ) → ℝ) := by
    intro w
    let T : W1p volume (openPolyhedronOpens ν c) 2 →L[ℝ]
        Lp ℝ 2 ((μHE[finrank ℝ (WithLp 2 (ℝ × ℝ)) - 1] :
          Measure (WithLp 2 (ℝ × ℝ))).restrict (frontier (openPolyhedron ν c))) :=
      (Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top hle12).comp
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hbdd)
    have hTeq : T = W1p.polyhedronFrontierTrace (p := 2) ENNReal.ofNat_ne_top hbdd := by
      refine W1p.eq_polyhedronFrontierTrace ENNReal.ofNat_ne_top hbdd T fun φ ↦ ?_
      have h1 := Lp.coeFn_LpToLpOfMeasureLeSMul (p := 2) ENNReal.one_ne_top hle12
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hbdd
          (W1p.restrictL (le_top : openPolyhedronOpens ν c ≤ ⊤)
            (W1p.ofTestFunctionₗ volume ⊤ 2 φ)))
      have h2 := W1p.frontierTrace_ae_eq_of_continuousOn (p := 2) ENNReal.ofNat_ne_top hΩ hbdd
        φ.continuous.continuousOn (W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ)
      exact h1.trans (ae_eq_of_measure_eq hμ21 h2)
    have hcoe := Lp.coeFn_LpToLpOfMeasureLeSMul (p := 2) ENNReal.one_ne_top hle12
      (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hbdd w)
    rw [← hTeq]
    exact (ae_eq_of_measure_eq hμ_f2 hcoe).symm
  have hae1 := w12FrontierTrace_apply_ae hΩ hbdd u
  have hae2 := W12Complex.polyhedronFrontierTrace_apply_ae hbdd u
  filter_upwards [ae_eq_of_measure_eq hμ_f1 hae1, ae_eq_of_measure_eq hμ_f2 hae2,
    hreal u.re, hreal u.im] with x h1 h2 hr hi
  rw [h1, h2, hr, hi]

end BoundaryTraces

/-! ### Appendix B, Eqs. (17)–(18): Helmholtz Sesquilinear Form, Load Functional & Céa Bound -/

section HelmholtzWeakForm

private lemma innerSLFlip_Lp_complex_eq_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f g : Lp ℂ 2 μ) :
    innerSLFlip ℂ f g = ∫ x, f x * starRingEnd ℂ (g x) ∂μ := by
  rw [innerSLFlip_apply_apply, L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change ⟪g x, f x⟫_ℂ = f x * starRingEnd ℂ (g x)
  rw [RCLike.inner_apply, mul_comm]

private lemma innerSLFlip_gradComplexL_eq_integral {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    {mu : Measure F} [mu.IsAddHaarMeasure] {Omega : Opens F}
    (u v : W12Complex mu Omega) :
    innerSLFlip ℂ (W12Complex.gradComplexL u) (W12Complex.gradComplexL v) =
      ∫ x in (Omega : Set F), Helmholtz.sobolevComplexGradInner u v x ∂mu := by
  have hint_scgi : Integrable (Helmholtz.sobolevComplexGradInner u v) (mu.restrict Omega) :=
    ((Complex.ofRealCLM.integrable_comp ((L2.integrable_inner (W12Complex.gradRe u)
        (W12Complex.gradRe v)).add (L2.integrable_inner (W12Complex.gradIm u)
        (W12Complex.gradIm v))))).add ((Complex.ofRealCLM.integrable_comp
      ((L2.integrable_inner (W12Complex.gradIm u) (W12Complex.gradRe v)).sub
        (L2.integrable_inner (W12Complex.gradRe u) (W12Complex.gradIm v)))).const_mul Complex.I)
  apply Complex.ext
  · rw [innerSLFlip_apply_apply, WithLp.complexification_re_inner, W12Complex.re_gradComplexL,
      W12Complex.re_gradComplexL, W12Complex.im_gradComplexL, W12Complex.im_gradComplexL,
      L2.inner_def, L2.inner_def, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm hint_scgi,
      ← integral_add (L2.integrable_inner (W12Complex.gradRe v) (W12Complex.gradRe u))
        (L2.integrable_inner (W12Complex.gradIm v) (W12Complex.gradIm u))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      simp only [Complex.reCLM_apply, Helmholtz.sobolevComplexGradInner_re, real_inner_comm])
  · rw [innerSLFlip_apply_apply, WithLp.complexification_im_inner, W12Complex.re_gradComplexL,
      W12Complex.re_gradComplexL, W12Complex.im_gradComplexL, W12Complex.im_gradComplexL,
      L2.inner_def, L2.inner_def, ← Complex.imCLM_apply,
      ← Complex.imCLM.integral_comp_comm hint_scgi,
      ← integral_sub (L2.integrable_inner (W12Complex.gradRe v) (W12Complex.gradIm u))
        (L2.integrable_inner (W12Complex.gradIm v) (W12Complex.gradRe u))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Complex.imCLM_apply, Helmholtz.sobolevComplexGradInner_im,
      real_inner_comm (W12Complex.gradRe v x), real_inner_comm (W12Complex.gradIm v x)]

private lemma integrable_sobolevComplexGradInner {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    {mu : Measure F} [mu.IsAddHaarMeasure] {Omega : Opens F}
    (u v : W12Complex mu Omega) :
    Integrable (Helmholtz.sobolevComplexGradInner u v) (mu.restrict Omega) :=
  ((Complex.ofRealCLM.integrable_comp ((L2.integrable_inner (W12Complex.gradRe u)
      (W12Complex.gradRe v)).add (L2.integrable_inner (W12Complex.gradIm u)
      (W12Complex.gradIm v))))).add ((Complex.ofRealCLM.integrable_comp
    ((L2.integrable_inner (W12Complex.gradIm u) (W12Complex.gradRe v)).sub
      (L2.integrable_inner (W12Complex.gradRe u) (W12Complex.gradIm v)))).const_mul Complex.I)

private lemma integrable_value_mul_conj {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    {mu : Measure F} [mu.IsAddHaarMeasure] {Omega : Opens F}
    (u v : W12Complex mu Omega) :
    Integrable (fun x ↦ W12Complex.value u x * starRingEnd ℂ (W12Complex.value v x))
      (mu.restrict Omega) := by
  simpa only [RCLike.inner_apply, mul_comm] using
    L2.integrable_inner (𝕜 := ℂ) (W12Complex.value v) (W12Complex.value u)

/-- Continuous sesquilinear Helmholtz weak form (Appendix B, Eq. (17)):
$a(p, u; \boldsymbol{\mu}) = \int_\Omega \big(\nabla p \cdot \nabla \bar{u} - k^2 p \bar{u}\big)\,
d\Omega + i k \left(\int_{\Gamma_o} p \bar{u}\, d\Gamma + \int_{\Gamma_i} p \bar{u}\, d\Gamma\right)
+ \frac{1}{2R} \int_{\Gamma_o} p \bar{u}\, d\Gamma$
on $W^{1,2}(\Omega; \mathbb{C})$ for any bounded Lipschitz domain
$\Omega \subset \mathbb{R}^2$. -/
noncomputable def acousticHornHelmholtzForm
    {L : ℝ≥0} {Ω : Opens (WithLp 2 (ℝ × ℝ))}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × ℝ))))
    (Γo Γi : Set (WithLp 2 (ℝ × ℝ))) (k R : ℝ) :
    W12Complex volume Ω →L[ℂ] W12Complex volume Ω →L⋆[ℂ] ℂ :=
  (innerSLFlip ℂ).bilinearComp
      (W12Complex.gradComplexL (mu := volume) (Omega := Ω))
      (W12Complex.gradComplexL (mu := volume) (Omega := Ω)) -
    (k ^ 2 : ℂ) • (innerSLFlip ℂ).bilinearComp
      (W12Complex.valueL (mu := volume) (Omega := Ω))
      (W12Complex.valueL (mu := volume) (Omega := Ω)) +
    (Complex.I * (k : ℂ)) •
      ((innerSLFlip ℂ).bilinearComp (w12BoundaryTrace hΩ hb Γo) (w12BoundaryTrace hΩ hb Γo) +
       (innerSLFlip ℂ).bilinearComp (w12BoundaryTrace hΩ hb Γi) (w12BoundaryTrace hΩ hb Γi)) +
    ((1 / (2 * R) : ℝ) : ℂ) •
      (innerSLFlip ℂ).bilinearComp (w12BoundaryTrace hΩ hb Γo) (w12BoundaryTrace hΩ hb Γo)

theorem acousticHornHelmholtzForm_def
    {L : ℝ≥0} {Ω : Opens (WithLp 2 (ℝ × ℝ))}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × ℝ))))
    (Γo Γi : Set (WithLp 2 (ℝ × ℝ))) (k R : ℝ) :
    acousticHornHelmholtzForm hΩ hb Γo Γi k R =
      (innerSLFlip ℂ).bilinearComp
          (W12Complex.gradComplexL (mu := volume) (Omega := Ω))
          (W12Complex.gradComplexL (mu := volume) (Omega := Ω)) -
        (k ^ 2 : ℂ) • (innerSLFlip ℂ).bilinearComp
          (W12Complex.valueL (mu := volume) (Omega := Ω))
          (W12Complex.valueL (mu := volume) (Omega := Ω)) +
        (Complex.I * (k : ℂ)) •
          ((innerSLFlip ℂ).bilinearComp (w12BoundaryTrace hΩ hb Γo) (w12BoundaryTrace hΩ hb Γo) +
           (innerSLFlip ℂ).bilinearComp (w12BoundaryTrace hΩ hb Γi) (w12BoundaryTrace hΩ hb Γi)) +
        ((1 / (2 * R) : ℝ) : ℂ) •
          (innerSLFlip ℂ).bilinearComp (w12BoundaryTrace hΩ hb Γo) (w12BoundaryTrace hΩ hb Γo) := by
  rfl

private lemma boundaryTrace_innerSLFlip_eq_integral
    {L : ℝ≥0} {Ω : Opens (WithLp 2 (ℝ × ℝ))}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × ℝ))))
    {Γ : Set (WithLp 2 (ℝ × ℝ))}
    (hΓ : Γ ⊆ frontier (Ω : Set (WithLp 2 (ℝ × ℝ)))) (hΓm : MeasurableSet Γ)
    (p u : W12Complex volume Ω) :
    innerSLFlip ℂ (w12BoundaryTrace hΩ hb Γ p) (w12BoundaryTrace hΩ hb Γ u) =
      ∫ x in Γ, w12BoundaryTrace hΩ hb Γ p x *
        starRingEnd ℂ (w12BoundaryTrace hΩ hb Γ u x) ∂μHE[1] := by
  have hdim : finrank ℝ ℝ = 1 := finrank_self ℝ
  have hmeas :
      ((μHE[finrank ℝ ℝ] : Measure (WithLp 2 (ℝ × ℝ))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × ℝ))))).restrict Γ =
      (μHE[1] : Measure (WithLp 2 (ℝ × ℝ))).restrict Γ := by
    rw [hdim, Measure.restrict_restrict hΓm, inter_eq_left.mpr hΓ]
  rw [innerSLFlip_Lp_complex_eq_integral]
  exact hmeas ▸ rfl

/-- Explicit integral formula for `acousticHornHelmholtzForm` (Appendix B, Eq. (17)). -/
theorem acousticHornHelmholtzForm_apply
    {L : ℝ≥0} {Ω : Opens (WithLp 2 (ℝ × ℝ))}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × ℝ))))
    {Γo Γi : Set (WithLp 2 (ℝ × ℝ))}
    (hΓo : Γo ⊆ frontier (Ω : Set (WithLp 2 (ℝ × ℝ)))) (hΓom : MeasurableSet Γo)
    (hΓi : Γi ⊆ frontier (Ω : Set (WithLp 2 (ℝ × ℝ)))) (hΓim : MeasurableSet Γi)
    (k R : ℝ) (p u : W12Complex volume Ω) :
    acousticHornHelmholtzForm hΩ hb Γo Γi k R p u =
      (∫ x in (Ω : Set (WithLp 2 (ℝ × ℝ))),
          (Helmholtz.sobolevComplexGradInner p u x -
            (k ^ 2 : ℂ) * W12Complex.value p x * starRingEnd ℂ (W12Complex.value u x))) +
        Complex.I * (k : ℂ) *
          ((∫ x in Γo, w12BoundaryTrace hΩ hb Γo p x *
              starRingEnd ℂ (w12BoundaryTrace hΩ hb Γo u x) ∂μHE[1]) +
           (∫ x in Γi, w12BoundaryTrace hΩ hb Γi p x *
              starRingEnd ℂ (w12BoundaryTrace hΩ hb Γi u x) ∂μHE[1])) +
        ((1 / (2 * R) : ℝ) : ℂ) *
          (∫ x in Γo, w12BoundaryTrace hΩ hb Γo p x *
            starRingEnd ℂ (w12BoundaryTrace hΩ hb Γo u x) ∂μHE[1]) := by
  have h1 : acousticHornHelmholtzForm hΩ hb Γo Γi k R p u =
      (innerSLFlip ℂ (W12Complex.gradComplexL p) (W12Complex.gradComplexL u) -
        (k ^ 2 : ℂ) * innerSLFlip ℂ (W12Complex.value p) (W12Complex.value u)) +
      Complex.I * (k : ℂ) *
        (innerSLFlip ℂ (w12BoundaryTrace hΩ hb Γo p) (w12BoundaryTrace hΩ hb Γo u) +
         innerSLFlip ℂ (w12BoundaryTrace hΩ hb Γi p) (w12BoundaryTrace hΩ hb Γi u)) +
      ((1 / (2 * R) : ℝ) : ℂ) *
        innerSLFlip ℂ (w12BoundaryTrace hΩ hb Γo p) (w12BoundaryTrace hΩ hb Γo u) := rfl
  have hbulk :
      innerSLFlip ℂ (W12Complex.gradComplexL p) (W12Complex.gradComplexL u) -
        (k ^ 2 : ℂ) * innerSLFlip ℂ (W12Complex.value p) (W12Complex.value u) =
      ∫ x in (Ω : Set (WithLp 2 (ℝ × ℝ))),
        (Helmholtz.sobolevComplexGradInner p u x -
          (k ^ 2 : ℂ) * W12Complex.value p x * starRingEnd ℂ (W12Complex.value u x)) := by
    rw [innerSLFlip_gradComplexL_eq_integral p u,
      innerSLFlip_Lp_complex_eq_integral (W12Complex.value p) (W12Complex.value u),
      ← integral_const_mul (k ^ 2 : ℂ),
      ← integral_sub (integrable_sobolevComplexGradInner p u)
        ((integrable_value_mul_conj p u).const_mul (k ^ 2 : ℂ))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ ?_)
    change _ - _ * _ = _; ring
  have htro := boundaryTrace_innerSLFlip_eq_integral hΩ hb hΓo hΓom p u
  have htri := boundaryTrace_innerSLFlip_eq_integral hΩ hb hΓi hΓim p u
  exact h1.trans (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) hbulk
      (congrArg (Complex.I * (k : ℂ) * ·) (congrArg₂ (· + ·) htro htri)))
    (congrArg (((1 / (2 * R) : ℝ) : ℂ) * ·) htro))

/-- Continuous conjugate-linear inlet load functional (Appendix B, Eq. (18)):
$f(u; \boldsymbol{\mu}) = 2 i k A \int_{\Gamma_i} \bar{u}\, d\Gamma$
on $W^{1,2}(\Omega; \mathbb{C})$. -/
noncomputable def acousticHornLoadForm
    {L : ℝ≥0} {Ω : Opens (WithLp 2 (ℝ × ℝ))}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × ℝ))))
    (Γi : Set (WithLp 2 (ℝ × ℝ))) (k A : ℝ) :
    W12Complex volume Ω →L⋆[ℂ] ℂ :=
  have : IsFiniteMeasure (((μHE[finrank ℝ ℝ] : Measure (WithLp 2 (ℝ × ℝ))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × ℝ))))).restrict Γi) :=
    isFiniteMeasure_boundaryRestrict hΩ hb Γi
  (2 * Complex.I * (k : ℂ) * (A : ℂ)) •
    ((innerSLFlip ℂ ((memLp_const (1 : ℂ)).toLp (fun _ ↦ (1 : ℂ)))).comp
      (w12BoundaryTrace hΩ hb Γi))

theorem acousticHornLoadForm_def
    {L : ℝ≥0} {Ω : Opens (WithLp 2 (ℝ × ℝ))}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × ℝ))))
    (Γi : Set (WithLp 2 (ℝ × ℝ))) (k A : ℝ) :
    acousticHornLoadForm hΩ hb Γi k A =
      have : IsFiniteMeasure (((μHE[finrank ℝ ℝ] : Measure (WithLp 2 (ℝ × ℝ))).restrict
          (frontier (Ω : Set (WithLp 2 (ℝ × ℝ))))).restrict Γi) :=
        isFiniteMeasure_boundaryRestrict hΩ hb Γi
      (2 * Complex.I * (k : ℂ) * (A : ℂ)) •
        ((innerSLFlip ℂ ((memLp_const (1 : ℂ)).toLp (fun _ ↦ (1 : ℂ)))).comp
          (w12BoundaryTrace hΩ hb Γi)) := by
  rfl

/-- Explicit integral formula for `acousticHornLoadForm` (Appendix B, Eq. (18)). -/
theorem acousticHornLoadForm_apply
    {L : ℝ≥0} {Ω : Opens (WithLp 2 (ℝ × ℝ))}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × ℝ))))
    {Γi : Set (WithLp 2 (ℝ × ℝ))}
    (hΓi : Γi ⊆ frontier (Ω : Set (WithLp 2 (ℝ × ℝ)))) (hΓim : MeasurableSet Γi)
    (k A : ℝ) (u : W12Complex volume Ω) :
    acousticHornLoadForm hΩ hb Γi k A u =
      2 * Complex.I * (k : ℂ) * (A : ℂ) *
        ∫ x in Γi, starRingEnd ℂ (w12BoundaryTrace hΩ hb Γi u x) ∂μHE[1] := by
  let σi := ((μHE[finrank ℝ ℝ] : Measure (WithLp 2 (ℝ × ℝ))).restrict
    (frontier (Ω : Set (WithLp 2 (ℝ × ℝ))))).restrict Γi
  have hfin : IsFiniteMeasure σi := isFiniteMeasure_boundaryRestrict hΩ hb Γi
  have hdim : finrank ℝ ℝ = 1 := finrank_self ℝ
  have hmeas : σi = (μHE[1] : Measure (WithLp 2 (ℝ × ℝ))).restrict Γi := by
    rw [show σi = ((μHE[finrank ℝ ℝ] : Measure (WithLp 2 (ℝ × ℝ))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × ℝ))))).restrict Γi from rfl,
      hdim, Measure.restrict_restrict hΓim, inter_eq_left.mpr hΓi]
  rw [acousticHornLoadForm_def, smul_apply, ContinuousLinearMap.comp_apply,
    innerSLFlip_Lp_complex_eq_integral, smul_eq_mul]
  congr 1
  have hae : ∀ᵐ x ∂σi,
      ((memLp_const (p := 2) (μ := σi) (1 : ℂ)).toLp (fun _ ↦ (1 : ℂ))) x *
        starRingEnd ℂ (w12BoundaryTrace hΩ hb Γi u x) =
      starRingEnd ℂ (w12BoundaryTrace hΩ hb Γi u x) := by
    filter_upwards [(memLp_const (p := 2) (μ := σi) (1 : ℂ)).coeFn_toLp] with x hx
    rw [hx, one_mul]
  rw [integral_congr_ae hae]
  exact hmeas ▸ rfl

/-- Exact diagonal evaluation of `acousticHornHelmholtzForm`. -/
theorem acousticHornHelmholtzForm_self
    {L : ℝ≥0} {Ω : Opens (WithLp 2 (ℝ × ℝ))}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × ℝ))))
    (Γo Γi : Set (WithLp 2 (ℝ × ℝ))) (k R : ℝ) (p : W12Complex volume Ω) :
    acousticHornHelmholtzForm hΩ hb Γo Γi k R p p =
      ((‖W12Complex.gradRe p‖ ^ 2 + ‖W12Complex.gradIm p‖ ^ 2 -
          k ^ 2 * ‖W12Complex.value p‖ ^ 2 +
          (1 / (2 * R)) * ‖w12BoundaryTrace hΩ hb Γo p‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * (k : ℂ) *
          ((‖w12BoundaryTrace hΩ hb Γo p‖ ^ 2 + ‖w12BoundaryTrace hΩ hb Γi p‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : acousticHornHelmholtzForm hΩ hb Γo Γi k R p p =
      (⟪W12Complex.gradComplexL p, W12Complex.gradComplexL p⟫_ℂ -
        (k ^ 2 : ℂ) * ⟪W12Complex.value p, W12Complex.value p⟫_ℂ) +
      (Complex.I * (k : ℂ)) *
        (⟪w12BoundaryTrace hΩ hb Γo p, w12BoundaryTrace hΩ hb Γo p⟫_ℂ +
         ⟪w12BoundaryTrace hΩ hb Γi p, w12BoundaryTrace hΩ hb Γi p⟫_ℂ) +
      ((1 / (2 * R) : ℝ) : ℂ) *
        ⟪w12BoundaryTrace hΩ hb Γo p, w12BoundaryTrace hΩ hb Γo p⟫_ℂ := rfl
  have hg1 : ⟪W12Complex.gradComplexL p, W12Complex.gradComplexL p⟫_ℂ =
      (‖W12Complex.gradComplexL p‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _
  have hv1 : ⟪W12Complex.value p, W12Complex.value p⟫_ℂ =
      (‖W12Complex.value p‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _
  have ho1 : ⟪w12BoundaryTrace hΩ hb Γo p, w12BoundaryTrace hΩ hb Γo p⟫_ℂ =
      (‖w12BoundaryTrace hΩ hb Γo p‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _
  have hi1 : ⟪w12BoundaryTrace hΩ hb Γi p, w12BoundaryTrace hΩ hb Γi p⟫_ℂ =
      (‖w12BoundaryTrace hΩ hb Γi p‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _
  have hg : ‖W12Complex.gradComplexL p‖ ^ 2 =
      ‖W12Complex.gradRe p‖ ^ 2 + ‖W12Complex.gradIm p‖ ^ 2 := by
    rw [WithLp.complexification_norm_sq_eq, W12Complex.re_gradComplexL, W12Complex.im_gradComplexL]
  have hg' : (‖W12Complex.gradComplexL p‖ : ℂ) ^ 2 =
      (‖W12Complex.gradRe p‖ : ℂ) ^ 2 + (‖W12Complex.gradIm p‖ : ℂ) ^ 2 := by
    exact_mod_cast hg
  let a : ℝ := ‖W12Complex.gradRe p‖
  let b : ℝ := ‖W12Complex.gradIm p‖
  let v : ℝ := ‖W12Complex.value p‖
  let bo : ℝ := ‖w12BoundaryTrace hΩ hb Γo p‖
  let bi : ℝ := ‖w12BoundaryTrace hΩ hb Γi p‖
  have h2 : acousticHornHelmholtzForm hΩ hb Γo Γi k R p p =
      ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) - (k ^ 2 : ℂ) * (v : ℂ) ^ 2 +
        (Complex.I * (k : ℂ)) * ((bo : ℂ) ^ 2 + (bi : ℂ) ^ 2) +
        ((1 / (2 * R) : ℝ) : ℂ) * (bo : ℂ) ^ 2 :=
    h1.trans (congrArg₂ (· + ·)
      (congrArg₂ (· + ·)
        (congrArg₂ (· - ·) (hg1.trans hg') (congrArg ((k ^ 2 : ℂ) * ·) hv1))
        (congrArg (Complex.I * (k : ℂ) * ·) (congrArg₂ (· + ·) ho1 hi1)))
      (congrArg (((1 / (2 * R) : ℝ) : ℂ) * ·) ho1))
  rw [h2]
  change ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) - (k ^ 2 : ℂ) * (v : ℂ) ^ 2 +
      (Complex.I * (k : ℂ)) * ((bo : ℂ) ^ 2 + (bi : ℂ) ^ 2) +
      ((1 / (2 * R) : ℝ) : ℂ) * (bo : ℂ) ^ 2 =
    ((a ^ 2 + b ^ 2 - k ^ 2 * v ^ 2 + (1 / (2 * R)) * bo ^ 2 : ℝ) : ℂ) +
      Complex.I * (k : ℂ) * ((bo ^ 2 + bi ^ 2 : ℝ) : ℂ)
  push_cast
  ring

/-- Real energy identity for `acousticHornHelmholtzForm` on the diagonal:
$\mathrm{Re} a(p, p; \boldsymbol{\mu}) = \|\nabla p\|_{L^2(\Omega)}^2 -
k^2 \|p\|_{L^2(\Omega)}^2 + \frac{1}{2R} \|p\|_{L^2(\Gamma_o)}^2$. -/
theorem re_acousticHornHelmholtzForm_self
    {L : ℝ≥0} {Ω : Opens (WithLp 2 (ℝ × ℝ))}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × ℝ))))
    (Γo Γi : Set (WithLp 2 (ℝ × ℝ))) (k R : ℝ) (p : W12Complex volume Ω) :
    (acousticHornHelmholtzForm hΩ hb Γo Γi k R p p).re =
      ‖W12Complex.gradRe p‖ ^ 2 + ‖W12Complex.gradIm p‖ ^ 2 -
        k ^ 2 * ‖W12Complex.value p‖ ^ 2 +
        (1 / (2 * R)) * ‖w12BoundaryTrace hΩ hb Γo p‖ ^ 2 := by
  rw [acousticHornHelmholtzForm_self]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]

/-- Imaginary radiation-dissipation identity for `acousticHornHelmholtzForm`:
$\mathrm{Im} a(p, p; \boldsymbol{\mu}) =
k \big(\|p\|_{L^2(\Gamma_o)}^2 + \|p\|_{L^2(\Gamma_i)}^2\big)$. -/
theorem im_acousticHornHelmholtzForm_self
    {L : ℝ≥0} {Ω : Opens (WithLp 2 (ℝ × ℝ))}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × ℝ))))
    (Γo Γi : Set (WithLp 2 (ℝ × ℝ))) (k R : ℝ) (p : W12Complex volume Ω) :
    (acousticHornHelmholtzForm hΩ hb Γo Γi k R p p).im =
      k * (‖w12BoundaryTrace hΩ hb Γo p‖ ^ 2 + ‖w12BoundaryTrace hΩ hb Γi p‖ ^ 2) := by
  rw [acousticHornHelmholtzForm_self]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, mul_zero, zero_add, one_mul]

/-- Coercive $k$-shifted Gårding inequality for `acousticHornHelmholtzForm` when $0 < R$:
$\|p\|_{W^{1,2}(\Omega)}^2 \le \mathrm{Re} a(p, p; \boldsymbol{\mu}) +
(k^2 + 1) \|p\|_{L^2(\Omega)}^2$. -/
theorem garding_acousticHornHelmholtzForm
    {L : ℝ≥0} {Ω : Opens (WithLp 2 (ℝ × ℝ))}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × ℝ))))
    (Γo Γi : Set (WithLp 2 (ℝ × ℝ))) (k : ℝ) {R : ℝ} (hR : 0 < R)
    (p : W12Complex volume Ω) :
    ‖p‖ ^ 2 ≤ (acousticHornHelmholtzForm hΩ hb Γo Γi k R p p).re +
      (k ^ 2 + 1) * ‖W12Complex.value p‖ ^ 2 := by
  rw [W12Complex.norm_sq_eq_value_grad, re_acousticHornHelmholtzForm_self]
  have h1 : 0 ≤ (1 / (2 * R)) * ‖w12BoundaryTrace hΩ hb Γo p‖ ^ 2 := by positivity
  linarith

/-- Zero-boundary-trace consequence on homogeneous solutions: for $k \ne 0$, any $p \in
W^{1,2}(\Omega; \mathbb{C})$ satisfying $a(p, p; \boldsymbol{\mu}) = 0$ has vanishing boundary
traces on both $\Gamma_o$ and $\Gamma_i$. -/
theorem boundaryTrace_eq_zero_of_acousticHornHelmholtzForm_self_eq_zero
    {L : ℝ≥0} {Ω : Opens (WithLp 2 (ℝ × ℝ))}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × ℝ))))
    (Γo Γi : Set (WithLp 2 (ℝ × ℝ))) {k : ℝ} (hk : k ≠ 0) (R : ℝ)
    {p : W12Complex volume Ω} (hp : acousticHornHelmholtzForm hΩ hb Γo Γi k R p p = 0) :
    w12BoundaryTrace hΩ hb Γo p = 0 ∧ w12BoundaryTrace hΩ hb Γi p = 0 := by
  have him := im_acousticHornHelmholtzForm_self hΩ hb Γo Γi k R p
  rw [hp, Complex.zero_im] at him
  let a := ‖w12BoundaryTrace hΩ hb Γo p‖
  let b := ‖w12BoundaryTrace hΩ hb Γi p‖
  have hsum : a ^ 2 + b ^ 2 = 0 := (mul_eq_zero.mp him.symm).resolve_left hk
  have ha_sq : a ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg b]) (sq_nonneg a)
  have hb_sq : b ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg a]) (sq_nonneg b)
  exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp ha_sq), norm_eq_zero.mp (sq_eq_zero_iff.mp hb_sq)⟩

/-- Galerkin orthogonality for `acousticHornHelmholtzForm` and `acousticHornLoadForm`: if $p \in V$
solves $a(p, u) = f(u)$ on $V$ and $p_h \in W \le V$ solves $a(p_h, v_h) = f(v_h)$ on $W$, then
$a(p - p_h, v_h) = 0$ for all $v_h \in W$. -/
theorem acousticHorn_galerkin_orthog
    {L : ℝ≥0} {Ω : Opens (WithLp 2 (ℝ × ℝ))}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × ℝ))))
    (Γo Γi : Set (WithLp 2 (ℝ × ℝ))) (k R A : ℝ)
    (W : Submodule ℂ (W12Complex volume Ω)) {p ph : W12Complex volume Ω}
    (hp : ∀ u : W12Complex volume Ω,
      acousticHornHelmholtzForm hΩ hb Γo Γi k R p u =
        acousticHornLoadForm hΩ hb Γi k A u)
    (hph : ∀ vh ∈ W,
      acousticHornHelmholtzForm hΩ hb Γo Γi k R ph vh =
        acousticHornLoadForm hΩ hb Γi k A vh) :
    ∀ vh ∈ W, acousticHornHelmholtzForm hΩ hb Γo Γi k R (p - ph) vh = 0 := by
  intro vh hvh
  rw [map_sub, sub_apply, hp vh, hph vh hvh, sub_self]

/-- **Babuška–Céa quasi-optimality for `acousticHornHelmholtzForm`**: whenever the restriction of
`acousticHornHelmholtzForm` to a subspace $W \le W^{1,2}(\Omega; \mathbb{C})$ satisfies discrete
inf-sup stability with constant $\gamma > 0$, any Galerkin approximation $p_h \in W$ satisfies
$\|p - p_h\|_{W^{1,2}(\Omega)} \le (1 + \|a\| / \gamma) \mathrm{dist}(p, W)$. -/
theorem acousticHorn_cea_quasi_optimality
    {L : ℝ≥0} {Ω : Opens (WithLp 2 (ℝ × ℝ))}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × ℝ))))
    (Γo Γi : Set (WithLp 2 (ℝ × ℝ))) (k R A : ℝ)
    (W : Submodule ℂ (W12Complex volume Ω)) {γ : ℝ}
    (hγ : ((acousticHornHelmholtzForm hΩ hb Γo Γi k R).sesqRestrict W).SatisfiesSesqInfSupWith γ)
    {p ph : W12Complex volume Ω} (hph : ph ∈ W)
    (hp : ∀ u : W12Complex volume Ω,
      acousticHornHelmholtzForm hΩ hb Γo Γi k R p u =
        acousticHornLoadForm hΩ hb Γi k A u)
    (hph_sol : ∀ vh ∈ W,
      acousticHornHelmholtzForm hΩ hb Γo Γi k R ph vh =
        acousticHornLoadForm hΩ hb Γi k A vh) :
    ‖p - ph‖ ≤
      (1 + ‖acousticHornHelmholtzForm hΩ hb Γo Γi k R‖ / γ) *
        Metric.infDist p (W : Set (W12Complex volume Ω)) :=
  (acousticHornHelmholtzForm hΩ hb Γo Γi k R).norm_sub_le_one_add_div_mul_infDist
    hγ hph (acousticHorn_galerkin_orthog hΩ hb Γo Γi k R A W hp hph_sol)

end HelmholtzWeakForm

end AcousticHorn

end Papers.arxiv_2102_13403
