module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Woo Jang, Robert M. Strain, Tak Kwong
   Wong, "Magnetic confinement for the 2D axisymmetric relativistic Vlasov-Maxwell system in an
   annulus", arXiv:2111.04583, https://arxiv.org/abs/2111.04583, DOI:
   https://doi.org/10.3934/krm.2021039. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearKineticDecoupling.VelocityDispersion
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Cylindrical Relativistic Vlasov–Maxwell System in an Annulus: Core Definitions

This module formalizes the foundational phase-space carriers, relativistic kinematics, axisymmetric
cylindrical Vlasov–Maxwell equations, initial and boundary conditions, and field-growth / external
potential definitions from Section 1 of Jang, Strain, and Wong (`arXiv:2111.04583`) under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2111.04583».Vec2`, `Papers.«arxiv-2111.04583».vec2`,
  `Papers.«arxiv-2111.04583».radialUnit`, `Papers.«arxiv-2111.04583».angularUnit`:
  2D Euclidean carrier $\mathbb{R}^2$ and polar orthonormal frame $(\hat{r}, \hat{\theta})$.
- `Papers.«arxiv-2111.04583».annulus`, `Papers.«arxiv-2111.04583».medianRadius`,
  `Papers.«arxiv-2111.04583».frontier_annulus_eq`,
  `Papers.«arxiv-2111.04583».infDist_frontier_annulus`:
  spatial annulus $\Omega = \{x \in \mathbb{R}^2 : r_1 < \|x\| < r_2\}$, boundary $\partial\Omega$,
  and exact boundary distance $\min(\|x\| - r_1, r_2 - \|x\|)$.
- `Papers.«arxiv-2111.04583».relVelR`, `Papers.«arxiv-2111.04583».relVelTheta`,
  `Papers.«arxiv-2111.04583».chargeDensity`, `Papers.«arxiv-2111.04583».radialCurrent`,
  `Papers.«arxiv-2111.04583».angularCurrent`, `Papers.«arxiv-2111.04583».currentVec`:
  relativistic velocity components $(\hat{p}_r, \hat{p}_\theta)$ built on
  `MeasureTheory.lorentzFactor` and `MeasureTheory.relativisticVelocity`, and macroscopic densities
  $\rho, j_r, j_\theta, \vec{j}$.
- `Papers.«arxiv-2111.04583».radialForce`, `Papers.«arxiv-2111.04583».angularForce`,
  `Papers.«arxiv-2111.04583».IsVlasovSolutionOn`,
  `Papers.«arxiv-2111.04583».IsMaxwellSolutionOn`,
  `Papers.«arxiv-2111.04583».IsVlasovMaxwellIBVPOn`,
  `Papers.«arxiv-2111.04583».IsGlobalVlasovMaxwellSolution`,
  `Papers.«arxiv-2111.04583».HasInitialSupport`,
  `Papers.«arxiv-2111.04583».HasCornerCompatibility`:
  axisymmetric relativistic Vlasov–Maxwell PDEs, initial/boundary conditions, and corner
  compatibility conditions.
- `Papers.«arxiv-2111.04583».fieldGrowthRate`, `Papers.«arxiv-2111.04583».fieldGrowthAmp`,
  `Papers.«arxiv-2111.04583».totalFieldAmp`, `Papers.«arxiv-2111.04583».confinementConstK`,
  `Papers.«arxiv-2111.04583».IsBasePotential`, `Papers.«arxiv-2111.04583».potentialSublevel`,
  `Papers.«arxiv-2111.04583».confinementThreshold`,
  `Papers.«arxiv-2111.04583».confinementRegion`, `Papers.«arxiv-2111.04583».movingBar`,
  `Papers.«arxiv-2111.04583».externalMagField`,
  `Papers.«arxiv-2111.04583».IsExternalPotential`:
  a priori growth functions $C, \tilde{C}, \bar{C}, K$, prototype infinite magnetic potentials,
  sublevel sets $S_L$ and $U_{\delta_0}(t)$, moving bar $L_{\mathrm{bar}}(t)$, and truncated
  external magnetic potentials $\psi_{\mathrm{ext}}$.
- `Papers.«arxiv-2111.04583».spatialSupport`, `Papers.«arxiv-2111.04583».momentumSupport`,
  `Papers.«arxiv-2111.04583».momentumSupportRadius`, `Papers.«arxiv-2111.04583».setDist`:
  spatial support $\mathrm{supp}_x(f)(t)$, momentum support $\mathrm{supp}_p(f)(t)$, maximum
  momentum radius $M(t)$, and set-to-boundary distance.

## Source correspondence

- Source file: `mainNoColors.tex` (`arXiv:2111.04583`).
- `\label{Vlasov}`, `\label{Maxwell}`, `\label{pVlasov}`, `\label{pMaxwell}`, `\label{eqrotsym}`:
  `IsVlasovSolutionOn`, `IsMaxwellSolutionOn`, `cartesianElectricField_eq_polar`.
- `\label{initial}`, `\label{initialsupport}`, `\label{initialmomentumsupport}`, `\label{boundary}`:
  `IsVlasovMaxwellIBVPOn`, `IsGlobalVlasovMaxwellSolution`, `HasInitialSupport`,
  `HasCornerCompatibility`.
- `\label{psibasegeneral}`, `\label{UL}`, `\label{extmagassumption}`, `\label{finitepsiext}`,
  `\label{movingbargeneral def}`, `\label{Udelta0}`, `\label{constant K}`, `\label{Bextdef}`,
  `\label{M.def}`:
  `IsBasePotential`, `potentialSublevel`, `confinementConstK`, `confinementThreshold`,
  `confinementRegion`, `movingBar`, `IsExternalPotential`, `externalMagField`,
  `momentumSupport`, `momentumSupportRadius`.

## Formalization notes

- Classical $C^1$ Maxwell initial-boundary solutions on $[0, \infty) \times [r_1, r_2]$ satisfy
  zeroth- and first-order corner compatibility at $(0, r_1)$ and $(0, r_2)$
  (`HasCornerCompatibility`).
- `IsExternalPotential` formulates smooth symmetric truncation on $|\psi_{\mathrm{base}}(r)|$ so
  both positive and negative boundary divergences permitted by `IsBasePotential` yield $C^2$
  potentials on $[0, \infty) \times [r_1, r_2]$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2111_04583

open Filter Function MeasureTheory Metric Real Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### 1. Two-dimensional Euclidean carrier, polar frame, and spatial annulus -/

/-- Canonical 2D Euclidean space $\mathbb{R}^2$ equipped with the Euclidean $L^2$ norm. -/
abbrev Vec2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Constructs a vector in `Vec2` from its two real coordinates `(x, y)`. -/
def vec2 (x y : ℝ) : Vec2 := WithLp.toLp 2 ![x, y]

theorem vec2_def (x y : ℝ) : vec2 x y = WithLp.toLp 2 ![x, y] := rfl

@[simp, grind =]
theorem vec2_ofLp_zero (x y : ℝ) : (vec2 x y).ofLp 0 = x := rfl

@[simp, grind =]
theorem vec2_ofLp_one (x y : ℝ) : (vec2 x y).ofLp 1 = y := rfl

theorem vec2_zero_apply (x y : ℝ) : vec2 x y 0 = x := rfl

theorem vec2_one_apply (x y : ℝ) : vec2 x y 1 = y := rfl

@[simp]
theorem vec2_eta (v : Vec2) : vec2 (v 0) (v 1) = v := by
  ext i; fin_cases i <;> rfl

@[simp]
theorem vec2_zero_zero : vec2 0 0 = 0 := by
  ext i; fin_cases i <;> rfl

@[simp]
theorem vec2_add (x₁ y₁ x₂ y₂ : ℝ) :
    vec2 (x₁ + x₂) (y₁ + y₂) = vec2 x₁ y₁ + vec2 x₂ y₂ := by
  ext i; fin_cases i <;> rfl

@[simp]
theorem vec2_sub (x₁ y₁ x₂ y₂ : ℝ) :
    vec2 (x₁ - x₂) (y₁ - y₂) = vec2 x₁ y₁ - vec2 x₂ y₂ := by
  ext i; fin_cases i <;> rfl

@[simp]
theorem vec2_neg (x y : ℝ) : vec2 (-x) (-y) = -vec2 x y := by
  ext i; fin_cases i <;> rfl

@[simp]
theorem vec2_smul (c x y : ℝ) : vec2 (c * x) (c * y) = c • vec2 x y := by
  ext i; fin_cases i <;> rfl

/-- Squared Euclidean norm identity $\|(x, y)\|^2 = x^2 + y^2$ on `Vec2`. -/
theorem norm_vec2_sq (x y : ℝ) : ‖vec2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Squared Euclidean norm expansion $\|v\|^2 = v_0^2 + v_1^2$ for any `v : Vec2`. -/
theorem norm_sq_eq_coords (v : Vec2) : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  simpa using norm_vec2_sq (v 0) (v 1)

/-- Euclidean norm formula $\|(x, y)\| = \sqrt{x^2 + y^2}$ on `Vec2`. -/
theorem norm_vec2 (x y : ℝ) : ‖vec2 x y‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_vec2_sq]

/-- Inner product expansion $\langle u, v \rangle = u_0 v_0 + u_1 v_1$ on `Vec2`. -/
theorem inner_vec2_eq (u v : Vec2) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

theorem abs_coord_zero_le_norm (v : Vec2) : |v 0| ≤ ‖v‖ := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg v)]
  exact Real.sqrt_le_sqrt (by linarith [norm_sq_eq_coords v, sq_nonneg (v 1)])

theorem abs_coord_one_le_norm (v : Vec2) : |v 1| ≤ ‖v‖ := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg v)]
  exact Real.sqrt_le_sqrt (by linarith [norm_sq_eq_coords v, sq_nonneg (v 0)])

/-- Radial unit vector $\hat{r}(\theta) = (\cos\theta, \sin\theta)$ in `Vec2`. -/
def radialUnit (θ : ℝ) : Vec2 := vec2 (Real.cos θ) (Real.sin θ)

theorem radialUnit_apply (θ : ℝ) : radialUnit θ = vec2 (Real.cos θ) (Real.sin θ) := rfl

/-- Angular unit vector $\hat{\theta}(\theta) = (-\sin\theta, \cos\theta)$ in `Vec2`. -/
def angularUnit (θ : ℝ) : Vec2 := vec2 (-Real.sin θ) (Real.cos θ)

theorem angularUnit_apply (θ : ℝ) : angularUnit θ = vec2 (-Real.sin θ) (Real.cos θ) := rfl

@[simp, grind =]
theorem norm_radialUnit (θ : ℝ) : ‖radialUnit θ‖ = 1 := by
  rw [radialUnit, norm_vec2, Real.cos_sq_add_sin_sq, Real.sqrt_one]

@[simp, grind =]
theorem norm_angularUnit (θ : ℝ) : ‖angularUnit θ‖ = 1 := by
  rw [angularUnit, norm_vec2]
  have h : (-Real.sin θ) ^ 2 + Real.cos θ ^ 2 = 1 := by
    linarith [Real.cos_sq_add_sin_sq θ]
  rw [h, Real.sqrt_one]

@[simp, grind =]
theorem inner_radialUnit_angularUnit (θ : ℝ) : ⟪radialUnit θ, angularUnit θ⟫ = 0 := by
  rw [radialUnit, angularUnit, inner_vec2_eq]
  simp
  ring

/-- Polar-to-Cartesian decomposition $E_r \hat{r}(\theta) + E_\theta \hat{\theta}(\theta) =
(E_r \cos\theta - E_\theta \sin\theta, E_r \sin\theta + E_\theta \cos\theta)$. -/
theorem cartesianElectricField_eq_polar (Er Eθ θ : ℝ) :
    Er • radialUnit θ + Eθ • angularUnit θ =
      vec2 (Er * Real.cos θ - Eθ * Real.sin θ) (Er * Real.sin θ + Eθ * Real.cos θ) := by
  ext i
  fin_cases i
  · simp [radialUnit, angularUnit, sub_eq_add_neg]
  · simp [radialUnit, angularUnit]

/-- Norm preservation $\|E_r \hat{r}(\theta) + E_\theta \hat{\theta}(\theta)\|^2 =
E_r^2 + E_\theta^2$ of the polar orthonormal basis. -/
theorem norm_polar_combination_sq (Er Eθ θ : ℝ) :
    ‖Er • radialUnit θ + Eθ • angularUnit θ‖ ^ 2 = Er ^ 2 + Eθ ^ 2 := by
  rw [cartesianElectricField_eq_polar, norm_vec2_sq]
  calc (Er * Real.cos θ - Eθ * Real.sin θ) ^ 2 + (Er * Real.sin θ + Eθ * Real.cos θ) ^ 2
      = (Er ^ 2 + Eθ ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = Er ^ 2 + Eθ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- The open two-dimensional spatial annulus
$\Omega = \{x \in \mathbb{R}^2 : r_1 < \|x\| < r_2\}$. -/
def annulus (r₁ r₂ : ℝ) : Set Vec2 := {x : Vec2 | r₁ < ‖x‖ ∧ ‖x‖ < r₂}

theorem annulus_def (r₁ r₂ : ℝ) : annulus r₁ r₂ = {x : Vec2 | r₁ < ‖x‖ ∧ ‖x‖ < r₂} := rfl

@[simp, grind =]
theorem mem_annulus_iff {r₁ r₂ : ℝ} {x : Vec2} :
    x ∈ annulus r₁ r₂ ↔ r₁ < ‖x‖ ∧ ‖x‖ < r₂ := Iff.rfl

/-- Openness of the spatial annulus $\Omega$. -/
theorem isOpen_annulus (r₁ r₂ : ℝ) : IsOpen (annulus r₁ r₂) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- Boundedness of the spatial annulus $\Omega$. -/
theorem isBounded_annulus (r₁ r₂ : ℝ) : Bornology.IsBounded (annulus r₁ r₂) :=
  Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨max r₂ 0, fun _ hx ↦ by
    simp only [mem_closedBall, dist_zero_right]
    exact hx.2.le.trans (le_max_left _ _)⟩

/-- The median radius $r_m = (r_1 + r_2) / 2$ of the annulus. -/
def medianRadius (r₁ r₂ : ℝ) : ℝ := (r₁ + r₂) / 2

@[simp, grind =]
theorem medianRadius_apply (r₁ r₂ : ℝ) : medianRadius r₁ r₂ = (r₁ + r₂) / 2 := rfl

/-- Exact characterization $\partial\Omega = \{x \in \mathbb{R}^2 : \|x\| = r_1 \lor \|x\| = r_2\}$
of the topological boundary of the annulus when $0 < r_1 < r_2$. -/
theorem frontier_annulus_eq {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    frontier (annulus r₁ r₂) = {x : Vec2 | ‖x‖ = r₁ ∨ ‖x‖ = r₂} := by
  have hclosed : IsClosed {x : Vec2 | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂} :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hcl_sub : closure (annulus r₁ r₂) ⊆ {x : Vec2 | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂} :=
    hclosed.closure_subset_iff.mpr fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩
  ext x
  rw [frontier, (isOpen_annulus r₁ r₂).interior_eq, Set.mem_sdiff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hcl, hnot⟩
    obtain ⟨h1, h2⟩ := hcl_sub hcl
    rcases eq_or_lt_of_le h1 with h1' | h1'
    · exact Or.inl h1'.symm
    · rcases eq_or_lt_of_le h2 with h2' | h2'
      · exact Or.inr h2'
      · exact False.elim (hnot ⟨h1', h2'⟩)
  · rintro (hx1 | hx2)
    · refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, fun h ↦ h.1.ne' hx1⟩
      let t : ℝ := min (ε / 2) ((r₂ - r₁) / 2)
      have ht_pos : 0 < t := lt_min (half_pos hε) (half_pos (sub_pos.mpr hr))
      let y : Vec2 := ((r₁ + t) / r₁) • x
      have hy_norm : ‖y‖ = r₁ + t := by
        rw [norm_smul, hx1, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hr₁.ne']
      refine ⟨y, ⟨by linarith, by linarith [min_le_right (ε / 2) ((r₂ - r₁) / 2)]⟩, ?_⟩
      have hdiff : x - y = -(t / r₁) • x := by
        dsimp [y]
        nth_rw 1 [← one_smul ℝ x]
        rw [← sub_smul]
        congr 1; field_simp [hr₁.ne']; ring
      rw [dist_eq_norm, hdiff, norm_smul, hx1, norm_neg,
        Real.norm_of_nonneg (div_nonneg ht_pos.le hr₁.le), div_mul_cancel₀ _ hr₁.ne']
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    · have hr₂ : 0 < r₂ := hr₁.trans hr
      refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, fun h ↦ h.2.ne hx2⟩
      let t : ℝ := min (ε / 2) ((r₂ - r₁) / 2)
      have ht_pos : 0 < t := lt_min (half_pos hε) (half_pos (sub_pos.mpr hr))
      have hr₂t : 0 ≤ (r₂ - t) / r₂ :=
        div_nonneg (by linarith [min_le_right (ε / 2) ((r₂ - r₁) / 2)]) hr₂.le
      let y : Vec2 := ((r₂ - t) / r₂) • x
      have hy_norm : ‖y‖ = r₂ - t := by
        rw [norm_smul, hx2, Real.norm_of_nonneg hr₂t, div_mul_cancel₀ _ hr₂.ne']
      refine ⟨y, ⟨by linarith [min_le_right (ε / 2) ((r₂ - r₁) / 2)], by linarith⟩, ?_⟩
      have hdiff : x - y = (t / r₂) • x := by
        dsimp [y]
        nth_rw 1 [← one_smul ℝ x]
        rw [← sub_smul]
        congr 1; field_simp [hr₂.ne']; ring
      rw [dist_eq_norm, hdiff, norm_smul, hx2,
        Real.norm_of_nonneg (div_nonneg ht_pos.le hr₂.le), div_mul_cancel₀ _ hr₂.ne']
      exact (min_le_left _ _).trans_lt (half_lt_self hε)

/-- Nonemptiness of the annulus boundary $\partial\Omega$ for $0 < r_1 < r_2$. -/
theorem frontier_annulus_nonempty {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    (frontier (annulus r₁ r₂)).Nonempty := by
  refine ⟨r₁ • radialUnit 0, ?_⟩
  rw [frontier_annulus_eq hr₁ hr, Set.mem_ofPred_eq, norm_smul, norm_radialUnit, mul_one,
    Real.norm_of_nonneg hr₁.le]
  exact Or.inl rfl

/-- Exact formula $\mathrm{dist}(x, \partial\Omega) = \min(\|x\| - r_1, r_2 - \|x\|)$ for every
point $x$ in the closure $\{r_1 \le \|x\| \le r_2\}$ of the annulus ($0 < r_1 < r_2$). -/
theorem infDist_frontier_annulus_of_mem_Icc {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {x : Vec2} (hx : ‖x‖ ∈ Icc r₁ r₂) :
    Metric.infDist x (frontier (annulus r₁ r₂)) = min (‖x‖ - r₁) (r₂ - ‖x‖) := by
  have hx_pos : 0 < ‖x‖ := hr₁.trans_le hx.1
  have hr₂_pos : 0 < r₂ := hr₁.trans hr
  have hne := frontier_annulus_nonempty hr₁ hr
  refine le_antisymm ?_ ?_
  · rw [le_min_iff]
    constructor
    · have hy : (r₁ / ‖x‖) • x ∈ frontier (annulus r₁ r₂) := by
        rw [frontier_annulus_eq hr₁ hr, Set.mem_ofPred_eq, norm_smul,
          Real.norm_of_nonneg (div_nonneg hr₁.le hx_pos.le), div_mul_cancel₀ _ hx_pos.ne']
        exact Or.inl rfl
      refine (Metric.infDist_le_dist_of_mem hy).trans_eq ?_
      have hsub : x - (r₁ / ‖x‖) • x = ((‖x‖ - r₁) / ‖x‖) • x := by
        nth_rw 1 [← one_smul ℝ x]
        rw [← sub_smul]; congr 1; field_simp [hx_pos.ne']
      rw [dist_eq_norm, hsub, norm_smul,
        Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hx.1) hx_pos.le),
        div_mul_cancel₀ _ hx_pos.ne']
    · have hy : (r₂ / ‖x‖) • x ∈ frontier (annulus r₁ r₂) := by
        rw [frontier_annulus_eq hr₁ hr, Set.mem_ofPred_eq, norm_smul,
          Real.norm_of_nonneg (div_nonneg hr₂_pos.le hx_pos.le), div_mul_cancel₀ _ hx_pos.ne']
        exact Or.inr rfl
      refine (Metric.infDist_le_dist_of_mem hy).trans_eq ?_
      have hsub : (r₂ / ‖x‖) • x - x = ((r₂ - ‖x‖) / ‖x‖) • x := by
        calc (r₂ / ‖x‖) • x - x = (r₂ / ‖x‖) • x - (1 : ℝ) • x := by rw [one_smul]
          _ = (r₂ / ‖x‖ - 1) • x := (sub_smul _ _ _).symm
          _ = ((r₂ - ‖x‖) / ‖x‖) • x := by congr 1; field_simp [hx_pos.ne']
      rw [dist_comm, dist_eq_norm, hsub, norm_smul,
        Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hx.2) hx_pos.le),
        div_mul_cancel₀ _ hx_pos.ne']
  · rw [Metric.le_infDist hne]
    intro y hy
    rw [frontier_annulus_eq hr₁ hr, Set.mem_ofPred_eq] at hy
    rcases hy with hy1 | hy2
    · calc min (‖x‖ - r₁) (r₂ - ‖x‖) ≤ ‖x‖ - r₁ := min_le_left _ _
        _ = ‖x‖ - ‖y‖ := by rw [hy1]
        _ ≤ ‖x - y‖ := norm_sub_norm_le x y
        _ = dist x y := (dist_eq_norm x y).symm
    · calc min (‖x‖ - r₁) (r₂ - ‖x‖) ≤ r₂ - ‖x‖ := min_le_right _ _
        _ = ‖y‖ - ‖x‖ := by rw [hy2]
        _ ≤ ‖y - x‖ := norm_sub_norm_le y x
        _ = dist x y := by rw [dist_comm, dist_eq_norm]

/-- Exact formula $\mathrm{dist}(x, \partial\Omega) = \min(\|x\| - r_1, r_2 - \|x\|)$ for every
$x \in \Omega$. -/
theorem infDist_frontier_annulus {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {x : Vec2} (hx : x ∈ annulus r₁ r₂) :
    Metric.infDist x (frontier (annulus r₁ r₂)) = min (‖x‖ - r₁) (r₂ - ‖x‖) :=
  infDist_frontier_annulus_of_mem_Icc hr₁ hr ⟨hx.1.le, hx.2.le⟩

/-! ### 2. Relativistic kinematics, macroscopic moments, and phase-space supports -/

/-- Radial relativistic velocity component $\hat{p}_r = p_r / p^0$, where
$p^0 = \sqrt{1 + \|p\|^2}$ is `MeasureTheory.lorentzFactor p`. -/
def relVelR (p : Vec2) : ℝ := MeasureTheory.relativisticVelocity p 0

/-- Angular relativistic velocity component $\hat{p}_\theta = p_\theta / p^0$, where
$p^0 = \sqrt{1 + \|p\|^2}$ is `MeasureTheory.lorentzFactor p`. -/
def relVelTheta (p : Vec2) : ℝ := MeasureTheory.relativisticVelocity p 1

@[simp, grind =]
theorem relVelR_apply (p : Vec2) : relVelR p = p 0 / MeasureTheory.lorentzFactor p := by
  simp [relVelR, MeasureTheory.relativisticVelocity_def, div_eq_inv_mul]

@[simp, grind =]
theorem relVelTheta_apply (p : Vec2) : relVelTheta p = p 1 / MeasureTheory.lorentzFactor p := by
  simp [relVelTheta, MeasureTheory.relativisticVelocity_def, div_eq_inv_mul]

theorem abs_relVelR_le_one (p : Vec2) : |relVelR p| ≤ 1 :=
  (abs_coord_zero_le_norm (MeasureTheory.relativisticVelocity p)).trans
    (MeasureTheory.norm_relativisticVelocity_lt_one p).le

theorem abs_relVelR_lt_one (p : Vec2) : |relVelR p| < 1 :=
  (abs_coord_zero_le_norm (MeasureTheory.relativisticVelocity p)).trans_lt
    (MeasureTheory.norm_relativisticVelocity_lt_one p)

theorem abs_relVelTheta_le_one (p : Vec2) : |relVelTheta p| ≤ 1 :=
  (abs_coord_one_le_norm (MeasureTheory.relativisticVelocity p)).trans
    (MeasureTheory.norm_relativisticVelocity_lt_one p).le

theorem abs_relVelTheta_lt_one (p : Vec2) : |relVelTheta p| < 1 :=
  (abs_coord_one_le_norm (MeasureTheory.relativisticVelocity p)).trans_lt
    (MeasureTheory.norm_relativisticVelocity_lt_one p)

/-- Macroscopic charge density $\rho(t, r) = \int_{\mathbb{R}^2} f(t, r, p)\,dp$. -/
def chargeDensity (f : ℝ → ℝ → Vec2 → ℝ) (t r : ℝ) : ℝ :=
  ∫ p : Vec2, f t r p

@[simp, grind =]
theorem chargeDensity_apply (f : ℝ → ℝ → Vec2 → ℝ) (t r : ℝ) :
    chargeDensity f t r = ∫ p : Vec2, f t r p := rfl

/-- Radial macroscopic current density
$j_r(t, r) = \int_{\mathbb{R}^2} \hat{p}_r f(t, r, p)\,dp$. -/
def radialCurrent (f : ℝ → ℝ → Vec2 → ℝ) (t r : ℝ) : ℝ :=
  ∫ p : Vec2, relVelR p * f t r p

@[simp, grind =]
theorem radialCurrent_apply (f : ℝ → ℝ → Vec2 → ℝ) (t r : ℝ) :
    radialCurrent f t r = ∫ p : Vec2, relVelR p * f t r p := rfl

/-- Angular macroscopic current density
$j_\theta(t, r) = \int_{\mathbb{R}^2} \hat{p}_\theta f(t, r, p)\,dp$. -/
def angularCurrent (f : ℝ → ℝ → Vec2 → ℝ) (t r : ℝ) : ℝ :=
  ∫ p : Vec2, relVelTheta p * f t r p

@[simp, grind =]
theorem angularCurrent_apply (f : ℝ → ℝ → Vec2 → ℝ) (t r : ℝ) :
    angularCurrent f t r = ∫ p : Vec2, relVelTheta p * f t r p := rfl

/-- Macroscopic current vector $(j_r(t, r), j_\theta(t, r)) \in \mathbb{R}^2$ in the polar frame. -/
def currentVec (f : ℝ → ℝ → Vec2 → ℝ) (t r : ℝ) : Vec2 :=
  vec2 (radialCurrent f t r) (angularCurrent f t r)

@[simp, grind =]
theorem currentVec_apply (f : ℝ → ℝ → Vec2 → ℝ) (t r : ℝ) :
    currentVec f t r = vec2 (radialCurrent f t r) (angularCurrent f t r) := rfl

/-- Spatial support $\mathrm{supp}_x(f)(t) = \{x \in \Omega : \exists p \in \mathbb{R}^2,\;
f(t, \|x\|, p) \ne 0\}$ of an axisymmetric distribution at time $t$. -/
def spatialSupport (r₁ r₂ : ℝ) (f : ℝ → ℝ → Vec2 → ℝ) (t : ℝ) : Set Vec2 :=
  {x ∈ annulus r₁ r₂ | ∃ p : Vec2, f t ‖x‖ p ≠ 0}

@[simp, grind =]
theorem mem_spatialSupport_iff {r₁ r₂ : ℝ} {f : ℝ → ℝ → Vec2 → ℝ} {t : ℝ} {x : Vec2} :
    x ∈ spatialSupport r₁ r₂ f t ↔ x ∈ annulus r₁ r₂ ∧ ∃ p : Vec2, f t ‖x‖ p ≠ 0 := Iff.rfl

/-- Set-to-set infimum distance $\mathrm{dist}(A, B) = \inf_{x \in A} \mathrm{dist}(x, B)$ in
`Vec2`. -/
def setDist (A B : Set Vec2) : ℝ :=
  sInf ((fun x ↦ Metric.infDist x B) '' A)

@[simp, grind =]
theorem setDist_apply (A B : Set Vec2) :
    setDist A B = sInf ((fun x ↦ Metric.infDist x B) '' A) := rfl

/-- Momentum support $\mathrm{supp}_p(f)(t) = \{p \in \mathbb{R}^2 : \exists r \in [r_1, r_2],\;
f(t, r, p) \ne 0\}$ at time $t$. -/
def momentumSupport (r₁ r₂ : ℝ) (f : ℝ → ℝ → Vec2 → ℝ) (t : ℝ) : Set Vec2 :=
  {p : Vec2 | ∃ r ∈ Icc r₁ r₂, f t r p ≠ 0}

@[simp, grind =]
theorem mem_momentumSupport_iff {r₁ r₂ : ℝ} {f : ℝ → ℝ → Vec2 → ℝ} {t : ℝ} {p : Vec2} :
    p ∈ momentumSupport r₁ r₂ f t ↔ ∃ r ∈ Icc r₁ r₂, f t r p ≠ 0 := Iff.rfl

/-- Maximum momentum-support radius $M(t) = \sup_{p \in \mathrm{supp}_p(f)(t)} \|p\|$ at time
$t$. -/
def momentumSupportRadius (r₁ r₂ : ℝ) (f : ℝ → ℝ → Vec2 → ℝ) (t : ℝ) : ℝ :=
  sSup (norm '' momentumSupport r₁ r₂ f t)

@[simp, grind =]
theorem momentumSupportRadius_apply (r₁ r₂ : ℝ) (f : ℝ → ℝ → Vec2 → ℝ) (t : ℝ) :
    momentumSupportRadius r₁ r₂ f t = sSup (norm '' momentumSupport r₁ r₂ f t) := rfl

/-! ### 3. Cylindrical Vlasov–Maxwell equations, initial data, and boundary conditions -/

/-- Radial Lorentz-centrifugal force $E_r + \hat{p}_\theta \bar{B} + \frac{p^0 \hat{p}_\theta^2}{r}$
in cylindrical coordinates. -/
def radialForce (Er Bbar r : ℝ) (p : Vec2) : ℝ :=
  Er + relVelTheta p * Bbar + MeasureTheory.lorentzFactor p * relVelTheta p ^ 2 / r

theorem radialForce_apply (Er Bbar r : ℝ) (p : Vec2) :
    radialForce Er Bbar r p =
      Er + relVelTheta p * Bbar + MeasureTheory.lorentzFactor p * relVelTheta p ^ 2 / r := rfl

/-- Angular Lorentz-Coriolis force
$E_\theta - \hat{p}_r \bar{B} - \frac{p^0 \hat{p}_r \hat{p}_\theta}{r}$ in cylindrical
coordinates. -/
def angularForce (Eθ Bbar r : ℝ) (p : Vec2) : ℝ :=
  Eθ - relVelR p * Bbar - MeasureTheory.lorentzFactor p * relVelR p * relVelTheta p / r

theorem angularForce_apply (Eθ Bbar r : ℝ) (p : Vec2) :
    angularForce Eθ Bbar r p =
      Eθ - relVelR p * Bbar - MeasureTheory.lorentzFactor p * relVelR p * relVelTheta p / r := rfl

theorem radialForce_eq_div_lorentzFactor (Er Bbar r : ℝ) (p : Vec2) :
    radialForce Er Bbar r p =
      Er + relVelTheta p * Bbar + (p 1) ^ 2 / (r * MeasureTheory.lorentzFactor p) := by
  have hp : MeasureTheory.lorentzFactor p ≠ 0 := (MeasureTheory.lorentzFactor_pos p).ne'
  rw [radialForce, relVelTheta_apply]
  congr 1
  field_simp [hp]

theorem angularForce_eq_div_lorentzFactor (Eθ Bbar r : ℝ) (p : Vec2) :
    angularForce Eθ Bbar r p =
      Eθ - relVelR p * Bbar - p 0 * p 1 / (r * MeasureTheory.lorentzFactor p) := by
  have hp : MeasureTheory.lorentzFactor p ≠ 0 := (MeasureTheory.lorentzFactor_pos p).ne'
  rw [angularForce, relVelR_apply, relVelTheta_apply]
  congr 1
  field_simp [hp]

/-- Classical $C^1$ solution predicate for the axisymmetric relativistic Vlasov equation
$\partial_t f + \hat{p}_r \partial_r f + F_r \partial_{p_r} f + F_\theta \partial_{p_\theta} f = 0$
on $[0, T] \times [r_1, r_2] \times \mathbb{R}^2$ under fields
$(E_r, E_\theta, B + B_{\mathrm{ext}})$. -/
def IsVlasovSolutionOn (r₁ r₂ T : ℝ) (Bext : ℝ → ℝ → ℝ)
    (f : ℝ → ℝ → Vec2 → ℝ) (Er Eθ B : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 (fun z : ℝ × ℝ × Vec2 ↦ f z.1 z.2.1 z.2.2) (Icc 0 T ×ˢ Icc r₁ r₂ ×ˢ univ) ∧
  ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2,
    derivWithin (fun τ ↦ f τ r p) (Icc 0 T) t +
      relVelR p * derivWithin (fun s ↦ f t s p) (Icc r₁ r₂) r +
      radialForce (Er t r) (B t r + Bext t r) r p *
        fderiv ℝ (fun q : Vec2 ↦ f t r q) p (vec2 1 0) +
      angularForce (Eθ t r) (B t r + Bext t r) r p *
        fderiv ℝ (fun q : Vec2 ↦ f t r q) p (vec2 0 1) = 0

theorem isVlasovSolutionOn_def (r₁ r₂ T : ℝ) (Bext : ℝ → ℝ → ℝ)
    (f : ℝ → ℝ → Vec2 → ℝ) (Er Eθ B : ℝ → ℝ → ℝ) :
    IsVlasovSolutionOn r₁ r₂ T Bext f Er Eθ B =
      (ContDiffOn ℝ 1 (fun z : ℝ × ℝ × Vec2 ↦ f z.1 z.2.1 z.2.2)
          (Icc 0 T ×ˢ Icc r₁ r₂ ×ˢ univ) ∧
        ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2,
          derivWithin (fun τ ↦ f τ r p) (Icc 0 T) t +
            relVelR p * derivWithin (fun s ↦ f t s p) (Icc r₁ r₂) r +
            radialForce (Er t r) (B t r + Bext t r) r p *
              fderiv ℝ (fun q : Vec2 ↦ f t r q) p (vec2 1 0) +
            angularForce (Eθ t r) (B t r + Bext t r) r p *
              fderiv ℝ (fun q : Vec2 ↦ f t r q) p (vec2 0 1) = 0) := rfl

/-- Classical $C^1$ solution predicate for the axisymmetric cylindrical Maxwell system
$\frac{1}{r}\partial_r(r E_r) = \rho$, $\partial_t E_r = -j_r$,
$\partial_t E_\theta = -\partial_r B - j_\theta$, and
$\partial_t B = -\frac{1}{r}\partial_r(r E_\theta)$ on $[0, T] \times [r_1, r_2]$. -/
def IsMaxwellSolutionOn (r₁ r₂ T : ℝ)
    (f : ℝ → ℝ → Vec2 → ℝ) (Er Eθ B : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Er q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) ∧
  ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Eθ q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) ∧
  ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ B q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) ∧
  (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
    (1 / r) * derivWithin (fun s ↦ s * Er t s) (Icc r₁ r₂) r = chargeDensity f t r) ∧
  (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
    derivWithin (fun τ ↦ Er τ r) (Icc 0 T) t = -radialCurrent f t r) ∧
  (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
    derivWithin (fun τ ↦ Eθ τ r) (Icc 0 T) t =
      -derivWithin (fun s ↦ B t s) (Icc r₁ r₂) r - angularCurrent f t r) ∧
  (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
    derivWithin (fun τ ↦ B τ r) (Icc 0 T) t =
      -(1 / r) * derivWithin (fun s ↦ s * Eθ t s) (Icc r₁ r₂) r)

theorem isMaxwellSolutionOn_def (r₁ r₂ T : ℝ)
    (f : ℝ → ℝ → Vec2 → ℝ) (Er Eθ B : ℝ → ℝ → ℝ) :
    IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B =
      (ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Er q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) ∧
        ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Eθ q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) ∧
        ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ B q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) ∧
        (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
          (1 / r) * derivWithin (fun s ↦ s * Er t s) (Icc r₁ r₂) r = chargeDensity f t r) ∧
        (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
          derivWithin (fun τ ↦ Er τ r) (Icc 0 T) t = -radialCurrent f t r) ∧
        (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
          derivWithin (fun τ ↦ Eθ τ r) (Icc 0 T) t =
            -derivWithin (fun s ↦ B t s) (Icc r₁ r₂) r - angularCurrent f t r) ∧
        (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
          derivWithin (fun τ ↦ B τ r) (Icc 0 T) t =
            -(1 / r) * derivWithin (fun s ↦ s * Eθ t s) (Icc r₁ r₂) r)) := rfl

/-- Initial-boundary value problem solution predicate on $[0, T]$ coupling `IsVlasovSolutionOn`,
`IsMaxwellSolutionOn`, initial data $(f^0, E_\theta^0, B^0, \lambda)$, zero incoming plasma flux on
$\partial\Omega$, and field boundary data $E_\theta^b$. -/
def IsVlasovMaxwellIBVPOn (r₁ r₂ T lam : ℝ)
    (f₀ : ℝ → Vec2 → ℝ) (Eθ₀ B₀ : ℝ → ℝ) (Eb Bext : ℝ → ℝ → ℝ)
    (f : ℝ → ℝ → Vec2 → ℝ) (Er Eθ B : ℝ → ℝ → ℝ) : Prop :=
  IsVlasovSolutionOn r₁ r₂ T Bext f Er Eθ B ∧
  IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B ∧
  (∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, f 0 r p = f₀ r p) ∧
  (∀ r ∈ Icc r₁ r₂, Eθ 0 r = Eθ₀ r) ∧
  (∀ r ∈ Icc r₁ r₂, B 0 r = B₀ r) ∧
  Er 0 r₁ = lam ∧
  (∀ t ∈ Icc 0 T, Eθ t r₁ = Eb t r₁ ∧ Eθ t r₂ = Eb t r₂) ∧
  (∀ t ∈ Icc 0 T, ∀ p : Vec2, (0 ≤ p 0 → f t r₁ p = 0) ∧ (p 0 ≤ 0 → f t r₂ p = 0))

theorem isVlasovMaxwellIBVPOn_iff {r₁ r₂ T lam : ℝ}
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb Bext : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ} :
    IsVlasovMaxwellIBVPOn r₁ r₂ T lam f₀ Eθ₀ B₀ Eb Bext f Er Eθ B ↔
      IsVlasovSolutionOn r₁ r₂ T Bext f Er Eθ B ∧
      IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B ∧
      (∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, f 0 r p = f₀ r p) ∧
      (∀ r ∈ Icc r₁ r₂, Eθ 0 r = Eθ₀ r) ∧
      (∀ r ∈ Icc r₁ r₂, B 0 r = B₀ r) ∧
      Er 0 r₁ = lam ∧
      (∀ t ∈ Icc 0 T, Eθ t r₁ = Eb t r₁ ∧ Eθ t r₂ = Eb t r₂) ∧
      (∀ t ∈ Icc 0 T, ∀ p : Vec2, (0 ≤ p 0 → f t r₁ p = 0) ∧ (p 0 ≤ 0 → f t r₂ p = 0)) :=
  Iff.rfl

/-- Global classical $C^1$ solution predicate on $[0, \infty) \times [r_1, r_2] \times \mathbb{R}^2$
for the axisymmetric relativistic Vlasov–Maxwell initial-boundary value problem. -/
def IsGlobalVlasovMaxwellSolution (r₁ r₂ lam : ℝ)
    (f₀ : ℝ → Vec2 → ℝ) (Eθ₀ B₀ : ℝ → ℝ) (Eb Bext : ℝ → ℝ → ℝ)
    (f : ℝ → ℝ → Vec2 → ℝ) (Er Eθ B : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, 0 ≤ f t r p) ∧
  ∀ T > 0, IsVlasovMaxwellIBVPOn r₁ r₂ T lam f₀ Eθ₀ B₀ Eb Bext f Er Eθ B

theorem isGlobalVlasovMaxwellSolution_iff {r₁ r₂ lam : ℝ}
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb Bext : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ} :
    IsGlobalVlasovMaxwellSolution r₁ r₂ lam f₀ Eθ₀ B₀ Eb Bext f Er Eθ B ↔
      (∀ t ≥ 0, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, 0 ≤ f t r p) ∧
      ∀ T > 0, IsVlasovMaxwellIBVPOn r₁ r₂ T lam f₀ Eθ₀ B₀ Eb Bext f Er Eθ B := Iff.rfl

/-- Compact initial phase-space support condition
$\mathrm{supp}(f^0) \subseteq [r_1 + \delta_0, r_2 - \delta_0] \times \{p \in \mathbb{R}^2 :
\|p\| \le M_0\}$. -/
def HasInitialSupport (r₁ r₂ δ₀ M₀ : ℝ) (f₀ : ℝ → Vec2 → ℝ) : Prop :=
  ∀ r p, f₀ r p ≠ 0 → r ∈ Icc (r₁ + δ₀) (r₂ - δ₀) ∧ ‖p‖ ≤ M₀

@[simp, grind =]
theorem hasInitialSupport_iff {r₁ r₂ δ₀ M₀ : ℝ} {f₀ : ℝ → Vec2 → ℝ} :
    HasInitialSupport r₁ r₂ δ₀ M₀ f₀ ↔
      ∀ r p, f₀ r p ≠ 0 → r ∈ Icc (r₁ + δ₀) (r₂ - δ₀) ∧ ‖p‖ ≤ M₀ := Iff.rfl

/-- Zeroth- and first-order corner compatibility at $(t, r) = (0, r_1)$ and $(0, r_2)$ required for
classical $C^1$ solutions of the axisymmetric Maxwell initial-boundary value problem when $f^0$
vanishes at $r_1, r_2$: $E_\theta^0(r_i) = E_\theta^b(0, r_i)$ and
$\partial_t E_\theta^b(0, r_i) = -\partial_r B^0(r_i)$ for $i \in \{1, 2\}$. -/
def HasCornerCompatibility (r₁ r₂ : ℝ) (Eθ₀ B₀ : ℝ → ℝ) (Eb : ℝ → ℝ → ℝ) : Prop :=
  Eθ₀ r₁ = Eb 0 r₁ ∧
  Eθ₀ r₂ = Eb 0 r₂ ∧
  derivWithin (fun t ↦ Eb t r₁) (Ici 0) 0 = -derivWithin B₀ (Icc r₁ r₂) r₁ ∧
  derivWithin (fun t ↦ Eb t r₂) (Ici 0) 0 = -derivWithin B₀ (Icc r₁ r₂) r₂

@[simp, grind =]
theorem hasCornerCompatibility_iff {r₁ r₂ : ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb : ℝ → ℝ → ℝ} :
    HasCornerCompatibility r₁ r₂ Eθ₀ B₀ Eb ↔
      Eθ₀ r₁ = Eb 0 r₁ ∧ Eθ₀ r₂ = Eb 0 r₂ ∧
      derivWithin (fun t ↦ Eb t r₁) (Ici 0) 0 = -derivWithin B₀ (Icc r₁ r₂) r₁ ∧
      derivWithin (fun t ↦ Eb t r₂) (Ici 0) 0 = -derivWithin B₀ (Icc r₁ r₂) r₂ := Iff.rfl

/-! ### 4. A priori field-growth constants and external magnetic confinement potentials -/

/-- Supremum norm $\sup_{x \in [a, b]} |g(x)|$ on a closed interval $[a, b]$. -/
def supNormIcc (g : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sSup ((fun x ↦ |g x|) '' Icc a b)

@[simp, grind =]
theorem supNormIcc_apply (g : ℝ → ℝ) (a b : ℝ) :
    supNormIcc g a b = sSup ((fun x ↦ |g x|) '' Icc a b) := rfl

theorem supNormIcc_nonneg {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) : 0 ≤ supNormIcc g a b := by
  by_cases hbdd : BddAbove ((fun x ↦ |g x|) '' Icc a b)
  · exact (abs_nonneg (g a)).trans (le_csSup hbdd ⟨a, left_mem_Icc.mpr hab, rfl⟩)
  · simp [supNormIcc, Real.sSup_def, hbdd]

theorem le_supNormIcc_of_continuousOn {g : ℝ → ℝ} {a b x : ℝ}
    (hg : ContinuousOn g (Icc a b)) (hx : x ∈ Icc a b) :
    |g x| ≤ supNormIcc g a b :=
  le_csSup (isCompact_Icc.bddAbove_image hg.abs) ⟨x, hx, rfl⟩

/-- Boundary supremum norm $\|E_\theta^b\|_{L^\infty([0, t] \times \{r_1, r_2\})}$. -/
def boundarySupNorm (r₁ r₂ : ℝ) (Eb : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  max (supNormIcc (fun τ ↦ Eb τ r₁) 0 t) (supNormIcc (fun τ ↦ Eb τ r₂) 0 t)

@[simp, grind =]
theorem boundarySupNorm_apply (r₁ r₂ : ℝ) (Eb : ℝ → ℝ → ℝ) (t : ℝ) :
    boundarySupNorm r₁ r₂ Eb t =
      max (supNormIcc (fun τ ↦ Eb τ r₁) 0 t) (supNormIcc (fun τ ↦ Eb τ r₂) 0 t) := rfl

theorem boundarySupNorm_nonneg (r₁ r₂ : ℝ) (Eb : ℝ → ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ boundarySupNorm r₁ r₂ Eb t :=
  (supNormIcc_nonneg ht).trans (le_max_left _ _)

/-- Radially weighted initial mass $\int_{r_1}^{r_2} \int_{\mathbb{R}^2} r |f^0(r, p)|\,dp\,dr$. -/
def radialMassL1 (r₁ r₂ : ℝ) (f₀ : ℝ → Vec2 → ℝ) : ℝ :=
  ∫ r in r₁..r₂, ∫ p : Vec2, r * |f₀ r p|

theorem radialMassL1_apply (r₁ r₂ : ℝ) (f₀ : ℝ → Vec2 → ℝ) :
    radialMassL1 r₁ r₂ f₀ = ∫ r in r₁..r₂, ∫ p : Vec2, r * |f₀ r p| := rfl

/-- Radially weighted initial kinetic energy
$\int_{r_1}^{r_2} \int_{\mathbb{R}^2} r p^0 |f^0(r, p)|\,dp\,dr$. -/
def radialEnergyL1 (r₁ r₂ : ℝ) (f₀ : ℝ → Vec2 → ℝ) : ℝ :=
  ∫ r in r₁..r₂, ∫ p : Vec2, r * MeasureTheory.lorentzFactor p * |f₀ r p|

theorem radialEnergyL1_apply (r₁ r₂ : ℝ) (f₀ : ℝ → Vec2 → ℝ) :
    radialEnergyL1 r₁ r₂ f₀ =
      ∫ r in r₁..r₂, ∫ p : Vec2, r * MeasureTheory.lorentzFactor p * |f₀ r p| := rfl

/-- Sharp radial electric field upper bound
$E_{r,\max} = \frac{1}{r_1} \int_{r_1}^{r_2} \int_{\mathbb{R}^2} r |f^0(r, p)|\,dp\,dr +
|\lambda|$. -/
def radialFieldBound (r₁ r₂ lam : ℝ) (f₀ : ℝ → Vec2 → ℝ) : ℝ :=
  (1 / r₁) * radialMassL1 r₁ r₂ f₀ + |lam|

theorem radialFieldBound_apply (r₁ r₂ lam : ℝ) (f₀ : ℝ → Vec2 → ℝ) :
    radialFieldBound r₁ r₂ lam f₀ = (1 / r₁) * radialMassL1 r₁ r₂ f₀ + |lam| := rfl

/-- Exponential Grönwall growth rate
$C(t) = \frac{1}{r_1}\left(1 + 4 r_2 \lceil \frac{t}{r_2 - r_1} \rceil
\|E_\theta^b\|_{L^\infty([0, t] \times \partial[r_1, r_2])}\right)$. -/
def fieldGrowthRate (r₁ r₂ : ℝ) (Eb : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / r₁) * (1 + 4 * r₂ * (⌈t / (r₂ - r₁)⌉₊ : ℝ) * boundarySupNorm r₁ r₂ Eb t)

theorem fieldGrowthRate_apply (r₁ r₂ : ℝ) (Eb : ℝ → ℝ → ℝ) (t : ℝ) :
    fieldGrowthRate r₁ r₂ Eb t =
      (1 / r₁) * (1 + 4 * r₂ * (⌈t / (r₂ - r₁)⌉₊ : ℝ) * boundarySupNorm r₁ r₂ Eb t) := rfl

theorem fieldGrowthRate_pos {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (Eb : ℝ → ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 < fieldGrowthRate r₁ r₂ Eb t := by
  have hr₂ : 0 < r₂ := hr₁.trans hr
  have hbn : 0 ≤ boundarySupNorm r₁ r₂ Eb t := boundarySupNorm_nonneg r₁ r₂ Eb ht
  have hprod : 0 ≤ 4 * r₂ * (⌈t / (r₂ - r₁)⌉₊ : ℝ) * boundarySupNorm r₁ r₂ Eb t := by positivity
  rw [fieldGrowthRate_apply]
  positivity

/-- Pre-exponential amplitude $\tilde{C}(t)$ in the a priori $L^\infty$ bound for $E_\theta$ and
$B$. -/
def fieldGrowthAmp (r₁ r₂ lam : ℝ) (f₀ : ℝ → Vec2 → ℝ) (Eθ₀ B₀ : ℝ → ℝ)
    (Eb : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  let N : ℝ := (⌈t / (r₂ - r₁)⌉₊ : ℝ)
  (r₂ / r₁) * (2 * supNormIcc Eθ₀ r₁ r₂ + supNormIcc B₀ r₁ r₂ +
      (4 * N + 2) * boundarySupNorm r₁ r₂ Eb t) +
    (1 / (2 * r₁)) * (2 * r₂ ^ 2 * N *
        (radialFieldBound r₁ r₂ lam f₀ ^ 2 + supNormIcc Eθ₀ r₁ r₂ ^ 2 + supNormIcc B₀ r₁ r₂ ^ 2) +
      2 * N * radialEnergyL1 r₁ r₂ f₀)

theorem fieldGrowthAmp_apply (r₁ r₂ lam : ℝ) (f₀ : ℝ → Vec2 → ℝ) (Eθ₀ B₀ : ℝ → ℝ)
    (Eb : ℝ → ℝ → ℝ) (t : ℝ) :
    fieldGrowthAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t =
      (r₂ / r₁) * (2 * supNormIcc Eθ₀ r₁ r₂ + supNormIcc B₀ r₁ r₂ +
          (4 * (⌈t / (r₂ - r₁)⌉₊ : ℝ) + 2) * boundarySupNorm r₁ r₂ Eb t) +
        (1 / (2 * r₁)) * (2 * r₂ ^ 2 * (⌈t / (r₂ - r₁)⌉₊ : ℝ) *
            (radialFieldBound r₁ r₂ lam f₀ ^ 2 + supNormIcc Eθ₀ r₁ r₂ ^ 2 +
              supNormIcc B₀ r₁ r₂ ^ 2) +
          2 * (⌈t / (r₂ - r₁)⌉₊ : ℝ) * radialEnergyL1 r₁ r₂ f₀) := rfl

/-- Combined pre-exponential field amplitude $\bar{C}(t) = E_{r,\max} + \tilde{C}(t)$ bounding
$\|\vec{E}\|_{L^\infty}$ and $\|B\|_{L^\infty}$ simultaneously for all $t \ge 0$. -/
def totalFieldAmp (r₁ r₂ lam : ℝ) (f₀ : ℝ → Vec2 → ℝ) (Eθ₀ B₀ : ℝ → ℝ)
    (Eb : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  radialFieldBound r₁ r₂ lam f₀ + fieldGrowthAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t

theorem totalFieldAmp_apply (r₁ r₂ lam : ℝ) (f₀ : ℝ → Vec2 → ℝ) (Eθ₀ B₀ : ℝ → ℝ)
    (Eb : ℝ → ℝ → ℝ) (t : ℝ) :
    totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t =
      radialFieldBound r₁ r₂ lam f₀ + fieldGrowthAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t := rfl

/-- Confinement constant $K = \frac{\tilde{C}}{2}(r_2 + r_m)(r_2 - r_1) +
(2 r_2 - r_1)(\frac{2\tilde{C}}{C} + M_0) + r_2 M_0 + \frac{\tilde{C} r_m}{C}$ governing radial
displacement of particle trajectories. -/
def confinementConstK (r₁ r₂ M₀ C Ctilde : ℝ) : ℝ :=
  (Ctilde / 2) * (r₂ + medianRadius r₁ r₂) * (r₂ - r₁) +
    (2 * r₂ - r₁) * (2 * Ctilde / C + M₀) + r₂ * M₀ + Ctilde * medianRadius r₁ r₂ / C

@[simp, grind =]
theorem confinementConstK_apply (r₁ r₂ M₀ C Ctilde : ℝ) :
    confinementConstK r₁ r₂ M₀ C Ctilde =
      (Ctilde / 2) * (r₂ + medianRadius r₁ r₂) * (r₂ - r₁) +
        (2 * r₂ - r₁) * (2 * Ctilde / C + M₀) + r₂ * M₀ +
        Ctilde * medianRadius r₁ r₂ / C := rfl

/-- Time-independent prototype infinite magnetic potential predicate on
$(r_1 + \delta, r_2 - \delta)$: $\psi_{\mathrm{base}} \in C^2((r_1 + \delta, r_2 - \delta))$ and
$\lim_{r \to (r_1 + \delta)^+} |\psi_{\mathrm{base}}(r)| =
\lim_{r \to (r_2 - \delta)^-} |\psi_{\mathrm{base}}(r)| = +\infty$. -/
def IsBasePotential (r₁ r₂ δ : ℝ) (ψbase : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 ψbase (Ioo (r₁ + δ) (r₂ - δ)) ∧
  Tendsto (fun r ↦ |ψbase r|) (𝓝[>] (r₁ + δ)) atTop ∧
  Tendsto (fun r ↦ |ψbase r|) (𝓝[<] (r₂ - δ)) atTop

@[simp, grind =]
theorem isBasePotential_iff {r₁ r₂ δ : ℝ} {ψbase : ℝ → ℝ} :
    IsBasePotential r₁ r₂ δ ψbase ↔
      ContDiffOn ℝ 2 ψbase (Ioo (r₁ + δ) (r₂ - δ)) ∧
      Tendsto (fun r ↦ |ψbase r|) (𝓝[>] (r₁ + δ)) atTop ∧
      Tendsto (fun r ↦ |ψbase r|) (𝓝[<] (r₂ - δ)) atTop := Iff.rfl

/-- Sublevel set $S_L = \{x \in \Omega : r_1 + \delta < \|x\| < r_2 - \delta \land
|\psi_{\mathrm{base}}(\|x\|)| \le L\}$ of a prototype magnetic potential. -/
def potentialSublevel (r₁ r₂ δ : ℝ) (ψbase : ℝ → ℝ) (L : ℝ) : Set Vec2 :=
  {x ∈ annulus r₁ r₂ | ‖x‖ ∈ Ioo (r₁ + δ) (r₂ - δ) ∧ |ψbase ‖x‖| ≤ L}

@[simp, grind =]
theorem mem_potentialSublevel_iff {r₁ r₂ δ : ℝ} {ψbase : ℝ → ℝ} {L : ℝ} {x : Vec2} :
    x ∈ potentialSublevel r₁ r₂ δ ψbase L ↔
      x ∈ annulus r₁ r₂ ∧ ‖x‖ ∈ Ioo (r₁ + δ) (r₂ - δ) ∧ |ψbase ‖x‖| ≤ L := Iff.rfl

/-- Threshold level $\Lambda(t) = \frac{r_2}{r_1} \sup_{r \in [r_1 + \delta_0, r_2 - \delta_0]}
|\psi_{\mathrm{base}}(r)| + \frac{K}{r_1} e^{C t}$ defining the time-dependent confinement region
$U_{\delta_0}(t)$. -/
def confinementThreshold (r₁ r₂ δ₀ M₀ : ℝ) (ψbase : ℝ → ℝ) (C Ctilde t : ℝ) : ℝ :=
  (r₂ / r₁) * supNormIcc ψbase (r₁ + δ₀) (r₂ - δ₀) +
    (confinementConstK r₁ r₂ M₀ C Ctilde / r₁) * Real.exp (C * t)

theorem confinementThreshold_apply (r₁ r₂ δ₀ M₀ : ℝ) (ψbase : ℝ → ℝ) (C Ctilde t : ℝ) :
    confinementThreshold r₁ r₂ δ₀ M₀ ψbase C Ctilde t =
      (r₂ / r₁) * supNormIcc ψbase (r₁ + δ₀) (r₂ - δ₀) +
        (confinementConstK r₁ r₂ M₀ C Ctilde / r₁) * Real.exp (C * t) := rfl

/-- Time-dependent confinement sublevel set
$U_{\delta_0}(t) = \{x \in \Omega : r_1 + \delta < \|x\| < r_2 - \delta \land
|\psi_{\mathrm{base}}(\|x\|)| \le \Lambda(t)\}$. -/
def confinementRegion (r₁ r₂ δ δ₀ M₀ : ℝ) (ψbase : ℝ → ℝ) (C Ctilde t : ℝ) : Set Vec2 :=
  potentialSublevel r₁ r₂ δ ψbase (confinementThreshold r₁ r₂ δ₀ M₀ ψbase C Ctilde t)

theorem confinementRegion_def (r₁ r₂ δ δ₀ M₀ : ℝ) (ψbase : ℝ → ℝ) (C Ctilde t : ℝ) :
    confinementRegion r₁ r₂ δ δ₀ M₀ ψbase C Ctilde t =
      potentialSublevel r₁ r₂ δ ψbase (confinementThreshold r₁ r₂ δ₀ M₀ ψbase C Ctilde t) := rfl

@[simp, grind =]
theorem mem_confinementRegion_iff {r₁ r₂ δ δ₀ M₀ : ℝ} {ψbase : ℝ → ℝ} {C Ctilde t : ℝ} {x : Vec2} :
    x ∈ confinementRegion r₁ r₂ δ δ₀ M₀ ψbase C Ctilde t ↔
      x ∈ annulus r₁ r₂ ∧ ‖x‖ ∈ Ioo (r₁ + δ) (r₂ - δ) ∧
        |ψbase ‖x‖| ≤ confinementThreshold r₁ r₂ δ₀ M₀ ψbase C Ctilde t := Iff.rfl

/-- Moving bar $L_{\mathrm{bar}}(t) = \sup_{x \in U_{\delta_0}(t)} |\psi_{\mathrm{base}}(\|x\|)|$
measuring the maximum base potential on $U_{\delta_0}(t)$. -/
def movingBar (r₁ r₂ δ δ₀ M₀ : ℝ) (ψbase : ℝ → ℝ) (C Ctilde t : ℝ) : ℝ :=
  sSup ((fun x : Vec2 ↦ |ψbase ‖x‖|) '' confinementRegion r₁ r₂ δ δ₀ M₀ ψbase C Ctilde t)

theorem movingBar_apply (r₁ r₂ δ δ₀ M₀ : ℝ) (ψbase : ℝ → ℝ) (C Ctilde t : ℝ) :
    movingBar r₁ r₂ δ δ₀ M₀ ψbase C Ctilde t =
      sSup ((fun x : Vec2 ↦ |ψbase ‖x‖|) '' confinementRegion r₁ r₂ δ δ₀ M₀ ψbase C Ctilde t) :=
  rfl

/-- External magnetic field
$B_{\mathrm{ext}}(t, r) = \frac{1}{r} \partial_r(r \psi_{\mathrm{ext}}(t, r))$ generated by an
axisymmetric magnetic potential $\psi_{\mathrm{ext}}$. -/
def externalMagField (r₁ r₂ : ℝ) (ψext : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  (1 / r) * derivWithin (fun s ↦ s * ψext t s) (Icc r₁ r₂) r

@[simp, grind =]
theorem externalMagField_apply (r₁ r₂ : ℝ) (ψext : ℝ → ℝ → ℝ) (t r : ℝ) :
    externalMagField r₁ r₂ ψext t r =
      (1 / r) * derivWithin (fun s ↦ s * ψext t s) (Icc r₁ r₂) r := rfl

/-- Finite-in-time truncated external magnetic potential predicate extending a prototype potential
$\psi_{\mathrm{base}}$ (`IsBasePotential r₁ r₂ δ ψbase`):
1. $\psi_{\mathrm{ext}} \in C^2([0, \infty) \times [r_1, r_2])$;
2. On the active interior sublevel region where $r \in (r_1 + \delta, r_2 - \delta)$ and
   $|\psi_{\mathrm{base}}(r)| \le \Lambda(t)$ (using `fieldGrowthRate` and `totalFieldAmp`),
   $\psi_{\mathrm{ext}}(t, r) = \psi_{\mathrm{base}}(r)$ and
   $\partial_t \psi_{\mathrm{ext}}(t, r) = 0$. -/
def IsExternalPotential (r₁ r₂ δ δ₀ M₀ lam : ℝ) (f₀ : ℝ → Vec2 → ℝ)
    (Eθ₀ B₀ : ℝ → ℝ) (Eb : ℝ → ℝ → ℝ) (ψbase : ℝ → ℝ) (ψext : ℝ → ℝ → ℝ) : Prop :=
  IsBasePotential r₁ r₂ δ ψbase ∧
  ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ ψext q.1 q.2) (Ici 0 ×ˢ Icc r₁ r₂) ∧
  ∀ t ≥ 0, ∀ r ∈ Ioo (r₁ + δ) (r₂ - δ),
    |ψbase r| ≤ confinementThreshold r₁ r₂ δ₀ M₀ ψbase (fieldGrowthRate r₁ r₂ Eb t)
        (totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t) t →
      ψext t r = ψbase r ∧ derivWithin (fun τ ↦ ψext τ r) (Ici 0) t = 0

theorem isExternalPotential_iff {r₁ r₂ δ δ₀ M₀ lam : ℝ} {f₀ : ℝ → Vec2 → ℝ}
    {Eθ₀ B₀ : ℝ → ℝ} {Eb : ℝ → ℝ → ℝ} {ψbase : ℝ → ℝ} {ψext : ℝ → ℝ → ℝ} :
    IsExternalPotential r₁ r₂ δ δ₀ M₀ lam f₀ Eθ₀ B₀ Eb ψbase ψext ↔
      IsBasePotential r₁ r₂ δ ψbase ∧
      ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ ψext q.1 q.2) (Ici 0 ×ˢ Icc r₁ r₂) ∧
      ∀ t ≥ 0, ∀ r ∈ Ioo (r₁ + δ) (r₂ - δ),
        |ψbase r| ≤ confinementThreshold r₁ r₂ δ₀ M₀ ψbase (fieldGrowthRate r₁ r₂ Eb t)
            (totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t) t →
          ψext t r = ψbase r ∧ derivWithin (fun τ ↦ ψext τ r) (Ici 0) t = 0 := Iff.rfl

end Papers.arxiv_2111_04583
