module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. V. Klibanov, V. A. Khoa, A. V. Smirnov,
   L. H. Nguyen, G. W. Bidney, L. H. Nguyen, A. J. Sullivan, V. N. Astratov, "Convexification
   inversion method for nonlinear SAR imaging with experimentally collected data",
   arXiv:2103.10431 (v1), https://arxiv.org/abs/2103.10431. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stripmap SAR Geometry, Forward Scattering Model, and Incident Wave Asymptotics

This module formalizes the three-dimensional stripmap synthetic aperture radar (SAR) geometry,
the forward chirp-driven wave and Lippmann–Schwinger scattering model, the stationary-phase
wavenumber asymptotics of the circular disk antenna integral, and the slant-range inverse-problem
restriction from `arXiv:2103.10431v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_10431.targetCube`, `Papers.arxiv_2103_10431.sourcePoint`,
  `Papers.arxiv_2103_10431.sourceLine`, `Papers.arxiv_2103_10431.centralRayDir`,
  `Papers.arxiv_2103_10431.centralRay`, `Papers.arxiv_2103_10431.slantRangePlane`:
  stripmap SAR geometry and slant-range imaging plane.
- `Papers.arxiv_2103_10431.IsAdmissibleDielectric3D`,
  `Papers.arxiv_2103_10431.admissibleDielectricBump`,
  `Papers.arxiv_2103_10431.IsWaveCauchySolution3D`,
  `Papers.arxiv_2103_10431.chirpWindow`, `Papers.arxiv_2103_10431.chirpAmplitude`,
  `Papers.arxiv_2103_10431.signalWavelength`, `Papers.arxiv_2103_10431.fresnelBeamwidth`:
  localized dielectric constant, hyperbolic wave Cauchy problem, chirp pulse, and Fresnel beamwidth.
- `Papers.arxiv_2103_10431.IsAntennaCutoff3D`, `Papers.arxiv_2103_10431.antennaCutoffBump`,
  `Papers.arxiv_2103_10431.antennaDisk`, `Papers.arxiv_2103_10431.planarEmbed`,
  `Papers.arxiv_2103_10431.timeFourierTransform`,
  `Papers.arxiv_2103_10431.helmholtzGreenKernel`, `Papers.arxiv_2103_10431.incidentWave`,
  `Papers.arxiv_2103_10431.IsLippmannSchwingerSolution`:
  circular antenna cutoff, Helmholtz Green kernel, incident wave, and Lippmann–Schwinger equation.
- `Papers.arxiv_2103_10431.antennaDiskIntegral`,
  `Papers.arxiv_2103_10431.antennaDiskIntegral_asymptotic`,
  `Papers.arxiv_2103_10431.lem1_antennaDiskIntegral_inside`,
  `Papers.arxiv_2103_10431.lem1_antennaDiskIntegral_outside`,
  `Papers.arxiv_2103_10431.lem1_literal_3d_eval_counterexample`:
  high-wavenumber stationary-phase asymptotics and far-field on-axis evaluation counterexample.

## Source correspondence

- `ex_article.tex`, `` (lines 219–288): stripmap SAR geometry, `L_{\mathrm{src}}`,
  central ray `CRL(\mathbf{x}_0)`, elevation angle `\theta`, and slant-range plane `P`.
- `ex_article.tex`, `` (lines 294–432): `\eqref{eps}`, `\eqref{forward1}`,
  `\eqref{50.4}`, Fresnel remark, `\eqref{mm}`, `\eqref{fourier}`, and `\eqref{forward2}`.
- `ex_article.tex`, ``, `\eqref{asymp}` (lines 433–498): disk antenna asymptotics.
- `ex_article.tex`, `` (lines 499–535): SAR trace `F(\mathbf{x}_0, t)` and plane `P`.

## Formalization notes

- In `ex_article.tex` (`arXiv:2103.10431v1`, `\eqref{asymp}`, lines 444–445), the inside-disk
  leading factor is written as `m(\eta, \theta, \mathbf{x}, \mathbf{x}_0, D)` at `\mathbf{x} =
  (x, y, z)`, whereas line 488 of the proof evaluates `m(x, y)` on the antenna plane `z = z_0`.
  Since `\eqref{mm}` sets `m = 0` for `|\mathbf{x} - \mathbf{x}_0| \ge D / 2`, literal 3D evaluation
  vanishes at `\mathbf{x} = (x_0, y_0, z_0 + D)` (`lem1_literal_3d_eval_counterexample`); the
  repaired statements evaluate `m` at `planarEmbed z₀ ![x 0, x 1] = (x, y, z_0)`.
-/

public section

namespace Papers.arxiv_2103_10431

open MeasureTheory Set Filter Complex Real
open scoped Topology ContDiff RealInnerProductSpace ENNReal

noncomputable section

local notation "Vec2" => EuclideanSpace ℝ (Fin 2)
local notation "Vec3" => EuclideanSpace ℝ (Fin 3)

/-! ### Stripmap SAR Geometry (``) -/

/-- Open cubic target domain `(-Rbar, Rbar)³ ⊆ ℝ³` in which scatterers of interest reside. -/
def targetCube (Rbar : ℝ) : Set Vec3 := {x | ∀ i : Fin 3, x i ∈ Set.Ioo (-Rbar) Rbar}

@[simp] theorem mem_targetCube {Rbar : ℝ} {x : Vec3} :
    x ∈ targetCube Rbar ↔ ∀ i : Fin 3, x i ∈ Set.Ioo (-Rbar) Rbar := Iff.rfl

/-- Any point outside `targetCube Rbar` has Euclidean norm at least `Rbar`. -/
theorem le_norm_of_notMem_targetCube {Rbar : ℝ} {x : Vec3} (hx : x ∉ targetCube Rbar) :
    Rbar ≤ ‖x‖ := by
  simp only [mem_targetCube, Set.mem_Ioo, not_forall, not_and] at hx
  obtain ⟨i, hi⟩ := hx
  have habs : Rbar ≤ |x i| := by
    by_cases hlt : -Rbar < x i
    · exact (not_lt.mp (hi hlt)).trans (le_abs_self (x i))
    · exact (le_neg.mp (not_lt.mp hlt)).trans (neg_le_abs (x i))
  exact habs.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) x i)

/-- Coincident transmitter-receiver point `(x₀, y₀, z₀) ∈ ℝ³`. -/
@[expose] def sourcePoint (x₀ y₀ z₀ : ℝ) : Vec3 := WithLp.toLp 2 ![x₀, y₀, z₀]

@[simp] theorem sourcePoint_apply_zero (x₀ y₀ z₀ : ℝ) : sourcePoint x₀ y₀ z₀ 0 = x₀ := rfl
@[simp] theorem sourcePoint_apply_one (x₀ y₀ z₀ : ℝ) : sourcePoint x₀ y₀ z₀ 1 = y₀ := rfl
@[simp] theorem sourcePoint_apply_two (x₀ y₀ z₀ : ℝ) : sourcePoint x₀ y₀ z₀ 2 = z₀ := rfl

/-- Finite open source line segment `{(x₀, y₀, z₀) ∈ ℝ³ | x₀ ∈ (-L, L)}` at fixed `(y₀, z₀)`. -/
def sourceLine (L y₀ z₀ : ℝ) : Set Vec3 := {p | ∃ x₀ ∈ Set.Ioo (-L) L, p = sourcePoint x₀ y₀ z₀}

@[simp] theorem mem_sourceLine {L y₀ z₀ : ℝ} {p : Vec3} :
    p ∈ sourceLine L y₀ z₀ ↔ ∃ x₀ ∈ Set.Ioo (-L) L, p = sourcePoint x₀ y₀ z₀ := Iff.rfl

/-- Unit direction vector `(1, 0, 0)` along the stripmap flight line. -/
def sourceLineDir : Vec3 := WithLp.toLp 2 ![1, 0, 0]

/-- Unit direction `(0, cos θ, -sin θ)` of the downward-tilted central antenna ray. -/
@[expose] def centralRayDir (θ : ℝ) : Vec3 := WithLp.toLp 2 ![0, Real.cos θ, -Real.sin θ]

@[simp] theorem centralRayDir_apply_zero (θ : ℝ) : centralRayDir θ 0 = 0 := rfl
@[simp] theorem centralRayDir_apply_one (θ : ℝ) : centralRayDir θ 1 = Real.cos θ := rfl
@[simp] theorem centralRayDir_apply_two (θ : ℝ) : centralRayDir θ 2 = -Real.sin θ := rfl

/-- The central ray direction `(0, cos θ, -sin θ)` has unit Euclidean norm for every `θ`. -/
@[simp] theorem norm_centralRayDir (θ : ℝ) : ‖centralRayDir θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [centralRayDir_apply_zero, centralRayDir_apply_one, centralRayDir_apply_two,
    Real.norm_eq_abs, sq_abs]
  rw [show (0 : ℝ) ^ 2 + Real.cos θ ^ 2 + (-Real.sin θ) ^ 2 = 1 by
    linear_combination Real.cos_sq_add_sin_sq θ, Real.sqrt_one]

/-- The central ray direction is orthogonal to the flight-line unit tangent `(1, 0, 0)`. -/
@[simp] theorem inner_sourceLineDir_centralRayDir (θ : ℝ) :
    ⟪sourceLineDir, centralRayDir θ⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [sourceLineDir]

/-- Every chord of `sourceLine L y₀ z₀` is orthogonal to `centralRayDir θ`. -/
theorem centralRayDir_orthogonal_sourceLine {L y₀ z₀ : ℝ} {p q : Vec3}
    (hp : p ∈ sourceLine L y₀ z₀) (hq : q ∈ sourceLine L y₀ z₀) (θ : ℝ) :
    ⟪p - q, centralRayDir θ⟫ = 0 := by
  rcases hp with ⟨x₁, -, rfl⟩; rcases hq with ⟨x₂, -, rfl⟩
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp

/-- The Euclidean angle between `centralRayDir θ` and its horizontal projection `(0, cos θ, 0)`
equals `θ` for `θ ∈ (0, π / 2)`. -/
theorem angle_centralRayDir_horizontalProj {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    InnerProductGeometry.angle (centralRayDir θ) (WithLp.toLp 2 ![0, Real.cos θ, 0]) = θ := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  rw [InnerProductGeometry.angle, norm_centralRayDir, one_mul]
  have hnorm : ‖(WithLp.toLp 2 ![0, Real.cos θ, 0] : Vec3)‖ = Real.cos θ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs, Real.sqrt_sq hcos.le]
  have hinner : ⟪centralRayDir θ, (WithLp.toLp 2 ![0, Real.cos θ, 0] : Vec3)⟫ = Real.cos θ ^ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [pow_two]
  rw [hnorm, hinner, pow_two, mul_div_cancel_right₀ _ hcos.ne']
  exact Real.arccos_cos hθ.1.le (hθ.2.le.trans (half_le_self Real.pi_pos.le))

/-- Every horizontal vector `w` (`w 2 = 0`) makes angle at least `θ` with `centralRayDir θ`
for `θ ∈ (0, π / 2)`, showing that `θ` is the inclination angle with `{z = z₀}`. -/
theorem angle_centralRayDir_horizontal_ge {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {w : Vec3} (hw : w 2 = 0) : θ ≤ InnerProductGeometry.angle (centralRayDir θ) w := by
  by_cases hw0 : w = 0
  · subst hw0; rw [InnerProductGeometry.angle_zero_right]; exact hθ.2.le
  · have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    rw [InnerProductGeometry.angle, norm_centralRayDir, one_mul]
    have hle : ⟪centralRayDir θ, w⟫ / ‖w‖ ≤ Real.cos θ := by
      rw [div_le_iff₀ hnorm, PiLp.inner_apply, Fin.sum_univ_three]
      simp only [centralRayDir_apply_zero, centralRayDir_apply_one, centralRayDir_apply_two,
        hw, RCLike.inner_apply, conj_trivial, mul_zero, zero_add]
      have hcoord : w 1 ≤ ‖w‖ := (le_abs_self (w 1)).trans
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) w 1)
      linarith [mul_le_mul_of_nonneg_right hcoord hcos.le]
    calc θ = Real.arccos (Real.cos θ) :=
          (Real.arccos_cos hθ.1.le (hθ.2.le.trans (half_le_self Real.pi_pos.le))).symm
      _ ≤ Real.arccos (⟪centralRayDir θ, w⟫ / ‖w‖) := Real.arccos_le_arccos hle

/-- Half-line central ray `{x₀ + s • centralRayDir θ | 0 ≤ s}` of the antenna at `x₀`. -/
def centralRay (x₀ : Vec3) (θ : ℝ) : Set Vec3 := {p | ∃ s : ℝ, 0 ≤ s ∧ p = x₀ + s • centralRayDir θ}

/-- Central rays at any two source positions are parallel translates of one another. -/
theorem centralRay_translate (x₀ x₁ : Vec3) (θ : ℝ) :
    centralRay x₁ θ = (fun p ↦ (x₁ - x₀) + p) '' centralRay x₀ θ := by
  ext p; constructor
  · rintro ⟨s, hs, rfl⟩; exact ⟨x₀ + s • centralRayDir θ, ⟨s, hs, rfl⟩, by abel_nf⟩
  · rintro ⟨q, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨s, hs, by abel_nf⟩

/-- Slant-range imaging plane spanned by the line of sources and all central antenna rays. -/
def slantRangePlane (y₀ z₀ θ : ℝ) : Set Vec3 :=
  {p | ∃ x s : ℝ, p = sourcePoint x y₀ z₀ + s • centralRayDir θ}

/-- Cartesian hyperplane characterization of `slantRangePlane y₀ z₀ θ`. -/
theorem slantRangePlane_eq_hyperplane (y₀ z₀ θ : ℝ) :
    slantRangePlane y₀ z₀ θ = {p | (p 1 - y₀) * Real.sin θ + (p 2 - z₀) * Real.cos θ = 0} := by
  ext p; constructor
  · rintro ⟨x, s, rfl⟩
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      sourcePoint_apply_one, sourcePoint_apply_two, centralRayDir_apply_one,
      centralRayDir_apply_two]; ring
  · intro hp; simp only [Set.mem_ofPred_eq] at hp
    refine ⟨p 0, (p 1 - y₀) * Real.cos θ - (p 2 - z₀) * Real.sin θ, ?_⟩
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    ext i; fin_cases i
    · simp
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        sourcePoint_apply_one, centralRayDir_apply_one]
      linear_combination Real.sin θ * hp - (p 1 - y₀) * hcs
    · simp only [Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        sourcePoint_apply_two, centralRayDir_apply_two]
      linear_combination Real.cos θ * hp - (p 2 - z₀) * hcs

/-- The line of sources `sourceLine L y₀ z₀` lies in `slantRangePlane y₀ z₀ θ`. -/
theorem sourceLine_subset_slantRangePlane (L y₀ z₀ θ : ℝ) :
    sourceLine L y₀ z₀ ⊆ slantRangePlane y₀ z₀ θ := by
  rintro p ⟨x₀, -, rfl⟩; exact ⟨x₀, 0, by simp⟩

/-- Every central ray originating on `sourceLine L y₀ z₀` lies in `slantRangePlane y₀ z₀ θ`. -/
theorem centralRay_subset_slantRangePlane {L y₀ z₀ θ : ℝ} {x₀ : Vec3}
    (hx₀ : x₀ ∈ sourceLine L y₀ z₀) : centralRay x₀ θ ⊆ slantRangePlane y₀ z₀ θ := by
  rcases hx₀ with ⟨x, -, rfl⟩; rintro p ⟨s, -, rfl⟩; exact ⟨x, s, rfl⟩

/-! ### Forward Scattering Problem, Chirp Source, and Antenna Model (``) -/

/-- Smooth spatially distributed dielectric constant satisfying `1 ≤ ε_r` inside `targetCube Rbar`
and vacuum value `ε_r = 1` outside `targetCube Rbar`. -/
def IsAdmissibleDielectric3D (Rbar : ℝ) (ε_r : Vec3 → ℝ) : Prop :=
  ContDiff ℝ ∞ ε_r ∧ (∀ x ∈ targetCube Rbar, 1 ≤ ε_r x) ∧ (∀ x, x ∉ targetCube Rbar → ε_r x = 1)

/-- Concrete nontrivial `C^∞` dielectric constant `1 + b(x)` supported inside `targetCube Rbar`. -/
def admissibleDielectricBump (Rbar : ℝ) (hR : 0 < Rbar) : Vec3 → ℝ :=
  let b : ContDiffBump (0 : Vec3) := ⟨Rbar / 2, Rbar, half_pos hR, half_lt_self hR⟩
  fun x ↦ 1 + b x

/-- `admissibleDielectricBump Rbar hR` is an admissible dielectric strictly exceeding `1` at `0`. -/
theorem isAdmissibleDielectric3D_bump {Rbar : ℝ} (hR : 0 < Rbar) :
    IsAdmissibleDielectric3D Rbar (admissibleDielectricBump Rbar hR) ∧
      1 < admissibleDielectricBump Rbar hR 0 := by
  let b : ContDiffBump (0 : Vec3) := ⟨Rbar / 2, Rbar, half_pos hR, half_lt_self hR⟩
  refine ⟨⟨contDiff_const.add b.contDiff, fun x _ ↦ ?_, fun x hx ↦ ?_⟩, ?_⟩
  · dsimp [admissibleDielectricBump]; linarith [b.nonneg' x]
  · have hdist : b.rOut ≤ dist x 0 := by simpa [b] using le_norm_of_notMem_targetCube hx
    simp [admissibleDielectricBump, b, b.zero_of_le_dist hdist]
  · have h0 : b 0 = 1 := b.one_of_mem_closedBall (by simp [b, (half_pos hR).le])
    simp [admissibleDielectricBump, b, h0]

/-- Three-dimensional spatial Laplacian `∑ᵢ ∂ᵢ² w` on `EuclideanSpace ℝ (Fin 3)`. -/
def laplacian3D (w : Vec3 → ℂ) (x : Vec3) : ℂ :=
  ∑ i : Fin 3,
    deriv (fun s ↦ deriv (fun r ↦ w (WithLp.toLp 2 (Function.update x.ofLp i r))) s) (x i)

/-- Classical solution predicate for the 3D hyperbolic wave Cauchy problem on `ℝ³ × (0, T)`. -/
def IsWaveCauchySolution3D (T : ℝ) (ε_r : Vec3 → ℝ) (x₀ : Vec3)
    (W : ℝ → Vec3 → Vec3 → ℂ) (u : Vec3 → Vec3 → ℝ → ℂ) : Prop :=
  (∀ x, ∀ t ∈ Set.Ioo 0 T,
    (ε_r x : ℂ) * deriv (fun s ↦ deriv (u x x₀) s) t =
      laplacian3D (fun y ↦ u y x₀ t) x + W t x x₀) ∧
  (∀ x, u x x₀ 0 = 0 ∧ deriv (u x x₀) 0 = 0)

/-- Zero field solves the homogeneous (`W ≡ 0`) 3D wave Cauchy problem. -/
theorem isWaveCauchySolution3D_zero (T : ℝ) (ε_r : Vec3 → ℝ) (x₀ : Vec3) :
    IsWaveCauchySolution3D T ε_r x₀ (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) := by
  simp [IsWaveCauchySolution3D, laplacian3D]

/-- Rectangular pulse indicator `1` on `(0, τ)` and `0` outside `(0, τ)`. -/
def chirpWindow (τ t : ℝ) : ℝ := Set.indicator (Set.Ioo 0 τ) (fun _ ↦ (1 : ℝ)) t

@[simp] theorem chirpWindow_of_mem {τ t : ℝ} (ht : t ∈ Set.Ioo 0 τ) : chirpWindow τ t = 1 :=
  Set.indicator_of_mem ht _

@[simp] theorem chirpWindow_of_notMem {τ t : ℝ} (ht : t ∉ Set.Ioo 0 τ) : chirpWindow τ t = 0 :=
  Set.indicator_of_notMem ht _

/-- Linear frequency-modulated chirp envelope `χ_τ(t) exp(-i α (t - τ / 2)²)`. -/
def chirpAmplitude (α τ t : ℝ) : ℂ :=
  (chirpWindow τ t : ℂ) * Complex.exp (-Complex.I * (α : ℂ) * ((t - τ / 2 : ℝ) : ℂ) ^ 2)

/-- Inside the active pulse interval `(0, τ)`, the chirp envelope has unit modulus. -/
theorem norm_chirpAmplitude_of_mem {α τ t : ℝ} (ht : t ∈ Set.Ioo 0 τ) :
    ‖chirpAmplitude α τ t‖ = 1 := by
  rw [chirpAmplitude, chirpWindow_of_mem ht, Complex.ofReal_one, one_mul,
    show -Complex.I * (α : ℂ) * ((t - τ / 2 : ℝ) : ℂ) ^ 2 =
      ((-α * (t - τ / 2) ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Carrier-modulated wavelength `2 π c₀ / ω₀` of the antenna signal. -/
def signalWavelength (c₀ ω₀ : ℝ) : ℝ := 2 * Real.pi * c₀ / ω₀

/-- Full Fresnel angular beamwidth `2 * lam₀ / D` of a circular antenna of diameter `D`. -/
def fresnelBeamwidth (lam₀ D : ℝ) : ℝ := 2 * lam₀ / D

theorem signalWavelength_pos {c₀ ω₀ : ℝ} (hc₀ : 0 < c₀) (hω₀ : 0 < ω₀) :
    0 < signalWavelength c₀ ω₀ := by unfold signalWavelength; positivity

theorem fresnelBeamwidth_pos {lam₀ D : ℝ} (hlam₀ : 0 < lam₀) (hD : 0 < D) :
    0 < fresnelBeamwidth lam₀ D := by unfold fresnelBeamwidth; positivity

/-- Smooth 3D circular-antenna cutoff centered at `x₀` of diameter `D` and width
`η ∈ (0, D / 2)`. -/
def IsAntennaCutoff3D (η D : ℝ) (x₀ : Vec3) (m : Vec3 → ℝ) : Prop :=
  0 < η ∧ η < D / 2 ∧ ContDiff ℝ ∞ m ∧ (∀ x, ‖x - x₀‖ < D / 2 - η → m x = 1) ∧
    (∀ x, D / 2 ≤ ‖x - x₀‖ → m x = 0) ∧ (∀ x, m x ∈ Set.Icc 0 1)

/-- Concrete `C^∞` instantiation of `IsAntennaCutoff3D` via `ContDiffBump` on `ℝ³`. -/
def antennaCutoffBump (η D : ℝ) (hη : 0 < η) (hηD : η < D / 2) (x₀ : Vec3) : Vec3 → ℝ :=
  let b : ContDiffBump x₀ := ⟨D / 2 - η, D / 2, sub_pos.mpr hηD, sub_lt_self (D / 2) hη⟩
  fun x ↦ b x

/-- `antennaCutoffBump` satisfies all properties of `IsAntennaCutoff3D`. -/
theorem isAntennaCutoff3D_bump {η D : ℝ} (hη : 0 < η) (hηD : η < D / 2) (x₀ : Vec3) :
    IsAntennaCutoff3D η D x₀ (antennaCutoffBump η D hη hηD x₀) := by
  let b : ContDiffBump x₀ := ⟨D / 2 - η, D / 2, sub_pos.mpr hηD, sub_lt_self (D / 2) hη⟩
  exact ⟨hη, hηD, b.contDiff,
    fun x hx ↦ b.one_of_mem_closedBall (Metric.mem_closedBall.mpr hx.le),
    fun x hx ↦ b.zero_of_le_dist (by simpa [b, dist_eq_norm] using hx),
    fun x ↦ ⟨b.nonneg, b.le_one⟩⟩

/-- Open planar circular antenna disk `B((x₀, y₀), D / 2) ⊆ ℝ²` in rotated antenna coordinates. -/
def antennaDisk (x₀ y₀ D : ℝ) : Set Vec2 := Metric.ball (WithLp.toLp 2 ![x₀, y₀]) (D / 2)

@[simp] theorem mem_antennaDisk {x₀ y₀ D : ℝ} {ξ : Vec2} :
    ξ ∈ antennaDisk x₀ y₀ D ↔ dist ξ (WithLp.toLp 2 ![x₀, y₀]) < D / 2 := Metric.mem_ball

/-- Isometric horizontal embedding `(ξ₀, ξ₁) ↦ (ξ₀, ξ₁, z₀)` of the antenna plane into `ℝ³`. -/
@[expose] def planarEmbed (z₀ : ℝ) (ξ : Vec2) : Vec3 := WithLp.toLp 2 ![ξ 0, ξ 1, z₀]

@[simp] theorem planarEmbed_apply_zero (z₀ : ℝ) (ξ : Vec2) : planarEmbed z₀ ξ 0 = ξ 0 := rfl
@[simp] theorem planarEmbed_apply_one (z₀ : ℝ) (ξ : Vec2) : planarEmbed z₀ ξ 1 = ξ 1 := rfl
@[simp] theorem planarEmbed_apply_two (z₀ : ℝ) (ξ : Vec2) : planarEmbed z₀ ξ 2 = z₀ := rfl

/-- When `x₀ 2 = z₀`, the 3D distance from `planarEmbed z₀ ξ` to `x₀` equals planar distance. -/
theorem norm_planarEmbed_sub {z₀ : ℝ} {x₀ : Vec3} (hz₀ : x₀ 2 = z₀) (ξ : Vec2) :
    ‖planarEmbed z₀ ξ - x₀‖ = dist ξ (WithLp.toLp 2 ![x₀ 0, x₀ 1]) := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1; rw [Fin.sum_univ_three, Fin.sum_univ_two]; simp [hz₀]

/-- Any `IsAntennaCutoff3D` function vanishes on `planarEmbed z₀ ξ` outside `antennaDisk`. -/
theorem IsAntennaCutoff3D.planarEmbed_eq_zero_of_notMem {η D z₀ : ℝ} {x₀ : Vec3} {m : Vec3 → ℝ}
    (hm : IsAntennaCutoff3D η D x₀ m) (hz₀ : x₀ 2 = z₀) {ξ : Vec2}
    (hξ : ξ ∉ antennaDisk (x₀ 0) (x₀ 1) D) : m (planarEmbed z₀ ξ) = 0 := by
  apply hm.2.2.2.2.1; rw [norm_planarEmbed_sub hz₀]
  exact not_lt.mp (by simpa [mem_antennaDisk] using hξ)

/-- Causal Laplace-Fourier transform `∫_{0}^{∞} f(t) exp(i k t) dt` with respect to time `t`. -/
def timeFourierTransform (f : ℝ → ℂ) (k : ℝ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), f t * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))

/-- For `0 ≤ τ`, the causal time Fourier transform of the chirp pulse reduces to `[0, τ]`. -/
theorem timeFourierTransform_chirp (α τ ω₀ k : ℝ) (hτ : 0 ≤ τ) :
    timeFourierTransform
        (fun t ↦ chirpAmplitude α τ t * Complex.exp (-Complex.I * (ω₀ : ℂ) * (t : ℂ))) k =
      ∫ t in (0 : ℝ)..τ, chirpAmplitude α τ t * Complex.exp (-Complex.I * (ω₀ : ℂ) * (t : ℂ)) *
        Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) := by
  rw [timeFourierTransform, intervalIntegral.integral_of_le hτ,
    ← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_indicator measurableSet_Ioc]
  congr 1; ext t
  by_cases ht : t ∈ Set.Ioo 0 τ
  · have h1 : t ∈ Set.Ioi (0 : ℝ) := ht.1
    have h2 : t ∈ Set.Ioc 0 τ := ⟨ht.1, ht.2.le⟩
    simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
  · by_cases h1 : t ∈ Set.Ioi (0 : ℝ) <;> by_cases h2 : t ∈ Set.Ioc 0 τ <;>
      simp [h1, h2, chirpAmplitude, chirpWindow_of_notMem ht]

/-- Outgoing three-dimensional Helmholtz Green kernel `exp(i k ‖x - x'‖) / (4 π ‖x - x'‖)`. -/
def helmholtzGreenKernel (k : ℝ) (x x' : Vec3) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (‖x - x'‖ : ℂ)) / (4 * (Real.pi : ℂ) * (‖x - x'‖ : ℂ))

theorem helmholtzGreenKernel_symm (k : ℝ) (x x' : Vec3) :
    helmholtzGreenKernel k x x' = helmholtzGreenKernel k x' x := by
  simp [helmholtzGreenKernel, norm_sub_rev]

/-- Planar circular-antenna disk integral governing the spatial profile of the incident wave. -/
def antennaDiskIntegral (k z₀ D : ℝ) (x₀ : Vec3) (m : Vec3 → ℝ) (x : Vec3) : ℂ :=
  ∫ ξ in antennaDisk (x₀ 0) (x₀ 1) D,
    (Complex.exp
        (Complex.I * (k : ℂ) * (√((x 0 - ξ 0) ^ 2 + (x 1 - ξ 1) ^ 2 + (x 2 - z₀) ^ 2) : ℂ)) /
      (4 * (Real.pi : ℂ) * (√((x 0 - ξ 0) ^ 2 + (x 1 - ξ 1) ^ 2 + (x 2 - z₀) ^ 2) : ℂ))) *
      (m (planarEmbed z₀ ξ) : ℂ)

/-- `antennaDiskIntegral` equals the surface integral of `helmholtzGreenKernel` against `m`. -/
theorem antennaDiskIntegral_eq_greenKernel (k z₀ D : ℝ) (x₀ : Vec3) (m : Vec3 → ℝ) (x : Vec3) :
    antennaDiskIntegral k z₀ D x₀ m x =
      ∫ ξ in antennaDisk (x₀ 0) (x₀ 1) D,
        helmholtzGreenKernel k x (planarEmbed z₀ ξ) * (m (planarEmbed z₀ ξ) : ℂ) := by
  unfold antennaDiskIntegral; congr 1; ext ξ
  have hnorm : ‖x - planarEmbed z₀ ξ‖ = √((x 0 - ξ 0) ^ 2 + (x 1 - ξ 1) ^ 2 + (x 2 - z₀) ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
  simp [helmholtzGreenKernel, hnorm]

/-- Frequency-domain incident wave field radiated by the circular chirp antenna. -/
def incidentWave (α τ ω₀ k z₀ D : ℝ) (x₀ : Vec3) (m : Vec3 → ℝ) (x : Vec3) : ℂ :=
  (∫ t in (0 : ℝ)..τ, chirpAmplitude α τ t * Complex.exp (-Complex.I * (ω₀ : ℂ) * (t : ℂ)) *
      Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) * antennaDiskIntegral k z₀ D x₀ m x

/-- Volume scattering potential in the three-dimensional Lippmann–Schwinger integral equation. -/
def lippmannSchwingerPotential (Rbar k : ℝ) (ε_r : Vec3 → ℝ) (v : Vec3 → ℂ) (x : Vec3) : ℂ :=
  (k : ℂ) ^ 2 * ∫ x' in targetCube Rbar, helmholtzGreenKernel k x x' * ((ε_r x' - 1 : ℝ) : ℂ) * v x'

/-- Solution predicate for the Lippmann–Schwinger integral equation at wavenumber `k`. -/
def IsLippmannSchwingerSolution (Rbar k : ℝ) (ε_r : Vec3 → ℝ) (v₀ v : Vec3 → ℂ) : Prop :=
  ∀ x, v x = v₀ x + lippmannSchwingerPotential Rbar k ε_r v x

/-- For an admissible dielectric, `lippmannSchwingerPotential` equals the whole-space integral. -/
theorem IsAdmissibleDielectric3D.lippmannSchwingerPotential_eq_univ {Rbar k : ℝ} {ε_r : Vec3 → ℝ}
    (hε : IsAdmissibleDielectric3D Rbar ε_r) (v : Vec3 → ℂ) (x : Vec3) :
    lippmannSchwingerPotential Rbar k ε_r v x =
      (k : ℂ) ^ 2 * ∫ x', helmholtzGreenKernel k x x' * ((ε_r x' - 1 : ℝ) : ℂ) * v x' := by
  unfold lippmannSchwingerPotential; congr 1
  exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x' hx' ↦ by
    simp [hε.2.2 x' hx']

/-- In homogeneous vacuum (`ε_r ≡ 1`), `v = v₀` uniquely solves the Lippmann–Schwinger equation. -/
theorem isLippmannSchwingerSolution_vacuum_iff (Rbar k : ℝ) (v₀ v : Vec3 → ℂ) :
    IsLippmannSchwingerSolution Rbar k (fun _ ↦ 1) v₀ v ↔ v = v₀ := by
  constructor
  · intro hv; ext x; simpa [IsLippmannSchwingerSolution, lippmannSchwingerPotential] using hv x
  · rintro rfl x; simp [lippmannSchwingerPotential]

/-! ### Stationary-Phase Asymptotics of the Antenna Disk Integral (``) -/

private lemma norm_cexp_I_mul_ofReal (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
  rw [show Complex.I * (a : ℂ) * (b : ℂ) = ((a * b : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma norm_leadPref (k s : ℝ) (hk : 0 < k) :
    ‖(Complex.I / (2 * (k : ℂ))) * Complex.exp (Complex.I * (k : ℂ) * (s : ℂ))‖ = 1 / (2 * k) := by
  rw [norm_mul, norm_cexp_I_mul_ofReal, mul_one, norm_div, Complex.norm_I, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hk.le]

private lemma intervalIntegrable_of_measurable_bdd {f : ℝ → ℂ} {b : ℝ} (C : ℝ) (hb : 0 ≤ b)
    (hf : AEStronglyMeasurable f volume) (hC : ∀ r ∈ Set.Icc 0 b, ‖f r‖ ≤ C) :
    IntervalIntegrable f volume 0 b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
  refine (IntegrableOn.of_bound isCompact_Icc.measure_lt_top hf.restrict C ?_).mono_set
    Set.Ioc_subset_Icc_self
  rw [ae_restrict_iff' measurableSet_Icc]; exact Filter.Eventually.of_forall hC

private def partialR (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ F p (0, 1)

private lemma contDiff_partialR {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (partialR F) :=
  (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp (hF.fderiv_right (by simp))

private lemma hasDerivAt_partialR_mul {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (φ a t : ℝ) :
    HasDerivAt (fun s ↦ F (φ, a * s)) (a * partialR F (φ, a * t)) t := by
  have h1 := (hF.differentiable (by simp)).differentiableAt.hasFDerivAt (x := (φ, a * t))
  have h2a : HasDerivAt (fun s : ℝ ↦ a * s) a t := by simpa using (hasDerivAt_id t).const_mul a
  have h2 : HasDerivAt (fun s ↦ (φ, a * s)) (0, a) t :=
    (hasFDerivAt_prodMk_right φ (a * t)).comp_hasDerivAt t h2a
  have hcomp : HasDerivAt (fun s ↦ F (φ, a * s)) ((fderiv ℝ F (φ, a * t)) (0, a)) t :=
    h1.comp_hasDerivAt t h2
  have heq : (fderiv ℝ F (φ, a * t)) (0, a) = a * partialR F (φ, a * t) := by
    rw [show ((0 : ℝ), a) = a • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
      ContinuousLinearMap.map_smul, smul_eq_mul]; rfl
  rwa [heq] at hcomp

private lemma hasDerivAt_partialR {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (φ r : ℝ) :
    HasDerivAt (fun s ↦ F (φ, s)) (partialR F (φ, r)) r := by
  simpa using hasDerivAt_partialR_mul hF φ 1 r

private lemma partialR_zero_of_even {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (heven : ∀ φ r, F (φ, -r) = F (φ, r)) (φ : ℝ) : partialR F (φ, 0) = 0 := by
  have hd1 := hasDerivAt_partialR hF φ 0
  have hd2 : HasDerivAt (fun s ↦ F (φ, s)) (-partialR F (φ, 0)) 0 := by
    simpa [heven φ] using hasDerivAt_partialR_mul hF φ (-1) 0
  linarith [hd1.unique hd2]

private lemma div_sqrt_sq_add_le_one (r h : ℝ) (hr : 0 ≤ r) : |r / √(r ^ 2 + h ^ 2)| ≤ 1 := by
  rw [abs_of_nonneg (div_nonneg hr (Real.sqrt_nonneg _))]
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp
  · have hle : r ≤ √(r ^ 2 + h ^ 2) :=
      (Real.sqrt_sq hr).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg h]))
    exact (div_le_one (lt_of_lt_of_le hrpos hle)).mpr hle

private lemma hasDerivAt_sqrt_sq_add (h r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun s : ℝ ↦ √(s ^ 2 + h ^ 2)) (r / √(r ^ 2 + h ^ 2)) r := by
  have hpos : 0 < r ^ 2 + h ^ 2 := by positivity
  convert (((hasDerivAt_pow 2 r).add_const (h ^ 2)).sqrt hpos.ne') using 1
  simp [Nat.cast_ofNat]; ring

private def phaseAntideriv (k h r : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (√(r ^ 2 + h ^ 2) : ℂ)) / (Complex.I * (k : ℂ))

private def phaseDeriv (k h r : ℝ) : ℂ :=
  ((r / √(r ^ 2 + h ^ 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (√(r ^ 2 + h ^ 2) : ℂ))

private lemma hasDerivAt_phaseAntideriv (k h r : ℝ) (hk : k ≠ 0) (hr : 0 < r) :
    HasDerivAt (phaseAntideriv k h) (phaseDeriv k h r) r := by
  have hinner : HasDerivAt (fun s : ℝ ↦ Complex.I * (k : ℂ) * (√(s ^ 2 + h ^ 2) : ℂ))
      (Complex.I * (k : ℂ) * ((r / √(r ^ 2 + h ^ 2) : ℝ) : ℂ)) r := by
    simpa [mul_assoc] using
      ((hasDerivAt_sqrt_sq_add h r hr).ofReal_comp).const_mul (Complex.I * (k : ℂ))
  have hik : Complex.I * (k : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hk)
  have hdiv : HasDerivAt (phaseAntideriv k h)
      (Complex.exp (Complex.I * (k : ℂ) * (√(r ^ 2 + h ^ 2) : ℂ)) *
        (Complex.I * (k : ℂ) * ((r / √(r ^ 2 + h ^ 2) : ℝ) : ℂ)) / (Complex.I * (k : ℂ))) r :=
    hinner.cexp.div_const (Complex.I * (k : ℂ))
  have heq : Complex.exp (Complex.I * (k : ℂ) * (√(r ^ 2 + h ^ 2) : ℂ)) *
      (Complex.I * (k : ℂ) * ((r / √(r ^ 2 + h ^ 2) : ℝ) : ℂ)) / (Complex.I * (k : ℂ)) =
      phaseDeriv k h r := by
    unfold phaseDeriv
    rw [mul_comm (Complex.exp _), mul_assoc, mul_div_cancel_left₀ _ hik, mul_comm]
  rwa [heq] at hdiv

private lemma norm_phaseAntideriv (k h r : ℝ) (hk : 0 < k) : ‖phaseAntideriv k h r‖ = 1 / k := by
  unfold phaseAntideriv
  rw [norm_div, norm_cexp_I_mul_ofReal, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg hk.le]

private lemma measurable_phaseDeriv (k h : ℝ) : Measurable (phaseDeriv k h) := by
  unfold phaseDeriv
  refine (Complex.continuous_ofReal.measurable.comp
    (measurable_id.div ((measurable_id.pow_const 2).add_const _).sqrt)).mul ?_
  exact Complex.continuous_exp.measurable.comp (measurable_const.mul
    (Complex.continuous_ofReal.measurable.comp ((measurable_id.pow_const 2).add_const _).sqrt))

private lemma norm_phaseDeriv_le_one (k h r : ℝ) (hr : 0 ≤ r) : ‖phaseDeriv k h r‖ ≤ 1 := by
  unfold phaseDeriv
  rw [norm_mul, norm_cexp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact div_sqrt_sq_add_le_one r h hr

private lemma intervalIntegrable_phaseDeriv (k h R₀ : ℝ) (hR₀ : 0 ≤ R₀) :
    IntervalIntegrable (phaseDeriv k h) volume 0 R₀ :=
  intervalIntegrable_of_measurable_bdd 1 hR₀ (measurable_phaseDeriv k h).aestronglyMeasurable
    fun r hr ↦ norm_phaseDeriv_le_one k h r hr.1

private def polarCurve (z₀ : ℝ) (x : Vec3) (p : ℝ × ℝ) : Vec3 :=
  WithLp.toLp 2 ![x 0 + p.2 * Real.cos p.1, x 1 + p.2 * Real.sin p.1, z₀]

private lemma contDiff_polarCurve (z₀ : ℝ) (x : Vec3) : ContDiff ℝ ∞ (polarCurve z₀ x) := by
  change ContDiff ℝ ∞ ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm ∘
    fun p : ℝ × ℝ ↦ ![x 0 + p.2 * Real.cos p.1, x 1 + p.2 * Real.sin p.1, z₀])
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp ?_
  rw [contDiff_pi]; intro i; fin_cases i <;> dsimp <;> fun_prop

private lemma polarCurve_vanish {η D z₀ : ℝ} {x₀ : Vec3} {m : Vec3 → ℝ}
    (hm : IsAntennaCutoff3D η D x₀ m) (hz₀ : x₀ 2 = z₀) (x : Vec3) {r φ : ℝ}
    (hr : ‖(WithLp.toLp 2 ![x 0 - x₀ 0, x 1 - x₀ 1] : Vec2)‖ + D / 2 ≤ |r|) :
    m (polarCurve z₀ x (φ, r)) = 0 := by
  apply hm.2.2.2.2.1
  set v₀ : Vec2 := WithLp.toLp 2 ![x 0 - x₀ 0, x 1 - x₀ 1]
  set uφ : Vec2 := WithLp.toLp 2 ![Real.cos φ, Real.sin φ]
  have h1 : ‖polarCurve z₀ x (φ, r) - x₀‖ = ‖v₀ + r • uφ‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    rw [Fin.sum_univ_three, Fin.sum_univ_two]
    simp [polarCurve, v₀, uφ, hz₀, Real.norm_eq_abs, sq_abs]; ring
  have hunit : ‖uφ‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [uφ, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
  have htri := norm_sub_norm_le (r • uφ) (-v₀)
  rw [sub_neg_eq_add, add_comm, norm_neg, norm_smul, Real.norm_eq_abs, hunit, mul_one] at htri
  rw [h1]; linarith

private lemma antennaDiskIntegral_eq_symmetrized {η D z₀ k R₀ : ℝ} {x₀ : Vec3} {m : Vec3 → ℝ}
    (hm : IsAntennaCutoff3D η D x₀ m) (hz₀ : x₀ 2 = z₀) (x : Vec3)
    (hR₀_ge : ‖(WithLp.toLp 2 ![x 0 - x₀ 0, x 1 - x₀ 1] : Vec2)‖ + D / 2 + 1 ≤ R₀) :
    antennaDiskIntegral k z₀ D x₀ m x =
      ∫ φ in (0 : ℝ)..Real.pi,
        (1 / (4 * (Real.pi : ℂ))) * ∫ r in (0 : ℝ)..R₀,
          ((m (polarCurve z₀ x (φ, r)) + m (polarCurve z₀ x (φ, -r)) : ℝ) : ℂ) *
            phaseDeriv k |x 2 - z₀| r := by
  have hD : 0 < D := by linarith [hm.1, hm.2.1]
  have hR₀_pos : 0 < R₀ := by
    linarith [norm_nonneg (WithLp.toLp 2 ![x 0 - x₀ 0, x 1 - x₀ 1] : Vec2)]
  set h : ℝ := |x 2 - z₀|
  let F_prod : ℝ × ℝ → ℂ := fun q ↦
    (Complex.exp (Complex.I * (k : ℂ) * (√(q.1 ^ 2 + q.2 ^ 2 + h ^ 2) : ℂ)) /
      (4 * (Real.pi : ℂ) * (√(q.1 ^ 2 + q.2 ^ 2 + h ^ 2) : ℂ))) *
      (m (WithLp.toLp 2 ![x 0 + q.1, x 1 + q.2, z₀]) : ℂ)
  have hstep1 : antennaDiskIntegral k z₀ D x₀ m x = ∫ q : ℝ × ℝ, F_prod q := by
    rw [antennaDiskIntegral, MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      fun ξ hξ ↦ by rw [hm.planarEmbed_eq_zero_of_notMem hz₀ hξ, Complex.ofReal_zero, mul_zero]]
    let e₂ : (ℝ × ℝ) ≃ᵐ Vec2 :=
      MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
    have hmp : MeasurePreserving e₂ :=
      ((volume_preserving_finTwoArrow ℝ).symm).trans (PiLp.volume_preserving_toLp (Fin 2))
    let eshift := MeasurableEquiv.addLeft (x 0, x 1)
    have hmpshift : MeasurePreserving eshift := measurePreserving_add_left volume (x 0, x 1)
    rw [← hmp.integral_comp e₂.measurableEmbedding,
      ← hmpshift.integral_comp eshift.measurableEmbedding]
    congr 1; ext ⟨u, v⟩
    have hsq : (x 0 - (x 0 + u)) ^ 2 + (x 1 - (x 1 + v)) ^ 2 + (x 2 - z₀) ^ 2 =
        u ^ 2 + v ^ 2 + h ^ 2 := by rw [sq_abs]; ring
    have he₂0 : (e₂ (eshift (u, v))) 0 = x 0 + u := rfl
    have he₂1 : (e₂ (eshift (u, v))) 1 = x 1 + v := rfl
    dsimp [F_prod, planarEmbed]; rw [he₂0, he₂1, hsq]
  rw [hstep1, ← integral_comp_polarCoord_symm]
  let K : ℝ × ℝ → ℂ := fun p ↦
    (1 / (4 * (Real.pi : ℂ))) * phaseDeriv k h p.1 * (m (polarCurve z₀ x (p.2, p.1)) : ℂ)
  have hpolar_eq : (∫ p in polarCoord.target, p.1 • F_prod (polarCoord.symm p)) =
      ∫ p in Set.Ioo 0 R₀ ×ˢ Set.Ioo (-Real.pi) Real.pi, K p := by
    have hcongr : (∫ p in polarCoord.target, p.1 • F_prod (polarCoord.symm p)) =
        ∫ p in polarCoord.target, K p := by
      refine MeasureTheory.setIntegral_congr_fun polarCoord.open_target.measurableSet
        fun ⟨r, φ⟩ ⟨_, _⟩ ↦ ?_
      have hr2 : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 + h ^ 2 = r ^ 2 + h ^ 2 := by
        linear_combination r ^ 2 * Real.cos_sq_add_sin_sq φ
      have hp1 : (polarCoord.symm (r, φ)).1 = r * Real.cos φ := rfl
      have hp2 : (polarCoord.symm (r, φ)).2 = r * Real.sin φ := rfl
      rw [Complex.real_smul]; dsimp [F_prod, K, polarCurve, phaseDeriv]
      rw [hp1, hp2, hr2]; push_cast; ring
    rw [hcongr]
    refine MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      polarCoord.open_target.measurableSet.nullMeasurableSet
      (fun ⟨_, _⟩ ⟨hr, hφ⟩ ↦ ⟨hr.1, hφ⟩) ?_
    refine Filter.Eventually.of_forall fun ⟨r, φ⟩ ⟨⟨hr, hφ⟩, hnot⟩ ↦ ?_
    have hrge : R₀ ≤ r := by by_contra hlt; exact hnot ⟨⟨hr, lt_of_not_ge hlt⟩, hφ⟩
    have hm0 := polarCurve_vanish hm hz₀ x (φ := φ) (r := r) (by rw [abs_of_pos hr]; linarith)
    dsimp [K]; rw [hm0, Complex.ofReal_zero, mul_zero]
  rw [hpolar_eq]
  have hm_cont : Continuous fun p : ℝ × ℝ ↦ m (polarCurve z₀ x (p.2, p.1)) :=
    hm.2.2.1.continuous.comp ((contDiff_polarCurve z₀ x).continuous.comp
      (continuous_snd.prodMk continuous_fst))
  have hK_meas : Measurable K :=
    ((measurable_const.mul (measurable_phaseDeriv k h)).comp measurable_fst).mul
      (Complex.continuous_ofReal.measurable.comp hm_cont.measurable)
  have hK_bdd : ∀ p : ℝ × ℝ, 0 ≤ p.1 → ‖K p‖ ≤ (4 * Real.pi)⁻¹ := by
    intro ⟨r, φ⟩ hr; dsimp [K]
    rw [norm_mul, norm_mul, one_div, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real, Real.norm_eq_abs]
    have hm1 : |m (polarCurve z₀ x (φ, r))| ≤ 1 := abs_le.mpr
      ⟨by linarith [(hm.2.2.2.2.2 (polarCurve z₀ x (φ, r))).1],
        (hm.2.2.2.2.2 (polarCurve z₀ x (φ, r))).2⟩
    calc (4 * Real.pi)⁻¹ * ‖phaseDeriv k h r‖ * |m (polarCurve z₀ x (φ, r))|
        ≤ (4 * Real.pi)⁻¹ * 1 * 1 := by
          gcongr; exact norm_phaseDeriv_le_one k h r hr
      _ = (4 * Real.pi)⁻¹ := by ring
  have hK_int_box : IntegrableOn K (Set.Icc 0 R₀ ×ˢ Set.Icc (-Real.pi) Real.pi) := by
    refine IntegrableOn.of_bound (isCompact_Icc.prod isCompact_Icc).measure_lt_top
      hK_meas.aestronglyMeasurable.restrict (4 * Real.pi)⁻¹ ?_
    rw [ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)]
    exact Filter.Eventually.of_forall fun p hp ↦ hK_bdd p hp.1.1
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ (by
    rw [← Measure.volume_eq_prod]
    exact hK_int_box.mono_set (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self))]
  simp_rw [show ∀ r : ℝ, (∫ φ in Set.Ioo (-Real.pi) Real.pi, K (r, φ)) =
      ∫ φ in (-Real.pi)..Real.pi, K (r, φ) from fun r ↦ by
    rw [intervalIntegral.integral_of_le hpi_le, MeasureTheory.integral_Ioc_eq_integral_Ioo]]
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR₀_pos.le]
  have hswap : IntegrableOn (Function.uncurry fun r φ ↦ K (r, φ))
      (Set.uIoc 0 R₀ ×ˢ Set.uIoc (-Real.pi) Real.pi) := by
    refine hK_int_box.mono_set (Set.prod_mono ?_ ?_)
    · rw [Set.uIoc_of_le hR₀_pos.le]; exact Set.Ioc_subset_Icc_self
    · rw [Set.uIoc_of_le hpi_le]; exact Set.Ioc_subset_Icc_self
  rw [intervalIntegral_intervalIntegral_swap hswap]
  let J : ℝ → ℂ := fun φ ↦ ∫ r in (0 : ℝ)..R₀, K (r, φ)
  have hJ_int : ∀ a b : ℝ, IntervalIntegrable J volume a b := fun a b ↦ by
    refine intervalIntegrable_iff.mpr ((IntegrableOn.of_bound isCompact_uIcc.measure_lt_top ?_
      (R₀ * (4 * Real.pi)⁻¹) ?_).mono_set Set.uIoc_subset_uIcc)
    · simpa [J, intervalIntegral.integral_of_le hR₀_pos.le] using
        ((hK_meas.comp measurable_swap).aestronglyMeasurable.integral_prod_right').restrict
    · refine Filter.Eventually.of_forall fun φ ↦ ?_
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := R₀)
        (C := (4 * Real.pi)⁻¹) (f := fun r ↦ K (r, φ)) fun r hr ↦ by
          rw [Set.uIoc_of_le hR₀_pos.le] at hr; exact hK_bdd (r, φ) hr.1.le
      simpa [abs_of_nonneg hR₀_pos.le, mul_comm] using hb
  change ∫ φ in (-Real.pi)..Real.pi, J φ = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hJ_int (-Real.pi) 0) (hJ_int 0 Real.pi)]
  have hshift_pi : (∫ φ in (-Real.pi)..0, J φ) = ∫ φ in (0 : ℝ)..Real.pi, J (φ - Real.pi) := by
    simp [intervalIntegral.integral_comp_sub_right]
  have hJ_sub_int : IntervalIntegrable (fun φ ↦ J (φ - Real.pi)) volume 0 Real.pi := by
    simpa using (hJ_int (-Real.pi) 0).comp_sub_right Real.pi
  rw [hshift_pi, ← intervalIntegral.integral_add hJ_sub_int (hJ_int 0 Real.pi)]
  refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  have hK_int_r : ∀ θ : ℝ, IntervalIntegrable (fun r ↦ K (r, θ)) volume 0 R₀ := fun θ ↦
    intervalIntegrable_of_measurable_bdd (4 * Real.pi)⁻¹ hR₀_pos.le
      (hK_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      fun r hr ↦ hK_bdd (r, θ) hr.1
  dsimp [J]; rw [← intervalIntegral.integral_add (hK_int_r (φ - Real.pi)) (hK_int_r φ),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  have hγ_sub : polarCurve z₀ x (φ - Real.pi, r) = polarCurve z₀ x (φ, -r) := by
    ext i; fin_cases i <;> simp [polarCurve, Real.cos_sub_pi, Real.sin_sub_pi]
  dsimp [K]; rw [hγ_sub]; push_cast; ring

/-- First radial integration by parts extracting the boundary term at `r = 0` and rewriting
the remainder via `r * ψ(φ, r) = ∂_r G(φ, r)`. -/
private lemma radial_first_ibp {G ψ : ℝ × ℝ → ℝ} {R₀ h m₀ k : ℝ}
    (hG : ContDiff ℝ ∞ G) (hR₀ : 0 < R₀) (hh : 0 ≤ h) (hk : 0 < k)
    (hGR₀ : ∀ φ, G (φ, R₀) = 0) (hG0 : ∀ φ, G (φ, 0) = 2 * m₀)
    (hmul_ψ : ∀ φ r, r * ψ (φ, r) = partialR G (φ, r)) (φ : ℝ) :
    (1 / (4 * (Real.pi : ℂ))) * (∫ r in (0 : ℝ)..R₀, (G (φ, r) : ℂ) * phaseDeriv k h r) =
      (Complex.I / (2 * (k : ℂ) * (Real.pi : ℂ))) *
        Complex.exp (Complex.I * (k : ℂ) * (h : ℂ)) * (m₀ : ℂ) +
      (-(1 / (4 * (Real.pi : ℂ))) * (1 / (Complex.I * (k : ℂ))) *
        ∫ r in (0 : ℝ)..R₀, ((√(r ^ 2 + h ^ 2) * ψ (φ, r) : ℝ) : ℂ) * phaseDeriv k h r) := by
  have hv_cont : Continuous (phaseAntideriv k h) := by unfold phaseAntideriv; fun_prop
  have hG₁_smooth : ContDiff ℝ ∞ (partialR G) := contDiff_partialR hG
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := 0) (b := R₀)
    (u := fun r ↦ (G (φ, r) : ℂ)) (u' := fun r ↦ (partialR G (φ, r) : ℂ))
    (v := phaseAntideriv k h) (v' := phaseDeriv k h)
    ((Complex.continuous_ofReal.comp
      (hG.continuous.comp (continuous_const.prodMk continuous_id))).continuousOn)
    hv_cont.continuousOn (fun r _ ↦ (hasDerivAt_partialR hG φ r).ofReal_comp)
    (fun r hr ↦ by
      rw [min_eq_left hR₀.le, max_eq_right hR₀.le] at hr
      exact hasDerivAt_phaseAntideriv k h r hk.ne' hr.1)
    ((Complex.continuous_ofReal.comp
      (hG₁_smooth.continuous.comp (continuous_const.prodMk continuous_id))).intervalIntegrable 0 R₀)
    (intervalIntegrable_phaseDeriv k h R₀ hR₀.le)
  rw [hibp1, hGR₀ φ, Complex.ofReal_zero, zero_mul, zero_sub]
  have hv0 : phaseAntideriv k h 0 =
      Complex.exp (Complex.I * (k : ℂ) * (h : ℂ)) / (Complex.I * (k : ℂ)) := by
    unfold phaseAntideriv; rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq hh]
  have hrem_eq : (∫ r in (0 : ℝ)..R₀, (partialR G (φ, r) : ℂ) * phaseAntideriv k h r) =
      (1 / (Complex.I * (k : ℂ))) * ∫ r in (0 : ℝ)..R₀,
        ((√(r ^ 2 + h ^ 2) * ψ (φ, r) : ℝ) : ℂ) * phaseDeriv k h r := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_congr_ae]
    refine Filter.Eventually.of_forall fun r hr ↦ ?_
    rw [Set.uIoc_of_le hR₀.le] at hr
    have hpos : 0 < √(r ^ 2 + h ^ 2) :=
      Real.sqrt_pos.mpr (by linarith [sq_pos_of_pos hr.1, sq_nonneg h])
    have hφr : (r / √(r ^ 2 + h ^ 2)) * (√(r ^ 2 + h ^ 2) * ψ (φ, r)) = partialR G (φ, r) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hpos.ne', hmul_ψ φ r]
    unfold phaseAntideriv phaseDeriv; rw [← hφr]; push_cast; ring
  rw [hG0 φ, hv0, hrem_eq]
  have hik : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  push_cast; field_simp [hik, hpi_ne, Complex.I_ne_zero]; rw [Complex.I_sq]; ring

/-- Radial double integration by parts for a smooth `r`-even cutoff profile `G(φ, r)` vanishing at
`r = R₀`. -/
private lemma radial_double_ibp_bound {G : ℝ × ℝ → ℝ} {R₀ h m₀ : ℝ}
    (hG : ContDiff ℝ ∞ G) (heven : ∀ φ r, G (φ, -r) = G (φ, r))
    (hR₀ : 0 < R₀) (hh : 0 ≤ h) (hGR₀ : ∀ φ, G (φ, R₀) = 0) (hG0 : ∀ φ, G (φ, 0) = 2 * m₀) :
    ∃ C ≥ (0 : ℝ), ∀ k : ℝ, 0 < k →
      ‖(∫ φ in (0 : ℝ)..Real.pi,
          (1 / (4 * (Real.pi : ℂ))) * ∫ r in (0 : ℝ)..R₀, (G (φ, r) : ℂ) * phaseDeriv k h r) -
        (Complex.I / (2 * (k : ℂ))) * Complex.exp (Complex.I * (k : ℂ) * (h : ℂ)) * (m₀ : ℂ)‖ ≤
        C / k ^ 2 := by
  have hG₁_smooth : ContDiff ℝ ∞ (partialR G) := contDiff_partialR hG
  have hG₂_smooth : ContDiff ℝ ∞ (partialR (partialR G)) := contDiff_partialR hG₁_smooth
  have hG₁_zero : ∀ φ, partialR G (φ, 0) = 0 := partialR_zero_of_even hG heven
  let ψ : ℝ × ℝ → ℝ := fun p ↦ ∫ t in (0 : ℝ)..1, partialR (partialR G) (p.1, p.2 * t)
  have hψ_smooth : ContDiff ℝ ∞ ψ :=
    (hG₂_smooth.comp ((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).mul contDiff_snd))).parametric_intervalIntegral
  have hψ₁_smooth : ContDiff ℝ ∞ (partialR ψ) := contDiff_partialR hψ_smooth
  have hmul_ψ : ∀ φ r, r * ψ (φ, r) = partialR G (φ, r) := fun φ r ↦ by
    dsimp [ψ]; rw [← intervalIntegral.integral_const_mul]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ partialR G (φ, r * t))
      (f' := fun t : ℝ ↦ r * partialR (partialR G) (φ, r * t)) (a := 0) (b := 1)
      (fun t _ ↦ hasDerivAt_partialR_mul hG₁_smooth φ r t)
      (((hG₂_smooth.continuous.comp
        (continuous_const.prodMk (continuous_const.mul continuous_id))).const_mul r
        ).intervalIntegrable 0 1)
    rw [hftc, mul_one, mul_zero, hG₁_zero φ, sub_zero]
  let Φ : ℝ × ℝ → ℝ := fun p ↦ √(p.2 ^ 2 + h ^ 2) * ψ p
  have hΦ_cont : Continuous Φ :=
    (((continuous_snd.pow 2).add continuous_const).sqrt).mul hψ_smooth.continuous
  obtain ⟨B₀, hB₀_raw⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Set.Icc 0 Real.pi ×ˢ Set.Icc 0 R₀) hψ_smooth.continuous.continuousOn
  obtain ⟨B₁, hB₁_raw⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Set.Icc 0 Real.pi ×ˢ Set.Icc 0 R₀) hψ₁_smooth.continuous.continuousOn
  set M : ℝ := max 0 B₀ + √(R₀ ^ 2 + h ^ 2) * max 0 B₁
  set C : ℝ := (2 * (√(R₀ ^ 2 + h ^ 2) * max 0 B₀) + R₀ * M) / 4
  refine ⟨C, by positivity, fun k hk ↦ ?_⟩
  let lead : ℂ := (Complex.I / (2 * (k : ℂ) * (Real.pi : ℂ))) *
    Complex.exp (Complex.I * (k : ℂ) * (h : ℂ)) * (m₀ : ℂ)
  let rem : ℝ → ℂ := fun φ ↦ -(1 / (4 * (Real.pi : ℂ))) * (1 / (Complex.I * (k : ℂ))) *
    (∫ r in (0 : ℝ)..R₀, (Φ (φ, r) : ℂ) * phaseDeriv k h r)
  have hv_cont : Continuous (phaseAntideriv k h) := by unfold phaseAntideriv; fun_prop
  have hrem_bound : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, ‖rem φ‖ ≤ (C / Real.pi) / k ^ 2 := by
    intro φ hφ
    let u' : ℝ → ℂ := fun r ↦
      (((r / √(r ^ 2 + h ^ 2)) * ψ (φ, r) + √(r ^ 2 + h ^ 2) * partialR ψ (φ, r) : ℝ) : ℂ)
    have hu'_bdd : ∀ r ∈ Set.Icc (0 : ℝ) R₀, ‖u' r‖ ≤ M := fun r hr ↦ by
      dsimp [u']; rw [Complex.norm_real, Real.norm_eq_abs]
      have hb0 : |ψ (φ, r)| ≤ max 0 B₀ :=
        (Real.norm_eq_abs _ ▸ hB₀_raw (φ, r) ⟨hφ, hr⟩).trans (le_max_right 0 B₀)
      have hb1 : |partialR ψ (φ, r)| ≤ max 0 B₁ :=
        (Real.norm_eq_abs _ ▸ hB₁_raw (φ, r) ⟨hφ, hr⟩).trans (le_max_right 0 B₁)
      have hsq_le : √(r ^ 2 + h ^ 2) ≤ √(R₀ ^ 2 + h ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [hr.1, hr.2])
      calc |(r / √(r ^ 2 + h ^ 2)) * ψ (φ, r) + √(r ^ 2 + h ^ 2) * partialR ψ (φ, r)|
          ≤ |r / √(r ^ 2 + h ^ 2)| * |ψ (φ, r)| + √(r ^ 2 + h ^ 2) * |partialR ψ (φ, r)| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        _ ≤ 1 * max 0 B₀ + √(R₀ ^ 2 + h ^ 2) * max 0 B₁ := by
            gcongr; exact div_sqrt_sq_add_le_one r h hr.1
        _ = M := by ring
    have hm_u' : Measurable u' := Complex.continuous_ofReal.measurable.comp
      (((measurable_id.div ((measurable_id.pow_const 2).add_const _).sqrt).mul
        (hψ_smooth.continuous.comp (continuous_const.prodMk continuous_id)).measurable).add
        (((measurable_id.pow_const 2).add_const _).sqrt.mul
          (hψ₁_smooth.continuous.comp (continuous_const.prodMk continuous_id)).measurable))
    have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := 0) (b := R₀)
      (u := fun r ↦ (Φ (φ, r) : ℂ)) (u' := u') (v := phaseAntideriv k h) (v' := phaseDeriv k h)
      ((Complex.continuous_ofReal.comp
        (hΦ_cont.comp (continuous_const.prodMk continuous_id))).continuousOn)
      hv_cont.continuousOn
      (fun r hr ↦ by
        rw [min_eq_left hR₀.le, max_eq_right hR₀.le] at hr
        exact ((hasDerivAt_sqrt_sq_add h r hr.1).mul
          (hasDerivAt_partialR hψ_smooth φ r)).ofReal_comp)
      (fun r hr ↦ by
        rw [min_eq_left hR₀.le, max_eq_right hR₀.le] at hr
        exact hasDerivAt_phaseAntideriv k h r hk.ne' hr.1)
      (intervalIntegrable_of_measurable_bdd M hR₀.le hm_u'.aestronglyMeasurable hu'_bdd)
      (intervalIntegrable_phaseDeriv k h R₀ hR₀.le)
    have hΦ_bdd : ∀ r ∈ Set.Icc (0 : ℝ) R₀, ‖(Φ (φ, r) : ℂ)‖ ≤ √(R₀ ^ 2 + h ^ 2) * max 0 B₀ := by
      intro r hr; dsimp [Φ]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul (Real.sqrt_le_sqrt (by nlinarith [hr.1, hr.2]))
        ((Real.norm_eq_abs _ ▸ hB₀_raw (φ, r) ⟨hφ, hr⟩).trans (le_max_right 0 B₀))
        (abs_nonneg _) (Real.sqrt_nonneg _)
    have hint_bdd : ‖∫ r in (0 : ℝ)..R₀, u' r * phaseAntideriv k h r‖ ≤ R₀ * (M * (1 / k)) := by
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := R₀)
        (C := M * (1 / k)) (f := fun r ↦ u' r * phaseAntideriv k h r) fun r hr ↦ by
          rw [Set.uIoc_of_le hR₀.le] at hr; rw [norm_mul, norm_phaseAntideriv k h r hk]
          exact mul_le_mul_of_nonneg_right (hu'_bdd r ⟨hr.1.le, hr.2⟩) (by positivity)
      simpa [abs_of_nonneg hR₀.le, mul_comm] using hb
    have htot : ‖∫ r in (0 : ℝ)..R₀, (Φ (φ, r) : ℂ) * phaseDeriv k h r‖ ≤ (4 * C) / k := by
      rw [hibp2]
      calc ‖(Φ (φ, R₀) : ℂ) * phaseAntideriv k h R₀ - (Φ (φ, 0) : ℂ) * phaseAntideriv k h 0 -
              ∫ r in (0 : ℝ)..R₀, u' r * phaseAntideriv k h r‖
          ≤ ‖(Φ (φ, R₀) : ℂ) * phaseAntideriv k h R₀‖ + ‖(Φ (φ, 0) : ℂ) * phaseAntideriv k h 0‖ +
              ‖∫ r in (0 : ℝ)..R₀, u' r * phaseAntideriv k h r‖ :=
            (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
        _ ≤ (√(R₀ ^ 2 + h ^ 2) * max 0 B₀) * (1 / k) +
              (√(R₀ ^ 2 + h ^ 2) * max 0 B₀) * (1 / k) + R₀ * (M * (1 / k)) := by
            rw [norm_mul, norm_mul, norm_phaseAntideriv k h R₀ hk, norm_phaseAntideriv k h 0 hk]
            gcongr
            · exact hΦ_bdd R₀ ⟨hR₀.le, le_rfl⟩
            · exact hΦ_bdd 0 ⟨le_rfl, hR₀.le⟩
        _ = (4 * C) / k := by ring
    have hpre : ‖-(1 / (4 * (Real.pi : ℂ))) * (1 / (Complex.I * (k : ℂ)))‖ =
        (4 * Real.pi)⁻¹ * k⁻¹ := by simp [abs_of_pos Real.pi_pos, abs_of_pos hk]
    dsimp [rem]; rw [norm_mul, hpre]
    calc (4 * Real.pi)⁻¹ * k⁻¹ * ‖∫ r in (0 : ℝ)..R₀, (Φ (φ, r) : ℂ) * phaseDeriv k h r‖
        ≤ (4 * Real.pi)⁻¹ * k⁻¹ * ((4 * C) / k) := by gcongr
      _ = (C / Real.pi) / k ^ 2 := by field_simp [Real.pi_pos.ne', hk.ne']
  have hm_prod : Measurable fun q : ℝ × ℝ ↦ (Φ q : ℂ) * phaseDeriv k h q.2 :=
    (Complex.continuous_ofReal.measurable.comp hΦ_cont.measurable).mul
      ((measurable_phaseDeriv k h).comp measurable_snd)
  have hm_int : AEStronglyMeasurable
      (fun φ ↦ ∫ r in (0 : ℝ)..R₀, (Φ (φ, r) : ℂ) * phaseDeriv k h r) volume := by
    simpa [intervalIntegral.integral_of_le hR₀.le] using
      hm_prod.aestronglyMeasurable.integral_prod_right'
  have hrem_int : IntervalIntegrable rem volume 0 Real.pi :=
    intervalIntegrable_of_measurable_bdd ((C / Real.pi) / k ^ 2) Real.pi_pos.le
      (hm_int.const_mul _) hrem_bound
  have hcongr_phi : (∫ φ in (0 : ℝ)..Real.pi,
      (1 / (4 * (Real.pi : ℂ))) * ∫ r in (0 : ℝ)..R₀, (G (φ, r) : ℂ) * phaseDeriv k h r) =
      (∫ _ in (0 : ℝ)..Real.pi, lead) + ∫ φ in (0 : ℝ)..Real.pi, rem φ := by
    rw [← intervalIntegral.integral_add intervalIntegrable_const hrem_int]
    exact intervalIntegral.integral_congr fun φ _ ↦
      radial_first_ibp hG hR₀ hh hk hGR₀ hG0 hmul_ψ φ
  have hlead_int : (∫ _ in (0 : ℝ)..Real.pi, lead) =
      (Complex.I / (2 * (k : ℂ))) * Complex.exp (Complex.I * (k : ℂ) * (h : ℂ)) * (m₀ : ℂ) := by
    rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul]; dsimp [lead]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    field_simp [hpi_ne, hk_ne]
  rw [hcongr_phi, hlead_int, add_sub_cancel_left]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := Real.pi)
    (C := (C / Real.pi) / k ^ 2) (f := rem) fun φ hφ ↦ by
      rw [Set.uIoc_of_le Real.pi_pos.le] at hφ; exact hrem_bound φ ⟨hφ.1.le, hφ.2⟩
  rw [sub_zero, abs_of_pos Real.pi_pos] at hb
  exact hb.trans_eq (by field_simp [Real.pi_pos.ne', hk.ne'])

/-- Sharp uniform stationary-phase expansion of `antennaDiskIntegral` for all `x ∈ ℝ³`:
leading `(i / (2 k)) exp(i k |x 2 - z₀|) m(x 0, x 1, z₀)` term plus `O(1 / k²)` remainder. -/
theorem antennaDiskIntegral_asymptotic {η D z₀ : ℝ} {x₀ : Vec3} {m : Vec3 → ℝ}
    (hm : IsAntennaCutoff3D η D x₀ m) (hz₀ : x₀ 2 = z₀) (x : Vec3) :
    ∃ C ≥ (0 : ℝ), ∀ k : ℝ, 0 < k →
      ‖antennaDiskIntegral k z₀ D x₀ m x -
        (Complex.I / (2 * (k : ℂ))) * Complex.exp (Complex.I * (k : ℂ) * ((|x 2 - z₀| : ℝ) : ℂ)) *
          (m (planarEmbed z₀ (WithLp.toLp 2 ![x 0, x 1])) : ℂ)‖ ≤ C / k ^ 2 := by
  set d₀ : ℝ := ‖(WithLp.toLp 2 ![x 0 - x₀ 0, x 1 - x₀ 1] : Vec2)‖
  set R₀ : ℝ := d₀ + D / 2 + 1 with hR₀_def
  have hd₀ : 0 ≤ d₀ := norm_nonneg _
  have hD : 0 < D := by linarith [hm.1, hm.2.1]
  have hR₀_pos : 0 < R₀ := by linarith [hR₀_def]
  let G : ℝ × ℝ → ℝ := fun p ↦ m (polarCurve z₀ x p) + m (polarCurve z₀ x (p.1, -p.2))
  have hG_smooth : ContDiff ℝ ∞ G :=
    (hm.2.2.1.comp (contDiff_polarCurve z₀ x)).add
      (hm.2.2.1.comp ((contDiff_polarCurve z₀ x).comp (contDiff_fst.prodMk contDiff_snd.neg)))
  have hG_even : ∀ φ r, G (φ, -r) = G (φ, r) := fun φ r ↦ by dsimp [G]; rw [neg_neg, add_comm]
  have hG_R₀ : ∀ φ, G (φ, R₀) = 0 := fun φ ↦ by
    have hle : d₀ + D / 2 ≤ R₀ := by linarith [hR₀_def]
    dsimp [G]
    rw [polarCurve_vanish hm hz₀ x (by rwa [abs_of_pos hR₀_pos]),
      polarCurve_vanish hm hz₀ x (by rwa [abs_neg, abs_of_pos hR₀_pos]), add_zero]
  have hG_0 : ∀ φ, G (φ, 0) = 2 * m (planarEmbed z₀ (WithLp.toLp 2 ![x 0, x 1])) := fun φ ↦ by
    have h0 : polarCurve z₀ x (φ, 0) = planarEmbed z₀ (WithLp.toLp 2 ![x 0, x 1]) := by
      ext i; fin_cases i <;> simp [polarCurve, planarEmbed]
    dsimp [G]; rw [neg_zero, h0]; ring
  obtain ⟨C, hC0, hC⟩ := radial_double_ibp_bound hG_smooth hG_even hR₀_pos
    (abs_nonneg (x 2 - z₀)) hG_R₀ hG_0
  exact ⟨C, hC0, fun k hk ↦ antennaDiskIntegral_eq_symmetrized hm hz₀ x le_rfl ▸ hC k hk⟩

/-- Leading oscillatory asymptotic formula for `antennaDiskIntegral` with planar projection
evaluation `m (planarEmbed z₀ ![x 0, x 1])` and `O(1 / k)` relative remainder. -/
theorem lem1_antennaDiskIntegral_inside {η D z₀ : ℝ} {x₀ : Vec3} {m : Vec3 → ℝ}
    (hm : IsAntennaCutoff3D η D x₀ m) (hz₀ : x₀ 2 = z₀) (x : Vec3) :
    ∃ C ≥ (0 : ℝ), ∀ k : ℝ, 0 < k → ∃ rem : ℂ,
      ‖rem‖ ≤ C / k ∧
        antennaDiskIntegral k z₀ D x₀ m x =
          (Complex.I / (2 * (k : ℂ))) *
            Complex.exp (Complex.I * (k : ℂ) * ((|x 2 - z₀| : ℝ) : ℂ)) *
            ((m (planarEmbed z₀ (WithLp.toLp 2 ![x 0, x 1])) : ℂ) + rem) := by
  obtain ⟨C₀, hC₀, hC⟩ := antennaDiskIntegral_asymptotic hm hz₀ x
  refine ⟨2 * C₀, by positivity, fun k hk ↦ ?_⟩
  let pref : ℂ := (Complex.I / (2 * (k : ℂ))) *
    Complex.exp (Complex.I * (k : ℂ) * ((|x 2 - z₀| : ℝ) : ℂ))
  have hpref_norm : ‖pref‖ = 1 / (2 * k) := norm_leadPref k |x 2 - z₀| hk
  have hpref_ne : pref ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hpref_norm; linarith [one_div_pos.mpr (by positivity : 0 < 2 * k)]
  let diff : ℂ := antennaDiskIntegral k z₀ D x₀ m x -
    pref * (m (planarEmbed z₀ (WithLp.toLp 2 ![x 0, x 1])) : ℂ)
  refine ⟨diff / pref, ?_, by dsimp [diff]; rw [mul_add, mul_div_cancel₀ _ hpref_ne]; ring⟩
  rw [norm_div, hpref_norm]
  calc ‖diff‖ / (1 / (2 * k)) ≤ (C₀ / k ^ 2) / (1 / (2 * k)) := by gcongr; exact hC k hk
    _ = (2 * C₀) / k := by field_simp [hk.ne']

/-- Outside `antennaDisk (x₀ 0) (x₀ 1) D`, the `O(1 / k)` term vanishes and decay is `O(1 / k²)`. -/
theorem lem1_antennaDiskIntegral_outside {η D z₀ : ℝ} {x₀ : Vec3} {m : Vec3 → ℝ}
    (hm : IsAntennaCutoff3D η D x₀ m) (hz₀ : x₀ 2 = z₀) {x : Vec3}
    (hx : WithLp.toLp 2 ![x 0, x 1] ∉ antennaDisk (x₀ 0) (x₀ 1) D) :
    ∃ C ≥ (0 : ℝ), ∀ k : ℝ, 0 < k → ‖antennaDiskIntegral k z₀ D x₀ m x‖ ≤ C / k ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := antennaDiskIntegral_asymptotic hm hz₀ x
  exact ⟨C, hC0, fun k hk ↦ by simpa [hm.planarEmbed_eq_zero_of_notMem hz₀ hx] using hC k hk⟩

/-- Counterexample showing that at `x = (x₀ 0, x₀ 1, z₀ + D)`, `(x 0, x 1) ∈ antennaDisk`, yet
literal 3D evaluation `m x = 0` contradicts the `O(1 / k)` asymptotics of `antennaDiskIntegral`. -/
theorem lem1_literal_3d_eval_counterexample {η D z₀ : ℝ} (hη : η ∈ Set.Ioo 0 (D / 2))
    (x₀ : Vec3) (hz₀ : x₀ 2 = z₀) :
    let m := antennaCutoffBump η D hη.1 hη.2 x₀
    let x : Vec3 := WithLp.toLp 2 ![x₀ 0, x₀ 1, z₀ + D]
    IsAntennaCutoff3D η D x₀ m ∧
      WithLp.toLp 2 ![x 0, x 1] ∈ antennaDisk (x₀ 0) (x₀ 1) D ∧
      m x = 0 ∧
      ¬ ∃ C ≥ (0 : ℝ), ∀ k : ℝ, 1 ≤ k → ∃ rem : ℂ,
          ‖rem‖ ≤ C / k ∧
            antennaDiskIntegral k z₀ D x₀ m x =
              (Complex.I / (2 * (k : ℂ))) *
                Complex.exp (Complex.I * (k : ℂ) * ((|x 2 - z₀| : ℝ) : ℂ)) * ((m x : ℂ) + rem) := by
  intro m x
  have hD : 0 < D := by linarith [hη.1, hη.2]
  have hm : IsAntennaCutoff3D η D x₀ m := isAntennaCutoff3D_bump hη.1 hη.2 x₀
  have hmem : WithLp.toLp 2 ![x 0, x 1] ∈ antennaDisk (x₀ 0) (x₀ 1) D := by
    rw [mem_antennaDisk, show (WithLp.toLp 2 ![x 0, x 1] : Vec2) =
      WithLp.toLp 2 ![x₀ 0, x₀ 1] by ext i; fin_cases i <;> rfl, dist_self]; linarith
  have hmx0 : m x = 0 := hm.2.2.2.2.1 x (by
    have hnorm : ‖x - x₀‖ = D := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp [x, hz₀, Real.norm_eq_abs, sq_abs, Real.sqrt_sq hD.le]
    linarith)
  refine ⟨hm, hmem, hmx0, ?_⟩
  rintro ⟨C, _, hbad⟩
  obtain ⟨C₁, _, htrue⟩ := antennaDiskIntegral_asymptotic hm hz₀ x
  have hm_proj : m (planarEmbed z₀ (WithLp.toLp 2 ![x 0, x 1])) = 1 := hm.2.2.2.1 _ (by
    rw [show planarEmbed z₀ (WithLp.toLp 2 ![x 0, x 1]) = x₀ by
      ext i; fin_cases i <;> simp [x, planarEmbed, hz₀], sub_self, norm_zero]; linarith [hη.2])
  set k : ℝ := max 1 (C + 2 * C₁ + 1)
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨rem, hrem_le, hrem_eq⟩ := hbad k (le_max_left _ _)
  have hupper : ‖antennaDiskIntegral k z₀ D x₀ m x‖ ≤ C / (2 * k ^ 2) := by
    rw [hrem_eq, hmx0, Complex.ofReal_zero, zero_add, norm_mul, norm_leadPref k |x 2 - z₀| hk_pos]
    calc 1 / (2 * k) * ‖rem‖ ≤ 1 / (2 * k) * (C / k) := by gcongr
      _ = C / (2 * k ^ 2) := by ring
  have hlead_norm : ‖(Complex.I / (2 * (k : ℂ))) *
      Complex.exp (Complex.I * (k : ℂ) * ((|x 2 - z₀| : ℝ) : ℂ)) *
      (m (planarEmbed z₀ (WithLp.toLp 2 ![x 0, x 1])) : ℂ)‖ = 1 / (2 * k) := by
    rw [hm_proj, Complex.ofReal_one, mul_one, norm_leadPref k |x 2 - z₀| hk_pos]
  have htri := norm_le_norm_add_norm_sub'
    ((Complex.I / (2 * (k : ℂ))) * Complex.exp (Complex.I * (k : ℂ) * ((|x 2 - z₀| : ℝ) : ℂ)) *
      (m (planarEmbed z₀ (WithLp.toLp 2 ![x 0, x 1])) : ℂ))
    (antennaDiskIntegral k z₀ D x₀ m x)
  rw [hlead_norm, norm_sub_rev] at htri
  have hineq : k / (2 * k ^ 2) ≤ (C + 2 * C₁) / (2 * k ^ 2) := by
    calc k / (2 * k ^ 2) = 1 / (2 * k) := by field_simp [hk_pos.ne']
      _ ≤ C / (2 * k ^ 2) + C₁ / k ^ 2 := by linarith [htrue k hk_pos]
      _ = (C + 2 * C₁) / (2 * k ^ 2) := by field_simp [hk_pos.ne']
  have hmul : k ≤ C + 2 * C₁ := (div_le_div_iff_of_pos_right (by positivity)).mp hineq
  linarith [le_max_right 1 (C + 2 * C₁ + 1)]

/-! ### Slant-Range Inverse Problem Restriction (``) -/

/-- Coincident backscattering SAR measurement `F(x₀, t) = u(x₀, x₀, t)`. -/
@[expose] def sarBackscatterData (u : Vec3 → Vec3 → ℝ → ℂ) (x₀ : Vec3) (t : ℝ) : ℂ := u x₀ x₀ t

@[simp] theorem sarBackscatterData_apply (u : Vec3 → Vec3 → ℝ → ℂ) (x₀ : Vec3) (t : ℝ) :
    sarBackscatterData u x₀ t = u x₀ x₀ t := rfl

/-- Orthonormal coordinate parameterization `(x, s) ↦ sourcePoint x y₀ z₀ + s • centralRayDir θ`
of the slant-range plane `slantRangePlane y₀ z₀ θ`. -/
def slantRangeEmbed (y₀ z₀ θ : ℝ) (q : Vec2) : Vec3 :=
  sourcePoint (q 0) y₀ z₀ + (q 1) • centralRayDir θ

/-- `slantRangeEmbed y₀ z₀ θ` is an isometric embedding of `ℝ²` with image `slantRangePlane`. -/
theorem isometry_slantRangeEmbed (y₀ z₀ θ : ℝ) :
    Isometry (slantRangeEmbed y₀ z₀ θ) ∧
      Set.range (slantRangeEmbed y₀ z₀ θ) = slantRangePlane y₀ z₀ θ := by
  refine ⟨Isometry.of_dist_eq fun q₁ q₂ ↦ ?_, ?_⟩
  · rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    rw [Fin.sum_univ_three, Fin.sum_univ_two]
    simp only [slantRangeEmbed, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      sourcePoint_apply_zero, sourcePoint_apply_one, sourcePoint_apply_two,
      centralRayDir_apply_zero, centralRayDir_apply_one, centralRayDir_apply_two,
      Real.norm_eq_abs, sq_abs]
    linear_combination (q₁ 1 - q₂ 1) ^ 2 * Real.cos_sq_add_sin_sq θ
  · ext p; simp only [Set.mem_range, slantRangeEmbed, slantRangePlane, Set.mem_ofPred_eq]
    exact ⟨fun ⟨q, hq⟩ ↦ ⟨q 0, q 1, hq.symm⟩, fun ⟨x, s, hp⟩ ↦ ⟨WithLp.toLp 2 ![x, s], hp.symm⟩⟩

/-- `targetCube Rbar` need not intersect `slantRangePlane y₀ z₀ θ` for offset source lines. -/
theorem disjoint_targetCube_slantRangePlane {Rbar y₀ z₀ θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (hy : y₀ ≤ -Rbar) (hz : z₀ ≤ -Rbar) :
    Disjoint (targetCube Rbar) (slantRangePlane y₀ z₀ θ) := by
  rw [Set.disjoint_left, slantRangePlane_eq_hyperplane]
  intro p hp hplane
  have hsin : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans (half_lt_self Real.pi_pos))
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hp1 : 0 < p 1 - y₀ := by linarith [(hp 1).1]
  have hp2 : 0 < p 2 - z₀ := by linarith [(hp 2).1]
  exact (by positivity : 0 < (p 1 - y₀) * Real.sin θ + (p 2 - z₀) * Real.cos θ).ne' hplane

end

end Papers.arxiv_2103_10431
