module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jose F. Cariñena, Manuel F. Rañada, Mariano Santander, "Superintegrability on the
   3-dimensional spaces with curvature. Oscillator-related and Kepler-related systems on the Sphere
   $S^3$ and on the Hyperbolic space $H^3$", arXiv:2109.03716,
   https://arxiv.org/abs/2109.03716. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2109_03716.PhaseSpace
public import TauCeti.Geometry.Symplectic.Hamiltonian.GeodesicFlow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Alternative Radial Coordinate Formalisms on Constant-Curvature 3-Spaces

Formalization of the two radial coordinate transformations from geodesic polar coordinates
`(r, θ, φ)` obtained by changing the geodesic radius `r` while preserving `(θ, φ)`:
1. The projective-sine coordinate `ρ = Sin_κ(r)`, metric `rhoMetric`, geodesic kinetic Lagrangian
   `rhoKineticLagrangian`, and oscillator/Kepler Lagrangians (`rhoOscillatorLagrangian`,
   `rhoKeplerLagrangian`) with metric and tangent-bundle pullback identities.
2. The Higgs coordinate `R = Tan_κ(r)`, metric `higgsMetric`, geodesic kinetic Lagrangian
   `higgsKineticLagrangian`, and oscillator/Kepler Lagrangians (`higgsOscillatorLagrangian`,
   `higgsKeplerLagrangian`) with metric and tangent-bundle pullback identities.

## Main declarations

* `Papers.arxiv_2109_03716.radialHemisphere`, `curvatureSine_pos_on_hemisphere`,
  `strictMonoOn_curvatureSine_hemisphere`, `strictMonoOn_curvatureTangent_hemisphere`.
* `rhoCoordMap`, `rhoMetric`, `rhoKineticLagrangian`, `rhoOscillatorLagrangian`,
  `rhoKeplerLagrangian`, and `rhoMetric_pullback`..`rhoKeplerLagrangian_pullback`.
* `higgsCoordMap`, `higgsMetric`, `higgsKineticLagrangian`, `higgsOscillatorLagrangian`,
  `higgsKeplerLagrangian`, and `higgsMetric_pullback`..`higgsKeplerLagrangian_pullback`.
* `appendixII_item1_literal_dr_ne`, `appendixII_item2_literal_rho_ne`.

## Source correspondence

* `arXiv:2109.03716v1`: Section 7 (Appendix II: Two other alternative approaches, lines
  1272–1356 of `S3H3JPa21v54n365201CRS.tex`).

## Formalization Notes

Section 7 contains metric differential symbol typos in both coordinate displays (while the kinetic
Lagrangians immediately following each metric display are correct): item 1 (line 1294) writes
`dr² / (1 - κ ρ²)` instead of `dρ² / (1 - κ ρ²)` (`appendixII_item1_literal_dr_ne`), and item 2
(lines 1317–1318) writes `dρ² / (1 + κ R²)²` and `ρ² sin²θ dφ² / (1 + κ R²)` instead of
`dR² / (1 + κ R²)²` and `R² sin²θ dφ² / (1 + κ R²)` (`appendixII_item2_literal_rho_ne`); see
`README.md#formalization-notes`.
-/

public noncomputable section

namespace Papers.arxiv_2109_03716

open Filter Function Real Set
open scoped ContDiff Topology

/-! ### Open hemisphere radial interval, positivity, and strict monotonicity -/

/-- The open radial hemisphere interval where both `ρ = Sin_κ(r)` and `R = Tan_κ(r)` are positive
and strictly increasing: `(0, π / (2 √κ))` for `κ > 0`, and `(0, ∞)` for `κ ≤ 0`. -/
def radialHemisphere (κ : ℝ) : Set ℝ :=
  if 0 < κ then Ioo 0 (Real.pi / (2 * √κ)) else Ioi 0

theorem radialHemisphere_def (κ : ℝ) :
    radialHemisphere κ = if 0 < κ then Ioo 0 (Real.pi / (2 * √κ)) else Ioi 0 := by rfl

@[simp, grind =] theorem mem_radialHemisphere {κ r : ℝ} :
    r ∈ radialHemisphere κ ↔ 0 < r ∧ (0 < κ → r < Real.pi / (2 * √κ)) := by
  by_cases hκ : 0 < κ <;> simp [radialHemisphere, hκ]

private theorem isOpen_radialHemisphere (κ : ℝ) : IsOpen (radialHemisphere κ) := by
  by_cases hκ : 0 < κ <;> simp [radialHemisphere, hκ, isOpen_Ioo, isOpen_Ioi]

private theorem convex_radialHemisphere (κ : ℝ) : Convex ℝ (radialHemisphere κ) := by
  by_cases hκ : 0 < κ <;> simp [radialHemisphere, hκ, convex_Ioo, convex_Ioi]

/-- `radialHemisphere κ` is nonempty for every curvature `κ : ℝ`. -/
theorem radialHemisphere_nonempty (κ : ℝ) : (radialHemisphere κ).Nonempty := by
  by_cases hκ : 0 < κ
  · refine ⟨Real.pi / (4 * √κ), mem_radialHemisphere.mpr ⟨?_, fun _ ↦ ?_⟩⟩
    · exact div_pos Real.pi_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hκ))
    · exact div_lt_div_of_pos_left Real.pi_pos (mul_pos two_pos (Real.sqrt_pos.mpr hκ))
        (by linarith [Real.sqrt_pos.mpr hκ])
  · exact ⟨1, mem_radialHemisphere.mpr ⟨one_pos, fun h ↦ (hκ h).elim⟩⟩

/-- Positivity of `Sin_κ(r)` on the open hemisphere interval `0 < r` with `r < π / (2 √κ)` when
`0 < κ`. -/
theorem curvatureSine_pos_on_hemisphere {κ r : ℝ} (hr : 0 < r)
    (hbound : 0 < κ → r < Real.pi / (2 * √κ)) : 0 < TauCeti.curvatureSine κ r := by
  refine TauCeti.curvatureSine_pos hr fun hκ ↦ (hbound hκ).trans ?_
  rw [← div_div]
  exact (div_lt_div_iff_of_pos_right (Real.sqrt_pos.mpr hκ)).mpr (by linarith [Real.pi_pos])

private theorem curvatureCosine_pos_of_mem_radialHemisphere {κ r : ℝ}
    (hr : r ∈ radialHemisphere κ) : 0 < TauCeti.curvatureCosine κ r :=
  TauCeti.curvatureCosine_pos (mem_radialHemisphere.mp hr).1.le (mem_radialHemisphere.mp hr).2

/-- Strict monotonicity of `ρ = Sin_κ(r)` on the open hemisphere `radialHemisphere κ`. -/
theorem strictMonoOn_curvatureSine_hemisphere (κ : ℝ) :
    StrictMonoOn (TauCeti.curvatureSine κ) (radialHemisphere κ) := by
  refine strictMonoOn_of_deriv_pos (convex_radialHemisphere κ)
    (TauCeti.contDiff_curvatureSine κ).continuous.continuousOn fun r hr ↦ ?_
  rw [(isOpen_radialHemisphere κ).interior_eq] at hr
  exact TauCeti.deriv_curvatureSine κ r ▸ curvatureCosine_pos_of_mem_radialHemisphere hr

/-- Strict monotonicity of `R = Tan_κ(r)` on the open hemisphere `radialHemisphere κ`. -/
theorem strictMonoOn_curvatureTangent_hemisphere (κ : ℝ) :
    StrictMonoOn (curvatureTangent κ) (radialHemisphere κ) := by
  have hcont : ContinuousOn (curvatureTangent κ) (radialHemisphere κ) :=
    (contDiffOn_curvatureTangent κ).continuousOn.mono fun r hr ↦
      (curvatureCosine_pos_of_mem_radialHemisphere hr).ne'
  refine strictMonoOn_of_deriv_pos (convex_radialHemisphere κ) hcont fun r hr ↦ ?_
  rw [(isOpen_radialHemisphere κ).interior_eq] at hr
  have hc := curvatureCosine_pos_of_mem_radialHemisphere hr
  exact deriv_curvatureTangent hc.ne' ▸ one_div_pos.mpr (sq_pos_of_pos hc)

/-! ### Private linear-algebra and calculus helpers on `ConfigSpace` -/

private def coordProj (i : Fin 3) : ConfigSpace →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i

private def diagBilinCLM (c₀ c₁ c₂ : ℝ) : ConfigSpace →L[ℝ] ConfigSpace →L[ℝ] ℝ :=
  c₀ • (coordProj 0).smulRight (coordProj 0) + c₁ • (coordProj 1).smulRight (coordProj 1) +
    c₂ • (coordProj 2).smulRight (coordProj 2)

@[simp] private theorem diagBilinCLM_apply (c₀ c₁ c₂ : ℝ) (u w : ConfigSpace) :
    diagBilinCLM c₀ c₁ c₂ u w = c₀ * u 0 * w 0 + c₁ * u 1 * w 1 + c₂ * u 2 * w 2 := by
  simp only [diagBilinCLM, coordProj, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    PiLp.proj_apply, smul_eq_mul]; ring

private theorem vec3_decomp (x y z : ℝ) : (!₂[x, y, z] : ConfigSpace) =
    x • !₂[(1 : ℝ), 0, 0] + y • !₂[(0 : ℝ), 1, 0] + z • !₂[(0 : ℝ), 0, 1] := by
  ext i; fin_cases i <;> simp

private theorem hasFDerivAt_radialMap {f : ℝ → ℝ} {f' : ℝ} {q : ConfigSpace}
    (hf : HasDerivAt f f' (q 0)) :
    HasFDerivAt (fun x : ConfigSpace ↦ (!₂[f (x 0), x 1, x 2] : ConfigSpace))
      ((f' • coordProj 0).smulRight (!₂[(1 : ℝ), 0, 0] : ConfigSpace) +
        (coordProj 1).smulRight (!₂[(0 : ℝ), 1, 0] : ConfigSpace) +
        (coordProj 2).smulRight (!₂[(0 : ℝ), 0, 1] : ConfigSpace)) q := by
  have hfun : (fun x : ConfigSpace ↦ (!₂[f (x 0), x 1, x 2] : ConfigSpace)) =
      fun x ↦ f (x 0) • (!₂[(1 : ℝ), 0, 0] : ConfigSpace) +
        x 1 • (!₂[(0 : ℝ), 1, 0] : ConfigSpace) + x 2 • (!₂[(0 : ℝ), 0, 1] : ConfigSpace) :=
    funext fun x ↦ vec3_decomp (f (x 0)) (x 1) (x 2)
  rw [hfun]
  have h0 := hf.comp_hasFDerivAt q (coordProj 0).hasFDerivAt
  exact ((h0.smul_const _).add ((coordProj 1).hasFDerivAt.smul_const _)).add
    ((coordProj 2).hasFDerivAt.smul_const _)

private theorem one_sub_mul_curvatureSine_sq (κ r : ℝ) :
    1 - κ * TauCeti.curvatureSine κ r ^ 2 = TauCeti.curvatureCosine κ r ^ 2 := by
  linarith [TauCeti.curvatureCosine_sq_add_mul_curvatureSine_sq κ r]

private theorem curvatureSine_sq_div_one_sub (κ r : ℝ) :
    TauCeti.curvatureSine κ r ^ 2 / (1 - κ * TauCeti.curvatureSine κ r ^ 2) =
      curvatureTangent κ r ^ 2 := by
  rw [one_sub_mul_curvatureSine_sq, curvatureTangent_def, div_pow]

private theorem sqrt_one_sub_mul_curvatureSine_sq_div {κ r : ℝ}
    (hc : 0 ≤ TauCeti.curvatureCosine κ r) :
    √(1 - κ * TauCeti.curvatureSine κ r ^ 2) / TauCeti.curvatureSine κ r =
      1 / curvatureTangent κ r := by
  rw [one_sub_mul_curvatureSine_sq, Real.sqrt_sq hc, curvatureTangent_def, one_div_div]

/-! ### First alternative approach: radial coordinate `ρ = Sin_κ(r)` -/

/-- Radial coordinate map `(r, θ, φ) ↦ (ρ, θ, φ)` with `ρ = Sin_κ(r)`. -/
def rhoCoordMap (κ : ℝ) (q : ConfigSpace) : ConfigSpace :=
  !₂[TauCeti.curvatureSine κ (q 0), q 1, q 2]

theorem rhoCoordMap_def (κ : ℝ) (q : ConfigSpace) :
    rhoCoordMap κ q = !₂[TauCeti.curvatureSine κ (q 0), q 1, q 2] := by rfl

@[simp] theorem rhoCoordMap_apply_zero (κ : ℝ) (q : ConfigSpace) :
    rhoCoordMap κ q 0 = TauCeti.curvatureSine κ (q 0) := by rfl
@[simp] theorem rhoCoordMap_apply_one (κ : ℝ) (q : ConfigSpace) :
    rhoCoordMap κ q 1 = q 1 := by rfl
@[simp] theorem rhoCoordMap_apply_two (κ : ℝ) (q : ConfigSpace) :
    rhoCoordMap κ q 2 = q 2 := by rfl

/-- `rhoCoordMap κ` is injective on `{q | q 0 ∈ radialHemisphere κ}`. -/
theorem injOn_rhoCoordMap_hemisphere (κ : ℝ) :
    InjOn (rhoCoordMap κ) {q : ConfigSpace | q 0 ∈ radialHemisphere κ} := by
  intro q₁ hq₁ q₂ hq₂ h; ext i; fin_cases i
  · exact (strictMonoOn_curvatureSine_hemisphere κ).injOn hq₁ hq₂
      (by simpa using congrArg (fun x : ConfigSpace ↦ x 0) h)
  · simpa using congrArg (fun x : ConfigSpace ↦ x 1) h
  · simpa using congrArg (fun x : ConfigSpace ↦ x 2) h

/-- Tangent pushforward under `rhoCoordMap κ`: `(v_r, v_θ, v_φ) ↦ (Cos_κ(r) v_r, v_θ, v_φ)`. -/
@[simp]
theorem fderiv_rhoCoordMap_apply (κ : ℝ) (q v : ConfigSpace) :
    fderiv ℝ (rhoCoordMap κ) q v = !₂[TauCeti.curvatureCosine κ (q 0) * v 0, v 1, v 2] := by
  have hd : HasFDerivAt (rhoCoordMap κ) _ q :=
    hasFDerivAt_radialMap (TauCeti.hasDerivAt_curvatureSine κ (q 0))
  rw [hd.fderiv]; ext i; fin_cases i <;> simp [coordProj]

/-- Constant-curvature Riemannian metric in `(ρ, θ, φ)` coordinates:
`ds_κ² = dρ² / (1 - κ ρ²) + ρ² dθ² + ρ² sin²θ dφ²`. -/
def rhoMetric (κ : ℝ) (q : ConfigSpace) : ConfigSpace →L[ℝ] ConfigSpace →L[ℝ] ℝ :=
  diagBilinCLM (1 / (1 - κ * q 0 ^ 2)) (q 0 ^ 2) (q 0 ^ 2 * Real.sin (q 1) ^ 2)

@[simp] theorem rhoMetric_apply (κ : ℝ) (q u w : ConfigSpace) :
    rhoMetric κ q u w =
      u 0 * w 0 / (1 - κ * q 0 ^ 2) + q 0 ^ 2 * u 1 * w 1 +
        q 0 ^ 2 * Real.sin (q 1) ^ 2 * u 2 * w 2 := by
  simp only [rhoMetric, diagBilinCLM_apply]; ring

theorem rhoMetric_isSymm (κ : ℝ) (q : ConfigSpace) :
    LinearMap.BilinForm.IsSymm (rhoMetric κ q).toBilinForm :=
  ⟨fun u w ↦ by change rhoMetric κ q u w = rhoMetric κ q w u; simp only [rhoMetric_apply]; ring⟩

/-- Pullback of `rhoMetric κ` along `rhoCoordMap κ` recovers the geodesic polar metric
`dr² + Sin_κ(r)² dθ² + Sin_κ(r)² sin²θ dφ²` wherever `Cos_κ(r) ≠ 0`. -/
theorem rhoMetric_pullback {κ : ℝ} {q : ConfigSpace} (hc : TauCeti.curvatureCosine κ (q 0) ≠ 0)
    (u w : ConfigSpace) :
    rhoMetric κ (rhoCoordMap κ q) (fderiv ℝ (rhoCoordMap κ) q u)
        (fderiv ℝ (rhoCoordMap κ) q w) =
      u 0 * w 0 + TauCeti.curvatureSine κ (q 0) ^ 2 * u 1 * w 1 +
        TauCeti.curvatureSine κ (q 0) ^ 2 * Real.sin (q 1) ^ 2 * u 2 * w 2 := by
  simp only [rhoMetric_apply, rhoCoordMap_apply_zero, rhoCoordMap_apply_one,
    fderiv_rhoCoordMap_apply]
  change (TauCeti.curvatureCosine κ (q 0) * u 0) * (TauCeti.curvatureCosine κ (q 0) * w 0) /
      (1 - κ * TauCeti.curvatureSine κ (q 0) ^ 2) +
      TauCeti.curvatureSine κ (q 0) ^ 2 * u 1 * w 1 +
      TauCeti.curvatureSine κ (q 0) ^ 2 * Real.sin (q 1) ^ 2 * u 2 * w 2 = _
  rw [one_sub_mul_curvatureSine_sq]; field_simp

/-- Geodesic kinetic Lagrangian in `(ρ, θ, φ)` coordinates via `TauCeti.kineticLagrangian`. -/
def rhoKineticLagrangian (κ : ℝ) : PhaseSpace → ℝ := TauCeti.kineticLagrangian (rhoMetric κ)

theorem rhoKineticLagrangian_def (κ : ℝ) :
    rhoKineticLagrangian κ = TauCeti.kineticLagrangian (rhoMetric κ) := by rfl

@[simp] theorem rhoKineticLagrangian_apply (κ : ℝ) (z : PhaseSpace) :
    rhoKineticLagrangian κ z =
      (1 / 2) * (z.2 0 ^ 2 / (1 - κ * z.1 0 ^ 2) + z.1 0 ^ 2 * z.2 1 ^ 2 +
        z.1 0 ^ 2 * Real.sin (z.1 1) ^ 2 * z.2 2 ^ 2) := by
  rw [rhoKineticLagrangian_def, TauCeti.kineticLagrangian_apply, rhoMetric_apply]; ring

/-- Tangent-bundle pullback of `rhoKineticLagrangian` wherever `Cos_κ(r) ≠ 0`. -/
theorem rhoKineticLagrangian_pullback {κ : ℝ} {q : ConfigSpace}
    (hc : TauCeti.curvatureCosine κ (q 0) ≠ 0) (v : ConfigSpace) :
    rhoKineticLagrangian κ (rhoCoordMap κ q, fderiv ℝ (rhoCoordMap κ) q v) =
      (1 / 2) * (v 0 ^ 2 + TauCeti.curvatureSine κ (q 0) ^ 2 * v 1 ^ 2 +
        TauCeti.curvatureSine κ (q 0) ^ 2 * Real.sin (q 1) ^ 2 * v 2 ^ 2) := by
  rw [rhoKineticLagrangian_def, TauCeti.kineticLagrangian_apply, rhoMetric_pullback hc]; ring

/-- Curved harmonic oscillator Lagrangian in `(ρ, θ, φ)` coordinates:
`L(κ) = T_g(κ) - (α² / 2) (ρ² / (1 - κ ρ²))`. -/
def rhoOscillatorLagrangian (κ α : ℝ) (z : PhaseSpace) : ℝ :=
  rhoKineticLagrangian κ z - (α ^ 2 / 2) * (rCoord z ^ 2 / (1 - κ * rCoord z ^ 2))

theorem rhoOscillatorLagrangian_def (κ α : ℝ) (z : PhaseSpace) :
    rhoOscillatorLagrangian κ α z =
      rhoKineticLagrangian κ z - (α ^ 2 / 2) * (rCoord z ^ 2 / (1 - κ * rCoord z ^ 2)) := by rfl

/-- Pullback of `rhoOscillatorLagrangian` along `rhoCoordMap κ` wherever `Cos_κ(r) ≠ 0`. -/
theorem rhoOscillatorLagrangian_pullback {κ α : ℝ} {q : ConfigSpace}
    (hc : TauCeti.curvatureCosine κ (q 0) ≠ 0) (v : ConfigSpace) :
    rhoOscillatorLagrangian κ α (rhoCoordMap κ q, fderiv ℝ (rhoCoordMap κ) q v) =
      (1 / 2) * (v 0 ^ 2 + TauCeti.curvatureSine κ (q 0) ^ 2 * v 1 ^ 2 +
        TauCeti.curvatureSine κ (q 0) ^ 2 * Real.sin (q 1) ^ 2 * v 2 ^ 2) -
        (1 / 2) * α ^ 2 * curvatureTangent κ (q 0) ^ 2 := by
  rw [rhoOscillatorLagrangian_def, rhoKineticLagrangian_pullback hc, rCoord_pair,
    rhoCoordMap_apply_zero, curvatureSine_sq_div_one_sub]; ring

/-- Curved Kepler Lagrangian in `(ρ, θ, φ)` coordinates: `L(κ) = T_g(κ) - k (√(1 - κ ρ²) / ρ)`. -/
def rhoKeplerLagrangian (κ k : ℝ) (z : PhaseSpace) : ℝ :=
  rhoKineticLagrangian κ z - k * (√(1 - κ * rCoord z ^ 2) / rCoord z)

theorem rhoKeplerLagrangian_def (κ k : ℝ) (z : PhaseSpace) :
    rhoKeplerLagrangian κ k z =
      rhoKineticLagrangian κ z - k * (√(1 - κ * rCoord z ^ 2) / rCoord z) := by rfl

/-- Pullback of `rhoKeplerLagrangian` along `rhoCoordMap κ` on the open hemisphere
`q 0 ∈ radialHemisphere κ` (where `0 < Sin_κ(q 0)` and `0 < Cos_κ(q 0)`). -/
theorem rhoKeplerLagrangian_pullback {κ k : ℝ} {q : ConfigSpace}
    (hq : q 0 ∈ radialHemisphere κ) (v : ConfigSpace) :
    rhoKeplerLagrangian κ k (rhoCoordMap κ q, fderiv ℝ (rhoCoordMap κ) q v) =
      (1 / 2) * (v 0 ^ 2 + TauCeti.curvatureSine κ (q 0) ^ 2 * v 1 ^ 2 +
        TauCeti.curvatureSine κ (q 0) ^ 2 * Real.sin (q 1) ^ 2 * v 2 ^ 2) -
        k / curvatureTangent κ (q 0) := by
  have hc := curvatureCosine_pos_of_mem_radialHemisphere hq
  rw [rhoKeplerLagrangian_def, rhoKineticLagrangian_pullback hc.ne', rCoord_pair,
    rhoCoordMap_apply_zero, sqrt_one_sub_mul_curvatureSine_sq_div hc.le]; ring

/-! ### Second alternative approach: Higgs radial coordinate `R = Tan_κ(r)` -/

/-- Higgs radial coordinate map `(r, θ, φ) ↦ (R, θ, φ)` with `R = Tan_κ(r)`. -/
def higgsCoordMap (κ : ℝ) (q : ConfigSpace) : ConfigSpace :=
  !₂[curvatureTangent κ (q 0), q 1, q 2]

theorem higgsCoordMap_def (κ : ℝ) (q : ConfigSpace) :
    higgsCoordMap κ q = !₂[curvatureTangent κ (q 0), q 1, q 2] := by rfl

@[simp] theorem higgsCoordMap_apply_zero (κ : ℝ) (q : ConfigSpace) :
    higgsCoordMap κ q 0 = curvatureTangent κ (q 0) := by rfl
@[simp] theorem higgsCoordMap_apply_one (κ : ℝ) (q : ConfigSpace) :
    higgsCoordMap κ q 1 = q 1 := by rfl
@[simp] theorem higgsCoordMap_apply_two (κ : ℝ) (q : ConfigSpace) :
    higgsCoordMap κ q 2 = q 2 := by rfl

/-- `higgsCoordMap κ` is injective on `{q | q 0 ∈ radialHemisphere κ}`. -/
theorem injOn_higgsCoordMap_hemisphere (κ : ℝ) :
    InjOn (higgsCoordMap κ) {q : ConfigSpace | q 0 ∈ radialHemisphere κ} := by
  intro q₁ hq₁ q₂ hq₂ h; ext i; fin_cases i
  · exact (strictMonoOn_curvatureTangent_hemisphere κ).injOn hq₁ hq₂
      (by simpa using congrArg (fun x : ConfigSpace ↦ x 0) h)
  · simpa using congrArg (fun x : ConfigSpace ↦ x 1) h
  · simpa using congrArg (fun x : ConfigSpace ↦ x 2) h

/-- Tangent pushforward under `higgsCoordMap κ` wherever `Cos_κ(r) ≠ 0`:
`(v_r, v_θ, v_φ) ↦ ((1 / Cos_κ(r)²) v_r, v_θ, v_φ)`. -/
theorem fderiv_higgsCoordMap_apply {κ : ℝ} {q : ConfigSpace}
    (hc : TauCeti.curvatureCosine κ (q 0) ≠ 0) (v : ConfigSpace) :
    fderiv ℝ (higgsCoordMap κ) q v =
      !₂[(1 / TauCeti.curvatureCosine κ (q 0) ^ 2) * v 0, v 1, v 2] := by
  have hd : HasFDerivAt (higgsCoordMap κ) _ q :=
    hasFDerivAt_radialMap (hasDerivAt_curvatureTangent hc)
  rw [hd.fderiv]; ext i; fin_cases i <;> simp [coordProj]

/-- Radial velocity pushforward in Riccati form: `v_R = (1 + κ R²) v_r`. -/
theorem fderiv_higgsCoordMap_apply_zero_eq_one_add {κ : ℝ} {q : ConfigSpace}
    (hc : TauCeti.curvatureCosine κ (q 0) ≠ 0) (v : ConfigSpace) :
    fderiv ℝ (higgsCoordMap κ) q v 0 = (1 + κ * curvatureTangent κ (q 0) ^ 2) * v 0 := by
  rw [fderiv_higgsCoordMap_apply hc, ← one_add_mul_curvatureTangent_sq hc]; simp

/-- Constant-curvature Riemannian metric in Higgs `(R, θ, φ)` coordinates:
`ds_κ² = dR² / (1 + κ R²)² + (R² / (1 + κ R²)) dθ² + (R² sin²θ / (1 + κ R²)) dφ²`. -/
def higgsMetric (κ : ℝ) (q : ConfigSpace) : ConfigSpace →L[ℝ] ConfigSpace →L[ℝ] ℝ :=
  diagBilinCLM (1 / (1 + κ * q 0 ^ 2) ^ 2) (q 0 ^ 2 / (1 + κ * q 0 ^ 2))
    (q 0 ^ 2 * Real.sin (q 1) ^ 2 / (1 + κ * q 0 ^ 2))

@[simp] theorem higgsMetric_apply (κ : ℝ) (q u w : ConfigSpace) :
    higgsMetric κ q u w =
      u 0 * w 0 / (1 + κ * q 0 ^ 2) ^ 2 + (q 0 ^ 2 / (1 + κ * q 0 ^ 2)) * u 1 * w 1 +
        (q 0 ^ 2 * Real.sin (q 1) ^ 2 / (1 + κ * q 0 ^ 2)) * u 2 * w 2 := by
  simp only [higgsMetric, diagBilinCLM_apply]; ring

theorem higgsMetric_isSymm (κ : ℝ) (q : ConfigSpace) :
    LinearMap.BilinForm.IsSymm (higgsMetric κ q).toBilinForm :=
  ⟨fun u w ↦ by
    change higgsMetric κ q u w = higgsMetric κ q w u
    simp only [higgsMetric_apply]; ring⟩

/-- Pullback of `higgsMetric κ` along `higgsCoordMap κ` recovers the geodesic polar metric
`dr² + Sin_κ(r)² dθ² + Sin_κ(r)² sin²θ dφ²` wherever `Cos_κ(r) ≠ 0`. -/
theorem higgsMetric_pullback {κ : ℝ} {q : ConfigSpace} (hc : TauCeti.curvatureCosine κ (q 0) ≠ 0)
    (u w : ConfigSpace) :
    higgsMetric κ (higgsCoordMap κ q) (fderiv ℝ (higgsCoordMap κ) q u)
        (fderiv ℝ (higgsCoordMap κ) q w) =
      u 0 * w 0 + TauCeti.curvatureSine κ (q 0) ^ 2 * u 1 * w 1 +
        TauCeti.curvatureSine κ (q 0) ^ 2 * Real.sin (q 1) ^ 2 * u 2 * w 2 := by
  simp only [higgsMetric_apply, higgsCoordMap_apply_zero, higgsCoordMap_apply_one,
    fderiv_higgsCoordMap_apply hc]
  change ((1 / TauCeti.curvatureCosine κ (q 0) ^ 2) * u 0) *
        ((1 / TauCeti.curvatureCosine κ (q 0) ^ 2) * w 0) /
        (1 + κ * curvatureTangent κ (q 0) ^ 2) ^ 2 +
      (curvatureTangent κ (q 0) ^ 2 / (1 + κ * curvatureTangent κ (q 0) ^ 2)) * u 1 * w 1 +
      (curvatureTangent κ (q 0) ^ 2 * Real.sin (q 1) ^ 2 /
        (1 + κ * curvatureTangent κ (q 0) ^ 2)) * u 2 * w 2 = _
  rw [one_add_mul_curvatureTangent_sq hc, curvatureTangent_def]; field_simp

/-- Geodesic kinetic Lagrangian in Higgs `(R, θ, φ)` coordinates via
`TauCeti.kineticLagrangian`. -/
def higgsKineticLagrangian (κ : ℝ) : PhaseSpace → ℝ := TauCeti.kineticLagrangian (higgsMetric κ)

theorem higgsKineticLagrangian_def (κ : ℝ) :
    higgsKineticLagrangian κ = TauCeti.kineticLagrangian (higgsMetric κ) := by rfl

@[simp] theorem higgsKineticLagrangian_apply (κ : ℝ) (z : PhaseSpace) :
    higgsKineticLagrangian κ z =
      (1 / 2) * (z.2 0 ^ 2 / (1 + κ * z.1 0 ^ 2) ^ 2 +
        (z.1 0 ^ 2 / (1 + κ * z.1 0 ^ 2)) * z.2 1 ^ 2 +
        (z.1 0 ^ 2 * Real.sin (z.1 1) ^ 2 / (1 + κ * z.1 0 ^ 2)) * z.2 2 ^ 2) := by
  rw [higgsKineticLagrangian_def, TauCeti.kineticLagrangian_apply, higgsMetric_apply]; ring

/-- Tangent-bundle pullback of `higgsKineticLagrangian` wherever `Cos_κ(r) ≠ 0`. -/
theorem higgsKineticLagrangian_pullback {κ : ℝ} {q : ConfigSpace}
    (hc : TauCeti.curvatureCosine κ (q 0) ≠ 0) (v : ConfigSpace) :
    higgsKineticLagrangian κ (higgsCoordMap κ q, fderiv ℝ (higgsCoordMap κ) q v) =
      (1 / 2) * (v 0 ^ 2 + TauCeti.curvatureSine κ (q 0) ^ 2 * v 1 ^ 2 +
        TauCeti.curvatureSine κ (q 0) ^ 2 * Real.sin (q 1) ^ 2 * v 2 ^ 2) := by
  rw [higgsKineticLagrangian_def, TauCeti.kineticLagrangian_apply, higgsMetric_pullback hc]; ring

/-- Curved harmonic oscillator Lagrangian in Higgs `(R, θ, φ)` coordinates:
`L(κ) = T_g(κ) - (α² / 2) R²`. -/
def higgsOscillatorLagrangian (κ α : ℝ) (z : PhaseSpace) : ℝ :=
  higgsKineticLagrangian κ z - (α ^ 2 / 2) * rCoord z ^ 2

theorem higgsOscillatorLagrangian_def (κ α : ℝ) (z : PhaseSpace) :
    higgsOscillatorLagrangian κ α z =
      higgsKineticLagrangian κ z - (α ^ 2 / 2) * rCoord z ^ 2 := by rfl

/-- Pullback of `higgsOscillatorLagrangian` along `higgsCoordMap κ` wherever `Cos_κ(r) ≠ 0`. -/
theorem higgsOscillatorLagrangian_pullback {κ α : ℝ} {q : ConfigSpace}
    (hc : TauCeti.curvatureCosine κ (q 0) ≠ 0) (v : ConfigSpace) :
    higgsOscillatorLagrangian κ α (higgsCoordMap κ q, fderiv ℝ (higgsCoordMap κ) q v) =
      (1 / 2) * (v 0 ^ 2 + TauCeti.curvatureSine κ (q 0) ^ 2 * v 1 ^ 2 +
        TauCeti.curvatureSine κ (q 0) ^ 2 * Real.sin (q 1) ^ 2 * v 2 ^ 2) -
        (1 / 2) * α ^ 2 * curvatureTangent κ (q 0) ^ 2 := by
  rw [higgsOscillatorLagrangian_def, higgsKineticLagrangian_pullback hc, rCoord_pair,
    higgsCoordMap_apply_zero]; ring

/-- Curved Kepler Lagrangian in Higgs `(R, θ, φ)` coordinates: `L(κ) = T_g(κ) - k / R`. -/
def higgsKeplerLagrangian (κ k : ℝ) (z : PhaseSpace) : ℝ :=
  higgsKineticLagrangian κ z - k / rCoord z

theorem higgsKeplerLagrangian_def (κ k : ℝ) (z : PhaseSpace) :
    higgsKeplerLagrangian κ k z = higgsKineticLagrangian κ z - k / rCoord z := by rfl

/-- Pullback of `higgsKeplerLagrangian` along `higgsCoordMap κ` on the open hemisphere
`q 0 ∈ radialHemisphere κ` (where `R = Tan_κ(r) > 0` and `Cos_κ(r) > 0`). -/
theorem higgsKeplerLagrangian_pullback {κ k : ℝ} {q : ConfigSpace}
    (hq : q 0 ∈ radialHemisphere κ) (v : ConfigSpace) :
    higgsKeplerLagrangian κ k (higgsCoordMap κ q, fderiv ℝ (higgsCoordMap κ) q v) =
      (1 / 2) * (v 0 ^ 2 + TauCeti.curvatureSine κ (q 0) ^ 2 * v 1 ^ 2 +
        TauCeti.curvatureSine κ (q 0) ^ 2 * Real.sin (q 1) ^ 2 * v 2 ^ 2) -
        k / curvatureTangent κ (q 0) := by
  have hc := (curvatureCosine_pos_of_mem_radialHemisphere hq).ne'
  rw [higgsKeplerLagrangian_def, higgsKineticLagrangian_pullback hc, rCoord_pair,
    higgsCoordMap_apply_zero]

/-- Agreement of the pulled-back oscillator Lagrangians across the `ρ` and Higgs `R` formalisms. -/
theorem rhoOscillatorLagrangian_pullback_eq_higgs {κ α : ℝ} {q : ConfigSpace}
    (hc : TauCeti.curvatureCosine κ (q 0) ≠ 0) (v : ConfigSpace) :
    rhoOscillatorLagrangian κ α (rhoCoordMap κ q, fderiv ℝ (rhoCoordMap κ) q v) =
      higgsOscillatorLagrangian κ α (higgsCoordMap κ q, fderiv ℝ (higgsCoordMap κ) q v) := by
  rw [rhoOscillatorLagrangian_pullback hc, higgsOscillatorLagrangian_pullback hc]

/-- Agreement of the pulled-back Kepler Lagrangians across the `ρ` and Higgs `R` formalisms. -/
theorem rhoKeplerLagrangian_pullback_eq_higgs {κ k : ℝ} {q : ConfigSpace}
    (hq : q 0 ∈ radialHemisphere κ) (v : ConfigSpace) :
    rhoKeplerLagrangian κ k (rhoCoordMap κ q, fderiv ℝ (rhoCoordMap κ) q v) =
      higgsKeplerLagrangian κ k (higgsCoordMap κ q, fderiv ℝ (higgsCoordMap κ) q v) := by
  rw [rhoKeplerLagrangian_pullback hq, higgsKeplerLagrangian_pullback hq]

/-! ### Genuine-carrier counterexamples for the two metric display typos -/

/-- The test radius `r = π / 4` lies in the unit-sphere open hemisphere `radialHemisphere 1`. -/
theorem pi_div_four_mem_radialHemisphere_one : Real.pi / 4 ∈ radialHemisphere 1 := by
  rw [mem_radialHemisphere]
  refine ⟨by positivity, fun _ ↦ ?_⟩
  rw [Real.sqrt_one, mul_one]; linarith [Real.pi_pos]

/-- Counterexample for the first metric display typo: at `κ = 1`, `r = π / 4`, and `v_r = 1`, the
literal term `v_r² / (1 - κ ρ²)` with `ρ = Sin_1(π / 4)` equals `2` and disagrees with `v_r² = 1`
(whereas `dρ² / (1 - κ ρ²) = 1` by `rhoMetric_pullback`). -/
theorem appendixII_item1_literal_dr_ne :
    (1 : ℝ) ^ 2 / (1 - 1 * TauCeti.curvatureSine 1 (Real.pi / 4) ^ 2) ≠ (1 : ℝ) ^ 2 := by
  simp only [TauCeti.curvatureSine_of_pos one_pos, Real.sqrt_one, one_mul, div_one,
    Real.sin_pi_div_four, div_pow, Real.sq_sqrt zero_le_two]; norm_num

/-- Counterexample for the second metric display typo: at `κ = 1` and `r = π / 4` (`ρ = Sin_1(r)`,
`R = Tan_1(r)`), both literal radial and angular coefficients `(dρ)² / (1 + κ R²)²` and
`ρ² / (1 + κ R²)` disagree with `dr² = 1` and `Sin_1(r)²` respectively (whereas
`(dR)² / (1 + κ R²)² = 1` and `R² / (1 + κ R²) = Sin_1(r)²` by `higgsMetric_pullback`). -/
theorem appendixII_item2_literal_rho_ne :
    (fderiv ℝ (fun x ↦ TauCeti.curvatureSine 1 x) (Real.pi / 4) 1) ^ 2 /
        (1 + 1 * curvatureTangent 1 (Real.pi / 4) ^ 2) ^ 2 ≠ (1 : ℝ) ^ 2 ∧
      TauCeti.curvatureSine 1 (Real.pi / 4) ^ 2 /
        (1 + 1 * curvatureTangent 1 (Real.pi / 4) ^ 2) ≠
        TauCeti.curvatureSine 1 (Real.pi / 4) ^ 2 := by
  have hd : fderiv ℝ (fun x ↦ TauCeti.curvatureSine 1 x) (Real.pi / 4) 1 =
      TauCeti.curvatureCosine 1 (Real.pi / 4) := by
    simp [(TauCeti.hasDerivAt_curvatureSine 1 (Real.pi / 4)).hasFDerivAt.fderiv]
  rw [hd]
  simp only [TauCeti.curvatureCosine_of_pos one_pos, TauCeti.curvatureSine_of_pos one_pos,
    curvatureTangent_one, Real.sqrt_one, one_mul, div_one, Real.cos_pi_div_four,
    Real.sin_pi_div_four, Real.tan_pi_div_four, div_pow, Real.sq_sqrt zero_le_two]
  norm_num

end Papers.arxiv_2109_03716
