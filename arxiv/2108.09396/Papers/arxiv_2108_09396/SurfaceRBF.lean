module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Kassen, Aaron Barrett, Varun
   Shankar, Aaron L. Fogelson, "Immersed boundary simulations of cell-cell interactions in whole
   blood", arXiv:2108.09396, https://arxiv.org/abs/2108.09396, DOI:
   https://doi.org/10.1016/j.jcp.2022.111499. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Area
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spherical Parametrization, Spiral Node Sets, and Quadrature Pullback (`arXiv:2108.09396`)

Formalization under standard Lean axioms of the spherical coordinate mapping, chordal metric,
surface area element, Bauer and endothelium spiral node sets, and surface quadrature weight
pullback from Andrew Kassen, Aaron Barrett, Varun Shankar, and Aaron L. Fogelson, *Immersed
boundary simulations of cell-cell interactions in whole blood* (`arXiv:2108.09396`,
`rbf-interpolation.tex`, `rbf-quadrature.tex`, and `whole-blood.tex`). Spherical-harmonic RBF
interpolation and discrete surface operators are formalized in `SphericalRBF.lean`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2108_09396`:

* `sphereParam`, `sphereParamVec`, `norm_sphereParam`, `sphereParam_mem_sphere`,
  `norm_sphereParamVec`, `sphereParamVec_mem_sphere`, `norm_sub_sq_of_mem_unitSphere`,
  `inner_sphereParam`, `norm_sphereParam_sub`, `differentiableAt_sphereParamVec`,
  `normalCross_sphereParamVec`, `surfaceAreaElement_sphereParamVec`,
  `surfaceAreaElement_sphereParamVec_of_mem_Ioo`, `surfaceAreaElement_sphereParamVec_pos`,
  `paramQuadWeight`, `surfaceQuadWeight`, `surfaceQuadWeight_sphere`,
  `surfaceQuadWeight_sphereParamVec`.
* `realMod`, `realMod_nonneg`, `realMod_lt`, `realMod_mem_Ico`, `bauerPhi`, `bauerTheta`,
  `bauerPoint`, `bauerPhi_mem_Ioo`, `cos_bauerPhi_pos`, `sin_bauerPhi`, `bauerPoint_mem_sphere`,
  `bauerPoint_ne_poles`, `bauerTheta_mem_Ico`, `strictMono_bauerPhi`, `injective_bauerPoint`,
  `endoSpiralPhi`, `endoSpiralTheta`, `endoSpiralPhi_mem_Ico`, `endoSpiralTheta_mem_Ico`,
  `strictMono_endoSpiralPhi`, `injective_endoSpiral`.

## Source correspondence

* `rbf-interpolation.tex`:
  `sphereParam`, `sphereParamVec`, `norm_sphereParam`, `norm_sphereParam_sub`; `realMod`,
  `bauerPhi`, `bauerTheta`, `bauerPoint`,
  `bauerPhi_mem_Ioo`, `bauerTheta_mem_Ico`, `strictMono_bauerPhi`, `injective_bauerPoint`
  (`\label{eq:bauer-spiral}`, with `0`-indexed `k : Fin n` corresponding to `k₁ = k + 1` in
  `{1, ..., n}`).
* `rbf-quadrature.tex`:
  `surfaceAreaElement_sphereParamVec`, `surfaceAreaElement_sphereParamVec_pos`, `cos_bauerPhi_pos`,
  `bauerPoint_ne_poles`, `paramQuadWeight`, `surfaceQuadWeight`, `surfaceQuadWeight_sphere`,
  `surfaceQuadWeight_sphereParamVec`.
* `whole-blood.tex`:
  `endoSpiralPhi`, `endoSpiralTheta`, `endoSpiralPhi_mem_Ico`, `endoSpiralTheta_mem_Ico`,
  `strictMono_endoSpiralPhi`, `injective_endoSpiral` (with `0`-indexed `i : Fin N` corresponding to
  `i₁ = i + 1` in `{1, ..., N}`).

## Formalization Notes

None.
-/

public section

open Function WithLp
open scoped InnerProductSpace

namespace Papers.arxiv_2108_09396

/-! ### 1. Spherical Parametrization, Chordal Metric, and Surface Area Element -/

section SphericalParam

/-- Spherical coordinate parametrization of $S^2 \subset \mathbb{R}^3$:
`χ(θ, φ) = (cos θ cos φ, sin θ cos φ, sin φ)`. -/
noncomputable def sphereParam (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![Real.cos θ * Real.cos φ, Real.sin θ * Real.cos φ, Real.sin φ]

/-- Definitional formula for `sphereParam`. -/
theorem sphereParam_def :
    sphereParam = fun θ φ ↦
      toLp 2 ![Real.cos θ * Real.cos φ, Real.sin θ * Real.cos φ, Real.sin φ] := by rfl

@[simp, grind =]
theorem sphereParam_apply_zero (θ φ : ℝ) :
    sphereParam θ φ 0 = Real.cos θ * Real.cos φ := by rfl

@[simp, grind =]
theorem sphereParam_apply_one (θ φ : ℝ) :
    sphereParam θ φ 1 = Real.sin θ * Real.cos φ := by rfl

@[simp, grind =]
theorem sphereParam_apply_two (θ φ : ℝ) :
    sphereParam θ φ 2 = Real.sin φ := by rfl

/-- Vector-domain wrapper `p ↦ sphereParam (p 0) (p 1)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def sphereParamVec (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  sphereParam (p 0) (p 1)

/-- Definitional formula for `sphereParamVec`. -/
theorem sphereParamVec_def :
    sphereParamVec = fun p : EuclideanSpace ℝ (Fin 2) ↦ sphereParam (p 0) (p 1) := by rfl

@[simp, grind =]
theorem sphereParamVec_apply (p : EuclideanSpace ℝ (Fin 2)) :
    sphereParamVec p = sphereParam (p 0) (p 1) := by rfl

/-- Every point `sphereParam θ φ` has unit Euclidean norm. -/
theorem norm_sphereParam (θ φ : ℝ) : ‖sphereParam θ φ‖ = 1 := by
  have hsq : ‖sphereParam θ φ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, sphereParam_apply_zero, sphereParam_apply_one,
      sphereParam_apply_two, Real.norm_eq_abs, sq_abs]
    calc
      (Real.cos θ * Real.cos φ) ^ 2 + (Real.sin θ * Real.cos φ) ^ 2 + Real.sin φ ^ 2
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * Real.cos φ ^ 2 + Real.sin φ ^ 2 := by ring
      _ = 1 := by rw [Real.cos_sq_add_sin_sq, one_mul, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (sphereParam θ φ)]

/-- Every point `sphereParam θ φ` lies on `Metric.sphere 0 1`. -/
theorem sphereParam_mem_sphere (θ φ : ℝ) :
    sphereParam θ φ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  exact norm_sphereParam θ φ

/-- Every point `sphereParamVec p` has unit Euclidean norm. -/
theorem norm_sphereParamVec (p : EuclideanSpace ℝ (Fin 2)) : ‖sphereParamVec p‖ = 1 :=
  norm_sphereParam (p 0) (p 1)

/-- Every point `sphereParamVec p` lies on `Metric.sphere 0 1`. -/
theorem sphereParamVec_mem_sphere (p : EuclideanSpace ℝ (Fin 2)) :
    sphereParamVec p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  sphereParam_mem_sphere (p 0) (p 1)

/-- Squared chordal distance identity `‖x - y‖² = 2 - 2 ⟨x, y⟩` on the unit sphere $S^2$. -/
theorem norm_sub_sq_of_mem_unitSphere {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hy : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ‖x - y‖ ^ 2 = 2 - 2 * inner ℝ x y := by
  rw [Metric.mem_sphere, dist_zero_right] at hx hy
  rw [norm_sub_sq_real, hx, hy]
  ring

/-- Inner product of two spherical points `sphereParam θ₁ φ₁` and `sphereParam θ₂ φ₂`. -/
theorem inner_sphereParam (θ₁ φ₁ θ₂ φ₂ : ℝ) :
    inner ℝ (sphereParam θ₁ φ₁) (sphereParam θ₂ φ₂) =
      Real.cos φ₁ * Real.cos φ₂ * Real.cos (θ₁ - θ₂) + Real.sin φ₁ * Real.sin φ₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_three, sphereParam_apply_zero,
    sphereParam_apply_one, sphereParam_apply_two]
  rw [Real.cos_sub]
  ring

/-- Parametric chordal metric formula on $S^2$:
`‖χ(θ₁, φ₁) - χ(θ₂, φ₂)‖ = √(2 (1 - cos φ₁ cos φ₂ cos(θ₁ - θ₂) - sin φ₁ sin φ₂))`. -/
theorem norm_sphereParam_sub (θ₁ φ₁ θ₂ φ₂ : ℝ) :
    ‖sphereParam θ₁ φ₁ - sphereParam θ₂ φ₂‖ =
      Real.sqrt (2 * (1 - Real.cos φ₁ * Real.cos φ₂ * Real.cos (θ₁ - θ₂) -
        Real.sin φ₁ * Real.sin φ₂)) := by
  rw [← Real.sqrt_sq (norm_nonneg _),
    norm_sub_sq_of_mem_unitSphere (sphereParam_mem_sphere θ₁ φ₁) (sphereParam_mem_sphere θ₂ φ₂),
    inner_sphereParam]
  congr 1; ring

private noncomputable def sphereParamDerivTheta (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![-(Real.sin θ * Real.cos φ), Real.cos θ * Real.cos φ, 0]

private noncomputable def sphereParamDerivPhi (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![-(Real.cos θ * Real.sin φ), -(Real.sin θ * Real.sin φ), Real.cos φ]

private lemma hasFDerivAt_sphereParamVec (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt sphereParamVec
      ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
          (sphereParamDerivTheta (p 0) (p 1)) +
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight
          (sphereParamDerivPhi (p 0) (p 1))) p := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have hfun : sphereParamVec = fun q : EuclideanSpace ℝ (Fin 2) ↦
      (Real.cos (P0 q) * Real.cos (P1 q)) • e0 +
        (Real.sin (P0 q) * Real.cos (P1 q)) • e1 + Real.sin (P1 q) • e2 := by
    funext q; ext k; fin_cases k <;> simp [sphereParam_def, P0, P1, e0, e1, e2]
  have hc0 := (Real.hasDerivAt_cos (p 0)).comp_hasFDerivAt p (P0.hasFDerivAt (x := p))
  have hs0 := (Real.hasDerivAt_sin (p 0)).comp_hasFDerivAt p (P0.hasFDerivAt (x := p))
  have hc1 := (Real.hasDerivAt_cos (p 1)).comp_hasFDerivAt p (P1.hasFDerivAt (x := p))
  have hs1 := (Real.hasDerivAt_sin (p 1)).comp_hasFDerivAt p (P1.hasFDerivAt (x := p))
  have hd := (((hc0.mul hc1).smul_const e0).fun_add ((hs0.mul hc1).smul_const e1)).fun_add
    (hs1.smul_const e2)
  have hL :
      ((Real.cos ∘ P0) p • (-Real.sin (p 1)) • P1 +
          (Real.cos ∘ P1) p • (-Real.sin (p 0)) • P0).smulRight e0 +
        ((Real.sin ∘ P0) p • (-Real.sin (p 1)) • P1 +
          (Real.cos ∘ P1) p • Real.cos (p 0) • P0).smulRight e1 +
        (Real.cos (p 1) • P1).smulRight e2 =
      P0.smulRight (sphereParamDerivTheta (p 0) (p 1)) +
        P1.smulRight (sphereParamDerivPhi (p 0) (p 1)) := by
    ext v k
    fin_cases k <;>
      simp [sphereParamDerivTheta, sphereParamDerivPhi, P0, P1, e0, e1, e2] <;> ring
  rw [hfun, ← hL]; exact hd

/-- `sphereParamVec` is differentiable everywhere on `EuclideanSpace ℝ (Fin 2)`. -/
theorem differentiableAt_sphereParamVec (p : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ sphereParamVec p :=
  (hasFDerivAt_sphereParamVec p).differentiableAt

private lemma paramTangent_sphereParamVec (p : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    ParametricSurface.paramTangent sphereParamVec p i =
      if i = 0 then sphereParamDerivTheta (p 0) (p 1) else sphereParamDerivPhi (p 0) (p 1) := by
  rw [ParametricSurface.paramTangent_def, (hasFDerivAt_sphereParamVec p).fderiv]
  fin_cases i <;> ext k <;> simp [sphereParamDerivTheta, sphereParamDerivPhi]

/-- Cross-product normal of `sphereParamVec` equals `(cos φ) • sphereParam θ φ`. -/
theorem normalCross_sphereParamVec (p : EuclideanSpace ℝ (Fin 2)) :
    ParametricSurface.normalCross sphereParamVec p =
      Real.cos (p 1) • sphereParam (p 0) (p 1) := by
  rw [ParametricSurface.normalCross_def, paramTangent_sphereParamVec, paramTangent_sphereParamVec]
  ext k
  fin_cases k
  · simp [cross_apply, sphereParamDerivTheta, sphereParamDerivPhi]; ring
  · simp [cross_apply, sphereParamDerivTheta, sphereParamDerivPhi]; ring
  · have h2 :
        -(Real.sin (p 0) * Real.cos (p 1)) * -(Real.sin (p 0) * Real.sin (p 1)) -
            Real.cos (p 0) * Real.cos (p 1) * -(Real.cos (p 0) * Real.sin (p 1)) =
          Real.cos (p 1) * Real.sin (p 1) := by
      calc
        -(Real.sin (p 0) * Real.cos (p 1)) * -(Real.sin (p 0) * Real.sin (p 1)) -
            Real.cos (p 0) * Real.cos (p 1) * -(Real.cos (p 0) * Real.sin (p 1))
          = Real.cos (p 1) * Real.sin (p 1) * (Real.sin (p 0) ^ 2 + Real.cos (p 0) ^ 2) := by ring
        _ = Real.cos (p 1) * Real.sin (p 1) := by rw [Real.sin_sq_add_cos_sq, mul_one]
    simpa [cross_apply, sphereParamDerivTheta, sphereParamDerivPhi] using h2

/-- The surface area element of `sphereParamVec` equals `|Real.cos (p 1)|`. -/
theorem surfaceAreaElement_sphereParamVec (p : EuclideanSpace ℝ (Fin 2)) :
    ParametricSurface.surfaceAreaElement sphereParamVec p = |Real.cos (p 1)| := by
  rw [ParametricSurface.surfaceAreaElement_def, normalCross_sphereParamVec, norm_smul,
    norm_sphereParam, mul_one, Real.norm_eq_abs]

/-- For `p 1 ∈ (-(π/2), π/2)`, `ParametricSurface.surfaceAreaElement sphereParamVec p = cos (p 1)`.
-/
theorem surfaceAreaElement_sphereParamVec_of_mem_Ioo {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p 1 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ParametricSurface.surfaceAreaElement sphereParamVec p = Real.cos (p 1) := by
  rw [surfaceAreaElement_sphereParamVec, abs_of_pos (Real.cos_pos_of_mem_Ioo hp)]

/-- For `p 1 ∈ (-(π/2), π/2)`, `ParametricSurface.surfaceAreaElement sphereParamVec p > 0`. -/
theorem surfaceAreaElement_sphereParamVec_pos {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p 1 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    0 < ParametricSurface.surfaceAreaElement sphereParamVec p := by
  rw [surfaceAreaElement_sphereParamVec_of_mem_Ioo hp]
  exact Real.cos_pos_of_mem_Ioo hp

/-- Parameter-space quadrature weight `σ_j = sec φ_j · ω_j = ω_j / cos φ_j`. -/
noncomputable def paramQuadWeight (φ ω : ℝ) : ℝ := ω / Real.cos φ

/-- Definitional formula for `paramQuadWeight`. -/
theorem paramQuadWeight_def : paramQuadWeight = fun φ ω ↦ ω / Real.cos φ := by rfl

@[simp, grind =]
theorem paramQuadWeight_apply (φ ω : ℝ) : paramQuadWeight φ ω = ω / Real.cos φ := by rfl

/-- Immersed-surface quadrature weight `W_j = σ_j · J_j`. -/
noncomputable def surfaceQuadWeight (φ ω J : ℝ) : ℝ := paramQuadWeight φ ω * J

/-- Definitional formula for `surfaceQuadWeight`. -/
theorem surfaceQuadWeight_def :
    surfaceQuadWeight = fun φ ω J ↦ paramQuadWeight φ ω * J := by rfl

@[simp, grind =]
theorem surfaceQuadWeight_apply (φ ω J : ℝ) :
    surfaceQuadWeight φ ω J = paramQuadWeight φ ω * J := by rfl

/-- Away from the poles (`cos φ ≠ 0`), `surfaceQuadWeight φ ω (cos φ) = ω`. -/
theorem surfaceQuadWeight_sphere {φ ω : ℝ} (hcos : Real.cos φ ≠ 0) :
    surfaceQuadWeight φ ω (Real.cos φ) = ω := by
  rw [surfaceQuadWeight_apply, paramQuadWeight_apply, div_mul_cancel₀ _ hcos]

/-- Pullback identity on `-(π/2) < p 1 < π/2`: combining `paramQuadWeight` with
`ParametricSurface.surfaceAreaElement sphereParamVec p` recovers `ω`. -/
theorem surfaceQuadWeight_sphereParamVec {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p 1 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (ω : ℝ) :
    surfaceQuadWeight (p 1) ω (ParametricSurface.surfaceAreaElement sphereParamVec p) = ω := by
  rw [surfaceAreaElement_sphereParamVec_of_mem_Ioo hp]
  exact surfaceQuadWeight_sphere (Real.cos_pos_of_mem_Ioo hp).ne'

end SphericalParam

/-! ### 2. Bauer Spiral and Endothelium Spiral Node Sets -/

section Spirals

/-- Real modulo function `modulo(a, b) = a - b * ⌊a / b⌋`. -/
noncomputable def realMod (a b : ℝ) : ℝ := a - b * (⌊a / b⌋ : ℝ)

/-- Definitional formula for `realMod`. -/
theorem realMod_def : realMod = fun a b ↦ a - b * (⌊a / b⌋ : ℝ) := by rfl

@[simp, grind =]
theorem realMod_apply (a b : ℝ) : realMod a b = a - b * (⌊a / b⌋ : ℝ) := by rfl

/-- For `0 < b`, `0 ≤ realMod a b`. -/
theorem realMod_nonneg {a b : ℝ} (hb : 0 < b) : 0 ≤ realMod a b := by
  rw [realMod_apply, sub_nonneg]; exact (le_div_iff₀' hb).mp (Int.floor_le (a / b))

/-- For `0 < b`, `realMod a b < b`. -/
theorem realMod_lt {a b : ℝ} (hb : 0 < b) : realMod a b < b := by
  rw [realMod_apply, sub_lt_iff_lt_add']
  have hlt : a < b * ((⌊a / b⌋ : ℝ) + 1) := (div_lt_iff₀' hb).mp (Int.lt_floor_add_one (a / b))
  linarith

/-- For `0 < b`, `realMod a b ∈ [0, b)`. -/
theorem realMod_mem_Ico {a b : ℝ} (hb : 0 < b) : realMod a b ∈ Set.Ico 0 b :=
  ⟨realMod_nonneg hb, realMod_lt hb⟩

/-- Latitude angle `φ_k = arcsin (-1 + (2k + 1) / n)` of the `k`-th Bauer spiral node.
Here `k : Fin n` is `0`-indexed, so `2 * (k : ℝ) + 1` matches `2 * k₁ - 1` for the `1`-indexed
node index `k₁ = (k : ℕ) + 1 ∈ {1, ..., n}`. -/
noncomputable def bauerPhi (n : ℕ) (k : Fin n) : ℝ :=
  Real.arcsin (-1 + (2 * (k.1 : ℝ) + 1) / (n : ℝ))

/-- Definitional formula for `bauerPhi`. -/
theorem bauerPhi_def (n : ℕ) :
    bauerPhi n = fun k : Fin n ↦ Real.arcsin (-1 + (2 * (k.1 : ℝ) + 1) / (n : ℝ)) := by rfl

@[simp, grind =]
theorem bauerPhi_apply (n : ℕ) (k : Fin n) :
    bauerPhi n k = Real.arcsin (-1 + (2 * (k.1 : ℝ) + 1) / (n : ℝ)) := by rfl

/-- Azimuthal angle `θ_k = realMod (√(nπ) φ_k + π, 2π) - π` of the `k`-th Bauer spiral node. -/
noncomputable def bauerTheta (n : ℕ) (k : Fin n) : ℝ :=
  realMod (Real.sqrt ((n : ℝ) * Real.pi) * bauerPhi n k + Real.pi) (2 * Real.pi) - Real.pi

/-- Definitional formula for `bauerTheta`. -/
theorem bauerTheta_def (n : ℕ) :
    bauerTheta n = fun k : Fin n ↦
      realMod (Real.sqrt ((n : ℝ) * Real.pi) * bauerPhi n k + Real.pi) (2 * Real.pi) -
        Real.pi := by rfl

@[simp, grind =]
theorem bauerTheta_apply (n : ℕ) (k : Fin n) :
    bauerTheta n k =
      realMod (Real.sqrt ((n : ℝ) * Real.pi) * bauerPhi n k + Real.pi) (2 * Real.pi) -
        Real.pi := by rfl

/-- Cartesian position on $S^2$ of the `k`-th Bauer spiral node (`k : Fin n`, `0`-indexed so that
`2 * (k : ℝ) + 1` in `bauerPhi` matches `2 * k₁ - 1` for `1`-indexed `k₁ = (k : ℕ) + 1`). -/
noncomputable def bauerPoint (n : ℕ) (k : Fin n) : EuclideanSpace ℝ (Fin 3) :=
  sphereParam (bauerTheta n k) (bauerPhi n k)

/-- Definitional formula for `bauerPoint`. -/
theorem bauerPoint_def (n : ℕ) :
    bauerPoint n = fun k : Fin n ↦ sphereParam (bauerTheta n k) (bauerPhi n k) := by rfl

@[simp, grind =]
theorem bauerPoint_apply (n : ℕ) (k : Fin n) :
    bauerPoint n k = sphereParam (bauerTheta n k) (bauerPhi n k) := by rfl

private lemma bauerArg_mem_Ioo (n : ℕ) (k : Fin n) :
    -1 + (2 * (k.1 : ℝ) + 1) / (n : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt k.isLt)
  have hk1 : (k.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast k.isLt
  have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg k.1
  have hpos : 0 < (2 * (k.1 : ℝ) + 1) / (n : ℝ) := div_pos (by linarith) hn
  have hlt2 : (2 * (k.1 : ℝ) + 1) / (n : ℝ) < 2 := (div_lt_iff₀ hn).mpr (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- Every Bauer spiral latitude `bauerPhi n k` lies strictly in `(-(π/2), π/2)`. -/
theorem bauerPhi_mem_Ioo (n : ℕ) (k : Fin n) :
    bauerPhi n k ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have harg := bauerArg_mem_Ioo n k
  rw [bauerPhi_apply]
  refine ⟨?_, ?_⟩
  · simpa [Real.arcsin_neg_one, neg_div] using Real.arcsin_lt_arcsin le_rfl harg.1 harg.2.le
  · simpa [Real.arcsin_one] using Real.arcsin_lt_arcsin harg.1.le harg.2 le_rfl

/-- Strict positivity `0 < Real.cos (bauerPhi n k)` (strict avoidance of both poles). -/
theorem cos_bauerPhi_pos (n : ℕ) (k : Fin n) : 0 < Real.cos (bauerPhi n k) :=
  Real.cos_pos_of_mem_Ioo (bauerPhi_mem_Ioo n k)

/-- Exact sine evaluation of `bauerPhi n k`. -/
theorem sin_bauerPhi (n : ℕ) (k : Fin n) :
    Real.sin (bauerPhi n k) = -1 + (2 * (k.1 : ℝ) + 1) / (n : ℝ) := by
  have harg := bauerArg_mem_Ioo n k
  rw [bauerPhi_apply]; exact Real.sin_arcsin harg.1.le harg.2.le

/-- Every Bauer spiral point lies on the unit sphere $S^2$. -/
theorem bauerPoint_mem_sphere (n : ℕ) (k : Fin n) :
    bauerPoint n k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  sphereParam_mem_sphere (bauerTheta n k) (bauerPhi n k)

/-- Every Bauer spiral node avoids both poles `(0, 0, ±1)`. -/
theorem bauerPoint_ne_poles (n : ℕ) (k : Fin n) :
    bauerPoint n k ≠ EuclideanSpace.single 2 1 ∧
      bauerPoint n k ≠ -(EuclideanSpace.single 2 1) := by
  have harg := bauerArg_mem_Ioo n k
  have hsin : (bauerPoint n k) 2 = -1 + (2 * (k.1 : ℝ) + 1) / (n : ℝ) := by
    rw [bauerPoint_apply, sphereParam_apply_two, sin_bauerPhi]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
    simp only [hsin, PiLp.single_apply, ↓reduceIte] at h2
    linarith [harg.2]
  · have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
    simp only [hsin, PiLp.neg_apply, PiLp.single_apply, ↓reduceIte] at h2
    linarith [harg.1]

/-- Every Bauer spiral azimuth `bauerTheta n k` lies in `[-π, π)`. -/
theorem bauerTheta_mem_Ico (n : ℕ) (k : Fin n) :
    bauerTheta n k ∈ Set.Ico (-Real.pi) Real.pi := by
  have hmod := realMod_mem_Ico
    (a := Real.sqrt ((n : ℝ) * Real.pi) * bauerPhi n k + Real.pi) Real.two_pi_pos
  rw [bauerTheta_apply]; exact ⟨by linarith [hmod.1], by linarith [hmod.2]⟩

/-- The Bauer spiral latitude sequence `k ↦ bauerPhi n k` is strictly increasing. -/
theorem strictMono_bauerPhi (n : ℕ) : StrictMono (bauerPhi n) := by
  intro j k hjk
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt k.isLt)
  have hjk_r : (j.1 : ℝ) < (k.1 : ℝ) := by exact_mod_cast hjk
  have hargj := bauerArg_mem_Ioo n j
  have hargk := bauerArg_mem_Ioo n k
  have hlt : -1 + (2 * (j.1 : ℝ) + 1) / (n : ℝ) < -1 + (2 * (k.1 : ℝ) + 1) / (n : ℝ) := by gcongr
  rw [bauerPhi_apply, bauerPhi_apply]
  exact Real.arcsin_lt_arcsin hargj.1.le hlt hargk.2.le

/-- All `n` Bauer spiral points `bauerPoint n` on $S^2$ are pairwise distinct. -/
theorem injective_bauerPoint (n : ℕ) : Function.Injective (bauerPoint n) := by
  intro j k hjk
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt k.isLt)
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hjk
  simp only [bauerPoint_apply, sphereParam_apply_two, sin_bauerPhi] at h2
  have hval : (j.1 : ℝ) = (k.1 : ℝ) := by
    have hdiv : (2 * (j.1 : ℝ) + 1) / (n : ℝ) = (2 * (k.1 : ℝ) + 1) / (n : ℝ) := by linarith
    have hmul := congrArg (· * (n : ℝ)) hdiv
    rw [div_mul_cancel₀ _ hn.ne', div_mul_cancel₀ _ hn.ne'] at hmul; linarith
  exact Fin.ext (by exact_mod_cast hval)

/-- Endothelium spiral parameter `φ_i = 2π i / N` (`0 ≤ i < N`). Here `i : Fin N` is `0`-indexed,
so `(i : ℝ)` matches `i₁ - 1` for the `1`-indexed node index `i₁ = (i : ℕ) + 1 ∈ {1, ..., N}`. -/
noncomputable def endoSpiralPhi (N : ℕ) (i : Fin N) : ℝ :=
  2 * Real.pi * (i.1 : ℝ) / (N : ℝ)

/-- Definitional formula for `endoSpiralPhi`. -/
theorem endoSpiralPhi_def (N : ℕ) :
    endoSpiralPhi N = fun i : Fin N ↦ 2 * Real.pi * (i.1 : ℝ) / (N : ℝ) := by rfl

@[simp, grind =]
theorem endoSpiralPhi_apply (N : ℕ) (i : Fin N) :
    endoSpiralPhi N i = 2 * Real.pi * (i.1 : ℝ) / (N : ℝ) := by rfl

/-- Endothelium spiral azimuthal parameter `θ_i = realMod (⌈√N⌉ φ_i, 2π)` (`i : Fin N`, `0`-indexed
so `(i : ℝ)` in `endoSpiralPhi` matches `i₁ - 1` for `1`-indexed `i₁ = (i : ℕ) + 1`). -/
noncomputable def endoSpiralTheta (N : ℕ) (i : Fin N) : ℝ :=
  realMod ((Nat.ceil (Real.sqrt (N : ℝ)) : ℝ) * endoSpiralPhi N i) (2 * Real.pi)

/-- Definitional formula for `endoSpiralTheta`. -/
theorem endoSpiralTheta_def (N : ℕ) :
    endoSpiralTheta N = fun i : Fin N ↦
      realMod ((Nat.ceil (Real.sqrt (N : ℝ)) : ℝ) * endoSpiralPhi N i) (2 * Real.pi) := by rfl

@[simp, grind =]
theorem endoSpiralTheta_apply (N : ℕ) (i : Fin N) :
    endoSpiralTheta N i =
      realMod ((Nat.ceil (Real.sqrt (N : ℝ)) : ℝ) * endoSpiralPhi N i) (2 * Real.pi) := by rfl

/-- Every endothelium spiral coordinate `endoSpiralPhi N i` lies in `[0, 2π)`. -/
theorem endoSpiralPhi_mem_Ico (N : ℕ) (i : Fin N) :
    endoSpiralPhi N i ∈ Set.Ico 0 (2 * Real.pi) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hi : (i.1 : ℝ) < (N : ℝ) := by exact_mod_cast i.isLt
  rw [endoSpiralPhi_apply]
  refine ⟨div_nonneg (by positivity) hN.le, (div_lt_iff₀ hN).mpr ?_⟩
  nlinarith [Real.pi_pos]

/-- Every endothelium spiral coordinate `endoSpiralTheta N i` lies in `[0, 2π)`. -/
theorem endoSpiralTheta_mem_Ico (N : ℕ) (i : Fin N) :
    endoSpiralTheta N i ∈ Set.Ico 0 (2 * Real.pi) := by
  rw [endoSpiralTheta_apply]; exact realMod_mem_Ico Real.two_pi_pos

/-- The endothelium spiral parameter sequence `i ↦ endoSpiralPhi N i` is strictly increasing. -/
theorem strictMono_endoSpiralPhi (N : ℕ) : StrictMono (endoSpiralPhi N) := by
  intro i j hij
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  have hij_r : (i.1 : ℝ) < (j.1 : ℝ) := by exact_mod_cast hij
  rw [endoSpiralPhi_apply, endoSpiralPhi_apply]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hij_r Real.two_pi_pos) hN

/-- All `N` endothelium spiral pairs `(endoSpiralTheta N i, endoSpiralPhi N i)` are distinct. -/
theorem injective_endoSpiral (N : ℕ) :
    Function.Injective (fun i : Fin N ↦ (endoSpiralTheta N i, endoSpiralPhi N i)) :=
  fun _ _ hij ↦ (strictMono_endoSpiralPhi N).injective (congrArg Prod.snd hij)

end Spirals

end Papers.arxiv_2108_09396
