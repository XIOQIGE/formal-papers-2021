module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Xu, "Fourier orthogonal series on a
   paraboloid", arXiv:2108.00247, https://arxiv.org/abs/2108.00247. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.SphericalBernstein
public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerKernel
public import PaperLib.Analysis.OrthogonalPolynomials.ZonalGegenbauer
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.RingTheory.Binomial
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Geometry, Polar Parametrization, and Measures on the Paraboloid Surface

This module formalizes the compact paraboloid of revolution
$\mathbb{V}_0^{d+1} = \{(x, t) \in \mathbb{R}^d \times \mathbb{R} : \|x\|^2 = t,\ 0 \le t \le 1\}$,
its spherical polar parametrization, unit direction map, raw surface measure, and normalized
probability measure $\varpi_{\beta,\gamma}(t)\,\mathrm{d}\sigma(x, t)$ (`main.tex:506--531`) of
Yuan Xu, *Fourier orthogonal series on a paraboloid* (`arXiv:2108.00247v1`), proved under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2108_00247.paraboloidSurface`, `Papers.arxiv_2108_00247.sphereArea`,
  `Papers.arxiv_2108_00247.paraboloidSurfaceWeight`,
  `Papers.arxiv_2108_00247.paraboloidSurfaceNormConst`,
  `Papers.arxiv_2108_00247.paraboloidSurfaceMap`,
  `Papers.arxiv_2108_00247.paraboloidSurfaceMk`,
  `Papers.arxiv_2108_00247.paraboloidSurfaceClamp`,
  `Papers.arxiv_2108_00247.surfaceUnitDir`,
  `Papers.arxiv_2108_00247.paraboloidSurfaceRawMeasure`, and
  `Papers.arxiv_2108_00247.paraboloidSurfaceMeasure`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2108_00247

open Finset MeasureTheory Metric Set TauCeti TauCeti.Probability
open scoped ENNReal Nat Polynomial RealInnerProductSpace Topology

/-! ## 1. Surface Geometry, Polar Parametrization, and Measures -/

/-- Compact paraboloid of revolution
`{(x, t) ∈ ℝ^d × ℝ | ‖x‖^2 = t ∧ 0 ≤ t ∧ t ≤ 1}`. -/
def paraboloidSurface (d : ℕ) : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  {p | ‖p.1‖ ^ 2 = p.2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1}

/-- Definitional unfolding of `paraboloidSurface`. -/
theorem paraboloidSurface_def (d : ℕ) :
    paraboloidSurface d = {p | ‖p.1‖ ^ 2 = p.2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1} := by rfl

@[simp]
theorem mem_paraboloidSurface_iff {d : ℕ} {p : EuclideanSpace ℝ (Fin d) × ℝ} :
    p ∈ paraboloidSurface d ↔ ‖p.1‖ ^ 2 = p.2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  rw [paraboloidSurface_def]; rfl

@[simp]
theorem paraboloidSurface_norm_sq (d : ℕ) (p : paraboloidSurface d) : ‖p.1.1‖ ^ 2 = p.1.2 :=
  (mem_paraboloidSurface_iff.mp p.2).1

theorem paraboloidSurface_norm (d : ℕ) (p : paraboloidSurface d) : ‖p.1.1‖ = Real.sqrt p.1.2 := by
  rw [← paraboloidSurface_norm_sq d p, Real.sqrt_sq (norm_nonneg _)]

theorem paraboloidSurface_snd_nonneg (d : ℕ) (p : paraboloidSurface d) : 0 ≤ p.1.2 :=
  (mem_paraboloidSurface_iff.mp p.2).2.1

theorem paraboloidSurface_snd_le_one (d : ℕ) (p : paraboloidSurface d) : p.1.2 ≤ 1 :=
  (mem_paraboloidSurface_iff.mp p.2).2.2

theorem paraboloidSurface_snd_mem_Icc (d : ℕ) (p : paraboloidSurface d) :
    p.1.2 ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨paraboloidSurface_snd_nonneg d p, paraboloidSurface_snd_le_one d p⟩

/-- Compactness of `paraboloidSurface d` in `EuclideanSpace ℝ (Fin d) × ℝ`. -/
theorem isCompact_paraboloidSurface (d : ℕ) : IsCompact (paraboloidSurface d) := by
  have hsub : paraboloidSurface d ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨x, t⟩ hxt; obtain ⟨hx, ht0, ht1⟩ := mem_paraboloidSurface_iff.mp hxt
    exact ⟨mem_closedBall_zero_iff.mpr (by nlinarith [norm_nonneg x]), ht0, ht1⟩
  have hclosed : IsClosed (paraboloidSurface d) := by
    rw [paraboloidSurface_def]
    exact (isClosed_eq (by fun_prop) continuous_snd).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  exact ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).prod
    isCompact_Icc).of_isClosed_subset hclosed hsub

/-- Compactness instance on the subtype `↥(paraboloidSurface d)`. -/
instance instCompactSpaceParaboloidSurface (d : ℕ) : CompactSpace ↥(paraboloidSurface d) :=
  isCompact_iff_compactSpace.mp (isCompact_paraboloidSurface d)

/-- The paraboloid surface is nonempty, containing the vertex `(0, 0)`. -/
theorem paraboloidSurface_nonempty (d : ℕ) : (paraboloidSurface d).Nonempty := ⟨(0, 0), by simp⟩

/-- Nonemptiness instance on the subtype `↥(paraboloidSurface d)`. -/
instance instNonemptyParaboloidSurface (d : ℕ) : Nonempty ↥(paraboloidSurface d) :=
  (paraboloidSurface_nonempty d).to_subtype

/-- Surface area `2 * π ^ (d / 2) / Γ(d / 2)` of the Euclidean unit sphere in `ℝ^d`. -/
def sphereArea (d : ℕ) : ℝ := 2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)

/-- Definitional unfolding of `sphereArea`. -/
theorem sphereArea_def (d : ℕ) :
    sphereArea d = 2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) := by rfl

/-- Strict positivity of `sphereArea d` for `1 ≤ d`. -/
theorem sphereArea_pos {d : ℕ} (hd : 1 ≤ d) : 0 < sphereArea d := by
  rw [sphereArea_def, ← MvPolynomial.sphereSurfaceArea_def]
  exact MvPolynomial.sphereSurfaceArea_pos hd

/-- Weight function `t ^ β * (1 - t) ^ γ` on the vertical height coordinate of the paraboloid. -/
def paraboloidSurfaceWeight (β γ : ℝ) (t : ℝ) : ℝ := t ^ β * (1 - t) ^ γ

/-- Definitional unfolding of `paraboloidSurfaceWeight`. -/
theorem paraboloidSurfaceWeight_def (β γ : ℝ) :
    paraboloidSurfaceWeight β γ = fun t ↦ t ^ β * (1 - t) ^ γ := by rfl

@[simp]
theorem paraboloidSurfaceWeight_apply (β γ t : ℝ) :
    paraboloidSurfaceWeight β γ t = t ^ β * (1 - t) ^ γ := by rfl

/-- Probability normalization constant `(sphereArea d)⁻¹ * jacobiBetaConst (β + (d - 1) / 2) γ`. -/
def paraboloidSurfaceNormConst (d : ℕ) (β γ : ℝ) : ℝ :=
  (sphereArea d)⁻¹ * Polynomial.jacobiBetaConst (β + ((d : ℝ) - 1) / 2) γ

/-- Definitional unfolding of `paraboloidSurfaceNormConst`. -/
theorem paraboloidSurfaceNormConst_def (d : ℕ) (β γ : ℝ) :
    paraboloidSurfaceNormConst d β γ =
      (sphereArea d)⁻¹ * Polynomial.jacobiBetaConst (β + ((d : ℝ) - 1) / 2) γ := by rfl

/-- Strict positivity of `paraboloidSurfaceNormConst d β γ` for `1 ≤ d`,
`-(((d : ℝ) + 1) / 2) < β`, and `-1 < γ`. -/
theorem paraboloidSurfaceNormConst_pos {d : ℕ} (hd : 1 ≤ d) {β γ : ℝ}
    (hβ : -(((d : ℝ) + 1) / 2) < β) (hγ : -1 < γ) :
    0 < paraboloidSurfaceNormConst d β γ := by
  rw [paraboloidSurfaceNormConst_def]
  exact mul_pos (inv_pos.mpr (sphereArea_pos hd)) (Polynomial.jacobiBetaConst_pos (by linarith) hγ)

/-- Integral characterization of `paraboloidSurfaceNormConst d β γ` on `[0, 1]`. -/
theorem paraboloidSurfaceNormConst_eq_inv_integral {d : ℕ} {β γ : ℝ}
    (hβ : -(((d : ℝ) + 1) / 2) < β) (hγ : -1 < γ) :
    paraboloidSurfaceNormConst d β γ =
      (sphereArea d)⁻¹ *
        (∫ t in (0 : ℝ)..1, t ^ (((d : ℝ) - 1) / 2) * paraboloidSurfaceWeight β γ t)⁻¹ := by
  rw [paraboloidSurfaceNormConst_def]; congr 1
  have hint : (∫ t in (0 : ℝ)..1, t ^ (((d : ℝ) - 1) / 2) * paraboloidSurfaceWeight β γ t) =
      ∫ t in (0 : ℝ)..1, t ^ (β + ((d : ℝ) - 1) / 2) * (1 - t) ^ γ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with t _ ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    rw [paraboloidSurfaceWeight_apply, ← mul_assoc, ← Real.rpow_add ht.1, add_comm]
  rw [hint, Polynomial.intervalIntegral_rpow_one_sub_rpow (by linarith) hγ, inv_inv]

/-- Polar parametrization `(ξ, t) ↦ (√t • ξ, t)` into `ℝ^d × ℝ`. -/
def paraboloidSurfaceMap (d : ℕ) (ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) × ℝ :=
  (Real.sqrt t • (ξ : EuclideanSpace ℝ (Fin d)), t)

/-- Definitional unfolding of `paraboloidSurfaceMap`. -/
theorem paraboloidSurfaceMap_def (d : ℕ) (ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ) :
    paraboloidSurfaceMap d ξ t = (Real.sqrt t • (ξ : EuclideanSpace ℝ (Fin d)), t) := by rfl

@[simp]
theorem paraboloidSurfaceMap_apply (d : ℕ) (ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ) :
    paraboloidSurfaceMap d ξ t = (Real.sqrt t • (ξ : EuclideanSpace ℝ (Fin d)), t) := by rfl

/-- `paraboloidSurfaceMap d ξ t` lies on `paraboloidSurface d` for every `t ∈ [0, 1]`. -/
theorem paraboloidSurfaceMap_mem (d : ℕ) (ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : paraboloidSurfaceMap d ξ t ∈ paraboloidSurface d := by
  rw [mem_paraboloidSurface_iff, paraboloidSurfaceMap_apply, norm_smul, norm_eq_of_mem_sphere ξ,
    mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg t), Real.sq_sqrt ht.1]
  exact ⟨rfl, ht.1, ht.2⟩

/-- Polar constructor into the subtype `↥(paraboloidSurface d)` for `t ∈ [0, 1]`. -/
def paraboloidSurfaceMk (d : ℕ) (ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : paraboloidSurface d :=
  ⟨paraboloidSurfaceMap d ξ t, paraboloidSurfaceMap_mem d ξ ht⟩

/-- Definitional unfolding of `paraboloidSurfaceMk`. -/
theorem paraboloidSurfaceMk_def (d : ℕ) (ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    paraboloidSurfaceMk d ξ t ht = ⟨paraboloidSurfaceMap d ξ t, paraboloidSurfaceMap_mem d ξ ht⟩ :=
  by rfl

@[simp]
theorem coe_paraboloidSurfaceMk (d : ℕ) (ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (paraboloidSurfaceMk d ξ t ht : EuclideanSpace ℝ (Fin d) × ℝ) = paraboloidSurfaceMap d ξ t :=
  by rfl

/-- Clamped polar map `sphere 0 1 → ℝ → paraboloidSurface d` agreeing with `paraboloidSurfaceMk`
on `[0, 1]` and globally continuous on `sphere 0 1 × ℝ`. -/
def paraboloidSurfaceClamp (d : ℕ) (ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ) :
    paraboloidSurface d :=
  paraboloidSurfaceMk d ξ (max 0 (min t 1)) ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

/-- Definitional unfolding of `paraboloidSurfaceClamp`. -/
theorem paraboloidSurfaceClamp_def (d : ℕ) (ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ) :
    paraboloidSurfaceClamp d ξ t = paraboloidSurfaceMk d ξ (max 0 (min t 1))
      ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩ := by rfl

@[simp]
theorem paraboloidSurfaceClamp_of_mem_Icc (d : ℕ) (ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    paraboloidSurfaceClamp d ξ t = paraboloidSurfaceMk d ξ t ht := by
  ext1; simp [paraboloidSurfaceClamp_def, min_eq_left ht.2, max_eq_right ht.1]

theorem continuous_paraboloidSurfaceClamp (d : ℕ) :
    Continuous (fun q : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ ↦
      paraboloidSurfaceClamp d q.1 q.2) := by
  refine Continuous.subtype_mk ?_ _; simp only [paraboloidSurfaceMap_apply]; fun_prop

/-- Unit spherical direction `x / √t ∈ S^{d - 1}` of `p = (x, t) ∈ paraboloidSurface d`
(`1 ≤ d`), sending the vertex `t = 0` to the first standard basis vector. -/
def surfaceUnitDir (d : ℕ) (hd : 1 ≤ d) (p : paraboloidSurface d) :
    sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  if hp : p.1.2 = 0 then
    ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
  else
    ⟨(Real.sqrt p.1.2)⁻¹ • p.1.1, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_nonneg (Real.sqrt_nonneg _), paraboloidSurface_norm]
      exact inv_mul_cancel₀
        (Real.sqrt_pos.mpr (lt_of_le_of_ne (paraboloidSurface_snd_nonneg d p) (Ne.symm hp))).ne'⟩

/-- Definitional unfolding of `surfaceUnitDir`. -/
theorem surfaceUnitDir_def (d : ℕ) (hd : 1 ≤ d) (p : paraboloidSurface d) :
    (surfaceUnitDir d hd p : EuclideanSpace ℝ (Fin d)) =
      if p.1.2 = 0 then EuclideanSpace.single ⟨0, by omega⟩ 1
      else (Real.sqrt p.1.2)⁻¹ • p.1.1 := by
  rw [surfaceUnitDir]; split_ifs <;> rfl

@[simp]
theorem sqrt_smul_surfaceUnitDir (d : ℕ) (hd : 1 ≤ d) (p : paraboloidSurface d) :
    Real.sqrt p.1.2 • (surfaceUnitDir d hd p : EuclideanSpace ℝ (Fin d)) = p.1.1 := by
  rw [surfaceUnitDir_def]; split_ifs with hp
  · have hx : ‖p.1.1‖ ^ 2 = 0 := (paraboloidSurface_norm_sq d p).trans hp
    rw [hp, Real.sqrt_zero, zero_smul]; exact (norm_eq_zero.mp (sq_eq_zero_iff.mp hx)).symm
  · rw [smul_smul, mul_inv_cancel₀
      (Real.sqrt_pos.mpr (lt_of_le_of_ne (paraboloidSurface_snd_nonneg d p) (Ne.symm hp))).ne',
      one_smul]

@[simp]
theorem surfaceUnitDir_paraboloidSurfaceMk (d : ℕ) (hd : 1 ≤ d)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (ht0 : 0 < t) :
    surfaceUnitDir d hd (paraboloidSurfaceMk d ξ t ht) = ξ := by
  ext1
  rw [surfaceUnitDir_def, coe_paraboloidSurfaceMk, paraboloidSurfaceMap_apply,
    ite_eq_right_iff.mpr (fun h ↦ (ht0.ne' h).elim), smul_smul,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr ht0).ne', one_smul]

@[simp]
theorem paraboloidSurfaceMk_surfaceUnitDir (d : ℕ) (hd : 1 ≤ d) (p : paraboloidSurface d) :
    paraboloidSurfaceMk d (surfaceUnitDir d hd p) p.1.2 (paraboloidSurface_snd_mem_Icc d p) = p :=
  Subtype.ext (Prod.ext (sqrt_smul_surfaceUnitDir d hd p) rfl)

/-- Unweighted surface measure `dσ(x, t) = t ^ ((d - 1) / 2) dσ_S(ξ) dt` on
`paraboloidSurface d`. -/
def paraboloidSurfaceRawMeasure (d : ℕ) : Measure ↥(paraboloidSurface d) :=
  Measure.map (fun q : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ ↦
      paraboloidSurfaceClamp d q.1 q.2)
    ((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod
      (((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)).withDensity
        fun t ↦ ENNReal.ofReal (sphereArea d * t ^ (((d : ℝ) - 1) / 2))))

/-- Definitional unfolding of `paraboloidSurfaceRawMeasure`. -/
theorem paraboloidSurfaceRawMeasure_def (d : ℕ) :
    paraboloidSurfaceRawMeasure d =
      Measure.map (fun q : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ ↦
          paraboloidSurfaceClamp d q.1 q.2)
        ((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod
          (((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)).withDensity
            fun t ↦ ENNReal.ofReal (sphereArea d * t ^ (((d : ℝ) - 1) / 2)))) := by rfl

/-- Probability-normalized weighted measure on `paraboloidSurface d` associated to
`paraboloidSurfaceWeight β γ`. -/
def paraboloidSurfaceMeasure (d : ℕ) (β γ : ℝ) : Measure ↥(paraboloidSurface d) :=
  Measure.map (fun q : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ ↦
      paraboloidSurfaceClamp d q.1 q.2)
    ((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod
      (((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)).withDensity fun t ↦
        ENNReal.ofReal (Polynomial.jacobiBetaConst (β + ((d : ℝ) - 1) / 2) γ *
          (t ^ (β + ((d : ℝ) - 1) / 2) * (1 - t) ^ γ))))

/-- Definitional unfolding of `paraboloidSurfaceMeasure`. -/
theorem paraboloidSurfaceMeasure_def (d : ℕ) (β γ : ℝ) :
    paraboloidSurfaceMeasure d β γ =
      Measure.map (fun q : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ ↦
          paraboloidSurfaceClamp d q.1 q.2)
        ((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod
          (((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)).withDensity fun t ↦
            ENNReal.ofReal (Polynomial.jacobiBetaConst (β + ((d : ℝ) - 1) / 2) γ *
              (t ^ (β + ((d : ℝ) - 1) / 2) * (1 - t) ^ γ)))) := by rfl

private lemma radial_beta_lintegral_univ {α γ : ℝ} (hα : -1 < α) (hγ : -1 < γ) :
    ∫⁻ t in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (Polynomial.jacobiBetaConst α γ * (t ^ α * (1 - t) ^ γ)) = 1 := by
  have hc_pos := Polynomial.jacobiBetaConst_pos hα hγ
  have hint_iv : IntervalIntegrable (fun t : ℝ ↦ t ^ α * (1 - t) ^ γ) volume 0 1 := by
    by_contra hni; have h := Polynomial.intervalIntegral_rpow_one_sub_rpow hα hγ
    rw [intervalIntegral.integral_undef hni] at h; exact (inv_ne_zero hc_pos.ne') h.symm
  have hint_on : IntegrableOn (fun t : ℝ ↦ Polynomial.jacobiBetaConst α γ * (t ^ α * (1 - t) ^ γ))
      (Set.Ioo (0 : ℝ) 1) volume := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]; exact hint_iv.const_mul _
  have hnonneg : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)]
      fun t : ℝ ↦ Polynomial.jacobiBetaConst α γ * (t ^ α * (1 - t) ^ γ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg hc_pos.le
      (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _))
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnonneg, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    Polynomial.intervalIntegral_rpow_one_sub_rpow hα hγ, mul_inv_cancel₀ hc_pos.ne',
    ENNReal.ofReal_one]

private lemma isFiniteMeasure_rawRadial (d : ℕ) (hd : 1 ≤ d) :
    IsFiniteMeasure (((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)).withDensity
      fun t ↦ ENNReal.ofReal (sphereArea d * t ^ (((d : ℝ) - 1) / 2))) := by
  have hα : (-1 : ℝ) < ((d : ℝ) - 1) / 2 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  refine ⟨?_⟩; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h1 := radial_beta_lintegral_univ hα (γ := 0) (by norm_num)
  have hc := (Polynomial.jacobiBetaConst_pos hα (β := 0) (by norm_num)).ne'
  have heq : (∫⁻ t in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (sphereArea d * t ^ (((d : ℝ) - 1) / 2))) =
      ENNReal.ofReal (sphereArea d / Polynomial.jacobiBetaConst (((d : ℝ) - 1) / 2) 0) *
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal
          (Polynomial.jacobiBetaConst (((d : ℝ) - 1) / 2) 0 *
            (t ^ (((d : ℝ) - 1) / 2) * (1 - t) ^ (0 : ℝ))) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [← ENNReal.ofReal_mul (div_nonneg (sphereArea_pos hd).le
      (Polynomial.jacobiBetaConst_pos hα (by norm_num)).le)]
    congr 1; rw [Real.rpow_zero, mul_one]; field_simp [hc]
  rw [heq, h1, mul_one]; exact ENNReal.ofReal_lt_top

/-- `paraboloidSurfaceRawMeasure d` is a finite measure in every dimension `d`. -/
instance instIsFiniteMeasureParaboloidSurfaceRawMeasure (d : ℕ) :
    IsFiniteMeasure (paraboloidSurfaceRawMeasure d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : Subsingleton (EuclideanSpace ℝ (Fin 0)) := inferInstance
    have hzero : uniformSphereMeasure (EuclideanSpace ℝ (Fin 0)) = 0 := Subsingleton.elim _ _
    rw [paraboloidSurfaceRawMeasure_def, hzero, Measure.zero_prod, Measure.map_zero]; infer_instance
  · have := isFiniteMeasure_rawRadial d hd
    rw [paraboloidSurfaceRawMeasure_def]; exact Measure.isFiniteMeasure_map _ _

/-- `paraboloidSurfaceMeasure d β γ` is a finite measure whenever `-(((d : ℝ) + 1) / 2) < β`
and `-1 < γ`. -/
theorem isFiniteMeasure_paraboloidSurfaceMeasure {d : ℕ} {β γ : ℝ}
    (hβ : -(((d : ℝ) + 1) / 2) < β) (hγ : -1 < γ) :
    IsFiniteMeasure (paraboloidSurfaceMeasure d β γ) := by
  have : IsProbabilityMeasure (((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)).withDensity
      fun t ↦ ENNReal.ofReal (Polynomial.jacobiBetaConst (β + ((d : ℝ) - 1) / 2) γ *
        (t ^ (β + ((d : ℝ) - 1) / 2) * (1 - t) ^ γ))) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact radial_beta_lintegral_univ (by linarith) hγ⟩
  rw [paraboloidSurfaceMeasure_def]; exact Measure.isFiniteMeasure_map _ _

/-- `paraboloidSurfaceMeasure d β γ` is a probability measure for `2 ≤ d`,
`-(((d : ℝ) + 1) / 2) < β`, and `-1 < γ`. -/
theorem isProbabilityMeasure_paraboloidSurfaceMeasure {d : ℕ} (hd : 2 ≤ d) {β γ : ℝ}
    (hβ : -(((d : ℝ) + 1) / 2) < β) (hγ : -1 < γ) :
    IsProbabilityMeasure (paraboloidSurfaceMeasure d β γ) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  have : IsProbabilityMeasure (((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)).withDensity
      fun t ↦ ENNReal.ofReal (Polynomial.jacobiBetaConst (β + ((d : ℝ) - 1) / 2) γ *
        (t ^ (β + ((d : ℝ) - 1) / 2) * (1 - t) ^ γ))) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact radial_beta_lintegral_univ (by linarith) hγ⟩
  refine ⟨?_⟩
  rw [paraboloidSurfaceMeasure_def,
    Measure.map_apply (continuous_paraboloidSurfaceClamp d).measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- Equivalence between `paraboloidSurfaceMeasure` and `paraboloidSurfaceRawMeasure` weighted by
`paraboloidSurfaceNormConst d β γ * paraboloidSurfaceWeight β γ p.1.2`. -/
theorem paraboloidSurfaceMeasure_eq_withDensity_rawMeasure {d : ℕ} (hd : 1 ≤ d) {β γ : ℝ}
    (hβ : -(((d : ℝ) + 1) / 2) < β) (hγ : -1 < γ) :
    paraboloidSurfaceMeasure d β γ =
      (paraboloidSurfaceRawMeasure d).withDensity fun p ↦
        ENNReal.ofReal (paraboloidSurfaceNormConst d β γ * paraboloidSurfaceWeight β γ p.1.2) := by
  let Φ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ → paraboloidSurface d :=
    fun q ↦ paraboloidSurfaceClamp d q.1 q.2
  have hΦ : Measurable Φ := (continuous_paraboloidSurfaceClamp d).measurable
  let w : paraboloidSurface d → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (paraboloidSurfaceNormConst d β γ * (p.1.2 ^ β * (1 - p.1.2) ^ γ))
  have hw : Measurable w := by fun_prop
  have hw_eq : (fun p : paraboloidSurface d ↦ ENNReal.ofReal
      (paraboloidSurfaceNormConst d β γ * paraboloidSurfaceWeight β γ p.1.2)) = w := by
    ext p; simp [w]
  rw [hw_eq]
  let ν₁ := ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)).withDensity fun t ↦
    ENNReal.ofReal (Polynomial.jacobiBetaConst (β + ((d : ℝ) - 1) / 2) γ *
      (t ^ (β + ((d : ℝ) - 1) / 2) * (1 - t) ^ γ))
  let ν₀ := ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)).withDensity fun t ↦
    ENNReal.ofReal (sphereArea d * t ^ (((d : ℝ) - 1) / 2))
  have : IsFiniteMeasure ν₁ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (radial_beta_lintegral_univ (by linarith) hγ).trans_lt ENNReal.one_lt_top⟩
  have : IsFiniteMeasure ν₀ := isFiniteMeasure_rawRadial d hd
  have hprod_eq : (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ν₁ =
      ((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ν₀).withDensity (w ∘ Φ) := by
    refine Measure.prod_eq fun A B hA hB ↦ ?_
    rw [withDensity_apply _ (hA.prod hB), ← lintegral_indicator (hA.prod hB),
      lintegral_prod _ ((hw.comp hΦ).indicator (hA.prod hB)).aemeasurable]
    have hB_eq : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (∫⁻ t, (A ×ˢ B).indicator (w ∘ Φ) (ξ, t) ∂ν₀) = A.indicator (fun _ ↦ ν₁ B) ξ := by
      intro ξ; by_cases hξ : ξ ∈ A
      · have hslice_m : Measurable fun t : ℝ ↦ B.indicator (fun t ↦ w (Φ (ξ, t))) t :=
          ((hw.comp hΦ).comp (measurable_const.prodMk measurable_id)).indicator hB
        have hslice_eq : (fun t : ℝ ↦ (A ×ˢ B).indicator (w ∘ Φ) (ξ, t)) =
            B.indicator (fun t ↦ w (Φ (ξ, t))) := by
          ext t; by_cases htB : t ∈ B <;> simp [hξ, htB]
        rw [Set.indicator_of_mem hξ, withDensity_apply _ hB, hslice_eq,
          lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hslice_m,
          ← lintegral_indicator hB]
        refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        have hΦt : (Φ (ξ, t)).1.2 = t :=
          congrArg (fun p : paraboloidSurface d ↦ p.1.2)
            (paraboloidSurfaceClamp_of_mem_Icc d ξ ⟨ht.1.le, ht.2.le⟩)
        by_cases htB : t ∈ B
        · simp only [Set.indicator_of_mem htB, Pi.mul_apply, w, hΦt]
          rw [← ENNReal.ofReal_mul (mul_nonneg (sphereArea_pos hd).le
            (Real.rpow_nonneg ht.1.le _)), paraboloidSurfaceNormConst_def]
          congr 1; have hsa := (sphereArea_pos hd).ne'
          calc sphereArea d * t ^ (((d : ℝ) - 1) / 2) *
                ((sphereArea d)⁻¹ * Polynomial.jacobiBetaConst (β + ((d : ℝ) - 1) / 2) γ *
                  (t ^ β * (1 - t) ^ γ))
              = (sphereArea d * (sphereArea d)⁻¹) *
                  Polynomial.jacobiBetaConst (β + ((d : ℝ) - 1) / 2) γ *
                  ((t ^ β * t ^ (((d : ℝ) - 1) / 2)) * (1 - t) ^ γ) := by ring
            _ = _ := by rw [mul_inv_cancel₀ hsa, one_mul, ← Real.rpow_add ht.1]
        · simp [htB]
      · simp [hξ]
    simp_rw [hB_eq]; rw [lintegral_indicator_const hA, mul_comm]
  ext s hs
  rw [withDensity_apply _ hs, ← lintegral_indicator hs, paraboloidSurfaceRawMeasure_def,
    paraboloidSurfaceMeasure_def]
  change (Measure.map Φ ((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ν₁)) s =
    ∫⁻ p, s.indicator w p ∂Measure.map Φ ((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ν₀)
  rw [Measure.map_apply hΦ hs, lintegral_map (hw.indicator hs) hΦ, hprod_eq,
    withDensity_apply _ (hΦ hs), ← lintegral_indicator (hΦ hs)]
  refine lintegral_congr fun q ↦ ?_
  by_cases hq : Φ q ∈ s <;> simp [hq]

/-- Slice formula for the unweighted surface measure `paraboloidSurfaceRawMeasure d` (`1 ≤ d`)
in terms of the Euclidean sphere measure `volume.toSphere`. -/
theorem integral_paraboloidSurfaceRawMeasure_eq_toSphere {d : ℕ} (hd : 1 ≤ d)
    {f : paraboloidSurface d → ℝ} (hf : Integrable f (paraboloidSurfaceRawMeasure d)) :
    ∫ p, f p ∂(paraboloidSurfaceRawMeasure d) =
      ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (((d : ℝ) - 1) / 2) *
        ∫ ξ, f (paraboloidSurfaceClamp d ξ t)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
  let Φ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ → paraboloidSurface d :=
    fun q ↦ paraboloidSurfaceClamp d q.1 q.2
  have hΦ : Measurable Φ := (continuous_paraboloidSurfaceClamp d).measurable
  let ν := ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)).withDensity
    fun t ↦ ENNReal.ofReal (sphereArea d * t ^ (((d : ℝ) - 1) / 2))
  have : IsFiniteMeasure ν := isFiniteMeasure_rawRadial d hd
  have hf_map : Integrable f (Measure.map Φ
      ((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ν)) := by
    rwa [← paraboloidSurfaceRawMeasure_def]
  have hf_prod : Integrable (f ∘ Φ) ((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ν) :=
    (integrable_map_measure hf_map.aestronglyMeasurable hΦ.aemeasurable).mp hf_map
  rw [paraboloidSurfaceRawMeasure_def]
  change ∫ p, f p ∂Measure.map Φ ((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ν) = _
  rw [integral_map hΦ.aemeasurable hf_map.aestronglyMeasurable]
  change ∫ q, (f ∘ Φ) q ∂((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ν) = _
  rw [integral_prod_symm _ hf_prod]; dsimp only [ν]
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [ENNReal.toReal_ofReal (mul_nonneg (sphereArea_pos hd).le (Real.rpow_nonneg ht.1.le _)),
    smul_eq_mul, MvPolynomial.toSphere_eq_smul_uniformSphereMeasure hd, integral_smul_measure,
    ENNReal.toReal_ofReal (MvPolynomial.sphereSurfaceArea_pos hd).le, smul_eq_mul,
    sphereArea_def, ← MvPolynomial.sphereSurfaceArea_def]
  dsimp only [Function.comp_apply, Φ]; ring

/-- Weighted raw-measure equivalence for `paraboloidSurfaceMeasure d β γ`. -/
theorem integral_paraboloidSurfaceMeasure_eq_rawMeasure {d : ℕ} (hd : 1 ≤ d) {β γ : ℝ}
    (hβ : -(((d : ℝ) + 1) / 2) < β) (hγ : -1 < γ) (f : paraboloidSurface d → ℝ) :
    ∫ p, f p ∂(paraboloidSurfaceMeasure d β γ) =
      paraboloidSurfaceNormConst d β γ *
        ∫ p, f p * paraboloidSurfaceWeight β γ p.1.2 ∂(paraboloidSurfaceRawMeasure d) := by
  have hw_m : Measurable fun p : paraboloidSurface d ↦
      ENNReal.ofReal (paraboloidSurfaceNormConst d β γ * paraboloidSurfaceWeight β γ p.1.2) := by
    simp only [paraboloidSurfaceWeight_apply]; fun_prop
  rw [paraboloidSurfaceMeasure_eq_withDensity_rawMeasure hd hβ hγ,
    integral_withDensity_eq_integral_toReal_smul hw_m
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_); dsimp only
  have hw_nonneg : 0 ≤ paraboloidSurfaceNormConst d β γ * paraboloidSurfaceWeight β γ p.1.2 :=
    mul_nonneg (paraboloidSurfaceNormConst_pos hd hβ hγ).le (by
      rw [paraboloidSurfaceWeight_apply]
      exact mul_nonneg (Real.rpow_nonneg (paraboloidSurface_snd_nonneg d p) _)
        (Real.rpow_nonneg (sub_nonneg.mpr (paraboloidSurface_snd_le_one d p)) _))
  rw [ENNReal.toReal_ofReal hw_nonneg, smul_eq_mul]; ring

/-- Slice formula on `Set.Ioo 0 1 × S^{d - 1}` for any `f` integrable with respect to
`paraboloidSurfaceMeasure d β γ`. -/
theorem integral_paraboloidSurfaceMeasure_eq {d : ℕ} {β γ : ℝ}
    (hβ : -(((d : ℝ) + 1) / 2) < β) (hγ : -1 < γ) {f : paraboloidSurface d → ℝ}
    (hf : Integrable f (paraboloidSurfaceMeasure d β γ)) :
    ∫ p, f p ∂(paraboloidSurfaceMeasure d β γ) =
      Polynomial.jacobiBetaConst (β + ((d : ℝ) - 1) / 2) γ *
        ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (β + ((d : ℝ) - 1) / 2) * (1 - t) ^ γ *
          ∫ ξ, f (paraboloidSurfaceClamp d ξ t)
            ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  let Φ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ → paraboloidSurface d :=
    fun q ↦ paraboloidSurfaceClamp d q.1 q.2
  have hΦ : Measurable Φ := (continuous_paraboloidSurfaceClamp d).measurable
  let ν := ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)).withDensity fun t ↦
    ENNReal.ofReal (Polynomial.jacobiBetaConst (β + ((d : ℝ) - 1) / 2) γ *
      (t ^ (β + ((d : ℝ) - 1) / 2) * (1 - t) ^ γ))
  have : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact radial_beta_lintegral_univ (by linarith) hγ⟩
  have hf_map : Integrable f (Measure.map Φ
      ((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ν)) := by
    rwa [← paraboloidSurfaceMeasure_def]
  have hf_prod : Integrable (f ∘ Φ) ((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ν) :=
    (integrable_map_measure hf_map.aestronglyMeasurable hΦ.aemeasurable).mp hf_map
  rw [paraboloidSurfaceMeasure_def]
  change ∫ p, f p ∂Measure.map Φ ((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ν) = _
  rw [integral_map hΦ.aemeasurable hf_map.aestronglyMeasurable]
  change ∫ q, (f ∘ Φ) q ∂((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ν) = _
  rw [integral_prod_symm _ hf_prod]; dsimp only [ν]
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hw : 0 ≤ Polynomial.jacobiBetaConst (β + ((d : ℝ) - 1) / 2) γ *
      (t ^ (β + ((d : ℝ) - 1) / 2) * (1 - t) ^ γ) :=
    mul_nonneg (Polynomial.jacobiBetaConst_pos (by linarith) hγ).le
      (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _))
  rw [ENNReal.toReal_ofReal hw, smul_eq_mul]; dsimp only [Function.comp_apply, Φ]; ring

/-- Interval-integral slice formula on `0..1` for continuous functions on `paraboloidSurface d`. -/
theorem integral_paraboloidSurfaceMeasure_continuous {d : ℕ} {β γ : ℝ}
    (hβ : -(((d : ℝ) + 1) / 2) < β) (hγ : -1 < γ) (f : C(paraboloidSurface d, ℝ)) :
    ∫ p, f p ∂(paraboloidSurfaceMeasure d β γ) =
      Polynomial.jacobiBetaConst (β + ((d : ℝ) - 1) / 2) γ *
        ∫ t in (0 : ℝ)..1, t ^ (β + ((d : ℝ) - 1) / 2) * (1 - t) ^ γ *
          ∫ ξ, f (paraboloidSurfaceClamp d ξ t)
            ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  have : IsFiniteMeasure (paraboloidSurfaceMeasure d β γ) :=
    isFiniteMeasure_paraboloidSurfaceMeasure hβ hγ
  rw [integral_paraboloidSurfaceMeasure_eq hβ hγ
    (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]


end Papers.arxiv_2108_00247
