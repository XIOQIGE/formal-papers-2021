module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krasimir Kanchev, Ognian Kassabov, Velichka
   Milousheva, "Explicit Solving of the System of Natural PDEs of Minimal Lorentz Surfaces in
   $\mathbb R^4_2$", arXiv:2108.00585v1, https://arxiv.org/abs/2108.00585. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_00585.CurvatureFormulas
public import Papers.arxiv_2108_00585.NaturalSystemDecoupling
public import Papers.arxiv_2108_00585.SurfaceWeierstrass

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Invertible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weierstrass Curvature Formulas and Forward Natural Equations Theorem

This module bridges the geometric curvature invariants of `CurvatureFormulas`, the Weierstrass
representations of `SurfaceWeierstrass`, and the natural PDE system of
`NaturalSystemDecoupling`:

1. **Affine motion and congruence utilities**: inverse closure `IsO22.inv` and `IsSO22.inv`,
   open-set congruence of `coeffE`, `gaussCurvature`, `normalCurvature`, and `HasTypeAt`, plus
   `O(2,2,ℝ)` / `SO(2,2,ℝ)` transformation laws for `coeffE` and `IsCanonicalIsothermalAt`.
2. **Weierstrass curvature formulas `(6.4)` and `(6.9)`**: proves that the geometric
   `gaussCurvature` and `normalCurvature` of `isoSplitting α₁ α₂` agree with
   `weierstrassSurfaceK`, `weierstrassSurfaceKappa`, `canWeierstrassK`, `canWeierstrassKappa`, and
   `liouvilleToNatK` / `liouvilleToNatKappa`.
3. **Theorem 4.2 (forward and proper-motion invariance)**: proves that `(gaussCurvature x,
   normalCurvature x)` of any smooth minimal Lorentz surface in canonical isothermal coordinates
   solves `IsNaturalSystemSolutionOn` on its domain, and is invariant under proper affine motions
   `r42Affine A b` (`A ∈ SO(2,2,ℝ)`).

## Source correspondence

- `main.tex` (`arXiv:2108.00585v1`):
  - §6 (`(6.4)`, ``):
    `gaussCurvature_isoSplitting_eq_weierstrassSurfaceK`,
    `normalCurvature_isoSplitting_eq_weierstrassSurfaceKappa`.
  - §6 (`(6.9)`, ``):
    `gaussCurvature_isoSplitting_eq_canWeierstrassK`,
    `normalCurvature_isoSplitting_eq_canWeierstrassKappa`.
  - §6 Proposition 6.2 converse (``, sign-ordering erratum):
    `prop6_2_converse_counterexample`.
  - §4 Theorem 4.2 forward and proper-motion invariance (``):
    `naturalSystem_of_canonicalMinimalSurface`,
    `exists_delta_naturalSystem_of_canonicalMinimalSurface`, `naturalSystem_r42Affine_of_isSO22`.

## Formalization Notes

See `README.md#formalization-notes` for the Proposition 6.2 converse sign-ordering erratum
(`prop6_2_converse_counterexample`).
-/

@[expose] public section

open scoped ContDiff Matrix Topology
open Filter Set

namespace Papers.arxiv_2108_00585

/-! ### 1. Group Inverse Closure and Open-Set Congruence for Curvatures -/

section MotionAndCongruence

/-- `IsO22` is closed under matrix inverse. -/
theorem IsO22.inv {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsO22 A) : IsO22 A⁻¹ := by
  intro x y
  have hx : A *ᵥ (A⁻¹ *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA.isUnit_det, Matrix.one_mulVec]
  have hy : A *ᵥ (A⁻¹ *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA.isUnit_det, Matrix.one_mulVec]
  calc r42Inner (A⁻¹ *ᵥ x) (A⁻¹ *ᵥ y)
      = r42Inner (A *ᵥ (A⁻¹ *ᵥ x)) (A *ᵥ (A⁻¹ *ᵥ y)) := (hA _ _).symm
    _ = r42Inner x y := by rw [hx, hy]

/-- `IsSO22` is closed under matrix inverse. -/
theorem IsSO22.inv {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsSO22 A) : IsSO22 A⁻¹ :=
  ⟨hA.1.inv, by rw [Matrix.det_nonsing_inv, hA.2, Ring.inverse_one]⟩

/-- Affine `O(2,2,ℝ)` motion invariance of `coeffE`. -/
theorem coeffE_r42Affine {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsO22 A) (b : Fin 4 → ℝ)
    {x : ℝ × ℝ → Fin 4 → ℝ} {p : ℝ × ℝ} (hx : DifferentiableAt ℝ x p) :
    coeffE (fun q ↦ r42Affine A b (x q)) p = coeffE x p := by
  have du := partialU_r42Affine (A := A) (b := b)
    (hx.comp p.1 (differentiableAt_id.prodMk (differentiableAt_const p.2)))
  rw [coeffE_def, du, hA _ _, ← coeffE_def]

/-- Open-set congruence for `coeffE`. -/
theorem coeffE_congr {x y : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hxy : Set.EqOn x y D) {p : ℝ × ℝ} (hp : p ∈ D) :
    coeffE x p = coeffE y p := by
  rw [coeffE_def, partialU_congr hD hxy hp, ← coeffE_def]

private lemma partialUU_congr {x y : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hxy : Set.EqOn x y D) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialUU x p = partialUU y p :=
  partialU_congr hD (fun _ hq ↦ partialU_congr hD hxy hq) hp

private lemma partialUV_congr_vec {x y : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hxy : Set.EqOn x y D) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialUV x p = partialUV y p :=
  partialU_congr hD (fun _ hq ↦ partialV_congr hD hxy hq) hp

private lemma partialVV_congr_vec {x y : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hxy : Set.EqOn x y D) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialVV x p = partialVV y p :=
  partialV_congr hD (fun _ hq ↦ partialV_congr hD hxy hq) hp

private lemma normalProj_congr {x y : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hxy : Set.EqOn x y D) {p : ℝ × ℝ} (hp : p ∈ D) (w : Fin 4 → ℝ) :
    normalProj x p w = normalProj y p w := by
  simp only [normalProj_def, tangentProj_def, coeffE_def, coeffF_def, coeffG_def,
    partialU_congr hD hxy hp, partialV_congr hD hxy hp]

private lemma isLorentzianAt_congr {x y : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hxy : Set.EqOn x y D) {p : ℝ × ℝ} (hp : p ∈ D) :
    IsLorentzianAt x p ↔ IsLorentzianAt y p := by
  simp only [isLorentzianAt_def, coeffE_def, coeffF_def, coeffG_def,
    partialU_congr hD hxy hp, partialV_congr hD hxy hp]

/-- Open-set congruence for `gaussCurvature`. -/
theorem gaussCurvature_congr {x y : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hxy : Set.EqOn x y D) (hx : ContDiffOn ℝ 3 x D) {p : ℝ × ℝ} (hp : p ∈ D)
    (hlor : IsLorentzianAt x p) :
    gaussCurvature x p = gaussCurvature y p := by
  have hy : ContDiffOn ℝ 3 y D := hx.congr hxy.symm
  have hlory := (isLorentzianAt_congr hD hxy hp).mp hlor
  rw [gaussCurvature_eq_coord hD hx hp hlor, gaussCurvature_eq_coord hD hy hp hlory]
  simp only [coeffE_def, coeffF_def, coeffG_def, partialU_congr hD hxy hp,
    partialV_congr hD hxy hp, partialUU_congr hD hxy hp, partialUV_congr_vec hD hxy hp,
    partialVV_congr_vec hD hxy hp, normalProj_congr hD hxy hp]

/-- Open-set congruence for `normalCurvature`. -/
theorem normalCurvature_congr {x y : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hxy : Set.EqOn x y D) (hx : ContDiffOn ℝ 3 x D) {p : ℝ × ℝ} (hp : p ∈ D)
    (hlor : IsLorentzianAt x p) :
    normalCurvature x p = normalCurvature y p := by
  have hy : ContDiffOn ℝ 3 y D := hx.congr hxy.symm
  have hlory := (isLorentzianAt_congr hD hxy hp).mp hlor
  rw [normalCurvature_eq_coord hD hx hp hlor, normalCurvature_eq_coord hD hy hp hlory]
  simp only [coeffE_def, coeffF_def, coeffG_def, partialU_congr hD hxy hp,
    partialV_congr hD hxy hp, partialUU_congr hD hxy hp, partialUV_congr_vec hD hxy hp,
    partialVV_congr_vec hD hxy hp, normalProj_congr hD hxy hp]

/-- Open-set congruence for `HasTypeAt`. -/
theorem hasTypeAt_congr {x y : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hxy : Set.EqOn x y D) {p : ℝ × ℝ} (hp : p ∈ D) (t : MinimalSurfaceType) :
    HasTypeAt x p t ↔ HasTypeAt y p t := by
  have hgd : gaussPhiDeriv x p = gaussPhiDeriv y p := by
    simp only [gaussPhiDeriv_def, partialUU_congr hD hxy hp, partialUV_congr_vec hD hxy hp]
  cases t
  · change IsFirstTypeAt x p ↔ IsFirstTypeAt y p
    rw [isFirstTypeAt_def, isFirstTypeAt_def, hgd]
  · change IsSecondTypeAt x p ↔ IsSecondTypeAt y p
    rw [isSecondTypeAt_def, isSecondTypeAt_def, hgd]
  · change IsThirdTypeAt x p ↔ IsThirdTypeAt y p
    rw [isThirdTypeAt_def, isThirdTypeAt_def, hgd]

end MotionAndCongruence

/-! ### 2. Geometric Curvature Formulas `(6.4)` and `(6.9)` -/

section GeometricWeierstrassCurvatures

private lemma weierstrass_null_setup {α₁ α₂ : ℝ → Fin 4 → ℝ} {f₁ g₁ h₁ f₂ g₂ h₂ : ℝ → ℝ}
    {I₁ I₂ : Set ℝ}
    (hrep₁ : ∀ t₁ ∈ I₁, deriv α₁ t₁ = weierstrassNullDeriv (f₁ t₁) (g₁ t₁) (h₁ t₁))
    (hrep₂ : ∀ t₂ ∈ I₂, deriv α₂ t₂ = weierstrassNullDeriv (f₂ t₂) (g₂ t₂) (h₂ t₂))
    (hf₁_ne : ∀ t₁ ∈ I₁, f₁ t₁ ≠ 0) (hf₂_ne : ∀ t₂ ∈ I₂, f₂ t₂ ≠ 0)
    (hsep : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, g₁ t₁ ≠ g₂ t₂ ∧ h₁ t₁ ≠ h₂ t₂) :
    (∀ t₁ ∈ I₁, r42Quad (deriv α₁ t₁) = 0) ∧
      (∀ t₂ ∈ I₂, r42Quad (deriv α₂ t₂) = 0) ∧
      (∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, r42Inner (deriv α₁ t₁) (deriv α₂ t₂) ≠ 0) := by
  refine ⟨fun t₁ ht₁ ↦ ?_, fun t₂ ht₂ ↦ ?_, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  · rw [hrep₁ t₁ ht₁, r42Quad_weierstrassNullDeriv]
  · rw [hrep₂ t₂ ht₂, r42Quad_weierstrassNullDeriv]
  · rw [r42Inner_deriv_of_weierstrass (hrep₁ t₁ ht₁) (hrep₂ t₂ ht₂)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hf₁_ne t₁ ht₁))
      (hf₂_ne t₂ ht₂)) (sub_ne_zero.mpr (hsep t₁ ht₁ t₂ ht₂).1))
      (sub_ne_zero.mpr (hsep t₁ ht₁ t₂ ht₂).2)

/-- General Weierstrass formula for `gaussCurvature` along `isoSplitting α₁ α₂` in terms of
`(f₁, g₁, h₁, f₂, g₂, h₂)`. -/
theorem gaussCurvature_isoSplitting_eq_weierstrassSurfaceK {I₁ I₂ : Set ℝ}
    {α₁ α₂ : ℝ → Fin 4 → ℝ} {f₁ g₁ h₁ f₂ g₂ h₂ : ℝ → ℝ} {u v : ℝ}
    (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂) (hα₁ : ContDiffOn ℝ 3 α₁ I₁)
    (hα₂ : ContDiffOn ℝ 3 α₂ I₂) (hu : u + v ∈ I₁) (hv : u - v ∈ I₂)
    (hrep₁ : ∀ t₁ ∈ I₁, deriv α₁ t₁ = weierstrassNullDeriv (f₁ t₁) (g₁ t₁) (h₁ t₁))
    (hrep₂ : ∀ t₂ ∈ I₂, deriv α₂ t₂ = weierstrassNullDeriv (f₂ t₂) (g₂ t₂) (h₂ t₂))
    (hf₁ : DifferentiableAt ℝ f₁ (u + v)) (hg₁ : DifferentiableAt ℝ g₁ (u + v))
    (hh₁ : DifferentiableAt ℝ h₁ (u + v)) (hf₂ : DifferentiableAt ℝ f₂ (u - v))
    (hg₂ : DifferentiableAt ℝ g₂ (u - v)) (hh₂ : DifferentiableAt ℝ h₂ (u - v))
    (hf₁_ne : ∀ t₁ ∈ I₁, f₁ t₁ ≠ 0) (hf₂_ne : ∀ t₂ ∈ I₂, f₂ t₂ ≠ 0)
    (hsep : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, g₁ t₁ ≠ g₂ t₂ ∧ h₁ t₁ ≠ h₂ t₂) :
    gaussCurvature (isoSplitting α₁ α₂) (u, v) =
      weierstrassSurfaceK f₁ g₁ h₁ f₂ g₂ h₂ (u + v) (u - v) := by
  obtain ⟨hnull₁, hnull₂, hinn⟩ := weierstrass_null_setup hrep₁ hrep₂ hf₁_ne hf₂_ne hsep
  rw [gaussCurvature_isoSplitting_inner hI₁ hI₂ hα₁ hα₂ hu hv hnull₁ hnull₂ hinn]
  exact weierstrassSurfaceK_eq_nullCurve_quot
    (Filter.Eventually.mono (hI₁.mem_nhds hu) hrep₁)
    (Filter.Eventually.mono (hI₂.mem_nhds hv) hrep₂)
    hf₁ hg₁ hh₁ hf₂ hg₂ hh₂ (hf₁_ne _ hu) (hf₂_ne _ hv)
    (hsep _ hu _ hv).1 (hsep _ hu _ hv).2

/-- General Weierstrass formula for `normalCurvature` along `isoSplitting α₁ α₂` in terms of
`(f₁, g₁, h₁, f₂, g₂, h₂)`. -/
theorem normalCurvature_isoSplitting_eq_weierstrassSurfaceKappa {I₁ I₂ : Set ℝ}
    {α₁ α₂ : ℝ → Fin 4 → ℝ} {f₁ g₁ h₁ f₂ g₂ h₂ : ℝ → ℝ} {u v : ℝ}
    (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂) (hα₁ : ContDiffOn ℝ 3 α₁ I₁)
    (hα₂ : ContDiffOn ℝ 3 α₂ I₂) (hu : u + v ∈ I₁) (hv : u - v ∈ I₂)
    (hrep₁ : ∀ t₁ ∈ I₁, deriv α₁ t₁ = weierstrassNullDeriv (f₁ t₁) (g₁ t₁) (h₁ t₁))
    (hrep₂ : ∀ t₂ ∈ I₂, deriv α₂ t₂ = weierstrassNullDeriv (f₂ t₂) (g₂ t₂) (h₂ t₂))
    (hf₁ : DifferentiableAt ℝ f₁ (u + v)) (hg₁ : DifferentiableAt ℝ g₁ (u + v))
    (hh₁ : DifferentiableAt ℝ h₁ (u + v)) (hf₂ : DifferentiableAt ℝ f₂ (u - v))
    (hg₂ : DifferentiableAt ℝ g₂ (u - v)) (hh₂ : DifferentiableAt ℝ h₂ (u - v))
    (hf₁_ne : ∀ t₁ ∈ I₁, f₁ t₁ ≠ 0) (hf₂_ne : ∀ t₂ ∈ I₂, f₂ t₂ ≠ 0)
    (hsep : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, g₁ t₁ ≠ g₂ t₂ ∧ h₁ t₁ ≠ h₂ t₂) :
    normalCurvature (isoSplitting α₁ α₂) (u, v) =
      weierstrassSurfaceKappa f₁ g₁ h₁ f₂ g₂ h₂ (u + v) (u - v) := by
  obtain ⟨hnull₁, hnull₂, hinn⟩ := weierstrass_null_setup hrep₁ hrep₂ hf₁_ne hf₂_ne hsep
  rw [normalCurvature_isoSplitting hI₁ hI₂ hα₁ hα₂ hu hv hnull₁ hnull₂ hinn]
  exact weierstrassSurfaceKappa_eq_nullCurve_quot
    (Filter.Eventually.mono (hI₁.mem_nhds hu) hrep₁)
    (Filter.Eventually.mono (hI₂.mem_nhds hv) hrep₂)
    hf₁ hg₁ hh₁ hf₂ hg₂ hh₂ (hf₁_ne _ hu) (hf₂_ne _ hv)
    (hsep _ hu _ hv).1 (hsep _ hu _ hv).2

private lemma omega_sign_eq_of_coeffE_sign {α₁ α₂ : ℝ → Fin 4 → ℝ} {g₁ h₁ g₂ h₂ : ℝ → ℝ}
    {ω₁ ω₂ δ : ℝ} {p : ℝ × ℝ}
    (hω₁ : ω₁ = 1 ∨ ω₁ = -1) (hω₂ : ω₂ = 1 ∨ ω₂ = -1) (hδ : δ = 1 ∨ δ = -1)
    (hd₁ : DifferentiableAt ℝ α₁ (p.1 + p.2)) (hd₂ : DifferentiableAt ℝ α₂ (p.1 - p.2))
    (hrep₁ : deriv α₁ (p.1 + p.2) = weierstrassNatNullDeriv ω₁ g₁ h₁ (p.1 + p.2))
    (hrep₂ : deriv α₂ (p.1 - p.2) = weierstrassNatNullDeriv ω₂ g₂ h₂ (p.1 - p.2))
    (hgh₁' : deriv g₁ (p.1 + p.2) * deriv h₁ (p.1 + p.2) ≠ 0)
    (hgh₂' : deriv g₂ (p.1 - p.2) * deriv h₂ (p.1 - p.2) ≠ 0)
    (hg_ne : g₁ (p.1 + p.2) ≠ g₂ (p.1 - p.2)) (hh_ne : h₁ (p.1 + p.2) ≠ h₂ (p.1 - p.2))
    (hsign : 0 < δ * coeffE (isoSplitting α₁ α₂) p) :
    -ω₁ * ω₂ * (g₁ (p.1 + p.2) - g₂ (p.1 - p.2)) * (h₁ (p.1 + p.2) - h₂ (p.1 - p.2)) =
      δ * |(g₁ (p.1 + p.2) - g₂ (p.1 - p.2)) * (h₁ (p.1 + p.2) - h₂ (p.1 - p.2))| := by
  have hE := (coeffE_isoSplitting_of_canWeierstrass hω₁ hω₂ hd₁ hd₂ hrep₁ hrep₂
    hgh₁' hgh₂' hg_ne hh_ne).2.1
  have hite : (if 0 < coeffE (isoSplitting α₁ α₂) p then (1 : ℝ) else -1) = δ := by
    rcases hδ with rfl | rfl <;> split_ifs <;> linarith
  simpa only [hite] using hE

/-- Canonical Weierstrass formula for `gaussCurvature` along `isoSplitting α₁ α₂`. -/
theorem gaussCurvature_isoSplitting_eq_canWeierstrassK {I₁ I₂ : Set ℝ}
    {α₁ α₂ : ℝ → Fin 4 → ℝ} {g₁ h₁ g₂ h₂ : ℝ → ℝ} {ω₁ ω₂ δ : ℝ} {u v : ℝ}
    (hI₁ : IsOpen I₁) (hI₁c : IsPreconnected I₁) (hI₂ : IsOpen I₂) (hI₂c : IsPreconnected I₂)
    (hα₁ : ContDiffOn ℝ ∞ α₁ I₁) (hα₂ : ContDiffOn ℝ ∞ α₂ I₂)
    (hquad : IsCanWeierstrassQuad g₁ h₁ g₂ h₂ I₁ I₂)
    (hω₁ : ω₁ = 1 ∨ ω₁ = -1) (hω₂ : ω₂ = 1 ∨ ω₂ = -1) (hδ : δ = 1 ∨ δ = -1)
    (hrep₁ : ∀ t₁ ∈ I₁, deriv α₁ t₁ = weierstrassNatNullDeriv ω₁ g₁ h₁ t₁)
    (hrep₂ : ∀ t₂ ∈ I₂, deriv α₂ t₂ = weierstrassNatNullDeriv ω₂ g₂ h₂ t₂)
    (hu : u + v ∈ I₁) (hv : u - v ∈ I₂)
    (hsign : 0 < δ * coeffE (isoSplitting α₁ α₂) (u, v)) :
    gaussCurvature (isoSplitting α₁ α₂) (u, v) =
      canWeierstrassK δ g₁ h₁ g₂ h₂ (u + v) (u - v) := by
  rcases hquad with ⟨hg₁, hh₁, hg₂, hh₂, hgh₁', hgh₂', hsep⟩
  let f₁ : ℝ → ℝ := fun s ↦ weierstrassNatF ω₁ (deriv g₁ s) (deriv h₁ s)
  let f₂ : ℝ → ℝ := fun s ↦ weierstrassNatF ω₂ (deriv g₂ s) (deriv h₂ s)
  have hf₁ : ContDiffOn ℝ ∞ f₁ I₁ := contDiffOn_weierstrassNatF hI₁ hI₁c hg₁ hh₁ hgh₁' ω₁
  have hf₂ : ContDiffOn ℝ ∞ f₂ I₂ := contDiffOn_weierstrassNatF hI₂ hI₂c hg₂ hh₂ hgh₂' ω₂
  have hd₁ : DifferentiableAt ℝ α₁ (u + v) :=
    (hα₁.differentiableOn (by simp)).differentiableAt (hI₁.mem_nhds hu)
  have hd₂ : DifferentiableAt ℝ α₂ (u - v) :=
    (hα₂.differentiableOn (by simp)).differentiableAt (hI₂.mem_nhds hv)
  have h1 := gaussCurvature_isoSplitting_eq_weierstrassSurfaceK hI₁ hI₂ (hα₁.of_le (by simp))
    (hα₂.of_le (by simp)) hu hv hrep₁ hrep₂
    ((hf₁.differentiableOn (by simp)).differentiableAt (hI₁.mem_nhds hu))
    ((hg₁.differentiableOn (by simp)).differentiableAt (hI₁.mem_nhds hu))
    ((hh₁.differentiableOn (by simp)).differentiableAt (hI₁.mem_nhds hu))
    ((hf₂.differentiableOn (by simp)).differentiableAt (hI₂.mem_nhds hv))
    ((hg₂.differentiableOn (by simp)).differentiableAt (hI₂.mem_nhds hv))
    ((hh₂.differentiableOn (by simp)).differentiableAt (hI₂.mem_nhds hv))
    (fun t₁ ht₁ ↦ weierstrassNatF_ne_zero hω₁ (hgh₁' t₁ ht₁))
    (fun t₂ ht₂ ↦ weierstrassNatF_ne_zero hω₂ (hgh₂' t₂ ht₂)) hsep
  have hs := omega_sign_eq_of_coeffE_sign hω₁ hω₂ hδ hd₁ hd₂ (hrep₁ _ hu) (hrep₂ _ hv)
    (hgh₁' _ hu) (hgh₂' _ hv) (hsep _ hu _ hv).1 (hsep _ hu _ hv).2 hsign
  exact h1.trans (weierstrassSurfaceK_eq_canWeierstrassK hδ hs (hgh₁' _ hu) (hgh₂' _ hv)
    (hsep _ hu _ hv).1 (hsep _ hu _ hv).2)

/-- Canonical Weierstrass formula for `normalCurvature` along `isoSplitting α₁ α₂`. -/
theorem normalCurvature_isoSplitting_eq_canWeierstrassKappa {I₁ I₂ : Set ℝ}
    {α₁ α₂ : ℝ → Fin 4 → ℝ} {g₁ h₁ g₂ h₂ : ℝ → ℝ} {ω₁ ω₂ δ : ℝ} {u v : ℝ}
    (hI₁ : IsOpen I₁) (hI₁c : IsPreconnected I₁) (hI₂ : IsOpen I₂) (hI₂c : IsPreconnected I₂)
    (hα₁ : ContDiffOn ℝ ∞ α₁ I₁) (hα₂ : ContDiffOn ℝ ∞ α₂ I₂)
    (hquad : IsCanWeierstrassQuad g₁ h₁ g₂ h₂ I₁ I₂)
    (hω₁ : ω₁ = 1 ∨ ω₁ = -1) (hω₂ : ω₂ = 1 ∨ ω₂ = -1) (hδ : δ = 1 ∨ δ = -1)
    (hrep₁ : ∀ t₁ ∈ I₁, deriv α₁ t₁ = weierstrassNatNullDeriv ω₁ g₁ h₁ t₁)
    (hrep₂ : ∀ t₂ ∈ I₂, deriv α₂ t₂ = weierstrassNatNullDeriv ω₂ g₂ h₂ t₂)
    (hu : u + v ∈ I₁) (hv : u - v ∈ I₂)
    (hsign : 0 < δ * coeffE (isoSplitting α₁ α₂) (u, v)) :
    normalCurvature (isoSplitting α₁ α₂) (u, v) =
      canWeierstrassKappa δ g₁ h₁ g₂ h₂ (u + v) (u - v) := by
  rcases hquad with ⟨hg₁, hh₁, hg₂, hh₂, hgh₁', hgh₂', hsep⟩
  let f₁ : ℝ → ℝ := fun s ↦ weierstrassNatF ω₁ (deriv g₁ s) (deriv h₁ s)
  let f₂ : ℝ → ℝ := fun s ↦ weierstrassNatF ω₂ (deriv g₂ s) (deriv h₂ s)
  have hf₁ : ContDiffOn ℝ ∞ f₁ I₁ := contDiffOn_weierstrassNatF hI₁ hI₁c hg₁ hh₁ hgh₁' ω₁
  have hf₂ : ContDiffOn ℝ ∞ f₂ I₂ := contDiffOn_weierstrassNatF hI₂ hI₂c hg₂ hh₂ hgh₂' ω₂
  have hd₁ : DifferentiableAt ℝ α₁ (u + v) :=
    (hα₁.differentiableOn (by simp)).differentiableAt (hI₁.mem_nhds hu)
  have hd₂ : DifferentiableAt ℝ α₂ (u - v) :=
    (hα₂.differentiableOn (by simp)).differentiableAt (hI₂.mem_nhds hv)
  have h1 := normalCurvature_isoSplitting_eq_weierstrassSurfaceKappa hI₁ hI₂ (hα₁.of_le (by simp))
    (hα₂.of_le (by simp)) hu hv hrep₁ hrep₂
    ((hf₁.differentiableOn (by simp)).differentiableAt (hI₁.mem_nhds hu))
    ((hg₁.differentiableOn (by simp)).differentiableAt (hI₁.mem_nhds hu))
    ((hh₁.differentiableOn (by simp)).differentiableAt (hI₁.mem_nhds hu))
    ((hf₂.differentiableOn (by simp)).differentiableAt (hI₂.mem_nhds hv))
    ((hg₂.differentiableOn (by simp)).differentiableAt (hI₂.mem_nhds hv))
    ((hh₂.differentiableOn (by simp)).differentiableAt (hI₂.mem_nhds hv))
    (fun t₁ ht₁ ↦ weierstrassNatF_ne_zero hω₁ (hgh₁' t₁ ht₁))
    (fun t₂ ht₂ ↦ weierstrassNatF_ne_zero hω₂ (hgh₂' t₂ ht₂)) hsep
  have hs := omega_sign_eq_of_coeffE_sign hω₁ hω₂ hδ hd₁ hd₂ (hrep₁ _ hu) (hrep₂ _ hv)
    (hgh₁' _ hu) (hgh₂' _ hv) (hsep _ hu _ hv).1 (hsep _ hu _ hv).2 hsign
  exact h1.trans (weierstrassSurfaceKappa_eq_canWeierstrassKappa hδ hs (hgh₁' _ hu) (hgh₂' _ hv)
    (hsep _ hu _ hv).1 (hsep _ hu _ hv).2)

/-- Identification `canWeierstrassK = liouvilleToNatK (liouvilleFrac g₁ g₂) (liouvilleFrac h₁ h₂)`.
-/
theorem canWeierstrassK_eq_liouvilleToNatK (δ : ℝ) {g₁ h₁ g₂ h₂ : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hg_ne : g₁ t₁ ≠ g₂ t₂) (hh_ne : h₁ t₁ ≠ h₂ t₂) :
    canWeierstrassK δ g₁ h₁ g₂ h₂ t₁ t₂ =
      liouvilleToNatK δ (liouvilleFrac g₁ g₂ t₁ t₂) (liouvilleFrac h₁ h₂ t₁ t₂) :=
  canWeierstrassK_eq_liouville δ hg_ne hh_ne

/-- Identification
`canWeierstrassKappa = liouvilleToNatKappa (liouvilleFrac g₁ g₂) (liouvilleFrac h₁ h₂)`. -/
theorem canWeierstrassKappa_eq_liouvilleToNatKappa (δ : ℝ) {g₁ h₁ g₂ h₂ : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hg_ne : g₁ t₁ ≠ g₂ t₂) (hh_ne : h₁ t₁ ≠ h₂ t₂) :
    canWeierstrassKappa δ g₁ h₁ g₂ h₂ t₁ t₂ =
      liouvilleToNatKappa δ (liouvilleFrac g₁ g₂ t₁ t₂) (liouvilleFrac h₁ h₂ t₁ t₂) :=
  canWeierstrassKappa_eq_liouville δ hg_ne hh_ne

/-- Geometric `gaussCurvature` of `isoSplitting α₁ α₂` equals `liouvilleToNatK`. -/
theorem gaussCurvature_isoSplitting_eq_liouvilleToNatK {I₁ I₂ : Set ℝ}
    {α₁ α₂ : ℝ → Fin 4 → ℝ} {g₁ h₁ g₂ h₂ : ℝ → ℝ} {ω₁ ω₂ δ : ℝ} {u v : ℝ}
    (hI₁ : IsOpen I₁) (hI₁c : IsPreconnected I₁) (hI₂ : IsOpen I₂) (hI₂c : IsPreconnected I₂)
    (hα₁ : ContDiffOn ℝ ∞ α₁ I₁) (hα₂ : ContDiffOn ℝ ∞ α₂ I₂)
    (hquad : IsCanWeierstrassQuad g₁ h₁ g₂ h₂ I₁ I₂)
    (hω₁ : ω₁ = 1 ∨ ω₁ = -1) (hω₂ : ω₂ = 1 ∨ ω₂ = -1) (hδ : δ = 1 ∨ δ = -1)
    (hrep₁ : ∀ t₁ ∈ I₁, deriv α₁ t₁ = weierstrassNatNullDeriv ω₁ g₁ h₁ t₁)
    (hrep₂ : ∀ t₂ ∈ I₂, deriv α₂ t₂ = weierstrassNatNullDeriv ω₂ g₂ h₂ t₂)
    (hu : u + v ∈ I₁) (hv : u - v ∈ I₂)
    (hsign : 0 < δ * coeffE (isoSplitting α₁ α₂) (u, v)) :
    gaussCurvature (isoSplitting α₁ α₂) (u, v) =
      liouvilleToNatK δ (liouvilleFrac g₁ g₂ (u + v) (u - v))
        (liouvilleFrac h₁ h₂ (u + v) (u - v)) :=
  (gaussCurvature_isoSplitting_eq_canWeierstrassK hI₁ hI₁c hI₂ hI₂c hα₁ hα₂ hquad hω₁ hω₂ hδ
    hrep₁ hrep₂ hu hv hsign).trans
    (canWeierstrassK_eq_liouvilleToNatK δ (hquad.2.2.2.2.2.2 _ hu _ hv).1
      (hquad.2.2.2.2.2.2 _ hu _ hv).2)

/-- Geometric `normalCurvature` of `isoSplitting α₁ α₂` equals `liouvilleToNatKappa`. -/
theorem normalCurvature_isoSplitting_eq_liouvilleToNatKappa {I₁ I₂ : Set ℝ}
    {α₁ α₂ : ℝ → Fin 4 → ℝ} {g₁ h₁ g₂ h₂ : ℝ → ℝ} {ω₁ ω₂ δ : ℝ} {u v : ℝ}
    (hI₁ : IsOpen I₁) (hI₁c : IsPreconnected I₁) (hI₂ : IsOpen I₂) (hI₂c : IsPreconnected I₂)
    (hα₁ : ContDiffOn ℝ ∞ α₁ I₁) (hα₂ : ContDiffOn ℝ ∞ α₂ I₂)
    (hquad : IsCanWeierstrassQuad g₁ h₁ g₂ h₂ I₁ I₂)
    (hω₁ : ω₁ = 1 ∨ ω₁ = -1) (hω₂ : ω₂ = 1 ∨ ω₂ = -1) (hδ : δ = 1 ∨ δ = -1)
    (hrep₁ : ∀ t₁ ∈ I₁, deriv α₁ t₁ = weierstrassNatNullDeriv ω₁ g₁ h₁ t₁)
    (hrep₂ : ∀ t₂ ∈ I₂, deriv α₂ t₂ = weierstrassNatNullDeriv ω₂ g₂ h₂ t₂)
    (hu : u + v ∈ I₁) (hv : u - v ∈ I₂)
    (hsign : 0 < δ * coeffE (isoSplitting α₁ α₂) (u, v)) :
    normalCurvature (isoSplitting α₁ α₂) (u, v) =
      liouvilleToNatKappa δ (liouvilleFrac g₁ g₂ (u + v) (u - v))
        (liouvilleFrac h₁ h₂ (u + v) (u - v)) :=
  (normalCurvature_isoSplitting_eq_canWeierstrassKappa hI₁ hI₁c hI₂ hI₂c hα₁ hα₂ hquad hω₁ hω₂ hδ
    hrep₁ hrep₂ hu hv hsign).trans
    (canWeierstrassKappa_eq_liouvilleToNatKappa δ (hquad.2.2.2.2.2.2 _ hu _ hv).1
      (hquad.2.2.2.2.2.2 _ hu _ hv).2)

end GeometricWeierstrassCurvatures

/-! ### 3. Theorem 4.2 Forward Direction and Proper-Motion Invariance -/

section ForwardNaturalEquations

private lemma contDiffOn_r42Affine {A : Matrix (Fin 4) (Fin 4) ℝ} {b : Fin 4 → ℝ}
    {f : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)} {n : ℕ∞ω} (hf : ContDiffOn ℝ n f D) :
    ContDiffOn ℝ n (fun p ↦ r42Affine A b (f p)) D := by
  rw [contDiffOn_pi]; intro i
  simp only [r42Affine_def, Pi.add_apply, Matrix.mulVec, dotProduct]
  exact (ContDiffOn.sum fun j _ ↦ contDiffOn_const.mul ((contDiffOn_pi.mp hf) j)).add
    contDiffOn_const

private lemma isLorentzianAt_mulVec {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsO22 A)
    {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D) (hx : ContDiffOn ℝ ∞ x D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hlor : IsLorentzianAt x p) :
    IsLorentzianAt (fun q ↦ A *ᵥ x q) p := by
  have du : partialU (fun q ↦ A *ᵥ x q) p = A *ᵥ partialU x p := by
    simpa [r42Affine_def] using partialU_r42Affine (A := A) (b := 0)
      (((hx.contDiffAt (hD.mem_nhds hp)).differentiableAt (by simp)).comp p.1
        (differentiableAt_id.prodMk (differentiableAt_const p.2)))
  have dv : partialV (fun q ↦ A *ᵥ x q) p = A *ᵥ partialV x p := by
    simpa [r42Affine_def] using partialV_r42Affine (A := A) (b := 0)
      (((hx.contDiffAt (hD.mem_nhds hp)).differentiableAt (by simp)).comp p.2
        ((differentiableAt_const p.1).prodMk differentiableAt_id))
  simpa only [isLorentzianAt_def, coeffE_def, coeffF_def, coeffG_def, du, dv, hA _ _] using hlor

/-- Forward natural-equations implication with explicit metric sign `δ`: for any smooth minimal
Lorentz surface `x` parametrized by canonical isothermal coordinates on an open set `D` with
constant metric sign `0 < δ * coeffE x` (`δ ∈ {1, -1}`), `(gaussCurvature x, normalCurvature x)`
solves `IsNaturalSystemSolutionOn (gaussCurvature x) (normalCurvature x) δ D`. -/
theorem naturalSystem_of_canonicalMinimalSurface {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)}
    {δ : ℝ} (hD : IsOpen D) (hx : ContDiffOn ℝ ∞ x D) (hmin : IsMinimalSurfaceOn x D)
    (hcan : ∀ p ∈ D, IsCanonicalIsothermalAt x p) (hδ : δ = 1 ∨ δ = -1)
    (hsign : ∀ p ∈ D, 0 < δ * coeffE x p) :
    IsNaturalSystemSolutionOn (gaussCurvature x) (normalCurvature x) δ D := by
  refine isNaturalSystemSolutionOn_of_locally hD hδ fun p₀ hp₀ ↦ ?_
  obtain ⟨A, I₁, I₂, α₁, α₂, g₁, h₁, g₂, h₂, ω₁, ω₂, hA, hI₁, hI₁c, hI₂, hI₂c, hp₀_diam, hdiam_sub,
    hα₁, hα₂, _, heq_on, hω₁, hω₂, hquad, hrep₁, hrep₂, _⟩ :=
    exists_isSO22Plus_canWeierstrass_of_minimalSurface_local hD hp₀ hx hmin hcan
  let U := isotropDiamond I₁ I₂
  have hU_open : IsOpen U := isOpen_isotropDiamond hI₁ hI₂
  have hAx_cd : ContDiffOn ℝ ∞ (fun q ↦ A *ᵥ x q) D := by
    simpa [r42Affine_def] using contDiffOn_r42Affine (A := A) (b := 0) hx
  have hsign_split : ∀ p ∈ U, 0 < δ * coeffE (isoSplitting α₁ α₂) p := fun p hp ↦ by
    have hE_aff : coeffE (fun q ↦ A *ᵥ x q) p = coeffE x p := by
      simpa [r42Affine_def] using coeffE_r42Affine hA.1.1 0
        ((hx.contDiffAt (hD.mem_nhds (hdiam_sub hp))).differentiableAt (by simp))
    rw [← coeffE_congr hU_open heq_on hp, hE_aff]
    exact hsign p (hdiam_sub hp)
  have hsol_quad := isNaturalSystemSolutionOn_of_quadruple hI₁ hI₂ hδ hquad.1 hquad.2.1
    hquad.2.2.1 hquad.2.2.2.1
    (fun t₁ ht₁ ↦ left_ne_zero_of_mul (hquad.2.2.2.2.1 t₁ ht₁))
    (fun t₁ ht₁ ↦ right_ne_zero_of_mul (hquad.2.2.2.2.1 t₁ ht₁))
    (fun t₂ ht₂ ↦ left_ne_zero_of_mul (hquad.2.2.2.2.2.1 t₂ ht₂))
    (fun t₂ ht₂ ↦ right_ne_zero_of_mul (hquad.2.2.2.2.2.1 t₂ ht₂))
    (fun t₁ ht₁ t₂ ht₂ ↦ (hquad.2.2.2.2.2.2 t₁ ht₁ t₂ ht₂).1)
    (fun t₁ ht₁ t₂ ht₂ ↦ (hquad.2.2.2.2.2.2 t₁ ht₁ t₂ ht₂).2)
  refine ⟨U, hdiam_sub, hU_open, hp₀_diam, hsol_quad.congr (fun p hp ↦ ?_) (fun p hp ↦ ?_)⟩
  · have hlor_p := isLorentzianAt_of_isIsothermalAt (hmin.1.2.2 p (hdiam_sub hp))
    have hK_aff : gaussCurvature (fun q ↦ A *ᵥ x q) p = gaussCurvature x p := by
      simpa [r42Affine_def] using gaussCurvature_r42Affine hA.1.1 0 hD (hx.of_le (by simp))
        (hdiam_sub hp) hlor_p
    have hlor_Ax := isLorentzianAt_mulVec hA.1.1 hD hx (hdiam_sub hp) hlor_p
    have hK_congr : gaussCurvature (fun q ↦ A *ᵥ x q) p =
        gaussCurvature (isoSplitting α₁ α₂) p :=
      gaussCurvature_congr hU_open heq_on ((hAx_cd.mono hdiam_sub).of_le (by simp)) hp hlor_Ax
    dsimp only
    rw [← gaussCurvature_isoSplitting_eq_liouvilleToNatK hI₁ hI₁c hI₂ hI₂c hα₁ hα₂ hquad hω₁ hω₂ hδ
      hrep₁ hrep₂ hp.1 hp.2 (hsign_split p hp), ← hK_congr, hK_aff]
  · have hlor_p := isLorentzianAt_of_isIsothermalAt (hmin.1.2.2 p (hdiam_sub hp))
    have hκ_aff : normalCurvature (fun q ↦ A *ᵥ x q) p = normalCurvature x p := by
      have h := normalCurvature_r42Affine hA.1.1 0 hD (hx.of_le (by simp)) (hdiam_sub hp) hlor_p
      rw [hA.1.2, one_mul] at h
      simpa [r42Affine_def] using h
    have hlor_Ax := isLorentzianAt_mulVec hA.1.1 hD hx (hdiam_sub hp) hlor_p
    have hκ_congr : normalCurvature (fun q ↦ A *ᵥ x q) p =
        normalCurvature (isoSplitting α₁ α₂) p :=
      normalCurvature_congr hU_open heq_on ((hAx_cd.mono hdiam_sub).of_le (by simp)) hp hlor_Ax
    dsimp only
    rw [← normalCurvature_isoSplitting_eq_liouvilleToNatKappa hI₁ hI₁c hI₂ hI₂c hα₁ hα₂ hquad hω₁
      hω₂ hδ hrep₁ hrep₂ hp.1 hp.2 (hsign_split p hp), ← hκ_congr, hκ_aff]

/-- Continuous real function without zeros on a preconnected set has constant sign. -/
theorem coeffE_const_sign_of_isPreconnected {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hDc : IsPreconnected D) (hDne : D.Nonempty)
    (hx : ContDiffOn ℝ 2 x D) (hiso : ∀ p ∈ D, IsIsothermalAt x p) :
    ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧ ∀ p ∈ D, 0 < δ * coeffE x p := by
  have hE_cont : ContinuousOn (coeffE x) D := by
    have hxu : ContDiffOn ℝ 1 (partialU x) D := contDiffOn_partialU hD hx (by norm_num)
    have hc : ∀ i : Fin 4, ContinuousOn (fun p ↦ partialU x p i) D := fun i ↦
      (continuous_apply i).comp_continuousOn hxu.continuousOn
    rw [show coeffE x = fun p ↦ -(partialU x p 0 ^ 2) + partialU x p 1 ^ 2 -
        partialU x p 2 ^ 2 + partialU x p 3 ^ 2 by
      ext p; simp [coeffE_def, r42Inner_apply, sq]]
    exact (((((hc 0).pow 2).neg.add ((hc 1).pow 2)).sub ((hc 2).pow 2)).add ((hc 3).pow 2))
  obtain ⟨p₀, hp₀⟩ := hDne
  let δ : ℝ := if 0 < coeffE x p₀ then 1 else -1
  have hδ : δ = 1 ∨ δ = -1 := by dsimp only [δ]; split_ifs <;> simp
  have h0 : 0 < δ * coeffE x p₀ := by
    dsimp only [δ]; split_ifs with h
    · simpa using h
    · have hlt := lt_of_le_of_ne (not_lt.mp h) (hiso p₀ hp₀).2.2
      linarith
  refine ⟨δ, hδ, fun p hp ↦ ?_⟩
  by_contra hle
  have hne : δ * coeffE x p ≠ 0 :=
    mul_ne_zero (by rcases hδ with h | h <;> norm_num [h]) (hiso p hp).2.2
  have hlt := lt_of_le_of_ne (not_lt.mp hle) hne
  have himg := hDc.image (fun q ↦ δ * coeffE x q) (continuousOn_const.mul hE_cont)
  obtain ⟨q, hqD, hq0⟩ := himg.ordConnected.out ⟨p, hp, rfl⟩ ⟨p₀, hp₀, rfl⟩ ⟨hlt.le, h0.le⟩
  exact mul_ne_zero (by rcases hδ with h | h <;> norm_num [h]) (hiso q hqD).2.2 hq0

/-- Forward natural-equations implication on a nonempty preconnected open domain `D`: for any smooth
minimal Lorentz surface `x` in canonical isothermal coordinates on `D`, there exists `δ ∈ {1, -1}`
such that `(gaussCurvature x, normalCurvature x)` solves
`IsNaturalSystemSolutionOn (gaussCurvature x) (normalCurvature x) δ D`. -/
theorem exists_delta_naturalSystem_of_canonicalMinimalSurface {x : ℝ × ℝ → Fin 4 → ℝ}
    {D : Set (ℝ × ℝ)} (hD : IsOpen D) (hDc : IsPreconnected D) (hDne : D.Nonempty)
    (hx : ContDiffOn ℝ ∞ x D) (hmin : IsMinimalSurfaceOn x D)
    (hcan : ∀ p ∈ D, IsCanonicalIsothermalAt x p) :
    ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧
      (∀ p ∈ D, 0 < δ * coeffE x p) ∧
      IsNaturalSystemSolutionOn (gaussCurvature x) (normalCurvature x) δ D := by
  obtain ⟨δ, hδ, hsign⟩ := coeffE_const_sign_of_isPreconnected hD hDc hDne (hx.of_le (by simp))
    hmin.1.2.2
  exact ⟨δ, hδ, hsign, naturalSystem_of_canonicalMinimalSurface hD hx hmin hcan hδ hsign⟩

/-- Proper-motion invariance of the natural PDE system: applying a proper affine motion
`r42Affine A b` (`A ∈ SO(2,2,ℝ)`) preserves minimality, canonical isothermal coordinates, `coeffE`,
`gaussCurvature`, `normalCurvature`, and the generated solution to the natural PDE system. -/
theorem naturalSystem_r42Affine_of_isSO22 {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsSO22 A)
    (b : Fin 4 → ℝ) {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)} {δ : ℝ}
    (hD : IsOpen D) (hx : ContDiffOn ℝ ∞ x D) (hmin : IsMinimalSurfaceOn x D)
    (hcan : ∀ p ∈ D, IsCanonicalIsothermalAt x p) (hδ : δ = 1 ∨ δ = -1)
    (hsign : ∀ p ∈ D, 0 < δ * coeffE x p) :
    let xhat : ℝ × ℝ → Fin 4 → ℝ := fun q ↦ r42Affine A b (x q)
    ContDiffOn ℝ ∞ xhat D ∧
    IsMinimalSurfaceOn xhat D ∧
    (∀ p ∈ D, IsCanonicalIsothermalAt xhat p) ∧
    (∀ p ∈ D, gaussCurvature xhat p = gaussCurvature x p ∧
      normalCurvature xhat p = normalCurvature x p) ∧
    IsNaturalSystemSolutionOn (gaussCurvature xhat) (normalCurvature xhat) δ D := by
  intro xhat
  have hx_hat : ContDiffOn ℝ ∞ xhat D := contDiffOn_r42Affine hx
  have hmin_hat : IsMinimalSurfaceOn xhat D := isMinimalSurfaceOn_r42Affine hA.1 b hmin
  have hcan_hat : ∀ p ∈ D, IsCanonicalIsothermalAt xhat p := fun p hp ↦
    (isCanonicalIsothermalAt_r42Affine hA.1 b hD (hx.of_le (by simp)) hp).mpr (hcan p hp)
  have hcurv : ∀ p ∈ D, gaussCurvature xhat p = gaussCurvature x p ∧
      normalCurvature xhat p = normalCurvature x p := fun p hp ↦ by
    have hlor := isLorentzianAt_of_isIsothermalAt (hmin.1.2.2 p hp)
    refine ⟨gaussCurvature_r42Affine hA.1 b hD (hx.of_le (by simp)) hp hlor, ?_⟩
    rw [normalCurvature_r42Affine hA.1 b hD (hx.of_le (by simp)) hp hlor, hA.2, one_mul]
  have hsign_hat : ∀ p ∈ D, 0 < δ * coeffE xhat p := fun p hp ↦ by
    rw [coeffE_r42Affine hA.1 b ((hx.contDiffAt (hD.mem_nhds hp)).differentiableAt (by simp))]
    exact hsign p hp
  exact ⟨hx_hat, hmin_hat, hcan_hat, hcurv,
    naturalSystem_of_canonicalMinimalSurface hD hx_hat hmin_hat hcan_hat hδ hsign_hat⟩

end ForwardNaturalEquations

section Prop62Counterexample

/-- Counterexample to the unmodified converse of canonical Weierstrass representation without the
Type III sign-ordering condition: on `(1, 2) × (0, 1)`, the smooth quadruple
`(g₁, h₁, g₂, h₂) = (2t, -t, t, 2t)` satisfies `IsCanWeierstrassQuad` (with
`g₁' h₁' = -2 < 0 < 2 = g₂' h₂'`), yet no curve pair realizing the canonical Weierstrass derivative
formulas with these functions is parametrized by canonical isotropic or canonical isothermal
coordinates. -/
theorem prop6_2_converse_counterexample :
    let I₁ : Set ℝ := Set.Ioo 1 2
    let I₂ : Set ℝ := Set.Ioo 0 1
    let g₁ : ℝ → ℝ := fun t ↦ 2 * t
    let h₁ : ℝ → ℝ := fun t ↦ -t
    let g₂ : ℝ → ℝ := fun t ↦ t
    let h₂ : ℝ → ℝ := fun t ↦ 2 * t
    IsOpen I₁ ∧ IsPreconnected I₁ ∧ I₁.Nonempty ∧
    IsOpen I₂ ∧ IsPreconnected I₂ ∧ I₂.Nonempty ∧
    IsCanWeierstrassQuad g₁ h₁ g₂ h₂ I₁ I₂ ∧
    (1, (1 : ℝ) / 2) ∈ isotropDiamond I₁ I₂ ∧
    ∀ (ω₁ ω₂ : ℝ) (α₁ α₂ : ℝ → Fin 4 → ℝ),
      (ω₁ = 1 ∨ ω₁ = -1) → (ω₂ = 1 ∨ ω₂ = -1) →
      (∀ t₁ ∈ I₁, deriv α₁ t₁ = weierstrassNatNullDeriv ω₁ g₁ h₁ t₁) →
      (∀ t₂ ∈ I₂, deriv α₂ t₂ = weierstrassNatNullDeriv ω₂ g₂ h₂ t₂) →
      ¬ IsCanonicalIsotropicOn α₁ α₂ I₁ I₂ ∧
      (ContDiffOn ℝ 2 α₁ I₁ → ContDiffOn ℝ 2 α₂ I₂ →
        ¬ IsCanonicalIsothermalAt (isoSplitting α₁ α₂) (1, (1 : ℝ) / 2)) := by
  intro I₁ I₂ g₁ h₁ g₂ h₂
  have hdg₁ : ∀ t, deriv g₁ t = 2 := fun t ↦ by simp [g₁]
  have hdh₁ : ∀ t, deriv h₁ t = -1 := fun t ↦ by simp [h₁]
  have hdg₂ : ∀ t, deriv g₂ t = 1 := fun t ↦ by simp [g₂]
  have hdh₂ : ∀ t, deriv h₂ t = 2 := fun t ↦ by simp [h₂]
  have hquad : IsCanWeierstrassQuad g₁ h₁ g₂ h₂ I₁ I₂ :=
    ⟨(contDiff_const.mul contDiff_id).contDiffOn, contDiff_id.neg.contDiffOn,
      contDiff_id.contDiffOn, (contDiff_const.mul contDiff_id).contDiffOn,
      fun t₁ _ ↦ by rw [hdg₁, hdh₁]; norm_num, fun t₂ _ ↦ by rw [hdg₂, hdh₂]; norm_num,
      fun t₁ ht₁ t₂ ht₂ ↦ ⟨by dsimp [g₁, g₂]; linarith [ht₁.1, ht₂.2],
        by dsimp [h₁, h₂]; linarith [ht₁.1, ht₂.1]⟩⟩
  have h32 : (3 : ℝ) / 2 ∈ I₁ := by norm_num [I₁]
  have h12 : (1 : ℝ) / 2 ∈ I₂ := by norm_num [I₂]
  refine ⟨isOpen_Ioo, isPreconnected_Ioo, ⟨_, h32⟩, isOpen_Ioo, isPreconnected_Ioo, ⟨_, h12⟩,
    hquad, ⟨by norm_num [I₁], by norm_num [I₂]⟩, fun ω₁ ω₂ α₁ α₂ hω₁ hω₂ hrep₁ hrep₂ ↦ ?_⟩
  have hq₁ : r42Quad (deriv (deriv α₁) ((3 : ℝ) / 2)) = -1 := by
    have hf₁ : DifferentiableAt ℝ (fun s ↦ weierstrassNatF ω₁ (deriv g₁ s) (deriv h₁ s))
        ((3 : ℝ) / 2) := by
      simp only [hdg₁, hdh₁]; exact differentiableAt_const _
    rw [r42Quad_second_deriv_weierstrassNullDeriv (Filter.Eventually.mono (isOpen_Ioo.mem_nhds h32)
      hrep₁) hf₁ ((differentiableAt_const (2 : ℝ)).mul differentiableAt_id)
      differentiableAt_id.neg, hdg₁, hdh₁,
      four_mul_weierstrassNatF_sq hω₁ (by norm_num)]; norm_num
  have hq₂ : r42Quad (deriv (deriv α₂) ((1 : ℝ) / 2)) = 1 := by
    have hf₂ : DifferentiableAt ℝ (fun s ↦ weierstrassNatF ω₂ (deriv g₂ s) (deriv h₂ s))
        ((1 : ℝ) / 2) := by
      simp only [hdg₂, hdh₂]; exact differentiableAt_const _
    rw [r42Quad_second_deriv_weierstrassNullDeriv (Filter.Eventually.mono (isOpen_Ioo.mem_nhds h12)
      hrep₂) hf₂ differentiableAt_id ((differentiableAt_const (2 : ℝ)).mul differentiableAt_id),
      hdg₂, hdh₂, four_mul_weierstrassNatF_sq hω₂ (by norm_num)]; norm_num
  refine ⟨fun hcan ↦ by linarith [hcan.2.2 _ h32 _ h12 hq₁], fun hα₁ hα₂ hcan ↦ ?_⟩
  rw [isCanonicalIsothermalAt_def, r42DoubleQuad_gaussPhiDeriv_isoSplitting
    (hα₁.contDiffAt (isOpen_Ioo.mem_nhds (by norm_num [I₁])))
    (hα₂.contDiffAt (isOpen_Ioo.mem_nhds (by norm_num [I₂]))),
    show (1 : ℝ) + (1 : ℝ) / 2 = 3 / 2 by norm_num,
    show (1 : ℝ) - (1 : ℝ) / 2 = 1 / 2 by norm_num, hq₁, hq₂] at hcan
  rcases hcan with h | h | h <;>
    rw [QuadraticAlgebra.ext_iff] at h <;>
    norm_num [SplitComplex.re_ePlus, SplitComplex.im_ePlus, SplitComplex.re_eMinus,
      SplitComplex.im_eMinus, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
      QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega, invOf_eq_inv] at h

end Prop62Counterexample

end Papers.arxiv_2108_00585
