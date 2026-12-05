module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Song Yang, Weisheng Huang, "Indices of
   equilibrium points of linear control systems with saturated state feedback", arXiv:2101.07474
   (v1), https://arxiv.org/abs/2101.07474. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Sphere.Degree
public import PaperLib.Analysis.ODE.HyperbolicLinear
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Core Definitions for Saturated State-Feedback Control Systems

This module defines the topological index of maps on Euclidean balls and isolated zeros
(Section 2 of Yang--Huang, `arXiv:2101.07474v1`), the saturation nonlinearity, anti-stability,
closed-loop saturated feedback vector fields, general position of equilibria (Section 3), and
the global flow and attraction basin of the origin (Section 4).

## Main declarations

- `Papers.«arxiv-2101.07474».normalizedSphereMap`, `Papers.«arxiv-2101.07474».ballIndex`,
  `Papers.«arxiv-2101.07474».pointIndex`: normalized sphere map, index on a ball `B(r)`
  (Definition 2.1), and local index at an isolated zero.
- `Papers.«arxiv-2101.07474».negRealEigenvalueCount`,
  `Papers.«arxiv-2101.07474».IsAntiStable`: count of complex eigenvalues with negative real part
  and the anti-stability predicate.
- `Papers.«arxiv-2101.07474».sat`, `Papers.«arxiv-2101.07474».vecSat`: scalar and componentwise
  saturation maps.
- `Papers.«arxiv-2101.07474».saturatedFeedbackField`,
  `Papers.«arxiv-2101.07474».singleInputField`,
  `Papers.«arxiv-2101.07474».closedLoopMatrix`: multi-input and single-input closed-loop
  saturated feedback vector fields.
- `Papers.«arxiv-2101.07474».InGeneralPosition`,
  `Papers.«arxiv-2101.07474».InGeneralPositionSingle`: general position of an equilibrium off the
  saturation hyperplanes (Definition 3.1).
- `Papers.«arxiv-2101.07474».saturatedFlow`, `Papers.«arxiv-2101.07474».attractionBasin`: global
  flow and attraction basin of the origin for the single-input saturated feedback system.
-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped RealInnerProductSpace NNReal Polynomial

namespace Papers.arxiv_2101_07474

/-! ### Section 2: Normalized sphere maps and topological indices -/

section IndexDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The normalized sphere map `u ↦ f (x₀ + r • u) / ‖f (x₀ + r • u)‖` from the unit sphere
`S(0, 1)` to itself, corresponding to `x ↦ f x / ‖f x‖` on `S(x₀, r)` via the orientation-preserving
affine homeomorphism `u ↦ x₀ + r • u`. -/
def normalizedSphereMap (f : E → E) (x₀ : E) {r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (sphere x₀ r)) (hne : ∀ x ∈ sphere x₀ r, f x ≠ 0) :
    C(sphere (0 : E) 1, sphere (0 : E) 1) where
  toFun u :=
    ⟨‖f (x₀ + r • (u : E))‖⁻¹ • f (x₀ + r • (u : E)), by
      have hu : x₀ + r • (u : E) ∈ sphere x₀ r := by
        rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le,
          mem_sphere_zero_iff_norm.mp u.2, mul_one]
      have hfx : ‖f (x₀ + r • (u : E))‖ ≠ 0 := norm_ne_zero_iff.mpr (hne _ hu)
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hfx]⟩
  continuous_toFun := by
    have hmap : Continuous (fun u : sphere (0 : E) 1 ↦ x₀ + r • (u : E)) :=
      continuous_const.add (continuous_const.smul continuous_subtype_val)
    have hmem : ∀ u : sphere (0 : E) 1, x₀ + r • (u : E) ∈ sphere x₀ r := fun u ↦ by
      rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le,
        mem_sphere_zero_iff_norm.mp u.2, mul_one]
    have hcomp : Continuous (fun u : sphere (0 : E) 1 ↦ f (x₀ + r • (u : E))) :=
      hf.comp_continuous hmap hmem
    have hnorm_ne : ∀ u : sphere (0 : E) 1, ‖f (x₀ + r • (u : E))‖ ≠ 0 :=
      fun u ↦ norm_ne_zero_iff.mpr (hne _ (hmem u))
    exact ((hcomp.norm.inv₀ hnorm_ne).smul hcomp).subtype_mk _

@[simp]
theorem normalizedSphereMap_coe_apply (f : E → E) (x₀ : E) {r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (sphere x₀ r)) (hne : ∀ x ∈ sphere x₀ r, f x ≠ 0)
    (u : sphere (0 : E) 1) :
    ((normalizedSphereMap f x₀ hr hf hne u : sphere (0 : E) 1) : E) =
      ‖f (x₀ + r • (u : E))‖⁻¹ • f (x₀ + r • (u : E)) := by
  rfl

/-- Radial homotopy invariance: if `f` is continuous and nonvanishing on the closed annulus
`{x | r₁ ≤ ‖x - x₀‖ ≤ r₂}` (with `0 < r₁ ≤ r₂`), then the normalized sphere maps at radii `r₁` and
`r₂` are homotopic. -/
theorem normalizedSphereMap_homotopic_of_annulus {f : E → E} {x₀ : E} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂)
    (hf : ContinuousOn f {x | r₁ ≤ ‖x - x₀‖ ∧ ‖x - x₀‖ ≤ r₂})
    (hne : ∀ x, r₁ ≤ ‖x - x₀‖ → ‖x - x₀‖ ≤ r₂ → f x ≠ 0) :
    (normalizedSphereMap f x₀ hr₁
      (hf.mono fun x hx ↦ by
        rw [mem_sphere_iff_norm] at hx
        exact ⟨hx.ge, hx.le.trans hle⟩)
      (fun x hx ↦ hne x (by rw [mem_sphere_iff_norm] at hx; exact hx.ge)
        (by rw [mem_sphere_iff_norm] at hx; exact hx.le.trans hle))).Homotopic
    (normalizedSphereMap f x₀ (hr₁.trans_le hle)
      (hf.mono fun x hx ↦ by
        rw [mem_sphere_iff_norm] at hx
        exact ⟨hle.trans hx.ge, hx.le⟩)
      (fun x hx ↦ hne x (by rw [mem_sphere_iff_norm] at hx; exact hle.trans hx.ge)
        (by rw [mem_sphere_iff_norm] at hx; exact hx.le))) := by
  have hmem_ann : ∀ p : unitInterval × sphere (0 : E) 1,
      r₁ ≤ ‖(x₀ + ((1 - (p.1 : ℝ)) * r₁ + (p.1 : ℝ) * r₂) • (p.2 : E)) - x₀‖ ∧
        ‖(x₀ + ((1 - (p.1 : ℝ)) * r₁ + (p.1 : ℝ) * r₂) • (p.2 : E)) - x₀‖ ≤ r₂ := by
    intro p
    rcases p with ⟨⟨t, ht⟩, u⟩
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have hρ_ge : r₁ ≤ (1 - t) * r₁ + t * r₂ := by nlinarith
    have hρ_le : (1 - t) * r₁ + t * r₂ ≤ r₂ := by nlinarith
    have hρ_pos : 0 ≤ (1 - t) * r₁ + t * r₂ := hr₁.le.trans hρ_ge
    change r₁ ≤ ‖x₀ + ((1 - t) * r₁ + t * r₂) • (u : E) - x₀‖ ∧
      ‖x₀ + ((1 - t) * r₁ + t * r₂) • (u : E) - x₀‖ ≤ r₂
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ_pos,
      mem_sphere_zero_iff_norm.mp u.2, mul_one]
    exact ⟨hρ_ge, hρ_le⟩
  refine ⟨{
    toFun := fun p ↦
      let ρ := (1 - (p.1 : ℝ)) * r₁ + (p.1 : ℝ) * r₂
      let v := f (x₀ + ρ • (p.2 : E))
      ⟨‖v‖⁻¹ • v, by
        have hv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr (hne _ (hmem_ann p).1 (hmem_ann p).2)
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv]⟩
    continuous_toFun := by
      have hρ : Continuous (fun p : unitInterval × sphere (0 : E) 1 ↦
          (1 - (p.1 : ℝ)) * r₁ + (p.1 : ℝ) * r₂) := by
        have ht : Continuous (fun p : unitInterval × sphere (0 : E) 1 ↦ (p.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        exact ((continuous_const.sub ht).mul continuous_const).add (ht.mul continuous_const)
      have harg : Continuous (fun p : unitInterval × sphere (0 : E) 1 ↦
          x₀ + ((1 - (p.1 : ℝ)) * r₁ + (p.1 : ℝ) * r₂) • (p.2 : E)) :=
        continuous_const.add (hρ.smul (continuous_subtype_val.comp continuous_snd))
      have hcomp : Continuous (fun p : unitInterval × sphere (0 : E) 1 ↦
          f (x₀ + ((1 - (p.1 : ℝ)) * r₁ + (p.1 : ℝ) * r₂) • (p.2 : E))) :=
        hf.comp_continuous harg hmem_ann
      have hne' : ∀ p : unitInterval × sphere (0 : E) 1,
          ‖f (x₀ + ((1 - (p.1 : ℝ)) * r₁ + (p.1 : ℝ) * r₂) • (p.2 : E))‖ ≠ 0 :=
        fun p ↦ norm_ne_zero_iff.mpr (hne _ (hmem_ann p).1 (hmem_ann p).2)
      exact ((hcomp.norm.inv₀ hne').smul hcomp).subtype_mk _
    map_zero_left := fun u ↦ by ext; simp
    map_one_left := fun u ↦ by ext; simp
  }⟩

variable [FiniteDimensional ℝ E] [Nontrivial E]

/-- **Definition 2.1** (`ms.tex:51-56`): the index `ind f_{B(r)}` of `f : E → E` on the closed ball
`B(r) = {x | ‖x‖ ≤ r}` is the topological degree of the normalized sphere map
`x ↦ f x / ‖f x‖ : S(0, r) → S(0, 1)` when `r > 0`, `f` is continuous on `S(0, r)`, and `f` does
not vanish on `S(0, r)` (and `0` otherwise). -/
def ballIndex (f : E → E) (r : ℝ) : ℤ :=
  @dite ℤ (0 < r ∧ ContinuousOn f (sphere (0 : E) r) ∧ ∀ x ∈ sphere (0 : E) r, f x ≠ 0)
    (Classical.propDecidable _)
    (fun h ↦ (normalizedSphereMap f 0 h.1 h.2.1 h.2.2).sphereDegree)
    (fun _ ↦ 0)

/-- Specification of `ballIndex` under the admissibility hypotheses of Definition 2.1. -/
theorem ballIndex_eq_sphereDegree {f : E → E} {r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (sphere (0 : E) r)) (hne : ∀ x ∈ sphere (0 : E) r, f x ≠ 0) :
    ballIndex f r = (normalizedSphereMap f 0 hr hf hne).sphereDegree := by
  have h : 0 < r ∧ ContinuousOn f (sphere (0 : E) r) ∧ ∀ x ∈ sphere (0 : E) r, f x ≠ 0 :=
    ⟨hr, hf, hne⟩
  rw [ballIndex, dite_eq_left_of_eq_true (eq_true h)]

/-- The local index `ind_f(x₀)` of `f : E → E` at an isolated zero `x₀` (`ms.tex:99-110`), defined
as the topological degree of `x ↦ f x / ‖f x‖` on a sufficiently small sphere `S(x₀, δ)` around
`x₀` (independent of `δ` by radial homotopy). -/
def pointIndex (f : E → E) (x₀ : E) : ℤ :=
  @dite ℤ (∃ δ > 0, ContinuousOn f (closedBall x₀ δ) ∧
      ∀ x ∈ closedBall x₀ δ, x ≠ x₀ → f x ≠ 0)
    (Classical.propDecidable _)
    (fun h ↦
      let δ := h.choose
      let hδ := h.choose_spec
      (normalizedSphereMap f x₀ hδ.1 (hδ.2.1.mono sphere_subset_closedBall)
        (fun x hx ↦ hδ.2.2 x (sphere_subset_closedBall hx) (by
          intro hEq
          rw [mem_sphere_iff_norm, hEq, sub_self, norm_zero] at hx
          linarith [hδ.1]))).sphereDegree)
    (fun _ ↦ 0)

/-- `pointIndex f x₀` equals the degree of `normalizedSphereMap f x₀ hδ` for every admissible
small radius `δ > 0`. -/
theorem pointIndex_eq_sphereDegree {f : E → E} {x₀ : E} {δ : ℝ} (hδ : 0 < δ)
    (hf : ContinuousOn f (closedBall x₀ δ)) (hne : ∀ x ∈ closedBall x₀ δ, x ≠ x₀ → f x ≠ 0) :
    pointIndex f x₀ =
      (normalizedSphereMap f x₀ hδ (hf.mono sphere_subset_closedBall)
        (fun x hx ↦ hne x (sphere_subset_closedBall hx) (by
          intro hEq
          rw [mem_sphere_iff_norm, hEq, sub_self, norm_zero] at hx
          linarith))).sphereDegree := by
  have hex : ∃ r > 0, ContinuousOn f (closedBall x₀ r) ∧
      ∀ x ∈ closedBall x₀ r, x ≠ x₀ → f x ≠ 0 := ⟨δ, hδ, hf, hne⟩
  rw [pointIndex, dite_eq_left_of_eq_true (eq_true hex)]
  set δ' := hex.choose
  have hδ' := hex.choose_spec
  rcases le_total δ' δ with hle | hle
  · exact (normalizedSphereMap_homotopic_of_annulus hδ'.1 hle
      (hf.mono fun x hx ↦ by rw [mem_closedBall_iff_norm]; exact hx.2)
      (fun x hx1 hx2 ↦ hne x (by rw [mem_closedBall_iff_norm]; exact hx2) (by
        intro hEq; rw [hEq, sub_self, norm_zero] at hx1; linarith [hδ'.1]))).sphereDegree_eq
  · exact (normalizedSphereMap_homotopic_of_annulus hδ hle
      (hδ'.2.1.mono fun x hx ↦ by rw [mem_closedBall_iff_norm]; exact hx.2)
      (fun x hx1 hx2 ↦ hδ'.2.2 x (by rw [mem_closedBall_iff_norm]; exact hx2) (by
        intro hEq; rw [hEq, sub_self, norm_zero] at hx1; linarith))).sphereDegree_eq.symm

/-- Congruence of `pointIndex` under local agreement near `x₀`. -/
theorem pointIndex_congr {f g : E → E} {x₀ : E} (hfg : f =ᶠ[𝓝 x₀] g) :
    pointIndex f x₀ = pointIndex g x₀ := by
  obtain ⟨ε, hε, hEq⟩ := Metric.eventually_nhds_iff.mp hfg
  have h_imp : ∀ {u v : E → E}, (∀ ⦃y : E⦄, dist y x₀ < ε → u y = v y) →
      (∃ δ > 0, ContinuousOn u (closedBall x₀ δ) ∧ ∀ x ∈ closedBall x₀ δ, x ≠ x₀ → u x ≠ 0) →
      pointIndex u x₀ = pointIndex v x₀ := by
    intro u v huv ⟨δ, hδ, hu, hune⟩
    let δ₀ := min δ (ε / 2)
    have hδ₀ : 0 < δ₀ := lt_min hδ (half_pos hε)
    have hδ₀_le : δ₀ ≤ δ := min_le_left _ _
    have hδ₀_lt : δ₀ < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
    have hsub : closedBall x₀ δ₀ ⊆ closedBall x₀ δ := closedBall_subset_closedBall hδ₀_le
    have heqOn : EqOn u v (closedBall x₀ δ₀) := fun x hx ↦
      huv ((mem_closedBall.mp hx).trans_lt hδ₀_lt)
    have hv : ContinuousOn v (closedBall x₀ δ₀) :=
      (hu.mono hsub).congr (fun x hx ↦ (heqOn hx).symm)
    have hvne : ∀ x ∈ closedBall x₀ δ₀, x ≠ x₀ → v x ≠ 0 := fun x hx hne' ↦ by
      rw [← heqOn hx]; exact hune x (hsub hx) hne'
    rw [pointIndex_eq_sphereDegree hδ₀ (hu.mono hsub) (fun x hx ↦ hune x (hsub hx)),
      pointIndex_eq_sphereDegree hδ₀ hv hvne]
    congr 1
    ext w
    simp only [normalizedSphereMap_coe_apply]
    have hw : x₀ + δ₀ • (w : E) ∈ closedBall x₀ δ₀ := by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ₀.le,
        mem_sphere_zero_iff_norm.mp w.2, mul_one]
    rw [heqOn hw]
  by_cases hf : ∃ δ > 0, ContinuousOn f (closedBall x₀ δ) ∧
      ∀ x ∈ closedBall x₀ δ, x ≠ x₀ → f x ≠ 0
  · exact h_imp hEq hf
  · by_cases hg : ∃ δ > 0, ContinuousOn g (closedBall x₀ δ) ∧
        ∀ x ∈ closedBall x₀ δ, x ≠ x₀ → g x ≠ 0
    · exact (h_imp (fun y hy ↦ (hEq hy).symm) hg).symm
    · rw [pointIndex, pointIndex, dite_eq_right_of_eq_false (eq_false hf),
        dite_eq_right_of_eq_false (eq_false hg)]

end IndexDefs

/-! ### Section 2 & 3: Matrix spectra, anti-stability, and saturation -/

section MatrixAndSat

/-- Number of eigenvalues of a real `n × n` matrix `A` with negative real part, counted with
algebraic multiplicity in `ℂ`. -/
def negRealEigenvalueCount {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  ((A.charpoly.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ ↦ z.re < 0)).card

theorem negRealEigenvalueCount_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    negRealEigenvalueCount A =
      ((A.charpoly.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ ↦ z.re < 0)).card := by
  rfl

/-- A real `n × n` matrix `A` is **anti-stable** (`ms.tex:177`) if every complex eigenvalue of `A`
has strictly positive real part. -/
def IsAntiStable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → 0 < z.re

@[simp]
theorem isAntiStable_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    IsAntiStable A ↔ ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → 0 < z.re := Iff.rfl

/-- `A` is anti-stable if and only if `-A` is Hurwitz stable (`Matrix.IsHurwitzStable`). -/
theorem isAntiStable_iff_neg_isHurwitzStable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    IsAntiStable A ↔ (-A).IsHurwitzStable := by
  rw [isAntiStable_iff, Matrix.isHurwitzStable_iff]
  have hchar : ∀ z : ℂ, Polynomial.aeval z (-A).charpoly = 0 ↔
      Polynomial.aeval (-z) A.charpoly = 0 := by
    intro z
    have hdet (M : Matrix (Fin n) (Fin n) ℝ) (w : ℂ) :
        Polynomial.aeval w M.charpoly =
          (Matrix.scalar (Fin n) w - M.map (algebraMap ℝ ℂ)).det := by
      rw [Matrix.charpoly, Matrix.charmatrix, ← AlgHom.coe_toRingHom, RingHom.map_det]
      congr 1
      ext i j
      simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.sub_apply, Matrix.map_apply]
      split_ifs <;> simp
    rw [hdet (-A) z, hdet A (-z)]
    have hmat :
        Matrix.scalar (Fin n) z - (-A).map (algebraMap ℝ ℂ) =
          -(Matrix.scalar (Fin n) (-z) - A.map (algebraMap ℝ ℂ)) := by
      ext i j
      simp [Matrix.scalar_apply, Matrix.diagonal_apply]
      split_ifs <;> ring
    rw [hmat, Matrix.det_neg]
    simp
  constructor
  · intro hA z hz
    have hpos := hA (-z) ((hchar z).mp hz)
    simpa using hpos
  · intro hneg z hz
    have hlt := hneg (-z) ((hchar (-z)).mpr (by simpa using hz))
    simpa using hlt

/-- Scalar saturation function `sat(s) = sign(s) · min(M, |s|)` (`ms.tex:179`). -/
def sat (M s : ℝ) : ℝ :=
  Real.sign s * min M |s|

theorem sat_def (M s : ℝ) : sat M s = Real.sign s * min M |s| := by
  rfl

/-- Equivalent clamping characterization `sat M s = max (-M) (min M s)` for `0 ≤ M`. -/
theorem sat_eq_max_min {M : ℝ} (hM : 0 ≤ M) (s : ℝ) : sat M s = max (-M) (min M s) := by
  rw [sat_def]
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [Real.sign_of_neg hs, abs_of_neg hs]
    have hmin : min M s = s := min_eq_right (hs.le.trans hM)
    rw [hmin]
    rcases le_total M (-s) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]
      ring
    · rw [min_eq_right h, max_eq_right (by linarith)]
      ring
  · rw [Real.sign_zero, zero_mul, min_eq_right hM, max_eq_right (neg_nonpos.mpr hM)]
  · rw [Real.sign_of_pos hs, one_mul, abs_of_pos hs]
    exact (max_eq_right (le_min (by linarith) (by linarith))).symm

@[simp]
theorem sat_zero (M : ℝ) : sat M 0 = 0 := by
  simp [sat_def]

@[simp]
theorem sat_neg (M s : ℝ) : sat M (-s) = -sat M s := by
  simp [sat_def, Real.sign_neg, abs_neg]

theorem abs_sat_le {M : ℝ} (hM : 0 ≤ M) (s : ℝ) : |sat M s| ≤ M := by
  rw [sat_eq_max_min hM, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem sat_of_abs_le {M s : ℝ} (hs : |s| ≤ M) : sat M s = s := by
  have hM : 0 ≤ M := (abs_nonneg s).trans hs
  rw [sat_eq_max_min hM, abs_le] at *
  rw [min_eq_right hs.2, max_eq_right hs.1]

theorem sat_of_ge {M s : ℝ} (hM : 0 ≤ M) (hs : M ≤ s) : sat M s = M := by
  rw [sat_eq_max_min hM, min_eq_left hs, max_eq_right (by linarith)]

theorem sat_of_le_neg {M s : ℝ} (hM : 0 ≤ M) (hs : s ≤ -M) : sat M s = -M := by
  rw [sat_eq_max_min hM, min_eq_right (by linarith), max_eq_left hs]

theorem lipschitzWith_sat {M : ℝ} (hM : 0 ≤ M) : LipschitzWith 1 (sat M) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, sat_eq_max_min hM]
  have hmin_diff : |min M x - min M y| ≤ |x - y| := by
    rcases le_total M x with hx | hx <;> rcases le_total M y with hy | hy
    · rw [min_eq_left hx, min_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left hx, min_eq_right hy, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right hx, min_eq_left hy, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_right hx, min_eq_right hy]
  have hmax_diff : |max (-M) (min M x) - max (-M) (min M y)| ≤ |min M x - min M y| := by
    rcases le_total (-M) (min M x) with hx | hx <;> rcases le_total (-M) (min M y) with hy | hy
    · rw [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left hx, max_eq_right hy, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
  exact hmax_diff.trans hmin_diff

/-- Componentwise vector saturation `sat(u) = (sat(u_1), ..., sat(u_m))^T` (`ms.tex:181`). -/
def vecSat {m : ℕ} (M : ℝ) (u : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ sat M (u i)

@[simp]
theorem vecSat_apply {m : ℕ} (M : ℝ) (u : Fin m → ℝ) (i : Fin m) :
    vecSat M u i = sat M (u i) := by
  rfl

/-- Multi-input saturated state-feedback vector field `x ↦ A x + B sat_M(K x)` (`ms.tex:186`). -/
def saturatedFeedbackField {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (M : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) A x +
    Matrix.toEuclideanLin B (WithLp.toLp 2 (vecSat M (K *ᵥ x.ofLp)))

theorem saturatedFeedbackField_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (M : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    saturatedFeedbackField A B K M x =
      Matrix.toEuclideanCLM (𝕜 := ℝ) A x +
        Matrix.toEuclideanLin B (WithLp.toLp 2 (vecSat M (K *ᵥ x.ofLp))) := by
  rfl

/-- **Definition 3.1** (`ms.tex:196-202`): a point `x ∈ ℝ^n` is in **general position** with
respect to `(K, M)` if `(K x)_i ≠ ±M` for every input coordinate `i`. -/
def InGeneralPosition {n m : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (M : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i : Fin m, (K *ᵥ x.ofLp) i ≠ M ∧ (K *ᵥ x.ofLp) i ≠ -M

@[simp]
theorem inGeneralPosition_iff {n m : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (M : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    InGeneralPosition K M x ↔ ∀ i : Fin m, (K *ᵥ x.ofLp) i ≠ M ∧ (K *ᵥ x.ofLp) i ≠ -M := Iff.rfl

/-- Single-input closed-loop saturated feedback vector field `x ↦ A x + b · sat_M(⟨k, x⟩)`
(`ms.tex:213`). -/
def singleInputField {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b k : EuclideanSpace ℝ (Fin n)) (M : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) A x + sat M ⟪k, x⟫ • b

theorem singleInputField_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b k : EuclideanSpace ℝ (Fin n)) (M : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    singleInputField A b k M x =
      Matrix.toEuclideanCLM (𝕜 := ℝ) A x + sat M ⟪k, x⟫ • b := by
  rfl

/-- The linear closed-loop matrix `A + b k^T` corresponding to unsaturated feedback `u = k x`. -/
def closedLoopMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b k : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  A + Matrix.of fun i j ↦ b i * k j

theorem closedLoopMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b k : EuclideanSpace ℝ (Fin n)) :
    closedLoopMatrix A b k = A + Matrix.of fun i j ↦ b i * k j := by
  rfl

theorem toEuclideanCLM_closedLoopMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b k x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (closedLoopMatrix A b k) x =
      Matrix.toEuclideanCLM (𝕜 := ℝ) A x + ⟪k, x⟫ • b := by
  ext i
  simp only [closedLoopMatrix_def, Matrix.toEuclideanCLM_apply_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.of_apply, add_mul,
    Finset.sum_add_distrib, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Single-input specialization of Definition 3.1 (`ms.tex:201, 219`): `x` does not lie on the
saturation hyperplanes `⟨k, x⟩ = ±M`. -/
def InGeneralPositionSingle {n : ℕ} (k : EuclideanSpace ℝ (Fin n)) (M : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ⟪k, x⟫ ≠ M ∧ ⟪k, x⟫ ≠ -M

@[simp]
theorem inGeneralPositionSingle_iff {n : ℕ} (k : EuclideanSpace ℝ (Fin n)) (M : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    InGeneralPositionSingle k M x ↔ ⟪k, x⟫ ≠ M ∧ ⟪k, x⟫ ≠ -M := Iff.rfl

@[simp]
theorem singleInputField_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b k : EuclideanSpace ℝ (Fin n)) (M : ℝ) :
    singleInputField A b k M 0 = 0 := by
  simp [singleInputField_def]

@[simp]
theorem singleInputField_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b k : EuclideanSpace ℝ (Fin n)) (M : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    singleInputField A b k M (-x) = -singleInputField A b k M x := by
  simp only [singleInputField_def, map_neg, inner_neg_right, sat_neg, neg_smul]
  abel

theorem singleInputField_eq_closedLoop_of_abs_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b k : EuclideanSpace ℝ (Fin n)) {M : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : |⟪k, x⟫| ≤ M) :
    singleInputField A b k M x = Matrix.toEuclideanCLM (𝕜 := ℝ) (closedLoopMatrix A b k) x := by
  rw [singleInputField_def, sat_of_abs_le hx, toEuclideanCLM_closedLoopMatrix_apply]

theorem lipschitzWith_singleInputField {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b k : EuclideanSpace ℝ (Fin n)) {M : ℝ} (hM : 0 ≤ M) :
    LipschitzWith (‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖₊ + ‖k‖₊ * ‖b‖₊)
      (singleInputField A b k M) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, singleInputField_def, singleInputField_def]
  have hdiff : (Matrix.toEuclideanCLM (𝕜 := ℝ) A x + sat M ⟪k, x⟫ • b) -
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A y + sat M ⟪k, y⟫ • b) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) A (x - y) + (sat M ⟪k, x⟫ - sat M ⟪k, y⟫) • b := by
    rw [map_sub, sub_smul]
    abel
  rw [hdiff]
  have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A (x - y)‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖x - y‖ :=
    ContinuousLinearMap.le_opNorm _ _
  have h2 : |sat M ⟪k, x⟫ - sat M ⟪k, y⟫| ≤ ‖k‖ * ‖x - y‖ := by
    have hsat := (lipschitzWith_sat hM).dist_le_mul ⟪k, x⟫ ⟪k, y⟫
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hsat
    have hcs : |⟪k, x⟫ - ⟪k, y⟫| ≤ ‖k‖ * ‖x - y‖ := by
      rw [← inner_sub_right]
      exact abs_real_inner_le_norm k (x - y)
    exact hsat.trans hcs
  have h3 : ‖(sat M ⟪k, x⟫ - sat M ⟪k, y⟫) • b‖ ≤ (‖k‖ * ‖b‖) * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |sat M ⟪k, x⟫ - sat M ⟪k, y⟫| * ‖b‖
        ≤ (‖k‖ * ‖x - y‖) * ‖b‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg b)
      _ = (‖k‖ * ‖b‖) * ‖x - y‖ := by ring
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A (x - y) + (sat M ⟪k, x⟫ - sat M ⟪k, y⟫) • b‖
      ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A (x - y)‖ +
          ‖(sat M ⟪k, x⟫ - sat M ⟪k, y⟫) • b‖ := norm_add_le _ _
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖x - y‖ + (‖k‖ * ‖b‖) * ‖x - y‖ := add_le_add h1 h3
    _ = ((‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖₊ + ‖k‖₊ * ‖b‖₊ : ℝ≥0) : ℝ) * ‖x - y‖ := by
        push_cast; ring

theorem continuous_singleInputField {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b k : EuclideanSpace ℝ (Fin n)) {M : ℝ} (hM : 0 ≤ M) :
    Continuous (singleInputField A b k M) :=
  (lipschitzWith_singleInputField A b k hM).continuous

/-! ### Section 4: Global flow and attraction basin of the origin -/

/-- The unique global flow `φ(t, x)` of the single-input saturated closed-loop ODE
`ẋ = A x + b · sat_M(⟨k, x⟩)` (`ms.tex:213`). -/
def saturatedFlow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b k : EuclideanSpace ℝ (Fin n)) {M : ℝ} (hM : 0 ≤ M)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ODE.globalSolution (singleInputField A b k M) (lipschitzWith_singleInputField A b k hM) x t

theorem saturatedFlow_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b k : EuclideanSpace ℝ (Fin n)) {M : ℝ} (hM : 0 ≤ M)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    saturatedFlow A b k hM t x =
      ODE.globalSolution (singleInputField A b k M)
        (lipschitzWith_singleInputField A b k hM) x t := by
  rfl

@[simp]
theorem saturatedFlow_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b k : EuclideanSpace ℝ (Fin n)) {M : ℝ} (hM : 0 ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) :
    saturatedFlow A b k hM 0 x = x :=
  ODE.globalSolution_zero _ _ x

theorem saturatedFlow_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b k : EuclideanSpace ℝ (Fin n)) {M : ℝ} (hM : 0 ≤ M)
    (t s : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    saturatedFlow A b k hM (t + s) x =
      saturatedFlow A b k hM s (saturatedFlow A b k hM t x) :=
  ODE.globalSolution_add _ _ x t s

theorem hasDerivAt_saturatedFlow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b k : EuclideanSpace ℝ (Fin n)) {M : ℝ} (hM : 0 ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s ↦ saturatedFlow A b k hM s x)
      (singleInputField A b k M (saturatedFlow A b k hM t x)) t :=
  ODE.hasDerivAt_globalSolution _ _ x t

theorem continuous_saturatedFlow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b k : EuclideanSpace ℝ (Fin n)) {M : ℝ} (hM : 0 ≤ M) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ saturatedFlow A b k hM p.1 p.2) :=
  ODE.continuous_globalSolution _ _

/-- The attraction basin `D` of the origin for the single-input saturated feedback system
(`ms.tex:30, 190, 237`): all initial states whose forward trajectory converges to `0`. -/
def attractionBasin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b k : EuclideanSpace ℝ (Fin n)) {M : ℝ} (hM : 0 ≤ M) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | Tendsto (fun t ↦ saturatedFlow A b k hM t x) atTop (𝓝 0)}

@[simp]
theorem mem_attractionBasin_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b k : EuclideanSpace ℝ (Fin n)} {M : ℝ} {hM : 0 ≤ M}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ attractionBasin A b k hM ↔
      Tendsto (fun t ↦ saturatedFlow A b k hM t x) atTop (𝓝 0) := Iff.rfl

end MatrixAndSat

end Papers.arxiv_2101_07474
