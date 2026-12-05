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

public import PaperLib.Geometry.PseudoRiemannian.MovingFrame
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2108_00585.CanonicalCoordinates

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Basic Invariants of Minimal Lorentz Surfaces in $\mathbb{R}^4_2$

This module develops the intrinsic and extrinsic differential invariants of Lorentz surfaces and
minimal Lorentz surfaces in neutral four-space $\mathbb{R}^4_2$ under standard Lean axioms:

1. Pushforward tangent fields (`pushforwardVec`), flat ambient connection (`ambientCovDeriv`),
   induced connections (`tangentCovDeriv`, `normalCovDeriv`), Weingarten shape operator
   (`shapeOperator`, `shapeOpAt`), Lie bracket (`paramLieBracket`), and curvature tensors
   (`surfaceRiemannCurv`, `surfaceNormalCurv`).
2. Adapted right-oriented pseudo-orthonormal moving frames (`IsAdaptedRightFrameAt`,
   `IsSmoothAdaptedRightFrameOn`) and local `C²` existence (`exists_smoothAdaptedRightFrame_nhds`).
3. Gauss and Ricci equations (`gauss_equation_frame`, `ricci_equation_frame`), frame-independent
   coordinate formulas, Gaussian and normal curvatures (`gaussCurvature`, `normalCurvature`),
   frame independence (`gaussCurvature_eq_frame`), and the bridge to
   `PseudoEuclidean.surfaceGaussianCurvature` (`gaussCurvature_eq_surfaceGaussianCurvature`).

## Source correspondence

Formalizes §4 (first part) of Krasimir Kanchev, Ognian Kassabov, and Velichka Milousheva,
*Explicit Solving of the System of Natural PDEs of Minimal Lorentz Surfaces in $\mathbb R^4_2$*,
`arXiv:2108.00585v1` (`main.tex`, lines 408–425): adapted frames,
frame definitions of $K$ and $\varkappa$, and the Gauss and Ricci equations.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ContDiff Matrix Topology
open Filter Set

namespace Papers.arxiv_2108_00585

/-! ### 1. Connections, Shape Operator, Lie Bracket, and Curvature Tensors -/

section Connections

private lemma prod_nhds_fst {p : ℝ × ℝ} {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 p) :
    ∀ᶠ u in 𝓝 p.1, (u, p.2) ∈ U :=
  (continuous_id.prodMk continuous_const).continuousAt.eventually_mem hU

private lemma prod_nhds_snd {p : ℝ × ℝ} {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 p) :
    ∀ᶠ v in 𝓝 p.2, (p.1, v) ∈ U :=
  (continuous_const.prodMk continuous_id).continuousAt.eventually_mem hU

private lemma hasDerivAt_slice_u {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun u ↦ f (u, p.2)) (partialU f p) p.1 := by
  rw [partialU_eq_fderiv hf]
  exact hf.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))

private lemma hasDerivAt_slice_v {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun v ↦ f (p.1, v)) (partialV f p) p.2 := by
  rw [partialV_eq_fderiv hf]
  exact hf.hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))

private lemma partialU_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ × ℝ → E} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialU (fun q ↦ f q + g q) p = partialU f p + partialU g p :=
  ((hasDerivAt_slice_u hf).add (hasDerivAt_slice_u hg)).deriv

private lemma partialV_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ × ℝ → E} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialV (fun q ↦ f q + g q) p = partialV f p + partialV g p :=
  ((hasDerivAt_slice_v hf).add (hasDerivAt_slice_v hg)).deriv

private lemma partialU_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ × ℝ → ℝ} {f : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hc : DifferentiableAt ℝ c p) (hf : DifferentiableAt ℝ f p) :
    partialU (fun q ↦ c q • f q) p = partialU c p • f p + c p • partialU f p := by
  rw [partialU_def]
  exact (((hasDerivAt_slice_u hc).smul (hasDerivAt_slice_u hf)).congr_deriv (add_comm _ _)).deriv

private lemma partialV_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ × ℝ → ℝ} {f : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hc : DifferentiableAt ℝ c p) (hf : DifferentiableAt ℝ f p) :
    partialV (fun q ↦ c q • f q) p = partialV c p • f p + c p • partialV f p := by
  rw [partialV_def]
  exact (((hasDerivAt_slice_v hc).smul (hasDerivAt_slice_v hf)).congr_deriv (add_comm _ _)).deriv

private lemma contDiffOn_r42Inner {f g : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)} {n : ℕ∞ω}
    (hf : ContDiffOn ℝ n f D) (hg : ContDiffOn ℝ n g D) :
    ContDiffOn ℝ n (fun q ↦ r42Inner (f q) (g q)) D := by
  have hfi : ∀ i : Fin 4, ContDiffOn ℝ n (fun q ↦ f q i) D := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) i).contDiff.comp_contDiffOn hf
  have hgi : ∀ i : Fin 4, ContDiffOn ℝ n (fun q ↦ g q i) D := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) i).contDiff.comp_contDiffOn hg
  rw [show (fun q ↦ r42Inner (f q) (g q)) = fun q ↦
      -(f q 0 * g q 0) + f q 1 * g q 1 - f q 2 * g q 2 + f q 3 * g q 3 by
    ext q; simp [r42Inner_apply]]
  exact (((((hfi 0).mul (hgi 0)).neg.add ((hfi 1).mul (hgi 1))).sub
    ((hfi 2).mul (hgi 2))).add ((hfi 3).mul (hgi 3)))

private lemma contDiffOn_r42Quad {f : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)} {n : ℕ∞ω}
    (hf : ContDiffOn ℝ n f D) : ContDiffOn ℝ n (fun q ↦ r42Quad (f q)) D :=
  contDiffOn_r42Inner hf hf

private lemma contDiffOn_tangentProj_comp {x F : ℝ × ℝ → Fin 4 → ℝ} {D W : Set (ℝ × ℝ)}
    {m : ℕ∞ω} (hD : IsOpen D) (hWD : W ⊆ D) (hx : ContDiffOn ℝ (m + 1) x D)
    (hlor : ∀ q ∈ W, IsLorentzianAt x q) (hF : ContDiffOn ℝ m F W) :
    ContDiffOn ℝ m (fun q ↦ tangentProj x q (F q)) W := by
  have hxu : ContDiffOn ℝ m (partialU x) W := (contDiffOn_partialU hD hx le_rfl).mono hWD
  have hxv : ContDiffOn ℝ m (partialV x) W := (contDiffOn_partialV hD hx le_rfl).mono hWD
  have hE := contDiffOn_r42Inner hxu hxu; have hFv := contDiffOn_r42Inner hxu hxv
  have hG := contDiffOn_r42Inner hxv hxv
  have hdet := (hE.mul hG).sub (hFv.pow 2)
  have hne : ∀ q ∈ W, coeffE x q * coeffG x q - coeffF x q ^ 2 ≠ 0 :=
    fun q hq ↦ isLorentzianAt_det_ne_zero (hlor q hq)
  have hc1 := ((hG.mul (contDiffOn_r42Inner hF hxu)).sub
    (hFv.mul (contDiffOn_r42Inner hF hxv))).div hdet hne
  have hc2 := ((hE.mul (contDiffOn_r42Inner hF hxv)).sub
    (hFv.mul (contDiffOn_r42Inner hF hxu))).div hdet hne
  exact (hc1.smul hxu).add (hc2.smul hxv)

private lemma contDiffOn_normalProj_comp {x F : ℝ × ℝ → Fin 4 → ℝ} {D W : Set (ℝ × ℝ)}
    {m : ℕ∞ω} (hD : IsOpen D) (hWD : W ⊆ D) (hx : ContDiffOn ℝ (m + 1) x D)
    (hlor : ∀ q ∈ W, IsLorentzianAt x q) (hF : ContDiffOn ℝ m F W) :
    ContDiffOn ℝ m (fun q ↦ normalProj x q (F q)) W :=
  hF.sub (contDiffOn_tangentProj_comp hD hWD hx hlor hF)

/-- Pushforward of a parameter vector field `V : ℝ × ℝ → ℝ × ℝ` along `x : ℝ × ℝ → Fin 4 → ℝ`. -/
@[expose] noncomputable def pushforwardVec (x : ℝ × ℝ → Fin 4 → ℝ) (V : ℝ × ℝ → ℝ × ℝ)
    (p : ℝ × ℝ) : Fin 4 → ℝ :=
  (V p).1 • partialU x p + (V p).2 • partialV x p
theorem pushforwardVec_def (x : ℝ × ℝ → Fin 4 → ℝ) (V : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    pushforwardVec x V p = (V p).1 • partialU x p + (V p).2 • partialV x p := rfl
@[simp, grind =] theorem pushforwardVec_apply (x : ℝ × ℝ → Fin 4 → ℝ) (V : ℝ × ℝ → ℝ × ℝ)
    (p : ℝ × ℝ) (i : Fin 4) :
    pushforwardVec x V p i = (V p).1 * partialU x p i + (V p).2 * partialV x p i := rfl

/-- Flat ambient directional derivative `∇̃_V Z` in `ℝ⁴₂` along `V : ℝ × ℝ → ℝ × ℝ`. -/
@[expose] noncomputable def ambientCovDeriv (V : ℝ × ℝ → ℝ × ℝ) (Z : ℝ × ℝ → Fin 4 → ℝ)
    (p : ℝ × ℝ) : Fin 4 → ℝ :=
  (V p).1 • partialU Z p + (V p).2 • partialV Z p
theorem ambientCovDeriv_def (V : ℝ × ℝ → ℝ × ℝ) (Z : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) :
    ambientCovDeriv V Z p = (V p).1 • partialU Z p + (V p).2 • partialV Z p := rfl
@[simp, grind =] theorem ambientCovDeriv_apply (V : ℝ × ℝ → ℝ × ℝ) (Z : ℝ × ℝ → Fin 4 → ℝ)
    (p : ℝ × ℝ) (i : Fin 4) :
    ambientCovDeriv V Z p i = (V p).1 * partialU Z p i + (V p).2 * partialV Z p i := rfl

/-- Induced tangential Levi-Civita connection `∇_V Z = (∇̃_V Z)^⊤` along `x`. -/
@[expose] noncomputable def tangentCovDeriv (x : ℝ × ℝ → Fin 4 → ℝ) (V : ℝ × ℝ → ℝ × ℝ)
    (Z : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) : Fin 4 → ℝ :=
  tangentProj x p (ambientCovDeriv V Z p)
theorem tangentCovDeriv_def (x : ℝ × ℝ → Fin 4 → ℝ) (V : ℝ × ℝ → ℝ × ℝ)
    (Z : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) :
    tangentCovDeriv x V Z p = tangentProj x p (ambientCovDeriv V Z p) := rfl
@[simp, grind =] theorem tangentCovDeriv_apply (x : ℝ × ℝ → Fin 4 → ℝ) (V : ℝ × ℝ → ℝ × ℝ)
    (Z : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) (i : Fin 4) :
    tangentCovDeriv x V Z p i = tangentProj x p (ambientCovDeriv V Z p) i := rfl

/-- Induced normal connection `∇^N_V η = (∇̃_V η)^⊥` along `x`. -/
@[expose] noncomputable def normalCovDeriv (x : ℝ × ℝ → Fin 4 → ℝ) (V : ℝ × ℝ → ℝ × ℝ)
    (η : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) : Fin 4 → ℝ :=
  normalProj x p (ambientCovDeriv V η p)
theorem normalCovDeriv_def (x : ℝ × ℝ → Fin 4 → ℝ) (V : ℝ × ℝ → ℝ × ℝ)
    (η : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) :
    normalCovDeriv x V η p = normalProj x p (ambientCovDeriv V η p) := rfl
@[simp, grind =] theorem normalCovDeriv_apply (x : ℝ × ℝ → Fin 4 → ℝ) (V : ℝ × ℝ → ℝ × ℝ)
    (η : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) (i : Fin 4) :
    normalCovDeriv x V η p i = normalProj x p (ambientCovDeriv V η p) i := rfl

/-- Differential Weingarten shape operator `A_η V = -(∇̃_V η)^⊤` along `x`. -/
@[expose] noncomputable def shapeOperator (x : ℝ × ℝ → Fin 4 → ℝ) (V : ℝ × ℝ → ℝ × ℝ)
    (η : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) : Fin 4 → ℝ :=
  -tangentProj x p (ambientCovDeriv V η p)
theorem shapeOperator_def (x : ℝ × ℝ → Fin 4 → ℝ) (V : ℝ × ℝ → ℝ × ℝ)
    (η : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) :
    shapeOperator x V η p = -tangentProj x p (ambientCovDeriv V η p) := rfl
@[simp, grind =] theorem shapeOperator_apply (x : ℝ × ℝ → Fin 4 → ℝ) (V : ℝ × ℝ → ℝ × ℝ)
    (η : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) (i : Fin 4) :
    shapeOperator x V η p i = -tangentProj x p (ambientCovDeriv V η p) i := rfl

/-- Pointwise algebraic Weingarten shape operator `A_n X` in `span(x_u(p), x_v(p))`. -/
@[expose] noncomputable def shapeOpAt (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ)
    (n X : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let E := coeffE x p; let F := coeffF x p; let G := coeffG x p; let det := E * G - F ^ 2
  let a := (G * r42Inner X (partialU x p) - F * r42Inner X (partialV x p)) / det
  let b := (E * r42Inner X (partialV x p) - F * r42Inner X (partialU x p)) / det
  let α := r42Inner (secondFF x p (a, b) (1, 0)) n; let β := r42Inner (secondFF x p (a, b) (0, 1)) n
  ((G * α - F * β) / det) • partialU x p + ((E * β - F * α) / det) • partialV x p
theorem shapeOpAt_def (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) (n X : Fin 4 → ℝ) :
    shapeOpAt x p n X =
      let E := coeffE x p; let F := coeffF x p; let G := coeffG x p; let det := E * G - F ^ 2
      let a := (G * r42Inner X (partialU x p) - F * r42Inner X (partialV x p)) / det
      let b := (E * r42Inner X (partialV x p) - F * r42Inner X (partialU x p)) / det
      let α := r42Inner (secondFF x p (a, b) (1, 0)) n
      let β := r42Inner (secondFF x p (a, b) (0, 1)) n
      ((G * α - F * β) / det) • partialU x p + ((E * β - F * α) / det) • partialV x p := rfl

/-- Lie bracket `[U, V]` of parameter vector fields `U, V : ℝ × ℝ → ℝ × ℝ`. -/
@[expose] noncomputable def paramLieBracket (U V : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((U p).1 * partialU (Prod.fst ∘ V) p + (U p).2 * partialV (Prod.fst ∘ V) p -
      (V p).1 * partialU (Prod.fst ∘ U) p - (V p).2 * partialV (Prod.fst ∘ U) p,
    (U p).1 * partialU (Prod.snd ∘ V) p + (U p).2 * partialV (Prod.snd ∘ V) p -
      (V p).1 * partialU (Prod.snd ∘ U) p - (V p).2 * partialV (Prod.snd ∘ U) p)
theorem paramLieBracket_def (U V : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    paramLieBracket U V p =
      ((U p).1 * partialU (Prod.fst ∘ V) p + (U p).2 * partialV (Prod.fst ∘ V) p -
          (V p).1 * partialU (Prod.fst ∘ U) p - (V p).2 * partialV (Prod.fst ∘ U) p,
        (U p).1 * partialU (Prod.snd ∘ V) p + (U p).2 * partialV (Prod.snd ∘ V) p -
          (V p).1 * partialU (Prod.snd ∘ U) p - (V p).2 * partialV (Prod.snd ∘ U) p) := rfl

/-- Tangential Riemann curvature tensor `R(U, V)Z` along `x`. -/
@[expose] noncomputable def surfaceRiemannCurv (x : ℝ × ℝ → Fin 4 → ℝ) (U V : ℝ × ℝ → ℝ × ℝ)
    (Z : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) : Fin 4 → ℝ :=
  tangentCovDeriv x U (tangentCovDeriv x V Z) p -
    tangentCovDeriv x V (tangentCovDeriv x U Z) p -
    tangentCovDeriv x (paramLieBracket U V) Z p
theorem surfaceRiemannCurv_def (x : ℝ × ℝ → Fin 4 → ℝ) (U V : ℝ × ℝ → ℝ × ℝ)
    (Z : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) :
    surfaceRiemannCurv x U V Z p =
      tangentCovDeriv x U (tangentCovDeriv x V Z) p -
        tangentCovDeriv x V (tangentCovDeriv x U Z) p -
        tangentCovDeriv x (paramLieBracket U V) Z p := rfl

/-- Normal bundle curvature tensor `R^N(U, V)η` along `x`. -/
@[expose] noncomputable def surfaceNormalCurv (x : ℝ × ℝ → Fin 4 → ℝ) (U V : ℝ × ℝ → ℝ × ℝ)
    (η : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) : Fin 4 → ℝ :=
  normalCovDeriv x U (normalCovDeriv x V η) p -
    normalCovDeriv x V (normalCovDeriv x U η) p -
    normalCovDeriv x (paramLieBracket U V) η p
theorem surfaceNormalCurv_def (x : ℝ × ℝ → Fin 4 → ℝ) (U V : ℝ × ℝ → ℝ × ℝ)
    (η : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) :
    surfaceNormalCurv x U V η p =
      normalCovDeriv x U (normalCovDeriv x V η) p -
        normalCovDeriv x V (normalCovDeriv x U η) p -
        normalCovDeriv x (paramLieBracket U V) η p := rfl

private lemma tangentProj_linear_comb {x : ℝ × ℝ → Fin 4 → ℝ} {p : ℝ × ℝ}
    (hdet : coeffE x p * coeffG x p - coeffF x p ^ 2 ≠ 0) (c₁ c₂ : ℝ) :
    tangentProj x p (c₁ • partialU x p + c₂ • partialV x p) =
      c₁ • partialU x p + c₂ • partialV x p := by
  have hdet' : coeffG x p * coeffE x p - coeffF x p ^ 2 ≠ 0 := by rwa [mul_comm]
  rw [tangentProj_def, r42Inner_add_left, r42Inner_add_left, r42Inner_smul_left,
    r42Inner_smul_left, r42Inner_smul_left, r42Inner_smul_left,
    r42Inner_comm (partialV x p) (partialU x p), ← coeffE_def, ← coeffF_def, ← coeffG_def]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hdet, hdet']; ring

private lemma tangentProj_idem {x : ℝ × ℝ → Fin 4 → ℝ} {p : ℝ × ℝ}
    (hdet : coeffE x p * coeffG x p - coeffF x p ^ 2 ≠ 0) (w : Fin 4 → ℝ) :
    tangentProj x p (tangentProj x p w) = tangentProj x p w := by
  rw [tangentProj_def]; exact tangentProj_linear_comb hdet _ _

private lemma tangentProj_neg (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) (w : Fin 4 → ℝ) :
    tangentProj x p (-w) = -tangentProj x p w := by
  simp only [tangentProj_def, r42Inner_neg_left]; module

private lemma normalProj_linear_comb {x : ℝ × ℝ → Fin 4 → ℝ} {p : ℝ × ℝ}
    (hdet : coeffE x p * coeffG x p - coeffF x p ^ 2 ≠ 0) (c₁ c₂ : ℝ) :
    normalProj x p (c₁ • partialU x p + c₂ • partialV x p) = 0 := by
  rw [normalProj_def, tangentProj_linear_comb hdet, sub_self]

/-- `shapeOpAt` takes values in `T_p M` at any nondegenerate point `p`. -/
theorem tangentProj_shapeOpAt {x : ℝ × ℝ → Fin 4 → ℝ} {p : ℝ × ℝ}
    (hdet : coeffE x p * coeffG x p - coeffF x p ^ 2 ≠ 0) (n X : Fin 4 → ℝ) :
    tangentProj x p (shapeOpAt x p n X) = shapeOpAt x p n X :=
  tangentProj_linear_comb hdet _ _

private lemma normalProj_add (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) (u v : Fin 4 → ℝ) :
    normalProj x p (u + v) = normalProj x p u + normalProj x p v := by
  simp only [normalProj_def, tangentProj_def, r42Inner_add_left]
  ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma normalProj_smul (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) (c : ℝ) (u : Fin 4 → ℝ) :
    normalProj x p (c • u) = c • normalProj x p u := by
  simp only [normalProj_def, tangentProj_def, r42Inner_smul_left]
  ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma secondFF_decomp (x : ℝ × ℝ → Fin 4 → ℝ) (p a b : ℝ × ℝ) :
    secondFF x p a b = b.1 • secondFF x p a (1, 0) + b.2 • secondFF x p a (0, 1) := by
  simp only [secondFF_def, mul_one, mul_zero, add_zero, zero_add, zero_smul,
    ← normalProj_smul, ← normalProj_add]
  congr 1; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Fundamental algebraic duality `⟨A_n(d x(V)), d x(W)⟩ = ⟨σ(V, W), n⟩` for `shapeOpAt`. -/
theorem r42Inner_shapeOpAt_pushforwardVec {x : ℝ × ℝ → Fin 4 → ℝ} {p : ℝ × ℝ}
    (hdet : coeffE x p * coeffG x p - coeffF x p ^ 2 ≠ 0) (n : Fin 4 → ℝ)
    (V W : ℝ × ℝ → ℝ × ℝ) :
    r42Inner (shapeOpAt x p n (pushforwardVec x V p)) (pushforwardVec x W p) =
      r42Inner (secondFF x p (V p) (W p)) n := by
  rw [shapeOpAt_def, pushforwardVec_def]
  let E := coeffE x p; let F := coeffF x p; let G := coeffG x p; let det := E * G - F ^ 2
  have hdet' : coeffG x p * coeffE x p - coeffF x p ^ 2 ≠ 0 := by rwa [mul_comm]
  have hab : (G * r42Inner ((V p).1 • partialU x p + (V p).2 • partialV x p) (partialU x p) -
        F * r42Inner ((V p).1 • partialU x p + (V p).2 • partialV x p) (partialV x p)) / det =
        (V p).1 ∧
      (E * r42Inner ((V p).1 • partialU x p + (V p).2 • partialV x p) (partialV x p) -
        F * r42Inner ((V p).1 • partialU x p + (V p).2 • partialV x p) (partialU x p)) / det =
        (V p).2 := by
    simp only [r42Inner_add_left, r42Inner_smul_left, r42Inner_comm (partialV x p) (partialU x p),
      ← coeffE_def, ← coeffF_def, ← coeffG_def]
    dsimp only [E, F, G, det]; constructor <;> (field_simp [hdet, hdet']; ring)
  dsimp only; rw [hab.1, hab.2, Prod.mk.eta, pushforwardVec_def, secondFF_decomp x p (V p) (W p)]
  simp only [r42Inner_add_right, r42Inner_smul_right, r42Inner_add_left, r42Inner_smul_left,
    r42Inner_comm (partialV x p) (partialU x p), ← coeffE_def, ← coeffF_def, ← coeffG_def]
  field_simp [hdet, hdet']; ring

/-- Self-adjointness of `shapeOpAt x p n` on tangent vectors in `T_p M`. -/
theorem r42Inner_shapeOpAt_selfAdjoint {x : ℝ × ℝ → Fin 4 → ℝ} {p : ℝ × ℝ}
    (hdet : coeffE x p * coeffG x p - coeffF x p ^ 2 ≠ 0) (n X Y : Fin 4 → ℝ)
    (hX : tangentProj x p X = X) (hY : tangentProj x p Y = Y) :
    r42Inner (shapeOpAt x p n X) Y = r42Inner X (shapeOpAt x p n Y) := by
  set E := coeffE x p; set F := coeffF x p; set G := coeffG x p; set det := E * G - F ^ 2
  let vX : ℝ × ℝ := ((G * r42Inner X (partialU x p) - F * r42Inner X (partialV x p)) / det,
    (E * r42Inner X (partialV x p) - F * r42Inner X (partialU x p)) / det)
  let vY : ℝ × ℝ := ((G * r42Inner Y (partialU x p) - F * r42Inner Y (partialV x p)) / det,
    (E * r42Inner Y (partialV x p) - F * r42Inner Y (partialU x p)) / det)
  have hX' : X = pushforwardVec x (fun _ ↦ vX) p := by rw [← hX]; rfl
  have hY' : Y = pushforwardVec x (fun _ ↦ vY) p := by rw [← hY]; rfl
  rw [hX', hY', r42Inner_shapeOpAt_pushforwardVec hdet, r42Inner_comm _ (shapeOpAt _ _ _ _),
    r42Inner_shapeOpAt_pushforwardVec hdet, secondFF_symm]

private lemma r42Inner_ambientCovDeriv_eq_neg {A B : ℝ × ℝ → Fin 4 → ℝ} {p : ℝ × ℝ}
    (h0 : ∀ᶠ q in 𝓝 p, r42Inner (A q) (B q) = 0)
    (hA : DifferentiableAt ℝ A p) (hB : DifferentiableAt ℝ B p) (U : ℝ × ℝ → ℝ × ℝ) :
    r42Inner (ambientCovDeriv U A p) (B p) = -r42Inner (A p) (ambientCovDeriv U B p) := by
  have hu : r42Inner (partialU A p) (B p) + r42Inner (A p) (partialU B p) = 0 := by
    rw [← (hasDerivAt_r42Inner_u hA hB).deriv, Filter.EventuallyEq.deriv_eq (prod_nhds_fst h0),
      deriv_const']
  have hv : r42Inner (partialV A p) (B p) + r42Inner (A p) (partialV B p) = 0 := by
    rw [← (hasDerivAt_r42Inner_v hA hB).deriv, Filter.EventuallyEq.deriv_eq (prod_nhds_snd h0),
      deriv_const']
  simp only [ambientCovDeriv_def, r42Inner_add_left, r42Inner_add_right, r42Inner_smul_left,
    r42Inner_smul_right]
  linarith [congrArg ((U p).1 * ·) hu, congrArg ((U p).2 * ·) hv]

/-- Agreement of `shapeOperator` and `shapeOpAt` on any `C¹` normal vector field `η`. -/
theorem shapeOperator_eq_shapeOpAt {x : ℝ × ℝ → Fin 4 → ℝ} {D W : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hW : IsOpen W) (hWD : W ⊆ D) (hx : ContDiffOn ℝ 2 x D)
    {p : ℝ × ℝ} (hp : p ∈ W) (hlor : IsLorentzianAt x p)
    (V : ℝ × ℝ → ℝ × ℝ) {η : ℝ × ℝ → Fin 4 → ℝ} (hη : ContDiffOn ℝ 1 η W)
    (hnorm : ∀ q ∈ W, normalProj x q (η q) = η q) :
    shapeOperator x V η p = shapeOpAt x p (η p) (pushforwardVec x V p) := by
  have hdet := isLorentzianAt_det_ne_zero hlor; have hpD := hWD hp
  have du := diffAt_partialU hD hx hpD; have dv := diffAt_partialV hD hx hpD
  have dη := (hη.contDiffAt (hW.mem_nhds hp)).differentiableAt one_ne_zero
  have hcd_u := contDiffOn_partialU hD hx (m := 1) (by norm_num)
  have hcd_v := contDiffOn_partialV hD hx (m := 1) (by norm_num)
  have hev_nd : ∀ᶠ q in 𝓝 p, q ∈ W ∧ coeffE x q * coeffG x q - coeffF x q ^ 2 ≠ 0 :=
    Filter.eventually_and.mpr ⟨hW.mem_nhds hp,
      (((contDiffOn_r42Inner hcd_u hcd_u).mul (contDiffOn_r42Inner hcd_v hcd_v)).sub
        ((contDiffOn_r42Inner hcd_u hcd_v).pow 2)).continuousOn.continuousAt
        (hD.mem_nhds hpD) |>.eventually_ne hdet⟩
  have hu_neg := r42Inner_ambientCovDeriv_eq_neg (hev_nd.mono fun q ⟨hqW, hdq⟩ ↦ by
    rw [← hnorm q hqW, r42Inner_comm]; exact r42Inner_partialU_normalProj hdq _) dη du V
  have hv_neg := r42Inner_ambientCovDeriv_eq_neg (hev_nd.mono fun q ⟨hqW, hdq⟩ ↦ by
    rw [← hnorm q hqW, r42Inner_comm]; exact r42Inner_partialV_normalProj hdq _) dη dv V
  have htan_lhs : tangentProj x p (shapeOperator x V η p) = shapeOperator x V η p := by
    rw [shapeOperator_def, tangentProj_neg, tangentProj_idem hdet]
  have hnorm_orth : ∀ w, r42Inner w (η p) = r42Inner (normalProj x p w) (η p) := fun w ↦ by
    rw [normalProj_def x p w, r42Inner_sub_left, ← hnorm p hp,
      r42Inner_tangentProj_normalProj hdet w (η p), sub_zero]
  have hpair_basis : ∀ e : ℝ × ℝ, e = (1, 0) ∨ e = (0, 1) →
      r42Inner (shapeOperator x V η p) (pushforwardVec x (fun _ ↦ e) p) =
        r42Inner (shapeOpAt x p (η p) (pushforwardVec x V p)) (pushforwardVec x (fun _ ↦ e) p) :=
    fun e he ↦ by
      have hrhs := r42Inner_shapeOpAt_pushforwardVec hdet (η p) V (fun _ ↦ e)
      have hnu := r42Inner_partialU_normalProj hdet (ambientCovDeriv V η p)
      have hnv := r42Inner_partialV_normalProj hdet (ambientCovDeriv V η p)
      rw [normalProj_def, r42Inner_sub_right, r42Inner_comm (partialU x p),
        r42Inner_comm (partialU x p)] at hnu
      rw [normalProj_def, r42Inner_sub_right, r42Inner_comm (partialV x p),
        r42Inner_comm (partialV x p)] at hnv
      rcases he with rfl | rfl
      · have hpf : pushforwardVec x (fun _ ↦ ((1 : ℝ), (0 : ℝ))) p = partialU x p := by
          simp [pushforwardVec_def]
        rw [hpf] at hrhs ⊢
        rw [hrhs, shapeOperator_def, r42Inner_neg_left,
          show r42Inner (tangentProj x p (ambientCovDeriv V η p)) (partialU x p) =
            r42Inner (ambientCovDeriv V η p) (partialU x p) by linarith,
          hu_neg, neg_neg, r42Inner_comm (η p), ambientCovDeriv_def, ← partialUU_def,
          ← partialVU_def, ← partialUV_eq_partialVU hD hx hpD, hnorm_orth, secondFF_def]
        congr 2; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      · have hpf : pushforwardVec x (fun _ ↦ ((0 : ℝ), (1 : ℝ))) p = partialV x p := by
          simp [pushforwardVec_def]
        rw [hpf] at hrhs ⊢
        rw [hrhs, shapeOperator_def, r42Inner_neg_left,
          show r42Inner (tangentProj x p (ambientCovDeriv V η p)) (partialV x p) =
            r42Inner (ambientCovDeriv V η p) (partialV x p) by linarith,
          hv_neg, neg_neg, r42Inner_comm (η p), ambientCovDeriv_def, ← partialUV_def,
          ← partialVV_def, hnorm_orth, secondFF_def]
        congr 2; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hpair_u := hpair_basis (1, 0) (Or.inl rfl)
  have hpair_v := hpair_basis (0, 1) (Or.inr rfl)
  simp only [pushforwardVec_def, one_smul, zero_smul, add_zero, zero_add] at hpair_u hpair_v
  rw [← htan_lhs, ← tangentProj_shapeOpAt hdet (η p) (pushforwardVec x V p),
    tangentProj_def, tangentProj_def, pushforwardVec_def, hpair_u, hpair_v]

private lemma ambientCovDeriv_pushforwardVec_expand {x : ℝ × ℝ → Fin 4 → ℝ} {D W : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hW : IsOpen W) (hWD : W ⊆ D) (hx : ContDiffOn ℝ 2 x D)
    {U V : ℝ × ℝ → ℝ × ℝ} (hV : ContDiffOn ℝ 1 V W) {p : ℝ × ℝ} (hp : p ∈ W) :
    ambientCovDeriv U (pushforwardVec x V) p =
      ((U p).1 * partialU (Prod.fst ∘ V) p + (U p).2 * partialV (Prod.fst ∘ V) p) • partialU x p +
      ((U p).1 * partialU (Prod.snd ∘ V) p + (U p).2 * partialV (Prod.snd ∘ V) p) • partialV x p +
      ((U p).1 * (V p).1) • partialUU x p +
      ((U p).1 * (V p).2 + (U p).2 * (V p).1) • partialUV x p +
      ((U p).2 * (V p).2) • partialVV x p := by
  have hpD := hWD hp; have du := diffAt_partialU hD hx hpD; have dv := diffAt_partialV hD hx hpD
  have dV := (hV.contDiffAt (hW.mem_nhds hp)).differentiableAt one_ne_zero
  have dV1 : DifferentiableAt ℝ (Prod.fst ∘ V) p := differentiableAt_fst.comp p dV
  have dV2 : DifferentiableAt ℝ (Prod.snd ∘ V) p := differentiableAt_snd.comp p dV
  have hdu1 : DifferentiableAt ℝ (fun q ↦ (Prod.fst ∘ V) q • partialU x q) p := dV1.smul du
  have hdv2 : DifferentiableAt ℝ (fun q ↦ (Prod.snd ∘ V) q • partialV x q) p := dV2.smul dv
  have hpu : partialU (pushforwardVec x V) p =
      partialU (Prod.fst ∘ V) p • partialU x p + (V p).1 • partialUU x p +
      (partialU (Prod.snd ∘ V) p • partialV x p + (V p).2 • partialUV x p) := by
    change partialU (fun q ↦ (Prod.fst ∘ V) q • partialU x q + (Prod.snd ∘ V) q • partialV x q) p
      = _
    rw [partialU_add hdu1 hdv2, partialU_smul dV1 du, partialU_smul dV2 dv]; rfl
  have hpv : partialV (pushforwardVec x V) p =
      partialV (Prod.fst ∘ V) p • partialU x p + (V p).1 • partialUV x p +
      (partialV (Prod.snd ∘ V) p • partialV x p + (V p).2 • partialVV x p) := by
    change partialV (fun q ↦ (Prod.fst ∘ V) q • partialU x q + (Prod.snd ∘ V) q • partialV x q) p
      = _
    rw [partialV_add hdu1 hdv2, partialV_smul dV1 du, partialV_smul dV2 dv,
      ← partialVU_def, ← partialUV_eq_partialVU hD hx hpD]; rfl
  rw [ambientCovDeriv_def, hpu, hpv]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Torsion-freeness of `ambientCovDeriv`: `∇̃_U(d x(V)) - ∇̃_V(d x(U)) = d x([U, V])`. -/
theorem ambientCovDeriv_pushforwardVec_sub_eq {x : ℝ × ℝ → Fin 4 → ℝ} {D W : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hW : IsOpen W) (hWD : W ⊆ D) (hx : ContDiffOn ℝ 2 x D)
    {U V : ℝ × ℝ → ℝ × ℝ} (hU : ContDiffOn ℝ 1 U W) (hV : ContDiffOn ℝ 1 V W)
    {p : ℝ × ℝ} (hp : p ∈ W) :
    ambientCovDeriv U (pushforwardVec x V) p - ambientCovDeriv V (pushforwardVec x U) p =
      pushforwardVec x (paramLieBracket U V) p := by
  rw [ambientCovDeriv_pushforwardVec_expand hD hW hWD hx hV hp,
    ambientCovDeriv_pushforwardVec_expand hD hW hWD hx hU hp,
    pushforwardVec_def, paramLieBracket_def]
  ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Gauss decomposition `∇̃_U(d x(V)) = ∇_U(d x(V)) + σ(U, V)` along a `C²` Lorentz surface. -/
theorem ambientCovDeriv_pushforwardVec_eq_gauss {x : ℝ × ℝ → Fin 4 → ℝ} {D W : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hW : IsOpen W) (hWD : W ⊆ D) (hx : ContDiffOn ℝ 2 x D)
    {U V : ℝ × ℝ → ℝ × ℝ} (hV : ContDiffOn ℝ 1 V W) {p : ℝ × ℝ} (hp : p ∈ W)
    (hlor : IsLorentzianAt x p) :
    ambientCovDeriv U (pushforwardVec x V) p =
      tangentCovDeriv x U (pushforwardVec x V) p + secondFF x p (U p) (V p) := by
  have hdet := isLorentzianAt_det_ne_zero hlor
  have hnorm : normalProj x p (ambientCovDeriv U (pushforwardVec x V) p) =
      secondFF x p (U p) (V p) := by
    rw [ambientCovDeriv_pushforwardVec_expand hD hW hWD hx hV hp]
    set tlin := ((U p).1 * partialU (Prod.fst ∘ V) p + (U p).2 * partialV (Prod.fst ∘ V) p) •
        partialU x p +
      ((U p).1 * partialU (Prod.snd ∘ V) p + (U p).2 * partialV (Prod.snd ∘ V) p) • partialV x p
    set tff := ((U p).1 * (V p).1) • partialUU x p +
      ((U p).1 * (V p).2 + (U p).2 * (V p).1) • partialUV x p +
      ((U p).2 * (V p).2) • partialVV x p
    rw [show tlin + ((U p).1 * (V p).1) • partialUU x p +
        ((U p).1 * (V p).2 + (U p).2 * (V p).1) • partialUV x p +
        ((U p).2 * (V p).2) • partialVV x p = tlin + tff by module,
      normalProj_add, normalProj_linear_comb hdet, zero_add]; rfl
  rw [tangentCovDeriv_def, ← hnorm, normalProj_def]
  ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring

end Connections

/-! ### 2. Adapted Right-Oriented Orthonormal Frames -/

section AdaptedFrames

/-- Pointwise adapted right-oriented pseudo-orthonormal frame `(X₁, X₂, n₁, n₂)` at `p`. -/
@[expose] def IsAdaptedRightFrameAt (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) (ε : ℝ)
    (X₁ X₂ n₁ n₂ : Fin 4 → ℝ) : Prop :=
  (ε = 1 ∨ ε = -1) ∧ tangentProj x p X₁ = X₁ ∧ tangentProj x p X₂ = X₂ ∧
    normalProj x p n₁ = n₁ ∧ normalProj x p n₂ = n₂ ∧
    PseudoEuclidean.IsPseudoOrthonormalFrame r42Sign ![ε, -ε, ε, -ε] ![X₁, X₂, n₁, n₂] ∧
    Matrix.det ![X₁, X₂, n₁, n₂] = 1

theorem isAdaptedRightFrameAt_def (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) (ε : ℝ)
    (X₁ X₂ n₁ n₂ : Fin 4 → ℝ) :
    IsAdaptedRightFrameAt x p ε X₁ X₂ n₁ n₂ = ((ε = 1 ∨ ε = -1) ∧ tangentProj x p X₁ = X₁ ∧
      tangentProj x p X₂ = X₂ ∧ normalProj x p n₁ = n₁ ∧ normalProj x p n₂ = n₂ ∧
      PseudoEuclidean.IsPseudoOrthonormalFrame r42Sign ![ε, -ε, ε, -ε] ![X₁, X₂, n₁, n₂] ∧
      Matrix.det ![X₁, X₂, n₁, n₂] = 1) := rfl

@[simp, grind =] theorem isAdaptedRightFrameAt_iff {x : ℝ × ℝ → Fin 4 → ℝ} {p : ℝ × ℝ} {ε : ℝ}
    {X₁ X₂ n₁ n₂ : Fin 4 → ℝ} :
    IsAdaptedRightFrameAt x p ε X₁ X₂ n₁ n₂ ↔ (ε = 1 ∨ ε = -1) ∧ tangentProj x p X₁ = X₁ ∧
      tangentProj x p X₂ = X₂ ∧ normalProj x p n₁ = n₁ ∧ normalProj x p n₂ = n₂ ∧
      PseudoEuclidean.IsPseudoOrthonormalFrame r42Sign ![ε, -ε, ε, -ε] ![X₁, X₂, n₁, n₂] ∧
      Matrix.det ![X₁, X₂, n₁, n₂] = 1 := Iff.rfl

/-- Local `C²` adapted right-oriented moving frame `(d x(U₁), d x(U₂), n₁, n₂)` on open `W`. -/
@[expose] def IsSmoothAdaptedRightFrameOn (x : ℝ × ℝ → Fin 4 → ℝ) (W : Set (ℝ × ℝ)) (ε : ℝ)
    (U₁ U₂ : ℝ × ℝ → ℝ × ℝ) (n₁ n₂ : ℝ × ℝ → Fin 4 → ℝ) : Prop :=
  IsOpen W ∧ ContDiffOn ℝ 2 U₁ W ∧ ContDiffOn ℝ 2 U₂ W ∧ ContDiffOn ℝ 2 n₁ W ∧
    ContDiffOn ℝ 2 n₂ W ∧ ∀ q ∈ W,
      IsAdaptedRightFrameAt x q ε (pushforwardVec x U₁ q) (pushforwardVec x U₂ q) (n₁ q) (n₂ q)

theorem isSmoothAdaptedRightFrameOn_def (x : ℝ × ℝ → Fin 4 → ℝ) (W : Set (ℝ × ℝ)) (ε : ℝ)
    (U₁ U₂ : ℝ × ℝ → ℝ × ℝ) (n₁ n₂ : ℝ × ℝ → Fin 4 → ℝ) :
    IsSmoothAdaptedRightFrameOn x W ε U₁ U₂ n₁ n₂ = (IsOpen W ∧ ContDiffOn ℝ 2 U₁ W ∧
      ContDiffOn ℝ 2 U₂ W ∧ ContDiffOn ℝ 2 n₁ W ∧ ContDiffOn ℝ 2 n₂ W ∧ ∀ q ∈ W,
        IsAdaptedRightFrameAt x q ε (pushforwardVec x U₁ q) (pushforwardVec x U₂ q)
          (n₁ q) (n₂ q)) := rfl

@[simp, grind =] theorem isSmoothAdaptedRightFrameOn_iff {x : ℝ × ℝ → Fin 4 → ℝ}
    {W : Set (ℝ × ℝ)} {ε : ℝ} {U₁ U₂ : ℝ × ℝ → ℝ × ℝ} {n₁ n₂ : ℝ × ℝ → Fin 4 → ℝ} :
    IsSmoothAdaptedRightFrameOn x W ε U₁ U₂ n₁ n₂ ↔ IsOpen W ∧ ContDiffOn ℝ 2 U₁ W ∧
      ContDiffOn ℝ 2 U₂ W ∧ ContDiffOn ℝ 2 n₁ W ∧ ContDiffOn ℝ 2 n₂ W ∧ ∀ q ∈ W,
        IsAdaptedRightFrameAt x q ε (pushforwardVec x U₁ q) (pushforwardVec x U₂ q)
          (n₁ q) (n₂ q) := Iff.rfl

private lemma gram_det_r42 (u₁ u₂ u₃ u₄ : Fin 4 → ℝ) :
    Matrix.det ![u₁, u₂, u₃, u₄] ^ 2 =
      Matrix.det (Matrix.of fun i j : Fin 4 ↦
        r42Inner (![u₁, u₂, u₃, u₄] i) (![u₁, u₂, u₃, u₄] j)) := by
  let F : Matrix (Fin 4) (Fin 4) ℝ := ![u₁, u₂, u₃, u₄]
  let J : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal r42Sign
  have hFJ : F * J * Fᵀ = Matrix.of fun i j : Fin 4 ↦ r42Inner (F i) (F j) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, J, Matrix.diagonal_apply,
      Fin.sum_univ_four, r42Inner_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      r42Sign_zero, r42Sign_one, r42Sign_two, r42Sign_three]
    ring
  have hdet := congrArg Matrix.det hFJ
  simp only [Matrix.det_mul, Matrix.det_transpose, J, Matrix.det_diagonal, Fin.prod_univ_four,
    r42Sign_zero, r42Sign_one, r42Sign_two, r42Sign_three] at hdet
  linarith [hdet]

private lemma det_sq_eq_one_of_isPseudoOrthonormalFrame {ε : ℝ} {X₁ X₂ n₁ n₂ : Fin 4 → ℝ}
    (he : PseudoEuclidean.IsPseudoOrthonormalFrame r42Sign ![ε, -ε, ε, -ε] ![X₁, X₂, n₁, n₂]) :
    Matrix.det ![X₁, X₂, n₁, n₂] ^ 2 = 1 := by
  have hε2 : ε ^ 2 = 1 := by simpa using he.isCausalSignVec 0
  rw [gram_det_r42]
  have hmat : (Matrix.of fun i j : Fin 4 ↦
      r42Inner (![X₁, X₂, n₁, n₂] i) (![X₁, X₂, n₁, n₂] j)) =
      Matrix.diagonal ![ε, -ε, ε, -ε] := by
    ext i j; rw [Matrix.of_apply, r42Inner_def, he.signedInner_eq]
    by_cases h : i = j <;> [subst h; skip] <;> simp [*]
  rw [hmat, Matrix.det_diagonal, Fin.prod_univ_four]; simp; nlinarith [hε2]

private lemma isPseudoOrthonormalFrame_r42_of_inner {ε : ℝ} (hε2 : ε ^ 2 = 1)
    {a b c d : Fin 4 → ℝ} (ha : r42Quad a = ε) (hb : r42Quad b = -ε)
    (hc : r42Quad c = ε) (hd : r42Quad d = -ε)
    (hab : r42Inner a b = 0) (hac : r42Inner a c = 0) (had : r42Inner a d = 0)
    (hbc : r42Inner b c = 0) (hbd : r42Inner b d = 0) (hcd : r42Inner c d = 0) :
    PseudoEuclidean.IsPseudoOrthonormalFrame r42Sign ![ε, -ε, ε, -ε] ![a, b, c, d] := by
  refine ⟨fun i ↦ by fin_cases i <;> simp [hε2], fun i j ↦ ?_⟩
  rw [← r42Inner_def]; rw [r42Quad_def] at ha hb hc hd
  have hba := (r42Inner_comm b a).trans hab; have hca := (r42Inner_comm c a).trans hac
  have hda := (r42Inner_comm d a).trans had; have hcb := (r42Inner_comm c b).trans hbc
  have hdb := (r42Inner_comm d b).trans hbd; have hdc := (r42Inner_comm d c).trans hcd
  fin_cases i <;> fin_cases j <;> split_ifs with h <;>
    first | exact absurd rfl h | exact absurd h (by decide) | assumption

private lemma r42Quad_inv_sqrt_smul {ε s : ℝ} (hε2 : ε ^ 2 = 1)
    (hs : 0 < ε * s) (z : Fin 4 → ℝ) (hzq : r42Quad z = s) :
    r42Quad ((Real.sqrt (ε * s))⁻¹ • z) = ε := by
  have hden : ε * s ≠ 0 := fun h0 ↦ by rw [h0] at hs; exact lt_irrefl 0 hs
  rw [r42Quad_smul, hzq, inv_pow, Real.sq_sqrt hs.le, inv_mul_eq_iff_eq_mul₀ hden]
  calc s = ε ^ 2 * s := by rw [hε2, one_mul]
    _ = ε * s * ε := by ring

private lemma exists_normal_completion_r42 {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {X₁ X₂ : Fin 4 → ℝ} (h1 : r42Quad X₁ = ε) (h2 : r42Quad X₂ = -ε)
    (h12 : r42Inner X₁ X₂ = 0) :
    ∃ v₁ v₂ : Fin 4 → ℝ,
      PseudoEuclidean.IsPseudoOrthonormalFrame r42Sign ![ε, -ε, ε, -ε] ![X₁, X₂, v₁, v₂] ∧
      Matrix.det ![X₁, X₂, v₁, v₂] = 1 := by
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  let uP : Fin 4 → ℝ := if ε = 1 then X₁ else X₂
  let uM : Fin 4 → ℝ := if ε = 1 then X₂ else X₁
  have huP : r42Quad uP = 1 := by
    dsimp only [uP]; split_ifs with h
    · rwa [h] at h1
    · rcases hε with h1' | h1' <;> [exact absurd h1' h; (rw [h2, h1']; norm_num)]
  have huM : r42Quad uM = -1 := by
    dsimp only [uM]; split_ifs with h
    · rwa [h] at h2
    · rcases hε with h1' | h1' <;> [exact absurd h1' h; rw [h1, h1']]
  have hu_orth : r42Inner uP uM = 0 := by
    dsimp only [uP, uM]; split_ifs <;> [exact h12; (rw [r42Inner_comm]; exact h12)]
  let zP : Fin 4 → ℝ := ![0, -uP 3, 0, uP 1]
  have hzP_pos : 1 ≤ r42Quad zP := by
    have hq := huP; rw [r42Quad_apply] at hq; simp only [zP, r42Quad_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; nlinarith [sq_nonneg (uP 0), sq_nonneg (uP 2)]
  have hzP_uP : r42Inner zP uP = 0 := by simp [zP, r42Inner_apply]; ring
  let yP : Fin 4 → ℝ := zP + r42Inner zP uM • uM
  have hyP_uP : r42Inner yP uP = 0 := by
    rw [r42Inner_add_left, r42Inner_smul_left, hzP_uP, r42Inner_comm uM uP, hu_orth]; ring
  have hyP_uM : r42Inner yP uM = 0 := by
    rw [r42Inner_add_left, r42Inner_smul_left, ← r42Quad_def, huM]; ring
  have hyP_pos : 0 < r42Quad yP := by
    rw [r42Quad_add, r42Quad_smul, r42Inner_smul_right, huM]
    nlinarith [hzP_pos, sq_nonneg (r42Inner zP uM)]
  let wP : Fin 4 → ℝ := (Real.sqrt (r42Quad yP))⁻¹ • yP
  have hwP_quad : r42Quad wP = 1 := by
    rw [r42Quad_smul, inv_pow, Real.sq_sqrt hyP_pos.le, inv_mul_cancel₀ hyP_pos.ne']
  have hwP_uP : r42Inner wP uP = 0 := by rw [r42Inner_smul_left, hyP_uP, mul_zero]
  have hwP_uM : r42Inner wP uM = 0 := by rw [r42Inner_smul_left, hyP_uM, mul_zero]
  let zM : Fin 4 → ℝ := ![-uM 2, 0, uM 0, 0]
  have hzM_neg : r42Quad zM ≤ -1 := by
    have hq := huM; rw [r42Quad_apply] at hq; simp only [zM, r42Quad_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; nlinarith [sq_nonneg (uM 1), sq_nonneg (uM 3)]
  have hzM_uM : r42Inner zM uM = 0 := by simp [zM, r42Inner_apply]; ring
  let yM : Fin 4 → ℝ := zM - r42Inner zM uP • uP - r42Inner zM wP • wP
  have hyM_uM : r42Inner yM uM = 0 := by
    rw [r42Inner_sub_left, r42Inner_sub_left, r42Inner_smul_left, r42Inner_smul_left,
      hzM_uM, hu_orth, hwP_uM]; ring
  have hyM_uP : r42Inner yM uP = 0 := by
    rw [r42Inner_sub_left, r42Inner_sub_left, r42Inner_smul_left, r42Inner_smul_left,
      ← r42Quad_def, huP, hwP_uP]; ring
  have hyM_wP : r42Inner yM wP = 0 := by
    rw [r42Inner_sub_left, r42Inner_sub_left, r42Inner_smul_left, r42Inner_smul_left,
      r42Inner_comm uP wP, hwP_uP, ← r42Quad_def, hwP_quad]; ring
  have hyM_neg : r42Quad yM < 0 := by
    have hexp : r42Quad yM = r42Quad zM - r42Inner zM uP ^ 2 - r42Inner zM wP ^ 2 := by
      rw [r42Quad_def]; dsimp only [yM]
      simp only [r42Inner_sub_left, r42Inner_sub_right, r42Inner_smul_left, r42Inner_smul_right]
      rw [r42Inner_comm uP zM, r42Inner_comm wP zM, r42Inner_comm uP wP, hwP_uP,
        ← r42Quad_def, ← r42Quad_def, ← r42Quad_def, huP, hwP_quad]; ring
    nlinarith [hexp, hzM_neg, sq_nonneg (r42Inner zM uP), sq_nonneg (r42Inner zM wP)]
  let wM : Fin 4 → ℝ := (Real.sqrt (-r42Quad yM))⁻¹ • yM
  have hwM_quad : r42Quad wM = -1 := by
    simpa [wM, neg_mul] using
      r42Quad_inv_sqrt_smul (ε := -1) (by norm_num) (by linarith) yM rfl
  have hwM_uM : r42Inner wM uM = 0 := by rw [r42Inner_smul_left, hyM_uM, mul_zero]
  have hwM_uP : r42Inner wM uP = 0 := by rw [r42Inner_smul_left, hyM_uP, mul_zero]
  have hwM_wP : r42Inner wM wP = 0 := by rw [r42Inner_smul_left, hyM_wP, mul_zero]
  let v₁ : Fin 4 → ℝ := if ε = 1 then wP else wM
  let v₂₀ : Fin 4 → ℝ := if ε = 1 then wM else wP
  have hframe₀ : PseudoEuclidean.IsPseudoOrthonormalFrame r42Sign ![ε, -ε, ε, -ε]
      ![X₁, X₂, v₁, v₂₀] := by
    rcases hε with hε1 | hε1
    · dsimp only [uP, uM, v₁, v₂₀] at *
      simp only [hε1, ↓reduceIte] at hwP_uP hwP_uM hwM_uP hwM_uM h1 h2 ⊢
      exact isPseudoOrthonormalFrame_r42_of_inner (by norm_num) h1 h2 hwP_quad
        hwM_quad h12 ((r42Inner_comm _ _).trans hwP_uP) ((r42Inner_comm _ _).trans hwM_uP)
        ((r42Inner_comm _ _).trans hwP_uM) ((r42Inner_comm _ _).trans hwM_uM)
        ((r42Inner_comm _ _).trans hwM_wP)
    · have hne : ε ≠ 1 := by linarith
      dsimp only [uP, uM, v₁, v₂₀] at *
      simp only [hne, ↓reduceIte] at hwP_uP hwP_uM hwM_uP hwM_uM ⊢
      have h1' : r42Quad X₁ = -1 := by rwa [hε1] at h1
      have h2' : r42Quad X₂ = -(-1 : ℝ) := by rw [← hε1, h2]
      have hwP_quad' : r42Quad wP = -(-1 : ℝ) := by rw [hwP_quad, neg_neg]
      rw [hε1]
      exact isPseudoOrthonormalFrame_r42_of_inner (by norm_num) h1' h2' hwM_quad hwP_quad' h12
        ((r42Inner_comm _ _).trans hwM_uM) ((r42Inner_comm _ _).trans hwP_uM)
        ((r42Inner_comm _ _).trans hwM_uP) ((r42Inner_comm _ _).trans hwP_uP) hwM_wP
  let d := Matrix.det ![X₁, X₂, v₁, v₂₀]
  have hd2 : d ^ 2 = 1 := det_sq_eq_one_of_isPseudoOrthonormalFrame hframe₀
  have hi : ∀ i j : Fin 4, i ≠ j → r42Inner (![X₁, X₂, v₁, v₂₀] i) (![X₁, X₂, v₁, v₂₀] j) = 0 :=
    fun i j hij ↦ by rw [r42Inner_def]; exact hframe₀.signedInner_of_ne hij
  have hs : ∀ i : Fin 4, r42Quad (![X₁, X₂, v₁, v₂₀] i) = ![ε, -ε, ε, -ε] i :=
    fun i ↦ by rw [r42Quad_def, r42Inner_def]; exact hframe₀.signedInner_self i
  refine ⟨v₁, d • v₂₀, isPseudoOrthonormalFrame_r42_of_inner hε2 (hs 0) (hs 1) (hs 2)
      (by rw [r42Quad_smul, hd2, one_mul]; exact hs 3) (hi 0 1 (by decide)) (hi 0 2 (by decide))
      (by rw [r42Inner_smul_right]; exact mul_eq_zero_of_right d (hi 0 3 (by decide)))
      (hi 1 2 (by decide))
      (by rw [r42Inner_smul_right]; exact mul_eq_zero_of_right d (hi 1 3 (by decide)))
      (by rw [r42Inner_smul_right]; exact mul_eq_zero_of_right d (hi 2 3 (by decide))), ?_⟩
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![X₁, X₂, v₁, v₂₀]
  have hrow : Matrix.of ![X₁, X₂, v₁, d • v₂₀] = Matrix.updateRow M 3 (d • M 3) := by
    ext i j; fin_cases i <;> simp [M]
  change (Matrix.of ![X₁, X₂, v₁, d • v₂₀]).det = 1
  rw [hrow, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  change d * d = 1; nlinarith [hd2]

private lemma contDiffOn_det4 {u₁ u₂ u₃ u₄ : ℝ × ℝ → Fin 4 → ℝ} {W : Set (ℝ × ℝ)} {n : ℕ∞ω}
    (h₁ : ContDiffOn ℝ n u₁ W) (h₂ : ContDiffOn ℝ n u₂ W)
    (h₃ : ContDiffOn ℝ n u₃ W) (h₄ : ContDiffOn ℝ n u₄ W) :
    ContDiffOn ℝ n (fun q ↦ Matrix.det ![u₁ q, u₂ q, u₃ q, u₄ q]) W := by
  have heq : (fun q ↦ Matrix.det ![u₁ q, u₂ q, u₃ q, u₄ q]) = fun q ↦
      ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
        ∏ c : Fin 4, ![u₁ q, u₂ q, u₃ q, u₄ q] (σ c) c := by
    ext q; change Matrix.det (Matrix.of ![u₁ q, u₂ q, u₃ q, u₄ q]) = _
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  have hrow : ∀ r c : Fin 4, ContDiffOn ℝ n (fun q ↦ ![u₁ q, u₂ q, u₃ q, u₄ q] r c) W :=
    fun r c ↦ by fin_cases r <;>
      exact (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ)
        c).contDiff.comp_contDiffOn (by assumption)
  refine ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul ?_
  simp only [Fin.prod_univ_four]
  exact (((hrow (σ 0) 0).mul (hrow (σ 1) 1)).mul (hrow (σ 2) 2)).mul (hrow (σ 3) 3)

/-- Local existence of a `C²` adapted right-oriented orthonormal frame around any `C³` Lorentzian
point `p ∈ D`. -/
theorem exists_smoothAdaptedRightFrame_nhds {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)}
    {p : ℝ × ℝ} (hD : IsOpen D) (hx : ContDiffOn ℝ 3 x D) (hp : p ∈ D)
    (hlor : IsLorentzianAt x p) :
    ∃ (W : Set (ℝ × ℝ)) (ε : ℝ) (U₁ U₂ : ℝ × ℝ → ℝ × ℝ) (n₁ n₂ : ℝ × ℝ → Fin 4 → ℝ),
      W ⊆ D ∧ p ∈ W ∧ (∀ q ∈ W, IsLorentzianAt x q) ∧
      IsSmoothAdaptedRightFrameOn x W ε U₁ U₂ n₁ n₂ := by
  have hxu : ContDiffOn ℝ 2 (partialU x) D := contDiffOn_partialU hD hx (by norm_num)
  have hxv : ContDiffOn ℝ 2 (partialV x) D := contDiffOn_partialV hD hx (by norm_num)
  have hdet_cd : ContDiffOn ℝ 2 (fun q ↦ coeffE x q * coeffG x q - coeffF x q ^ 2) D :=
    ((contDiffOn_r42Inner hxu hxu).mul (contDiffOn_r42Inner hxv hxv)).sub
      ((contDiffOn_r42Inner hxu hxv).pow 2)
  obtain ⟨v₀, w₀, hvw_det, hQ₁p⟩ : ∃ v₀ w₀ : ℝ × ℝ, v₀.1 * w₀.2 - v₀.2 * w₀.1 ≠ 0 ∧
      r42Quad (pushforwardVec x (fun _ ↦ v₀) p) ≠ 0 := by
    by_cases hEp : coeffE x p ≠ 0
    · exact ⟨(1, 0), (0, 1), by norm_num, by
        rw [pushforwardVec_def, one_smul, zero_smul, add_zero, r42Quad_def, ← coeffE_def]
        exact hEp⟩
    · push Not at hEp
      have hFp : coeffF x p ≠ 0 := fun hF0 ↦ by
        have hl := hlor; rw [isLorentzianAt_def, hEp, hF0] at hl; norm_num at hl
      by_cases hGp : coeffG x p ≠ 0
      · exact ⟨(0, 1), (1, 0), by norm_num, by
          rw [pushforwardVec_def, zero_smul, one_smul, zero_add, r42Quad_def, ← coeffG_def]
          exact hGp⟩
      · push Not at hGp
        refine ⟨(1, 1), (0, 1), by norm_num, ?_⟩
        rw [pushforwardVec_def, one_smul, one_smul, r42Quad_add, r42Quad_def, r42Quad_def,
          ← coeffE_def, ← coeffF_def, ← coeffG_def, hEp, hGp]
        intro h0; apply hFp; linarith
  let Y₁ : ℝ × ℝ → Fin 4 → ℝ := pushforwardVec x (fun _ ↦ v₀)
  let Y₂_raw : ℝ × ℝ → Fin 4 → ℝ := pushforwardVec x (fun _ ↦ w₀)
  have hY₁_cd : ContDiffOn ℝ 2 Y₁ D := (hxu.const_smul v₀.1).add (hxv.const_smul v₀.2)
  have hY₂r_cd : ContDiffOn ℝ 2 Y₂_raw D := (hxu.const_smul w₀.1).add (hxv.const_smul w₀.2)
  let Q₁ : ℝ × ℝ → ℝ := fun q ↦ r42Quad (Y₁ q)
  have hQ₁_cd : ContDiffOn ℝ 2 Q₁ D := contDiffOn_r42Quad hY₁_cd
  let ε : ℝ := if 0 < Q₁ p then 1 else -1
  have hε : ε = 1 ∨ ε = -1 := by dsimp [ε]; split_ifs <;> simp
  have hε2 : ε ^ 2 = 1 := by rcases hε with h | h <;> simp [h]
  have hnegε2 : (-ε) ^ 2 = 1 := by linarith [hε2]
  have hεQ₁_pos_p : 0 < ε * Q₁ p := by
    dsimp [ε]
    split_ifs with hpos <;> [linarith; linarith [lt_of_le_of_ne (le_of_not_gt hpos) hQ₁p]]
  let α_tan : ℝ × ℝ → ℝ := fun q ↦ r42Inner (Y₂_raw q) (Y₁ q) / Q₁ q
  let w_orth : ℝ × ℝ → ℝ × ℝ := fun q ↦ w₀ - α_tan q • v₀
  let Y₂_orth : ℝ × ℝ → Fin 4 → ℝ := pushforwardVec x w_orth
  let Q₂ : ℝ × ℝ → ℝ := fun q ↦ r42Quad (Y₂_orth q)
  have hY₂o_eq : ∀ q, Y₂_orth q = Y₂_raw q - α_tan q • Y₁ q := fun q ↦ by
    ext i; simp only [Y₂_orth, Y₂_raw, Y₁, w_orth, pushforwardVec_apply, Prod.fst_sub,
      Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Pi.sub_apply, Pi.smul_apply]; ring
  have hY₁₂_orth : ∀ q, Q₁ q ≠ 0 → r42Inner (Y₁ q) (Y₂_orth q) = 0 := fun q hq ↦ by
    rw [hY₂o_eq, r42Inner_sub_right, r42Inner_smul_right, r42Inner_comm (Y₁ q) (Y₂_raw q)]
    dsimp [α_tan, Q₁]; rw [← r42Quad_def, div_mul_cancel₀ _ hq, sub_self]
  have hgram_tan : ∀ q, Q₁ q ≠ 0 →
      Q₁ q * Q₂ q = (v₀.1 * w₀.2 - v₀.2 * w₀.1) ^ 2 *
        (coeffE x q * coeffG x q - coeffF x q ^ 2) := fun q hq ↦ by
    have hdet2 : Q₁ q * Q₂ q - r42Inner (Y₁ q) (Y₂_orth q) ^ 2 =
        (v₀.1 * (w₀.2 - α_tan q * v₀.2) - v₀.2 * (w₀.1 - α_tan q * v₀.1)) ^ 2 *
          (coeffE x q * coeffG x q - coeffF x q ^ 2) := by
      dsimp only [Q₁, Q₂, Y₁, Y₂_orth, w_orth]
      simp only [pushforwardVec_def, r42Quad_def, r42Inner_add_left, r42Inner_add_right,
        r42Inner_smul_left, r42Inner_smul_right, r42Inner_comm (partialV x q) (partialU x q),
        ← coeffE_def, ← coeffF_def, ← coeffG_def, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rwa [hY₁₂_orth q hq, zero_pow two_ne_zero, sub_zero,
      show v₀.1 * (w₀.2 - α_tan q * v₀.2) - v₀.2 * (w₀.1 - α_tan q * v₀.1) =
        v₀.1 * w₀.2 - v₀.2 * w₀.1 by ring] at hdet2
  let U₁ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (Real.sqrt (ε * Q₁ q))⁻¹ • v₀
  let U₂ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (Real.sqrt (-ε * Q₂ q))⁻¹ • w_orth q
  let X₁ : ℝ × ℝ → Fin 4 → ℝ := pushforwardVec x U₁
  let X₂ : ℝ × ℝ → Fin 4 → ℝ := pushforwardVec x U₂
  have hX₁_eq : ∀ q, X₁ q = (Real.sqrt (ε * Q₁ q))⁻¹ • Y₁ q := fun q ↦ by
    ext i; simp [X₁, U₁, Y₁, smul_eq_mul]; ring
  have hX₂_eq : ∀ q, X₂ q = (Real.sqrt (-ε * Q₂ q))⁻¹ • Y₂_orth q := fun q ↦ by
    ext i; simp [X₂, U₂, Y₂_orth, smul_eq_mul]; ring
  have hX₁_quad : ∀ q, 0 < ε * Q₁ q → r42Quad (X₁ q) = ε := fun q hq ↦ by
    rw [hX₁_eq]; exact r42Quad_inv_sqrt_smul hε2 hq (Y₁ q) rfl
  have hQ₂_pos : ∀ q, 0 < ε * Q₁ q → IsLorentzianAt x q → 0 < -ε * Q₂ q := fun q hq1 hql ↦ by
    have hQne : Q₁ q ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hq1; exact lt_irrefl 0 hq1
    have hprod : Q₁ q * Q₂ q < 0 := by
      rw [hgram_tan q hQne]; exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hvw_det) hql
    have hprod' : (ε * Q₁ q) * (-ε * Q₂ q) = -(Q₁ q * Q₂ q) := by
      calc (ε * Q₁ q) * (-ε * Q₂ q) = -(ε ^ 2 * (Q₁ q * Q₂ q)) := by ring
        _ = -(Q₁ q * Q₂ q) := by rw [hε2, one_mul]
    nlinarith [hprod, hprod', hq1]
  have hX₂_quad : ∀ q, 0 < -ε * Q₂ q → r42Quad (X₂ q) = -ε := fun q hq ↦ by
    rw [hX₂_eq]; exact r42Quad_inv_sqrt_smul hnegε2 hq (Y₂_orth q) rfl
  have hX₁₂_orth : ∀ q, 0 < ε * Q₁ q → r42Inner (X₁ q) (X₂ q) = 0 := fun q hq ↦ by
    have hQne : Q₁ q ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hq; exact lt_irrefl 0 hq
    rw [hX₁_eq, hX₂_eq, r42Inner_smul_left, r42Inner_smul_right, hY₁₂_orth q hQne, mul_zero,
      mul_zero]
  obtain ⟨v₁, v₂, hframe_p, hdet_p⟩ := exists_normal_completion_r42 hε
    (hX₁_quad p hεQ₁_pos_p) (hX₂_quad p (hQ₂_pos p hεQ₁_pos_p hlor)) (hX₁₂_orth p hεQ₁_pos_p)
  let z₁ : ℝ × ℝ → Fin 4 → ℝ := fun q ↦ normalProj x q v₁
  let z₂_raw : ℝ × ℝ → Fin 4 → ℝ := fun q ↦ normalProj x q v₂
  let z₂_orth : ℝ × ℝ → Fin 4 → ℝ := fun q ↦
    z₂_raw q - (r42Inner (z₂_raw q) (z₁ q) / r42Quad (z₁ q)) • z₁ q
  let n₁ : ℝ × ℝ → Fin 4 → ℝ := fun q ↦ (Real.sqrt (ε * r42Quad (z₁ q)))⁻¹ • z₁ q
  let n₂ : ℝ × ℝ → Fin 4 → ℝ := fun q ↦ (Real.sqrt (-ε * r42Quad (z₂_orth q)))⁻¹ • z₂_orth q
  have hv_norm : ∀ r : Fin 2, r42Inner (partialU x p) (![v₁, v₂] r) = 0 ∧
      r42Inner (partialV x p) (![v₁, v₂] r) = 0 := fun r ↦ by
    have hX1v : r42Inner (X₁ p) (![v₁, v₂] r) = 0 := by
      rw [r42Inner_def]; fin_cases r <;> [exact hframe_p.signedInner_of_ne (a := 0) (b := 2)
        (by decide); exact hframe_p.signedInner_of_ne (a := 0) (b := 3) (by decide)]
    have hX2v : r42Inner (X₂ p) (![v₁, v₂] r) = 0 := by
      rw [r42Inner_def]; fin_cases r <;> [exact hframe_p.signedInner_of_ne (a := 1) (b := 2)
        (by decide); exact hframe_p.signedInner_of_ne (a := 1) (b := 3) (by decide)]
    rw [hX₁_eq, r42Inner_smul_left] at hX1v
    have hY1v := (mul_eq_zero.mp hX1v).resolve_left
      (inv_ne_zero (Real.sqrt_ne_zero'.mpr hεQ₁_pos_p))
    rw [hX₂_eq, r42Inner_smul_left] at hX2v
    have hY2ov := (mul_eq_zero.mp hX2v).resolve_left
      (inv_ne_zero (Real.sqrt_ne_zero'.mpr (hQ₂_pos p hεQ₁_pos_p hlor)))
    have hY2v : r42Inner (Y₂_raw p) (![v₁, v₂] r) = 0 := by
      rwa [hY₂o_eq, r42Inner_sub_left, r42Inner_smul_left, hY1v, mul_zero, sub_zero] at hY2ov
    dsimp only [Y₁, Y₂_raw] at hY1v hY2v
    rw [pushforwardVec_def, r42Inner_add_left, r42Inner_smul_left, r42Inner_smul_left] at hY1v hY2v
    exact ⟨(mul_eq_zero.mp (by linear_combination w₀.2 * hY1v - v₀.2 * hY2v :
        (v₀.1 * w₀.2 - v₀.2 * w₀.1) * r42Inner (partialU x p) (![v₁, v₂] r) = 0)).resolve_left
        hvw_det,
      (mul_eq_zero.mp (by linear_combination -w₀.1 * hY1v + v₀.1 * hY2v :
        (v₀.1 * w₀.2 - v₀.2 * w₀.1) * r42Inner (partialV x p) (![v₁, v₂] r) = 0)).resolve_left
        hvw_det⟩
  have hz₁_p : z₁ p = v₁ :=
    (normalProj_eq_self_iff (isLorentzianAt_det_ne_zero hlor)).mpr (hv_norm 0)
  have hz₂r_p : z₂_raw p = v₂ :=
    (normalProj_eq_self_iff (isLorentzianAt_det_ne_zero hlor)).mpr (hv_norm 1)
  have hv₁_quad : r42Quad v₁ = ε := by
    rw [r42Quad_def, r42Inner_def]; exact hframe_p.signedInner_self 2
  have hv₂_quad : r42Quad v₂ = -ε := by
    rw [r42Quad_def, r42Inner_def]; exact hframe_p.signedInner_self 3
  have hz₂o_p : z₂_orth p = v₂ := by
    have hv12 : r42Inner v₂ v₁ = 0 := by
      rw [r42Inner_def]; exact hframe_p.signedInner_of_ne (a := 3) (b := 2) (by decide)
    dsimp [z₂_orth]; rw [hz₁_p, hz₂r_p, hv12, zero_div, zero_smul, sub_zero]
  have hn₁_p : n₁ p = v₁ := by
    dsimp [n₁]; rw [hz₁_p, hv₁_quad, ← sq, hε2, Real.sqrt_one, inv_one, one_smul]
  have hn₂_p : n₂ p = v₂ := by
    dsimp [n₂]; rw [hz₂o_p, hv₂_quad, neg_mul_neg, ← sq, hε2, Real.sqrt_one, inv_one, one_smul]
  have hisOpen_pos : ∀ {f : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}, IsOpen S → ContDiffOn ℝ 2 f S →
      IsOpen {q ∈ S | 0 < f q} := fun hS hf ↦ isOpen_iff_mem_nhds.mpr fun q ⟨hqS, hqf⟩ ↦
    Filter.eventually_and.mpr ⟨hS.mem_nhds hqS,
      (hf.continuousOn.continuousAt (hS.mem_nhds hqS)).eventually (lt_mem_nhds hqf)⟩
  have hpf_cd : ∀ {U : ℝ × ℝ → ℝ × ℝ} {S : Set (ℝ × ℝ)}, S ⊆ D → ContDiffOn ℝ 2 U S →
      ContDiffOn ℝ 2 (pushforwardVec x U) S := fun hSD hU ↦
    ((contDiff_fst.comp_contDiffOn hU).smul (hxu.mono hSD)).add
      ((contDiff_snd.comp_contDiffOn hU).smul (hxv.mono hSD))
  let W₀ : Set (ℝ × ℝ) := {q ∈ D | coeffE x q * coeffG x q - coeffF x q ^ 2 < 0 ∧ 0 < ε * Q₁ q}
  have hW₀_D : W₀ ⊆ D := fun _ hq ↦ hq.1
  have hW₀_open : IsOpen W₀ := isOpen_iff_mem_nhds.mpr fun q ⟨hqD, hql, hqQ⟩ ↦
    Filter.eventually_and.mpr ⟨hD.mem_nhds hqD, Filter.eventually_and.mpr
      ⟨(hdet_cd.continuousOn.continuousAt (hD.mem_nhds hqD)).eventually (gt_mem_nhds hql),
        ((contDiffOn_const.mul hQ₁_cd).continuousOn.continuousAt (hD.mem_nhds hqD)).eventually
          (lt_mem_nhds hqQ)⟩⟩
  have hpW₀ : p ∈ W₀ := ⟨hp, hlor, hεQ₁_pos_p⟩
  have hQ₁_ne_W₀ : ∀ q ∈ W₀, Q₁ q ≠ 0 := fun q ⟨_, _, hq⟩ h0 ↦ by
    rw [h0, mul_zero] at hq; exact lt_irrefl 0 hq
  have hα_cd : ContDiffOn ℝ 2 α_tan W₀ :=
    ((contDiffOn_r42Inner hY₂r_cd hY₁_cd).mono hW₀_D).div (hQ₁_cd.mono hW₀_D) hQ₁_ne_W₀
  have hw_cd : ContDiffOn ℝ 2 w_orth W₀ := contDiffOn_const.sub (hα_cd.smul contDiffOn_const)
  have hY₂o_cd : ContDiffOn ℝ 2 Y₂_orth W₀ := hpf_cd hW₀_D hw_cd
  have hsqrt_cd : ∀ {f : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}, IsOpen S → ContDiffOn ℝ 2 f S →
      (∀ q ∈ S, 0 < f q) → ContDiffOn ℝ 2 (fun q ↦ (Real.sqrt (f q))⁻¹) S := fun hSo hf hpos q hq ↦
    ((hf.contDiffAt (hSo.mem_nhds hq)).sqrt (hpos q hq).ne').inv
      (Real.sqrt_ne_zero'.mpr (hpos q hq)) |>.contDiffWithinAt
  have hU₁_cd : ContDiffOn ℝ 2 U₁ W₀ := (hsqrt_cd hW₀_open (contDiffOn_const.mul
    (hQ₁_cd.mono hW₀_D)) fun _ hq ↦ hq.2.2).smul contDiffOn_const
  have hU₂_cd : ContDiffOn ℝ 2 U₂ W₀ := (hsqrt_cd hW₀_open
    (contDiffOn_const.mul (contDiffOn_r42Quad hY₂o_cd)) fun q hq ↦ hQ₂_pos q hq.2.2 hq.2.1).smul
    hw_cd
  have hz₁_cd : ContDiffOn ℝ 2 z₁ W₀ := contDiffOn_normalProj_comp hD hW₀_D
    (hx.of_le (by norm_num)) (fun _ hq ↦ hq.2.1) contDiffOn_const
  have hz₂r_cd : ContDiffOn ℝ 2 z₂_raw W₀ := contDiffOn_normalProj_comp hD hW₀_D
    (hx.of_le (by norm_num)) (fun _ hq ↦ hq.2.1) contDiffOn_const
  let W₁ : Set (ℝ × ℝ) := {q ∈ W₀ | 0 < ε * r42Quad (z₁ q)}
  have hW₁_W₀ : W₁ ⊆ W₀ := fun _ hq ↦ hq.1
  have hW₁_open : IsOpen W₁ :=
    hisOpen_pos hW₀_open (contDiffOn_const.mul (contDiffOn_r42Quad hz₁_cd))
  have hz₁_ne_W₁ : ∀ q ∈ W₁, r42Quad (z₁ q) ≠ 0 := fun q ⟨_, hq⟩ h0 ↦ by
    rw [h0, mul_zero] at hq; exact lt_irrefl 0 hq
  have hz₂o_cd : ContDiffOn ℝ 2 z₂_orth W₁ := (hz₂r_cd.mono hW₁_W₀).sub
    ((((contDiffOn_r42Inner hz₂r_cd hz₁_cd).mono hW₁_W₀).div
      ((contDiffOn_r42Quad hz₁_cd).mono hW₁_W₀) hz₁_ne_W₁).smul (hz₁_cd.mono hW₁_W₀))
  let W₂ : Set (ℝ × ℝ) := {q ∈ W₁ | 0 < -ε * r42Quad (z₂_orth q)}
  have hW₂_W₁ : W₂ ⊆ W₁ := fun _ hq ↦ hq.1
  have hW₂_W₀ : W₂ ⊆ W₀ := hW₂_W₁.trans hW₁_W₀
  have hW₂_open : IsOpen W₂ := hisOpen_pos hW₁_open
    (contDiffOn_const.mul (contDiffOn_r42Quad hz₂o_cd))
  have hn₁_cd : ContDiffOn ℝ 2 n₁ W₂ := (hsqrt_cd hW₂_open (contDiffOn_const.mul
    ((contDiffOn_r42Quad hz₁_cd).mono hW₂_W₀)) fun _ hq ↦ hq.1.2).smul (hz₁_cd.mono hW₂_W₀)
  have hn₂_cd : ContDiffOn ℝ 2 n₂ W₂ := (hsqrt_cd hW₂_open (contDiffOn_const.mul
    ((contDiffOn_r42Quad hz₂o_cd).mono hW₂_W₁)) fun _ hq ↦ hq.2).smul (hz₂o_cd.mono hW₂_W₁)
  have hX₁_cd : ContDiffOn ℝ 2 X₁ W₂ := hpf_cd (hW₂_W₀.trans hW₀_D) (hU₁_cd.mono hW₂_W₀)
  have hX₂_cd : ContDiffOn ℝ 2 X₂ W₂ := hpf_cd (hW₂_W₀.trans hW₀_D) (hU₂_cd.mono hW₂_W₀)
  let W : Set (ℝ × ℝ) := {q ∈ W₂ | 0 < Matrix.det ![X₁ q, X₂ q, n₁ q, n₂ q]}
  have hW_W₂ : W ⊆ W₂ := fun _ hq ↦ hq.1
  have hW_W₀ : W ⊆ W₀ := hW_W₂.trans hW₂_W₀
  have hW_open : IsOpen W := hisOpen_pos hW₂_open (contDiffOn_det4 hX₁_cd hX₂_cd hn₁_cd hn₂_cd)
  have hpW : p ∈ W := ⟨⟨⟨hpW₀, by rw [hz₁_p, hv₁_quad, ← sq, hε2]; norm_num⟩,
    by rw [hz₂o_p, hv₂_quad, neg_mul_neg, ← sq, hε2]; norm_num⟩,
    by rw [hn₁_p, hn₂_p, hdet_p]; norm_num⟩
  refine ⟨W, ε, U₁, U₂, n₁, n₂, hW_W₀.trans hW₀_D, hpW, fun _ hq ↦ (hW_W₀ hq).2.1,
    hW_open, hU₁_cd.mono hW_W₀, hU₂_cd.mono hW_W₀,
    hn₁_cd.mono hW_W₂, hn₂_cd.mono hW_W₂, fun q hq ↦ ?_⟩
  have hq_det : coeffE x q * coeffG x q - coeffF x q ^ 2 ≠ 0 := ne_of_lt (hW_W₀ hq).2.1
  have htan1 : tangentProj x q (X₁ q) = X₁ q := tangentProj_linear_comb hq_det _ _
  have htan2 : tangentProj x q (X₂ q) = X₂ q := tangentProj_linear_comb hq_det _ _
  have hnorm_idem : ∀ w, normalProj x q (normalProj x q w) = normalProj x q w := fun w ↦
    (normalProj_eq_self_iff hq_det).mpr
      ⟨r42Inner_partialU_normalProj hq_det w, r42Inner_partialV_normalProj hq_det w⟩
  have hnorm1 : normalProj x q (n₁ q) = n₁ q := by dsimp [n₁, z₁]; rw [normalProj_smul, hnorm_idem]
  have hnorm2 : normalProj x q (n₂ q) = n₂ q := by
    dsimp [n₂, z₂_orth, z₂_raw]
    rw [normalProj_smul, normalProj_sub, normalProj_smul, hnorm_idem, hnorm_idem]
  have htn_orth : ∀ u w, tangentProj x q u = u → normalProj x q w = w → r42Inner u w = 0 :=
    fun u w hu hw ↦ by rw [← hu, ← hw]; exact r42Inner_tangentProj_normalProj hq_det u w
  have hn₁_quad : r42Quad (n₁ q) = ε :=
    r42Quad_inv_sqrt_smul hε2 (hW_W₂ hq).1.2 (z₁ q) rfl
  have hn₂_quad : r42Quad (n₂ q) = -ε :=
    r42Quad_inv_sqrt_smul hnegε2 (hW_W₂ hq).2 (z₂_orth q) rfl
  have hn₁₂_orth : r42Inner (n₁ q) (n₂ q) = 0 := by
    have hzne : r42Quad (z₁ q) ≠ 0 := hz₁_ne_W₁ q (hW_W₂ hq).1
    dsimp [n₁, n₂, z₂_orth]
    rw [r42Inner_smul_left, r42Inner_smul_right, r42Inner_sub_right, r42Inner_smul_right,
      r42Inner_comm (z₁ q) (z₂_raw q), ← r42Quad_def, div_mul_cancel₀ _ hzne, sub_self,
      mul_zero, mul_zero]
  have hframe_q : PseudoEuclidean.IsPseudoOrthonormalFrame r42Sign ![ε, -ε, ε, -ε]
      ![X₁ q, X₂ q, n₁ q, n₂ q] :=
    isPseudoOrthonormalFrame_r42_of_inner hε2 (hX₁_quad q (hW_W₀ hq).2.2)
      (hX₂_quad q (hQ₂_pos q (hW_W₀ hq).2.2 (hW_W₀ hq).2.1)) hn₁_quad hn₂_quad
      (hX₁₂_orth q (hW_W₀ hq).2.2) (htn_orth _ _ htan1 hnorm1) (htn_orth _ _ htan1 hnorm2)
      (htn_orth _ _ htan2 hnorm1) (htn_orth _ _ htan2 hnorm2) hn₁₂_orth
  have hdet_sq := det_sq_eq_one_of_isPseudoOrthonormalFrame hframe_q
  exact ⟨hε, htan1, htan2, hnorm1, hnorm2, hframe_q, by nlinarith [hdet_sq, hq.2]⟩

end AdaptedFrames

/-! ### 3. Gauss & Ricci Equations, Frame Independence, and Curvatures -/

section GaussRicci

private lemma ambient_curvature_eq_zero {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    {U₁ U₂ : ℝ × ℝ → ℝ × ℝ} {Z : ℝ × ℝ → Fin 4 → ℝ}
    (hU₁ : ContDiffOn ℝ 1 U₁ W) (hU₂ : ContDiffOn ℝ 1 U₂ W) (hZ : ContDiffOn ℝ 2 Z W)
    {p : ℝ × ℝ} (hp : p ∈ W) :
    ambientCovDeriv U₁ (ambientCovDeriv U₂ Z) p -
      ambientCovDeriv U₂ (ambientCovDeriv U₁ Z) p -
      ambientCovDeriv (paramLieBracket U₁ U₂) Z p = 0 := by
  have hZu := (contDiffOn_partialU hW hZ (m := 1) (by norm_num)).contDiffAt (hW.mem_nhds hp)
    |>.differentiableAt one_ne_zero
  have hZv := (contDiffOn_partialV hW hZ (m := 1) (by norm_num)).contDiffAt (hW.mem_nhds hp)
    |>.differentiableAt one_ne_zero
  have hexp : ∀ {A B : ℝ × ℝ → ℝ × ℝ}, ContDiffOn ℝ 1 B W →
      ambientCovDeriv A (ambientCovDeriv B Z) p =
        ((A p).1 * partialU (Prod.fst ∘ B) p + (A p).2 * partialV (Prod.fst ∘ B) p) •
          partialU Z p +
        ((A p).1 * partialU (Prod.snd ∘ B) p + (A p).2 * partialV (Prod.snd ∘ B) p) •
          partialV Z p +
        ((A p).1 * (B p).1) • partialUU Z p +
        ((A p).1 * (B p).2 + (A p).2 * (B p).1) • partialUV Z p +
        ((A p).2 * (B p).2) • partialVV Z p := fun {A B} hB ↦ by
    have dB := (hB.contDiffAt (hW.mem_nhds hp)).differentiableAt one_ne_zero
    have dB1 : DifferentiableAt ℝ (Prod.fst ∘ B) p := differentiableAt_fst.comp p dB
    have dB2 : DifferentiableAt ℝ (Prod.snd ∘ B) p := differentiableAt_snd.comp p dB
    have hpu : partialU (ambientCovDeriv B Z) p =
        partialU (Prod.fst ∘ B) p • partialU Z p + (B p).1 • partialUU Z p +
        (partialU (Prod.snd ∘ B) p • partialV Z p + (B p).2 • partialUV Z p) := by
      change partialU (fun q ↦ (Prod.fst ∘ B) q • partialU Z q +
        (Prod.snd ∘ B) q • partialV Z q) p = _
      rw [partialU_add (f := fun q ↦ (Prod.fst ∘ B) q • partialU Z q)
          (g := fun q ↦ (Prod.snd ∘ B) q • partialV Z q) (dB1.smul hZu) (dB2.smul hZv),
        partialU_smul dB1 hZu, partialU_smul dB2 hZv]; rfl
    have hpv : partialV (ambientCovDeriv B Z) p =
        partialV (Prod.fst ∘ B) p • partialU Z p + (B p).1 • partialUV Z p +
        (partialV (Prod.snd ∘ B) p • partialV Z p + (B p).2 • partialVV Z p) := by
      change partialV (fun q ↦ (Prod.fst ∘ B) q • partialU Z q +
        (Prod.snd ∘ B) q • partialV Z q) p = _
      rw [partialV_add (f := fun q ↦ (Prod.fst ∘ B) q • partialU Z q)
          (g := fun q ↦ (Prod.snd ∘ B) q • partialV Z q) (dB1.smul hZu) (dB2.smul hZv),
        partialV_smul dB1 hZu, partialV_smul dB2 hZv, ← partialVU_def,
        ← partialUV_eq_partialVU hW hZ hp]; rfl
    rw [ambientCovDeriv_def, hpu, hpv]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hexp hU₂, hexp hU₁, ambientCovDeriv_def, paramLieBracket_def]
  ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring

private lemma r42Inner_tangentProj_eq_of_tangent {x : ℝ × ℝ → Fin 4 → ℝ} {p : ℝ × ℝ}
    (hlor : IsLorentzianAt x p) {w X : Fin 4 → ℝ} (hX : tangentProj x p X = X) :
    r42Inner (tangentProj x p w) X = r42Inner w X := by
  have h : r42Inner (normalProj x p w) X = 0 := by
    rw [← hX, r42Inner_comm]
    exact r42Inner_tangentProj_normalProj (isLorentzianAt_det_ne_zero hlor) X w
  rw [normalProj_def, r42Inner_sub_left] at h; linarith

private lemma r42Inner_normalProj_eq_of_normal {x : ℝ × ℝ → Fin 4 → ℝ} {p : ℝ × ℝ}
    (hlor : IsLorentzianAt x p) {w n : Fin 4 → ℝ} (hn : normalProj x p n = n) :
    r42Inner (normalProj x p w) n = r42Inner w n := by
  rw [normalProj_def x p w, r42Inner_sub_left, ← hn,
    r42Inner_tangentProj_normalProj (isLorentzianAt_det_ne_zero hlor) w n, sub_zero]

private lemma ambientCovDeriv_split {x : ℝ × ℝ → Fin 4 → ℝ} {D W : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hW : IsOpen W) (hWD : W ⊆ D) (hx : ContDiffOn ℝ 2 x D)
    (hlor : ∀ q ∈ W, IsLorentzianAt x q) {B : ℝ × ℝ → ℝ × ℝ} (hB : ContDiffOn ℝ 2 B W)
    {Z : ℝ × ℝ → Fin 4 → ℝ} (hZ : ContDiffOn ℝ 2 Z W) {p : ℝ × ℝ} (hp : p ∈ W) :
    ContDiffOn ℝ 1 (tangentCovDeriv x B Z) W ∧ ContDiffOn ℝ 1 (normalCovDeriv x B Z) W ∧
      ∀ A : ℝ × ℝ → ℝ × ℝ, ambientCovDeriv A (ambientCovDeriv B Z) p =
        ambientCovDeriv A (tangentCovDeriv x B Z) p +
          ambientCovDeriv A (normalCovDeriv x B Z) p := by
  have hBZ : ContDiffOn ℝ 1 (ambientCovDeriv B Z) W :=
    ((contDiff_fst.comp_contDiffOn (hB.of_le (by norm_num))).smul
      (contDiffOn_partialU hW hZ (by norm_num))).add
    ((contDiff_snd.comp_contDiffOn (hB.of_le (by norm_num))).smul
      (contDiffOn_partialV hW hZ (by norm_num)))
  have hT' : ContDiffOn ℝ 1 (tangentCovDeriv x B Z) W :=
    contDiffOn_tangentProj_comp hD hWD hx hlor hBZ
  have hN' : ContDiffOn ℝ 1 (normalCovDeriv x B Z) W :=
    contDiffOn_normalProj_comp hD hWD hx hlor hBZ
  have hdT := (hT'.contDiffAt (hW.mem_nhds hp)).differentiableAt one_ne_zero
  have hdN := (hN'.contDiffAt (hW.mem_nhds hp)).differentiableAt one_ne_zero
  refine ⟨hT', hN', fun A ↦ ?_⟩
  have heq : ambientCovDeriv B Z = fun q ↦ tangentCovDeriv x B Z q + normalCovDeriv x B Z q := by
    ext q i; simp [tangentCovDeriv_def, normalCovDeriv_def, normalProj_def]
  rw [heq, ambientCovDeriv_def, partialU_add hdT hdN, partialV_add hdT hdN]
  ext i; simp only [ambientCovDeriv_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- **Gauss equation** in any local `C²` adapted right-oriented frame along a `C³` Lorentz
surface. -/
theorem gauss_equation_frame {x : ℝ × ℝ → Fin 4 → ℝ} {D W : Set (ℝ × ℝ)} {ε : ℝ}
    {U₁ U₂ : ℝ × ℝ → ℝ × ℝ} {n₁ n₂ : ℝ × ℝ → Fin 4 → ℝ} {p : ℝ × ℝ}
    (hD : IsOpen D) (hx : ContDiffOn ℝ 3 x D) (hWD : W ⊆ D) (hp : p ∈ W)
    (hlor : ∀ q ∈ W, IsLorentzianAt x q)
    (hf : IsSmoothAdaptedRightFrameOn x W ε U₁ U₂ n₁ n₂) :
    -r42Inner (surfaceRiemannCurv x U₁ U₂ (pushforwardVec x U₂) p) (pushforwardVec x U₁ p) =
      -r42Inner (secondFF x p (U₁ p) (U₁ p)) (secondFF x p (U₂ p) (U₂ p)) +
        r42Quad (secondFF x p (U₁ p) (U₂ p)) := by
  rcases hf with ⟨hW, hU₁, hU₂, _, _, hfp⟩
  let X₁ := pushforwardVec x U₁; let X₂ := pushforwardVec x U₂
  have hxu : ContDiffOn ℝ 2 (partialU x) W := (contDiffOn_partialU hD hx (by norm_num)).mono hWD
  have hxv : ContDiffOn ℝ 2 (partialV x) W := (contDiffOn_partialV hD hx (by norm_num)).mono hWD
  have hX₁_cd : ContDiffOn ℝ 2 X₁ W :=
    ((contDiff_fst.comp_contDiffOn hU₁).smul hxu).add ((contDiff_snd.comp_contDiffOn hU₁).smul hxv)
  have hX₂_cd : ContDiffOn ℝ 2 X₂ W :=
    ((contDiff_fst.comp_contDiffOn hU₂).smul hxu).add ((contDiff_snd.comp_contDiffOn hU₂).smul hxv)
  have hflat := congrArg (fun v ↦ r42Inner v (X₁ p))
    (ambient_curvature_eq_zero hW (hU₁.of_le (by norm_num)) (hU₂.of_le (by norm_num)) hX₂_cd hp)
  simp only [r42Inner_zero_left] at hflat
  have hstep : ∀ {A B : ℝ × ℝ → ℝ × ℝ}, ContDiffOn ℝ 2 B W →
      r42Inner (ambientCovDeriv A (ambientCovDeriv B X₂) p) (X₁ p) =
        r42Inner (tangentCovDeriv x A (tangentCovDeriv x B X₂) p) (X₁ p) -
          r42Inner (secondFF x p (A p) (U₁ p)) (secondFF x p (B p) (U₂ p)) := fun {A B} hB ↦ by
    obtain ⟨_, hN_cd, hsum⟩ :=
      ambientCovDeriv_split hD hW hWD (hx.of_le (by norm_num)) hlor hB hX₂_cd hp
    have hN_eq : normalCovDeriv x B X₂ p = secondFF x p (B p) (U₂ p) := by
      have hg := ambientCovDeriv_pushforwardVec_eq_gauss hD hW hWD (hx.of_le (by norm_num))
        (hU₂.of_le (by norm_num)) hp (hlor p hp) (U := B)
      rw [normalCovDeriv_def, normalProj_def]; ext i
      have hgi := congrFun hg i
      simp only [tangentCovDeriv_def, Pi.add_apply, Pi.sub_apply] at hgi ⊢
      linarith
    have hdN := (hN_cd.contDiffAt (hW.mem_nhds hp)).differentiableAt one_ne_zero
    have hdX₁ := ((hX₁_cd.of_le (m := 1) (by norm_num)).contDiffAt
      (hW.mem_nhds hp)).differentiableAt one_ne_zero
    have horth : ∀ᶠ q in 𝓝 p, r42Inner (normalCovDeriv x B X₂ q) (X₁ q) = 0 :=
      Filter.Eventually.mono (hW.mem_nhds hp) fun q hq ↦ by
        dsimp only [X₁]
        rw [normalCovDeriv_def, ← (hfp q hq).2.1, r42Inner_comm]
        exact r42Inner_tangentProj_normalProj (isLorentzianAt_det_ne_zero (hlor q hq)) _ _
    rw [hsum A, r42Inner_add_left,
      ← r42Inner_tangentProj_eq_of_tangent (hlor p hp) (hfp p hp).2.1, ← tangentCovDeriv_def,
      r42Inner_ambientCovDeriv_eq_neg horth hdN hdX₁ A, hN_eq,
      ambientCovDeriv_pushforwardVec_eq_gauss hD hW hWD (hx.of_le (by norm_num))
        (hU₁.of_le (by norm_num)) hp (hlor p hp), r42Inner_add_right,
      show r42Inner (secondFF x p (B p) (U₂ p)) (tangentCovDeriv x A X₁ p) = 0 by
        rw [secondFF_def, tangentCovDeriv_def, r42Inner_comm]
        exact r42Inner_tangentProj_normalProj (isLorentzianAt_det_ne_zero (hlor p hp)) _ _,
      zero_add, r42Inner_comm (secondFF x p (B p) (U₂ p))]
    ring
  have hlie : r42Inner (ambientCovDeriv (paramLieBracket U₁ U₂) X₂ p) (X₁ p) =
      r42Inner (tangentCovDeriv x (paramLieBracket U₁ U₂) X₂ p) (X₁ p) := by
    rw [← r42Inner_tangentProj_eq_of_tangent (hlor p hp) (hfp p hp).2.1, ← tangentCovDeriv_def]
  rw [surfaceRiemannCurv_def]; rw [r42Inner_sub_left, r42Inner_sub_left] at hflat ⊢
  rw [hstep hU₂, hstep hU₁, hlie, secondFF_symm x p (U₂ p) (U₁ p), ← r42Quad_def] at hflat
  linarith [hflat]

/-- **Ricci equation** in any local `C²` adapted right-oriented frame along a `C³` Lorentz
surface. -/
theorem ricci_equation_frame {x : ℝ × ℝ → Fin 4 → ℝ} {D W : Set (ℝ × ℝ)} {ε : ℝ}
    {U₁ U₂ : ℝ × ℝ → ℝ × ℝ} {n₁ n₂ : ℝ × ℝ → Fin 4 → ℝ} {p : ℝ × ℝ}
    (hD : IsOpen D) (hx : ContDiffOn ℝ 3 x D) (hWD : W ⊆ D) (hp : p ∈ W)
    (hlor : ∀ q ∈ W, IsLorentzianAt x q)
    (hf : IsSmoothAdaptedRightFrameOn x W ε U₁ U₂ n₁ n₂) :
    r42Inner (surfaceNormalCurv x U₁ U₂ n₂ p) (n₁ p) =
      r42Inner (shapeOpAt x p (n₁ p) (pushforwardVec x U₁ p))
          (shapeOpAt x p (n₂ p) (pushforwardVec x U₂ p)) -
        r42Inner (shapeOpAt x p (n₂ p) (pushforwardVec x U₁ p))
          (shapeOpAt x p (n₁ p) (pushforwardVec x U₂ p)) := by
  rcases hf with ⟨hW, hU₁, hU₂, hn₁, hn₂, hfp⟩
  have hflat := congrArg (fun v ↦ r42Inner v (n₁ p))
    (ambient_curvature_eq_zero hW (hU₁.of_le (by norm_num)) (hU₂.of_le (by norm_num)) hn₂ hp)
  simp only [r42Inner_zero_left] at hflat
  have hstep : ∀ {A B : ℝ × ℝ → ℝ × ℝ}, ContDiffOn ℝ 2 B W →
      r42Inner (ambientCovDeriv A (ambientCovDeriv B n₂) p) (n₁ p) =
        r42Inner (normalCovDeriv x A (normalCovDeriv x B n₂) p) (n₁ p) -
          r42Inner (shapeOpAt x p (n₁ p) (pushforwardVec x A p))
            (shapeOpAt x p (n₂ p) (pushforwardVec x B p)) := fun {A B} hB ↦ by
    obtain ⟨hT_cd, _, hsum⟩ :=
      ambientCovDeriv_split hD hW hWD (hx.of_le (by norm_num)) hlor hB hn₂ hp
    have hdT := (hT_cd.contDiffAt (hW.mem_nhds hp)).differentiableAt one_ne_zero
    have hdn₁ := ((hn₁.of_le (m := 1) (by norm_num)).contDiffAt
      (hW.mem_nhds hp)).differentiableAt one_ne_zero
    have horth : ∀ᶠ q in 𝓝 p, r42Inner (tangentCovDeriv x B n₂ q) (n₁ q) = 0 :=
      Filter.Eventually.mono (hW.mem_nhds hp) fun q hq ↦ by
        rw [tangentCovDeriv_def, ← (hfp q hq).2.2.2.1]
        exact r42Inner_tangentProj_normalProj (isLorentzianAt_det_ne_zero (hlor q hq)) _ _
    have htan_B : tangentProj x p (tangentCovDeriv x B n₂ p) = tangentCovDeriv x B n₂ p := by
      rw [tangentCovDeriv_def, tangentProj_def]
      exact tangentProj_linear_comb (isLorentzianAt_det_ne_zero (hlor p hp)) _ _
    have hsA := shapeOperator_eq_shapeOpAt hD hW hWD (hx.of_le (by norm_num)) hp (hlor p hp) A
      (hn₁.of_le (by norm_num)) fun q hq ↦ (hfp q hq).2.2.2.1
    have hsB := shapeOperator_eq_shapeOpAt hD hW hWD (hx.of_le (by norm_num)) hp (hlor p hp) B
      (hn₂.of_le (by norm_num)) fun q hq ↦ (hfp q hq).2.2.2.2.1
    have hnegA : tangentProj x p (ambientCovDeriv A n₁ p) =
        -shapeOpAt x p (n₁ p) (pushforwardVec x A p) := by rw [← hsA, shapeOperator_def, neg_neg]
    have hnegB : tangentCovDeriv x B n₂ p = -shapeOpAt x p (n₂ p) (pushforwardVec x B p) := by
      rw [← hsB, shapeOperator_def, tangentCovDeriv_def, neg_neg]
    have h1 : r42Inner (ambientCovDeriv A (tangentCovDeriv x B n₂) p) (n₁ p) =
        -r42Inner (shapeOpAt x p (n₁ p) (pushforwardVec x A p))
          (shapeOpAt x p (n₂ p) (pushforwardVec x B p)) := by
      rw [r42Inner_ambientCovDeriv_eq_neg horth hdT hdn₁ A,
        r42Inner_comm (tangentCovDeriv x B n₂ p),
        ← r42Inner_tangentProj_eq_of_tangent (hlor p hp) htan_B, hnegA, hnegB,
        r42Inner_neg_left, r42Inner_neg_right, neg_neg]
    have h2 : r42Inner (ambientCovDeriv A (normalCovDeriv x B n₂) p) (n₁ p) =
        r42Inner (normalCovDeriv x A (normalCovDeriv x B n₂) p) (n₁ p) := by
      rw [← r42Inner_normalProj_eq_of_normal (hlor p hp) (hfp p hp).2.2.2.1, ← normalCovDeriv_def]
    rw [hsum A, r42Inner_add_left, h1, h2]; ring
  have hlie : r42Inner (ambientCovDeriv (paramLieBracket U₁ U₂) n₂ p) (n₁ p) =
      r42Inner (normalCovDeriv x (paramLieBracket U₁ U₂) n₂ p) (n₁ p) := by
    rw [← r42Inner_normalProj_eq_of_normal (hlor p hp) (hfp p hp).2.2.2.1, ← normalCovDeriv_def]
  rw [surfaceNormalCurv_def]; rw [r42Inner_sub_left, r42Inner_sub_left] at hflat ⊢
  rw [hstep hU₂, hstep hU₁, hlie, r42Inner_comm (shapeOpAt x p (n₁ p) (pushforwardVec x U₂ p))]
    at hflat
  linarith [hflat]

/-- Commutator form `⟨[A_{n₂}, A_{n₁}] X₁, X₂⟩` of the Ricci equation. -/
theorem ricci_equation_frame_commutator {x : ℝ × ℝ → Fin 4 → ℝ} {D W : Set (ℝ × ℝ)} {ε : ℝ}
    {U₁ U₂ : ℝ × ℝ → ℝ × ℝ} {n₁ n₂ : ℝ × ℝ → Fin 4 → ℝ} {p : ℝ × ℝ}
    (hD : IsOpen D) (hx : ContDiffOn ℝ 3 x D) (hWD : W ⊆ D) (hp : p ∈ W)
    (hlor : ∀ q ∈ W, IsLorentzianAt x q)
    (hf : IsSmoothAdaptedRightFrameOn x W ε U₁ U₂ n₁ n₂) :
    r42Inner (surfaceNormalCurv x U₁ U₂ n₂ p) (n₁ p) =
      r42Inner (shapeOpAt x p (n₂ p) (shapeOpAt x p (n₁ p) (pushforwardVec x U₁ p)) -
        shapeOpAt x p (n₁ p) (shapeOpAt x p (n₂ p) (pushforwardVec x U₁ p)))
        (pushforwardVec x U₂ p) := by
  have hdet := isLorentzianAt_det_ne_zero (hlor p hp)
  have hX₂ := (hf.2.2.2.2.2 p hp).2.2.1
  rw [ricci_equation_frame hD hx hWD hp hlor hf, r42Inner_sub_left,
    r42Inner_shapeOpAt_selfAdjoint hdet (n₂ p) _ _ (tangentProj_shapeOpAt hdet _ _) hX₂,
    r42Inner_shapeOpAt_selfAdjoint hdet (n₁ p) _ _ (tangentProj_shapeOpAt hdet _ _) hX₂]

private lemma det_fin_four_rows (r₀ r₁ r₂ r₃ : Fin 4 → ℝ) :
    Matrix.det ![r₀, r₁, r₂, r₃] =
      r₀ 0 * (r₁ 1 * (r₂ 2 * r₃ 3 - r₂ 3 * r₃ 2) - r₁ 2 * (r₂ 1 * r₃ 3 - r₂ 3 * r₃ 1) +
        r₁ 3 * (r₂ 1 * r₃ 2 - r₂ 2 * r₃ 1)) -
      r₀ 1 * (r₁ 0 * (r₂ 2 * r₃ 3 - r₂ 3 * r₃ 2) - r₁ 2 * (r₂ 0 * r₃ 3 - r₂ 3 * r₃ 0) +
        r₁ 3 * (r₂ 0 * r₃ 2 - r₂ 2 * r₃ 0)) +
      r₀ 2 * (r₁ 0 * (r₂ 1 * r₃ 3 - r₂ 3 * r₃ 1) - r₁ 1 * (r₂ 0 * r₃ 3 - r₂ 3 * r₃ 0) +
        r₁ 3 * (r₂ 0 * r₃ 1 - r₂ 1 * r₃ 0)) -
      r₀ 3 * (r₁ 0 * (r₂ 1 * r₃ 2 - r₂ 2 * r₃ 1) - r₁ 1 * (r₂ 0 * r₃ 2 - r₂ 2 * r₃ 0) +
        r₁ 2 * (r₂ 0 * r₃ 1 - r₂ 1 * r₃ 0)) := by
  change Matrix.det (Matrix.of ![r₀, r₁, r₂, r₃]) = _
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]; simp [Matrix.det_fin_three, Fin.succAbove]; ring

private lemma det4_row23_comb (e₁ e₂ w₁ w₂ w₃ : Fin 4 → ℝ) (c₁ c₂ c₃ d₁ d₂ d₃ : ℝ) :
    Matrix.det ![e₁, e₂, c₁ • w₁ + c₂ • w₂ + c₃ • w₃, d₁ • w₁ + d₂ • w₂ + d₃ • w₃] =
      (c₁ * d₂ - c₂ * d₁) * Matrix.det ![e₁, e₂, w₁, w₂] +
      (c₁ * d₃ - c₃ * d₁) * Matrix.det ![e₁, e₂, w₁, w₃] +
      (c₂ * d₃ - c₃ * d₂) * Matrix.det ![e₁, e₂, w₂, w₃] := by
  simp only [det_fin_four_rows, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma det4_row01_comb (e₁ e₂ w₁ w₂ : Fin 4 → ℝ) (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) :
    Matrix.det ![a₁₁ • e₁ + a₁₂ • e₂, a₂₁ • e₁ + a₂₂ • e₂, w₁, w₂] =
      (a₁₁ * a₂₂ - a₁₂ * a₂₁) * Matrix.det ![e₁, e₂, w₁, w₂] := by
  simp only [det_fin_four_rows, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma det4_frame_norm_comb {X₁ X₂ n₁ n₂ : Fin 4 → ℝ}
    (hdet1 : Matrix.det ![X₁, X₂, n₁, n₂] = 1) (a₁ a₂ b₁ b₂ : ℝ) :
    Matrix.det ![X₁, X₂, a₁ • n₁ + a₂ • n₂, b₁ • n₁ + b₂ • n₂] = a₁ * b₂ - a₂ * b₁ := by
  have hz : ∀ u : Fin 4 → ℝ, Matrix.det ![X₁, X₂, u, 0] = 0 := fun u ↦ by simp [det_fin_four_rows]
  simpa [hz, hdet1] using det4_row23_comb X₁ X₂ n₁ n₂ 0 a₁ a₂ 0 b₁ b₂ 0

private lemma adaptedFrame_metric_coeffs {x : ℝ × ℝ → Fin 4 → ℝ} {p : ℝ × ℝ}
    {ε : ℝ} {u₁ u₂ : ℝ × ℝ} {n₁ n₂ : Fin 4 → ℝ}
    (hframe : PseudoEuclidean.IsPseudoOrthonormalFrame r42Sign ![ε, -ε, ε, -ε]
      ![pushforwardVec x (fun _ ↦ u₁) p, pushforwardVec x (fun _ ↦ u₂) p, n₁, n₂]) :
    (u₁.1 ^ 2 * coeffE x p + 2 * u₁.1 * u₁.2 * coeffF x p + u₁.2 ^ 2 * coeffG x p = ε) ∧
    (u₂.1 ^ 2 * coeffE x p + 2 * u₂.1 * u₂.2 * coeffF x p + u₂.2 ^ 2 * coeffG x p = -ε) ∧
    (u₁.1 * u₂.1 * coeffE x p + (u₁.1 * u₂.2 + u₁.2 * u₂.1) * coeffF x p +
      u₁.2 * u₂.2 * coeffG x p = 0) ∧
    ((u₁.1 * u₂.2 - u₁.2 * u₂.1) ^ 2 * (coeffE x p * coeffG x p - coeffF x p ^ 2) = -1) := by
  have hε2 : ε ^ 2 = 1 := hframe.isCausalSignVec 0
  have hpf : ∀ a b : ℝ × ℝ,
      r42Inner (pushforwardVec x (fun _ ↦ a) p) (pushforwardVec x (fun _ ↦ b) p) =
        a.1 * b.1 * coeffE x p + (a.1 * b.2 + a.2 * b.1) * coeffF x p +
          a.2 * b.2 * coeffG x p := fun a b ↦ by
    simp only [pushforwardVec_def, r42Inner_add_left, r42Inner_add_right, r42Inner_smul_left,
      r42Inner_smul_right, r42Inner_comm (partialV x p) (partialU x p),
      ← coeffE_def, ← coeffF_def, ← coeffG_def]; ring
  have h1 : u₁.1 ^ 2 * coeffE x p + 2 * u₁.1 * u₁.2 * coeffF x p + u₁.2 ^ 2 * coeffG x p = ε := by
    have h := hframe.signedInner_self 0
    rw [← r42Inner_def] at h
    change r42Inner (pushforwardVec x (fun _ ↦ u₁) p) (pushforwardVec x (fun _ ↦ u₁) p) = ε at h
    rw [hpf] at h; linarith
  have h2 : u₂.1 ^ 2 * coeffE x p + 2 * u₂.1 * u₂.2 * coeffF x p + u₂.2 ^ 2 * coeffG x p = -ε := by
    have h := hframe.signedInner_self 1
    rw [← r42Inner_def] at h
    change r42Inner (pushforwardVec x (fun _ ↦ u₂) p) (pushforwardVec x (fun _ ↦ u₂) p) = -ε at h
    rw [hpf] at h; linarith
  have h12 : u₁.1 * u₂.1 * coeffE x p + (u₁.1 * u₂.2 + u₁.2 * u₂.1) * coeffF x p +
      u₁.2 * u₂.2 * coeffG x p = 0 := by
    have h := hframe.signedInner_of_ne (a := 0) (b := 1) (by decide)
    rw [← r42Inner_def] at h
    change r42Inner (pushforwardVec x (fun _ ↦ u₁) p) (pushforwardVec x (fun _ ↦ u₂) p) = 0 at h
    rwa [hpf] at h
  refine ⟨h1, h2, h12, ?_⟩
  linear_combination (u₂.1 ^ 2 * coeffE x p + 2 * u₂.1 * u₂.2 * coeffF x p +
    u₂.2 ^ 2 * coeffG x p) * h1 + ε * h2 - (u₁.1 * u₂.1 * coeffE x p +
    (u₁.1 * u₂.2 + u₁.2 * u₂.1) * coeffF x p + u₁.2 * u₂.2 * coeffG x p) * h12 - hε2

/-- Pointwise frame independence of the Gauss equation RHS. -/
theorem gauss_rhs_eq_coord {x : ℝ × ℝ → Fin 4 → ℝ} {p : ℝ × ℝ} (hlor : IsLorentzianAt x p)
    {ε : ℝ} {u₁ u₂ : ℝ × ℝ} {n₁ n₂ : Fin 4 → ℝ}
    (hf : IsAdaptedRightFrameAt x p ε (pushforwardVec x (fun _ ↦ u₁) p)
      (pushforwardVec x (fun _ ↦ u₂) p) n₁ n₂) :
    -r42Inner (secondFF x p u₁ u₁) (secondFF x p u₂ u₂) + r42Quad (secondFF x p u₁ u₂) =
      (r42Inner (normalProj x p (partialUU x p)) (normalProj x p (partialVV x p)) -
        r42Quad (normalProj x p (partialUV x p))) /
        (coeffE x p * coeffG x p - coeffF x p ^ 2) := by
  have hdet := isLorentzianAt_det_ne_zero hlor
  have ⟨_, _, _, hMdet⟩ := adaptedFrame_metric_coeffs hf.2.2.2.2.2.1
  have hexp : -r42Inner (secondFF x p u₁ u₁) (secondFF x p u₂ u₂) + r42Quad (secondFF x p u₁ u₂) =
      -(u₁.1 * u₂.2 - u₁.2 * u₂.1) ^ 2 *
        (r42Inner (normalProj x p (partialUU x p)) (normalProj x p (partialVV x p)) -
          r42Quad (normalProj x p (partialUV x p))) := by
    simp only [secondFF_def, normalProj_add, normalProj_smul, r42Quad_def, r42Inner_add_left,
      r42Inner_add_right, r42Inner_smul_left, r42Inner_smul_right,
      r42Inner_comm (normalProj x p (partialUV x p)) (normalProj x p (partialUU x p)),
      r42Inner_comm (normalProj x p (partialVV x p)) (normalProj x p (partialUU x p)),
      r42Inner_comm (normalProj x p (partialVV x p)) (normalProj x p (partialUV x p))]
    ring
  rw [hexp]; field_simp [hdet]; linear_combination
    -(r42Inner (normalProj x p (partialUU x p)) (normalProj x p (partialVV x p)) -
      r42Quad (normalProj x p (partialUV x p))) * hMdet

/-- Pointwise frame independence of the Ricci equation RHS. -/
theorem ricci_rhs_eq_coord {x : ℝ × ℝ → Fin 4 → ℝ} {p : ℝ × ℝ} (hlor : IsLorentzianAt x p)
    {ε : ℝ} {u₁ u₂ : ℝ × ℝ} {n₁ n₂ : Fin 4 → ℝ}
    (hf : IsAdaptedRightFrameAt x p ε (pushforwardVec x (fun _ ↦ u₁) p)
      (pushforwardVec x (fun _ ↦ u₂) p) n₁ n₂) :
    r42Inner (shapeOpAt x p n₁ (pushforwardVec x (fun _ ↦ u₁) p))
        (shapeOpAt x p n₂ (pushforwardVec x (fun _ ↦ u₂) p)) -
      r42Inner (shapeOpAt x p n₂ (pushforwardVec x (fun _ ↦ u₁) p))
        (shapeOpAt x p n₁ (pushforwardVec x (fun _ ↦ u₂) p)) =
      (coeffG x p * Matrix.det ![partialU x p, partialV x p,
          normalProj x p (partialUU x p), normalProj x p (partialUV x p)] -
        coeffF x p * Matrix.det ![partialU x p, partialV x p,
          normalProj x p (partialUU x p), normalProj x p (partialVV x p)] +
        coeffE x p * Matrix.det ![partialU x p, partialV x p,
          normalProj x p (partialUV x p), normalProj x p (partialVV x p)]) /
        (coeffE x p * coeffG x p - coeffF x p ^ 2) ^ 2 := by
  set X₁ := pushforwardVec x (fun _ ↦ u₁) p; set X₂ := pushforwardVec x (fun _ ↦ u₂) p
  have hdet := isLorentzianAt_det_ne_zero hlor; have hframe := hf.2.2.2.2.2.1
  have htn : ∀ w v, tangentProj x p w = w → normalProj x p v = v → r42Inner w v = 0 :=
    fun w v hw hv ↦ by rw [← hw, ← hv]; exact r42Inner_tangentProj_normalProj hdet w v
  have hexp_tan : ∀ w, tangentProj x p w = w →
      w = (ε * r42Inner w X₁) • X₁ + (-ε * r42Inner w X₂) • X₂ := fun w hw ↦ by
    have hs := PseudoEuclidean.eq_sum_dualOneForm_smul isCausalSignVec_r42Sign hframe w
    rw [Fin.sum_univ_four] at hs
    simpa only [PseudoEuclidean.dualOneForm_apply, ← r42Inner_def, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      htn w n₁ hw hf.2.2.2.1, htn w n₂ hw hf.2.2.2.2.1, mul_zero, zero_smul, add_zero] using hs
  have hexp_norm : ∀ v, normalProj x p v = v →
      v = (ε * r42Inner v n₁) • n₁ + (-ε * r42Inner v n₂) • n₂ := fun v hv ↦ by
    have hs := PseudoEuclidean.eq_sum_dualOneForm_smul isCausalSignVec_r42Sign hframe v
    rw [Fin.sum_univ_four] at hs
    have h1 : r42Inner v X₁ = 0 := by rw [r42Inner_comm]; exact htn X₁ v hf.2.1 hv
    have h2 : r42Inner v X₂ = 0 := by rw [r42Inner_comm]; exact htn X₂ v hf.2.2.1 hv
    simpa only [PseudoEuclidean.dualOneForm_apply, ← r42Inner_def, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h1, h2,
      mul_zero, zero_smul, zero_add] using hs
  have hpair_tan : ∀ w₁ w₂, tangentProj x p w₁ = w₁ → tangentProj x p w₂ = w₂ →
      r42Inner w₁ w₂ = ε * (r42Inner w₁ X₁ * r42Inner w₂ X₁ - r42Inner w₁ X₂ * r42Inner w₂ X₂) :=
    fun w₁ w₂ hw₁ hw₂ ↦ by
      conv_lhs => rw [hexp_tan w₁ hw₁, hexp_tan w₂ hw₂]
      have q1 := hframe.signedInner_self 0; have q2 := hframe.signedInner_self 1
      have q12 := hframe.signedInner_of_ne (a := 0) (b := 1) (by decide)
      simp only [← r42Inner_def, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        at q1 q2 q12
      simp only [r42Inner_add_left, r42Inner_add_right, r42Inner_smul_left, r42Inner_smul_right,
        q1, q2, q12, r42Inner_comm X₂ X₁]
      rcases hf.1 with rfl | rfl <;> ring
  set sigSum := secondFF x p u₁ u₁ + secondFF x p u₂ u₂; set sigCross := secondFF x p u₁ u₂
  have hSig_norm : ∀ a b, normalProj x p (secondFF x p a b) = secondFF x p a b := fun a b ↦
    (normalProj_eq_self_iff hdet).mpr
      ⟨r42Inner_partialU_normalProj hdet _, r42Inner_partialV_normalProj hdet _⟩
  have hsigSum_norm : normalProj x p sigSum = sigSum := by
    dsimp [sigSum]; rw [normalProj_add, hSig_norm, hSig_norm]
  have hlhs1 : r42Inner (shapeOpAt x p n₁ X₁) (shapeOpAt x p n₂ X₂) -
      r42Inner (shapeOpAt x p n₂ X₁) (shapeOpAt x p n₁ X₂) =
      ε * (r42Inner sigSum n₁ * r42Inner sigCross n₂ -
        r42Inner sigSum n₂ * r42Inner sigCross n₁) := by
    rw [hpair_tan _ _ (tangentProj_shapeOpAt hdet _ _) (tangentProj_shapeOpAt hdet _ _),
      hpair_tan _ _ (tangentProj_shapeOpAt hdet _ _) (tangentProj_shapeOpAt hdet _ _)]
    simp only [X₁, X₂, r42Inner_shapeOpAt_pushforwardVec hdet, secondFF_symm x p u₂ u₁]
    dsimp [sigSum, sigCross]; simp only [r42Inner_add_left]; ring
  have hlhs2 : ε * (r42Inner sigSum n₁ * r42Inner sigCross n₂ -
        r42Inner sigSum n₂ * r42Inner sigCross n₁) =
      -ε * Matrix.det ![X₁, X₂, sigSum, sigCross] := by
    conv_rhs => rw [hexp_norm sigSum hsigSum_norm, hexp_norm sigCross (hSig_norm u₁ u₂)]
    rw [det4_frame_norm_comb hf.2.2.2.2.2.2]
    rcases hf.1 with rfl | rfl <;> ring
  have hdet_coord : Matrix.det ![X₁, X₂, sigSum, sigCross] = (u₁.1 * u₂.2 - u₁.2 * u₂.1) ^ 2 *
      ((u₁.1 ^ 2 - u₂.1 ^ 2) * Matrix.det ![partialU x p, partialV x p,
          normalProj x p (partialUU x p), normalProj x p (partialUV x p)] +
        (u₁.1 * u₁.2 - u₂.1 * u₂.2) * Matrix.det ![partialU x p, partialV x p,
          normalProj x p (partialUU x p), normalProj x p (partialVV x p)] +
        (u₁.2 ^ 2 - u₂.2 ^ 2) * Matrix.det ![partialU x p, partialV x p,
          normalProj x p (partialUV x p), normalProj x p (partialVV x p)]) := by
    dsimp only [X₁, X₂, pushforwardVec_def]; rw [det4_row01_comb]
    have hsigSum_eq : sigSum = (u₁.1 ^ 2 + u₂.1 ^ 2) • normalProj x p (partialUU x p) +
        (2 * u₁.1 * u₁.2 + 2 * u₂.1 * u₂.2) • normalProj x p (partialUV x p) +
        (u₁.2 ^ 2 + u₂.2 ^ 2) • normalProj x p (partialVV x p) := by
      simp only [sigSum, secondFF_def, normalProj_add, normalProj_smul]; ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hsigCross_eq : sigCross = (u₁.1 * u₂.1) • normalProj x p (partialUU x p) +
        (u₁.1 * u₂.2 + u₁.2 * u₂.1) • normalProj x p (partialUV x p) +
        (u₁.2 * u₂.2) • normalProj x p (partialVV x p) := by
      simp only [sigCross, secondFF_def, normalProj_add, normalProj_smul]
    rw [hsigSum_eq, hsigCross_eq, det4_row23_comb]; ring
  have ⟨h1, h2, h12, hMdet⟩ := adaptedFrame_metric_coeffs hframe
  set dM := u₁.1 * u₂.2 - u₁.2 * u₂.1
  have hcG : -ε * (u₁.1 ^ 2 - u₂.1 ^ 2) = dM ^ 2 * coeffG x p := by
    linear_combination -(u₂.1 ^ 2 * h1 + u₁.1 ^ 2 * h2 - 2 * u₁.1 * u₂.1 * h12)
  have hcF : -ε * (u₁.1 * u₁.2 - u₂.1 * u₂.2) = -(dM ^ 2 * coeffF x p) := by
    linear_combination -(u₂.1 * u₂.2 * h1 + u₁.1 * u₁.2 * h2 - (u₁.1 * u₂.2 + u₁.2 * u₂.1) * h12)
  have hcE : -ε * (u₁.2 ^ 2 - u₂.2 ^ 2) = dM ^ 2 * coeffE x p := by
    linear_combination -(u₂.2 ^ 2 * h1 + u₁.2 ^ 2 * h2 - 2 * u₁.2 * u₂.2 * h12)
  set D₁ := Matrix.det ![partialU x p, partialV x p,
    normalProj x p (partialUU x p), normalProj x p (partialUV x p)]
  set D₂ := Matrix.det ![partialU x p, partialV x p,
    normalProj x p (partialUU x p), normalProj x p (partialVV x p)]
  set D₃ := Matrix.det ![partialU x p, partialV x p,
    normalProj x p (partialUV x p), normalProj x p (partialVV x p)]
  rw [hlhs1, hlhs2, hdet_coord, show -ε * (dM ^ 2 * ((u₁.1 ^ 2 - u₂.1 ^ 2) * D₁ +
      (u₁.1 * u₁.2 - u₂.1 * u₂.2) * D₂ + (u₁.2 ^ 2 - u₂.2 ^ 2) * D₃)) =
    dM ^ 2 * ((-ε * (u₁.1 ^ 2 - u₂.1 ^ 2)) * D₁ + (-ε * (u₁.1 * u₁.2 - u₂.1 * u₂.2)) * D₂ +
      (-ε * (u₁.2 ^ 2 - u₂.2 ^ 2)) * D₃) by ring, hcG, hcF, hcE, eq_div_iff (pow_ne_zero 2 hdet)]
  have hM4 : dM ^ 4 * (coeffE x p * coeffG x p - coeffF x p ^ 2) ^ 2 = 1 := by
    linear_combination (dM ^ 2 * (coeffE x p * coeffG x p - coeffF x p ^ 2) - 1) * hMdet
  linear_combination (coeffG x p * D₁ - coeffF x p * D₂ + coeffE x p * D₃) * hM4

private def HasLocalAdaptedFrameAt (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) : Prop :=
  ∃ (D W : Set (ℝ × ℝ)) (ε : ℝ) (U₁ U₂ : ℝ × ℝ → ℝ × ℝ) (n₁ n₂ : ℝ × ℝ → Fin 4 → ℝ),
    IsOpen D ∧ ContDiffOn ℝ 3 x D ∧ W ⊆ D ∧ p ∈ W ∧ (∀ q ∈ W, IsLorentzianAt x q) ∧
    IsSmoothAdaptedRightFrameOn x W ε U₁ U₂ n₁ n₂

private lemma hasLocalAdaptedFrameAt {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hD : IsOpen D) (hx : ContDiffOn ℝ 3 x D) (hp : p ∈ D) (hlor : IsLorentzianAt x p) :
    HasLocalAdaptedFrameAt x p := by
  obtain ⟨W, ε, U₁, U₂, n₁, n₂, hWD, hpW, hWl, hf⟩ :=
    exists_smoothAdaptedRightFrame_nhds hD hx hp hlor
  exact ⟨D, W, ε, U₁, U₂, n₁, n₂, hD, hx, hWD, hpW, hWl, hf⟩

/-- Gaussian curvature `K = -⟨R(X₁, X₂)X₂, X₁⟩` of a Lorentz surface in `ℝ⁴₂`, evaluated in a
local `C²` adapted right-oriented orthonormal frame around `p` (and `0` if none exists). -/
noncomputable def gaussCurvature (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) : ℝ :=
  @dite ℝ (HasLocalAdaptedFrameAt x p) (Classical.propDecidable _)
    (fun h ↦
      let U₁ := h.choose_spec.choose_spec.choose_spec.choose;
      let U₂ := h.choose_spec.choose_spec.choose_spec.choose_spec.choose;
      -r42Inner (surfaceRiemannCurv x U₁ U₂ (pushforwardVec x U₂) p) (pushforwardVec x U₁ p))
    (fun _ ↦ 0)

/-- Normal curvature `κ = ⟨R^N(X₁, X₂)n₂, n₁⟩` of a Lorentz surface in `ℝ⁴₂`, evaluated in a
local `C²` adapted right-oriented orthonormal frame around `p` (and `0` if none exists). -/
noncomputable def normalCurvature (x : ℝ × ℝ → Fin 4 → ℝ) (p : ℝ × ℝ) : ℝ :=
  @dite ℝ (HasLocalAdaptedFrameAt x p) (Classical.propDecidable _)
    (fun h ↦
      let U₁ := h.choose_spec.choose_spec.choose_spec.choose;
      let U₂ := h.choose_spec.choose_spec.choose_spec.choose_spec.choose;
      let n₁ := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose;
      let n₂ := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose;
      r42Inner (surfaceNormalCurv x U₁ U₂ n₂ p) (n₁ p))
    (fun _ ↦ 0)

/-- Coordinate formula for `gaussCurvature` at any `C³` Lorentzian point. -/
theorem gaussCurvature_eq_coord {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hD : IsOpen D) (hx : ContDiffOn ℝ 3 x D) (hp : p ∈ D) (hlor : IsLorentzianAt x p) :
    gaussCurvature x p =
      (r42Inner (normalProj x p (partialUU x p)) (normalProj x p (partialVV x p)) -
        r42Quad (normalProj x p (partialUV x p))) /
        (coeffE x p * coeffG x p - coeffF x p ^ 2) := by
  have hex := hasLocalAdaptedFrameAt hD hx hp hlor
  dsimp only [gaussCurvature]; rw [dite_eq_left_of_eq_true (eq_true hex)]
  rcases hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    with ⟨hD₀, hx₀, hWD₀, hp₀, hlor₀, hf₀⟩
  rw [gauss_equation_frame hD₀ hx₀ hWD₀ hp₀ hlor₀ hf₀]
  exact gauss_rhs_eq_coord hlor (hf₀.2.2.2.2.2 p hp₀)

/-- Coordinate formula for `normalCurvature` at any `C³` Lorentzian point. -/
theorem normalCurvature_eq_coord {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hD : IsOpen D) (hx : ContDiffOn ℝ 3 x D) (hp : p ∈ D) (hlor : IsLorentzianAt x p) :
    normalCurvature x p =
      (coeffG x p * Matrix.det ![partialU x p, partialV x p,
          normalProj x p (partialUU x p), normalProj x p (partialUV x p)] -
        coeffF x p * Matrix.det ![partialU x p, partialV x p,
          normalProj x p (partialUU x p), normalProj x p (partialVV x p)] +
        coeffE x p * Matrix.det ![partialU x p, partialV x p,
          normalProj x p (partialUV x p), normalProj x p (partialVV x p)]) /
        (coeffE x p * coeffG x p - coeffF x p ^ 2) ^ 2 := by
  have hex := hasLocalAdaptedFrameAt hD hx hp hlor
  dsimp only [normalCurvature]; rw [dite_eq_left_of_eq_true (eq_true hex)]
  rcases hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    with ⟨hD₀, hx₀, hWD₀, hp₀, hlor₀, hf₀⟩
  rw [ricci_equation_frame hD₀ hx₀ hWD₀ hp₀ hlor₀ hf₀]
  exact ricci_rhs_eq_coord hlor (hf₀.2.2.2.2.2 p hp₀)

/-- Frame independence: `gaussCurvature` agrees with `-⟨R(X₁, X₂)X₂, X₁⟩` in every local `C²`
adapted right-oriented frame. -/
theorem gaussCurvature_eq_frame {x : ℝ × ℝ → Fin 4 → ℝ} {D W : Set (ℝ × ℝ)} {ε : ℝ}
    {U₁ U₂ : ℝ × ℝ → ℝ × ℝ} {n₁ n₂ : ℝ × ℝ → Fin 4 → ℝ} {p : ℝ × ℝ}
    (hD : IsOpen D) (hx : ContDiffOn ℝ 3 x D) (hWD : W ⊆ D) (hp : p ∈ W)
    (hlor : ∀ q ∈ W, IsLorentzianAt x q)
    (hf : IsSmoothAdaptedRightFrameOn x W ε U₁ U₂ n₁ n₂) :
    gaussCurvature x p =
      -r42Inner (surfaceRiemannCurv x U₁ U₂ (pushforwardVec x U₂) p) (pushforwardVec x U₁ p) := by
  rw [gaussCurvature_eq_coord hD hx (hWD hp) (hlor p hp),
    gauss_equation_frame hD hx hWD hp hlor hf,
    gauss_rhs_eq_coord (hlor p hp) (hf.2.2.2.2.2 p hp)]

/-- Bridge from `gaussCurvature` to `PseudoEuclidean.surfaceGaussianCurvature`. -/
theorem gaussCurvature_eq_surfaceGaussianCurvature {x : ℝ × ℝ → Fin 4 → ℝ} {D W : Set (ℝ × ℝ)}
    {ε : ℝ} {U₁ U₂ : ℝ × ℝ → ℝ × ℝ} {n₁ n₂ : ℝ × ℝ → Fin 4 → ℝ} {p : ℝ × ℝ}
    (hD : IsOpen D) (hx : ContDiffOn ℝ 3 x D) (hWD : W ⊆ D) (hp : p ∈ W)
    (hlor : ∀ q ∈ W, IsLorentzianAt x q)
    (hf : IsSmoothAdaptedRightFrameOn x W ε U₁ U₂ n₁ n₂) :
    gaussCurvature x p = PseudoEuclidean.surfaceGaussianCurvature
      (fun A B ↦ r42Inner (pushforwardVec x A p) (pushforwardVec x B p))
      (fun A B C q ↦ tangentCoords x q (surfaceRiemannCurv x A B (pushforwardVec x C) q))
      ε (-ε) U₁ U₂ := by
  have hε2 : ε ^ 2 = 1 := (hf.2.2.2.2.2 p hp).2.2.2.2.2.1.isCausalSignVec 0
  rw [gaussCurvature_eq_frame hD hx hWD hp hlor hf,
    PseudoEuclidean.surfaceGaussianCurvature_apply,
    show pushforwardVec x (fun q ↦ tangentCoords x q
      (surfaceRiemannCurv x U₁ U₂ (pushforwardVec x U₂) q)) p =
      tangentProj x p (surfaceRiemannCurv x U₁ U₂ (pushforwardVec x U₂) p) from
      tangentCoords_smul_add x p _,
    r42Inner_tangentProj_eq_of_tangent (hlor p hp) (hf.2.2.2.2.2 p hp).2.1,
    show ε * -ε = -(ε ^ 2) by ring, hε2, neg_one_mul]

end GaussRicci

end Papers.arxiv_2108_00585
