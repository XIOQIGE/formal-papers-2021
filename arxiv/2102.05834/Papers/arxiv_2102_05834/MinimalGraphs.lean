module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ranadip Gangopadhyay, Ashok Kumar,
   Bankteshwar Tiwari, "On minimal surfaces immersed in three dimensional Kropina Minkowski
   space", arXiv:2102.05834, https://arxiv.org/abs/2102.05834. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05834.GeneralPDE
public import PaperLib.Geometry.MeanCurvatureBernstein.GraphicalHypersurface

import Mathlib.Analysis.ODE.Gronwall

/-!
# Minimal Graphs in Three-Dimensional Kropina Minkowski Space

Formalizes Section 4 (Proposition 4.1 and Remark 4.1) of Gangopadhyay--Kumar--Tiwari on graphs
`φ(x¹ , x²) = (x¹, x², f(x¹, x²))` in three-dimensional Kropina Minkowski space:

- Scalar partial derivatives `scalarPartialDeriv`, `scalarPartialDeriv2`, the graphical area
  factor squared `graphW2 f x = 1 + f_{x¹}² + f_{x²}²`, and the graphical Kropina minimal surface
  operator `kropinaGraphPDELHS`.
- All six Section 4 jet contractions (`eqn4.1`--`eqn4.8`) along the canonical graph immersion
  `TauCeti.graphImmersion f` and its cross-product normal `(-f_{x¹}, -f_{x²}, 1)`.
- **Proposition 4.1**: exact reduction `kropinaPDELHS = 2 b⁴ W² · kropinaGraphPDELHS` and the
  equivalence characterizing Shen-minimal non-horizontal graphs (`∇ f x ≠ 0`).
- **Remark 4.1**: global Eikonal rigidity on `ℝ²` (`‖∇ f‖² = const` implies `f` is affine, proved
  via characteristics and Grönwall's inequality), together with the punctured-plane cone
  counterexample `coneGraphFun c x = c * ‖x‖` showing that constant `W²` does not force affineness
  on proper domains and yielding an explicit non-planar minimal graph at slope `c = √2`.

All results are proved under standard Lean axioms.
-/

public section

open Filter Set Matrix FinslerGeometry TauCeti
open scoped Topology ContDiff Gradient RealInnerProductSpace Matrix.Norms.Elementwise

namespace Papers.arxiv_2102_05834

attribute [local instance] elementwiseTopologicalSpace

/-! ### 1. Scalar Partial Derivatives, `graphW2`, and `kropinaGraphPDELHS` -/

section GraphDefs

/-- First coordinate partial derivative `∂f / ∂x^ε` of a scalar function on `ℝ²`. -/
noncomputable def scalarPartialDeriv (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (ε : Fin 2) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single ε 1)

/-- Definitional formula for `scalarPartialDeriv`. -/
theorem scalarPartialDeriv_def (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    scalarPartialDeriv f x = fun ε ↦ fderiv ℝ f x (EuclideanSpace.single ε 1) := by rfl

/-- Pointwise evaluation of `scalarPartialDeriv`. -/
@[simp, grind =]
theorem scalarPartialDeriv_apply (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (ε : Fin 2) :
    scalarPartialDeriv f x ε = fderiv ℝ f x (EuclideanSpace.single ε 1) := by rfl

/-- `scalarPartialDeriv` agrees with the coordinates of the Euclidean gradient `∇ f x`. -/
theorem scalarPartialDeriv_eq_gradient (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (ε : Fin 2) :
    scalarPartialDeriv f x ε = (∇ f x) ε :=
  (TauCeti.gradient_euclidean_apply f x ε).symm

/-- Second coordinate partial derivative `∂²f / (∂x^ε ∂x^η)` of a scalar function on `ℝ²`. -/
noncomputable def scalarPartialDeriv2 (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (ε η : Fin 2) : ℝ :=
  fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single ε 1) (EuclideanSpace.single η 1)

/-- Definitional formula for `scalarPartialDeriv2`. -/
theorem scalarPartialDeriv2_def (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (ε : Fin 2) :
    scalarPartialDeriv2 f x ε =
      fun η ↦ fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single ε 1) (EuclideanSpace.single η 1) := by
  rfl

/-- Pointwise evaluation of `scalarPartialDeriv2`. -/
@[simp, grind =]
theorem scalarPartialDeriv2_apply (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (ε η : Fin 2) :
    scalarPartialDeriv2 f x ε η =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single ε 1) (EuclideanSpace.single η 1) := by rfl

/-- Schwarz symmetry of `scalarPartialDeriv2` for a `C²` function at `x`. -/
theorem scalarPartialDeriv2_comm {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f x) (ε η : Fin 2) :
    scalarPartialDeriv2 f x ε η = scalarPartialDeriv2 f x η ε := by
  rw [scalarPartialDeriv2_apply, scalarPartialDeriv2_apply]
  exact hf.isSymmSndFDerivAt (by simp) _ _

/-- The squared Euclidean graph area element `W² = 1 + (∂f/∂x¹)² + (∂f/∂x²)²`. -/
noncomputable def graphW2 (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 + scalarPartialDeriv f x 0 ^ 2 + scalarPartialDeriv f x 1 ^ 2

/-- Definitional formula for `graphW2`. -/
theorem graphW2_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    graphW2 f = fun x ↦ 1 + scalarPartialDeriv f x 0 ^ 2 + scalarPartialDeriv f x 1 ^ 2 := by rfl

/-- Pointwise evaluation of `graphW2`. -/
@[simp, grind =]
theorem graphW2_apply (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    graphW2 f x = 1 + scalarPartialDeriv f x 0 ^ 2 + scalarPartialDeriv f x 1 ^ 2 := by rfl

/-- Expression of `graphW2` in terms of the squared norm of the gradient: `W² = 1 + ‖∇ f x‖²`. -/
theorem graphW2_eq_one_add_norm_sq_gradient (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    graphW2 f x = 1 + ‖∇ f x‖ ^ 2 := by
  rw [graphW2_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    ← scalarPartialDeriv_eq_gradient, ← scalarPartialDeriv_eq_gradient]
  simp [Real.norm_eq_abs, sq_abs, add_assoc]

/-- `graphW2` is always at least `1`. -/
theorem one_le_graphW2 (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    1 ≤ graphW2 f x := by
  rw [graphW2_eq_one_add_norm_sq_gradient]
  linarith [sq_nonneg ‖∇ f x‖]

/-- `graphW2` is strictly positive everywhere. -/
theorem graphW2_pos (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 < graphW2 f x :=
  lt_of_lt_of_le zero_lt_one (one_le_graphW2 f x)

/-- Left-hand side of the graphical Kropina minimal surface PDE (`eqn4.0`). -/
noncomputable def kropinaGraphPDELHS (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let W2 := graphW2 f x
  ∑ ε : Fin 2, ∑ η : Fin 2,
    ((W2 - 1) * (W2 - 3) *
        ((if ε = η then (1 : ℝ) else 0) -
          scalarPartialDeriv f x ε * scalarPartialDeriv f x η / W2) +
      2 * (W2 + 3) * (scalarPartialDeriv f x ε * scalarPartialDeriv f x η / W2)) *
      scalarPartialDeriv2 f x ε η

/-- Definitional formula for `kropinaGraphPDELHS`. -/
theorem kropinaGraphPDELHS_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    kropinaGraphPDELHS f = fun x ↦
      let W2 := graphW2 f x
      ∑ ε : Fin 2, ∑ η : Fin 2,
        ((W2 - 1) * (W2 - 3) *
            ((if ε = η then (1 : ℝ) else 0) -
              scalarPartialDeriv f x ε * scalarPartialDeriv f x η / W2) +
          2 * (W2 + 3) * (scalarPartialDeriv f x ε * scalarPartialDeriv f x η / W2)) *
          scalarPartialDeriv2 f x ε η := by rfl

/-- Pointwise evaluation of `kropinaGraphPDELHS`. -/
@[simp, grind =]
theorem kropinaGraphPDELHS_apply (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    kropinaGraphPDELHS f x =
      let W2 := graphW2 f x
      ∑ ε : Fin 2, ∑ η : Fin 2,
        ((W2 - 1) * (W2 - 3) *
            ((if ε = η then (1 : ℝ) else 0) -
              scalarPartialDeriv f x ε * scalarPartialDeriv f x η / W2) +
          2 * (W2 + 3) * (scalarPartialDeriv f x ε * scalarPartialDeriv f x η / W2)) *
          scalarPartialDeriv2 f x ε η := by rfl

end GraphDefs

/-! ### 2. Section 4 Jet Identities Along `TauCeti.graphImmersion` -/

section GraphJetIdentities

private lemma differentiableAt_graphImmersion {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (graphImmersion f) x := by
  have hcomp : graphImmersion f =
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap ∘
        fun y : EuclideanSpace ℝ (Fin 2) ↦ Fin.snoc y.ofLp (f y) := by
    ext y i; simp [graphImmersion_def]
  rw [hcomp]
  refine (ContinuousLinearMap.differentiableAt _).comp x ?_
  rw [differentiableAt_pi]
  intro i
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · simpa only [Fin.snoc_last] using hf
  · simp only [Fin.snoc_castSucc]
    exact (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt

/-- Smoothness transfer: if `f` is `C^k` at `x`, then `TauCeti.graphImmersion f` is `C^k` at `x`.
-/
theorem contDiffAt_graphImmersion {k : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ k f x) :
    ContDiffAt ℝ k (graphImmersion f) x := by
  have hcomp : graphImmersion f =
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap ∘
        fun y : EuclideanSpace ℝ (Fin 2) ↦ Fin.snoc y.ofLp (f y) := by
    ext y i; simp [graphImmersion_def]
  rw [hcomp]
  refine (ContinuousLinearMap.contDiff _).contDiffAt.comp x ?_
  rw [contDiffAt_pi]
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa only [Fin.snoc_last] using hf
  · simp only [Fin.snoc_castSucc]
    exact (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt

/-- Explicit `3 × 2` Jacobian matrix of `TauCeti.graphImmersion f`. -/
theorem jacobianMatrix_graphImmersion {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f x) :
    jacobianMatrix (graphImmersion f) x =
      ![![1, 0], ![0, 1], ![scalarPartialDeriv f x 0, scalarPartialDeriv f x 1]] := by
  ext i ε
  rw [jacobianMatrix_apply, TauCeti.fderiv_graphImmersion hf]
  fin_cases i <;> fin_cases ε <;>
    simp [scalarPartialDeriv_apply, Fin.snoc, EuclideanSpace.single]

/-- Second coordinate partial derivatives of `TauCeti.graphImmersion f` vanish in the first two
ambient coordinates and equal `scalarPartialDeriv2 f x ε η` in the third. -/
theorem partialDeriv2_graphImmersion (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 3) (ε η : Fin 2) :
    partialDeriv2 (graphImmersion f) x j ε η =
      if j = 2 then scalarPartialDeriv2 f x ε η else 0 := by
  rw [partialDeriv2_apply]
  fin_cases j
  · change fderiv ℝ (fderiv ℝ (fun y ↦ graphImmersion f y 0)) x _ _ =
      if (0 : Fin 3) = 2 then scalarPartialDeriv2 f x ε η else 0
    have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ graphImmersion f y 0) =
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) := by
      ext y; exact graphImmersion_castSucc f y (0 : Fin 2)
    have hfd : fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) =
        fun _ ↦ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :=
      funext fun _ ↦ ContinuousLinearMap.fderiv _
    rw [hfun, hfd]
    simp
  · change fderiv ℝ (fderiv ℝ (fun y ↦ graphImmersion f y 1)) x _ _ =
      if (1 : Fin 3) = 2 then scalarPartialDeriv2 f x ε η else 0
    have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ graphImmersion f y 1) =
        EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
      ext y; exact graphImmersion_castSucc f y (1 : Fin 2)
    have hfd : fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) =
        fun _ ↦ EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :=
      funext fun _ ↦ ContinuousLinearMap.fderiv _
    rw [hfun, hfd]
    simp
  · change fderiv ℝ (fderiv ℝ (fun y ↦ graphImmersion f y 2)) x _ _ =
      if (2 : Fin 3) = 2 then scalarPartialDeriv2 f x ε η else 0
    have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ graphImmersion f y 2) = f := by
      ext y; exact graphImmersion_last f y
    simp [hfun, scalarPartialDeriv2_apply]

/-- The cross-product normal `φ_{x¹} × φ_{x²}` of a graph immersion is `(-f_{x¹}, -f_{x²}, 1)`. -/
theorem surfaceNormalCross_graphImmersion {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f x) :
    surfaceNormalCross (jacobianMatrix (graphImmersion f) x) =
      WithLp.toLp 2 ![-scalarPartialDeriv f x 0, -scalarPartialDeriv f x 1, 1] := by
  ext i
  fin_cases i
  · change surfaceNormalCross (jacobianMatrix (graphImmersion f) x) 0 =
      (WithLp.toLp 2 ![-scalarPartialDeriv f x 0, -scalarPartialDeriv f x 1, 1]) 0
    rw [surfaceNormalCross_zero, jacobianMatrix_graphImmersion hf]; simp
  · change surfaceNormalCross (jacobianMatrix (graphImmersion f) x) 1 =
      (WithLp.toLp 2 ![-scalarPartialDeriv f x 0, -scalarPartialDeriv f x 1, 1]) 1
    rw [surfaceNormalCross_one, jacobianMatrix_graphImmersion hf]; simp
  · change surfaceNormalCross (jacobianMatrix (graphImmersion f) x) 2 =
      (WithLp.toLp 2 ![-scalarPartialDeriv f x 0, -scalarPartialDeriv f x 1, 1]) 2
    rw [surfaceNormalCross_two, jacobianMatrix_graphImmersion hf]; simp

/-- Induced Euclidean Gram matrix of a graph immersion (`eqn4.1`). -/
theorem jetGramMatrix_graphImmersion {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f x) :
    jetGramMatrix (jacobianMatrix (graphImmersion f) x) =
      ![![1 + scalarPartialDeriv f x 0 ^ 2,
          scalarPartialDeriv f x 0 * scalarPartialDeriv f x 1],
        ![scalarPartialDeriv f x 0 * scalarPartialDeriv f x 1,
          1 + scalarPartialDeriv f x 1 ^ 2]] := by
  ext ε η
  rw [jetGramMatrix_apply, jacobianMatrix_graphImmersion hf]
  fin_cases ε <;> fin_cases η <;> simp [Fin.sum_univ_three] <;> ring

/-- Squared Euclidean area element of a graph immersion equals `graphW2 f x` (`eqn4.1`). -/
theorem jetAreaSq_graphImmersion {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f x) :
    jetAreaSq (jacobianMatrix (graphImmersion f) x) = graphW2 f x := by
  rw [jetAreaSq_apply, Matrix.det_fin_two, jetGramMatrix_graphImmersion hf, graphW2_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Euclidean area element `C` of a graph immersion equals `√(graphW2 f x)` (`eqn4.1`). -/
theorem jetAreaElement_graphImmersion {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f x) :
    jetAreaElement (jacobianMatrix (graphImmersion f) x) = Real.sqrt (graphW2 f x) := by
  rw [jetAreaElement_def, ← jetAreaSq_apply, jetAreaSq_graphImmersion hf]

/-- Every differentiable graph map `TauCeti.graphImmersion f` is an immersion at `x`. -/
theorem isImmersionAt_graphImmersion {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f x) :
    IsImmersionAt (graphImmersion f) x :=
  (isImmersionAt_iff).mpr
    ⟨differentiableAt_graphImmersion hf, TauCeti.injective_fderiv_graphImmersion hf⟩

private lemma injective_mulVec_jacobianMatrix_graphImmersion {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f x) :
    Function.Injective (jacobianMatrix (graphImmersion f) x).mulVec :=
  (injective_fderiv_iff_injective_mulVec_jacobianMatrix (graphImmersion f) x).mp
    (TauCeti.injective_fderiv_graphImmersion hf)

/-- The Kropina jet invariant `E` along a graph immersion equals `b² (W² - 1)` (`eqn4.1`). -/
theorem matsumotoJetE_graphImmersion (b : ℝ) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f x) :
    matsumotoJetE b (jacobianMatrix (graphImmersion f) x) = b ^ 2 * (graphW2 f x - 1) := by
  rw [matsumotoJetE_apply, surfaceNormalCross_graphImmersion hf, graphW2_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Along a graph immersion with `b ≠ 0`, positivity `0 < E` holds iff the graph is non-horizontal
(`∇ f x ≠ 0`). -/
theorem matsumotoJetE_graphImmersion_pos_iff {b : ℝ} (hb : b ≠ 0)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f x) :
    0 < matsumotoJetE b (jacobianMatrix (graphImmersion f) x) ↔ ∇ f x ≠ 0 := by
  rw [matsumotoJetE_graphImmersion b hf, graphW2_eq_one_add_norm_sq_gradient]
  have hsub : 1 + ‖∇ f x‖ ^ 2 - 1 = ‖∇ f x‖ ^ 2 := by ring
  rw [hsub, mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hb), sq_pos_iff, norm_ne_zero_iff]

/-- First identity of (`eqn4.3`): `∑ i, (∂C / ∂z^i_ε) v^i = 0` for the graph normal `v`. -/
theorem graph_dC_v {f : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f x) (ε : Fin 2) :
    ∑ i : Fin 3,
      jetPartialDeriv jetAreaElement (jacobianMatrix (graphImmersion f) x) i ε *
        surfaceNormalCross (jacobianMatrix (graphImmersion f) x) i = 0 :=
  sum_jetPartialDeriv_jetAreaElement_mul_surfaceNormalCross
    (injective_mulVec_jacobianMatrix_graphImmersion hf) ε

/-- Second identity of (`eqn4.3`): `∑ i, (∂E / ∂z^i_ε) v^i = 2 b² f_{x^ε}`. -/
theorem graph_dE_v (b : ℝ) {f : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f x) (ε : Fin 2) :
    ∑ i : Fin 3,
      jetPartialDeriv (matsumotoJetE b) (jacobianMatrix (graphImmersion f) x) i ε *
        surfaceNormalCross (jacobianMatrix (graphImmersion f) x) i =
      2 * b ^ 2 * scalarPartialDeriv f x ε := by
  simp_rw [jetPartialDeriv_matsumotoJetE, surfaceNormalCross_graphImmersion hf,
    jacobianMatrix_graphImmersion hf]
  fin_cases ε <;> simp [Fin.sum_univ_three] <;> ring

/-- Identity (`eqn4.5`): contraction of `∂C / ∂z^j_η` against `∂²φ^j / (∂x^ε ∂x^η)`. -/
theorem graph_dC_d2 {f : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f x) (ε : Fin 2) :
    ∑ j : Fin 3, ∑ η : Fin 2,
      jetPartialDeriv jetAreaElement (jacobianMatrix (graphImmersion f) x) j η *
        partialDeriv2 (graphImmersion f) x j ε η =
      (scalarPartialDeriv f x 0 * scalarPartialDeriv2 f x ε 0 +
        scalarPartialDeriv f x 1 * scalarPartialDeriv2 f x ε 1) / Real.sqrt (graphW2 f x) := by
  have hz := injective_mulVec_jacobianMatrix_graphImmersion hf
  have hW : Real.sqrt (graphW2 f x) ≠ 0 := (Real.sqrt_pos.mpr (graphW2_pos f x)).ne'
  simp_rw [partialDeriv2_graphImmersion, jetPartialDeriv_jetAreaElement hz,
    jetPartialDeriv_jetAreaSq, jetAreaElement_graphImmersion hf,
    jetGramMatrix_graphImmersion hf, jacobianMatrix_graphImmersion hf]
  simp [Fin.sum_univ_two]
  field_simp [hW]
  ring

/-- Identity (`eqn4.6`): contraction of `∂E / ∂z^j_η` against `∂²φ^j / (∂x^ε ∂x^η)`. -/
theorem graph_dE_d2 (b : ℝ) {f : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f x) (ε : Fin 2) :
    ∑ j : Fin 3, ∑ η : Fin 2,
      jetPartialDeriv (matsumotoJetE b) (jacobianMatrix (graphImmersion f) x) j η *
        partialDeriv2 (graphImmersion f) x j ε η =
      2 * b ^ 2 *
        (scalarPartialDeriv f x 0 * scalarPartialDeriv2 f x ε 0 +
          scalarPartialDeriv f x 1 * scalarPartialDeriv2 f x ε 1) := by
  simp_rw [partialDeriv2_graphImmersion, jetPartialDeriv_matsumotoJetE,
    surfaceNormalCross_graphImmersion hf, jacobianMatrix_graphImmersion hf]
  simp [Fin.sum_univ_two]
  ring

/-- Identity (`eqn4.7`): full second-order contraction of `E` along the graph normal `v`. -/
theorem graph_d2E_v (b : ℝ) {f : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 f x) :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ ε : Fin 2, ∑ η : Fin 2,
      jetPartialDeriv2 (matsumotoJetE b) (jacobianMatrix (graphImmersion f) x) i ε j η *
        partialDeriv2 (graphImmersion f) x j ε η *
        surfaceNormalCross (jacobianMatrix (graphImmersion f) x) i =
      2 * b ^ 2 *
        ((1 + scalarPartialDeriv f x 1 ^ 2) * scalarPartialDeriv2 f x 0 0 -
          2 * scalarPartialDeriv f x 0 * scalarPartialDeriv f x 1 *
            scalarPartialDeriv2 f x 0 1 +
          (1 + scalarPartialDeriv f x 0 ^ 2) * scalarPartialDeriv2 f x 1 1) := by
  have hdiff : DifferentiableAt ℝ f x := hf.differentiableAt (by simp)
  have hsym : scalarPartialDeriv2 f x 1 0 = scalarPartialDeriv2 f x 0 1 :=
    scalarPartialDeriv2_comm hf 1 0
  rw [scalarPartialDeriv2_apply, scalarPartialDeriv2_apply] at hsym
  simp_rw [partialDeriv2_graphImmersion, jetPartialDeriv2_matsumotoJetE,
    jetPartialDeriv_surfaceNormalCross_zero, jetPartialDeriv_surfaceNormalCross_one,
    jetPartialDeriv2_surfaceNormalCross_zero, jetPartialDeriv2_surfaceNormalCross_one,
    surfaceNormalCross_graphImmersion hdiff, jacobianMatrix_graphImmersion hdiff]
  simp [Fin.sum_univ_three, Fin.sum_univ_two, hsym]
  ring

/-- Identity (`eqn4.8`): full second-order contraction of `C²` along the graph normal `v`. -/
theorem graph_d2C2_v {f : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 f x) :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ ε : Fin 2, ∑ η : Fin 2,
      jetPartialDeriv2 jetAreaSq (jacobianMatrix (graphImmersion f) x) i ε j η *
        partialDeriv2 (graphImmersion f) x j ε η *
        surfaceNormalCross (jacobianMatrix (graphImmersion f) x) i =
      2 *
        ((1 + scalarPartialDeriv f x 1 ^ 2) * scalarPartialDeriv2 f x 0 0 -
          2 * scalarPartialDeriv f x 0 * scalarPartialDeriv f x 1 *
            scalarPartialDeriv2 f x 0 1 +
          (1 + scalarPartialDeriv f x 0 ^ 2) * scalarPartialDeriv2 f x 1 1) := by
  have hdiff : DifferentiableAt ℝ f x := hf.differentiableAt (by simp)
  have hsym : scalarPartialDeriv2 f x 1 0 = scalarPartialDeriv2 f x 0 1 :=
    scalarPartialDeriv2_comm hf 1 0
  rw [scalarPartialDeriv2_apply, scalarPartialDeriv2_apply] at hsym
  simp_rw [partialDeriv2_graphImmersion, jetPartialDeriv2_jetAreaSq,
    jetGramMatrix_graphImmersion hdiff, surfaceNormalCross_graphImmersion hdiff,
    jacobianMatrix_graphImmersion hdiff]
  simp [Fin.sum_univ_three, Fin.sum_univ_two, hsym]
  ring

end GraphJetIdentities

/-! ### 3. Proposition 4.1: Graphical Minimal Surface PDE and Affine Graphs -/

section Proposition41

/-- Exact factorization of `kropinaPDELHS` along a graph immersion and its cross-product normal:
`kropinaPDELHS b (graphImmersion f) x v = 2 b⁴ W² · kropinaGraphPDELHS f x`. -/
theorem kropinaPDELHS_graphImmersion (b : ℝ) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f x) :
    kropinaPDELHS b (graphImmersion f) x
        (surfaceNormalCross (jacobianMatrix (graphImmersion f) x)) =
      2 * b ^ 4 * graphW2 f x * kropinaGraphPDELHS f x := by
  have hdiff : DifferentiableAt ℝ f x := hf.differentiableAt (by simp)
  have hWpos : 0 < graphW2 f x := graphW2_pos f x
  have hWne : graphW2 f x ≠ 0 := hWpos.ne'
  have hsqrt_sq : Real.sqrt (graphW2 f x) ^ 2 = graphW2 f x := Real.sq_sqrt hWpos.le
  have hsqrt_ne : Real.sqrt (graphW2 f x) ≠ 0 := (Real.sqrt_pos.mpr hWpos).ne'
  have hsym : scalarPartialDeriv2 f x 1 0 = scalarPartialDeriv2 f x 0 1 :=
    scalarPartialDeriv2_comm hf 1 0
  rw [kropinaPDELHS_eq_of_dC_v_zero (graph_dC_v hdiff)]
  simp only [jetAreaElement_graphImmersion hdiff, matsumotoJetE_graphImmersion b hdiff,
    graph_d2E_v b hf, graph_d2C2_v hf, graph_dE_v b hdiff, graph_dE_d2 b hdiff,
    graph_dC_d2 hdiff]
  rw [kropinaGraphPDELHS_apply]
  simp only [Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte, hsym, hsqrt_sq]
  have hWdef : graphW2 f x = 1 + scalarPartialDeriv f x 0 ^ 2 + scalarPartialDeriv f x 1 ^ 2 :=
    graphW2_apply f x
  field_simp [hWne, hsqrt_ne]
  rw [hWdef]
  ring

/-- **Proposition 4.1 (``).** For `b ≠ 0`, a `C²` non-horizontal graph
`φ(x¹, x²) = (x¹, x², f(x¹, x²))` (`∇ f x ≠ 0`) is Shen minimal in `minkowskiKropina3 b` at `x`
if and only if `kropinaGraphPDELHS f x = 0`. -/
theorem proposition_4_1_graph_minimal_iff {b : ℝ} (hb : b ≠ 0)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 f x) (hgrad : ∇ f x ≠ 0) :
    IsShenMinimalImmersionAt (minkowskiKropina3 b) (graphImmersion f) x ↔
      kropinaGraphPDELHS f x = 0 := by
  have hdiff : DifferentiableAt ℝ f x := hf.differentiableAt (by simp)
  have hφ2 : ContDiffAt ℝ 2 (graphImmersion f) x := contDiffAt_graphImmersion hf
  have hz : Function.Injective (jacobianMatrix (graphImmersion f) x).mulVec :=
    injective_mulVec_jacobianMatrix_graphImmersion hdiff
  have hE : 0 < matsumotoJetE b (jacobianMatrix (graphImmersion f) x) :=
    (matsumotoJetE_graphImmersion_pos_iff hb hdiff).mpr hgrad
  have hv : ⟪surfaceNormalCross (jacobianMatrix (graphImmersion f) x),
      surfaceNormalCross (jacobianMatrix (graphImmersion f) x)⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq, norm_sq_surfaceNormalCross_eq_det_jetGramMatrix]
    exact (det_jetGramMatrix_pos hz).ne'
  rw [theorem_2_1_minimal_iff_normal hφ2 hz hE hv, kropinaPDELHS_graphImmersion b hf]
  have hfac : 2 * b ^ 4 * graphW2 f x ≠ 0 := by
    have hW : 0 < graphW2 f x := graphW2_pos f x
    have hb4 : 0 < b ^ 4 := by positivity
    positivity
  exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left hfac, fun h ↦ by rw [h, mul_zero]⟩

/-- Any function that is affine on an open set `U ⊆ ℝ²` satisfies `kropinaGraphPDELHS f x = 0` at
every point `x ∈ U`. -/
theorem kropinaGraphPDELHS_of_isAffineGraphFunOn {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : IsAffineGraphFunOn U f)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U) :
    kropinaGraphPDELHS f x = 0 := by
  obtain ⟨a, c, hac⟩ := isAffineGraphFunOn_iff.mp hf
  have heq : f =ᶠ[𝓝 x] fun y ↦ a + ⟪c, y⟫ :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hx, hac⟩
  have hfd_eq : fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ (fun y ↦ a + ⟪c, y⟫) := heq.fderiv
  have hfd2 : fderiv ℝ (fderiv ℝ f) x = 0 := by
    rw [hfd_eq.fderiv_eq]
    have hlin : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ a + ⟪c, y⟫) =
        fun _ ↦ innerSL ℝ c := by
      ext y v
      have h : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ a + ⟪c, z⟫)
          (0 + innerSL ℝ c) y :=
        (hasFDerivAt_const a y).fun_add (innerSL ℝ c).hasFDerivAt
      rw [zero_add] at h
      rw [h.fderiv]
    rw [hlin, fderiv_const_apply]
  rw [kropinaGraphPDELHS_apply]
  refine Finset.sum_eq_zero fun ε _ ↦ Finset.sum_eq_zero fun η _ ↦ ?_
  simp [scalarPartialDeriv2_apply, hfd2]

/-- Every non-horizontal affine graph `f(x) = a + ⟪c, x⟫` (`c ≠ 0`) is Shen minimal everywhere in
`minkowskiKropina3 b` (`b ≠ 0`). -/
theorem isShenMinimalImmersionAt_graphImmersion_of_affine {b : ℝ} (hb : b ≠ 0) (a : ℝ)
    {c : EuclideanSpace ℝ (Fin 2)} (hc : c ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) :
    IsShenMinimalImmersionAt (minkowskiKropina3 b)
      (graphImmersion (fun y ↦ a + ⟪c, y⟫)) x := by
  have haff : IsAffineGraphFun (fun y ↦ a + ⟪c, y⟫) := isAffineGraphFun_add_inner a c
  have hcd : ContDiffAt ℝ 2 (fun y ↦ a + ⟪c, y⟫) x :=
    (haff.contDiff (k := 2)).contDiffAt
  have hgrad : ∇ (fun y ↦ a + ⟪c, y⟫) x = c := by
    have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ a + ⟪c, y⟫)
        (innerSL ℝ c) x := by
      simpa using (hasFDerivAt_const a x).fun_add (innerSL ℝ c).hasFDerivAt
    have hhg : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ a + ⟪c, y⟫) c x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact hfd
    exact hhg.gradient
  rw [proposition_4_1_graph_minimal_iff hb hcd (hgrad.symm ▸ hc)]
  exact kropinaGraphPDELHS_of_isAffineGraphFunOn isOpen_univ (haff.isAffineGraphFunOn Set.univ)
    (Set.mem_univ x)

end Proposition41

/-! ### 4. Remark 4.1: Global Eikonal Rigidity on `ℝ²` -/

section Remark41Global

private lemma contDiff_gradient_of_contDiff_two {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (∇ f) := by
  have hfun : (∇ f) =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap ∘
        fderiv ℝ f := by
    ext x
    rfl
  rw [hfun]
  exact (ContinuousLinearMap.contDiff _).comp (hf.fderiv_right (by norm_num))

private lemma fderiv_gradient_inner {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f) (x u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪fderiv ℝ (∇ f) x u, v⟫ = fderiv ℝ (fderiv ℝ f) x u v := by
  let L := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap
  have hfun : (∇ f) = L ∘ fderiv ℝ f := by ext y; rfl
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  have hcomp : HasFDerivAt (L ∘ fderiv ℝ f) (L.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    L.hasFDerivAt.comp x hdf.hasFDerivAt
  rw [hfun, hcomp.fderiv]
  change ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
    (fderiv ℝ (fderiv ℝ f) x u), v⟫ = _
  exact InnerProductSpace.toDual_symm_apply

private lemma fderiv_gradient_self_eq_zero {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f) {k : ℝ} (hk : ∀ x, ‖∇ f x‖ ^ 2 = k)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (∇ f) x (∇ f x) = 0 := by
  have hg : Differentiable ℝ (∇ f) :=
    (contDiff_gradient_of_contDiff_two hf).differentiable (by norm_num)
  have hconst : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪∇ f y, ∇ f y⟫) = fun _ ↦ k := by
    ext y; rw [real_inner_self_eq_norm_sq, hk y]
  have hfd_inner : HasFDerivAt (fun y ↦ ⟪∇ f y, ∇ f y⟫)
      ((innerSL ℝ (∇ f x)).comp (fderiv ℝ (∇ f) x) +
        (innerSL ℝ (∇ f x)).comp (fderiv ℝ (∇ f) x)) x := by
    have h := (hg x).hasFDerivAt.inner ℝ (hg x).hasFDerivAt
    refine h.congr_fderiv ?_
    ext v
    simp
  have hfd_zero : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪∇ f y, ∇ f y⟫)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x := by
    rw [hconst]; exact hasFDerivAt_const k x
  have hEq := hfd_inner.unique hfd_zero
  have horth : ∀ v : EuclideanSpace ℝ (Fin 2), ⟪fderiv ℝ (∇ f) x (∇ f x), v⟫ = 0 := by
    intro v
    have hv := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L v) hEq
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      zero_apply, innerSL_apply_apply] at hv
    have hsym : ⟪fderiv ℝ (∇ f) x (∇ f x), v⟫ = ⟪∇ f x, fderiv ℝ (∇ f) x v⟫ := by
      rw [fderiv_gradient_inner hf, real_inner_comm, fderiv_gradient_inner hf]
      exact hf.contDiffAt.isSymmSndFDerivAt (by simp) _ _
    linarith
  exact inner_self_eq_zero.mp (horth (fderiv ℝ (∇ f) x (∇ f x)))

private lemma gradient_const_along_characteristic_nonneg {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f) {k : ℝ} (hk : ∀ x, ‖∇ f x‖ ^ 2 = k)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (σ : ℝ) (hσ : |σ| = 1) {T : ℝ} (hT : 0 ≤ T) :
    ∇ f (x₀ + (σ * T) • ∇ f x₀) = ∇ f x₀ := by
  let w := ∇ f x₀
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ x₀ + (σ * t) • w
  let p : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ ∇ f (γ t) - w
  let p' : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ σ • fderiv ℝ (∇ f) (γ t) w
  have hg1 : ContDiff ℝ 1 (∇ f) := contDiff_gradient_of_contDiff_two hf
  have hγ_cont : Continuous γ :=
    continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const)
  have hp_cont : Continuous p := (hg1.continuous.comp hγ_cont).sub continuous_const
  have hp_deriv : ∀ t : ℝ, HasDerivAt p (p' t) t := by
    intro t
    have hγ_d : HasDerivAt γ (σ • w) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ σ * s) σ t := by
        simpa using (hasDerivAt_id t).const_mul σ
      exact (h1.smul_const w).const_add x₀
    have hg_d : HasFDerivAt (∇ f) (fderiv ℝ (∇ f) (γ t)) (γ t) :=
      (hg1.differentiable (by norm_num) (γ t)).hasFDerivAt
    have hcomp : HasDerivAt (fun s ↦ ∇ f (γ s)) (fderiv ℝ (∇ f) (γ t) (σ • w)) t :=
      hg_d.comp_hasDerivAt t hγ_d
    have hsub := hcomp.sub_const w
    simpa only [p, p', map_smul] using hsub
  have hnorm_cont : Continuous (fun t : ℝ ↦ ‖fderiv ℝ (∇ f) (γ t)‖) :=
    continuous_norm.comp ((hg1.continuous_fderiv (by norm_num)).comp hγ_cont)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hnorm_cont.continuousOn (s := Set.Icc 0 T))
  have hbound : ∀ t ∈ Set.Ico 0 T, ‖p' t‖ ≤ M * ‖p t‖ := by
    intro t ht
    have hzero : fderiv ℝ (∇ f) (γ t) (∇ f (γ t)) = 0 :=
      fderiv_gradient_self_eq_zero hf hk (γ t)
    have hrew : fderiv ℝ (∇ f) (γ t) w = -fderiv ℝ (∇ f) (γ t) (p t) := by
      have : p t + w = ∇ f (γ t) := sub_add_cancel _ _
      have hadd := congrArg (fderiv ℝ (∇ f) (γ t)) this
      rw [map_add, hzero] at hadd
      exact eq_neg_of_add_eq_zero_right hadd
    calc ‖p' t‖
        = |σ| * ‖fderiv ℝ (∇ f) (γ t) w‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = ‖fderiv ℝ (∇ f) (γ t) (p t)‖ := by rw [hσ, one_mul, hrew, norm_neg]
      _ ≤ ‖fderiv ℝ (∇ f) (γ t)‖ * ‖p t‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * ‖p t‖ := by
          gcongr
          have ht' : t ∈ Set.Icc 0 T := ⟨ht.1, ht.2.le⟩
          have hMt := hM t ht'
          rwa [Real.norm_of_nonneg (norm_nonneg _)] at hMt
  have hp0 : p 0 = 0 := by simp [p, γ, w]
  have hzeroT := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    hp_cont.continuousOn (fun t _ ↦ (hp_deriv t).hasDerivWithinAt) hp0 hbound T
    ⟨hT, le_rfl⟩
  exact sub_eq_zero.mp hzeroT

private lemma gradient_const_along_characteristic {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f) {k : ℝ} (hk : ∀ x, ‖∇ f x‖ ^ 2 = k)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ∇ f (x₀ + t • ∇ f x₀) = ∇ f x₀ := by
  rcases le_total 0 t with ht | ht
  · simpa using gradient_const_along_characteristic_nonneg hf hk x₀ 1 (by simp) ht
  · have hnt : 0 ≤ -t := neg_nonneg.mpr ht
    have h := gradient_const_along_characteristic_nonneg hf hk x₀ (-1) (by simp) hnt
    simpa using h

/-- **Repaired Remark 4.1 (Global Eikonal Rigidity on `ℝ²`).** Every global `C²` function
`f : ℝ² → ℝ` with constant `‖∇ f x‖² = k` (equivalently constant `W²`) is affine. -/
theorem remark_4_1_entire_eikonal_isAffine {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f) {k : ℝ} (hk : ∀ x, ‖∇ f x‖ ^ 2 = k) :
    IsAffineGraphFun f := by
  have hk_nonneg : 0 ≤ k := by
    have := hk 0; linarith [sq_nonneg ‖∇ f 0‖]
  rw [isAffineGraphFun_iff_gradient_eq_origin (hf.differentiable (by norm_num))]
  rcases eq_or_lt_of_le hk_nonneg with rfl | hk_pos
  · intro x
    have hx : ∇ f x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (hk x))
    have h0 : ∇ f 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (hk 0))
    rw [hx, h0]
  · have hdet_zero : ∀ x y : EuclideanSpace ℝ (Fin 2),
        (∇ f x) 0 * (∇ f y) 1 - (∇ f x) 1 * (∇ f y) 0 = 0 := by
      intro x y
      by_contra hD
      set u := ∇ f x
      set v := ∇ f y
      have hD' : u 0 * v 1 - u 1 * v 0 ≠ 0 := hD
      let D : ℝ := u 0 * v 1 - u 1 * v 0
      let t : ℝ := ((y 0 - x 0) * v 1 - (y 1 - x 1) * v 0) / D
      let s : ℝ := ((y 0 - x 0) * u 1 - (y 1 - x 1) * u 0) / D
      have hinter : x + t • u = y + s • v := by
        ext i
        fin_cases i
        · change x 0 + t * u 0 = y 0 + s * v 0
          apply mul_right_cancel₀ hD'
          have htD : t * D = (y 0 - x 0) * v 1 - (y 1 - x 1) * v 0 := div_mul_cancel₀ _ hD'
          have hsD : s * D = (y 0 - x 0) * u 1 - (y 1 - x 1) * u 0 := div_mul_cancel₀ _ hD'
          calc (x 0 + t * u 0) * (u 0 * v 1 - u 1 * v 0)
              = x 0 * D + (t * D) * u 0 := by dsimp only [D]; ring
            _ = y 0 * D + (s * D) * v 0 := by rw [htD, hsD]; dsimp only [D]; ring
            _ = (y 0 + s * v 0) * (u 0 * v 1 - u 1 * v 0) := by dsimp only [D]; ring
        · change x 1 + t * u 1 = y 1 + s * v 1
          apply mul_right_cancel₀ hD'
          have htD : t * D = (y 0 - x 0) * v 1 - (y 1 - x 1) * v 0 := div_mul_cancel₀ _ hD'
          have hsD : s * D = (y 0 - x 0) * u 1 - (y 1 - x 1) * u 0 := div_mul_cancel₀ _ hD'
          calc (x 1 + t * u 1) * (u 0 * v 1 - u 1 * v 0)
              = x 1 * D + (t * D) * u 1 := by dsimp only [D]; ring
            _ = y 1 * D + (s * D) * v 1 := by rw [htD, hsD]; dsimp only [D]; ring
            _ = (y 1 + s * v 1) * (u 0 * v 1 - u 1 * v 0) := by dsimp only [D]; ring
      have huv : u = v := by
        calc u = ∇ f (x + t • u) := (gradient_const_along_characteristic hf hk x t).symm
          _ = ∇ f (y + s • v) := by rw [hinter]
          _ = v := gradient_const_along_characteristic hf hk y s
      apply hD'
      rw [huv]
      ring
    set w := ∇ f 0
    have hinner_sq : ∀ y : EuclideanSpace ℝ (Fin 2), ⟪w, ∇ f y⟫ ^ 2 = k ^ 2 := by
      intro y
      have hw : w 0 ^ 2 + w 1 ^ 2 = k := by
        have := hk 0
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
        simpa [w, Real.norm_eq_abs, sq_abs] using this
      have hy : (∇ f y) 0 ^ 2 + (∇ f y) 1 ^ 2 = k := by
        have := hk y
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
        simpa [Real.norm_eq_abs, sq_abs] using this
      have hdet := hdet_zero 0 y
      have hdot : ⟪w, ∇ f y⟫ = w 0 * (∇ f y) 0 + w 1 * (∇ f y) 1 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        simp [mul_comm]
      rw [hdot]
      nlinarith [sq (w 0 * (∇ f y) 1 - w 1 * (∇ f y) 0)]
    have hinner_pos : ∀ y : EuclideanSpace ℝ (Fin 2), ⟪w, ∇ f y⟫ = k := by
      intro y
      have hsq := hinner_sq y
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
      · exact hpos
      · exfalso
        let φ : ℝ → ℝ := fun t ↦ ⟪w, ∇ f (t • y)⟫
        have hφ_cont : Continuous φ :=
          continuous_const.inner ((contDiff_gradient_of_contDiff_two hf).continuous.comp
            (continuous_id.smul continuous_const))
        have hφ0 : φ 0 = k := by
          simp only [φ, zero_smul]
          rw [real_inner_self_eq_norm_sq]
          exact hk 0
        have hφ1 : φ 1 = -k := by simpa [φ] using hneg
        have hmem : (0 : ℝ) ∈ Set.Icc (φ 1) (φ 0) := ⟨by linarith, by linarith⟩
        obtain ⟨t, _, ht⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
          hφ_cont.continuousOn hmem
        have h0sq := hinner_sq (t • y)
        change φ t ^ 2 = k ^ 2 at h0sq
        rw [ht] at h0sq
        nlinarith
    intro y
    have hnorm_sub : ‖∇ f y - w‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hk y, hk 0, real_inner_comm, hinner_pos y]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sub))

end Remark41Global

/-! ### 5. Punctured-Plane Cone Graph and Counterexample to Literal Remark 4.1 -/

section ConeCounterexample

/-- The radial cone height function `coneGraphFun c x = c * ‖x‖` on `ℝ²`. -/
noncomputable def coneGraphFun (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  c * ‖x‖

/-- Definitional formula for `coneGraphFun`. -/
theorem coneGraphFun_def (c : ℝ) : coneGraphFun c = fun x ↦ c * ‖x‖ := by rfl

/-- Pointwise evaluation of `coneGraphFun`. -/
@[simp, grind =]
theorem coneGraphFun_apply (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    coneGraphFun c x = c * ‖x‖ := by rfl

/-- `coneGraphFun c` is `C^∞` at every nonzero point `x ∈ ℝ² \ {0}`. -/
theorem contDiffAt_coneGraphFun (c : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (coneGraphFun c) x := by
  rw [coneGraphFun_def]
  exact contDiffAt_const.mul (contDiffAt_id.norm ℝ hx)

/-- `coneGraphFun c` is `C^∞` on the punctured plane `ℝ² \ {0}`. -/
theorem contDiffOn_coneGraphFun (c : ℝ) :
    ContDiffOn ℝ ∞ (coneGraphFun c) ({(0 : EuclideanSpace ℝ (Fin 2))}ᶜ : Set _) :=
  fun _ hx ↦ (contDiffAt_coneGraphFun c hx).contDiffWithinAt

private lemma hasFDerivAt_coneGraphFun (c : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    HasFDerivAt (coneGraphFun c) ((c / ‖x‖) • innerSL ℝ x) x := by
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hinner_eq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) =
      fun y ↦ Real.sqrt ⟪y, y⟫ := by
    ext y; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg y)]
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪y, y⟫)
      (2 • innerSL ℝ x) x := by
    have h := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
    refine h.congr_fderiv ?_
    ext v
    simp [real_inner_comm, two_mul]
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt ⟪x, x⟫)) ⟪x, x⟫ :=
    Real.hasDerivAt_sqrt (by rw [real_inner_self_eq_norm_sq]; positivity)
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖)
      (‖x‖⁻¹ • innerSL ℝ x) x := by
    rw [hinner_eq]
    refine (hsqrt.comp_hasFDerivAt (f := fun y ↦ ⟪y, y⟫) x hsq).congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg x), innerSL_apply_apply]
    field_simp [hnorm_pos.ne']
    ring
  rw [coneGraphFun_def]
  refine (hnorm.const_mul c).congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  ring

/-- The gradient of `coneGraphFun c` at `x ≠ 0` is `(c / ‖x‖) • x`. -/
theorem gradient_coneGraphFun (c : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ∇ (coneGraphFun c) x = (c / ‖x‖) • x := by
  have hhg : HasGradientAt (coneGraphFun c) ((c / ‖x‖) • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hasFDerivAt_coneGraphFun c hx).congr_fderiv ?_
    ext v
    simp
  exact hhg.gradient

/-- The squared gradient norm of `coneGraphFun c` is identically `c²` on `ℝ² \ {0}`. -/
theorem norm_sq_gradient_coneGraphFun (c : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ‖∇ (coneGraphFun c) x‖ ^ 2 = c ^ 2 := by
  have hnorm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [gradient_coneGraphFun c hx, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
  field_simp [hnorm_ne]

/-- The graphical area factor squared `graphW2` of `coneGraphFun c` is identically `1 + c²` on
`ℝ² \ {0}`. -/
theorem graphW2_coneGraphFun (c : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    graphW2 (coneGraphFun c) x = 1 + c ^ 2 := by
  rw [graphW2_eq_one_add_norm_sq_gradient, norm_sq_gradient_coneGraphFun c hx]

private lemma scalarPartialDeriv_coneGraphFun (c : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) (ε : Fin 2) :
    scalarPartialDeriv (coneGraphFun c) x ε = c * x ε / ‖x‖ := by
  rw [scalarPartialDeriv_eq_gradient, gradient_coneGraphFun c hx, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma scalarPartialDeriv2_coneGraphFun (c : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) (ε η : Fin 2) :
    scalarPartialDeriv2 (coneGraphFun c) x ε η =
      (c / ‖x‖) * (if ε = η then (1 : ℝ) else 0) - c / ‖x‖ ^ 3 * x ε * x η := by
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnorm_ne : ‖x‖ ≠ 0 := hnorm_pos.ne'
  have hopen : IsOpen ({(0 : EuclideanSpace ℝ (Fin 2))}ᶜ : Set _) := isOpen_compl_singleton
  have hev : fderiv ℝ (coneGraphFun c) =ᶠ[𝓝 x]
      fun y : EuclideanSpace ℝ (Fin 2) ↦ (c / ‖y‖) • innerSL ℝ y := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨{(0 : EuclideanSpace ℝ (Fin 2))}ᶜ,
      hopen.mem_nhds hx, fun y hy ↦ (hasFDerivAt_coneGraphFun c hy).fderiv⟩
  have hnorm_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖)
      (‖x‖⁻¹ • innerSL ℝ x) x := by
    have h1 := hasFDerivAt_coneGraphFun 1 hx
    simpa [coneGraphFun_def] using h1
  have hcoeff_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ c / ‖y‖)
      (-(c / ‖x‖ ^ 3) • innerSL ℝ x) x := by
    have hinv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖⁻¹)
        (-(‖x‖ ^ 2)⁻¹ • (‖x‖⁻¹ • innerSL ℝ x)) x :=
      (hasDerivAt_inv hnorm_ne).comp_hasFDerivAt x hnorm_fd
    have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * ‖y‖⁻¹)
        (c • (-(‖x‖ ^ 2)⁻¹ • (‖x‖⁻¹ • innerSL ℝ x))) x :=
      hinv.const_mul c
    have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ c / ‖y‖) =
        fun y ↦ c * ‖y‖⁻¹ := funext fun y ↦ div_eq_mul_inv c ‖y‖
    rw [hfun]
    refine hmul.congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
    field_simp [hnorm_ne]
  let I : EuclideanSpace ℝ (Fin 2) →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := innerSL ℝ
  have hI : ∀ u v : EuclideanSpace ℝ (Fin 2), I u v = ⟪u, v⟫ := fun u v ↦
    innerSL_apply_apply (𝕜 := ℝ) u v
  have hlin_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ I y) I x := I.hasFDerivAt
  have hprod : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (c / ‖y‖) • I y)
      ((c / ‖x‖) • I + (-(c / ‖x‖ ^ 3) • innerSL ℝ x).smulRight (I x)) x :=
    hcoeff_fd.smul hlin_fd
  rw [scalarPartialDeriv2_apply, hev.fderiv_eq, hprod.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    hI, innerSL_apply_apply, EuclideanSpace.inner_single_right, one_mul]
  by_cases hεη : ε = η
  · subst hεη; simp [EuclideanSpace.single]; ring
  · simp [hεη, EuclideanSpace.single]

/-- Exact evaluation of `kropinaGraphPDELHS` on the radial cone `coneGraphFun c`:
`kropinaGraphPDELHS (coneGraphFun c) x = c³ (c² - 2) / ‖x‖`. -/
theorem kropinaGraphPDELHS_coneGraphFun (c : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    kropinaGraphPDELHS (coneGraphFun c) x = c ^ 3 * (c ^ 2 - 2) / ‖x‖ := by
  have hnorm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hW_ne : 1 + c ^ 2 ≠ 0 := by positivity
  have hnorm_sq : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  rw [kropinaGraphPDELHS_apply, graphW2_coneGraphFun c hx]
  simp only [Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    scalarPartialDeriv_coneGraphFun c hx, scalarPartialDeriv2_coneGraphFun c hx]
  have hx1_sq : x 1 ^ 2 = ‖x‖ ^ 2 - x 0 ^ 2 := by linarith
  have hx1_4 : x 1 ^ 4 = (‖x‖ ^ 2 - x 0 ^ 2) ^ 2 := by
    rw [show x 1 ^ 4 = (x 1 ^ 2) ^ 2 by ring, hx1_sq]
  field_simp [hnorm_ne, hW_ne]
  ring_nf
  rw [hx1_4, hx1_sq]
  ring

/-- At slope `c = √2`, the punctured cone graph `coneGraphFun (√2)` is Shen minimal at every
nonzero point `x ∈ ℝ² \ {0}` in `minkowskiKropina3 b` (`b ≠ 0`). -/
theorem isShenMinimalImmersionAt_coneGraphFun_sqrtTwo {b : ℝ} (hb : b ≠ 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    IsShenMinimalImmersionAt (minkowskiKropina3 b)
      (graphImmersion (coneGraphFun (Real.sqrt 2))) x := by
  have hcd : ContDiffAt ℝ 2 (coneGraphFun (Real.sqrt 2)) x :=
    (contDiffAt_coneGraphFun (Real.sqrt 2) hx).of_le (by simp)
  have hgrad : ∇ (coneGraphFun (Real.sqrt 2)) x ≠ 0 := by
    intro h0
    have hsq := norm_sq_gradient_coneGraphFun (Real.sqrt 2) hx
    rw [h0, norm_zero, zero_pow two_ne_zero, Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  rw [proposition_4_1_graph_minimal_iff hb hcd hgrad,
    kropinaGraphPDELHS_coneGraphFun (Real.sqrt 2) hx, Real.sq_sqrt (by norm_num)]
  norm_num

/-- For `c ≠ 0`, `coneGraphFun c` is not affine on the punctured plane `ℝ² \ {0}`. -/
theorem not_isAffineGraphFunOn_coneGraphFun {c : ℝ} (hc : c ≠ 0) :
    ¬ IsAffineGraphFunOn ({(0 : EuclideanSpace ℝ (Fin 2))}ᶜ : Set _) (coneGraphFun c) := by
  intro haff
  obtain ⟨a, v, hav⟩ := isAffineGraphFunOn_iff.mp haff
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : e₀ ≠ 0 := by
    intro h0
    have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h0
    simp [e₀] at this
  have hne₀ : -e₀ ≠ 0 := neg_ne_zero.mpr he₀
  have h2e₀ : (2 : ℝ) • e₀ ≠ 0 := smul_ne_zero two_ne_zero he₀
  have hnorm_e₀ : ‖e₀‖ = 1 := by simp [e₀]
  have h1 := hav e₀ he₀
  have hneg1 := hav (-e₀) hne₀
  have h2 := hav ((2 : ℝ) • e₀) h2e₀
  simp only [coneGraphFun_apply, norm_neg, norm_smul, Real.norm_ofNat, hnorm_e₀, mul_one,
    inner_neg_right, inner_smul_right] at h1 hneg1 h2
  have ha : a = c := by linarith
  have hv : ⟪v, e₀⟫ = 0 := by linarith
  exact hc (by linarith)

/-- **Counterexample to Literal Remark 4.1 on Proper Domains.** For every `k > 0`, on the
punctured plane `U = ℝ² \ {0}`, the cone `f(x) = √k · ‖x‖` is `C^∞` on `U` with constant
`‖∇ f x‖² = k` (and constant `W² = 1 + k`), yet is not affine on `U`. -/
theorem remark_4_1_proper_domain_counterexample {k : ℝ} (hk : 0 < k) :
    let U : Set (EuclideanSpace ℝ (Fin 2)) := {0}ᶜ
    let f := coneGraphFun (Real.sqrt k)
    ContDiffOn ℝ ∞ f U ∧
      (∀ x ∈ U, ‖∇ f x‖ ^ 2 = k) ∧
      (∀ x ∈ U, graphW2 f x = 1 + k) ∧
      ¬ IsAffineGraphFunOn U f := by
  refine ⟨contDiffOn_coneGraphFun (Real.sqrt k), ?_, ?_, ?_⟩
  · intro x hx
    rw [norm_sq_gradient_coneGraphFun (Real.sqrt k) hx, Real.sq_sqrt hk.le]
  · intro x hx
    rw [graphW2_coneGraphFun (Real.sqrt k) hx, Real.sq_sqrt hk.le]
  · exact not_isAffineGraphFunOn_coneGraphFun (Real.sqrt_pos.mpr hk).ne'

end ConeCounterexample

end Papers.arxiv_2102_05834
