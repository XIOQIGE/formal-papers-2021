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

public import Papers.arxiv_2102_05834.MinimalGraphs
public import PaperLib.Geometry.MeanCurvatureBernstein.TranslationSurface

/-!
# Minimal Translation Surfaces in Three-Dimensional Kropina Minkowski Space

Formalizes Section 5 and Theorem 1.3 of Gangopadhyay--Kumar--Tiwari on translation surfaces
`φ(x¹, x²) = (x¹, x², f(x¹) + g(x²))` in three-dimensional Kropina Minkowski space:

- Section 5 derivative and jet identities along `TauCeti.translationGraphFun f g`, reducing the
  graphical Kropina minimal surface PDE to
  `transLambda (f'(x¹)²) (g'(x²)²) * f''(x¹) + transMu (f'(x¹)²) (g'(x²)²) * g''(x²) = 0`.
- Exact `K(p), L(p)` decomposition `transLambda r s = transK (r + s) - transL (r + s) * (r - s)`
  and `transMu r s = transK (r + s) + transL (r + s) * (r - s)`, together with exact quotient and
  derivative formulas for `K / L` and explicit refutations of the algebraic typos in literal
  equations (5.24) and (5.25) of the preprint.
- Pure algebraic cross-ratio non-separability for `transLambda` and `transMu` via the polynomial
  mixed partial numerator `transSepPoly`, together with a quadratic root argument for the
  one-variable case, avoiding higher-regularity or inverse-function assumptions and working
  directly for `C²` functions.
- **Theorem 1.3** (rectangular, local on connected open sets `U ⊆ ℝ²`, and global on `ℝ²`): every
  `C²` minimal translation surface in three-dimensional Kropina Minkowski space is affine (a
  plane), together with a standing-hypothesis non-vacuity witness.

All results are proved under standard Lean axioms.
-/

public section

open Filter Set Matrix FinslerGeometry TauCeti
open scoped Topology ContDiff Gradient RealInnerProductSpace Matrix.Norms.Elementwise

namespace Papers.arxiv_2102_05834

attribute [local instance] elementwiseTopologicalSpace

/-! ### 1. Translation Surface PDE and Jet Identities -/

section TranslationPDE

/-- Coefficient `λ(r, s) = 8r + 2r(r + s) + (1 + s)(r + s)(r + s - 2)` of `f''` in the Kropina
minimal translation surface PDE. -/
def transLambda (r s : ℝ) : ℝ :=
  8 * r + 2 * r * (r + s) + (1 + s) * (r + s) * (r + s - 2)

/-- Definitional formula for `transLambda`. -/
theorem transLambda_def :
    transLambda = fun r s ↦ 8 * r + 2 * r * (r + s) + (1 + s) * (r + s) * (r + s - 2) := by
  rfl

/-- Pointwise evaluation of `transLambda`. -/
@[simp, grind =]
theorem transLambda_apply (r s : ℝ) :
    transLambda r s = 8 * r + 2 * r * (r + s) + (1 + s) * (r + s) * (r + s - 2) := by
  rfl

/-- Coefficient `μ(r, s) = 8s + 2s(r + s) + (1 + r)(r + s)(r + s - 2)` of `g''` in the Kropina
minimal translation surface PDE. -/
def transMu (r s : ℝ) : ℝ :=
  8 * s + 2 * s * (r + s) + (1 + r) * (r + s) * (r + s - 2)

/-- Definitional formula for `transMu`. -/
theorem transMu_def :
    transMu = fun r s ↦ 8 * s + 2 * s * (r + s) + (1 + r) * (r + s) * (r + s - 2) := by
  rfl

/-- Pointwise evaluation of `transMu`. -/
@[simp, grind =]
theorem transMu_apply (r s : ℝ) :
    transMu r s = 8 * s + 2 * s * (r + s) + (1 + r) * (r + s) * (r + s - 2) := by
  rfl

/-- Symmetry relating `transMu` and `transLambda` under swapping `r` and `s`. -/
theorem transMu_eq_transLambda_swap (r s : ℝ) : transMu r s = transLambda s r := by
  rw [transMu_apply, transLambda_apply]
  ring

/-- First partial derivative of `translationGraphFun f g` in the `x¹` direction. -/
theorem scalarPartialDeriv_translationGraphFun_zero {f g : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f (x 0))
    (hg : DifferentiableAt ℝ g (x 1)) :
    scalarPartialDeriv (translationGraphFun f g) x 0 = deriv f (x 0) := by
  rw [scalarPartialDeriv_apply, TauCeti.fderiv_translationGraphFun_apply hf hg]
  simp [EuclideanSpace.single]

/-- First partial derivative of `translationGraphFun f g` in the `x²` direction. -/
theorem scalarPartialDeriv_translationGraphFun_one {f g : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f (x 0))
    (hg : DifferentiableAt ℝ g (x 1)) :
    scalarPartialDeriv (translationGraphFun f g) x 1 = deriv g (x 1) := by
  rw [scalarPartialDeriv_apply, TauCeti.fderiv_translationGraphFun_apply hf hg]
  simp [EuclideanSpace.single]

/-- Pure second partial derivative `∂²/∂(x¹)²` of `translationGraphFun f g`. -/
theorem scalarPartialDeriv2_translationGraphFun_zero_zero {f g : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f (x 0))
    (hg : ContDiffAt ℝ 2 g (x 1)) :
    scalarPartialDeriv2 (translationGraphFun f g) x 0 0 = deriv (deriv f) (x 0) := by
  rw [scalarPartialDeriv2_apply, TauCeti.fderiv_fderiv_translationGraphFun_zero_zero hf hg]

/-- Pure second partial derivative `∂²/∂(x²)²` of `translationGraphFun f g`. -/
theorem scalarPartialDeriv2_translationGraphFun_one_one {f g : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f (x 0))
    (hg : ContDiffAt ℝ 2 g (x 1)) :
    scalarPartialDeriv2 (translationGraphFun f g) x 1 1 = deriv (deriv g) (x 1) := by
  rw [scalarPartialDeriv2_apply, TauCeti.fderiv_fderiv_translationGraphFun_one_one hf hg]

/-- Mixed second partial derivative `∂²/(∂x¹ ∂x²)` of `translationGraphFun f g` vanishes. -/
theorem scalarPartialDeriv2_translationGraphFun_zero_one {f g : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f (x 0))
    (hg : ContDiffAt ℝ 2 g (x 1)) :
    scalarPartialDeriv2 (translationGraphFun f g) x 0 1 = 0 := by
  rw [scalarPartialDeriv2_apply, TauCeti.fderiv_fderiv_translationGraphFun_zero_one hf hg]

/-- Mixed second partial derivative `∂²/(∂x² ∂x¹)` of `translationGraphFun f g` vanishes. -/
theorem scalarPartialDeriv2_translationGraphFun_one_zero {f g : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f (x 0))
    (hg : ContDiffAt ℝ 2 g (x 1)) :
    scalarPartialDeriv2 (translationGraphFun f g) x 1 0 = 0 := by
  rw [scalarPartialDeriv2_apply, TauCeti.fderiv_fderiv_translationGraphFun_one_zero hf hg]

/-- Squared Euclidean area element `W²` for a translation graph. -/
theorem graphW2_translationGraphFun {f g : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f (x 0)) (hg : DifferentiableAt ℝ g (x 1)) :
    graphW2 (translationGraphFun f g) x = 1 + deriv f (x 0) ^ 2 + deriv g (x 1) ^ 2 := by
  rw [graphW2_apply, scalarPartialDeriv_translationGraphFun_zero hf hg,
    scalarPartialDeriv_translationGraphFun_one hf hg]

/-- Kropina jet invariant `E` along a translation graph immersion. -/
theorem matsumotoJetE_translationGraphFun (b : ℝ) {f g : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f (x 0))
    (hg : DifferentiableAt ℝ g (x 1)) :
    matsumotoJetE b (jacobianMatrix (graphImmersion (translationGraphFun f g)) x) =
      b ^ 2 * (deriv f (x 0) ^ 2 + deriv g (x 1) ^ 2) := by
  rw [matsumotoJetE_graphImmersion b (hf.translationGraphFun hg),
    graphW2_translationGraphFun hf hg]
  ring

/-- First identity of the translation surface jet table: `∑ i, (∂C / ∂z^i_ε) v^i = 0`. -/
theorem trans_dC_v {f g : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f (x 0)) (hg : DifferentiableAt ℝ g (x 1)) (ε : Fin 2) :
    ∑ i : Fin 3,
      jetPartialDeriv jetAreaElement
          (jacobianMatrix (graphImmersion (translationGraphFun f g)) x) i ε *
        surfaceNormalCross
          (jacobianMatrix (graphImmersion (translationGraphFun f g)) x) i = 0 :=
  graph_dC_v (hf.translationGraphFun hg) ε

/-- Second identity of the translation surface jet table:
`∑ i, (∂E / ∂z^i_ε) v^i = 2 b² (δ_{ε0} f'(x¹) + δ_{ε1} g'(x²))`. -/
theorem trans_dE_v (b : ℝ) {f g : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f (x 0)) (hg : DifferentiableAt ℝ g (x 1)) (ε : Fin 2) :
    ∑ i : Fin 3,
      jetPartialDeriv (matsumotoJetE b)
          (jacobianMatrix (graphImmersion (translationGraphFun f g)) x) i ε *
        surfaceNormalCross
          (jacobianMatrix (graphImmersion (translationGraphFun f g)) x) i =
      2 * b ^ 2 * (if ε = 0 then deriv f (x 0) else deriv g (x 1)) := by
  rw [graph_dE_v b (hf.translationGraphFun hg) ε]
  by_cases hε : ε = 0
  · subst hε
    rw [scalarPartialDeriv_translationGraphFun_zero hf hg]
    simp
  · have hε1 : ε = 1 := by omega
    subst hε1
    rw [scalarPartialDeriv_translationGraphFun_one hf hg]
    simp

/-- Third identity of the translation surface jet table: contraction of `∂C / ∂z^j_η` against
`∂²φ^j / (∂x^ε ∂x^η)`. -/
theorem trans_dC_d2 {f g : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 f (x 0)) (hg : ContDiffAt ℝ 2 g (x 1)) (ε : Fin 2) :
    ∑ j : Fin 3, ∑ η : Fin 2,
      jetPartialDeriv jetAreaElement
          (jacobianMatrix (graphImmersion (translationGraphFun f g)) x) j η *
        partialDeriv2 (graphImmersion (translationGraphFun f g)) x j ε η =
      (if ε = 0 then deriv f (x 0) * deriv (deriv f) (x 0)
        else deriv g (x 1) * deriv (deriv g) (x 1)) /
        Real.sqrt (1 + deriv f (x 0) ^ 2 + deriv g (x 1) ^ 2) := by
  have hfd : DifferentiableAt ℝ f (x 0) := hf.differentiableAt (by simp)
  have hgd : DifferentiableAt ℝ g (x 1) := hg.differentiableAt (by simp)
  rw [graph_dC_d2 (hfd.translationGraphFun hgd) ε, graphW2_translationGraphFun hfd hgd,
    scalarPartialDeriv_translationGraphFun_zero hfd hgd,
    scalarPartialDeriv_translationGraphFun_one hfd hgd]
  by_cases hε : ε = 0
  · subst hε
    rw [scalarPartialDeriv2_translationGraphFun_zero_zero hf hg,
      scalarPartialDeriv2_translationGraphFun_zero_one hf hg]
    simp
  · have hε1 : ε = 1 := by omega
    subst hε1
    rw [scalarPartialDeriv2_translationGraphFun_one_zero hf hg,
      scalarPartialDeriv2_translationGraphFun_one_one hf hg]
    simp

/-- Fourth identity of the translation surface jet table: contraction of `∂E / ∂z^j_η` against
`∂²φ^j / (∂x^ε ∂x^η)`. -/
theorem trans_dE_d2 (b : ℝ) {f g : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 f (x 0)) (hg : ContDiffAt ℝ 2 g (x 1)) (ε : Fin 2) :
    ∑ j : Fin 3, ∑ η : Fin 2,
      jetPartialDeriv (matsumotoJetE b)
          (jacobianMatrix (graphImmersion (translationGraphFun f g)) x) j η *
        partialDeriv2 (graphImmersion (translationGraphFun f g)) x j ε η =
      2 * b ^ 2 *
        (if ε = 0 then deriv f (x 0) * deriv (deriv f) (x 0)
          else deriv g (x 1) * deriv (deriv g) (x 1)) := by
  have hfd : DifferentiableAt ℝ f (x 0) := hf.differentiableAt (by simp)
  have hgd : DifferentiableAt ℝ g (x 1) := hg.differentiableAt (by simp)
  rw [graph_dE_d2 b (hfd.translationGraphFun hgd) ε,
    scalarPartialDeriv_translationGraphFun_zero hfd hgd,
    scalarPartialDeriv_translationGraphFun_one hfd hgd]
  by_cases hε : ε = 0
  · subst hε
    rw [scalarPartialDeriv2_translationGraphFun_zero_zero hf hg,
      scalarPartialDeriv2_translationGraphFun_zero_one hf hg]
    simp
  · have hε1 : ε = 1 := by omega
    subst hε1
    rw [scalarPartialDeriv2_translationGraphFun_one_zero hf hg,
      scalarPartialDeriv2_translationGraphFun_one_one hf hg]
    simp

/-- Fifth identity of the translation surface jet table: full second-order contraction of `E`
along the graph normal `v`. -/
theorem trans_d2E_v (b : ℝ) {f g : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 f (x 0)) (hg : ContDiffAt ℝ 2 g (x 1)) :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ ε : Fin 2, ∑ η : Fin 2,
      jetPartialDeriv2 (matsumotoJetE b)
          (jacobianMatrix (graphImmersion (translationGraphFun f g)) x) i ε j η *
        partialDeriv2 (graphImmersion (translationGraphFun f g)) x j ε η *
        surfaceNormalCross
          (jacobianMatrix (graphImmersion (translationGraphFun f g)) x) i =
      2 * b ^ 2 *
        ((1 + deriv g (x 1) ^ 2) * deriv (deriv f) (x 0) +
          (1 + deriv f (x 0) ^ 2) * deriv (deriv g) (x 1)) := by
  have hfd : DifferentiableAt ℝ f (x 0) := hf.differentiableAt (by simp)
  have hgd : DifferentiableAt ℝ g (x 1) := hg.differentiableAt (by simp)
  rw [graph_d2E_v b (hf.translationGraphFun hg),
    scalarPartialDeriv_translationGraphFun_zero hfd hgd,
    scalarPartialDeriv_translationGraphFun_one hfd hgd,
    scalarPartialDeriv2_translationGraphFun_zero_zero hf hg,
    scalarPartialDeriv2_translationGraphFun_zero_one hf hg,
    scalarPartialDeriv2_translationGraphFun_one_one hf hg]
  ring

/-- Sixth identity of the translation surface jet table: full second-order contraction of `C²`
along the graph normal `v`. -/
theorem trans_d2C2_v {f g : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 f (x 0)) (hg : ContDiffAt ℝ 2 g (x 1)) :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ ε : Fin 2, ∑ η : Fin 2,
      jetPartialDeriv2 jetAreaSq
          (jacobianMatrix (graphImmersion (translationGraphFun f g)) x) i ε j η *
        partialDeriv2 (graphImmersion (translationGraphFun f g)) x j ε η *
        surfaceNormalCross
          (jacobianMatrix (graphImmersion (translationGraphFun f g)) x) i =
      2 *
        ((1 + deriv g (x 1) ^ 2) * deriv (deriv f) (x 0) +
          (1 + deriv f (x 0) ^ 2) * deriv (deriv g) (x 1)) := by
  have hfd : DifferentiableAt ℝ f (x 0) := hf.differentiableAt (by simp)
  have hgd : DifferentiableAt ℝ g (x 1) := hg.differentiableAt (by simp)
  rw [graph_d2C2_v (hf.translationGraphFun hg),
    scalarPartialDeriv_translationGraphFun_zero hfd hgd,
    scalarPartialDeriv_translationGraphFun_one hfd hgd,
    scalarPartialDeriv2_translationGraphFun_zero_zero hf hg,
    scalarPartialDeriv2_translationGraphFun_zero_one hf hg,
    scalarPartialDeriv2_translationGraphFun_one_one hf hg]
  ring

/-- Exact evaluation of `kropinaGraphPDELHS` on a `C²` translation surface graph. -/
theorem kropinaGraphPDELHS_translationGraphFun {f g : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f (x 0))
    (hg : ContDiffAt ℝ 2 g (x 1)) :
    kropinaGraphPDELHS (translationGraphFun f g) x =
      (transLambda (deriv f (x 0) ^ 2) (deriv g (x 1) ^ 2) * deriv (deriv f) (x 0) +
        transMu (deriv f (x 0) ^ 2) (deriv g (x 1) ^ 2) * deriv (deriv g) (x 1)) /
        graphW2 (translationGraphFun f g) x := by
  have hfd : DifferentiableAt ℝ f (x 0) := hf.differentiableAt (by simp)
  have hgd : DifferentiableAt ℝ g (x 1) := hg.differentiableAt (by simp)
  have hWne : graphW2 (translationGraphFun f g) x ≠ 0 :=
    (graphW2_pos (translationGraphFun f g) x).ne'
  rw [kropinaGraphPDELHS_apply]
  simp only [Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    scalarPartialDeriv_translationGraphFun_zero hfd hgd,
    scalarPartialDeriv_translationGraphFun_one hfd hgd,
    scalarPartialDeriv2_translationGraphFun_zero_zero hf hg,
    scalarPartialDeriv2_translationGraphFun_zero_one hf hg,
    scalarPartialDeriv2_translationGraphFun_one_zero hf hg,
    scalarPartialDeriv2_translationGraphFun_one_one hf hg,
    transLambda_apply, transMu_apply]
  field_simp [hWne]
  rw [graphW2_translationGraphFun hfd hgd]
  ring

/-- Characterization of Shen minimality for a non-horizontal `C²` translation surface in
`minkowskiKropina3 b` (`b ≠ 0`). -/
theorem translationGraphFun_minimal_iff {b : ℝ} (hb : b ≠ 0) {f g : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f (x 0))
    (hg : ContDiffAt ℝ 2 g (x 1)) (hgrad : ∇ (translationGraphFun f g) x ≠ 0) :
    IsShenMinimalImmersionAt (minkowskiKropina3 b)
        (graphImmersion (translationGraphFun f g)) x ↔
      transLambda (deriv f (x 0) ^ 2) (deriv g (x 1) ^ 2) * deriv (deriv f) (x 0) +
        transMu (deriv f (x 0) ^ 2) (deriv g (x 1) ^ 2) * deriv (deriv g) (x 1) = 0 := by
  rw [proposition_4_1_graph_minimal_iff hb (hf.translationGraphFun hg) hgrad,
    kropinaGraphPDELHS_translationGraphFun hf hg,
    div_eq_zero_iff]
  exact ⟨fun h ↦ h.resolve_right (graphW2_pos (translationGraphFun f g) x).ne', Or.inl⟩

end TranslationPDE

/-! ### 2. `K(p), L(p)` Decomposition and Exact `K / L` Formulas -/

section KLDecomposition

/-- Even part `K(p) = p³ / 2 + p² + 2p` in the `(p, q) = (r + s, r - s)` decomposition of
`transLambda` and `transMu`. -/
noncomputable def transK (p : ℝ) : ℝ :=
  p ^ 3 / 2 + p ^ 2 + 2 * p

/-- Definitional formula for `transK`. -/
theorem transK_def : transK = fun p ↦ p ^ 3 / 2 + p ^ 2 + 2 * p := by rfl

/-- Pointwise evaluation of `transK`. -/
@[simp, grind =]
theorem transK_apply (p : ℝ) : transK p = p ^ 3 / 2 + p ^ 2 + 2 * p := by rfl

/-- Equivalence of `transK` with the unexpanded formula of the preprint. -/
theorem transK_eq_paper (p : ℝ) :
    transK p = 4 * p + p ^ 2 + p * (p - 2) + (1 / 2) * p ^ 2 * (p - 2) := by
  rw [transK_apply]
  ring

/-- Odd-coefficient part `L(p) = p² / 2 - 2p - 4` in the `(p, q) = (r + s, r - s)` decomposition
of `transLambda` and `transMu`. -/
noncomputable def transL (p : ℝ) : ℝ :=
  p ^ 2 / 2 - 2 * p - 4

/-- Definitional formula for `transL`. -/
theorem transL_def : transL = fun p ↦ p ^ 2 / 2 - 2 * p - 4 := by rfl

/-- Pointwise evaluation of `transL`. -/
@[simp, grind =]
theorem transL_apply (p : ℝ) : transL p = p ^ 2 / 2 - 2 * p - 4 := by rfl

/-- Equivalence of `transL` with the unexpanded formula of the preprint. -/
theorem transL_eq_paper (p : ℝ) :
    transL p = (1 / 2) * p * (p - 2) - p - 4 := by
  rw [transL_apply]
  ring

/-- Decomposition `λ(r, s) = K(r + s) - L(r + s) (r - s)`. -/
theorem transLambda_eq_K_sub_L (r s : ℝ) :
    transLambda r s = transK (r + s) - transL (r + s) * (r - s) := by
  rw [transLambda_apply, transK_apply, transL_apply]
  ring

/-- Decomposition `μ(r, s) = K(r + s) + L(r + s) (r - s)`. -/
theorem transMu_eq_K_add_L (r s : ℝ) :
    transMu r s = transK (r + s) + transL (r + s) * (r - s) := by
  rw [transMu_apply, transK_apply, transL_apply]
  ring

/-- Exact polynomial division formula for `K(p) / L(p)` away from the roots of `p² - 4p - 8`. -/
theorem transK_div_transL_eq {p : ℝ} (hp : p ^ 2 - 4 * p - 8 ≠ 0) :
    transK p / transL p = p + 6 + (36 * p + 48) / (p ^ 2 - 4 * p - 8) := by
  have hL : transL p = (p ^ 2 - 4 * p - 8) / 2 := by
    rw [transL_apply]
    ring
  rw [transK_apply, hL]
  apply mul_right_cancel₀ hp
  rw [add_mul, div_mul_cancel₀ _ hp]
  have hdiv :
      (p ^ 3 / 2 + p ^ 2 + 2 * p) / ((p ^ 2 - 4 * p - 8) / 2) * (p ^ 2 - 4 * p - 8) =
        p ^ 3 + 2 * p ^ 2 + 4 * p := by
    rw [div_div_eq_mul_div, div_mul_cancel₀ _ hp]
    ring
  rw [hdiv]
  ring

/-- Exact derivative of `p ↦ K(p) / L(p)` away from the roots of `p² - 4p - 8`. -/
theorem hasDerivAt_transK_div_transL {p : ℝ} (hp : p ^ 2 - 4 * p - 8 ≠ 0) :
    HasDerivAt (fun t ↦ transK t / transL t)
      ((p ^ 4 - 8 * p ^ 3 - 36 * p ^ 2 - 32 * p - 32) / (p ^ 2 - 4 * p - 8) ^ 2) p := by
  have hK : HasDerivAt transK (3 * p ^ 2 / 2 + 2 * p + 2) p := by
    rw [transK_def]
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 2) (3 * p ^ 2 / 2) p := by
      simpa using (hasDerivAt_pow 3 p).div_const (2 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * p) p := by
      simpa using hasDerivAt_pow 2 p
    have h3 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 p := by
      simpa using (hasDerivAt_id p).const_mul (2 : ℝ)
    exact (h1.add h2).add h3
  have hL : HasDerivAt transL (p - 2) p := by
    rw [transL_def]
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) p p := by
      have h := (hasDerivAt_pow 2 p).div_const (2 : ℝ)
      refine h.congr_deriv ?_
      ring
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 p := by
      simpa using (hasDerivAt_id p).const_mul (2 : ℝ)
    exact (h1.sub h2).sub_const (4 : ℝ)
  have hLne : transL p ≠ 0 := by
    rw [transL_apply]
    intro h
    apply hp
    linarith
  refine (hK.div hL hLne).congr_deriv ?_
  rw [transL_apply] at hLne
  rw [transK_apply, transL_apply]
  field_simp [hLne, hp]
  ring

/-- Counterexample at `p = 1` refuting the literal quotient formula `eqn5.24` of the preprint. -/
theorem paper_eqn5_24_disproof :
    transK 1 / transL 1 ≠ 1 + (4 * (1 : ℝ) ^ 2 + 12 * 1) / (1 ^ 2 - 4 * 1 - 8) := by
  rw [transK_apply, transL_apply]
  norm_num

/-- Counterexample at `p = 1` refuting the literal derivative formula `eqn5.25` of the
preprint. -/
theorem paper_eqn5_25_disproof :
    deriv (fun t ↦ transK t / transL t) 1 ≠
      1 - 4 * ((1 : ℝ) ^ 2 + 34 * 1 + 12) / (1 ^ 2 - 4 * 1 - 8) ^ 2 := by
  have hd := (hasDerivAt_transK_div_transL (p := 1) (by norm_num)).deriv
  rw [hd]
  norm_num

/-- At `p = 1`, the squared derivative `((K / L)')²` is strictly different from `1`. -/
theorem deriv_transK_div_transL_sq_ne_one_at_one :
    deriv (fun t ↦ transK t / transL t) 1 ^ 2 ≠ 1 := by
  have hd := (hasDerivAt_transK_div_transL (p := 1) (by norm_num)).deriv
  rw [hd]
  norm_num

end KLDecomposition

/-! ### 3. Pure Algebraic Non-Separability and One-Variable Root Lemma -/

section NonSeparability

/-- Explicit polynomial numerator of the mixed partial derivative of the cross-ratio functional
for `(transLambda, transMu)`. -/
def transSepPoly (r s : ℝ) : ℝ :=
  let p := r + s
  let q := r - s
  3 * p * q * (-3 * (p ^ 2 - 4 * p - 8) * (p ^ 2 + 4 * p + 8) * q ^ 2 +
    (p ^ 2 + 2 * p + 4) * (9 * p ^ 4 + 22 * p ^ 3 - 48 * p - 32))

/-- Definitional formula for `transSepPoly`. -/
theorem transSepPoly_def :
    transSepPoly = fun r s ↦
      let p := r + s
      let q := r - s
      3 * p * q * (-3 * (p ^ 2 - 4 * p - 8) * (p ^ 2 + 4 * p + 8) * q ^ 2 +
        (p ^ 2 + 2 * p + 4) * (9 * p ^ 4 + 22 * p ^ 3 - 48 * p - 32)) := by
  rfl

/-- Pointwise evaluation of `transSepPoly`. -/
@[simp, grind =]
theorem transSepPoly_apply (r s : ℝ) :
    transSepPoly r s =
      let p := r + s
      let q := r - s
      3 * p * q * (-3 * (p ^ 2 - 4 * p - 8) * (p ^ 2 + 4 * p + 8) * q ^ 2 +
        (p ^ 2 + 2 * p + 4) * (9 * p ^ 4 + 22 * p ^ 3 - 48 * p - 32)) := by
  rfl

private def dTransLambdaLeft (r s : ℝ) : ℝ :=
  8 + 4 * r + 2 * s + (1 + s) * (2 * (r + s) - 2)

private def dTransMuLeft (r s : ℝ) : ℝ :=
  2 * s + (r + s) * (r + s - 2) + (1 + r) * (2 * (r + s) - 2)

private lemma hasDerivAt_transLambda_left (r s : ℝ) :
    HasDerivAt (fun x ↦ transLambda x s) (dTransLambdaLeft r s) r := by
  have hfn : (fun x ↦ transLambda x s) =
      fun x ↦ 8 * x + 2 * x * (x + s) + (1 + s) * (x + s) * (x + s - 2) := by
    ext x; exact transLambda_apply x s
  rw [hfn]
  have h1 : HasDerivAt (fun x : ℝ ↦ 8 * x) 8 r := by
    simpa using (hasDerivAt_id r).const_mul (8 : ℝ)
  have h2a : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 r := by
    simpa using (hasDerivAt_id r).const_mul (2 : ℝ)
  have h2b : HasDerivAt (fun x : ℝ ↦ x + s) 1 r := by
    simpa using (hasDerivAt_id r).add_const s
  have h3a : HasDerivAt (fun x : ℝ ↦ (1 + s) * (x + s)) (1 + s) r := by
    simpa using h2b.const_mul (1 + s)
  have h3b : HasDerivAt (fun x : ℝ ↦ x + s - 2) 1 r := by
    simpa using h2b.sub_const (2 : ℝ)
  refine ((h1.add (h2a.mul h2b)).add (h3a.mul h3b)).congr_deriv ?_
  dsimp only [dTransLambdaLeft]
  ring

private lemma hasDerivAt_transMu_left (r s : ℝ) :
    HasDerivAt (fun x ↦ transMu x s) (dTransMuLeft r s) r := by
  have hfn : (fun x ↦ transMu x s) =
      fun x ↦ 8 * s + 2 * s * (x + s) + (1 + x) * (x + s) * (x + s - 2) := by
    ext x; exact transMu_apply x s
  rw [hfn]
  have h1 : HasDerivAt (fun _ : ℝ ↦ 8 * s) 0 r := hasDerivAt_const r (8 * s)
  have hxs : HasDerivAt (fun x : ℝ ↦ x + s) 1 r := by
    simpa using (hasDerivAt_id r).add_const s
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 * s * (x + s)) (2 * s) r := by
    simpa using hxs.const_mul (2 * s)
  have h1x : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 r := by
    simpa using (hasDerivAt_id r).const_add (1 : ℝ)
  have hxs2 : HasDerivAt (fun x : ℝ ↦ x + s - 2) 1 r := by
    simpa using hxs.sub_const (2 : ℝ)
  refine ((h1.add h2).add ((h1x.mul hxs).mul hxs2)).congr_deriv ?_
  dsimp only [dTransMuLeft]
  simp only [Pi.mul_apply]
  ring

private lemma hasDerivAt_transLambda_right (r s : ℝ) :
    HasDerivAt (fun y ↦ transLambda r y) (dTransMuLeft s r) s := by
  have hfn : (fun y ↦ transLambda r y) = fun y ↦ transMu y r := by
    ext y; exact (transMu_eq_transLambda_swap y r).symm
  rw [hfn]
  exact hasDerivAt_transMu_left s r

private lemma hasDerivAt_transMu_right (r s : ℝ) :
    HasDerivAt (fun y ↦ transMu r y) (dTransLambdaLeft s r) s := by
  have hfn : (fun y ↦ transMu r y) = fun y ↦ transLambda y r := by
    ext y; exact transMu_eq_transLambda_swap r y
  rw [hfn]
  exact hasDerivAt_transLambda_left s r

private lemma hasDerivAt_dTransLambdaLeft_right (r s : ℝ) :
    HasDerivAt (fun y ↦ dTransLambdaLeft r y) (2 * r + 4 * s + 2) s := by
  have hfn : (fun y ↦ dTransLambdaLeft r y) =
      fun y ↦ 8 + 4 * r + 2 * y + (1 + y) * (2 * (r + y) - 2) := by
    ext y; rfl
  rw [hfn]
  have h1 : HasDerivAt (fun _ : ℝ ↦ 8 + 4 * r) 0 s := hasDerivAt_const s _
  have h2 : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 s := by
    simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
  have h3a : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 s := by
    simpa using (hasDerivAt_id s).const_add (1 : ℝ)
  have h3b : HasDerivAt (fun y : ℝ ↦ 2 * (r + y) - 2) 2 s := by
    have h := ((hasDerivAt_id s).const_add r).const_mul (2 : ℝ)
    simpa using h.sub_const (2 : ℝ)
  refine ((h1.add h2).add (h3a.mul h3b)).congr_deriv ?_
  ring

private lemma hasDerivAt_dTransMuLeft_right (r s : ℝ) :
    HasDerivAt (fun y ↦ dTransMuLeft r y) (4 * r + 2 * s + 2) s := by
  have hfn : (fun y ↦ dTransMuLeft r y) =
      fun y ↦ 2 * y + (r + y) * (r + y - 2) + (1 + r) * (2 * (r + y) - 2) := by
    ext y; rfl
  rw [hfn]
  have h1 : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 s := by
    simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
  have hry : HasDerivAt (fun y : ℝ ↦ r + y) 1 s := by
    simpa using (hasDerivAt_id s).const_add r
  have hry2 : HasDerivAt (fun y : ℝ ↦ r + y - 2) 1 s := by
    simpa using hry.sub_const (2 : ℝ)
  have h3 : HasDerivAt (fun y : ℝ ↦ (1 + r) * (2 * (r + y) - 2)) ((1 + r) * 2) s := by
    have h := (hry.const_mul (2 : ℝ)).sub_const (2 : ℝ)
    simpa using h.const_mul (1 + r)
  refine ((h1.add (hry.mul hry2)).add h3).congr_deriv ?_
  ring

/-- Cross-ratio elimination identity: if `transLambda r s * α r + transMu r s * β s = 0` on
`Ioo r₁ r₂ × Ioo s₁ s₂` with `α` nonvanishing, then the cross-ratio determinant vanishes. -/
theorem transLambda_transMu_crossRatio_eq_zero {r₁ r₂ s₁ s₂ : ℝ} {α β : ℝ → ℝ}
    (hα : ∀ r ∈ Set.Ioo r₁ r₂, α r ≠ 0)
    (heq : ∀ r ∈ Set.Ioo r₁ r₂, ∀ s ∈ Set.Ioo s₁ s₂,
      transLambda r s * α r + transMu r s * β s = 0)
    {r r' s s' : ℝ} (hr : r ∈ Set.Ioo r₁ r₂) (hr' : r' ∈ Set.Ioo r₁ r₂)
    (hs : s ∈ Set.Ioo s₁ s₂) (hs' : s' ∈ Set.Ioo s₁ s₂) :
    transLambda r s * transLambda r' s' * transMu r s' * transMu r' s -
      transLambda r s' * transLambda r' s * transMu r s * transMu r' s' = 0 := by
  have h1 : transLambda r s * α r = -(transMu r s * β s) :=
    eq_neg_of_add_eq_zero_left (heq r hr s hs)
  have h2 : transLambda r' s' * α r' = -(transMu r' s' * β s') :=
    eq_neg_of_add_eq_zero_left (heq r' hr' s' hs')
  have h3 : transLambda r s' * α r = -(transMu r s' * β s') :=
    eq_neg_of_add_eq_zero_left (heq r hr s' hs')
  have h4 : transLambda r' s * α r' = -(transMu r' s * β s) :=
    eq_neg_of_add_eq_zero_left (heq r' hr' s hs)
  have hmul :
      (transLambda r s * transLambda r' s' * transMu r s' * transMu r' s -
        transLambda r s' * transLambda r' s * transMu r s * transMu r' s') *
        (α r * α r') = 0 := by
    calc (transLambda r s * transLambda r' s' * transMu r s' * transMu r' s -
            transLambda r s' * transLambda r' s * transMu r s * transMu r' s') *
            (α r * α r')
        = (transLambda r s * α r) * (transLambda r' s' * α r') *
              (transMu r s' * transMu r' s) -
            (transLambda r s' * α r) * (transLambda r' s * α r') *
              (transMu r s * transMu r' s') := by ring
      _ = (-(transMu r s * β s)) * (-(transMu r' s' * β s')) *
              (transMu r s' * transMu r' s) -
            (-(transMu r s' * β s')) * (-(transMu r' s * β s)) *
              (transMu r s * transMu r' s') := by rw [h1, h2, h3, h4]
      _ = 0 := by ring
  exact (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero (hα r hr) (hα r' hr'))

/-- Differentiating the vanishing cross-ratio functional in `r'` at `r` and in `s'` at `s`
forces `transSepPoly r s = 0`. -/
theorem transSepPoly_eq_zero_of_separable {r₁ r₂ s₁ s₂ : ℝ} {α β : ℝ → ℝ}
    (hα : ∀ r ∈ Set.Ioo r₁ r₂, α r ≠ 0)
    (heq : ∀ r ∈ Set.Ioo r₁ r₂, ∀ s ∈ Set.Ioo s₁ s₂,
      transLambda r s * α r + transMu r s * β s = 0)
    {r s : ℝ} (hr : r ∈ Set.Ioo r₁ r₂) (hs : s ∈ Set.Ioo s₁ s₂) :
    transSepPoly r s = 0 := by
  let P : ℝ → ℝ → ℝ := fun x y ↦ transLambda x y * transMu x y
  let Q : ℝ → ℝ → ℝ := fun x y ↦
    dTransLambdaLeft x y * transMu x y - transLambda x y * dTransMuLeft x y
  have hG : ∀ s' ∈ Set.Ioo s₁ s₂, P r s * Q r s' - P r s' * Q r s = 0 := by
    intro s' hs'
    let F : ℝ → ℝ := fun r' ↦
      transLambda r s * transLambda r' s' * transMu r s' * transMu r' s -
        transLambda r s' * transLambda r' s * transMu r s * transMu r' s'
    have hF_zero : F =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
      refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioo r₁ r₂, isOpen_Ioo.mem_nhds hr, ?_⟩
      intro r' hr'
      exact transLambda_transMu_crossRatio_eq_zero hα heq hr hr' hs hs'
    have hF_d0 : HasDerivAt F 0 r := (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hF_zero
    have hF_d1 : HasDerivAt F (P r s * Q r s' - P r s' * Q r s) r := by
      have ha : HasDerivAt (fun r' ↦ transLambda r' s' * transMu r' s)
          (dTransLambdaLeft r s' * transMu r s + transLambda r s' * dTransMuLeft r s) r :=
        (hasDerivAt_transLambda_left r s').mul (hasDerivAt_transMu_left r s)
      have hb : HasDerivAt (fun r' ↦ transLambda r' s * transMu r' s')
          (dTransLambdaLeft r s * transMu r s' + transLambda r s * dTransMuLeft r s') r :=
        (hasDerivAt_transLambda_left r s).mul (hasDerivAt_transMu_left r s')
      have hF_eq : F = fun r' ↦
          (transLambda r s * transMu r s') * (transLambda r' s' * transMu r' s) -
            (transLambda r s' * transMu r s) * (transLambda r' s * transMu r' s') := by
        ext r'; dsimp only [F]; ring
      rw [hF_eq]
      refine ((ha.const_mul (transLambda r s * transMu r s')).sub
        (hb.const_mul (transLambda r s' * transMu r s))).congr_deriv ?_
      dsimp only [P, Q]
      ring
    exact hF_d1.unique hF_d0
  let G : ℝ → ℝ := fun s' ↦ P r s * Q r s' - P r s' * Q r s
  have hG_zero : G =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioo s₁ s₂, isOpen_Ioo.mem_nhds hs, ?_⟩
    intro s' hs'
    exact hG s' hs'
  have hG_d0 : HasDerivAt G 0 s := (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hG_zero
  have hP_d : HasDerivAt (fun y ↦ P r y)
      (dTransMuLeft s r * transMu r s + transLambda r s * dTransLambdaLeft s r) s :=
    (hasDerivAt_transLambda_right r s).mul (hasDerivAt_transMu_right r s)
  have hQ_d : HasDerivAt (fun y ↦ Q r y)
      (((2 * r + 4 * s + 2) * transMu r s + dTransLambdaLeft r s * dTransLambdaLeft s r) -
        (dTransMuLeft s r * dTransMuLeft r s + transLambda r s * (4 * r + 2 * s + 2))) s := by
    have h1 := (hasDerivAt_dTransLambdaLeft_right r s).mul (hasDerivAt_transMu_right r s)
    have h2 := (hasDerivAt_transLambda_right r s).mul (hasDerivAt_dTransMuLeft_right r s)
    exact h1.sub h2
  have hG_d1 : HasDerivAt G (transSepPoly r s) s := by
    refine ((hQ_d.const_mul (P r s)).sub (hP_d.mul_const (Q r s))).congr_deriv ?_
    dsimp only [P, Q, dTransLambdaLeft, dTransMuLeft]
    rw [transSepPoly_apply, transLambda_apply, transMu_apply]
    ring
  exact hG_d1.unique hG_d0

/-- The separability polynomial `transSepPoly` cannot vanish identically on any nonempty open
rectangle in the first quadrant (`0 ≤ r₁ < r₂`, `0 ≤ s₁ < s₂`). -/
theorem not_forall_transSepPoly_eq_zero {r₁ r₂ s₁ s₂ : ℝ} (hr0 : 0 ≤ r₁) (hr : r₁ < r₂)
    (hs0 : 0 ≤ s₁) (hs : s₁ < s₂) :
    ¬ ∀ r ∈ Set.Ioo r₁ r₂, ∀ s ∈ Set.Ioo s₁ s₂, transSepPoly r s = 0 := by
  intro hall
  let r₀ := (r₁ + r₂) / 2
  let s₀ := (s₁ + s₂) / 2
  let δ := min ((r₂ - r₁) / 4) ((s₂ - s₁) / 4)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_r : δ ≤ (r₂ - r₁) / 4 := min_le_left _ _
  have hδ_s : δ ≤ (s₂ - s₁) / 4 := min_le_right _ _
  let p₀ := r₀ + s₀
  let q₀ := r₀ - s₀
  have hp₀_ge : 4 * δ ≤ p₀ := by dsimp only [p₀, r₀, s₀]; linarith
  have hquad : ∃ p ∈ Set.Ioo (p₀ - δ) (p₀ + δ), 0 < p ∧ p ^ 2 - 4 * p - 8 ≠ 0 := by
    let p₁ := p₀ - δ / 2
    let p₂ := p₀
    let p₃ := p₀ + δ / 2
    by_cases h1 : p₁ ^ 2 - 4 * p₁ - 8 ≠ 0
    · exact ⟨p₁, ⟨by dsimp [p₁]; linarith, by dsimp [p₁]; linarith⟩,
        by dsimp [p₁]; linarith, h1⟩
    · by_cases h2 : p₂ ^ 2 - 4 * p₂ - 8 ≠ 0
      · exact ⟨p₂, ⟨by dsimp [p₂]; linarith, by dsimp [p₂]; linarith⟩,
          by dsimp [p₂]; linarith, h2⟩
      · by_cases h3 : p₃ ^ 2 - 4 * p₃ - 8 ≠ 0
        · exact ⟨p₃, ⟨by dsimp [p₃]; linarith, by dsimp [p₃]; linarith⟩,
            by dsimp [p₃]; linarith, h3⟩
        · push Not at h1 h2 h3
          exfalso
          have h12 : (p₂ - p₁) * (p₂ + p₁ - 4) = 0 := by nlinarith
          have h23 : (p₃ - p₂) * (p₃ + p₂ - 4) = 0 := by nlinarith
          have hp12 : p₂ - p₁ ≠ 0 := by dsimp [p₁, p₂]; linarith
          have hp23 : p₃ - p₂ ≠ 0 := by dsimp [p₂, p₃]; linarith
          have ha : p₂ + p₁ - 4 = 0 := (mul_eq_zero.mp h12).resolve_left hp12
          have hb : p₃ + p₂ - 4 = 0 := (mul_eq_zero.mp h23).resolve_left hp23
          have : p₃ = p₁ := by linarith
          dsimp [p₁, p₃] at this
          linarith
  obtain ⟨p, hp_mem, hp_pos, hp_quad⟩ := hquad
  have hq_pair : ∃ q₁ q₂,
      q₁ ∈ Set.Ioo (q₀ - δ) (q₀ + δ) ∧ q₂ ∈ Set.Ioo (q₀ - δ) (q₀ + δ) ∧
      q₁ ≠ 0 ∧ q₂ ≠ 0 ∧ q₁ ^ 2 ≠ q₂ ^ 2 := by
    rcases le_or_gt 0 q₀ with hq0 | hq0
    · refine ⟨q₀ + δ / 3, q₀ + 2 * δ / 3,
        ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
        by linarith, by linarith, ?_⟩
      intro heq
      nlinarith
    · refine ⟨q₀ - δ / 3, q₀ - 2 * δ / 3,
        ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
        by linarith, by linarith, ?_⟩
      intro heq
      nlinarith
  obtain ⟨q₁, q₂, hq₁_mem, hq₂_mem, hq₁_ne, hq₂_ne, hq_sq_ne⟩ := hq_pair
  have hmem : ∀ q ∈ Set.Ioo (q₀ - δ) (q₀ + δ),
      (p + q) / 2 ∈ Set.Ioo r₁ r₂ ∧ (p - q) / 2 ∈ Set.Ioo s₁ s₂ := by
    intro q hq
    have hp1 := hp_mem.1
    have hp2 := hp_mem.2
    have hq1 := hq.1
    have hq2 := hq.2
    dsimp only [p₀, q₀, r₀, s₀] at hp1 hp2 hq1 hq2
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hsep : ∀ q ∈ Set.Ioo (q₀ - δ) (q₀ + δ), q ≠ 0 →
      -3 * (p ^ 2 - 4 * p - 8) * (p ^ 2 + 4 * p + 8) * q ^ 2 +
        (p ^ 2 + 2 * p + 4) * (9 * p ^ 4 + 22 * p ^ 3 - 48 * p - 32) = 0 := by
    intro q hq hqne
    obtain ⟨hr_mem, hs_mem⟩ := hmem q hq
    have hz := hall ((p + q) / 2) hr_mem ((p - q) / 2) hs_mem
    rw [transSepPoly_apply] at hz
    have hsum : (p + q) / 2 + (p - q) / 2 = p := by ring
    have hdiff : (p + q) / 2 - (p - q) / 2 = q := by ring
    rw [hsum, hdiff] at hz
    have hpref : 3 * p * q ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hp_pos.ne') hqne
    exact (mul_eq_zero.mp hz).resolve_left hpref
  have heq₁ := hsep q₁ hq₁_mem hq₁_ne
  have heq₂ := hsep q₂ hq₂_mem hq₂_ne
  have hsub : -3 * (p ^ 2 - 4 * p - 8) * (p ^ 2 + 4 * p + 8) * (q₁ ^ 2 - q₂ ^ 2) = 0 := by
    linarith
  have hpos2 : p ^ 2 + 4 * p + 8 ≠ 0 := by nlinarith
  have hcoeff : -3 * (p ^ 2 - 4 * p - 8) * (p ^ 2 + 4 * p + 8) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hp_quad) hpos2
  exact hq_sq_ne (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hcoeff))

/-- **Pure Algebraic Non-Separability Lemma.** There exist no functions `α` (nowhere zero on
`Ioo r₁ r₂`) and `β` satisfying `transLambda r s * α r + transMu r s * β s = 0` on
`Ioo r₁ r₂ × Ioo s₁ s₂` whenever `0 ≤ r₁ < r₂` and `0 ≤ s₁ < s₂`. -/
theorem not_separable_transLambda_transMu {r₁ r₂ s₁ s₂ : ℝ} (hr0 : 0 ≤ r₁) (hr : r₁ < r₂)
    (hs0 : 0 ≤ s₁) (hs : s₁ < s₂) {α β : ℝ → ℝ} (hα : ∀ r ∈ Set.Ioo r₁ r₂, α r ≠ 0) :
    ¬ ∀ r ∈ Set.Ioo r₁ r₂, ∀ s ∈ Set.Ioo s₁ s₂,
      transLambda r s * α r + transMu r s * β s = 0 := by
  intro heq
  exact not_forall_transSepPoly_eq_zero hr0 hr hs0 hs
    fun r hr' s hs' ↦ transSepPoly_eq_zero_of_separable hα heq hr' hs'

private lemma exists_sq_deriv_interval_of_deriv2_ne_zero {a b : ℝ} {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 2 h (Set.Ioo a b)) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a b)
    (h0 : deriv (deriv h) x₀ ≠ 0) :
    ∃ (u v r₁ r₂ : ℝ), a ≤ u ∧ u < v ∧ v ≤ b ∧ 0 ≤ r₁ ∧ r₁ < r₂ ∧
      (∀ x ∈ Set.Ioo u v, deriv (deriv h) x ≠ 0) ∧
      (∀ r ∈ Set.Ioo r₁ r₂, ∃ x ∈ Set.Ioo u v, deriv h x ^ 2 = r) := by
  have hh1 : ContDiffOn ℝ 1 (deriv h) (Set.Ioo a b) :=
    hh.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hh2_cont : ContinuousOn (deriv (deriv h)) (Set.Ioo a b) :=
    (hh1.deriv_of_isOpen isOpen_Ioo (m := 0) (by norm_num)).continuousOn
  have hh1_cont : ContinuousOn (deriv h) (Set.Ioo a b) := hh1.continuousOn
  have hh2_at : ContinuousAt (deriv (deriv h)) x₀ :=
    hh2_cont.continuousAt (isOpen_Ioo.mem_nhds hx₀)
  have hsub_sign : ∃ ε > 0, Set.Ioo (x₀ - ε) (x₀ + ε) ⊆ Set.Ioo a b ∧
      ((∀ x ∈ Set.Ioo (x₀ - ε) (x₀ + ε), 0 < deriv (deriv h) x) ∨
       (∀ x ∈ Set.Ioo (x₀ - ε) (x₀ + ε), deriv (deriv h) x < 0)) := by
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · have hmem : {x | deriv (deriv h) x < 0} ∩ Set.Ioo a b ∈ 𝓝 x₀ :=
        Filter.inter_mem (hh2_at.eventually (gt_mem_nhds hneg)) (isOpen_Ioo.mem_nhds hx₀)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
      refine ⟨ε, hε, ?_, Or.inr ?_⟩
      · intro x hx
        have : x ∈ Metric.ball x₀ ε := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        exact (hball this).2
      · intro x hx
        have : x ∈ Metric.ball x₀ ε := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        exact (hball this).1
    · have hmem : {x | 0 < deriv (deriv h) x} ∩ Set.Ioo a b ∈ 𝓝 x₀ :=
        Filter.inter_mem (hh2_at.eventually (lt_mem_nhds hpos)) (isOpen_Ioo.mem_nhds hx₀)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
      refine ⟨ε, hε, ?_, Or.inl ?_⟩
      · intro x hx
        have : x ∈ Metric.ball x₀ ε := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        exact (hball this).2
      · intro x hx
        have : x ∈ Metric.ball x₀ ε := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        exact (hball this).1
  obtain ⟨ε, hε, hball_sub, hsign⟩ := hsub_sign
  have hbounds : a ≤ x₀ - ε ∧ x₀ + ε ≤ b := by
    have h1 : ∀ t ∈ Set.Ioo (x₀ - ε) (x₀ + ε), a < t ∧ t < b := fun t ht ↦ hball_sub ht
    constructor
    · by_contra hlt
      push Not at hlt
      have hm : min a (x₀ + ε) > x₀ - ε := lt_min hlt (by linarith)
      let t := ((x₀ - ε) + min a (x₀ + ε)) / 2
      have ht : t ∈ Set.Ioo (x₀ - ε) (x₀ + ε) :=
        ⟨by dsimp [t]; linarith, by dsimp [t]; linarith [min_le_right a (x₀ + ε)]⟩
      have hta := (h1 t ht).1
      have : t < a := by dsimp [t]; linarith [min_le_left a (x₀ + ε)]
      linarith
    · by_contra hlt
      push Not at hlt
      have hm : max b (x₀ - ε) < x₀ + ε := max_lt hlt (by linarith)
      let t := (max b (x₀ - ε) + (x₀ + ε)) / 2
      have ht : t ∈ Set.Ioo (x₀ - ε) (x₀ + ε) :=
        ⟨by dsimp [t]; linarith [le_max_right b (x₀ - ε)], by dsimp [t]; linarith⟩
      have htb := (h1 t ht).2
      have : b < t := by dsimp [t]; linarith [le_max_left b (x₀ - ε)]
      linarith
  have hmono_or_anti :
      StrictMonoOn (deriv h) (Set.Ioo (x₀ - ε) (x₀ + ε)) ∨
        StrictAntiOn (deriv h) (Set.Ioo (x₀ - ε) (x₀ + ε)) := by
    have hdiff_on : ∀ x ∈ Set.Ioo (x₀ - ε) (x₀ + ε), DifferentiableAt ℝ (deriv h) x :=
      fun x hx ↦ (hh1.contDiffAt (isOpen_Ioo.mem_nhds (hball_sub hx))).differentiableAt (by simp)
    rcases hsign with hpos | hneg
    · left
      exact strictMonoOn_of_deriv_pos (convex_Ioo _ _)
        (hh1_cont.mono hball_sub) (fun x hx ↦ hpos x (by simpa [interior_Ioo] using hx))
    · right
      exact strictAntiOn_of_deriv_neg (convex_Ioo _ _)
        (hh1_cont.mono hball_sub) (fun x hx ↦ hneg x (by simpa [interior_Ioo] using hx))
  have hsub_uv : ∃ u v, a ≤ u ∧ u < v ∧ v ≤ b ∧ Set.Ioo u v ⊆ Set.Ioo (x₀ - ε) (x₀ + ε) ∧
      ((∀ x ∈ Set.Ioo u v, 0 < deriv h x) ∨ (∀ x ∈ Set.Ioo u v, deriv h x < 0)) := by
    have hx₀_ball : x₀ ∈ Set.Ioo (x₀ - ε) (x₀ + ε) := ⟨by linarith, by linarith⟩
    rcases hmono_or_anti with hmono | hanti
    · rcases le_or_gt 0 (deriv h x₀) with hd0 | hd0
      · refine ⟨x₀, x₀ + ε, by linarith, by linarith, hbounds.2,
          fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩, Or.inl ?_⟩
        intro x hx
        have := hmono hx₀_ball ⟨by linarith [hx.1], hx.2⟩ hx.1
        linarith
      · refine ⟨x₀ - ε, x₀, hbounds.1, by linarith, by linarith,
          fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩, Or.inr ?_⟩
        intro x hx
        have := hmono ⟨hx.1, by linarith [hx.2]⟩ hx₀_ball hx.2
        linarith
    · rcases le_or_gt 0 (deriv h x₀) with hd0 | hd0
      · refine ⟨x₀ - ε, x₀, hbounds.1, by linarith, by linarith,
          fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩, Or.inl ?_⟩
        intro x hx
        have := hanti ⟨hx.1, by linarith [hx.2]⟩ hx₀_ball hx.2
        linarith
      · refine ⟨x₀, x₀ + ε, by linarith, by linarith, hbounds.2,
          fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩, Or.inr ?_⟩
        intro x hx
        have := hanti hx₀_ball ⟨by linarith [hx.1], hx.2⟩ hx.1
        linarith
  obtain ⟨u, v, hau, huv, hvb, huv_sub, hderiv_sign⟩ := hsub_uv
  let p := (2 * u + v) / 3
  let q := (u + 2 * v) / 3
  have hpq : p < q := by dsimp [p, q]; linarith
  have hp_mem : p ∈ Set.Ioo u v := ⟨by dsimp [p]; linarith, by dsimp [p]; linarith⟩
  have hq_mem : q ∈ Set.Ioo u v := ⟨by dsimp [q]; linarith, by dsimp [q]; linarith⟩
  have hsq_ne : deriv h p ^ 2 ≠ deriv h q ^ 2 := by
    have hp_b := huv_sub hp_mem
    have hq_b := huv_sub hq_mem
    rcases hmono_or_anti with hmono | hanti
    · have hlt := hmono hp_b hq_b hpq
      rcases hderiv_sign with hpos | hneg
      · have hp0 := hpos p hp_mem
        have hq0 := hpos q hq_mem
        nlinarith
      · have hp0 := hneg p hp_mem
        have hq0 := hneg q hq_mem
        nlinarith
    · have hlt := hanti hp_b hq_b hpq
      rcases hderiv_sign with hpos | hneg
      · have hp0 := hpos p hp_mem
        have hq0 := hpos q hq_mem
        nlinarith
      · have hp0 := hneg p hp_mem
        have hq0 := hneg q hq_mem
        nlinarith
  let r₁ := min (deriv h p ^ 2) (deriv h q ^ 2)
  let r₂ := max (deriv h p ^ 2) (deriv h q ^ 2)
  have hr₁_nonneg : 0 ≤ r₁ := le_min (sq_nonneg _) (sq_nonneg _)
  have hr₁₂ : r₁ < r₂ := by
    rcases lt_or_gt_of_ne hsq_ne with hlt | hlt
    · simp only [r₁, r₂, min_eq_left hlt.le, max_eq_right hlt.le]; exact hlt
    · simp only [r₁, r₂, min_eq_right hlt.le, max_eq_left hlt.le]; exact hlt
  have hIcc_sub : Set.Icc p q ⊆ Set.Ioo u v :=
    fun x hx ↦ ⟨by linarith [hp_mem.1, hx.1], by linarith [hq_mem.2, hx.2]⟩
  have hsq_cont : ContinuousOn (fun x ↦ deriv h x ^ 2) (Set.Icc p q) :=
    (hh1_cont.mono (hIcc_sub.trans (huv_sub.trans hball_sub))).pow 2
  refine ⟨u, v, r₁, r₂, hau, huv, hvb, hr₁_nonneg, hr₁₂, ?_, ?_⟩
  · intro x hx
    rcases hsign with hpos | hneg
    · exact (hpos x (huv_sub hx)).ne'
    · exact (hneg x (huv_sub hx)).ne
  · intro r hr
    rcases lt_or_gt_of_ne hsq_ne with hlt | hlt
    · have hr' : r ∈ Set.Ioo (deriv h p ^ 2) (deriv h q ^ 2) := by
        simpa only [r₁, r₂, min_eq_left hlt.le, max_eq_right hlt.le] using hr
      obtain ⟨x, hx, hxr⟩ := intermediate_value_Ioo hpq.le hsq_cont hr'
      exact ⟨x, hIcc_sub ⟨hx.1.le, hx.2.le⟩, hxr⟩
    · have hr' : r ∈ Set.Ioo (deriv h q ^ 2) (deriv h p ^ 2) := by
        simpa only [r₁, r₂, min_eq_right hlt.le, max_eq_left hlt.le] using hr
      obtain ⟨x, hx, hxr⟩ := intermediate_value_Ioo' hpq.le hsq_cont hr'
      exact ⟨x, hIcc_sub ⟨hx.1.le, hx.2.le⟩, hxr⟩

/-- One-variable root lemma for `transMu`: for any `r₀ ≥ 0`, if `g` is `C²` on `Ioo a₂ b₂` and
`transMu r₀ (g'(y)²) * g''(y) = 0` throughout `Ioo a₂ b₂`, then `g''(y) = 0` everywhere on
`Ioo a₂ b₂`. -/
theorem deriv_deriv_eq_zero_of_transMu_mul_eq_zero {r₀ a₂ b₂ : ℝ} (hr₀ : 0 ≤ r₀)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Set.Ioo a₂ b₂))
    (heq : ∀ y ∈ Set.Ioo a₂ b₂, transMu r₀ (deriv g y ^ 2) * deriv (deriv g) y = 0) :
    ∀ y ∈ Set.Ioo a₂ b₂, deriv (deriv g) y = 0 := by
  intro y₀ hy₀
  by_contra hne
  obtain ⟨u, v, s₁, s₂, hau, huv, hvb, hs₁0, hs₁₂, hne_uv, hsurj⟩ :=
    exists_sq_deriv_interval_of_deriv2_ne_zero hg hy₀ hne
  have hroot : ∀ s ∈ Set.Ioo s₁ s₂, transMu r₀ s = 0 := by
    intro s hs
    obtain ⟨y, hy, hsy⟩ := hsurj s hs
    have hy_ab : y ∈ Set.Ioo a₂ b₂ := ⟨lt_of_le_of_lt hau hy.1, lt_of_lt_of_le hy.2 hvb⟩
    have h0 := heq y hy_ab
    rw [hsy] at h0
    exact (mul_eq_zero.mp h0).resolve_right (hne_uv y hy)
  let t₁ := (3 * s₁ + s₂) / 4
  let t₂ := (s₁ + s₂) / 2
  let t₃ := (s₁ + 3 * s₂) / 4
  have ht₁ : transMu r₀ t₁ = 0 := hroot t₁ ⟨by dsimp [t₁]; linarith, by dsimp [t₁]; linarith⟩
  have ht₂ : transMu r₀ t₂ = 0 := hroot t₂ ⟨by dsimp [t₂]; linarith, by dsimp [t₂]; linarith⟩
  have ht₃ : transMu r₀ t₃ = 0 := hroot t₃ ⟨by dsimp [t₃]; linarith, by dsimp [t₃]; linarith⟩
  rw [transMu_apply] at ht₁ ht₂ ht₃
  have h12 : (t₂ - t₁) * ((r₀ + 3) * (t₁ + t₂) + (2 * r₀ ^ 2 + 2 * r₀ + 6)) = 0 := by nlinarith
  have h23 : (t₃ - t₂) * ((r₀ + 3) * (t₂ + t₃) + (2 * r₀ ^ 2 + 2 * r₀ + 6)) = 0 := by nlinarith
  have hd12 : t₂ - t₁ ≠ 0 := by dsimp [t₁, t₂]; linarith
  have hd23 : t₃ - t₂ ≠ 0 := by dsimp [t₂, t₃]; linarith
  have ha := (mul_eq_zero.mp h12).resolve_left hd12
  have hb := (mul_eq_zero.mp h23).resolve_left hd23
  have hdiff : (r₀ + 3) * (t₃ - t₁) = 0 := by linarith
  have : 0 < (r₀ + 3) * (t₃ - t₁) := mul_pos (by linarith) (by dsimp [t₁, t₃]; linarith)
  linarith

end NonSeparability

/-! ### 4. Theorem 1.3: Classification of Minimal Translation Surfaces -/

section Theorem13

/-- **Theorem 1.3 (Rectangular Form).** If `f` on `Ioo a₁ b₁` and `g` on `Ioo a₂ b₂` are `C²` and
satisfy the Kropina minimal translation surface PDE on the rectangle `Ioo a₁ b₁ × Ioo a₂ b₂`, then
both `f''` and `g''` vanish identically on their respective intervals. -/
theorem theorem_1_3_translation_rect {a₁ b₁ a₂ b₂ : ℝ} (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Ioo a₁ b₁))
    (hg : ContDiffOn ℝ 2 g (Set.Ioo a₂ b₂))
    (hpde : ∀ x₁ ∈ Set.Ioo a₁ b₁, ∀ x₂ ∈ Set.Ioo a₂ b₂,
      transLambda (deriv f x₁ ^ 2) (deriv g x₂ ^ 2) * deriv (deriv f) x₁ +
        transMu (deriv f x₁ ^ 2) (deriv g x₂ ^ 2) * deriv (deriv g) x₂ = 0) :
    (∀ x₁ ∈ Set.Ioo a₁ b₁, deriv (deriv f) x₁ = 0) ∧
      (∀ x₂ ∈ Set.Ioo a₂ b₂, deriv (deriv g) x₂ = 0) := by
  by_cases hf0 : ∀ x₁ ∈ Set.Ioo a₁ b₁, deriv (deriv f) x₁ = 0
  · refine ⟨hf0, ?_⟩
    let x₁₀ := (a₁ + b₁) / 2
    have hx₁₀ : x₁₀ ∈ Set.Ioo a₁ b₁ := ⟨by dsimp [x₁₀]; linarith, by dsimp [x₁₀]; linarith⟩
    refine deriv_deriv_eq_zero_of_transMu_mul_eq_zero (sq_nonneg (deriv f x₁₀)) hg ?_
    intro x₂ hx₂
    have h := hpde x₁₀ hx₁₀ x₂ hx₂
    rw [hf0 x₁₀ hx₁₀, mul_zero, zero_add] at h
    exact h
  · by_cases hg0 : ∀ x₂ ∈ Set.Ioo a₂ b₂, deriv (deriv g) x₂ = 0
    · refine ⟨?_, hg0⟩
      let x₂₀ := (a₂ + b₂) / 2
      have hx₂₀ : x₂₀ ∈ Set.Ioo a₂ b₂ := ⟨by dsimp [x₂₀]; linarith, by dsimp [x₂₀]; linarith⟩
      refine deriv_deriv_eq_zero_of_transMu_mul_eq_zero (sq_nonneg (deriv g x₂₀)) hf ?_
      intro x₁ hx₁
      have h := hpde x₁ hx₁ x₂₀ hx₂₀
      rw [hg0 x₂₀ hx₂₀, mul_zero, add_zero, ← transMu_eq_transLambda_swap] at h
      exact h
    · exfalso
      push Not at hf0 hg0
      obtain ⟨x₁₀, hx₁₀, hfne⟩ := hf0
      obtain ⟨x₂₀, hx₂₀, hgne⟩ := hg0
      obtain ⟨u₁, v₁, r₁, r₂, ha₁u, huv₁, hv₁b, hr₁0, hr₁₂, hne₁, hsurj₁⟩ :=
        exists_sq_deriv_interval_of_deriv2_ne_zero hf hx₁₀ hfne
      obtain ⟨u₂, v₂, s₁, s₂, ha₂u, huv₂, hv₂b, hs₁0, hs₁₂, hne₂, hsurj₂⟩ :=
        exists_sq_deriv_interval_of_deriv2_ne_zero hg hx₂₀ hgne
      classical
      let xf : ℝ → ℝ := fun r ↦
        if h : r ∈ Set.Ioo r₁ r₂ then Classical.choose (hsurj₁ r h) else 0
      let yg : ℝ → ℝ := fun s ↦
        if h : s ∈ Set.Ioo s₁ s₂ then Classical.choose (hsurj₂ s h) else 0
      let α : ℝ → ℝ := fun r ↦ deriv (deriv f) (xf r)
      let β : ℝ → ℝ := fun s ↦ deriv (deriv g) (yg s)
      have hα : ∀ r ∈ Set.Ioo r₁ r₂, α r ≠ 0 := by
        intro r hr
        have hspec := Classical.choose_spec (hsurj₁ r hr)
        have hxf : xf r = Classical.choose (hsurj₁ r hr) := by
          dsimp only [xf]; split_ifs; rfl
        dsimp only [α]
        rw [hxf]
        exact hne₁ _ hspec.1
      refine not_separable_transLambda_transMu hr₁0 hr₁₂ hs₁0 hs₁₂ (β := β) hα ?_
      intro r hr s hs
      have hspec₁ := Classical.choose_spec (hsurj₁ r hr)
      have hspec₂ := Classical.choose_spec (hsurj₂ s hs)
      have hxf : xf r = Classical.choose (hsurj₁ r hr) := by
        dsimp only [xf]; split_ifs; rfl
      have hyg : yg s = Classical.choose (hsurj₂ s hs) := by
        dsimp only [yg]; split_ifs; rfl
      have hx_mem : xf r ∈ Set.Ioo a₁ b₁ := by
        rw [hxf]
        exact ⟨lt_of_le_of_lt ha₁u hspec₁.1.1, lt_of_lt_of_le hspec₁.1.2 hv₁b⟩
      have hy_mem : yg s ∈ Set.Ioo a₂ b₂ := by
        rw [hyg]
        exact ⟨lt_of_le_of_lt ha₂u hspec₂.1.1, lt_of_lt_of_le hspec₂.1.2 hv₂b⟩
      have hsq₁ : deriv f (xf r) ^ 2 = r := by rw [hxf]; exact hspec₁.2
      have hsq₂ : deriv g (yg s) ^ 2 = s := by rw [hyg]; exact hspec₂.2
      have h := hpde (xf r) hx_mem (yg s) hy_mem
      rw [hsq₁, hsq₂] at h
      exact h

private lemma eq_const_on_open_preconnected {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set (EuclideanSpace ℝ (Fin 2))} (hU_open : IsOpen U)
    (hU_conn : IsPreconnected U) {F : EuclideanSpace ℝ (Fin 2) → E}
    (hF_diff : ∀ x ∈ U, DifferentiableAt ℝ F x) (hF_zero : ∀ x ∈ U, fderiv ℝ F x = 0)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ U) :
    ∀ x ∈ U, F x = F x₀ := by
  have hloc : ∀ x ∈ U, ∃ ε > 0, Metric.ball x ε ⊆ U ∧ ∀ y ∈ Metric.ball x ε, F y = F x := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open x hx
    refine ⟨ε, hε, hball, fun y hy ↦ ?_⟩
    have hconst := (convex_ball x ε).is_const_of_fderivWithin_eq_zero
      (fun z hz ↦ (hF_diff z (hball hz)).differentiableWithinAt)
      (fun z hz ↦ by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hz]
        exact hF_zero z (hball hz))
      hy (Metric.mem_ball_self hε)
    exact hconst
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ U | F x = F x₀}
  let T : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ U | F x ≠ F x₀}
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro x hx
    obtain ⟨ε, hε, hball, hconst⟩ := hloc x hx.1
    exact ⟨ε, hε, fun y hy ↦ ⟨hball hy, (hconst y hy).trans hx.2⟩⟩
  have hT_open : IsOpen T := by
    rw [Metric.isOpen_iff]
    intro x hx
    obtain ⟨ε, hε, hball, hconst⟩ := hloc x hx.1
    exact ⟨ε, hε, fun y hy ↦ ⟨hball hy, fun hyeq ↦ hx.2 ((hconst y hy).symm.trans hyeq)⟩⟩
  have hcov : U ⊆ S ∪ T := fun x hx ↦ by
    by_cases h : F x = F x₀
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  have hS_ne : (U ∩ S).Nonempty := ⟨x₀, hx₀, hx₀, rfl⟩
  intro x hx
  by_contra hne
  have hT_ne : (U ∩ T).Nonempty := ⟨x, hx, hx, hne⟩
  obtain ⟨z, _, hzS, hzT⟩ := hU_conn S T hS_open hT_open hcov hS_ne hT_ne
  exact hzT.2 hzS.2

/-- **Theorem 1.3 (Local Form, ``).** Every `C²` Shen-minimal translation surface
`φ(x¹, x²) = (x¹, x², f(x¹) + g(x²))` on an open preconnected domain `U ⊆ ℝ²` in
three-dimensional Kropina Minkowski space (`b ≠ 0`) is affine on `U` (lies in a plane). -/
theorem theorem_1_3_translation_local {b : ℝ} (hb : b ≠ 0)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    {f g : ℝ → ℝ} (hf : ∀ x ∈ U, ContDiffAt ℝ 2 f (x 0))
    (hg : ∀ x ∈ U, ContDiffAt ℝ 2 g (x 1))
    (hmin : ∀ x ∈ U, ∇ (translationGraphFun f g) x ≠ 0 →
      IsShenMinimalImmersionAt (minkowskiKropina3 b)
        (graphImmersion (translationGraphFun f g)) x) :
    IsAffineGraphFunOn U (translationGraphFun f g) := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact isAffineGraphFunOn_iff.mpr ⟨0, 0, fun _ hx ↦ hx.elim⟩
  have hpde_all : ∀ x ∈ U,
      transLambda (deriv f (x 0) ^ 2) (deriv g (x 1) ^ 2) * deriv (deriv f) (x 0) +
        transMu (deriv f (x 0) ^ 2) (deriv g (x 1) ^ 2) * deriv (deriv g) (x 1) = 0 := by
    intro x hx
    by_cases hgrad : ∇ (translationGraphFun f g) x = 0
    · have hfd : DifferentiableAt ℝ f (x 0) := (hf x hx).differentiableAt (by simp)
      have hgd : DifferentiableAt ℝ g (x 1) := (hg x hx).differentiableAt (by simp)
      have hgx := TauCeti.gradient_translationGraphFun hfd hgd
      rw [hgrad] at hgx
      have hf0 : deriv f (x 0) = 0 := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hgx
        simpa using this.symm
      have hg0 : deriv g (x 1) = 0 := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hgx
        simpa using this.symm
      simp [hf0, hg0]
    · exact (translationGraphFun_minimal_iff hb (hf x hx) (hg x hx) hgrad).mp (hmin x hx hgrad)
  have hderiv2_zero : ∀ x ∈ U, deriv (deriv f) (x 0) = 0 ∧ deriv (deriv g) (x 1) = 0 := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open x hx
    let δ := ε / 2
    have hδ : 0 < δ := by positivity
    have hrect_sub : ∀ t₁ ∈ Set.Ioo (x 0 - δ) (x 0 + δ), ∀ t₂ ∈ Set.Ioo (x 1 - δ) (x 1 + δ),
        (WithLp.toLp 2 ![t₁, t₂] : EuclideanSpace ℝ (Fin 2)) ∈ U := by
      intro t₁ ht₁ t₂ ht₂
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq : ‖(WithLp.toLp 2 ![t₁, t₂] : EuclideanSpace ℝ (Fin 2)) - x‖ ^ 2 < ε ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        have h1 : (t₁ - x 0) ^ 2 < δ ^ 2 := by nlinarith [ht₁.1, ht₁.2]
        have h2 : (t₂ - x 1) ^ 2 < δ ^ 2 := by nlinarith [ht₂.1, ht₂.2]
        dsimp only [δ] at h1 h2 ⊢
        nlinarith
      nlinarith [norm_nonneg ((WithLp.toLp 2 ![t₁, t₂] : EuclideanSpace ℝ (Fin 2)) - x)]
    have hf_on : ContDiffOn ℝ 2 f (Set.Ioo (x 0 - δ) (x 0 + δ)) := by
      intro t₁ ht₁
      have hmem := hrect_sub t₁ ht₁ (x 1) ⟨by linarith, by linarith⟩
      exact (hf _ hmem).contDiffWithinAt
    have hg_on : ContDiffOn ℝ 2 g (Set.Ioo (x 1 - δ) (x 1 + δ)) := by
      intro t₂ ht₂
      have hmem := hrect_sub (x 0) ⟨by linarith, by linarith⟩ t₂ ht₂
      exact (hg _ hmem).contDiffWithinAt
    have hrect := theorem_1_3_translation_rect (by linarith : x 0 - δ < x 0 + δ)
      (by linarith : x 1 - δ < x 1 + δ) hf_on hg_on (fun t₁ ht₁ t₂ ht₂ ↦ by
        simpa using hpde_all (WithLp.toLp 2 ![t₁, t₂]) (hrect_sub t₁ ht₁ t₂ ht₂))
    exact ⟨hrect.1 (x 0) ⟨by linarith, by linarith⟩, hrect.2 (x 1) ⟨by linarith, by linarith⟩⟩
  let u := translationGraphFun f g
  have hu_cd : ∀ x ∈ U, ContDiffAt ℝ 2 u x := fun x hx ↦ (hf x hx).translationGraphFun (hg x hx)
  have hfd_diff : ∀ x ∈ U, DifferentiableAt ℝ (fderiv ℝ u) x := fun x hx ↦
    ((hu_cd x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hfd2_zero : ∀ x ∈ U, fderiv ℝ (fderiv ℝ u) x = 0 := by
    intro x hx
    ext v w
    rw [TauCeti.fderiv_fderiv_translationGraphFun_apply (hf x hx) (hg x hx) v w,
      (hderiv2_zero x hx).1, (hderiv2_zero x hx).2]
    simp
  have hfd_const : ∀ x ∈ U, fderiv ℝ u x = fderiv ℝ u x₀ :=
    eq_const_on_open_preconnected hU_open hU_conn hfd_diff hfd2_zero hx₀
  let c : EuclideanSpace ℝ (Fin 2) := ∇ u x₀
  have hinner_eq : fderiv ℝ u x₀ = innerSL ℝ c := by
    have hdiff0 : DifferentiableAt ℝ u x₀ := (hu_cd x₀ hx₀).differentiableAt (by simp)
    have hhg : HasFDerivAt u (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) c) x₀ :=
      hasGradientAt_iff_hasFDerivAt.mp hdiff0.hasGradientAt
    ext v
    rw [hhg.fderiv]
    simp [InnerProductSpace.toDual_apply_apply]
  let hfun : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ u x - ⟪c, x⟫
  have hh_diff : ∀ x ∈ U, DifferentiableAt ℝ hfun x := fun x hx ↦
    ((hu_cd x hx).differentiableAt (by simp)).sub (innerSL ℝ c).differentiableAt
  have hh_fderiv : ∀ x ∈ U, fderiv ℝ hfun x = 0 := by
    intro x hx
    have hu_d : HasFDerivAt u (fderiv ℝ u x) x :=
      ((hu_cd x hx).differentiableAt (by simp)).hasFDerivAt
    have hsub : HasFDerivAt hfun (fderiv ℝ u x - innerSL ℝ c) x :=
      hu_d.sub (innerSL ℝ c).hasFDerivAt
    rw [hsub.fderiv, hfd_const x hx, hinner_eq, sub_self]
  have hh_const : ∀ x ∈ U, hfun x = hfun x₀ :=
    eq_const_on_open_preconnected hU_open hU_conn hh_diff hh_fderiv hx₀
  refine isAffineGraphFunOn_iff.mpr ⟨hfun x₀, c, fun x hx ↦ ?_⟩
  have := hh_const x hx
  dsimp only [hfun] at this
  linarith

/-- **Theorem 1.3 (Global Form, ``).** Every entire `C²` Shen-minimal translation
surface `φ(x¹, x²) = (x¹, x², f(x¹) + g(x²))` in three-dimensional Kropina Minkowski space
(`b ≠ 0`) is affine. -/
theorem theorem_1_3_translation_global {b : ℝ} (hb : b ≠ 0) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hmin : ∀ x, ∇ (translationGraphFun f g) x ≠ 0 →
      IsShenMinimalImmersionAt (minkowskiKropina3 b)
        (graphImmersion (translationGraphFun f g)) x) :
    IsAffineGraphFun (translationGraphFun f g) := by
  rw [isAffineGraphFun_iff_on_univ]
  exact theorem_1_3_translation_local hb isOpen_univ isPreconnected_univ
    (fun _ _ ↦ hf.contDiffAt) (fun _ _ ↦ hg.contDiffAt) (fun x _ hgrad ↦ hmin x hgrad)

/-- **Standing-Hypothesis Non-Vacuity Witness for Theorem 1.3.** For `b = 1 > 0`, the translation
surface with `f(t) = t` and `g(t) = 2t` is smooth, non-horizontal everywhere, Shen minimal
everywhere in `minkowskiKropina3 1`, and affine. -/
theorem theorem_1_3_nonvacuous :
    let b : ℝ := 1
    let f : ℝ → ℝ := fun t ↦ t
    let g : ℝ → ℝ := fun t ↦ 2 * t
    0 < b ∧ ContDiff ℝ 2 f ∧ ContDiff ℝ 2 g ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), ∇ (translationGraphFun f g) x ≠ 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        IsShenMinimalImmersionAt (minkowskiKropina3 b)
          (graphImmersion (translationGraphFun f g)) x) ∧
      IsAffineGraphFun (translationGraphFun f g) := by
  let b : ℝ := 1
  let f : ℝ → ℝ := fun t ↦ t
  let g : ℝ → ℝ := fun t ↦ 2 * t
  have hf : ContDiff ℝ 2 f := contDiff_id
  have hg : ContDiff ℝ 2 g := contDiff_const.mul contDiff_id
  have hderiv_f : ∀ t : ℝ, deriv f t = 1 := fun t ↦ by
    simp [f]
  have hderiv_g : ∀ t : ℝ, deriv g t = 2 := fun t ↦ by
    simp [g]
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 2), ∇ (translationGraphFun f g) x ≠ 0 := by
    intro x h0
    have hgx := TauCeti.gradient_translationGraphFun
      (hf.differentiable (by norm_num) (x 0)) (hg.differentiable (by norm_num) (x 1))
    rw [h0] at hgx
    have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hgx
    simp [hderiv_f] at h0'
  have hmin : ∀ x : EuclideanSpace ℝ (Fin 2),
      IsShenMinimalImmersionAt (minkowskiKropina3 b)
        (graphImmersion (translationGraphFun f g)) x := by
    intro x
    rw [translationGraphFun_minimal_iff (by norm_num : b ≠ 0) hf.contDiffAt hg.contDiffAt
      (hgrad x)]
    have hff : deriv (deriv f) (x 0) = 0 := by
      rw [show deriv f = fun _ ↦ (1 : ℝ) from funext hderiv_f, deriv_const]
    have hgg : deriv (deriv g) (x 1) = 0 := by
      rw [show deriv g = fun _ ↦ (2 : ℝ) from funext hderiv_g, deriv_const]
    rw [hff, hgg]
    ring
  refine ⟨by norm_num, hf, hg, hgrad, hmin, ?_⟩
  exact theorem_1_3_translation_global (by norm_num : b ≠ 0) hf hg (fun x _ ↦ hmin x)

end Theorem13

end Papers.arxiv_2102_05834
