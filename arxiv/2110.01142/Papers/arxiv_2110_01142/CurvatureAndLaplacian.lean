module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanwen Luo, Xu Xu, "Combinatorial Calabi
   flows on surfaces with boundary", arXiv:2110.01142, https://arxiv.org/abs/2110.01142, DOI:
   https://doi.org/10.1007/s00526-022-02194-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_01142.IdealTriangulation
public import Papers.arxiv_2110_01142.RightAngledHexagon
public import PaperLib.Analysis.Matrix.FractionalPower

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Generalized Combinatorial Curvature, Discrete Laplacian, and Fractional Laplacian

Generalized combinatorial curvature $K : \mathcal{W}(\tilde{l}) \to \mathbb{R}^B_{>0}$, the
discrete Laplace operator $\Delta = (\partial K_i / \partial w_j)$ and its symmetry and strict
negative definiteness on $\mathcal{W}(\tilde{l})$, uniform boundary-curvature blowup near bounding
hyperplanes $\partial_e \mathcal{W}$, and the $2s$-th order fractional discrete Laplace operator
$\Delta^s = -(-\Delta)^s$.

## Main declarations

- `Papers.arxiv_2110_01142.IdealTriangulation.combCurvature`,
  `Papers.arxiv_2110_01142.IdealTriangulation.scaledCurvatureVec`,
  `Papers.arxiv_2110_01142.IdealTriangulation.scaledCurvature`: generalized combinatorial
  curvature $K$ on discrete metrics and vertex-scaled conformal factors, with strict positivity
  `combCurvature_pos` and `scaledCurvature_pos`.
- `Papers.arxiv_2110_01142.IdealTriangulation.discreteLaplacian`,
  `Papers.arxiv_2110_01142.IdealTriangulation.discreteLaplacianCLM`: discrete Laplace operator
  $\Delta = (\partial K_i / \partial w_j)$, symmetry `discreteLaplacian_isSymm`, strict negative
  definiteness `neg_discreteLaplacian_posDef`, $C^\infty$ smoothness, and exact Fréchet derivative
  `hasFDerivAt_scaledCurvature`.
- `Papers.arxiv_2110_01142.IdealTriangulation.exists_pos_lt_scaledCurvature_of_edgeWeight_lt`:
  uniform curvature blowup $K_i > M$ on the endpoints of a degenerating interior edge.
- `Papers.arxiv_2110_01142.IdealTriangulation.fracLaplacian`,
  `Papers.arxiv_2110_01142.IdealTriangulation.fracLaplacianCLM`: fractional discrete Laplace
  operator $\Delta^s = -(-\Delta)^s$, symmetry, strict negative definiteness, special values at
  $s = 0, 1$, and $C^\infty$ regularity under standard Lean axioms.

## Source correspondence

Read against `main.tex` (`arXiv:2110.01142`):
- Section 1.1 (`main.tex:136`): `combCurvature`, `scaledCurvature`, `combCurvature_pos`,
  `scaledCurvature_pos`.
- Section 1.2 (`main.tex:205, 228`), Theorem `\label{negative definiteness of Laplacian}` part (2):
  `discreteLaplacian`, `discreteLaplacian_isSymm`, `neg_discreteLaplacian_posDef`,
  `hasFDerivAt_scaledCurvature`.
- Section 1.2 (`main.tex:247-256`, equation `(\ref{fractional Laplacian})`): `fracLaplacian`,
  `fracLaplacian_isSymm`, `neg_fracLaplacian_posDef`, `fracLaplacian_zero`, `fracLaplacian_one`,
  `contDiffOn_fracLaplacian_mulVec`.
- Section 2.2, Lemma `\label{proper}` (`main.tex:435-440`):
  `exists_pos_lt_scaledCurvature_of_edgeWeight_lt`.

## Formalization Notes

None in this module.
-/

public section

open DiscreteConformal Finset Matrix Real Set
open scoped Matrix.Norms.Elementwise

namespace Papers.arxiv_2110_01142

open scoped IdealTriangulation

namespace IdealTriangulation

variable (T : IdealTriangulation)

/-! ### 1. Generalized Combinatorial Curvature $K$ -/

/-- Red interior edge lengths $(l(e_0), l(e_1), l(e_2))$ around hexagon face `f`. -/
def hexFaceLengths (l : T.RedEdge → ℝ) (f : T.surface.Face) : Fin 3 → ℝ :=
  fun k ↦ l (T.hexEdge f k)

theorem hexFaceLengths_def (l : T.RedEdge → ℝ) (f : T.surface.Face) :
    T.hexFaceLengths l f = fun k ↦ l (T.hexEdge f k) := by rfl

@[simp, grind =]
theorem hexFaceLengths_apply (l : T.RedEdge → ℝ) (f : T.surface.Face) (k : Fin 3) :
    T.hexFaceLengths l f k = l (T.hexEdge f k) := by rfl

/-- Hyperbolic cosines $(\cosh l(e_0), \cosh l(e_1), \cosh l(e_2))$ around hexagon face `f`. -/
noncomputable def hexFaceCosh (l : T.RedEdge → ℝ) (f : T.surface.Face) : Fin 3 → ℝ :=
  fun k ↦ Real.cosh (l (T.hexEdge f k))

theorem hexFaceCosh_def (l : T.RedEdge → ℝ) (f : T.surface.Face) :
    T.hexFaceCosh l f = fun k ↦ Real.cosh (l (T.hexEdge f k)) := by rfl

@[simp, grind =]
theorem hexFaceCosh_apply (l : T.RedEdge → ℝ) (f : T.surface.Face) (k : Fin 3) :
    T.hexFaceCosh l f k = Real.cosh (l (T.hexEdge f k)) := by rfl

theorem one_lt_hexFaceCosh {l : T.RedEdge → ℝ} (hl : T.IsDiscreteMetric l)
    (f : T.surface.Face) (k : Fin 3) :
    1 < T.hexFaceCosh l f k := by
  have he := (T.isDiscreteMetric_iff l).mp hl (T.hexEdge f k)
  exact Real.one_lt_cosh.mpr he.ne'

/-- Length $\theta_k^f$ of the black boundary arc at corner `k` of hexagon face `f` under metric
`l`. -/
noncomputable def hexFaceCornerArc (l : T.RedEdge → ℝ) (f : T.surface.Face) (k : Fin 3) : ℝ :=
  hexArc (T.hexFaceCosh l f) k

theorem hexFaceCornerArc_def (l : T.RedEdge → ℝ) (f : T.surface.Face) (k : Fin 3) :
    T.hexFaceCornerArc l f k = hexArc (T.hexFaceCosh l f) k := by rfl

theorem hexFaceCornerArc_pos {l : T.RedEdge → ℝ} (hl : T.IsDiscreteMetric l)
    (f : T.surface.Face) (k : Fin 3) :
    0 < T.hexFaceCornerArc l f k :=
  hexArc_pos (T.one_lt_hexFaceCosh hl f) k

theorem hexFaceCornerArc_nonneg {l : T.RedEdge → ℝ} (hl : T.IsDiscreteMetric l)
    (f : T.surface.Face) (k : Fin 3) :
    0 ≤ T.hexFaceCornerArc l f k :=
  (T.hexFaceCornerArc_pos hl f k).le

/-- **Generalized combinatorial curvature** $K_i(l) > 0$ at boundary component `i`, equal to the
total hyperbolic geodesic length of boundary component `i` obtained by summing adjacent hexagon
boundary arcs. -/
noncomputable def combCurvature (l : T.RedEdge → ℝ) (i : T.BoundaryComp) : ℝ :=
  ∑ f : T.surface.Face, ∑ k : Fin 3,
    if T.hexCorner f k = i then T.hexFaceCornerArc l f k else 0

theorem combCurvature_def (l : T.RedEdge → ℝ) (i : T.BoundaryComp) :
    T.combCurvature l i =
      ∑ f : T.surface.Face, ∑ k : Fin 3,
        if T.hexCorner f k = i then T.hexFaceCornerArc l f k else 0 := by rfl

theorem hexFaceCornerArc_le_combCurvature {l : T.RedEdge → ℝ} (hl : T.IsDiscreteMetric l)
    (f : T.surface.Face) (k : Fin 3) :
    T.hexFaceCornerArc l f k ≤ T.combCurvature l (T.hexCorner f k) := by
  rw [combCurvature_def]
  have hsingle : T.hexFaceCornerArc l f k ≤
      ∑ m : Fin 3, if T.hexCorner f m = T.hexCorner f k then T.hexFaceCornerArc l f m else 0 := by
    have hnn : ∀ m ∈ (Finset.univ : Finset (Fin 3)),
        0 ≤ (if T.hexCorner f m = T.hexCorner f k then T.hexFaceCornerArc l f m else 0) := by
      intro m _
      split_ifs
      · exact T.hexFaceCornerArc_nonneg hl f m
      · exact le_rfl
    have hle := Finset.single_le_sum hnn (Finset.mem_univ k)
    simpa using hle
  have hface_nn : ∀ f' ∈ (Finset.univ : Finset T.surface.Face),
      0 ≤ ∑ m : Fin 3,
        if T.hexCorner f' m = T.hexCorner f k then T.hexFaceCornerArc l f' m else 0 := by
    intro f' _
    refine Finset.sum_nonneg fun m _ ↦ ?_
    split_ifs
    · exact T.hexFaceCornerArc_nonneg hl f' m
    · exact le_rfl
  exact hsingle.trans (Finset.single_le_sum hface_nn (Finset.mem_univ f))

/-- Under any discrete hyperbolic metric `l`, every boundary component has strictly positive
generalized combinatorial curvature $K_i(l) > 0$. -/
theorem combCurvature_pos {l : T.RedEdge → ℝ} (hl : T.IsDiscreteMetric l) (i : T.BoundaryComp) :
    0 < T.combCurvature l i := by
  obtain ⟨f, k, hfk⟩ := T.exists_hexCorner_eq i
  rw [← hfk]
  exact (T.hexFaceCornerArc_pos hl f k).trans_le (T.hexFaceCornerArc_le_combCurvature hl f k)

/-- Coordinate vector $i \mapsto K_i(w * \tilde{l})$ of vertex-scaled generalized combinatorial
curvatures. -/
noncomputable def scaledCurvatureVec (l_tilde : T.RedEdge → ℝ)
    (w : EuclideanSpace ℝ T.BoundaryComp) (i : T.BoundaryComp) : ℝ :=
  T.combCurvature (T.vertexScale l_tilde w) i

theorem scaledCurvatureVec_def (l_tilde : T.RedEdge → ℝ)
    (w : EuclideanSpace ℝ T.BoundaryComp) :
    T.scaledCurvatureVec l_tilde w = fun i ↦ T.combCurvature (T.vertexScale l_tilde w) i := by rfl

@[simp, grind =]
theorem scaledCurvatureVec_apply (l_tilde : T.RedEdge → ℝ)
    (w : EuclideanSpace ℝ T.BoundaryComp) (i : T.BoundaryComp) :
    T.scaledCurvatureVec l_tilde w i = T.combCurvature (T.vertexScale l_tilde w) i := by rfl

/-- Generalized combinatorial curvature map $K : \mathbb{R}^B \to \mathbb{R}^B$ in
`EuclideanSpace ℝ T.BoundaryComp`, sending a conformal factor `w` to the boundary curvature vector
of `w * l_tilde`. -/
noncomputable def scaledCurvature (l_tilde : T.RedEdge → ℝ)
    (w : EuclideanSpace ℝ T.BoundaryComp) : EuclideanSpace ℝ T.BoundaryComp :=
  (EuclideanSpace.equiv T.BoundaryComp ℝ).symm (T.scaledCurvatureVec l_tilde w)

theorem scaledCurvature_def (l_tilde : T.RedEdge → ℝ)
    (w : EuclideanSpace ℝ T.BoundaryComp) :
    T.scaledCurvature l_tilde w =
      (EuclideanSpace.equiv T.BoundaryComp ℝ).symm (T.scaledCurvatureVec l_tilde w) := by rfl

@[simp, grind =]
theorem scaledCurvature_apply (l_tilde : T.RedEdge → ℝ)
    (w : EuclideanSpace ℝ T.BoundaryComp) (i : T.BoundaryComp) :
    T.scaledCurvature l_tilde w i = T.combCurvature (T.vertexScale l_tilde w) i := by rfl

@[simp, grind =]
theorem scaledCurvature_ofLp (l_tilde : T.RedEdge → ℝ)
    (w : EuclideanSpace ℝ T.BoundaryComp) :
    (T.scaledCurvature l_tilde w).ofLp = T.scaledCurvatureVec l_tilde w := by rfl

/-- For every admissible conformal factor `w ∈ T.admissibleSpace l_tilde`, every coordinate of
`T.scaledCurvature l_tilde w` is strictly positive. -/
theorem scaledCurvature_pos {l_tilde : T.RedEdge → ℝ} {w : EuclideanSpace ℝ T.BoundaryComp}
    (hw : w ∈ T.admissibleSpace l_tilde) (i : T.BoundaryComp) :
    0 < T.scaledCurvature l_tilde w i := by
  rw [scaledCurvature_apply]
  exact T.combCurvature_pos (T.isDiscreteMetric_vertexScale hw) i

theorem isHexAdmissible_of_mem_admissibleSpace {l_tilde : T.RedEdge → ℝ}
    {w : EuclideanSpace ℝ T.BoundaryComp} (hw : w ∈ T.admissibleSpace l_tilde)
    (f : T.surface.Face) :
    IsHexAdmissible (T.hexFaceLengths l_tilde f) (fun m ↦ w (T.hexCorner f m)) := by
  rw [isHexAdmissible_def]
  intro k
  have hk := (T.mem_admissibleSpace_iff l_tilde w).mp hw (T.hexEdge f k)
  simpa [T.edgeWeight_hexEdge] using hk

theorem hexFaceCosh_vertexScale {l_tilde : T.RedEdge → ℝ}
    {w : EuclideanSpace ℝ T.BoundaryComp} (hw : w ∈ T.admissibleSpace l_tilde)
    (f : T.surface.Face) :
    T.hexFaceCosh (T.vertexScale l_tilde w) f =
      hexCoshLen (T.hexFaceLengths l_tilde f) (fun m ↦ w (T.hexCorner f m)) := by
  ext k
  rw [hexFaceCosh_apply, hexCoshLen_def, hexFaceLengths_apply]
  have hhalf := T.cosh_half_vertexScale hw (T.hexEdge f k)
  rw [T.edgeWeight_hexEdge] at hhalf
  have hdouble : Real.cosh (T.vertexScale l_tilde w (T.hexEdge f k)) =
      2 * Real.cosh (T.vertexScale l_tilde w (T.hexEdge f k) / 2) ^ 2 - 1 := by
    set x := T.vertexScale l_tilde w (T.hexEdge f k) / 2
    have h2 : T.vertexScale l_tilde w (T.hexEdge f k) = 2 * x := by
      dsimp [x]; ring
    have hid := Real.cosh_sq_sub_sinh_sq x
    rw [h2, Real.cosh_two_mul]
    linarith
  rw [hdouble, hhalf]

theorem hexFaceCornerArc_vertexScale {l_tilde : T.RedEdge → ℝ}
    {w : EuclideanSpace ℝ T.BoundaryComp} (hw : w ∈ T.admissibleSpace l_tilde)
    (f : T.surface.Face) (k : Fin 3) :
    T.hexFaceCornerArc (T.vertexScale l_tilde w) f k =
      hexScaledArc (T.hexFaceLengths l_tilde f) (fun m ↦ w (T.hexCorner f m)) k := by
  rw [hexFaceCornerArc_def, hexScaledArc_def, T.hexFaceCosh_vertexScale hw f]

/-! ### 2. Discrete Laplace Operator $\Delta = (\partial K_i / \partial w_j)$ -/

/-- Continuous linear restriction map sending a conformal factor `w` on boundary components to its
values at the three corners of hexagon face `f`. -/
noncomputable def hexRestrictCLM (f : T.surface.Face) :
    EuclideanSpace ℝ T.BoundaryComp →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun k ↦
    (EuclideanSpace.proj (T.hexCorner f k) : EuclideanSpace ℝ T.BoundaryComp →L[ℝ] ℝ)

theorem hexRestrictCLM_def (f : T.surface.Face) :
    T.hexRestrictCLM f =
      ContinuousLinearMap.pi fun k ↦
        (EuclideanSpace.proj (T.hexCorner f k) : EuclideanSpace ℝ T.BoundaryComp →L[ℝ] ℝ) := by
  rfl

@[simp, grind =]
theorem hexRestrictCLM_apply (f : T.surface.Face) (w : EuclideanSpace ℝ T.BoundaryComp) :
    T.hexRestrictCLM f w = fun k ↦ w (T.hexCorner f k) := by rfl

/-- The **discrete Laplace operator** $\Delta = (\partial K_i / \partial w_j)$ assembled across
all hexagon faces of `T`. -/
noncomputable def discreteLaplacian (l_tilde : T.RedEdge → ℝ)
    (w : EuclideanSpace ℝ T.BoundaryComp) : Matrix T.BoundaryComp T.BoundaryComp ℝ :=
  Matrix.of fun i j ↦
    ∑ f : T.surface.Face, ∑ a : Fin 3, ∑ b : Fin 3,
      if T.hexCorner f a = i ∧ T.hexCorner f b = j then
        hexJacobian (T.hexFaceLengths l_tilde f) (fun k ↦ w (T.hexCorner f k)) a b
      else 0

theorem discreteLaplacian_def (l_tilde : T.RedEdge → ℝ)
    (w : EuclideanSpace ℝ T.BoundaryComp) :
    T.discreteLaplacian l_tilde w =
      Matrix.of fun i j ↦
        ∑ f : T.surface.Face, ∑ a : Fin 3, ∑ b : Fin 3,
          if T.hexCorner f a = i ∧ T.hexCorner f b = j then
            hexJacobian (T.hexFaceLengths l_tilde f) (fun k ↦ w (T.hexCorner f k)) a b
          else 0 := by rfl

@[simp, grind =]
theorem discreteLaplacian_apply (l_tilde : T.RedEdge → ℝ)
    (w : EuclideanSpace ℝ T.BoundaryComp) (i j : T.BoundaryComp) :
    T.discreteLaplacian l_tilde w i j =
      ∑ f : T.surface.Face, ∑ a : Fin 3, ∑ b : Fin 3,
        if T.hexCorner f a = i ∧ T.hexCorner f b = j then
          hexJacobian (T.hexFaceLengths l_tilde f) (fun k ↦ w (T.hexCorner f k)) a b
        else 0 := by rfl

/-- Facewise quadratic-form decomposition of `T.discreteLaplacian l_tilde w`. -/
theorem dotProduct_discreteLaplacian_mulVec (l_tilde : T.RedEdge → ℝ)
    (w : EuclideanSpace ℝ T.BoundaryComp) (x y : T.BoundaryComp → ℝ) :
    dotProduct x (T.discreteLaplacian l_tilde w *ᵥ y) =
      ∑ f : T.surface.Face,
        dotProduct (fun a ↦ x (T.hexCorner f a))
          (hexJacobian (T.hexFaceLengths l_tilde f) (fun k ↦ w (T.hexCorner f k)) *ᵥ
            fun b ↦ y (T.hexCorner f b)) := by
  have h1 : dotProduct x (T.discreteLaplacian l_tilde w *ᵥ y) =
      ∑ i : T.BoundaryComp, ∑ j : T.BoundaryComp, ∑ f : T.surface.Face, ∑ a : Fin 3, ∑ b : Fin 3,
        x i * ((if T.hexCorner f a = i ∧ T.hexCorner f b = j then
          hexJacobian (T.hexFaceLengths l_tilde f) (fun k ↦ w (T.hexCorner f k)) a b else 0) *
          y j) := by
    simp only [dotProduct, Matrix.mulVec, discreteLaplacian_apply, Finset.mul_sum, Finset.sum_mul]
  rw [h1]
  have h2 : ∀ f : T.surface.Face,
      dotProduct (fun a ↦ x (T.hexCorner f a))
        (hexJacobian (T.hexFaceLengths l_tilde f) (fun k ↦ w (T.hexCorner f k)) *ᵥ
          fun b ↦ y (T.hexCorner f b)) =
      ∑ i : T.BoundaryComp, ∑ j : T.BoundaryComp, ∑ a : Fin 3, ∑ b : Fin 3,
        x i * ((if T.hexCorner f a = i ∧ T.hexCorner f b = j then
          hexJacobian (T.hexFaceLengths l_tilde f) (fun k ↦ w (T.hexCorner f k)) a b else 0) *
          y j) := by
    intro f
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    symm
    calc ∑ i : T.BoundaryComp, ∑ j : T.BoundaryComp, ∑ a : Fin 3, ∑ b : Fin 3,
          x i * ((if T.hexCorner f a = i ∧ T.hexCorner f b = j then
            hexJacobian (T.hexFaceLengths l_tilde f) (fun k ↦ w (T.hexCorner f k)) a b else 0) *
            y j)
        = ∑ a : Fin 3, ∑ b : Fin 3, ∑ i : T.BoundaryComp, ∑ j : T.BoundaryComp,
            x i * ((if T.hexCorner f a = i ∧ T.hexCorner f b = j then
              hexJacobian (T.hexFaceLengths l_tilde f) (fun k ↦ w (T.hexCorner f k)) a b else 0) *
              y j) := by
          rw [Finset.sum_comm]
          have hstep : ∀ j : T.BoundaryComp,
              (∑ i : T.BoundaryComp, ∑ a : Fin 3, ∑ b : Fin 3,
                x i * ((if T.hexCorner f a = i ∧ T.hexCorner f b = j then
                  hexJacobian (T.hexFaceLengths l_tilde f) (fun k ↦ w (T.hexCorner f k)) a b
                else 0) * y j)) =
              ∑ a : Fin 3, ∑ b : Fin 3, ∑ i : T.BoundaryComp,
                x i * ((if T.hexCorner f a = i ∧ T.hexCorner f b = j then
                  hexJacobian (T.hexFaceLengths l_tilde f) (fun k ↦ w (T.hexCorner f k)) a b
                else 0) * y j) := by
            intro j
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
          simp_rw [hstep]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
      _ = ∑ a : Fin 3, ∑ b : Fin 3,
            x (T.hexCorner f a) *
              (hexJacobian (T.hexFaceLengths l_tilde f) (fun k ↦ w (T.hexCorner f k)) a b *
                y (T.hexCorner f b)) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_eq_single (T.hexCorner f a)]
          · rw [Finset.sum_eq_single (T.hexCorner f b)]
            · simp
            · intro j _ hj; simp [hj.symm]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · intro i _ hi
            exact Finset.sum_eq_zero fun j _ ↦ by simp [hi.symm]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp_rw [h2]
  symm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

/-- The discrete Laplace operator $\Delta$ is symmetric for every `w`. -/
theorem discreteLaplacian_isSymm (l_tilde : T.RedEdge → ℝ)
    (w : EuclideanSpace ℝ T.BoundaryComp) :
    (T.discreteLaplacian l_tilde w).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, discreteLaplacian_apply]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hsymm := congr_fun (congr_fun
    (hexJacobian_isSymm (T.hexFaceLengths l_tilde f) (fun k ↦ w (T.hexCorner f k))) a) b
  simp only [Matrix.transpose_apply] at hsymm
  by_cases h : T.hexCorner f a = i ∧ T.hexCorner f b = j
  · rcases h with ⟨ha, hb⟩
    simp [ha, hb, hsymm]
  · have h' : ¬(T.hexCorner f b = j ∧ T.hexCorner f a = i) := fun hc ↦ h ⟨hc.2, hc.1⟩
    simp [h, h']

/-- **Strict negative definiteness of the discrete Laplace operator** (Guo): for every admissible
conformal factor `w ∈ T.admissibleSpace l_tilde`, `-T.discreteLaplacian l_tilde w` is symmetric
positive definite. -/
theorem neg_discreteLaplacian_posDef {l_tilde : T.RedEdge → ℝ}
    {w : EuclideanSpace ℝ T.BoundaryComp} (hw : w ∈ T.admissibleSpace l_tilde) :
    (-T.discreteLaplacian l_tilde w).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_neg, T.discreteLaplacian_isSymm l_tilde w]) fun x hx ↦ ?_
  simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg,
    T.dotProduct_discreteLaplacian_mulVec, ← Finset.sum_neg_distrib]
  have hnonneg : ∀ f : T.surface.Face,
      0 ≤ -dotProduct (fun a ↦ x (T.hexCorner f a))
        (hexJacobian (T.hexFaceLengths l_tilde f) (fun k ↦ w (T.hexCorner f k)) *ᵥ
          fun b ↦ x (T.hexCorner f b)) := by
    intro f
    have hpd := neg_hexJacobian_posDef (T.isHexAdmissible_of_mem_admissibleSpace hw f)
    simpa [Matrix.neg_mulVec, dotProduct_neg] using
      hpd.posSemidef.dotProduct_mulVec_nonneg (fun a ↦ x (T.hexCorner f a))
  obtain ⟨i, hxi⟩ : ∃ i : T.BoundaryComp, x i ≠ 0 := Function.ne_iff.mp hx
  obtain ⟨f₀, k₀, hfk₀⟩ := T.exists_hexCorner_eq i
  have hpos₀ : 0 < -dotProduct (fun a ↦ x (T.hexCorner f₀ a))
      (hexJacobian (T.hexFaceLengths l_tilde f₀) (fun k ↦ w (T.hexCorner f₀ k)) *ᵥ
        fun b ↦ x (T.hexCorner f₀ b)) := by
    have hpd := neg_hexJacobian_posDef (T.isHexAdmissible_of_mem_admissibleSpace hw f₀)
    have hne : (fun a ↦ x (T.hexCorner f₀ a)) ≠ 0 := by
      intro hz
      apply hxi
      rw [← hfk₀]
      exact congr_fun hz k₀
    simpa [Matrix.neg_mulVec, dotProduct_neg] using hpd.dotProduct_mulVec_pos hne
  exact Finset.sum_pos' (fun f _ ↦ hnonneg f) ⟨f₀, Finset.mem_univ f₀, hpos₀⟩

/-- Smoothness ($C^\infty$) of each coordinate $w \mapsto K_i(w * \tilde{l})$ on the open
admissible space $\mathcal{W}(\tilde{l})$. -/
theorem contDiffOn_scaledCurvatureVec (l_tilde : T.RedEdge → ℝ) (i : T.BoundaryComp) :
    ContDiffOn ℝ ⊤ (fun w ↦ T.scaledCurvatureVec l_tilde w i) (T.admissibleSpace l_tilde) := by
  have heq : Set.EqOn
      (fun w : EuclideanSpace ℝ T.BoundaryComp ↦
        ∑ f : T.surface.Face, ∑ k : Fin 3,
          if T.hexCorner f k = i then
            hexScaledArc (T.hexFaceLengths l_tilde f) (T.hexRestrictCLM f w) k
          else 0)
      (fun w ↦ T.scaledCurvatureVec l_tilde w i) (T.admissibleSpace l_tilde) := by
    intro w hw
    simp only [scaledCurvatureVec_apply, combCurvature_def, hexRestrictCLM_apply]
    refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · exact (T.hexFaceCornerArc_vertexScale hw f k).symm
    · rfl
  refine (ContDiffOn.sum fun f _ ↦ ContDiffOn.sum fun k _ ↦ ?_).congr heq.symm
  split_ifs
  · exact (contDiffOn_hexScaledArc (T.hexFaceLengths l_tilde f) k).comp
      (T.hexRestrictCLM f).contDiff.contDiffOn
      (fun w hw ↦ T.isHexAdmissible_of_mem_admissibleSpace hw f)
  · exact contDiffOn_const

/-- Smoothness ($C^\infty$) of `T.scaledCurvature l_tilde` on `T.admissibleSpace l_tilde`. -/
theorem contDiffOn_scaledCurvature (l_tilde : T.RedEdge → ℝ) :
    ContDiffOn ℝ ⊤ (T.scaledCurvature l_tilde) (T.admissibleSpace l_tilde) :=
  contDiffOn_piLp' 2 fun i ↦ T.contDiffOn_scaledCurvatureVec l_tilde i

/-- Exact Fréchet derivative of $w \mapsto K_i(w * \tilde{l})$ at any admissible conformal factor
`w ∈ T.admissibleSpace l_tilde`. -/
theorem hasFDerivAt_scaledCurvatureVec {l_tilde : T.RedEdge → ℝ}
    {w : EuclideanSpace ℝ T.BoundaryComp} (hw : w ∈ T.admissibleSpace l_tilde)
    (i : T.BoundaryComp) :
    HasFDerivAt (fun v ↦ T.scaledCurvatureVec l_tilde v i)
      (∑ j : T.BoundaryComp, T.discreteLaplacian l_tilde w i j •
        (EuclideanSpace.proj j : EuclideanSpace ℝ T.BoundaryComp →L[ℝ] ℝ)) w := by
  have hterm : ∀ (f : T.surface.Face) (a : Fin 3),
      HasFDerivAt
        (fun v : EuclideanSpace ℝ T.BoundaryComp ↦
          if T.hexCorner f a = i then
            hexScaledArc (T.hexFaceLengths l_tilde f) (T.hexRestrictCLM f v) a
          else 0)
        (if T.hexCorner f a = i then
          (hexArcFDeriv (T.hexFaceLengths l_tilde f) (T.hexRestrictCLM f w) a).comp
            (T.hexRestrictCLM f)
        else 0) w := by
    intro f a
    split_ifs
    · exact (hasFDerivAt_hexScaledArc (T.isHexAdmissible_of_mem_admissibleSpace hw f) a).comp
        w (T.hexRestrictCLM f).hasFDerivAt
    · simpa using hasFDerivAt_const (0 : ℝ) w
  have hsum : HasFDerivAt
      (fun v : EuclideanSpace ℝ T.BoundaryComp ↦
        ∑ f : T.surface.Face, ∑ a : Fin 3,
          if T.hexCorner f a = i then
            hexScaledArc (T.hexFaceLengths l_tilde f) (T.hexRestrictCLM f v) a
          else 0)
      (∑ f : T.surface.Face, ∑ a : Fin 3,
        if T.hexCorner f a = i then
          (hexArcFDeriv (T.hexFaceLengths l_tilde f) (T.hexRestrictCLM f w) a).comp
            (T.hexRestrictCLM f)
        else 0) w := by
    have hsum' := HasFDerivAt.sum fun f (_ : f ∈ (Finset.univ : Finset T.surface.Face)) ↦
      HasFDerivAt.sum fun a (_ : a ∈ (Finset.univ : Finset (Fin 3))) ↦ hterm f a
    refine hsum'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ ?_)
    simp [Finset.sum_apply]
  have hev : (fun v : EuclideanSpace ℝ T.BoundaryComp ↦
        ∑ f : T.surface.Face, ∑ a : Fin 3,
          if T.hexCorner f a = i then
            hexScaledArc (T.hexFaceLengths l_tilde f) (T.hexRestrictCLM f v) a
          else 0) =ᶠ[nhds w]
      (fun v ↦ T.scaledCurvatureVec l_tilde v i) := by
    filter_upwards [(T.isOpen_admissibleSpace l_tilde).mem_nhds hw] with v hv
    simp only [scaledCurvatureVec_apply, combCurvature_def, hexRestrictCLM_apply]
    refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs
    · exact (T.hexFaceCornerArc_vertexScale hv f a).symm
    · rfl
  refine (hsum.congr_of_eventuallyEq hev.symm).congr_fderiv ?_
  ext h
  have hlhs : ((∑ f : T.surface.Face, ∑ a : Fin 3,
      if T.hexCorner f a = i then
        (hexArcFDeriv (T.hexFaceLengths l_tilde f) (T.hexRestrictCLM f w) a).comp
          (T.hexRestrictCLM f)
      else 0) : EuclideanSpace ℝ T.BoundaryComp →L[ℝ] ℝ) h =
      ∑ f : T.surface.Face, ∑ a : Fin 3, ∑ b : Fin 3,
        if T.hexCorner f a = i then
          hexJacobian (T.hexFaceLengths l_tilde f) (fun k ↦ w (T.hexCorner f k)) a b *
            h (T.hexCorner f b)
        else 0 := by
    simp only [sum_apply]
    refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs
    · simp [hexArcFDeriv_apply, hexRestrictCLM_apply]
    · simp
  have hrhs : ((∑ j : T.BoundaryComp, T.discreteLaplacian l_tilde w i j •
      (EuclideanSpace.proj j : EuclideanSpace ℝ T.BoundaryComp →L[ℝ] ℝ)) :
        EuclideanSpace ℝ T.BoundaryComp →L[ℝ] ℝ) h =
      ∑ j : T.BoundaryComp, ∑ f : T.surface.Face, ∑ a : Fin 3, ∑ b : Fin 3,
        (if T.hexCorner f a = i ∧ T.hexCorner f b = j then
          hexJacobian (T.hexFaceLengths l_tilde f) (fun k ↦ w (T.hexCorner f k)) a b
        else 0) * h j := by
    simp only [sum_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj,
      discreteLaplacian_apply, Finset.sum_mul]
  rw [hlhs, hrhs]
  symm
  calc ∑ j : T.BoundaryComp, ∑ f : T.surface.Face, ∑ a : Fin 3, ∑ b : Fin 3,
        (if T.hexCorner f a = i ∧ T.hexCorner f b = j then
          hexJacobian (T.hexFaceLengths l_tilde f) (fun k ↦ w (T.hexCorner f k)) a b
        else 0) * h j
      = ∑ f : T.surface.Face, ∑ a : Fin 3, ∑ b : Fin 3, ∑ j : T.BoundaryComp,
          (if T.hexCorner f a = i ∧ T.hexCorner f b = j then
            hexJacobian (T.hexFaceLengths l_tilde f) (fun k ↦ w (T.hexCorner f k)) a b
          else 0) * h j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
    _ = ∑ f : T.surface.Face, ∑ a : Fin 3, ∑ b : Fin 3,
          if T.hexCorner f a = i then
            hexJacobian (T.hexFaceLengths l_tilde f) (fun k ↦ w (T.hexCorner f k)) a b *
              h (T.hexCorner f b)
          else 0 := by
        refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun a _ ↦
          Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_eq_single (T.hexCorner f b)]
        · by_cases ha : T.hexCorner f a = i <;> simp [ha]
        · intro j _ hj; simp [hj.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Continuous linear operator on `EuclideanSpace ℝ T.BoundaryComp` induced by
`T.discreteLaplacian l_tilde w`. -/
noncomputable def discreteLaplacianCLM (l_tilde : T.RedEdge → ℝ)
    (w : EuclideanSpace ℝ T.BoundaryComp) :
    EuclideanSpace ℝ T.BoundaryComp →L[ℝ] EuclideanSpace ℝ T.BoundaryComp :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h ↦
        (EuclideanSpace.equiv T.BoundaryComp ℝ).symm (T.discreteLaplacian l_tilde w *ᵥ h.ofLp)
      map_add' := fun u v ↦ by
        ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c u ↦ by
        ext i; simp [Matrix.mulVec_smul] }

theorem discreteLaplacianCLM_def (l_tilde : T.RedEdge → ℝ)
    (w h : EuclideanSpace ℝ T.BoundaryComp) :
    T.discreteLaplacianCLM l_tilde w h =
      (EuclideanSpace.equiv T.BoundaryComp ℝ).symm (T.discreteLaplacian l_tilde w *ᵥ h.ofLp) := by
  rfl

@[simp, grind =]
theorem discreteLaplacianCLM_ofLp (l_tilde : T.RedEdge → ℝ)
    (w h : EuclideanSpace ℝ T.BoundaryComp) :
    (T.discreteLaplacianCLM l_tilde w h).ofLp = T.discreteLaplacian l_tilde w *ᵥ h.ofLp := by
  rfl

@[simp, grind =]
theorem discreteLaplacianCLM_apply (l_tilde : T.RedEdge → ℝ)
    (w h : EuclideanSpace ℝ T.BoundaryComp) (i : T.BoundaryComp) :
    T.discreteLaplacianCLM l_tilde w h i =
      (T.discreteLaplacian l_tilde w *ᵥ h.ofLp) i := by
  rfl

/-- Exact Fréchet derivative of the generalized combinatorial curvature map
`T.scaledCurvature l_tilde` on `EuclideanSpace ℝ T.BoundaryComp`:
$DK(w) = \Delta(w)$. -/
theorem hasFDerivAt_scaledCurvature {l_tilde : T.RedEdge → ℝ}
    {w : EuclideanSpace ℝ T.BoundaryComp} (hw : w ∈ T.admissibleSpace l_tilde) :
    HasFDerivAt (T.scaledCurvature l_tilde) (T.discreteLaplacianCLM l_tilde w) w := by
  have hpi : HasFDerivAt (fun v ↦ T.scaledCurvatureVec l_tilde v)
      (ContinuousLinearMap.pi fun i ↦
        ∑ j : T.BoundaryComp, T.discreteLaplacian l_tilde w i j •
          (EuclideanSpace.proj j : EuclideanSpace ℝ T.BoundaryComp →L[ℝ] ℝ)) w :=
    hasFDerivAt_pi.mpr fun i ↦ T.hasFDerivAt_scaledCurvatureVec hw i
  have hsymm := ((EuclideanSpace.equiv T.BoundaryComp ℝ).symm :
    (T.BoundaryComp → ℝ) →L[ℝ] EuclideanSpace ℝ T.BoundaryComp).hasFDerivAt.comp w hpi
  change HasFDerivAt (T.scaledCurvature l_tilde) _ w at hsymm
  refine hsymm.congr_fderiv ?_
  ext h i
  simp [discreteLaplacianCLM_apply, Matrix.mulVec, dotProduct]

/-- Entrywise $C^\infty$ smoothness of `T.discreteLaplacian l_tilde` on
`T.admissibleSpace l_tilde`. -/
theorem contDiffOn_discreteLaplacian_apply (l_tilde : T.RedEdge → ℝ)
    (i j : T.BoundaryComp) :
    ContDiffOn ℝ ⊤ (fun w ↦ T.discreteLaplacian l_tilde w i j) (T.admissibleSpace l_tilde) := by
  simp only [discreteLaplacian_apply]
  refine ContDiffOn.sum fun f _ ↦ ContDiffOn.sum fun a _ ↦ ContDiffOn.sum fun b _ ↦ ?_
  split_ifs
  · have hjac := (contDiffOn_hexJacobian (T.hexFaceLengths l_tilde f)).comp
      (T.hexRestrictCLM f).contDiff.contDiffOn
      (fun w hw ↦ T.isHexAdmissible_of_mem_admissibleSpace hw f)
    exact (contDiffOn_pi.mp ((contDiffOn_pi.mp hjac) a)) b
  · exact contDiffOn_const

/-! ### 3. Uniform Curvature Blowup Near $\partial \mathcal{W}$ (Lemma `\label{proper}`) -/

/-- **Uniform curvature blowup near bounding hyperplanes**: for any discrete hyperbolic metric
`l_tilde`, red edge `e`, and bound `M : ℝ`, there exists `ε > 0` such that whenever
`w ∈ T.admissibleSpace l_tilde` satisfies $w_i + w_j < -\ln\cosh(\tilde{l}_e/2) + \epsilon$, every
endpoint `i ∈ T.edgeEnds e` satisfies $K_i(w * \tilde{l}) > M$. -/
theorem exists_pos_lt_scaledCurvature_of_edgeWeight_lt {l_tilde : T.RedEdge → ℝ}
    (hl : T.IsDiscreteMetric l_tilde) (e : T.RedEdge) (M : ℝ) :
    ∃ ε > 0, ∀ w ∈ T.admissibleSpace l_tilde,
      T.edgeWeight w e < -Real.log (Real.cosh (l_tilde e / 2)) + ε →
      ∀ i ∈ T.edgeEnds e, M < T.scaledCurvature l_tilde w i := by
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le one_pos (le_max_right M 1)
  have hM_le : M ≤ M' := le_max_left M 1
  let δ : ℝ := min 1 (1 / (3 * Real.cosh M' ^ 2))
  have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
  let ε : ℝ := (1 / 2) * Real.log (1 + δ / 2)
  have h1δ : 1 < 1 + δ / 2 := by linarith
  have hε_pos : 0 < ε := mul_pos (by norm_num) (Real.log_pos h1δ)
  obtain ⟨f, k, hfk⟩ := T.exists_hexEdge_eq e
  refine ⟨ε, hε_pos, fun w hw hlt i hi ↦ ?_⟩
  have he_pos : 0 < l_tilde e := (T.isDiscreteMetric_iff l_tilde).mp hl e
  have hcosh_gt : 1 < Real.cosh (l_tilde e / 2) := Real.one_lt_cosh.mpr (half_pos he_pos).ne'
  have hcosh_pos : 0 < Real.cosh (l_tilde e / 2) := zero_lt_one.trans hcosh_gt
  have hexp_lt : Real.exp (T.edgeWeight w e) * Real.cosh (l_tilde e / 2) < Real.exp ε := by
    have h1 : T.edgeWeight w e + Real.log (Real.cosh (l_tilde e / 2)) < ε := by linarith
    have h2 := Real.exp_lt_exp.mpr h1
    rwa [Real.exp_add, Real.exp_log hcosh_pos] at h2
  have hsq_exp : Real.exp ε ^ 2 = 1 + δ / 2 := by
    calc Real.exp ε ^ 2
        = Real.exp (2 * ε) := (Real.exp_nat_mul ε 2).symm
      _ = Real.exp (Real.log (1 + δ / 2)) := by
          congr 1; dsimp [ε]; ring
      _ = 1 + δ / 2 := Real.exp_log (by linarith)
  have hck_lt : T.hexFaceCosh (T.vertexScale l_tilde w) f k <
      1 + min 1 (1 / (3 * Real.cosh M' ^ 2)) := by
    have hcf := congr_fun (T.hexFaceCosh_vertexScale hw f) k
    rw [hcf, hexCoshLen_def, hexFaceLengths_apply, ← T.edgeWeight_hexEdge, hfk]
    have hexp_pos : 0 < Real.exp (T.edgeWeight w e) * Real.cosh (l_tilde e / 2) := by positivity
    have hsq_lt : (Real.exp (T.edgeWeight w e) * Real.cosh (l_tilde e / 2)) ^ 2 < 1 + δ / 2 := by
      calc (Real.exp (T.edgeWeight w e) * Real.cosh (l_tilde e / 2)) ^ 2
          < Real.exp ε ^ 2 := sq_lt_sq' (by linarith [Real.exp_pos ε]) hexp_lt
        _ = 1 + δ / 2 := hsq_exp
    change 2 * (Real.exp (T.edgeWeight w e) * Real.cosh (l_tilde e / 2)) ^ 2 - 1 < 1 + δ
    linarith
  have hc_gt : ∀ m : Fin 3, 1 < T.hexFaceCosh (T.vertexScale l_tilde w) f m :=
    T.one_lt_hexFaceCosh (T.isDiscreteMetric_vertexScale hw) f
  rw [← hfk, T.edgeEnds_hexEdge, Sym2.mem_iff] at hi
  rcases hi with rfl | rfl
  · rw [scaledCurvature_apply]
    have harc : M' < T.hexFaceCornerArc (T.vertexScale l_tilde w) f (triNext k) := by
      rw [hexFaceCornerArc_def]
      refine lt_hexArc_of_cosh_lt_prev hc_gt (triNext k) hM'_pos ?_
      simpa [triPrev_triNext] using hck_lt
    exact hM_le.trans_lt (harc.trans_le
      (T.hexFaceCornerArc_le_combCurvature (T.isDiscreteMetric_vertexScale hw) f (triNext k)))
  · rw [scaledCurvature_apply]
    have harc : M' < T.hexFaceCornerArc (T.vertexScale l_tilde w) f (triPrev k) := by
      rw [hexFaceCornerArc_def]
      refine lt_hexArc_of_cosh_lt_next hc_gt (triPrev k) hM'_pos ?_
      simpa [triNext_triPrev] using hck_lt
    exact hM_le.trans_lt (harc.trans_le
      (T.hexFaceCornerArc_le_combCurvature (T.isDiscreteMetric_vertexScale hw) f (triPrev k)))

/-! ### 4. Fractional Discrete Laplace Operator $\Delta^s = -(-\Delta)^s$ -/

/-- The **$2s$-th order fractional discrete Laplace operator** $\Delta^s = -(-\Delta)^s$. -/
noncomputable def fracLaplacian (s : ℝ) (l_tilde : T.RedEdge → ℝ)
    (w : EuclideanSpace ℝ T.BoundaryComp) : Matrix T.BoundaryComp T.BoundaryComp ℝ :=
  -Matrix.posSemidefRpow s (-T.discreteLaplacian l_tilde w)

theorem fracLaplacian_def (s : ℝ) (l_tilde : T.RedEdge → ℝ)
    (w : EuclideanSpace ℝ T.BoundaryComp) :
    T.fracLaplacian s l_tilde w =
      -Matrix.posSemidefRpow s (-T.discreteLaplacian l_tilde w) := by rfl

@[simp, grind =]
theorem fracLaplacian_apply (s : ℝ) (l_tilde : T.RedEdge → ℝ)
    (w : EuclideanSpace ℝ T.BoundaryComp) (i j : T.BoundaryComp) :
    T.fracLaplacian s l_tilde w i j =
      -Matrix.posSemidefRpow s (-T.discreteLaplacian l_tilde w) i j := by rfl

/-- The fractional discrete Laplace operator $\Delta^s$ is symmetric for all $s \in \mathbb{R}$ and
all $w$. -/
theorem fracLaplacian_isSymm (s : ℝ) (l_tilde : T.RedEdge → ℝ)
    (w : EuclideanSpace ℝ T.BoundaryComp) :
    (T.fracLaplacian s l_tilde w).IsSymm := by
  rw [fracLaplacian_def, Matrix.IsSymm, Matrix.transpose_neg,
    (Matrix.isSymm_posSemidefRpow s (-T.discreteLaplacian l_tilde w)).eq]

/-- For every $s \in \mathbb{R}$ and admissible $w \in \mathcal{W}(\tilde{l})$, $-\Delta^s(w)$ is
symmetric positive definite. -/
theorem neg_fracLaplacian_posDef (s : ℝ) {l_tilde : T.RedEdge → ℝ}
    {w : EuclideanSpace ℝ T.BoundaryComp} (hw : w ∈ T.admissibleSpace l_tilde) :
    (-T.fracLaplacian s l_tilde w).PosDef := by
  rw [fracLaplacian_def, neg_neg]
  exact Matrix.posSemidefRpow_posDef (T.neg_discreteLaplacian_posDef hw) s

/-- At $s = 0$, $\Delta^0(w) = -I$ on the admissible space $\mathcal{W}(\tilde{l})$. -/
theorem fracLaplacian_zero {l_tilde : T.RedEdge → ℝ} {w : EuclideanSpace ℝ T.BoundaryComp}
    (hw : w ∈ T.admissibleSpace l_tilde) :
    T.fracLaplacian 0 l_tilde w = -1 := by
  rw [fracLaplacian_def, Matrix.posSemidefRpow_zero_of_posDef (T.neg_discreteLaplacian_posDef hw)]

/-- At $s = 1$, $\Delta^1(w) = \Delta(w)$. -/
theorem fracLaplacian_one (l_tilde : T.RedEdge → ℝ)
    (w : EuclideanSpace ℝ T.BoundaryComp) :
    T.fracLaplacian 1 l_tilde w = T.discreteLaplacian l_tilde w := by
  have hherm : (-T.discreteLaplacian l_tilde w).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_neg, T.discreteLaplacian_isSymm l_tilde w]
  rw [fracLaplacian_def, Matrix.posSemidefRpow_one hherm, neg_neg]

/-- Entrywise $C^\infty$ smoothness of `T.fracLaplacian s l_tilde` on
`T.admissibleSpace l_tilde`. -/
theorem contDiffOn_fracLaplacian_apply (s : ℝ) (l_tilde : T.RedEdge → ℝ)
    (i j : T.BoundaryComp) :
    ContDiffOn ℝ ⊤ (fun w ↦ T.fracLaplacian s l_tilde w i j) (T.admissibleSpace l_tilde) := by
  simp only [fracLaplacian_apply]
  exact (Matrix.contDiffOn_posSemidefRpow_apply_of_posDef
    (L := fun u ↦ -T.discreteLaplacian l_tilde u) s
    (fun a b ↦ (T.contDiffOn_discreteLaplacian_apply l_tilde a b).neg)
    (fun u hu ↦ T.neg_discreteLaplacian_posDef hu) i j).neg

/-- Continuous linear operator on `EuclideanSpace ℝ T.BoundaryComp` induced by
`T.fracLaplacian s l_tilde w`. -/
noncomputable def fracLaplacianCLM (s : ℝ) (l_tilde : T.RedEdge → ℝ)
    (w : EuclideanSpace ℝ T.BoundaryComp) :
    EuclideanSpace ℝ T.BoundaryComp →L[ℝ] EuclideanSpace ℝ T.BoundaryComp :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h ↦
        (EuclideanSpace.equiv T.BoundaryComp ℝ).symm (T.fracLaplacian s l_tilde w *ᵥ h.ofLp)
      map_add' := fun u v ↦ by
        ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c u ↦ by
        ext i; simp [Matrix.mulVec_smul] }

theorem fracLaplacianCLM_def (s : ℝ) (l_tilde : T.RedEdge → ℝ)
    (w h : EuclideanSpace ℝ T.BoundaryComp) :
    T.fracLaplacianCLM s l_tilde w h =
      (EuclideanSpace.equiv T.BoundaryComp ℝ).symm (T.fracLaplacian s l_tilde w *ᵥ h.ofLp) := by
  rfl

@[simp, grind =]
theorem fracLaplacianCLM_ofLp (s : ℝ) (l_tilde : T.RedEdge → ℝ)
    (w h : EuclideanSpace ℝ T.BoundaryComp) :
    (T.fracLaplacianCLM s l_tilde w h).ofLp = T.fracLaplacian s l_tilde w *ᵥ h.ofLp := by
  rfl

@[simp, grind =]
theorem fracLaplacianCLM_apply (s : ℝ) (l_tilde : T.RedEdge → ℝ)
    (w h : EuclideanSpace ℝ T.BoundaryComp) (i : T.BoundaryComp) :
    T.fracLaplacianCLM s l_tilde w h i =
      (T.fracLaplacian s l_tilde w *ᵥ h.ofLp) i := by
  rfl

/-- $C^\infty$ smoothness of `w ↦ T.fracLaplacianCLM s l_tilde w (v w)` on
`T.admissibleSpace l_tilde` for any smooth vector field `v`. -/
theorem contDiffOn_fracLaplacian_mulVec (s : ℝ) (l_tilde : T.RedEdge → ℝ)
    {v : EuclideanSpace ℝ T.BoundaryComp → EuclideanSpace ℝ T.BoundaryComp}
    (hv : ContDiffOn ℝ ⊤ v (T.admissibleSpace l_tilde)) :
    ContDiffOn ℝ ⊤ (fun w ↦ T.fracLaplacianCLM s l_tilde w (v w)) (T.admissibleSpace l_tilde) := by
  have hv_pi : ContDiffOn ℝ ⊤ (fun w ↦ (v w).ofLp) (T.admissibleSpace l_tilde) :=
    contDiffOn_pi.mpr fun i ↦ (contDiffOn_piLp 2).mp hv i
  have hmul := (Matrix.contDiffOn_posSemidefRpow_mulVec_of_posDef
    (L := fun u ↦ -T.discreteLaplacian l_tilde u) s
    (fun a b ↦ (T.contDiffOn_discreteLaplacian_apply l_tilde a b).neg)
    (fun u hu ↦ T.neg_discreteLaplacian_posDef hu) hv_pi).neg
  refine contDiffOn_piLp' 2 fun i ↦ ?_
  have hi := (contDiffOn_pi.mp hmul) i
  refine hi.congr fun w _ ↦ ?_
  simp only [fracLaplacianCLM_apply, fracLaplacian_def, Matrix.neg_mulVec, Pi.neg_apply]

end IdealTriangulation

end Papers.arxiv_2110_01142

end
