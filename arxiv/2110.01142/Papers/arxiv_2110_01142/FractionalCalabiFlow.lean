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

public import Papers.arxiv_2110_01142.CalabiFlow
public import Papers.arxiv_2110_01142.SurfaceWitnesses

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Fractional Combinatorial Calabi Flow and Concrete Non-Vacuity Witnesses

This module formalizes Section 3 and Theorem `\label{main theorem on FCCF}` of Luo and Xu,
*"Combinatorial Calabi flows on surfaces with boundary"* (`arXiv:2110.01142`): the fractional
combinatorial Calabi flow $\dot{w}(t) = \Delta^s(w(t))(\bar{K} - K(w(t)))$ for arbitrary
$s \in \mathbb{R}$, its exact reductions at $s = 0$ (combinatorial Yamabe flow) and $s = 1$
(combinatorial Calabi flow), monotonicity of the Calabi energy $\mathcal{C}$ and convex energy
functional $\mathcal{E}$, limit-point characterization, boundedness, boundary barrier
$\mathcal{W}_\epsilon$, compact trapping, global existence and uniqueness, exponential
convergence, and concrete non-vacuity instantiations of all main theorems on the one-holed torus
$\Sigma_{1,1}$ and pair of pants $\Sigma_{0,3}$.

## Main declarations

- `Papers.arxiv_2110_01142.IdealTriangulation.fracCalabiVectorField`,
  `Papers.arxiv_2110_01142.IdealTriangulation.IsFracCalabiFlowOn`,
  `Papers.arxiv_2110_01142.IdealTriangulation.IsFracCalabiFlow`: fractional combinatorial
  Calabi flow `(\ref{FCCF})` and reductions `fracCalabiVectorField_zero`,
  `fracCalabiVectorField_one`, `isFracCalabiFlow_one_iff`.
- `Papers.arxiv_2110_01142.IdealTriangulation.antitoneOn_calabiEnergy_along_fccf`:
  Lemma `\label{decreasing of Calabi energy along FCCF}`.
- `Papers.arxiv_2110_01142.IdealTriangulation.antitoneOn_energyFunctional_along_fccf`:
  Lemma `\label{decreasing of E along FCCF}`.
- `Papers.arxiv_2110_01142.IdealTriangulation.scaledCurvature_eq_of_tendsto_fccf`:
  unnamed convergence-limit Lemma (`main.tex:571-574`).
- `Papers.arxiv_2110_01142.IdealTriangulation.isBounded_range_fccf`:
  Lemma `\label{w(t) is bounded along FCCF}`.
- `Papers.arxiv_2110_01142.IdealTriangulation.exists_pos_le_infDist_frontier_along_fccf`:
  Lemma `\label{w(t) can not in W espsilon along FCCF}`.
- `Papers.arxiv_2110_01142.IdealTriangulation.exists_compact_trapping_fccf`,
  `Papers.arxiv_2110_01142.IdealTriangulation.existsUnique_global_fccf`:
  Corollary `\label{compactness of the solution2}`.
- `Papers.arxiv_2110_01142.IdealTriangulation.main_theorem_fccf`:
  Theorem `\label{main theorem on FCCF}` (global existence, uniqueness, compact trapping, and
  exponential convergence for all $s \in \mathbb{R}$ under standard Lean axioms).
- `Papers.arxiv_2110_01142.oneHoledTorus_main_theorems_witness`,
  `Papers.arxiv_2110_01142.pairOfPants_main_theorems_witness`: concrete non-vacuity
  instantiations of Guo's theorem, Theorem `\label{main theorem on CCF}`, and Theorem
  `\label{main theorem on FCCF}` on $\Sigma_{1,1}$ and $\Sigma_{0,3}$.

## Source correspondence

Read against `main.tex` (`arXiv:2110.01142`):
- Definition `\label{FCCF}` (`main.tex:262-286`): `fracCalabiVectorField`, `IsFracCalabiFlowOn`,
  `IsFracCalabiFlow`, `fracCalabiVectorField_zero`, `fracCalabiVectorField_one`,
  `isFracCalabiFlow_one_iff`.
- Theorem `\label{main theorem on FCCF}` (`main.tex:288-293, 604-606`): `main_theorem_fccf`.
- Lemma `\label{decreasing of Calabi energy along FCCF}` (`main.tex:552-554`):
  `hasDerivWithinAt_calabiEnergy_along_fccf`, `antitoneOn_calabiEnergy_along_fccf`.
- Lemma `\label{decreasing of E along FCCF}` (`main.tex:556-559`):
  `hasDerivWithinAt_energyFunctional_along_fccf`, `antitoneOn_energyFunctional_along_fccf`.
- Unnamed Lemma (`main.tex:571-574`): `scaledCurvature_eq_of_tendsto_fccf`.
- Lemma `\label{w(t) is bounded along FCCF}` (`main.tex:576-581`):
  `exists_norm_bound_along_fccf`, `isBounded_range_fccf`.
- Lemma `\label{w(t) can not in W espsilon along FCCF}` (`main.tex:583-591`):
  `exists_pos_le_infDist_frontier_along_fccf`.
- Corollary `\label{compactness of the solution2}` (`main.tex:596-602`):
  `exists_compact_trapping_fccf`, `existsUnique_global_fccf`.

## Formalization Notes

None in this module.
-/

public section

open Filter Finset Matrix Real Set Topology
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2110_01142

open scoped IdealTriangulation

namespace IdealTriangulation

variable (T : IdealTriangulation)

/-! ### 1. Fractional Combinatorial Calabi Flow Vector Field and ODE Definition -/

/-- The **fractional combinatorial Calabi flow vector field**
$V_{\mathrm{FCCF}, s}(w) = \Delta^s(w)(\bar{K} - K(w))$ of order $2s$. -/
noncomputable def fracCalabiVectorField (s : ℝ) (l_tilde : T.RedEdge → ℝ)
    (kbar w : EuclideanSpace ℝ T.BoundaryComp) : EuclideanSpace ℝ T.BoundaryComp :=
  T.fracLaplacianCLM s l_tilde w (kbar - T.scaledCurvature l_tilde w)

theorem fracCalabiVectorField_def (s : ℝ) (l_tilde : T.RedEdge → ℝ)
    (kbar w : EuclideanSpace ℝ T.BoundaryComp) :
    T.fracCalabiVectorField s l_tilde kbar w =
      T.fracLaplacianCLM s l_tilde w (kbar - T.scaledCurvature l_tilde w) := by
  rfl

@[simp, grind =]
theorem fracCalabiVectorField_apply (s : ℝ) (l_tilde : T.RedEdge → ℝ)
    (kbar w : EuclideanSpace ℝ T.BoundaryComp) (i : T.BoundaryComp) :
    T.fracCalabiVectorField s l_tilde kbar w i =
      (T.fracLaplacian s l_tilde w *ᵥ (kbar - T.scaledCurvature l_tilde w).ofLp) i :=
  T.fracLaplacianCLM_apply s l_tilde w (kbar - T.scaledCurvature l_tilde w) i

theorem fracCalabiVectorField_eq_neg_mulVec (s : ℝ) (l_tilde : T.RedEdge → ℝ)
    (kbar w : EuclideanSpace ℝ T.BoundaryComp) :
    T.fracCalabiVectorField s l_tilde kbar w =
      -(T.fracLaplacianCLM s l_tilde w (T.scaledCurvature l_tilde w - kbar)) := by
  rw [fracCalabiVectorField_def, ← map_neg, neg_sub]

/-- At $s = 0$, the fractional combinatorial Calabi flow vector field on $\mathcal{W}(\tilde{l})$
reduces to Xu's combinatorial Yamabe flow vector field $K(w) - \bar{K}$. -/
theorem fracCalabiVectorField_zero {l_tilde : T.RedEdge → ℝ}
    (kbar : EuclideanSpace ℝ T.BoundaryComp) {w : EuclideanSpace ℝ T.BoundaryComp}
    (hw : w ∈ T.admissibleSpace l_tilde) :
    T.fracCalabiVectorField 0 l_tilde kbar w = T.scaledCurvature l_tilde w - kbar := by
  ext i
  rw [fracCalabiVectorField_apply, T.fracLaplacian_zero hw]
  simp only [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, PiLp.sub_apply, neg_sub]

/-- At $s = 1$, the fractional combinatorial Calabi flow vector field coincides with the
combinatorial Calabi flow vector field $\Delta(w)(\bar{K} - K(w))$. -/
theorem fracCalabiVectorField_one (l_tilde : T.RedEdge → ℝ)
    (kbar w : EuclideanSpace ℝ T.BoundaryComp) :
    T.fracCalabiVectorField 1 l_tilde kbar w = T.calabiVectorField l_tilde kbar w := by
  ext i
  simp only [fracCalabiVectorField_apply, calabiVectorField_apply, fracLaplacian_one]

/-- Smoothness ($C^\infty$) of the fractional combinatorial Calabi flow vector field on
$\mathcal{W}(\tilde{l})$ for every $s \in \mathbb{R}$. -/
theorem contDiffOn_fracCalabiVectorField (s : ℝ) (l_tilde : T.RedEdge → ℝ)
    (kbar : EuclideanSpace ℝ T.BoundaryComp) :
    ContDiffOn ℝ ⊤ (T.fracCalabiVectorField s l_tilde kbar) (T.admissibleSpace l_tilde) :=
  T.contDiffOn_fracLaplacian_mulVec s l_tilde
    (contDiffOn_const.sub (T.contDiffOn_scaledCurvature l_tilde))

/-- A solution $w : \mathbb{R} \to \mathbb{R}^B$ to the **fractional combinatorial Calabi flow**
of order $2s$ on a time interval $J \subseteq \mathbb{R}$: $w(0) = w_0$,
$w(t) \in \mathcal{W}(\tilde{l})$ for all $t \in J$, and
$\frac{dw}{dt}(t) = \Delta^s(w(t))(\bar{K} - K(w(t)))$ within $J$ at every $t \in J$. -/
def IsFracCalabiFlowOn (s : ℝ) (l_tilde : T.RedEdge → ℝ)
    (kbar w₀ : EuclideanSpace ℝ T.BoundaryComp) (J : Set ℝ)
    (w : ℝ → EuclideanSpace ℝ T.BoundaryComp) : Prop :=
  w 0 = w₀ ∧
  ∀ t ∈ J, w t ∈ T.admissibleSpace l_tilde ∧
    HasDerivWithinAt w (T.fracCalabiVectorField s l_tilde kbar (w t)) J t

/-- A global forward solution $w : [0, \infty) \to \mathcal{W}(\tilde{l})$ to the fractional
combinatorial Calabi flow $\frac{dw}{dt} = \Delta^s(w)(\bar{K} - K(w))$ with $w(0) = w_0$. -/
def IsFracCalabiFlow (s : ℝ) (l_tilde : T.RedEdge → ℝ)
    (kbar w₀ : EuclideanSpace ℝ T.BoundaryComp)
    (w : ℝ → EuclideanSpace ℝ T.BoundaryComp) : Prop :=
  T.IsFracCalabiFlowOn s l_tilde kbar w₀ (Ici 0) w

/-- At $s = 1$, global forward solutions to the fractional combinatorial Calabi flow coincide
with global forward solutions to the combinatorial Calabi flow. -/
theorem isFracCalabiFlow_one_iff (l_tilde : T.RedEdge → ℝ)
    (kbar w₀ : EuclideanSpace ℝ T.BoundaryComp) (w : ℝ → EuclideanSpace ℝ T.BoundaryComp) :
    T.IsFracCalabiFlow 1 l_tilde kbar w₀ w ↔ T.IsCalabiFlow l_tilde kbar w₀ w := by
  rw [T.isCalabiFlow_iff]
  simp only [IsFracCalabiFlow, IsFracCalabiFlowOn, fracCalabiVectorField_one]

/-- Product identity linking $\Delta$ and $\Delta^s$: on $\mathcal{W}(\tilde{l})$,
$\Delta(w) \Delta^s(w) = (-\Delta(w))^{s + 1} = -\Delta^{s + 1}(w)$. -/
theorem discreteLaplacian_mul_fracLaplacian (s : ℝ) {l_tilde : T.RedEdge → ℝ}
    {w : EuclideanSpace ℝ T.BoundaryComp} (hw : w ∈ T.admissibleSpace l_tilde) :
    T.discreteLaplacian l_tilde w * T.fracLaplacian s l_tilde w =
      -T.fracLaplacian (1 + s) l_tilde w := by
  have hpd := T.neg_discreteLaplacian_posDef hw
  have h1 : T.discreteLaplacian l_tilde w =
      -Matrix.posSemidefRpow 1 (-T.discreteLaplacian l_tilde w) := by
    rw [Matrix.posSemidefRpow_one hpd.isHermitian, neg_neg]
  rw [h1, fracLaplacian_def, fracLaplacian_def, neg_mul_neg, neg_neg,
    Matrix.posSemidefRpow_mul_posSemidefRpow hpd.posSemidef 1 s]

/-! ### 2. Monotonicity of $\mathcal{C}(w)$ and $\mathcal{E}(w)$ along the Fractional Flow -/

/-- Exact time derivative of $\mathcal{C}(w(t))$ along the fractional combinatorial Calabi flow:
$\frac{d}{dt}\mathcal{C}(w(t)) = -(K - \bar{K})^\top (-\Delta)^{1 + s}(K - \bar{K}) \le 0$,
strictly negative whenever $K(w(t)) \ne \bar{K}$. -/
theorem hasDerivWithinAt_calabiEnergy_along_fccf {s : ℝ} {l_tilde : T.RedEdge → ℝ}
    {kbar w₀ : EuclideanSpace ℝ T.BoundaryComp} {J : Set ℝ}
    {w : ℝ → EuclideanSpace ℝ T.BoundaryComp}
    (hw : T.IsFracCalabiFlowOn s l_tilde kbar w₀ J w) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun u ↦ T.calabiEnergy l_tilde kbar (w u))
      (dotProduct (T.scaledCurvature l_tilde (w t) - kbar).ofLp
        (T.fracLaplacian (1 + s) l_tilde (w t) *ᵥ
          (T.scaledCurvature l_tilde (w t) - kbar).ofLp)) J t ∧
    dotProduct (T.scaledCurvature l_tilde (w t) - kbar).ofLp
      (T.fracLaplacian (1 + s) l_tilde (w t) *ᵥ
        (T.scaledCurvature l_tilde (w t) - kbar).ofLp) ≤ 0 ∧
    (T.scaledCurvature l_tilde (w t) ≠ kbar →
      dotProduct (T.scaledCurvature l_tilde (w t) - kbar).ofLp
        (T.fracLaplacian (1 + s) l_tilde (w t) *ᵥ
          (T.scaledCurvature l_tilde (w t) - kbar).ofLp) < 0) := by
  have hwt := (hw.2 t ht).1
  have hdw := (hw.2 t ht).2
  have hcomp := (T.hasFDerivAt_calabiEnergy kbar hwt).comp_hasDerivWithinAt t hdw
  set x : T.BoundaryComp → ℝ := (T.scaledCurvature l_tilde (w t) - kbar).ofLp
  have hval :
      (innerSL ℝ (T.discreteLaplacianCLM l_tilde (w t) (T.scaledCurvature l_tilde (w t) - kbar)))
        (T.fracCalabiVectorField s l_tilde kbar (w t)) =
      dotProduct x (T.fracLaplacian (1 + s) l_tilde (w t) *ᵥ x) := by
    rw [fracCalabiVectorField_eq_neg_mulVec, innerSL_apply_apply, inner_neg_right]
    have hinner :
        inner ℝ (T.discreteLaplacianCLM l_tilde (w t) (T.scaledCurvature l_tilde (w t) - kbar))
          (T.fracLaplacianCLM s l_tilde (w t) (T.scaledCurvature l_tilde (w t) - kbar)) =
        dotProduct (T.discreteLaplacian l_tilde (w t) *ᵥ x)
          (T.fracLaplacian s l_tilde (w t) *ᵥ x) := by
      simp only [PiLp.inner_apply, discreteLaplacianCLM_apply, fracLaplacianCLM_apply,
        RCLike.inner_apply, conj_trivial, dotProduct, x]
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hcomm_mat :
        T.fracLaplacian s l_tilde (w t) * T.discreteLaplacian l_tilde (w t) =
          -T.fracLaplacian (1 + s) l_tilde (w t) := by
      have htr : (T.discreteLaplacian l_tilde (w t) * T.fracLaplacian s l_tilde (w t))ᵀ =
          (-T.fracLaplacian (1 + s) l_tilde (w t))ᵀ :=
        congrArg Matrix.transpose (T.discreteLaplacian_mul_fracLaplacian s hwt)
      rw [Matrix.transpose_mul, Matrix.transpose_neg,
        (T.discreteLaplacian_isSymm l_tilde (w t)).eq,
        (T.fracLaplacian_isSymm s l_tilde (w t)).eq,
        (T.fracLaplacian_isSymm (1 + s) l_tilde (w t)).eq] at htr
      exact htr
    rw [hinner, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (T.fracLaplacian_isSymm s l_tilde (w t)).eq, Matrix.mulVec_mulVec, hcomm_mat,
      dotProduct_comm, Matrix.neg_mulVec, dotProduct_neg, neg_neg]
  have hpd := T.neg_fracLaplacian_posDef (1 + s) hwt
  have hnonpos : dotProduct x (T.fracLaplacian (1 + s) l_tilde (w t) *ᵥ x) ≤ 0 := by
    have hnn := hpd.posSemidef.dotProduct_mulVec_nonneg x
    rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg] at hnn
    linarith
  refine ⟨hval ▸ hcomp, hnonpos, fun hne ↦ ?_⟩
  have hx_ne : x ≠ 0 := fun h0 ↦
    hne (sub_eq_zero.mp ((EuclideanSpace.equiv T.BoundaryComp ℝ).injective h0))
  have hpos := hpd.dotProduct_mulVec_pos hx_ne
  rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg] at hpos
  linarith

/-- **Monotonicity of the combinatorial Calabi energy along the fractional flow**: for any
$s \in \mathbb{R}$, $\mathcal{C}(w(t))$ is nonincreasing along any solution of the fractional
combinatorial Calabi flow of order $2s$ on a convex interval $J$. -/
theorem antitoneOn_calabiEnergy_along_fccf {s : ℝ} {l_tilde : T.RedEdge → ℝ}
    {kbar w₀ : EuclideanSpace ℝ T.BoundaryComp} {J : Set ℝ} (hJ : Convex ℝ J)
    {w : ℝ → EuclideanSpace ℝ T.BoundaryComp} (hw : T.IsFracCalabiFlowOn s l_tilde kbar w₀ J w) :
    AntitoneOn (fun t ↦ T.calabiEnergy l_tilde kbar (w t)) J := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos hJ
    (fun t ht ↦ (T.hasDerivWithinAt_calabiEnergy_along_fccf hw ht).1.continuousWithinAt)
    (fun t ht ↦ (T.hasDerivWithinAt_calabiEnergy_along_fccf hw
      (interior_subset ht)).1.mono interior_subset)
    (fun t ht ↦ (T.hasDerivWithinAt_calabiEnergy_along_fccf hw (interior_subset ht)).2.1)

/-- Exact time derivative of $\mathcal{E}(w(t))$ along the fractional combinatorial Calabi flow:
$\frac{d}{dt}\mathcal{E}(w(t)) = (K - \bar{K})^\top \Delta^s (K - \bar{K}) \le 0$. -/
theorem hasDerivWithinAt_energyFunctional_along_fccf {s : ℝ} {l_tilde : T.RedEdge → ℝ}
    (hl : T.IsDiscreteMetric l_tilde) {kbar w₀ : EuclideanSpace ℝ T.BoundaryComp} {J : Set ℝ}
    {w : ℝ → EuclideanSpace ℝ T.BoundaryComp} (hw : T.IsFracCalabiFlowOn s l_tilde kbar w₀ J w)
    {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun u ↦ T.energyFunctional l_tilde kbar (w u))
      (dotProduct (T.scaledCurvature l_tilde (w t) - kbar).ofLp
        (T.fracLaplacian s l_tilde (w t) *ᵥ (T.scaledCurvature l_tilde (w t) - kbar).ofLp))
      J t ∧
    dotProduct (T.scaledCurvature l_tilde (w t) - kbar).ofLp
      (T.fracLaplacian s l_tilde (w t) *ᵥ (T.scaledCurvature l_tilde (w t) - kbar).ofLp) ≤ 0 := by
  have hwt := (hw.2 t ht).1
  have hdw := (hw.2 t ht).2
  have hcomp := (T.hasFDerivAt_energyFunctional hl kbar hwt).comp_hasDerivWithinAt t hdw
  have hval :
      T.energyFunctionalDeriv l_tilde kbar (w t) (T.fracCalabiVectorField s l_tilde kbar (w t)) =
      dotProduct (T.scaledCurvature l_tilde (w t) - kbar).ofLp
        (T.fracLaplacian s l_tilde (w t) *ᵥ (T.scaledCurvature l_tilde (w t) - kbar).ofLp) := by
    rw [T.energyFunctionalDeriv_apply, fracCalabiVectorField_eq_neg_mulVec]
    simp only [PiLp.neg_apply, fracLaplacianCLM_apply, mul_neg, Finset.sum_neg_distrib, neg_neg,
      dotProduct, PiLp.sub_apply]
  have hnonpos : dotProduct (T.scaledCurvature l_tilde (w t) - kbar).ofLp
      (T.fracLaplacian s l_tilde (w t) *ᵥ (T.scaledCurvature l_tilde (w t) - kbar).ofLp) ≤ 0 := by
    have hnn := (T.neg_fracLaplacian_posDef s hwt).posSemidef.dotProduct_mulVec_nonneg
      (T.scaledCurvature l_tilde (w t) - kbar).ofLp
    rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg] at hnn
    linarith
  exact ⟨hval ▸ hcomp, hnonpos⟩

/-- **Monotonicity of the energy functional $\mathcal{E}$ along the fractional flow**: for any
$s \in \mathbb{R}$, $\mathcal{E}(w(t))$ is nonincreasing along any solution of the fractional
combinatorial Calabi flow of order $2s$ on a convex interval $J$. -/
theorem antitoneOn_energyFunctional_along_fccf {s : ℝ} {l_tilde : T.RedEdge → ℝ}
    (hl : T.IsDiscreteMetric l_tilde) {kbar w₀ : EuclideanSpace ℝ T.BoundaryComp} {J : Set ℝ}
    (hJ : Convex ℝ J) {w : ℝ → EuclideanSpace ℝ T.BoundaryComp}
    (hw : T.IsFracCalabiFlowOn s l_tilde kbar w₀ J w) :
    AntitoneOn (fun t ↦ T.energyFunctional l_tilde kbar (w t)) J := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos hJ
    (fun t ht ↦ (T.hasDerivWithinAt_energyFunctional_along_fccf hl hw ht).1.continuousWithinAt)
    (fun t ht ↦ (T.hasDerivWithinAt_energyFunctional_along_fccf hl hw
      (interior_subset ht)).1.mono interior_subset)
    (fun t ht ↦ (T.hasDerivWithinAt_energyFunctional_along_fccf hl hw (interior_subset ht)).2)

/-! ### 3. Long-Time Behavior, Boundedness, Boundary Barrier, and Compact Trapping -/

/-- **Limit-point characterization along the fractional combinatorial Calabi flow**: for any
$s \in \mathbb{R}$, if a global forward solution $w(t)$ converges to
$\bar{w} \in \mathcal{W}(\tilde{l})$ as $t \to +\infty$, then $K(\bar{w}) = \bar{K}$. -/
theorem scaledCurvature_eq_of_tendsto_fccf {s : ℝ} {l_tilde : T.RedEdge → ℝ}
    {kbar w₀ wbar : EuclideanSpace ℝ T.BoundaryComp}
    {w : ℝ → EuclideanSpace ℝ T.BoundaryComp}
    (hw : T.IsFracCalabiFlow s l_tilde kbar w₀ w)
    (hwbar : wbar ∈ T.admissibleSpace l_tilde)
    (hlim : Tendsto w atTop (𝓝 wbar)) :
    T.scaledCurvature l_tilde wbar = kbar := by
  let g : ℝ → ℝ := fun t ↦ T.calabiEnergy l_tilde kbar (w t)
  let F : EuclideanSpace ℝ T.BoundaryComp → ℝ := fun u ↦
    dotProduct (T.scaledCurvature l_tilde u - kbar).ofLp
      (T.fracLaplacian (1 + s) l_tilde u *ᵥ (T.scaledCurvature l_tilde u - kbar).ofLp)
  let g' : ℝ → ℝ := fun t ↦ F (w t)
  have hg_cont : ContinuousOn g (Ici 0) :=
    fun t ht ↦ (T.hasDerivWithinAt_calabiEnergy_along_fccf hw ht).1.continuousWithinAt
  have hg_lim : Tendsto g atTop (𝓝 (T.calabiEnergy l_tilde kbar wbar)) :=
    ((T.contDiffOn_calabiEnergy l_tilde kbar).continuousOn.continuousAt
      ((T.isOpen_admissibleSpace l_tilde).mem_nhds hwbar)).tendsto.comp hlim
  have hdiff_lim : Tendsto (fun n : ℕ ↦ g ((n : ℝ) + 1) - g (n : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ g ((n : ℝ) + 1)) atTop
        (𝓝 (T.calabiEnergy l_tilde kbar wbar)) :=
      hg_lim.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun n : ℕ ↦ g (n : ℝ)) atTop
        (𝓝 (T.calabiEnergy l_tilde kbar wbar)) :=
      hg_lim.comp tendsto_natCast_atTop_atTop
    simpa using h1.sub h2
  have hmvt : ∀ n : ℕ, ∃ ξ ∈ Ioo (n : ℝ) ((n : ℝ) + 1), g' ξ = g ((n : ℝ) + 1) - g (n : ℝ) := by
    intro n
    have hlt : (n : ℝ) < (n : ℝ) + 1 := by linarith
    have hsub_icc : Icc (n : ℝ) ((n : ℝ) + 1) ⊆ Ici (0 : ℝ) := fun t ht ↦
      le_trans (Nat.cast_nonneg n) ht.1
    have hsub_ioo : Ioo (n : ℝ) ((n : ℝ) + 1) ⊆ Ici (0 : ℝ) := fun t ht ↦
      le_trans (Nat.cast_nonneg n) ht.1.le
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope g g' hlt (hg_cont.mono hsub_icc)
      fun t ht ↦ by
        have hd := (T.hasDerivWithinAt_calabiEnergy_along_fccf hw (hsub_ioo ht)).1
        exact hd.hasDerivAt (Ici_mem_nhds (lt_of_le_of_lt (Nat.cast_nonneg n) ht.1))
    refine ⟨ξ, hξ_mem, ?_⟩
    have hden : ((n : ℝ) + 1) - (n : ℝ) = 1 := by ring
    rw [hden, div_one] at hξ_eq
    exact hξ_eq
  choose ξ hξ_mem hξ_eq using hmvt
  have hξ_top : Tendsto ξ atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hξ_mem n).1.le) tendsto_natCast_atTop_atTop
  have hF_cont : ContinuousAt F wbar := by
    have hK_cont : ContinuousOn (fun u ↦ T.scaledCurvature l_tilde u - kbar)
        (T.admissibleSpace l_tilde) :=
      (T.contDiffOn_scaledCurvature l_tilde).continuousOn.sub continuousOn_const
    have hV_cont : ContinuousOn (fun u ↦
        T.fracLaplacianCLM (1 + s) l_tilde u (T.scaledCurvature l_tilde u - kbar))
        (T.admissibleSpace l_tilde) :=
      (T.contDiffOn_fracLaplacian_mulVec (1 + s) l_tilde
        ((T.contDiffOn_scaledCurvature l_tilde).sub contDiffOn_const)).continuousOn
    have hinner_cont : ContinuousOn
        (fun u ↦ inner ℝ (T.scaledCurvature l_tilde u - kbar)
          (T.fracLaplacianCLM (1 + s) l_tilde u (T.scaledCurvature l_tilde u - kbar)))
        (T.admissibleSpace l_tilde) :=
      hK_cont.inner hV_cont
    have hEq : F = fun u ↦ inner ℝ (T.scaledCurvature l_tilde u - kbar)
        (T.fracLaplacianCLM (1 + s) l_tilde u (T.scaledCurvature l_tilde u - kbar)) := by
      ext u
      simp only [F, PiLp.inner_apply, fracLaplacianCLM_apply, RCLike.inner_apply, conj_trivial,
        dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hEq]
    exact hinner_cont.continuousAt ((T.isOpen_admissibleSpace l_tilde).mem_nhds hwbar)
  have hlim1 : Tendsto (fun n : ℕ ↦ g' (ξ n)) atTop (𝓝 (F wbar)) :=
    hF_cont.tendsto.comp (hlim.comp hξ_top)
  have hlim2 : Tendsto (fun n : ℕ ↦ g' (ξ n)) atTop (𝓝 0) := by
    simpa [hξ_eq] using hdiff_lim
  have hF0 : F wbar = 0 := tendsto_nhds_unique hlim1 hlim2
  by_contra hne
  have hsub_ne : (T.scaledCurvature l_tilde wbar - kbar).ofLp ≠ 0 := fun h0 ↦
    hne (sub_eq_zero.mp ((EuclideanSpace.equiv T.BoundaryComp ℝ).injective h0))
  have hpos := (T.neg_fracLaplacian_posDef (1 + s) hwbar).dotProduct_mulVec_pos hsub_ne
  rw [Matrix.neg_mulVec, dotProduct_neg] at hpos
  change -F wbar > 0 at hpos
  linarith

/-- **Uniform norm bound along the fractional combinatorial Calabi flow**: for any exponent
$s \in \mathbb{R}$, discrete hyperbolic metric $\tilde{l}$, positive $\bar{K} \in
\mathbb{R}^B_{>0}$, and initial vector $w_0 \in \mathbb{R}^B$, there exists $R \ge 0$
(independent of $J$) such that every solution on a convex interval $J \subseteq [0, \infty)$
containing $0$ satisfies $\|w(t)\| \le R$ for all $t \in J$. -/
theorem exists_norm_bound_along_fccf (s : ℝ) {l_tilde : T.RedEdge → ℝ}
    (hl : T.IsDiscreteMetric l_tilde) {kbar : EuclideanSpace ℝ T.BoundaryComp}
    (hkbar : kbar ∈ T.posCurvatureSpace) (w₀ : EuclideanSpace ℝ T.BoundaryComp) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (J : Set ℝ) (w : ℝ → EuclideanSpace ℝ T.BoundaryComp),
      Convex ℝ J → (0 : ℝ) ∈ J → J ⊆ Ici (0 : ℝ) →
      T.IsFracCalabiFlowOn s l_tilde kbar w₀ J w →
      ∀ t ∈ J, ‖w t‖ ≤ R := by
  obtain ⟨wbar, ⟨hwbar_mem, hwbar_eq⟩, -⟩ := T.existsUnique_scaledCurvature_eq hl hkbar
  have hbdd := T.isBounded_sublevel_energyFunctional hl hwbar_mem hwbar_eq
    (T.energyFunctional l_tilde kbar w₀)
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ T.BoundaryComp)
  refine ⟨max R 0, le_max_right R 0, fun J w hJ h0J hJIci hw t ht ↦ ?_⟩
  have hE_le : T.energyFunctional l_tilde kbar (w t) ≤ T.energyFunctional l_tilde kbar w₀ := by
    have hanti := T.antitoneOn_energyFunctional_along_fccf hl hJ hw
    simpa [hw.1] using hanti h0J ht (hJIci ht)
  have hmem : w t ∈ {u ∈ T.admissibleSpace l_tilde |
      T.energyFunctional l_tilde kbar u ≤ T.energyFunctional l_tilde kbar w₀} :=
    ⟨(hw.2 t ht).1, hE_le⟩
  have hball := hR hmem
  rw [Metric.mem_closedBall, dist_zero_right] at hball
  exact hball.trans (le_max_left R 0)

/-- **Trajectory boundedness along the fractional combinatorial Calabi flow**: for any
$s \in \mathbb{R}$, discrete hyperbolic metric $\tilde{l}$, and positive
$\bar{K} \in \mathbb{R}^B_{>0}$, along any solution $w$ on a convex interval
$J \subseteq [0, \infty)$ containing $0$, the trajectory image `w '' J` is bounded in
$\mathbb{R}^B$. -/
theorem isBounded_range_fccf {s : ℝ} {l_tilde : T.RedEdge → ℝ} (hl : T.IsDiscreteMetric l_tilde)
    {kbar w₀ : EuclideanSpace ℝ T.BoundaryComp} (hkbar : kbar ∈ T.posCurvatureSpace)
    {J : Set ℝ} (hJ : Convex ℝ J) (h0J : (0 : ℝ) ∈ J) (hJIci : J ⊆ Ici (0 : ℝ))
    {w : ℝ → EuclideanSpace ℝ T.BoundaryComp} (hw : T.IsFracCalabiFlowOn s l_tilde kbar w₀ J w) :
    Bornology.IsBounded (w '' J) := by
  obtain ⟨R, -, hR⟩ := T.exists_norm_bound_along_fccf s hl hkbar w₀
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ T.BoundaryComp)]
  exact ⟨R, fun y ⟨t, ht, hyt⟩ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, ← hyt]
    exact hR J w hJ h0J hJIci hw t ht⟩

/-- **Boundary-distance barrier along the fractional combinatorial Calabi flow**: for any
discrete hyperbolic metric $\tilde{l}$, any target vector $\bar{K} \in \mathbb{R}^B$ (not
necessarily positive), and any initial vector $w_0 \in \mathbb{R}^B$, there exists
$\epsilon = \epsilon(w_0, \bar{K}, \tilde{l}) > 0$ (independent of $s$) such that along every
solution of order $2s$ on a convex interval $J \subseteq [0, \infty)$ containing $0$:
1. for every interior edge $e$, $-\ln\cosh(\tilde{l}_e/2) + 2\epsilon \le w_i(t) + w_j(t)$;
2. $d(w(t), \partial \mathcal{W}(\tilde{l})) \ge \epsilon$, so
   $w(t) \notin \mathcal{W}_\epsilon$. -/
theorem exists_pos_le_infDist_frontier_along_fccf {l_tilde : T.RedEdge → ℝ}
    (hl : T.IsDiscreteMetric l_tilde) (kbar w₀ : EuclideanSpace ℝ T.BoundaryComp) :
    ∃ ε > 0, ∀ (s : ℝ) (J : Set ℝ) (w : ℝ → EuclideanSpace ℝ T.BoundaryComp),
      Convex ℝ J → (0 : ℝ) ∈ J → J ⊆ Ici (0 : ℝ) →
      T.IsFracCalabiFlowOn s l_tilde kbar w₀ J w →
      ∀ t ∈ J,
        (∀ e : T.RedEdge, -Real.log (Real.cosh (l_tilde e / 2)) + 2 * ε ≤ T.edgeWeight (w t) e) ∧
        ε ≤ Metric.infDist (w t) (frontier (T.admissibleSpace l_tilde)) := by
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun i : T.BoundaryComp ↦ |kbar i| + Real.sqrt (2 * T.calabiEnergy l_tilde kbar w₀))
  have hM_ge : ∀ i : T.BoundaryComp,
      |kbar i| + Real.sqrt (2 * T.calabiEnergy l_tilde kbar w₀) ≤ M := fun i ↦
    Finset.le_sup'
      (f := fun j : T.BoundaryComp ↦ |kbar j| + Real.sqrt (2 * T.calabiEnergy l_tilde kbar w₀))
      (Finset.mem_univ i)
  have hM_each : ∀ e : T.RedEdge, ∃ δ > 0,
      ∀ u ∈ T.admissibleSpace l_tilde,
        T.edgeWeight u e < -Real.log (Real.cosh (l_tilde e / 2)) + 2 * δ →
        ∀ i ∈ T.edgeEnds e, M < T.scaledCurvature l_tilde u i := by
    intro e
    obtain ⟨δ', hδ'_pos, hδ'⟩ := T.exists_pos_lt_scaledCurvature_of_edgeWeight_lt hl e M
    refine ⟨δ' / 2, half_pos hδ'_pos, fun u hu hlt i hi ↦ hδ' u hu (by linarith) i hi⟩
  choose δe hδe_pos hδe using hM_each
  set ε₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δe
  have hε₀_pos : 0 < ε₀ := (Finset.lt_inf'_iff _).mpr fun e _ ↦ hδe_pos e
  refine ⟨ε₀, hε₀_pos, fun s J w hJ h0J hJIci hw t ht ↦ ?_⟩
  have hedge : ∀ e : T.RedEdge,
      -Real.log (Real.cosh (l_tilde e / 2)) + 2 * ε₀ ≤ T.edgeWeight (w t) e := by
    intro e
    by_contra! hlt
    have hε_le : ε₀ ≤ δe e := Finset.inf'_le (f := δe) (Finset.mem_univ e)
    obtain ⟨f, k, hfk⟩ := T.exists_hexEdge_eq e
    set i : T.BoundaryComp := T.hexCorner f (DiscreteConformal.triNext k)
    have hi : i ∈ T.edgeEnds e := by rw [← hfk, T.edgeEnds_hexEdge]; simp [i]
    have hKi_gt : M < T.scaledCurvature l_tilde (w t) i :=
      hδe e (w t) (hw.2 t ht).1 (by linarith) i hi
    have hKi_pos : 0 < T.scaledCurvature l_tilde (w t) i :=
      T.scaledCurvature_pos (hw.2 t ht).1 i
    have hdiff_gt : Real.sqrt (2 * T.calabiEnergy l_tilde kbar w₀) <
        |T.scaledCurvature l_tilde (w t) i - kbar i| := by
      have htri : |T.scaledCurvature l_tilde (w t) i| - |kbar i| ≤
          |T.scaledCurvature l_tilde (w t) i - kbar i| :=
        abs_sub_abs_le_abs_sub _ _
      rw [abs_of_pos hKi_pos] at htri
      linarith [hM_ge i]
    have hC_le : T.calabiEnergy l_tilde kbar (w t) ≤ T.calabiEnergy l_tilde kbar w₀ := by
      have hanti := T.antitoneOn_calabiEnergy_along_fccf hJ hw
      simpa [hw.1] using hanti h0J ht (hJIci ht)
    have hdiff_le : |T.scaledCurvature l_tilde (w t) i - kbar i| ≤
        Real.sqrt (2 * T.calabiEnergy l_tilde kbar w₀) :=
      (T.abs_sub_le_sqrt_two_mul_calabiEnergy l_tilde kbar (w t) i).trans
        (Real.sqrt_le_sqrt (by linarith))
    linarith
  refine ⟨hedge, ?_⟩
  by_contra! hdist_lt
  obtain ⟨e, he_lt⟩ := T.exists_edgeWeight_lt_of_infDist_lt hl hdist_lt
  linarith [hedge e]

/-- **Compact trapping along the fractional combinatorial Calabi flow**: for any exponent
$s \in \mathbb{R}$, discrete hyperbolic metric $\tilde{l}$, positive
$\bar{K} \in \mathbb{R}^B_{>0}$, and initial vector $w_0 \in \mathbb{R}^B$, there exists a compact
subset $\Omega \subset \mathcal{W}(\tilde{l})$ containing every solution $w(t)$ of order $2s$ on
any convex interval $J \subseteq [0, \infty)$ with $0 \in J$. -/
theorem exists_compact_trapping_fccf (s : ℝ) {l_tilde : T.RedEdge → ℝ}
    (hl : T.IsDiscreteMetric l_tilde) {kbar : EuclideanSpace ℝ T.BoundaryComp}
    (hkbar : kbar ∈ T.posCurvatureSpace) (w₀ : EuclideanSpace ℝ T.BoundaryComp) :
    ∃ Ω : Set (EuclideanSpace ℝ T.BoundaryComp),
      IsCompact Ω ∧ Ω ⊆ T.admissibleSpace l_tilde ∧
      ∀ (J : Set ℝ) (w : ℝ → EuclideanSpace ℝ T.BoundaryComp),
        Convex ℝ J → (0 : ℝ) ∈ J → J ⊆ Ici (0 : ℝ) →
        T.IsFracCalabiFlowOn s l_tilde kbar w₀ J w →
        ∀ t ∈ J, w t ∈ Ω := by
  obtain ⟨R, -, hR⟩ := T.exists_norm_bound_along_fccf s hl hkbar w₀
  obtain ⟨ε, hε_pos, hε⟩ := T.exists_pos_le_infDist_frontier_along_fccf hl kbar w₀
  let Ω : Set (EuclideanSpace ℝ T.BoundaryComp) :=
    {u | ‖u‖ ≤ R ∧ ∀ e : T.RedEdge,
      -Real.log (Real.cosh (l_tilde e / 2)) + 2 * ε ≤ T.edgeWeight u e}
  obtain ⟨hΩ_comp, hΩ_sub⟩ := T.isCompact_trappingBox l_tilde R (by linarith : 0 < 2 * ε)
  refine ⟨Ω, hΩ_comp, hΩ_sub, fun J w hJ h0J hJIci hw t ht ↦
    ⟨hR J w hJ h0J hJIci hw t ht, (hε s J w hJ h0J hJIci hw t ht).1⟩⟩

/-- **Long-time existence and uniqueness for the fractional combinatorial Calabi flow**: for any
exponent $s \in \mathbb{R}$, discrete hyperbolic metric $\tilde{l}$, positive boundary curvature
$\bar{K} \in \mathbb{R}^B_{>0}$, and admissible initial conformal factor
$w_0 \in \mathcal{W}(\tilde{l})$, there exists a unique global forward solution
$w : [0, \infty) \to \mathcal{W}(\tilde{l})$ to the fractional combinatorial Calabi flow of order
$2s$, which stays in a compact subset $\Omega \subset \mathcal{W}(\tilde{l})$. -/
theorem existsUnique_global_fccf (s : ℝ) {l_tilde : T.RedEdge → ℝ}
    (hl : T.IsDiscreteMetric l_tilde) {kbar w₀ : EuclideanSpace ℝ T.BoundaryComp}
    (hkbar : kbar ∈ T.posCurvatureSpace) (hw₀ : w₀ ∈ T.admissibleSpace l_tilde) :
    ∃ Ω : Set (EuclideanSpace ℝ T.BoundaryComp),
      IsCompact Ω ∧ Ω ⊆ T.admissibleSpace l_tilde ∧
      ∃ w : ℝ → EuclideanSpace ℝ T.BoundaryComp,
        T.IsFracCalabiFlow s l_tilde kbar w₀ w ∧
        (∀ t ∈ Ici (0 : ℝ),
          w t ∈ Ω ∧ HasDerivAt w (T.fracCalabiVectorField s l_tilde kbar (w t)) t) ∧
        ∀ w' : ℝ → EuclideanSpace ℝ T.BoundaryComp,
          T.IsFracCalabiFlow s l_tilde kbar w₀ w' → EqOn w' w (Ici 0) := by
  obtain ⟨Ω, hΩ_comp, hΩ_sub, hΩ_trap⟩ := T.exists_compact_trapping_fccf s hl hkbar w₀
  have hv_c1 : ContDiffOn ℝ 1 (T.fracCalabiVectorField s l_tilde kbar)
      (T.admissibleSpace l_tilde) :=
    (T.contDiffOn_fracCalabiVectorField s l_tilde kbar).of_le (by simp)
  have htrap_Ico : ∀ (Tmax : ℝ) (γ : ℝ → EuclideanSpace ℝ T.BoundaryComp),
      0 < Tmax → γ 0 = w₀ →
      (∀ t ∈ Ico 0 Tmax, γ t ∈ T.admissibleSpace l_tilde ∧
        HasDerivWithinAt γ (T.fracCalabiVectorField s l_tilde kbar (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 Tmax, γ t ∈ Ω := by
    intro Tmax γ hTpos hγ0 hγ
    refine hΩ_trap (Ico 0 Tmax) γ (convex_Ico 0 Tmax) ⟨le_rfl, hTpos⟩ Ico_subset_Ici_self
      ⟨hγ0, fun t ht ↦ ⟨(hγ t ht).1, (hγ t ht).2.mono Ico_subset_Ici_self⟩⟩
  obtain ⟨w, hw0, hw_sol, hw_uniq⟩ := ODE.existsUnique_globalForward_of_compactTrapping
    (T.isOpen_admissibleSpace l_tilde) hv_c1 hw₀ hΩ_comp hΩ_sub htrap_Ico
  refine ⟨Ω, hΩ_comp, hΩ_sub, w,
    ⟨hw0, fun t ht ↦ ⟨(hw_sol t ht).1, (hw_sol t ht).2.2.hasDerivWithinAt⟩⟩,
    fun t ht ↦ ⟨(hw_sol t ht).2.1, (hw_sol t ht).2.2⟩,
    fun w' hw' ↦ hw_uniq w' hw'.1 hw'.2⟩

/-! ### 4. Spectral Gap for $-\Delta^{1+s}$ and Theorem `\label{main theorem on FCCF}` -/

/-- Uniform positive lower bound on the quadratic form $x^\top (-\Delta^r(w)) x$ over any compact
subset $\Omega \subset \mathcal{W}(\tilde{l})$ for arbitrary $r \in \mathbb{R}$. -/
theorem exists_spectralGap_fracLaplacian (r : ℝ) {l_tilde : T.RedEdge → ℝ}
    {Ω : Set (EuclideanSpace ℝ T.BoundaryComp)} (hΩ : IsCompact Ω)
    (hΩ_sub : Ω ⊆ T.admissibleSpace l_tilde) :
    ∃ μ > 0, ∀ w ∈ Ω, ∀ x : EuclideanSpace ℝ T.BoundaryComp,
      μ * ‖x‖ ^ 2 ≤ dotProduct x.ofLp ((-T.fracLaplacian r l_tilde w) *ᵥ x.ofLp) := by
  by_cases hΩ_ne : Ω.Nonempty
  · let S : Set (EuclideanSpace ℝ T.BoundaryComp) := Metric.sphere 0 1
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    have hS_ne : S.Nonempty := by
      let i₀ : T.BoundaryComp := Classical.arbitrary T.BoundaryComp
      refine ⟨EuclideanSpace.single i₀ (1 : ℝ), ?_⟩
      simp [S]
    let q : EuclideanSpace ℝ T.BoundaryComp × EuclideanSpace ℝ T.BoundaryComp → ℝ :=
      fun p ↦ dotProduct p.2.ofLp ((-T.fracLaplacian r l_tilde p.1) *ᵥ p.2.ofLp)
    have hq_cont : ContinuousOn q (Ω ×ˢ S) := by
      have hterm : ∀ i j : T.BoundaryComp, ContinuousOn
          (fun p : EuclideanSpace ℝ T.BoundaryComp × EuclideanSpace ℝ T.BoundaryComp ↦
            p.2 i * (-T.fracLaplacian r l_tilde p.1 i j * p.2 j)) (Ω ×ˢ S) := by
        intro i j
        have h1 : ContinuousOn (fun p : EuclideanSpace ℝ T.BoundaryComp ×
            EuclideanSpace ℝ T.BoundaryComp ↦ p.2 i) (Ω ×ˢ S) :=
          ((EuclideanSpace.proj i).continuous.comp continuous_snd).continuousOn
        have h2 : ContinuousOn (fun p : EuclideanSpace ℝ T.BoundaryComp ×
            EuclideanSpace ℝ T.BoundaryComp ↦ -T.fracLaplacian r l_tilde p.1 i j) (Ω ×ˢ S) :=
          ((T.contDiffOn_fracLaplacian_apply r l_tilde i j).neg.continuousOn).comp
            continuous_fst.continuousOn (fun p hp ↦ hΩ_sub hp.1)
        have h3 : ContinuousOn (fun p : EuclideanSpace ℝ T.BoundaryComp ×
            EuclideanSpace ℝ T.BoundaryComp ↦ p.2 j) (Ω ×ˢ S) :=
          ((EuclideanSpace.proj j).continuous.comp continuous_snd).continuousOn
        exact h1.mul (h2.mul h3)
      have hinner : ∀ i : T.BoundaryComp, ContinuousOn
          (fun p : EuclideanSpace ℝ T.BoundaryComp × EuclideanSpace ℝ T.BoundaryComp ↦
            ∑ j : T.BoundaryComp,
              p.2 i * (-T.fracLaplacian r l_tilde p.1 i j * p.2 j)) (Ω ×ˢ S) := by
        intro i
        have hrec : ∀ t : Finset T.BoundaryComp, ContinuousOn
            (fun p : EuclideanSpace ℝ T.BoundaryComp × EuclideanSpace ℝ T.BoundaryComp ↦
              ∑ j ∈ t, p.2 i * (-T.fracLaplacian r l_tilde p.1 i j * p.2 j)) (Ω ×ˢ S) := by
          intro t
          induction t using Finset.induction_on with
          | empty => simpa using continuousOn_const
          | @insert j t hj ht =>
            exact ((hterm i j).add ht).congr fun p _ ↦ by simp [Finset.sum_insert hj]
        exact hrec Finset.univ
      have hsum : ContinuousOn
          (fun p : EuclideanSpace ℝ T.BoundaryComp × EuclideanSpace ℝ T.BoundaryComp ↦
            ∑ i : T.BoundaryComp, ∑ j : T.BoundaryComp,
              p.2 i * (-T.fracLaplacian r l_tilde p.1 i j * p.2 j)) (Ω ×ˢ S) := by
        have hrec : ∀ t : Finset T.BoundaryComp, ContinuousOn
            (fun p : EuclideanSpace ℝ T.BoundaryComp × EuclideanSpace ℝ T.BoundaryComp ↦
              ∑ i ∈ t, ∑ j : T.BoundaryComp,
                p.2 i * (-T.fracLaplacian r l_tilde p.1 i j * p.2 j)) (Ω ×ˢ S) := by
          intro t
          induction t using Finset.induction_on with
          | empty => simpa using continuousOn_const
          | @insert i t hi ht =>
            exact ((hinner i).add ht).congr fun p _ ↦ by simp [Finset.sum_insert hi]
        exact hrec Finset.univ
      refine hsum.congr fun p _ ↦ ?_
      simp only [q, dotProduct, Matrix.mulVec, Matrix.neg_apply, Finset.mul_sum]
    obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := (hΩ.prod hS_comp).exists_isMinOn (hΩ_ne.prod hS_ne) hq_cont
    have hμ_pos : 0 < q p₀ := by
      have hx_ne : p₀.2.ofLp ≠ 0 := by
        intro h0
        have hn : ‖p₀.2‖ = 1 := by simpa [S, Metric.mem_sphere] using hp₀_mem.2
        have h2 : p₀.2 = 0 := (EuclideanSpace.equiv T.BoundaryComp ℝ).injective h0
        simp [h2] at hn
      exact (T.neg_fracLaplacian_posDef r (hΩ_sub hp₀_mem.1)).dotProduct_mulVec_pos hx_ne
    refine ⟨q p₀, hμ_pos, fun w hw x ↦ ?_⟩
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hxn_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let u : EuclideanSpace ℝ T.BoundaryComp := ‖x‖⁻¹ • x
      have huS : u ∈ S := by
        simp only [S, Metric.mem_sphere, dist_zero_right, u, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hxn_pos), inv_mul_cancel₀ hxn_pos.ne']
      have hmin : q p₀ ≤ q (w, u) := hp₀_min ⟨hw, huS⟩
      have hscale : dotProduct x.ofLp ((-T.fracLaplacian r l_tilde w) *ᵥ x.ofLp) =
          ‖x‖ ^ 2 * q (w, u) := by
        have hx_eq : x.ofLp = ‖x‖ • u.ofLp := by
          ext i
          simp only [u, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [hxn_pos.ne']
        rw [hx_eq, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        dsimp only [q]
        ring
      rw [hscale]
      nlinarith [sq_nonneg ‖x‖]
  · refine ⟨1, zero_lt_one, fun w hw _ ↦ (hΩ_ne ⟨w, hw⟩).elim⟩

/-- **Long-time existence and exponential convergence of the fractional combinatorial Calabi
flow**: for any ideally triangulated surface with boundary $(\Sigma, \mathcal{T})$, exponent
$s \in \mathbb{R}$, discrete hyperbolic metric $\tilde{l} \in \mathbb{R}^E_{>0}$, prescribed
positive boundary curvature $\bar{K} \in \mathbb{R}^B_{>0}$, and initial conformal factor
$w_0 \in \mathcal{W}(\tilde{l})$:
1. there exists a unique global forward solution $w : [0, \infty) \to \mathcal{W}(\tilde{l})$ to
   the fractional combinatorial Calabi flow of order $2s$ staying in a compact subset
   $\Omega \subset \mathcal{W}(\tilde{l})$;
2. letting $\bar{w} \in \mathcal{W}(\tilde{l})$ be the unique conformal factor with
   $K(\bar{w}) = \bar{K}$, there exist positive constants $C, \lambda > 0$ such that
   $\mathcal{C}(w(t)) \le e^{-2\lambda t} \mathcal{C}(w_0)$ and
   $\|w(t) - \bar{w}\| \le C e^{-\lambda t}$ for all $t \ge 0$ (hence $w(t) \to \bar{w}$
   exponentially fast). -/
theorem main_theorem_fccf (s : ℝ) {l_tilde : T.RedEdge → ℝ} (hl : T.IsDiscreteMetric l_tilde)
    {kbar w₀ : EuclideanSpace ℝ T.BoundaryComp} (hkbar : kbar ∈ T.posCurvatureSpace)
    (hw₀ : w₀ ∈ T.admissibleSpace l_tilde) :
    ∃ (Ω : Set (EuclideanSpace ℝ T.BoundaryComp))
      (w : ℝ → EuclideanSpace ℝ T.BoundaryComp)
      (wbar : EuclideanSpace ℝ T.BoundaryComp),
      IsCompact Ω ∧ Ω ⊆ T.admissibleSpace l_tilde ∧
      wbar ∈ T.admissibleSpace l_tilde ∧ T.scaledCurvature l_tilde wbar = kbar ∧
      T.IsFracCalabiFlow s l_tilde kbar w₀ w ∧
      (∀ t ∈ Ici (0 : ℝ),
        w t ∈ Ω ∧ HasDerivAt w (T.fracCalabiVectorField s l_tilde kbar (w t)) t) ∧
      (∀ w' : ℝ → EuclideanSpace ℝ T.BoundaryComp,
        T.IsFracCalabiFlow s l_tilde kbar w₀ w' → EqOn w' w (Ici 0)) ∧
      ∃ C > 0, ∃ lam > 0,
        (∀ t ≥ (0 : ℝ),
          T.calabiEnergy l_tilde kbar (w t) ≤
            Real.exp (-(2 * lam) * t) * T.calabiEnergy l_tilde kbar w₀ ∧
          ‖w t - wbar‖ ≤ C * Real.exp (-lam * t)) ∧
        Tendsto w atTop (𝓝 wbar) := by
  obtain ⟨Ω, hΩ_comp, hΩ_sub, w, hw_flow, hw_prop, hw_uniq⟩ :=
    T.existsUnique_global_fccf s hl hkbar hw₀
  obtain ⟨wbar, ⟨hwbar_mem, hwbar_eq⟩, -⟩ := T.existsUnique_scaledCurvature_eq hl hkbar
  obtain ⟨μ, hμ_pos, hgap⟩ := T.exists_spectralGap_fracLaplacian (1 + s) hΩ_comp hΩ_sub
  obtain ⟨L, hL_pos, hLip⟩ :=
    T.exists_lipschitz_inv_scaledCurvature_on_compact hl hΩ_comp hΩ_sub hwbar_mem
  have hC_decay : ∀ t ≥ (0 : ℝ),
      T.calabiEnergy l_tilde kbar (w t) ≤
        T.calabiEnergy l_tilde kbar w₀ * Real.exp (-(2 * μ) * t) := by
    intro t ht
    have hV_cont : ContinuousOn (fun u ↦ T.calabiEnergy l_tilde kbar (w u)) (Ici 0) :=
      fun u hu ↦ (T.hasDerivWithinAt_calabiEnergy_along_fccf hw_flow hu).1.continuousWithinAt
    have hV_deriv : ∀ u ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun τ ↦ T.calabiEnergy l_tilde kbar (w τ))
          (dotProduct (T.scaledCurvature l_tilde (w u) - kbar).ofLp
            (T.fracLaplacian (1 + s) l_tilde (w u) *ᵥ
              (T.scaledCurvature l_tilde (w u) - kbar).ofLp)) (Ici u) u :=
      fun u hu ↦ (T.hasDerivWithinAt_calabiEnergy_along_fccf hw_flow hu).1.mono
        (Ici_subset_Ici.mpr hu)
    have hV_le : ∀ u ∈ Ici (0 : ℝ),
        dotProduct (T.scaledCurvature l_tilde (w u) - kbar).ofLp
          (T.fracLaplacian (1 + s) l_tilde (w u) *ᵥ
            (T.scaledCurvature l_tilde (w u) - kbar).ofLp) ≤
        -(2 * μ) * T.calabiEnergy l_tilde kbar (w u) := by
      intro u hu
      have hg := hgap (w u) (hw_prop u hu).1 (T.scaledCurvature l_tilde (w u) - kbar)
      rw [Matrix.neg_mulVec, dotProduct_neg] at hg
      rw [T.calabiEnergy_eq_half_norm_sq]
      linarith
    have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont hV_deriv hV_le ht
    simpa [hw_flow.1, sub_zero] using hgron
  set lam : ℝ := μ
  have hlam_pos : 0 < lam := hμ_pos
  set C : ℝ := max 1 (L * Real.sqrt (2 * T.calabiEnergy l_tilde kbar w₀))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbound : ∀ t ≥ (0 : ℝ),
      T.calabiEnergy l_tilde kbar (w t) ≤
        Real.exp (-(2 * lam) * t) * T.calabiEnergy l_tilde kbar w₀ ∧
      ‖w t - wbar‖ ≤ C * Real.exp (-lam * t) := by
    intro t ht
    have hCt := hC_decay t ht
    refine ⟨by simpa [lam, mul_comm] using hCt, ?_⟩
    have hnorm_K : ‖T.scaledCurvature l_tilde (w t) - kbar‖ ≤
        Real.sqrt (2 * T.calabiEnergy l_tilde kbar w₀) * Real.exp (-lam * t) := by
      have h2C : ‖T.scaledCurvature l_tilde (w t) - kbar‖ ^ 2 ≤
          (2 * T.calabiEnergy l_tilde kbar w₀) * (Real.exp (-lam * t)) ^ 2 := by
        have h1 : 2 * T.calabiEnergy l_tilde kbar (w t) =
            ‖T.scaledCurvature l_tilde (w t) - kbar‖ ^ 2 := by
          rw [T.calabiEnergy_eq_half_norm_sq]; ring
        have hexp : Real.exp (-(2 * lam) * t) = (Real.exp (-lam * t)) ^ 2 := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [← h1, ← hexp]
        linarith
      have hsqrt := Real.sqrt_le_sqrt h2C
      rw [Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_mul (by linarith [T.calabiEnergy_nonneg l_tilde kbar w₀]),
        Real.sqrt_sq (Real.exp_pos _).le] at hsqrt
      exact hsqrt
    have hw_le : ‖w t - wbar‖ ≤ L * ‖T.scaledCurvature l_tilde (w t) - kbar‖ := by
      simpa [hwbar_eq] using hLip (w t) (hw_prop t ht).1
    calc ‖w t - wbar‖
        ≤ L * ‖T.scaledCurvature l_tilde (w t) - kbar‖ := hw_le
      _ ≤ L * (Real.sqrt (2 * T.calabiEnergy l_tilde kbar w₀) * Real.exp (-lam * t)) :=
          mul_le_mul_of_nonneg_left hnorm_K hL_pos.le
      _ = (L * Real.sqrt (2 * T.calabiEnergy l_tilde kbar w₀)) * Real.exp (-lam * t) := by ring
      _ ≤ C * Real.exp (-lam * t) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  have htend : Tendsto w atTop (𝓝 wbar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hzero : Tendsto (fun t : ℝ ↦ C * Real.exp (-lam * t)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ -lam * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam_pos) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using (hbound t ht).2
  exact ⟨Ω, w, wbar, hΩ_comp, hΩ_sub, hwbar_mem, hwbar_eq, hw_flow, hw_prop, hw_uniq,
    C, hC_pos, lam, hlam_pos, hbound, htend⟩

end IdealTriangulation

/-! ### 5. Concrete Non-Vacuity Witnesses on $\Sigma_{1,1}$ and $\Sigma_{0,3}$ -/

/-- Joint non-vacuity witness on the **one-holed torus** $\Sigma_{1,1}$ ($n = 1$, 3 self-loop red
edges, 2 hexagons, $\chi = -1$): all hypotheses of Guo's theorem, global exponential convergence
for the combinatorial Calabi flow, and global exponential convergence for the fractional
combinatorial Calabi flow (for arbitrary $s \in \mathbb{R}$) hold simultaneously for
$\tilde{l} \equiv 1$, $\bar{K} \equiv 2$, and $w_0 = 0$. -/
theorem oneHoledTorus_main_theorems_witness (s : ℝ) :
    let l_tilde : oneHoledTorus.RedEdge → ℝ := fun _ ↦ 1
    let kbar : EuclideanSpace ℝ oneHoledTorus.BoundaryComp :=
      (EuclideanSpace.equiv oneHoledTorus.BoundaryComp ℝ).symm (fun _ ↦ 2)
    let w₀ : EuclideanSpace ℝ oneHoledTorus.BoundaryComp := 0
    oneHoledTorus.IsDiscreteMetric l_tilde ∧
    kbar ∈ oneHoledTorus.posCurvatureSpace ∧
    w₀ ∈ oneHoledTorus.admissibleSpace l_tilde ∧
    (∃ w : ℝ → EuclideanSpace ℝ oneHoledTorus.BoundaryComp,
      oneHoledTorus.IsCalabiFlow l_tilde kbar w₀ w ∧
      ∃ wbar ∈ oneHoledTorus.admissibleSpace l_tilde,
        oneHoledTorus.scaledCurvature l_tilde wbar = kbar ∧ Tendsto w atTop (𝓝 wbar)) ∧
    (∃ w : ℝ → EuclideanSpace ℝ oneHoledTorus.BoundaryComp,
      oneHoledTorus.IsFracCalabiFlow s l_tilde kbar w₀ w ∧
      ∃ wbar ∈ oneHoledTorus.admissibleSpace l_tilde,
        oneHoledTorus.scaledCurvature l_tilde wbar = kbar ∧ Tendsto w atTop (𝓝 wbar)) := by
  intro l_tilde kbar w₀
  have hl : oneHoledTorus.IsDiscreteMetric l_tilde :=
    (oneHoledTorus.isDiscreteMetric_iff l_tilde).mpr fun _ ↦ zero_lt_one
  have hkbar : kbar ∈ oneHoledTorus.posCurvatureSpace :=
    (oneHoledTorus.mem_posCurvatureSpace_iff kbar).mpr fun _ ↦ by simp [kbar]
  have hw₀ : w₀ ∈ oneHoledTorus.admissibleSpace l_tilde :=
    oneHoledTorus.zero_mem_admissibleSpace hl
  obtain ⟨-, w_ccf, wbar_ccf, -, -, hwbar_ccf_mem, hwbar_ccf_eq, hw_ccf, -, -, -, -, -, -, -,
    htend_ccf⟩ := oneHoledTorus.main_theorem_ccf hl hkbar hw₀
  obtain ⟨-, w_fccf, wbar_fccf, -, -, hwbar_fccf_mem, hwbar_fccf_eq, hw_fccf, -, -, -, -, -, -, -,
    htend_fccf⟩ := oneHoledTorus.main_theorem_fccf s hl hkbar hw₀
  exact ⟨hl, hkbar, hw₀,
    ⟨w_ccf, hw_ccf, wbar_ccf, hwbar_ccf_mem, hwbar_ccf_eq, htend_ccf⟩,
    ⟨w_fccf, hw_fccf, wbar_fccf, hwbar_fccf_mem, hwbar_fccf_eq, htend_fccf⟩⟩

/-- Joint non-vacuity witness on the **pair of pants** $\Sigma_{0,3}$ ($n = 3$, 3 red edges,
2 hexagons, $\chi = -1$): all hypotheses of Guo's theorem, global exponential convergence for the
combinatorial Calabi flow, and global exponential convergence for the fractional combinatorial
Calabi flow (for arbitrary $s \in \mathbb{R}$) hold simultaneously for $\tilde{l} \equiv 1$,
$\bar{K} \equiv 2$, and $w_0 = 0$. -/
theorem pairOfPants_main_theorems_witness (s : ℝ) :
    let l_tilde : pairOfPants.RedEdge → ℝ := fun _ ↦ 1
    let kbar : EuclideanSpace ℝ pairOfPants.BoundaryComp :=
      (EuclideanSpace.equiv pairOfPants.BoundaryComp ℝ).symm (fun _ ↦ 2)
    let w₀ : EuclideanSpace ℝ pairOfPants.BoundaryComp := 0
    pairOfPants.IsDiscreteMetric l_tilde ∧
    kbar ∈ pairOfPants.posCurvatureSpace ∧
    w₀ ∈ pairOfPants.admissibleSpace l_tilde ∧
    (∃ w : ℝ → EuclideanSpace ℝ pairOfPants.BoundaryComp,
      pairOfPants.IsCalabiFlow l_tilde kbar w₀ w ∧
      ∃ wbar ∈ pairOfPants.admissibleSpace l_tilde,
        pairOfPants.scaledCurvature l_tilde wbar = kbar ∧ Tendsto w atTop (𝓝 wbar)) ∧
    (∃ w : ℝ → EuclideanSpace ℝ pairOfPants.BoundaryComp,
      pairOfPants.IsFracCalabiFlow s l_tilde kbar w₀ w ∧
      ∃ wbar ∈ pairOfPants.admissibleSpace l_tilde,
        pairOfPants.scaledCurvature l_tilde wbar = kbar ∧ Tendsto w atTop (𝓝 wbar)) := by
  intro l_tilde kbar w₀
  have hl : pairOfPants.IsDiscreteMetric l_tilde :=
    (pairOfPants.isDiscreteMetric_iff l_tilde).mpr fun _ ↦ zero_lt_one
  have hkbar : kbar ∈ pairOfPants.posCurvatureSpace :=
    (pairOfPants.mem_posCurvatureSpace_iff kbar).mpr fun _ ↦ by simp [kbar]
  have hw₀ : w₀ ∈ pairOfPants.admissibleSpace l_tilde :=
    pairOfPants.zero_mem_admissibleSpace hl
  obtain ⟨-, w_ccf, wbar_ccf, -, -, hwbar_ccf_mem, hwbar_ccf_eq, hw_ccf, -, -, -, -, -, -, -,
    htend_ccf⟩ := pairOfPants.main_theorem_ccf hl hkbar hw₀
  obtain ⟨-, w_fccf, wbar_fccf, -, -, hwbar_fccf_mem, hwbar_fccf_eq, hw_fccf, -, -, -, -, -, -, -,
    htend_fccf⟩ := pairOfPants.main_theorem_fccf s hl hkbar hw₀
  exact ⟨hl, hkbar, hw₀,
    ⟨w_ccf, hw_ccf, wbar_ccf, hwbar_ccf_mem, hwbar_ccf_eq, htend_ccf⟩,
    ⟨w_fccf, hw_fccf, wbar_fccf, hwbar_fccf_mem, hwbar_fccf_eq, htend_fccf⟩⟩

end Papers.arxiv_2110_01142

end
