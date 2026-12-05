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

public import Papers.arxiv_2110_01142.CurvatureDiffeo
public import PaperLib.Analysis.ODE.AutonomousFlow
public import PaperLib.Analysis.ODE.LyapunovComparison

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Combinatorial Calabi Flow on Surfaces with Boundary

This module formalizes Section 2 and Theorem 1.1 of Luo and Xu,
*"Combinatorial Calabi flows on surfaces with boundary"* (`arXiv:2110.01142`): the combinatorial
Calabi energy $\mathcal{C}(w) = \frac{1}{2}\sum_i (K_i(w) - \bar{K}_i)^2$, the combinatorial
Calabi flow ODE $\dot{w}(t) = \Delta(w(t))(\bar{K} - K(w(t)))$, its gradient-flow structure,
monotonicity of $\mathcal{C}$ and the energy functional $\mathcal{E}$, limit-point
characterization, boundedness and boundary-distance barrier $\mathcal{W}_\epsilon$, compact
trapping, long-time existence and uniqueness, and global exponential convergence to the unique
conformal factor $\bar{w} \in \mathcal{W}(\tilde{l})$ with $K(\bar{w}) = \bar{K}$.

## Main declarations

- `Papers.arxiv_2110_01142.IdealTriangulation.calabiEnergy`: combinatorial Calabi energy
  $\mathcal{C}(w) = \frac{1}{2} \sum_{i \in B} (K_i(w) - \bar{K}_i)^2$.
- `Papers.arxiv_2110_01142.IdealTriangulation.calabiVectorField`,
  `Papers.arxiv_2110_01142.IdealTriangulation.IsCalabiFlowOn`,
  `Papers.arxiv_2110_01142.IdealTriangulation.IsCalabiFlow`: combinatorial Calabi flow
  (Definition 2 / eq. (1.4)).
- `Papers.arxiv_2110_01142.IdealTriangulation.calabiVectorField_eq_neg_gradient_calabiEnergy`:
  Lemma 2.1.
- `Papers.arxiv_2110_01142.IdealTriangulation.antitoneOn_calabiEnergy_along_ccf`:
  Corollary 2.2.
- `Papers.arxiv_2110_01142.IdealTriangulation.antitoneOn_energyFunctional_along_ccf`:
  Lemma 2.3.
- `Papers.arxiv_2110_01142.IdealTriangulation.scaledCurvature_eq_of_tendsto_ccf`:
  Lemma 2.4.
- `Papers.arxiv_2110_01142.IdealTriangulation.isBounded_range_ccf`:
  Lemma 2.5.
- `Papers.arxiv_2110_01142.IdealTriangulation.exists_pos_le_infDist_frontier_along_ccf`:
  Lemma 2.8 (without assuming $\bar{K} \in \mathbb{R}^B_{>0}$, capturing Remark 1).
- `Papers.arxiv_2110_01142.IdealTriangulation.exists_compact_trapping_ccf`,
  `Papers.arxiv_2110_01142.IdealTriangulation.existsUnique_global_ccf`:
  Corollary 2.9.
- `Papers.arxiv_2110_01142.IdealTriangulation.main_theorem_ccf`:
  Theorem 1.1 (global existence, uniqueness, compact trapping, and exponential convergence under
  standard Lean axioms).

## Source correspondence

Read against `arXiv:2110.01142v3`:
- Definition 2 / eq. (1.4): `calabiVectorField`, `IsCalabiFlowOn`, `IsCalabiFlow`.
- Theorem 1.1: `main_theorem_ccf`.
- Lemma 2.1: `calabiEnergy`, `hasFDerivAt_calabiEnergy`,
  `calabiVectorField_eq_neg_gradient_calabiEnergy`.
- Corollary 2.2: `hasDerivWithinAt_calabiEnergy_along_ccf`, `antitoneOn_calabiEnergy_along_ccf`.
- Lemma 2.3: `hasDerivWithinAt_energyFunctional_along_ccf`,
  `antitoneOn_energyFunctional_along_ccf`.
- Lemma 2.4: `scaledCurvature_eq_of_tendsto_ccf`.
- Lemma 2.5: `isBounded_range_ccf`.
- Lemma 2.8 (and Remark 1): `exists_pos_le_infDist_frontier_along_ccf`.
- Corollary 2.9: `exists_compact_trapping_ccf`, `existsUnique_global_ccf`.
-/

public section

open Filter Finset Matrix Real Set Topology
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2110_01142

open scoped IdealTriangulation

namespace IdealTriangulation

variable (T : IdealTriangulation)

/-! ### 1. Combinatorial Calabi Energy $\mathcal{C}(w)$ -/

/-- The **combinatorial Calabi energy**
$\mathcal{C}(w) = \frac{1}{2} \sum_{i \in B} (K_i(w) - \bar{K}_i)^2 =
\frac{1}{2} \|K(w) - \bar{K}\|^2$. -/
noncomputable def calabiEnergy (l_tilde : T.RedEdge → ℝ)
    (kbar w : EuclideanSpace ℝ T.BoundaryComp) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : T.BoundaryComp, (T.scaledCurvature l_tilde w i - kbar i) ^ 2

theorem calabiEnergy_def (l_tilde : T.RedEdge → ℝ)
    (kbar w : EuclideanSpace ℝ T.BoundaryComp) :
    T.calabiEnergy l_tilde kbar w =
      (1 / 2 : ℝ) * ∑ i : T.BoundaryComp, (T.scaledCurvature l_tilde w i - kbar i) ^ 2 := by
  rfl

theorem calabiEnergy_eq_half_norm_sq (l_tilde : T.RedEdge → ℝ)
    (kbar w : EuclideanSpace ℝ T.BoundaryComp) :
    T.calabiEnergy l_tilde kbar w = (1 / 2 : ℝ) * ‖T.scaledCurvature l_tilde w - kbar‖ ^ 2 := by
  rw [calabiEnergy_def, EuclideanSpace.norm_sq_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

theorem calabiEnergy_nonneg (l_tilde : T.RedEdge → ℝ)
    (kbar w : EuclideanSpace ℝ T.BoundaryComp) :
    0 ≤ T.calabiEnergy l_tilde kbar w := by
  rw [calabiEnergy_eq_half_norm_sq]
  positivity

theorem calabiEnergy_eq_zero_iff (l_tilde : T.RedEdge → ℝ)
    (kbar w : EuclideanSpace ℝ T.BoundaryComp) :
    T.calabiEnergy l_tilde kbar w = 0 ↔ T.scaledCurvature l_tilde w = kbar := by
  rw [calabiEnergy_eq_half_norm_sq]
  constructor
  · intro h
    have h0 : ‖T.scaledCurvature l_tilde w - kbar‖ ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  · intro h
    simp [h]

theorem abs_sub_le_sqrt_two_mul_calabiEnergy (l_tilde : T.RedEdge → ℝ)
    (kbar w : EuclideanSpace ℝ T.BoundaryComp) (i : T.BoundaryComp) :
    |T.scaledCurvature l_tilde w i - kbar i| ≤ Real.sqrt (2 * T.calabiEnergy l_tilde kbar w) := by
  have h1 : |T.scaledCurvature l_tilde w i - kbar i| ≤ ‖T.scaledCurvature l_tilde w - kbar‖ := by
    simpa [Real.norm_eq_abs, PiLp.sub_apply] using
      PiLp.norm_apply_le (T.scaledCurvature l_tilde w - kbar) i
  have h2 : 2 * T.calabiEnergy l_tilde kbar w = ‖T.scaledCurvature l_tilde w - kbar‖ ^ 2 := by
    rw [calabiEnergy_eq_half_norm_sq]; ring
  rw [h2, Real.sqrt_sq (norm_nonneg _)]
  exact h1

/-- Exact Fréchet derivative of $\mathcal{C}(w)$ on $\mathcal{W}(\tilde{l})$:
$D\mathcal{C}(w)(h) = \langle \Delta(w)(K(w) - \bar{K}), h \rangle$. -/
theorem hasFDerivAt_calabiEnergy {l_tilde : T.RedEdge → ℝ}
    (kbar : EuclideanSpace ℝ T.BoundaryComp) {w : EuclideanSpace ℝ T.BoundaryComp}
    (hw : w ∈ T.admissibleSpace l_tilde) :
    HasFDerivAt (T.calabiEnergy l_tilde kbar)
      (innerSL ℝ (T.discreteLaplacianCLM l_tilde w (T.scaledCurvature l_tilde w - kbar))) w := by
  have hK : HasFDerivAt (fun u ↦ T.scaledCurvature l_tilde u - kbar)
      (T.discreteLaplacianCLM l_tilde w) w :=
    (T.hasFDerivAt_scaledCurvature hw).sub_const kbar
  have hnorm : HasFDerivAt (fun u ↦ (1 / 2 : ℝ) * ‖T.scaledCurvature l_tilde u - kbar‖ ^ 2)
      ((1 / 2 : ℝ) • ((2 : ℕ) • ((innerSL ℝ (T.scaledCurvature l_tilde w - kbar)).comp
        (T.discreteLaplacianCLM l_tilde w)))) w :=
    hK.norm_sq.const_mul (1 / 2 : ℝ)
  have heq : (fun u ↦ (1 / 2 : ℝ) * ‖T.scaledCurvature l_tilde u - kbar‖ ^ 2) =
      T.calabiEnergy l_tilde kbar :=
    funext fun u ↦ (T.calabiEnergy_eq_half_norm_sq l_tilde kbar u).symm
  rw [heq] at hnorm
  refine hnorm.congr_fderiv ?_
  ext h
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, discreteLaplacianCLM_apply]
  have hhalf : (1 / 2 : ℝ) * (2 * ∑ i : T.BoundaryComp,
      (T.discreteLaplacian l_tilde w *ᵥ h.ofLp) i * (T.scaledCurvature l_tilde w - kbar).ofLp i) =
      dotProduct (T.scaledCurvature l_tilde w - kbar).ofLp
        (T.discreteLaplacian l_tilde w *ᵥ h.ofLp) := by
    simp only [dotProduct]
    have hcomm : ∑ i : T.BoundaryComp,
        (T.discreteLaplacian l_tilde w *ᵥ h.ofLp) i *
          (T.scaledCurvature l_tilde w - kbar).ofLp i =
        ∑ i : T.BoundaryComp,
          (T.scaledCurvature l_tilde w - kbar).ofLp i *
            (T.discreteLaplacian l_tilde w *ᵥ h.ofLp) i :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hcomm]; ring
  rw [hhalf]
  have hsymm := T.discreteLaplacian_isSymm l_tilde w
  have hdot : dotProduct (T.scaledCurvature l_tilde w - kbar).ofLp
      (T.discreteLaplacian l_tilde w *ᵥ h.ofLp) =
      dotProduct h.ofLp
        (T.discreteLaplacian l_tilde w *ᵥ (T.scaledCurvature l_tilde w - kbar).ofLp) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm.eq, dotProduct_comm]
  rw [hdot]
  rfl

/-- Smoothness ($C^\infty$) of the combinatorial Calabi energy $\mathcal{C}(w)$ on the
admissible space $\mathcal{W}(\tilde{l})$. -/
theorem contDiffOn_calabiEnergy (l_tilde : T.RedEdge → ℝ)
    (kbar : EuclideanSpace ℝ T.BoundaryComp) :
    ContDiffOn ℝ ⊤ (T.calabiEnergy l_tilde kbar) (T.admissibleSpace l_tilde) := by
  have heq : T.calabiEnergy l_tilde kbar =
      fun w ↦ (1 / 2 : ℝ) * ∑ i : T.BoundaryComp,
        (T.scaledCurvatureVec l_tilde w i - kbar i) ^ 2 := by
    ext w; simp [calabiEnergy_def, scaledCurvature_apply]
  rw [heq]
  exact contDiffOn_const.mul (ContDiffOn.sum fun i _ ↦
    ((T.contDiffOn_scaledCurvatureVec l_tilde i).sub contDiffOn_const).pow 2)

/-! ### 2. Combinatorial Calabi Flow Vector Field and ODE Definition -/

/-- The **combinatorial Calabi flow vector field**
$V_{\mathrm{CCF}}(w) = \Delta(w)(\bar{K} - K(w))$. -/
noncomputable def calabiVectorField (l_tilde : T.RedEdge → ℝ)
    (kbar w : EuclideanSpace ℝ T.BoundaryComp) : EuclideanSpace ℝ T.BoundaryComp :=
  T.discreteLaplacianCLM l_tilde w (kbar - T.scaledCurvature l_tilde w)

theorem calabiVectorField_def (l_tilde : T.RedEdge → ℝ)
    (kbar w : EuclideanSpace ℝ T.BoundaryComp) :
    T.calabiVectorField l_tilde kbar w =
      T.discreteLaplacianCLM l_tilde w (kbar - T.scaledCurvature l_tilde w) := by
  rfl

@[simp, grind =]
theorem calabiVectorField_apply (l_tilde : T.RedEdge → ℝ)
    (kbar w : EuclideanSpace ℝ T.BoundaryComp) (i : T.BoundaryComp) :
    T.calabiVectorField l_tilde kbar w i =
      (T.discreteLaplacian l_tilde w *ᵥ (kbar - T.scaledCurvature l_tilde w).ofLp) i :=
  T.discreteLaplacianCLM_apply l_tilde w (kbar - T.scaledCurvature l_tilde w) i

theorem calabiVectorField_eq_neg_mulVec (l_tilde : T.RedEdge → ℝ)
    (kbar w : EuclideanSpace ℝ T.BoundaryComp) :
    T.calabiVectorField l_tilde kbar w =
      -(T.discreteLaplacianCLM l_tilde w (T.scaledCurvature l_tilde w - kbar)) := by
  rw [calabiVectorField_def, ← map_neg, neg_sub]

/-- Smoothness ($C^\infty$) of the combinatorial Calabi flow vector field on
$\mathcal{W}(\tilde{l})$. -/
theorem contDiffOn_calabiVectorField (l_tilde : T.RedEdge → ℝ)
    (kbar : EuclideanSpace ℝ T.BoundaryComp) :
    ContDiffOn ℝ ⊤ (T.calabiVectorField l_tilde kbar) (T.admissibleSpace l_tilde) := by
  have h1 : ContDiffOn ℝ ⊤ (fun w ↦
      T.fracLaplacianCLM 1 l_tilde w (kbar - T.scaledCurvature l_tilde w))
      (T.admissibleSpace l_tilde) :=
    T.contDiffOn_fracLaplacian_mulVec 1 l_tilde
      (contDiffOn_const.sub (T.contDiffOn_scaledCurvature l_tilde))
  refine h1.congr fun w _ ↦ ?_
  ext i
  simp only [calabiVectorField_apply, fracLaplacianCLM_apply, fracLaplacian_one]

/-- A solution $w : \mathbb{R} \to \mathbb{R}^B$ to the **combinatorial Calabi flow** on a time
interval $J \subseteq \mathbb{R}$: $w(0) = w_0$, $w(t) \in \mathcal{W}(\tilde{l})$ for all
$t \in J$, and $\frac{dw}{dt}(t) = \Delta(w(t))(\bar{K} - K(w(t)))$ within $J$ at every
$t \in J$. -/
def IsCalabiFlowOn (l_tilde : T.RedEdge → ℝ) (kbar w₀ : EuclideanSpace ℝ T.BoundaryComp)
    (J : Set ℝ) (w : ℝ → EuclideanSpace ℝ T.BoundaryComp) : Prop :=
  w 0 = w₀ ∧
  ∀ t ∈ J, w t ∈ T.admissibleSpace l_tilde ∧
    HasDerivWithinAt w (T.calabiVectorField l_tilde kbar (w t)) J t

/-- A global forward solution $w : [0, \infty) \to \mathcal{W}(\tilde{l})$ to the combinatorial
Calabi flow $\frac{dw}{dt} = \Delta(w)(\bar{K} - K(w))$ with $w(0) = w_0$. -/
def IsCalabiFlow (l_tilde : T.RedEdge → ℝ) (kbar w₀ : EuclideanSpace ℝ T.BoundaryComp)
    (w : ℝ → EuclideanSpace ℝ T.BoundaryComp) : Prop :=
  T.IsCalabiFlowOn l_tilde kbar w₀ (Ici 0) w

theorem isCalabiFlow_iff (l_tilde : T.RedEdge → ℝ) (kbar w₀ : EuclideanSpace ℝ T.BoundaryComp)
    (w : ℝ → EuclideanSpace ℝ T.BoundaryComp) :
    T.IsCalabiFlow l_tilde kbar w₀ w ↔
      w 0 = w₀ ∧ ∀ t ∈ Ici (0 : ℝ), w t ∈ T.admissibleSpace l_tilde ∧
        HasDerivWithinAt w (T.calabiVectorField l_tilde kbar (w t)) (Ici 0) t := by
  rfl

/-! ### 3. Gradient-Flow Structure and Monotonicity of $\mathcal{C}$ and $\mathcal{E}$ -/

/-- **Negative gradient-flow identity**: for any target vector $\bar{K} \in \mathbb{R}^B$ and any
admissible $w \in \mathcal{W}(\tilde{l})$, the combinatorial Calabi flow vector field is the
negative Euclidean gradient of the combinatorial Calabi energy $\mathcal{C}(w)$, i.e.
$D\mathcal{C}(w)(h) = \langle -V_{\mathrm{CCF}}(w), h \rangle$ and equivalently
$\frac{\partial \mathcal{C}}{\partial w_j}(w) = (\Delta(K - \bar{K}))_j =
-V_{\mathrm{CCF}}(w)_j$. -/
theorem calabiVectorField_eq_neg_gradient_calabiEnergy {l_tilde : T.RedEdge → ℝ}
    (kbar : EuclideanSpace ℝ T.BoundaryComp) {w : EuclideanSpace ℝ T.BoundaryComp}
    (hw : w ∈ T.admissibleSpace l_tilde) :
    HasFDerivAt (T.calabiEnergy l_tilde kbar)
      (innerSL ℝ (-T.calabiVectorField l_tilde kbar w)) w ∧
    ∀ j : T.BoundaryComp,
      fderiv ℝ (T.calabiEnergy l_tilde kbar) w (EuclideanSpace.single j (1 : ℝ)) =
        -T.calabiVectorField l_tilde kbar w j := by
  have hfd : HasFDerivAt (T.calabiEnergy l_tilde kbar)
      (innerSL ℝ (-T.calabiVectorField l_tilde kbar w)) w := by
    simpa [calabiVectorField_eq_neg_mulVec, neg_neg] using
      T.hasFDerivAt_calabiEnergy kbar hw
  refine ⟨hfd, fun j ↦ ?_⟩
  rw [hfd.fderiv]
  simp [innerSL_apply_apply, EuclideanSpace.inner_single_right]

/-- Derivative of $\mathcal{C}(w(t))$ along any solution of the combinatorial Calabi flow on $J$:
$\frac{d}{dt}\mathcal{C}(w(t)) = -\|\Delta(w(t))(K(w(t)) - \bar{K})\|^2 \le 0$, strictly negative
whenever $K(w(t)) \ne \bar{K}$. -/
theorem hasDerivWithinAt_calabiEnergy_along_ccf {l_tilde : T.RedEdge → ℝ}
    {kbar w₀ : EuclideanSpace ℝ T.BoundaryComp} {J : Set ℝ}
    {w : ℝ → EuclideanSpace ℝ T.BoundaryComp}
    (hw : T.IsCalabiFlowOn l_tilde kbar w₀ J w) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun s ↦ T.calabiEnergy l_tilde kbar (w s))
      (-‖T.discreteLaplacianCLM l_tilde (w t) (T.scaledCurvature l_tilde (w t) - kbar)‖ ^ 2)
      J t ∧
    -‖T.discreteLaplacianCLM l_tilde (w t) (T.scaledCurvature l_tilde (w t) - kbar)‖ ^ 2 ≤ 0 ∧
    (T.scaledCurvature l_tilde (w t) ≠ kbar →
      -‖T.discreteLaplacianCLM l_tilde (w t)
        (T.scaledCurvature l_tilde (w t) - kbar)‖ ^ 2 < 0) := by
  have hwt := (hw.2 t ht).1
  have hdw := (hw.2 t ht).2
  have hcomp := (T.hasFDerivAt_calabiEnergy kbar hwt).comp_hasDerivWithinAt t hdw
  have hval :
      (innerSL ℝ (T.discreteLaplacianCLM l_tilde (w t) (T.scaledCurvature l_tilde (w t) - kbar)))
        (T.calabiVectorField l_tilde kbar (w t)) =
      -‖T.discreteLaplacianCLM l_tilde (w t) (T.scaledCurvature l_tilde (w t) - kbar)‖ ^ 2 := by
    rw [calabiVectorField_eq_neg_mulVec, innerSL_apply_apply, inner_neg_right,
      real_inner_self_eq_norm_sq]
  refine ⟨hval ▸ hcomp, neg_nonpos.mpr (sq_nonneg _), fun hne ↦ ?_⟩
  have hsub : (T.scaledCurvature l_tilde (w t) - kbar).ofLp ≠ 0 := fun h0 ↦
    hne (sub_eq_zero.mp ((EuclideanSpace.equiv T.BoundaryComp ℝ).injective h0))
  have hpd := T.neg_discreteLaplacian_posDef hwt
  have hmv_ne : T.discreteLaplacian l_tilde (w t) *ᵥ (T.scaledCurvature l_tilde (w t) - kbar).ofLp ≠
      0 := by
    intro h0
    have hpos := hpd.dotProduct_mulVec_pos hsub
    have hneg0 : (-T.discreteLaplacian l_tilde (w t)) *ᵥ
        (T.scaledCurvature l_tilde (w t) - kbar).ofLp = 0 := by
      rw [Matrix.neg_mulVec, h0, neg_zero]
    rw [hneg0, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have hclm_ne :
      T.discreteLaplacianCLM l_tilde (w t) (T.scaledCurvature l_tilde (w t) - kbar) ≠ 0 := by
    intro h0
    apply hmv_ne
    have h0' := congrArg WithLp.ofLp h0
    simpa only [discreteLaplacianCLM_ofLp, WithLp.ofLp_zero] using h0'
  have hnorm_pos :
      0 < ‖T.discreteLaplacianCLM l_tilde (w t) (T.scaledCurvature l_tilde (w t) - kbar)‖ :=
    norm_pos_iff.mpr hclm_ne
  nlinarith

/-- **Monotonicity of the combinatorial Calabi energy**: $\mathcal{C}(w(t))$ is nonincreasing
along any solution of the combinatorial Calabi flow on a convex interval $J$. -/
theorem antitoneOn_calabiEnergy_along_ccf {l_tilde : T.RedEdge → ℝ}
    {kbar w₀ : EuclideanSpace ℝ T.BoundaryComp} {J : Set ℝ} (hJ : Convex ℝ J)
    {w : ℝ → EuclideanSpace ℝ T.BoundaryComp} (hw : T.IsCalabiFlowOn l_tilde kbar w₀ J w) :
    AntitoneOn (fun t ↦ T.calabiEnergy l_tilde kbar (w t)) J := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos hJ
    (fun t ht ↦ (T.hasDerivWithinAt_calabiEnergy_along_ccf hw ht).1.continuousWithinAt)
    (fun t ht ↦ (T.hasDerivWithinAt_calabiEnergy_along_ccf hw
      (interior_subset ht)).1.mono interior_subset)
    (fun t ht ↦ (T.hasDerivWithinAt_calabiEnergy_along_ccf hw (interior_subset ht)).2.1)

/-- Exact time derivative of the convex energy functional $\mathcal{E}(w(t))$ along the
combinatorial Calabi flow:
$\frac{d}{dt}\mathcal{E}(w(t)) = (K - \bar{K})^\top \Delta (K - \bar{K}) \le 0$. -/
theorem hasDerivWithinAt_energyFunctional_along_ccf {l_tilde : T.RedEdge → ℝ}
    (hl : T.IsDiscreteMetric l_tilde) {kbar w₀ : EuclideanSpace ℝ T.BoundaryComp} {J : Set ℝ}
    {w : ℝ → EuclideanSpace ℝ T.BoundaryComp} (hw : T.IsCalabiFlowOn l_tilde kbar w₀ J w)
    {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun s ↦ T.energyFunctional l_tilde kbar (w s))
      (dotProduct (T.scaledCurvature l_tilde (w t) - kbar).ofLp
        (T.discreteLaplacian l_tilde (w t) *ᵥ (T.scaledCurvature l_tilde (w t) - kbar).ofLp))
      J t ∧
    dotProduct (T.scaledCurvature l_tilde (w t) - kbar).ofLp
      (T.discreteLaplacian l_tilde (w t) *ᵥ (T.scaledCurvature l_tilde (w t) - kbar).ofLp) ≤ 0 := by
  have hwt := (hw.2 t ht).1
  have hdw := (hw.2 t ht).2
  have hcomp := (T.hasFDerivAt_energyFunctional hl kbar hwt).comp_hasDerivWithinAt t hdw
  have hval :
      T.energyFunctionalDeriv l_tilde kbar (w t) (T.calabiVectorField l_tilde kbar (w t)) =
      dotProduct (T.scaledCurvature l_tilde (w t) - kbar).ofLp
        (T.discreteLaplacian l_tilde (w t) *ᵥ (T.scaledCurvature l_tilde (w t) - kbar).ofLp) := by
    rw [T.energyFunctionalDeriv_apply, calabiVectorField_eq_neg_mulVec]
    simp only [PiLp.neg_apply, discreteLaplacianCLM_apply, mul_neg, Finset.sum_neg_distrib, neg_neg,
      dotProduct, PiLp.sub_apply]
  have hnonpos : dotProduct (T.scaledCurvature l_tilde (w t) - kbar).ofLp
      (T.discreteLaplacian l_tilde (w t) *ᵥ (T.scaledCurvature l_tilde (w t) - kbar).ofLp) ≤ 0 := by
    have hnn := (T.neg_discreteLaplacian_posDef hwt).posSemidef.dotProduct_mulVec_nonneg
      (T.scaledCurvature l_tilde (w t) - kbar).ofLp
    rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg] at hnn
    linarith
  exact ⟨hval ▸ hcomp, hnonpos⟩

/-- **Monotonicity of the energy functional $\mathcal{E}$**: $\mathcal{E}(w(t))$ is nonincreasing
along any solution of the combinatorial Calabi flow on a convex interval $J$. -/
theorem antitoneOn_energyFunctional_along_ccf {l_tilde : T.RedEdge → ℝ}
    (hl : T.IsDiscreteMetric l_tilde) {kbar w₀ : EuclideanSpace ℝ T.BoundaryComp} {J : Set ℝ}
    (hJ : Convex ℝ J) {w : ℝ → EuclideanSpace ℝ T.BoundaryComp}
    (hw : T.IsCalabiFlowOn l_tilde kbar w₀ J w) :
    AntitoneOn (fun t ↦ T.energyFunctional l_tilde kbar (w t)) J := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos hJ
    (fun t ht ↦ (T.hasDerivWithinAt_energyFunctional_along_ccf hl hw ht).1.continuousWithinAt)
    (fun t ht ↦ (T.hasDerivWithinAt_energyFunctional_along_ccf hl hw
      (interior_subset ht)).1.mono interior_subset)
    (fun t ht ↦ (T.hasDerivWithinAt_energyFunctional_along_ccf hl hw (interior_subset ht)).2)

/-! ### 4. Long-Time Behavior, Boundedness, Boundary Barrier, and Compact Trapping -/

/-- **Limit-point characterization along the combinatorial Calabi flow**: if a global forward
solution $w(t)$ converges to $\bar{w} \in \mathcal{W}(\tilde{l})$ as $t \to +\infty$, then
$K(\bar{w}) = \bar{K}$. -/
theorem scaledCurvature_eq_of_tendsto_ccf {l_tilde : T.RedEdge → ℝ}
    {kbar w₀ wbar : EuclideanSpace ℝ T.BoundaryComp}
    {w : ℝ → EuclideanSpace ℝ T.BoundaryComp}
    (hw : T.IsCalabiFlow l_tilde kbar w₀ w)
    (hwbar : wbar ∈ T.admissibleSpace l_tilde)
    (hlim : Tendsto w atTop (𝓝 wbar)) :
    T.scaledCurvature l_tilde wbar = kbar := by
  let g : ℝ → ℝ := fun t ↦ T.calabiEnergy l_tilde kbar (w t)
  let g' : ℝ → ℝ := fun t ↦
    -‖T.discreteLaplacianCLM l_tilde (w t) (T.scaledCurvature l_tilde (w t) - kbar)‖ ^ 2
  have hg_anti : AntitoneOn g (Ici 0) :=
    T.antitoneOn_calabiEnergy_along_ccf (convex_Ici 0) hw
  have hg_cont : ContinuousOn g (Ici 0) :=
    fun t ht ↦ (T.hasDerivWithinAt_calabiEnergy_along_ccf hw ht).1.continuousWithinAt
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
        have hd := (T.hasDerivWithinAt_calabiEnergy_along_ccf hw (hsub_ioo ht)).1
        exact hd.hasDerivAt (Ici_mem_nhds (lt_of_le_of_lt (Nat.cast_nonneg n) ht.1))
    refine ⟨ξ, hξ_mem, ?_⟩
    have hden : ((n : ℝ) + 1) - (n : ℝ) = 1 := by ring
    rw [hden, div_one] at hξ_eq
    exact hξ_eq
  choose ξ hξ_mem hξ_eq using hmvt
  have hξ_top : Tendsto ξ atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hξ_mem n).1.le) tendsto_natCast_atTop_atTop
  have hF_cont : ContinuousAt (fun u ↦ -‖T.calabiVectorField l_tilde kbar u‖ ^ 2) wbar := by
    have hv := (T.contDiffOn_calabiVectorField l_tilde kbar).continuousOn.continuousAt
      ((T.isOpen_admissibleSpace l_tilde).mem_nhds hwbar)
    exact ((hv.norm).pow 2).neg
  have hg'_eq : ∀ n : ℕ, g' (ξ n) = -‖T.calabiVectorField l_tilde kbar (w (ξ n))‖ ^ 2 := by
    intro n
    simp only [g', calabiVectorField_eq_neg_mulVec, norm_neg]
  have hlim1 : Tendsto (fun n : ℕ ↦ g' (ξ n)) atTop
      (𝓝 (-‖T.calabiVectorField l_tilde kbar wbar‖ ^ 2)) := by
    have hc : Tendsto (fun n : ℕ ↦ -‖T.calabiVectorField l_tilde kbar (w (ξ n))‖ ^ 2) atTop
        (𝓝 (-‖T.calabiVectorField l_tilde kbar wbar‖ ^ 2)) :=
      hF_cont.tendsto.comp (hlim.comp hξ_top)
    exact hc.congr fun n ↦ (hg'_eq n).symm
  have hlim2 : Tendsto (fun n : ℕ ↦ g' (ξ n)) atTop (𝓝 0) := by
    simpa [hξ_eq] using hdiff_lim
  have hzero : -‖T.calabiVectorField l_tilde kbar wbar‖ ^ 2 = 0 :=
    tendsto_nhds_unique hlim1 hlim2
  have hV0 : T.calabiVectorField l_tilde kbar wbar = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have hmv0 : T.discreteLaplacian l_tilde wbar *ᵥ
      (T.scaledCurvature l_tilde wbar - kbar).ofLp = 0 := by
    rw [calabiVectorField_eq_neg_mulVec, neg_eq_zero] at hV0
    have h0 := congrArg WithLp.ofLp hV0
    simpa only [discreteLaplacianCLM_ofLp, WithLp.ofLp_zero] using h0
  by_contra hne
  have hsub_ne : (T.scaledCurvature l_tilde wbar - kbar).ofLp ≠ 0 := fun h0 ↦
    hne (sub_eq_zero.mp ((EuclideanSpace.equiv T.BoundaryComp ℝ).injective h0))
  have hpos := (T.neg_discreteLaplacian_posDef hwbar).dotProduct_mulVec_pos hsub_ne
  rw [Matrix.neg_mulVec, hmv0, neg_zero, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- **Uniform norm bound along the combinatorial Calabi flow**: for any discrete hyperbolic metric
$\tilde{l}$, prescribed positive boundary curvature $\bar{K} \in \mathbb{R}^B_{>0}$, and initial
vector $w_0 \in \mathbb{R}^B$, there is a radius $R = R(w_0, \bar{K}) \ge 0$ (independent of the
interval $J$) such that every solution $w(t)$ to the combinatorial Calabi flow on a convex
interval $J \subseteq [0, \infty)$ containing $0$ satisfies $\|w(t)\| \le R$ for all $t \in J$. -/
theorem exists_norm_bound_along_ccf {l_tilde : T.RedEdge → ℝ} (hl : T.IsDiscreteMetric l_tilde)
    {kbar : EuclideanSpace ℝ T.BoundaryComp} (hkbar : kbar ∈ T.posCurvatureSpace)
    (w₀ : EuclideanSpace ℝ T.BoundaryComp) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (J : Set ℝ) (w : ℝ → EuclideanSpace ℝ T.BoundaryComp),
      Convex ℝ J → (0 : ℝ) ∈ J → J ⊆ Ici (0 : ℝ) →
      T.IsCalabiFlowOn l_tilde kbar w₀ J w →
      ∀ t ∈ J, ‖w t‖ ≤ R := by
  obtain ⟨wbar, ⟨hwbar_mem, hwbar_eq⟩, -⟩ := T.existsUnique_scaledCurvature_eq hl hkbar
  have hbdd := T.isBounded_sublevel_energyFunctional hl hwbar_mem hwbar_eq
    (T.energyFunctional l_tilde kbar w₀)
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ T.BoundaryComp)
  refine ⟨max R 0, le_max_right R 0, fun J w hJ h0J hJIci hw t ht ↦ ?_⟩
  have hE_le : T.energyFunctional l_tilde kbar (w t) ≤ T.energyFunctional l_tilde kbar w₀ := by
    have hanti := T.antitoneOn_energyFunctional_along_ccf hl hJ hw
    have h0le : (0 : ℝ) ≤ t := hJIci ht
    simpa [hw.1] using hanti h0J ht h0le
  have hmem : w t ∈ {u ∈ T.admissibleSpace l_tilde |
      T.energyFunctional l_tilde kbar u ≤ T.energyFunctional l_tilde kbar w₀} :=
    ⟨(hw.2 t ht).1, hE_le⟩
  have hball := hR hmem
  rw [Metric.mem_closedBall, dist_zero_right] at hball
  exact hball.trans (le_max_left R 0)

/-- **Trajectory boundedness along the combinatorial Calabi flow**: for any discrete hyperbolic
metric $\tilde{l}$ and positive $\bar{K} \in \mathbb{R}^B_{>0}$, along any solution $w$ of the
combinatorial Calabi flow on a convex interval $J \subseteq [0, \infty)$ with $0 \in J$, the
trajectory image `w '' J` is bounded in $\mathbb{R}^B$. -/
theorem isBounded_range_ccf {l_tilde : T.RedEdge → ℝ} (hl : T.IsDiscreteMetric l_tilde)
    {kbar w₀ : EuclideanSpace ℝ T.BoundaryComp} (hkbar : kbar ∈ T.posCurvatureSpace)
    {J : Set ℝ} (hJ : Convex ℝ J) (h0J : (0 : ℝ) ∈ J) (hJIci : J ⊆ Ici (0 : ℝ))
    {w : ℝ → EuclideanSpace ℝ T.BoundaryComp} (hw : T.IsCalabiFlowOn l_tilde kbar w₀ J w) :
    Bornology.IsBounded (w '' J) := by
  obtain ⟨R, -, hR⟩ := T.exists_norm_bound_along_ccf hl hkbar w₀
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ T.BoundaryComp)]
  exact ⟨R, fun y ⟨t, ht, hyt⟩ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, ← hyt]
    exact hR J w hJ h0J hJIci hw t ht⟩

/-- **Boundary-distance barrier along the combinatorial Calabi flow**: for any discrete hyperbolic
metric $\tilde{l}$, any target vector $\bar{K} \in \mathbb{R}^B$ (not necessarily positive, and
without assuming the existence of $\bar{w}$ with $K(\bar{w}) = \bar{K}$), and any initial vector
$w_0 \in \mathbb{R}^B$, there exists $\epsilon > 0$ depending only on $(w_0, \bar{K}, \tilde{l})$
such that along any combinatorial Calabi flow solution on a convex interval
$J \subseteq [0, \infty)$ containing $0$:
1. for every interior edge $e$, $-\ln\cosh(\tilde{l}_e/2) + 2\epsilon \le w_i(t) + w_j(t)$;
2. $d(w(t), \partial \mathcal{W}(\tilde{l})) \ge \epsilon$, i.e.
   $w(t) \notin \mathcal{W}_\epsilon$. -/
theorem exists_pos_le_infDist_frontier_along_ccf {l_tilde : T.RedEdge → ℝ}
    (hl : T.IsDiscreteMetric l_tilde) (kbar w₀ : EuclideanSpace ℝ T.BoundaryComp) :
    ∃ ε > 0, ∀ (J : Set ℝ) (w : ℝ → EuclideanSpace ℝ T.BoundaryComp),
      Convex ℝ J → (0 : ℝ) ∈ J → J ⊆ Ici (0 : ℝ) →
      T.IsCalabiFlowOn l_tilde kbar w₀ J w →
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
  refine ⟨ε₀, hε₀_pos, fun J w hJ h0J hJIci hw t ht ↦ ?_⟩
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
      have hanti := T.antitoneOn_calabiEnergy_along_ccf hJ hw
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

/-- **Compact trapping along the combinatorial Calabi flow**: for any discrete hyperbolic metric
$\tilde{l}$, positive $\bar{K} \in \mathbb{R}^B_{>0}$, and initial vector $w_0 \in \mathbb{R}^B$,
there exists a compact subset $\Omega \subset \mathcal{W}(\tilde{l})$ such that every solution
$w(t)$ to the combinatorial Calabi flow on a convex interval $J \subseteq [0, \infty)$ containing
$0$ stays inside $\Omega$ for all $t \in J$. -/
theorem exists_compact_trapping_ccf {l_tilde : T.RedEdge → ℝ} (hl : T.IsDiscreteMetric l_tilde)
    {kbar : EuclideanSpace ℝ T.BoundaryComp} (hkbar : kbar ∈ T.posCurvatureSpace)
    (w₀ : EuclideanSpace ℝ T.BoundaryComp) :
    ∃ Ω : Set (EuclideanSpace ℝ T.BoundaryComp),
      IsCompact Ω ∧ Ω ⊆ T.admissibleSpace l_tilde ∧
      ∀ (J : Set ℝ) (w : ℝ → EuclideanSpace ℝ T.BoundaryComp),
        Convex ℝ J → (0 : ℝ) ∈ J → J ⊆ Ici (0 : ℝ) →
        T.IsCalabiFlowOn l_tilde kbar w₀ J w →
        ∀ t ∈ J, w t ∈ Ω := by
  obtain ⟨R, -, hR⟩ := T.exists_norm_bound_along_ccf hl hkbar w₀
  obtain ⟨ε, hε_pos, hε⟩ := T.exists_pos_le_infDist_frontier_along_ccf hl kbar w₀
  let Ω : Set (EuclideanSpace ℝ T.BoundaryComp) :=
    {u | ‖u‖ ≤ R ∧ ∀ e : T.RedEdge,
      -Real.log (Real.cosh (l_tilde e / 2)) + 2 * ε ≤ T.edgeWeight u e}
  obtain ⟨hΩ_comp, hΩ_sub⟩ := T.isCompact_trappingBox l_tilde R (by linarith : 0 < 2 * ε)
  refine ⟨Ω, hΩ_comp, hΩ_sub, fun J w hJ h0J hJIci hw t ht ↦
    ⟨hR J w hJ h0J hJIci hw t ht, (hε J w hJ h0J hJIci hw t ht).1⟩⟩

/-- **Long-time existence and uniqueness for the combinatorial Calabi flow**: for any discrete
hyperbolic metric $\tilde{l}$, positive boundary curvature $\bar{K} \in \mathbb{R}^B_{>0}$, and
admissible initial conformal factor $w_0 \in \mathcal{W}(\tilde{l})$, there exists a unique global
forward solution $w : [0, \infty) \to \mathcal{W}(\tilde{l})$ to the combinatorial Calabi flow,
which stays in a compact subset $\Omega \subset \mathcal{W}(\tilde{l})$. -/
theorem existsUnique_global_ccf {l_tilde : T.RedEdge → ℝ} (hl : T.IsDiscreteMetric l_tilde)
    {kbar w₀ : EuclideanSpace ℝ T.BoundaryComp} (hkbar : kbar ∈ T.posCurvatureSpace)
    (hw₀ : w₀ ∈ T.admissibleSpace l_tilde) :
    ∃ Ω : Set (EuclideanSpace ℝ T.BoundaryComp),
      IsCompact Ω ∧ Ω ⊆ T.admissibleSpace l_tilde ∧
      ∃ w : ℝ → EuclideanSpace ℝ T.BoundaryComp,
        T.IsCalabiFlow l_tilde kbar w₀ w ∧
        (∀ t ∈ Ici (0 : ℝ), w t ∈ Ω ∧ HasDerivAt w (T.calabiVectorField l_tilde kbar (w t)) t) ∧
        ∀ w' : ℝ → EuclideanSpace ℝ T.BoundaryComp,
          T.IsCalabiFlow l_tilde kbar w₀ w' → EqOn w' w (Ici 0) := by
  obtain ⟨Ω, hΩ_comp, hΩ_sub, hΩ_trap⟩ := T.exists_compact_trapping_ccf hl hkbar w₀
  have hv_c1 : ContDiffOn ℝ 1 (T.calabiVectorField l_tilde kbar) (T.admissibleSpace l_tilde) :=
    (T.contDiffOn_calabiVectorField l_tilde kbar).of_le (by simp)
  have htrap_Ico : ∀ (Tmax : ℝ) (γ : ℝ → EuclideanSpace ℝ T.BoundaryComp),
      0 < Tmax → γ 0 = w₀ →
      (∀ t ∈ Ico 0 Tmax, γ t ∈ T.admissibleSpace l_tilde ∧
        HasDerivWithinAt γ (T.calabiVectorField l_tilde kbar (γ t)) (Ici 0) t) →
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

/-! ### 5. Spectral Gap on Compact Subsets and Exponential Convergence -/

/-- Uniform positive lower bound on the quadratic form $x^\top (-\Delta(w)) x$ over any compact
subset $\Omega \subset \mathcal{W}(\tilde{l})$: there exists $\mu > 0$ such that
$\mu \|x\|^2 \le x^\top (-\Delta(w)) x$ for all $w \in \Omega$ and all $x \in \mathbb{R}^B$. -/
theorem exists_spectralGap_discreteLaplacian {l_tilde : T.RedEdge → ℝ}
    {Ω : Set (EuclideanSpace ℝ T.BoundaryComp)} (hΩ : IsCompact Ω)
    (hΩ_sub : Ω ⊆ T.admissibleSpace l_tilde) :
    ∃ μ > 0, ∀ w ∈ Ω, ∀ x : EuclideanSpace ℝ T.BoundaryComp,
      μ * ‖x‖ ^ 2 ≤ dotProduct x.ofLp ((-T.discreteLaplacian l_tilde w) *ᵥ x.ofLp) := by
  by_cases hΩ_ne : Ω.Nonempty
  · let S : Set (EuclideanSpace ℝ T.BoundaryComp) := Metric.sphere 0 1
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    have hS_ne : S.Nonempty := by
      let i₀ : T.BoundaryComp := Classical.arbitrary T.BoundaryComp
      refine ⟨EuclideanSpace.single i₀ (1 : ℝ), ?_⟩
      simp [S]
    let q : EuclideanSpace ℝ T.BoundaryComp × EuclideanSpace ℝ T.BoundaryComp → ℝ :=
      fun p ↦ dotProduct p.2.ofLp ((-T.discreteLaplacian l_tilde p.1) *ᵥ p.2.ofLp)
    have hq_cont : ContinuousOn q (Ω ×ˢ S) := by
      have hterm : ∀ i j : T.BoundaryComp, ContinuousOn
          (fun p : EuclideanSpace ℝ T.BoundaryComp × EuclideanSpace ℝ T.BoundaryComp ↦
            p.2 i * (-T.discreteLaplacian l_tilde p.1 i j * p.2 j)) (Ω ×ˢ S) := by
        intro i j
        have h1 : ContinuousOn (fun p : EuclideanSpace ℝ T.BoundaryComp ×
            EuclideanSpace ℝ T.BoundaryComp ↦ p.2 i) (Ω ×ˢ S) :=
          ((EuclideanSpace.proj i).continuous.comp continuous_snd).continuousOn
        have h2 : ContinuousOn (fun p : EuclideanSpace ℝ T.BoundaryComp ×
            EuclideanSpace ℝ T.BoundaryComp ↦ -T.discreteLaplacian l_tilde p.1 i j) (Ω ×ˢ S) :=
          ((T.contDiffOn_discreteLaplacian_apply l_tilde i j).neg.continuousOn).comp
            continuous_fst.continuousOn (fun p hp ↦ hΩ_sub hp.1)
        have h3 : ContinuousOn (fun p : EuclideanSpace ℝ T.BoundaryComp ×
            EuclideanSpace ℝ T.BoundaryComp ↦ p.2 j) (Ω ×ˢ S) :=
          ((EuclideanSpace.proj j).continuous.comp continuous_snd).continuousOn
        exact h1.mul (h2.mul h3)
      have hinner : ∀ i : T.BoundaryComp, ContinuousOn
          (fun p : EuclideanSpace ℝ T.BoundaryComp × EuclideanSpace ℝ T.BoundaryComp ↦
            ∑ j : T.BoundaryComp,
              p.2 i * (-T.discreteLaplacian l_tilde p.1 i j * p.2 j)) (Ω ×ˢ S) := by
        intro i
        have hrec : ∀ t : Finset T.BoundaryComp, ContinuousOn
            (fun p : EuclideanSpace ℝ T.BoundaryComp × EuclideanSpace ℝ T.BoundaryComp ↦
              ∑ j ∈ t, p.2 i * (-T.discreteLaplacian l_tilde p.1 i j * p.2 j)) (Ω ×ˢ S) := by
          intro t
          induction t using Finset.induction_on with
          | empty => simpa using continuousOn_const
          | @insert j t hj ht =>
            exact ((hterm i j).add ht).congr fun p _ ↦ by simp [Finset.sum_insert hj]
        exact hrec Finset.univ
      have hsum : ContinuousOn
          (fun p : EuclideanSpace ℝ T.BoundaryComp × EuclideanSpace ℝ T.BoundaryComp ↦
            ∑ i : T.BoundaryComp, ∑ j : T.BoundaryComp,
              p.2 i * (-T.discreteLaplacian l_tilde p.1 i j * p.2 j)) (Ω ×ˢ S) := by
        have hrec : ∀ s : Finset T.BoundaryComp, ContinuousOn
            (fun p : EuclideanSpace ℝ T.BoundaryComp × EuclideanSpace ℝ T.BoundaryComp ↦
              ∑ i ∈ s, ∑ j : T.BoundaryComp,
                p.2 i * (-T.discreteLaplacian l_tilde p.1 i j * p.2 j)) (Ω ×ˢ S) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simpa using continuousOn_const
          | @insert i s hi hs =>
            exact ((hinner i).add hs).congr fun p _ ↦ by simp [Finset.sum_insert hi]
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
      exact (T.neg_discreteLaplacian_posDef (hΩ_sub hp₀_mem.1)).dotProduct_mulVec_pos hx_ne
    refine ⟨q p₀, hμ_pos, fun w hw x ↦ ?_⟩
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hxn_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let u : EuclideanSpace ℝ T.BoundaryComp := ‖x‖⁻¹ • x
      have huS : u ∈ S := by
        simp only [S, Metric.mem_sphere, dist_zero_right, u, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hxn_pos), inv_mul_cancel₀ hxn_pos.ne']
      have hmin : q p₀ ≤ q (w, u) := hp₀_min ⟨hw, huS⟩
      have hscale : dotProduct x.ofLp ((-T.discreteLaplacian l_tilde w) *ᵥ x.ofLp) =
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

/-- Uniform spectral lower bound for $(-\Delta(w))^2$ over a compact subset
$\Omega \subset \mathcal{W}(\tilde{l})$: $\|\Delta(w) x\|^2 \ge \mu^2 \|x\|^2$. -/
theorem norm_discreteLaplacianCLM_sq_ge_of_spectralGap {l_tilde : T.RedEdge → ℝ}
    {w x : EuclideanSpace ℝ T.BoundaryComp} {μ : ℝ} (hμ : 0 ≤ μ)
    (hgap : μ * ‖x‖ ^ 2 ≤ dotProduct x.ofLp ((-T.discreteLaplacian l_tilde w) *ᵥ x.ofLp)) :
    μ ^ 2 * ‖x‖ ^ 2 ≤ ‖T.discreteLaplacianCLM l_tilde w x‖ ^ 2 := by
  have hinner : inner ℝ x (-(T.discreteLaplacianCLM l_tilde w x)) =
      dotProduct x.ofLp ((-T.discreteLaplacian l_tilde w) *ᵥ x.ofLp) := by
    simp only [PiLp.inner_apply, PiLp.neg_apply, discreteLaplacianCLM_apply, RCLike.inner_apply,
      conj_trivial, dotProduct, Matrix.neg_mulVec, Pi.neg_apply]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hcs : dotProduct x.ofLp ((-T.discreteLaplacian l_tilde w) *ᵥ x.ofLp) ≤
      ‖x‖ * ‖T.discreteLaplacianCLM l_tilde w x‖ := by
    rw [← hinner]
    calc inner ℝ x (-(T.discreteLaplacianCLM l_tilde w x))
        ≤ |inner ℝ x (-(T.discreteLaplacianCLM l_tilde w x))| := le_abs_self _
      _ ≤ ‖x‖ * ‖-(T.discreteLaplacianCLM l_tilde w x)‖ := abs_real_inner_le_norm _ _
      _ = ‖x‖ * ‖T.discreteLaplacianCLM l_tilde w x‖ := by rw [norm_neg]
  have hlin : μ * ‖x‖ ≤ ‖T.discreteLaplacianCLM l_tilde w x‖ := by
    by_cases hx0 : ‖x‖ = 0
    · simp [hx0]
    · have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
      nlinarith
  have hsq := pow_le_pow_left₀ (mul_nonneg hμ (norm_nonneg x)) hlin 2
  simpa [mul_pow] using hsq

/-- Lipschitz bound on the inverse curvature diffeomorphism $K^{-1}$ on the compact image of
$\Omega \cup \{\bar{w}\}$: there exists $L > 0$ such that
$\|w - \bar{w}\| \le L \|K(w) - \bar{K}\|$ for all $w \in \Omega$. -/
theorem exists_lipschitz_inv_scaledCurvature_on_compact {l_tilde : T.RedEdge → ℝ}
    (hl : T.IsDiscreteMetric l_tilde)
    {Ω : Set (EuclideanSpace ℝ T.BoundaryComp)} (hΩ : IsCompact Ω)
    (hΩ_sub : Ω ⊆ T.admissibleSpace l_tilde)
    {wbar : EuclideanSpace ℝ T.BoundaryComp} (hwbar : wbar ∈ T.admissibleSpace l_tilde) :
    ∃ L > 0, ∀ w ∈ Ω,
      ‖w - wbar‖ ≤ L * ‖T.scaledCurvature l_tilde w - T.scaledCurvature l_tilde wbar‖ := by
  let Ω' : Set (EuclideanSpace ℝ T.BoundaryComp) := Ω ∪ {wbar}
  have hΩ'_comp : IsCompact Ω' := hΩ.union isCompact_singleton
  have hΩ'_sub : Ω' ⊆ T.admissibleSpace l_tilde :=
    Set.union_subset hΩ_sub (Set.singleton_subset_iff.mpr hwbar)
  let Kset : Set (EuclideanSpace ℝ T.BoundaryComp) := T.scaledCurvature l_tilde '' Ω'
  have hK_comp : IsCompact Kset :=
    hΩ'_comp.image_of_continuousOn
      ((T.contDiffOn_scaledCurvature l_tilde).continuousOn.mono hΩ'_sub)
  have hK_sub : Kset ⊆ T.posCurvatureSpace := by
    rintro _ ⟨u, hu, rfl⟩
    exact T.mapsTo_scaledCurvature l_tilde (hΩ'_sub hu)
  let kbar := T.scaledCurvature l_tilde wbar
  have hkbar_K : kbar ∈ Kset := ⟨wbar, Or.inr rfl, rfl⟩
  have hK_ne : Kset.Nonempty := ⟨kbar, hkbar_K⟩
  have hcoord_bounds : ∀ i : T.BoundaryComp, ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
      ∀ y ∈ Kset, a ≤ y i ∧ y i ≤ b := by
    intro i
    have hcont : ContinuousOn (fun y : EuclideanSpace ℝ T.BoundaryComp ↦ y i) Kset :=
      (EuclideanSpace.proj i).continuous.continuousOn
    obtain ⟨ymin, hymin_K, hymin⟩ := hK_comp.exists_isMinOn hK_ne hcont
    obtain ⟨ymax, hymax_K, hymax⟩ := hK_comp.exists_isMaxOn hK_ne hcont
    exact ⟨ymin i, ymax i, (T.mem_posCurvatureSpace_iff ymin).mp (hK_sub hymin_K) i,
      hymin hymax_K, fun y hy ↦ ⟨hymin hy, hymax hy⟩⟩
  choose a b ha_pos hab hK_box using hcoord_bounds
  let C : Set (EuclideanSpace ℝ T.BoundaryComp) :=
    {y | ∀ i : T.BoundaryComp, a i ≤ y i ∧ y i ≤ b i}
  have hC_sub_pos : C ⊆ T.posCurvatureSpace := fun y hy ↦
    (T.mem_posCurvatureSpace_iff y).mpr fun i ↦ lt_of_lt_of_le (ha_pos i) (hy i).1
  have hK_sub_C : Kset ⊆ C := fun y hy i ↦ hK_box i y hy
  have hC_conv : Convex ℝ C := by
    intro y₁ hy₁ y₂ hy₂ t₁ t₂ ht₁ ht₂ hsum i
    have h1 := hy₁ i
    have h2 := hy₂ i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    constructor
    · calc a i = t₁ * a i + t₂ * a i := by rw [← add_mul, hsum, one_mul]
        _ ≤ t₁ * y₁ i + t₂ * y₂ i :=
            add_le_add (mul_le_mul_of_nonneg_left h1.1 ht₁) (mul_le_mul_of_nonneg_left h2.1 ht₂)
    · calc t₁ * y₁ i + t₂ * y₂ i
          ≤ t₁ * b i + t₂ * b i :=
            add_le_add (mul_le_mul_of_nonneg_left h1.2 ht₁) (mul_le_mul_of_nonneg_left h2.2 ht₂)
        _ = b i := by rw [← add_mul, hsum, one_mul]
  have hC_comp : IsCompact C := by
    have hclosed : IsClosed C := by
      have hEq : C = ⋂ i : T.BoundaryComp,
          {y : EuclideanSpace ℝ T.BoundaryComp | a i ≤ y i ∧ y i ≤ b i} := by
        ext y; simp [C]
      rw [hEq]
      exact isClosed_iInter fun i ↦
        (isClosed_le continuous_const (EuclideanSpace.proj i).continuous).inter
          (isClosed_le (EuclideanSpace.proj i).continuous continuous_const)
    set Bmax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : T.BoundaryComp ↦ max |a i| |b i|)
    have hC_ball : C ⊆ Metric.closedBall (0 : EuclideanSpace ℝ T.BoundaryComp)
        (Real.sqrt (Fintype.card T.BoundaryComp) * Bmax) := by
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right]
      have hB_nn : 0 ≤ Bmax := by
        let i₀ : T.BoundaryComp := Classical.arbitrary T.BoundaryComp
        exact le_trans (le_trans (abs_nonneg (a i₀)) (le_max_left _ _))
          (Finset.le_sup' (f := fun i : T.BoundaryComp ↦ max |a i| |b i|) (Finset.mem_univ i₀))
      have hsq : ‖y‖ ^ 2 ≤ (Real.sqrt (Fintype.card T.BoundaryComp) * Bmax) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        have hterm : ∀ i : T.BoundaryComp, (y i) ^ 2 ≤ Bmax ^ 2 := by
          intro i
          have hi : |y i| ≤ Bmax := by
            have habs : |y i| ≤ max |a i| |b i| := by
              rw [abs_le]
              constructor
              · linarith [(hy i).1, neg_abs_le (a i), le_max_left |a i| |b i|]
              · linarith [(hy i).2, le_abs_self (b i), le_max_right |a i| |b i|]
            exact habs.trans
              (Finset.le_sup' (f := fun j : T.BoundaryComp ↦ max |a j| |b j|) (Finset.mem_univ i))
          have hsq' := pow_le_pow_left₀ (abs_nonneg (y i)) hi 2
          simpa [sq_abs] using hsq'
        calc ∑ i : T.BoundaryComp, (y i) ^ 2
            ≤ ∑ _i : T.BoundaryComp, Bmax ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
          _ = (Fintype.card T.BoundaryComp : ℝ) * Bmax ^ 2 := by simp
      have hle := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg y),
        Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hB_nn)] at hle
    exact (isCompact_closedBall (0 : EuclideanSpace ℝ T.BoundaryComp)
      (Real.sqrt (Fintype.card T.BoundaryComp) * Bmax)).of_isClosed_subset hclosed hC_ball
  let Φ := T.scaledCurvatureDiffeo hl
  have hΦ_symm_c1 : ContDiffOn ℝ 1 Φ.symm T.posCurvatureSpace :=
    (T.contDiffOn_scaledCurvatureDiffeo_symm hl).of_le (by simp)
  have hderiv_C : ContinuousOn (fun y ↦ ‖fderiv ℝ Φ.symm y‖) C :=
    ((hΦ_symm_c1.continuousOn_fderiv_of_isOpen T.isOpen_posCurvatureSpace (by simp)).mono
      hC_sub_pos).norm
  obtain ⟨y₀, -, hy₀_max⟩ := hC_comp.exists_isMaxOn ⟨kbar, hK_sub_C hkbar_K⟩ hderiv_C
  set L : ℝ := max (‖fderiv ℝ Φ.symm y₀‖) 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨L, hL_pos, fun w hw ↦ ?_⟩
  have hkw_C : T.scaledCurvature l_tilde w ∈ C := hK_sub_C ⟨w, Or.inl hw, rfl⟩
  have hkbar_C : kbar ∈ C := hK_sub_C hkbar_K
  let d : EuclideanSpace ℝ T.BoundaryComp := T.scaledCurvature l_tilde w - kbar
  let γ : ℝ → EuclideanSpace ℝ T.BoundaryComp := fun t ↦ kbar + t • d
  have hγ_C : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ C := fun t ht ↦ by
    have hconv := hC_conv hkbar_C hkw_C (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    convert hconv using 1
    simp only [γ, d]; module
  have hγ_diff : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ Φ.symm (γ s)) (fderiv ℝ Φ.symm (γ t) d) t := by
    intro t ht
    have hfd : HasFDerivAt Φ.symm (fderiv ℝ Φ.symm (γ t)) (γ t) :=
      ((hΦ_symm_c1.differentiableOn (by simp) (γ t) (hC_sub_pos (hγ_C t ht))).differentiableAt
        (T.isOpen_posCurvatureSpace.mem_nhds (hC_sub_pos (hγ_C t ht)))).hasFDerivAt
    have hline : HasDerivAt γ d t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const d).const_add kbar
    exact hfd.comp_hasDerivAt t hline
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s ↦ Φ.symm (γ s))
    (f' := fun s ↦ fderiv ℝ Φ.symm (γ s) d) (C := L * ‖d‖)
    (fun t ht ↦ (hγ_diff t ht).hasDerivWithinAt)
    (fun t ht ↦ by
      calc ‖fderiv ℝ Φ.symm (γ t) d‖
          ≤ ‖fderiv ℝ Φ.symm (γ t)‖ * ‖d‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ L * ‖d‖ := mul_le_mul_of_nonneg_right
            ((hy₀_max (hγ_C t ht)).trans (le_max_left _ _)) (norm_nonneg d))
    (convex_Icc (0 : ℝ) 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hγ1 : Φ.symm (γ 1) = w := by
    have h1 : γ 1 = Φ w := by simp [γ, d, Φ]
    rw [h1]
    exact Φ.left_inv (by rw [T.scaledCurvatureDiffeo_source hl]; exact hΩ_sub hw)
  have hγ0 : Φ.symm (γ 0) = wbar := by
    have h0 : γ 0 = Φ wbar := by simp [γ, kbar, Φ]
    rw [h0]
    exact Φ.left_inv (by rw [T.scaledCurvatureDiffeo_source hl]; exact hwbar)
  rw [hγ1, hγ0] at hmvt
  simpa [d] using hmvt

/-- **Long-time existence and exponential convergence of the combinatorial Calabi flow**: for any
ideally triangulated surface with boundary $(\Sigma, \mathcal{T})$, discrete hyperbolic metric
$\tilde{l} \in \mathbb{R}^E_{>0}$, prescribed positive boundary curvature
$\bar{K} \in \mathbb{R}^B_{>0}$, and initial conformal factor $w_0 \in \mathcal{W}(\tilde{l})$:
1. there exists a unique global forward solution $w : [0, \infty) \to \mathcal{W}(\tilde{l})$ to
   the combinatorial Calabi flow staying in a compact subset
   $\Omega \subset \mathcal{W}(\tilde{l})$;
2. letting $\bar{w} \in \mathcal{W}(\tilde{l})$ be the unique conformal factor with
   $K(\bar{w}) = \bar{K}$, there exist positive constants $C, \lambda > 0$ such that
   $\mathcal{C}(w(t)) \le e^{-2\lambda t} \mathcal{C}(w_0)$ and
   $\|w(t) - \bar{w}\| \le C e^{-\lambda t}$ for all $t \ge 0$ (hence $w(t) \to \bar{w}$
   exponentially fast). -/
theorem main_theorem_ccf {l_tilde : T.RedEdge → ℝ} (hl : T.IsDiscreteMetric l_tilde)
    {kbar w₀ : EuclideanSpace ℝ T.BoundaryComp} (hkbar : kbar ∈ T.posCurvatureSpace)
    (hw₀ : w₀ ∈ T.admissibleSpace l_tilde) :
    ∃ (Ω : Set (EuclideanSpace ℝ T.BoundaryComp))
      (w : ℝ → EuclideanSpace ℝ T.BoundaryComp)
      (wbar : EuclideanSpace ℝ T.BoundaryComp),
      IsCompact Ω ∧ Ω ⊆ T.admissibleSpace l_tilde ∧
      wbar ∈ T.admissibleSpace l_tilde ∧ T.scaledCurvature l_tilde wbar = kbar ∧
      T.IsCalabiFlow l_tilde kbar w₀ w ∧
      (∀ t ∈ Ici (0 : ℝ), w t ∈ Ω ∧ HasDerivAt w (T.calabiVectorField l_tilde kbar (w t)) t) ∧
      (∀ w' : ℝ → EuclideanSpace ℝ T.BoundaryComp,
        T.IsCalabiFlow l_tilde kbar w₀ w' → EqOn w' w (Ici 0)) ∧
      ∃ C > 0, ∃ lam > 0,
        (∀ t ≥ (0 : ℝ),
          T.calabiEnergy l_tilde kbar (w t) ≤
            Real.exp (-(2 * lam) * t) * T.calabiEnergy l_tilde kbar w₀ ∧
          ‖w t - wbar‖ ≤ C * Real.exp (-lam * t)) ∧
        Tendsto w atTop (𝓝 wbar) := by
  obtain ⟨Ω, hΩ_comp, hΩ_sub, w, hw_flow, hw_prop, hw_uniq⟩ :=
    T.existsUnique_global_ccf hl hkbar hw₀
  obtain ⟨wbar, ⟨hwbar_mem, hwbar_eq⟩, -⟩ := T.existsUnique_scaledCurvature_eq hl hkbar
  obtain ⟨μ, hμ_pos, hgap⟩ := T.exists_spectralGap_discreteLaplacian hΩ_comp hΩ_sub
  obtain ⟨L, hL_pos, hLip⟩ :=
    T.exists_lipschitz_inv_scaledCurvature_on_compact hl hΩ_comp hΩ_sub hwbar_mem
  have hC_decay : ∀ t ≥ (0 : ℝ),
      T.calabiEnergy l_tilde kbar (w t) ≤
        T.calabiEnergy l_tilde kbar w₀ * Real.exp (-(2 * μ ^ 2) * t) := by
    intro t ht
    have hV_cont : ContinuousOn (fun s ↦ T.calabiEnergy l_tilde kbar (w s)) (Ici 0) :=
      fun s hs ↦ (T.hasDerivWithinAt_calabiEnergy_along_ccf hw_flow hs).1.continuousWithinAt
    have hV_deriv : ∀ s ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun u ↦ T.calabiEnergy l_tilde kbar (w u))
          (-‖T.discreteLaplacianCLM l_tilde (w s)
            (T.scaledCurvature l_tilde (w s) - kbar)‖ ^ 2) (Ici s) s :=
      fun s hs ↦ (T.hasDerivWithinAt_calabiEnergy_along_ccf hw_flow hs).1.mono
        (Ici_subset_Ici.mpr hs)
    have hV_le : ∀ s ∈ Ici (0 : ℝ),
        -‖T.discreteLaplacianCLM l_tilde (w s)
          (T.scaledCurvature l_tilde (w s) - kbar)‖ ^ 2 ≤
        -(2 * μ ^ 2) * T.calabiEnergy l_tilde kbar (w s) := by
      intro s hs
      have hsq := T.norm_discreteLaplacianCLM_sq_ge_of_spectralGap hμ_pos.le
        (hgap (w s) (hw_prop s hs).1 (T.scaledCurvature l_tilde (w s) - kbar))
      rw [T.calabiEnergy_eq_half_norm_sq]
      linarith
    have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont hV_deriv hV_le ht
    simpa [hw_flow.1, sub_zero] using hgron
  set lam : ℝ := μ ^ 2
  have hlam_pos : 0 < lam := sq_pos_of_pos hμ_pos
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

end Papers.arxiv_2110_01142

end
