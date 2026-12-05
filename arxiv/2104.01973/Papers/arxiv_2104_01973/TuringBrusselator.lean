module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timoteo Carletti, Duccio Fanelli,
   "Dynamical systems on hypergraphs", arXiv:2104.01973 (v1), https://arxiv.org/abs/2104.01973.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01973.CoupledDynamics
public import Papers.arxiv_2104_01973.SpectralLaplacian
public import Mathlib.Basic.Complex.Basic

import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Turing Patterns and the Brusselator Model on Hypergraphs

This module formalizes Section 3.1 (``) of Timoteo Carletti and Duccio Fanelli,
*Dynamical systems on hypergraphs* (`arXiv:2104.01973v1`), covering:

1. Two-species reaction-diffusion systems on hypergraphs (`\eqref{eq:glodyn}`), equivalence with
   diagonal diffusive-like coupling (`\eqref{eq:maineq}`), and reduction to standard simple-graph
   reaction-diffusion on $2$-uniform hypergraphs (`CarlettiFanelli.tex:446`).
2. Linearization around a homogeneous equilibrium and the mode-wise quadratic dispersion
   relation (`\eqref{eq:reldisp}`), including the exact stability/instability criterion in terms
   of trace and determinant coefficients (`CarlettiFanelli.tex:469-470`).
3. The Brusselator reaction system on hypergraphs (`CarlettiFanelli.tex:471-488`), homogeneous
   equilibrium $(u_0, v_0) = (1, b / c)$, exact Fréchet Jacobian $\mathbf{J}_0$, and homogeneous
   stability for $c > 0$ and $b < c + 1$.
4. Joint satisfiability and Turing instability on a concrete $4$-vertex uniform hypergraph with
   power-law weight $\varphi(c) = c^{3/2}$ and benchmark parameters $b = 4$, $c = 6$,
   $D_u = 0.02$, $D_v = 0.17$ (`CarlettiFanelli.tex:472-488`, Fig. 3).

## Main declarations

- `Papers.arxiv_2104_01973.reactionDiffusionHypergraphRHS`: two-species reaction-diffusion vector
  field (`\eqref{eq:glodyn}`).
- `Papers.arxiv_2104_01973.reactionDiffusionHypergraphRHS_eq_diffusiveCoupledRHS`: identification
  with `diffusiveCoupledRHS` for diagonal diffusion $\mathbf{G}(u, v) = (D_u u, D_v v)$.
- `Papers.arxiv_2104_01973.reactionDiffusionHypergraphRHS_twoUniform_eq_lapMatrix`: reduction to
  the simple-graph Laplacian `H.primalGraph.lapMatrix ℝ` for $2$-uniform hypergraphs with
  $\varphi \equiv 1$.
- `Papers.arxiv_2104_01973.reactionJacobian`,
  `Papers.arxiv_2104_01973.turingModeMatrix`,
  `Papers.arxiv_2104_01973.turingModeMatrix_trace`,
  `Papers.arxiv_2104_01973.turingModeMatrix_det`,
  `Papers.arxiv_2104_01973.turingDispersionPoly`: linearized mode matrix and quadratic
  dispersion polynomial (`\eqref{eq:reldisp}`).
- `Papers.arxiv_2104_01973.turingUnstableAtMode`,
  `Papers.arxiv_2104_01973.turingUnstableAtMode_iff`,
  `Papers.arxiv_2104_01973.not_turingUnstable_of_stable_mode`: exact criterion for positive real
  part growth rates (`CarlettiFanelli.tex:469-470`).
- `Papers.arxiv_2104_01973.brusselatorF`,
  `Papers.arxiv_2104_01973.brusselatorG`,
  `Papers.arxiv_2104_01973.reactionDiffusionHypergraphRHS_brusselator_eq_zero`,
  `Papers.arxiv_2104_01973.hasFDerivAt_brusselator`,
  `Papers.arxiv_2104_01973.brusselator_trace_det`,
  `Papers.arxiv_2104_01973.brusselator_homog_stable`: Brusselator equilibrium, Jacobian, and
  homogeneous stability.
- `Papers.arxiv_2104_01973.fourVertexFullEdgeHypergraph`,
  `Papers.arxiv_2104_01973.brusselator_fourVertex_turing_instability`: concrete $4$-vertex
  hypergraph with $\varphi(c) = c^{3/2}$ exhibiting homogeneous stability at $\Lambda_H = 0$ and
  Turing instability at $\Lambda_H = -32$ under the benchmark parameters.

## Source correspondence

- `CarlettiFanelli.tex:438-446` (`\eqref{eq:glodyn}`): two-species hypergraph reaction-diffusion
  equations and network Laplacian limit.
- `CarlettiFanelli.tex:448-470` (`\eqref{eq:reldisp}`): linearization around $(u_0, v_0)$,
  dispersion quadratic, and positive/negative dispersion criteria.
- `CarlettiFanelli.tex:471-488` (``): Brusselator model on hypergraphs,
  homogeneous steady state $(1, b/c)$, and benchmark Turing pattern parameters.
-/

public section

namespace Papers.arxiv_2104_01973

open Matrix BigOperators

section TwoSpeciesReactionDiffusion

variable {V : Type*} (H : Hypergraph V) [Fintype H.vertexSet] [Fintype H.edgeSet]

/-- Two-species reaction-diffusion vector field on a hypergraph (`\eqref{eq:glodyn}`): at node
$i \in V(H)$, returns $(f(u_i, v_i) + D_u \sum_j L^H_{ij} u_j,\; g(u_i, v_i) + D_v \sum_j
L^H_{ij} v_j)$. -/
noncomputable def reactionDiffusionHypergraphRHS (φ : ℕ → ℝ) (Du Dv : ℝ)
    (f g : ℝ → ℝ → ℝ) (uv : (H.vertexSet → ℝ) × (H.vertexSet → ℝ)) :
    (H.vertexSet → ℝ) × (H.vertexSet → ℝ) :=
  (fun i ↦ f (uv.1 i) (uv.2 i) + Du * ∑ j : H.vertexSet, combHyperLaplacian H φ i j * uv.1 j,
   fun i ↦ g (uv.1 i) (uv.2 i) + Dv * ∑ j : H.vertexSet, combHyperLaplacian H φ i j * uv.2 j)

lemma reactionDiffusionHypergraphRHS_def (φ : ℕ → ℝ) (Du Dv : ℝ)
    (f g : ℝ → ℝ → ℝ) (uv : (H.vertexSet → ℝ) × (H.vertexSet → ℝ)) :
    reactionDiffusionHypergraphRHS H φ Du Dv f g uv =
      (fun i ↦
        f (uv.1 i) (uv.2 i) + Du * ∑ j : H.vertexSet, combHyperLaplacian H φ i j * uv.1 j,
       fun i ↦
        g (uv.1 i) (uv.2 i) + Dv * ∑ j : H.vertexSet, combHyperLaplacian H φ i j * uv.2 j) := by
  unfold reactionDiffusionHypergraphRHS; rfl

@[simp]
lemma reactionDiffusionHypergraphRHS_fst (φ : ℕ → ℝ) (Du Dv : ℝ)
    (f g : ℝ → ℝ → ℝ) (u v : H.vertexSet → ℝ) (i : H.vertexSet) :
    (reactionDiffusionHypergraphRHS H φ Du Dv f g (u, v)).1 i =
      f (u i) (v i) + Du * ∑ j : H.vertexSet, combHyperLaplacian H φ i j * u j := by
  unfold reactionDiffusionHypergraphRHS; rfl

@[simp]
lemma reactionDiffusionHypergraphRHS_snd (φ : ℕ → ℝ) (Du Dv : ℝ)
    (f g : ℝ → ℝ → ℝ) (u v : H.vertexSet → ℝ) (i : H.vertexSet) :
    (reactionDiffusionHypergraphRHS H φ Du Dv f g (u, v)).2 i =
      g (u i) (v i) + Dv * ∑ j : H.vertexSet, combHyperLaplacian H φ i j * v j := by
  unfold reactionDiffusionHypergraphRHS; rfl

/-- Specialization of `diffusiveCoupledRHS` (`\eqref{eq:maineq}`) with $\varepsilon = 1$,
$\mathbf{f}(u, v) = (f(u, v), g(u, v))$, and diagonal diffusion
$\mathbf{G}(u, v) = (D_u u, D_v v)$ reproduces the two-species hypergraph reaction-diffusion
system (`\eqref{eq:glodyn}`). -/
theorem reactionDiffusionHypergraphRHS_eq_diffusiveCoupledRHS
    (φ : ℕ → ℝ) (Du Dv : ℝ) (f g : ℝ → ℝ → ℝ) (u v : H.vertexSet → ℝ) (i : H.vertexSet) :
    diffusiveCoupledRHS H φ 1
      (fun z : Fin 2 → ℝ ↦ ![f (z 0) (z 1), g (z 0) (z 1)])
      (fun z : Fin 2 → ℝ ↦ ![Du * z 0, Dv * z 1])
      (fun k ↦ ![u k, v k]) i =
      ![(reactionDiffusionHypergraphRHS H φ Du Dv f g (u, v)).1 i,
        (reactionDiffusionHypergraphRHS H φ Du Dv f g (u, v)).2 i] := by
  ext idx
  fin_cases idx
  · simp only [diffusiveCoupledRHS_apply, Fin.zero_eta, Matrix.cons_val_zero, one_smul,
      Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      reactionDiffusionHypergraphRHS_fst]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  · simp only [diffusiveCoupledRHS_apply, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      one_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      reactionDiffusionHypergraphRHS_snd]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- When `H` is a $2$-uniform hypergraph on `Set.univ` and $\varphi \equiv 1$, replacing
$\mathbf{L}^H$ by `-H.primalGraph.lapMatrix ℝ` reduces `\eqref{eq:glodyn}` to the standard
two-species reaction-diffusion equations on the primal simple graph (`CarlettiFanelli.tex:446`). -/
theorem reactionDiffusionHypergraphRHS_twoUniform_eq_lapMatrix
    [Fintype V] [DecidableEq V] [DecidableRel H.primalGraph.Adj]
    (hV : H.vertexSet = Set.univ) (hu : H.IsUniform 2)
    (Du Dv : ℝ) (f g : ℝ → ℝ → ℝ) (u v : H.vertexSet → ℝ) :
    reactionDiffusionHypergraphRHS H (fun _ ↦ 1) Du Dv f g (u, v) =
      (fun i ↦ f (u i) (v i) -
        Du * ∑ j : H.vertexSet, H.primalGraph.lapMatrix ℝ (i : V) (j : V) * u j,
       fun i ↦ g (u i) (v i) -
        Dv * ∑ j : H.vertexSet, H.primalGraph.lapMatrix ℝ (i : V) (j : V) * v j) := by
  ext i
  · simp only [reactionDiffusionHypergraphRHS_fst]
    have hsum :
        (∑ j : H.vertexSet, combHyperLaplacian H (fun _ ↦ 1) i j * u j) =
          -∑ j : H.vertexSet, H.primalGraph.lapMatrix ℝ (i : V) (j : V) * u j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hL := combHyperLaplacian_twoUniform_eq_neg_lapMatrix H hV hu i j
      have hL' : combHyperLaplacian H (fun _ ↦ 1) i j =
          -H.primalGraph.lapMatrix ℝ (i : V) (j : V) := by linarith
      rw [hL', neg_mul]
    rw [hsum]
    ring
  · simp only [reactionDiffusionHypergraphRHS_snd]
    have hsum :
        (∑ j : H.vertexSet, combHyperLaplacian H (fun _ ↦ 1) i j * v j) =
          -∑ j : H.vertexSet, H.primalGraph.lapMatrix ℝ (i : V) (j : V) * v j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hL := combHyperLaplacian_twoUniform_eq_neg_lapMatrix H hV hu i j
      have hL' : combHyperLaplacian H (fun _ ↦ 1) i j =
          -H.primalGraph.lapMatrix ℝ (i : V) (j : V) := by linarith
      rw [hL', neg_mul]
    rw [hsum]
    ring

end TwoSpeciesReactionDiffusion

section DispersionRelation

/-- Reaction Jacobian matrix $\mathbf{J}_0 = \begin{pmatrix} \partial_u f & \partial_v f \\
\partial_u g & \partial_v g \end{pmatrix}$ at the homogeneous steady state
(`CarlettiFanelli.tex:464-469`). -/
def reactionJacobian (fu fv gu gv : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![fu, fv; gu, gv]

lemma reactionJacobian_def (fu fv gu gv : ℝ) :
    reactionJacobian fu fv gu gv = !![fu, fv; gu, gv] := by
  unfold reactionJacobian; rfl

@[simp]
lemma reactionJacobian_zero_zero (fu fv gu gv : ℝ) :
    reactionJacobian fu fv gu gv 0 0 = fu := by
  unfold reactionJacobian; rfl

@[simp]
lemma reactionJacobian_zero_one (fu fv gu gv : ℝ) :
    reactionJacobian fu fv gu gv 0 1 = fv := by
  unfold reactionJacobian; rfl

@[simp]
lemma reactionJacobian_one_zero (fu fv gu gv : ℝ) :
    reactionJacobian fu fv gu gv 1 0 = gu := by
  unfold reactionJacobian; rfl

@[simp]
lemma reactionJacobian_one_one (fu fv gu gv : ℝ) :
    reactionJacobian fu fv gu gv 1 1 = gv := by
  unfold reactionJacobian; rfl

/-- Linearized mode matrix $\mathbf{J}_0 + \Lambda_H^{(\alpha)} \mathrm{diag}(D_u, D_v)$ for
eigenmode $\alpha$ of $\mathbf{L}^H$ (`CarlettiFanelli.tex:450-463`). -/
def turingModeMatrix (fu fv gu gv Du Dv ΛH : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  reactionJacobian fu fv gu gv + ΛH • !![Du, 0; 0, Dv]

lemma turingModeMatrix_def (fu fv gu gv Du Dv ΛH : ℝ) :
    turingModeMatrix fu fv gu gv Du Dv ΛH =
      reactionJacobian fu fv gu gv + ΛH • !![Du, 0; 0, Dv] := by
  unfold turingModeMatrix; rfl

@[simp]
lemma turingModeMatrix_zero_zero (fu fv gu gv Du Dv ΛH : ℝ) :
    turingModeMatrix fu fv gu gv Du Dv ΛH 0 0 = fu + ΛH * Du := by
  unfold turingModeMatrix; rfl

@[simp]
lemma turingModeMatrix_zero_one (fu fv gu gv Du Dv ΛH : ℝ) :
    turingModeMatrix fu fv gu gv Du Dv ΛH 0 1 = fv := by
  simp [turingModeMatrix_def]

@[simp]
lemma turingModeMatrix_one_zero (fu fv gu gv Du Dv ΛH : ℝ) :
    turingModeMatrix fu fv gu gv Du Dv ΛH 1 0 = gu := by
  simp [turingModeMatrix_def]

@[simp]
lemma turingModeMatrix_one_one (fu fv gu gv Du Dv ΛH : ℝ) :
    turingModeMatrix fu fv gu gv Du Dv ΛH 1 1 = gv + ΛH * Dv := by
  unfold turingModeMatrix; rfl

/-- Trace of the mode matrix $\mathbf{J}_0 + \Lambda_H \mathrm{diag}(D_u, D_v)$ matching the
linear coefficient of the dispersion relation (`\eqref{eq:reldisp}`). -/
theorem turingModeMatrix_trace (fu fv gu gv Du Dv ΛH : ℝ) :
    Matrix.trace (turingModeMatrix fu fv gu gv Du Dv ΛH) = (fu + gv) + ΛH * (Du + Dv) := by
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, turingModeMatrix_zero_zero,
    turingModeMatrix_one_one]
  ring

/-- Determinant of the mode matrix $\mathbf{J}_0 + \Lambda_H \mathrm{diag}(D_u, D_v)$ matching the
constant term of the dispersion relation (`\eqref{eq:reldisp}`). -/
theorem turingModeMatrix_det (fu fv gu gv Du Dv ΛH : ℝ) :
    (turingModeMatrix fu fv gu gv Du Dv ΛH).det =
      (fu * gv - fv * gu) + ΛH * (Du * gv + Dv * fu) + Du * Dv * ΛH ^ 2 := by
  simp only [Matrix.det_fin_two, turingModeMatrix_zero_zero, turingModeMatrix_zero_one,
    turingModeMatrix_one_zero, turingModeMatrix_one_one]
  ring

/-- Quadratic dispersion polynomial (`\eqref{eq:reldisp}`):
$$\lambda^2 - \bigl[\mathrm{tr}\,\mathbf{J}_0 + \Lambda_H(D_u + D_v)\bigr]\lambda +
\bigl[\det\mathbf{J}_0 + \Lambda_H(D_u \partial_v g + D_v \partial_u f) + D_u D_v
\Lambda_H^2\bigr].$$ -/
def turingDispersionPoly (fu fv gu gv Du Dv ΛH : ℝ) (lam : ℂ) : ℂ :=
  lam ^ 2 - ((fu + gv + ΛH * (Du + Dv) : ℝ) : ℂ) * lam +
    (((fu * gv - fv * gu) + ΛH * (Du * gv + Dv * fu) + Du * Dv * ΛH ^ 2 : ℝ) : ℂ)

lemma turingDispersionPoly_def (fu fv gu gv Du Dv ΛH : ℝ) :
    turingDispersionPoly fu fv gu gv Du Dv ΛH = fun lam : ℂ ↦
      lam ^ 2 - ((fu + gv + ΛH * (Du + Dv) : ℝ) : ℂ) * lam +
        (((fu * gv - fv * gu) + ΛH * (Du * gv + Dv * fu) + Du * Dv * ΛH ^ 2 : ℝ) : ℂ) := by
  unfold turingDispersionPoly; rfl

@[simp]
lemma turingDispersionPoly_apply (fu fv gu gv Du Dv ΛH : ℝ) (lam : ℂ) :
    turingDispersionPoly fu fv gu gv Du Dv ΛH lam =
      lam ^ 2 - ((fu + gv + ΛH * (Du + Dv) : ℝ) : ℂ) * lam +
        (((fu * gv - fv * gu) + ΛH * (Du * gv + Dv * fu) + Du * Dv * ΛH ^ 2 : ℝ) : ℂ) := by
  unfold turingDispersionPoly; rfl

/-- Characteristic polynomial identity $\det(\mathbf{M}(\Lambda_H) - \lambda \mathbf{I}_2) =
\mathrm{turingDispersionPoly}(\lambda)$ connecting the mode matrix to `\eqref{eq:reldisp}`. -/
theorem det_turingModeMatrix_sub_scalar (fu fv gu gv Du Dv ΛH : ℝ) (lam : ℂ) :
    ((turingModeMatrix fu fv gu gv Du Dv ΛH).map (algebraMap ℝ ℂ) -
      lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      turingDispersionPoly fu fv gu gv Du Dv ΛH lam := by
  simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply,
    Matrix.one_apply, turingModeMatrix_zero_zero, turingModeMatrix_zero_one,
    turingModeMatrix_one_zero, turingModeMatrix_one_one, turingDispersionPoly_apply,
    Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte, smul_eq_mul, mul_one, mul_zero,
    sub_zero, Complex.coe_algebraMap]
  push_cast
  ring

/-- A Laplacian mode $\Lambda_H$ is Turing-unstable when the dispersion quadratic
`\eqref{eq:reldisp}` admits a root $\lambda \in \mathbb{C}$ with strictly positive real part
$\mathrm{Re}(\lambda) > 0$ (`CarlettiFanelli.tex:469`). -/
def turingUnstableAtMode (fu fv gu gv Du Dv ΛH : ℝ) : Prop :=
  ∃ lam : ℂ, turingDispersionPoly fu fv gu gv Du Dv ΛH lam = 0 ∧ 0 < lam.re

lemma turingUnstableAtMode_def (fu fv gu gv Du Dv ΛH : ℝ) :
    turingUnstableAtMode fu fv gu gv Du Dv ΛH =
      ∃ lam : ℂ, turingDispersionPoly fu fv gu gv Du Dv ΛH lam = 0 ∧ 0 < lam.re := by
  unfold turingUnstableAtMode; rfl

private lemma monic_real_quad_root_re_gt_zero_iff (T Δ : ℝ) :
    (∃ lam : ℂ, lam ^ 2 - (T : ℂ) * lam + (Δ : ℂ) = 0 ∧ 0 < lam.re) ↔
      0 < T ∨ Δ < 0 := by
  have hform : ∀ lam : ℂ,
      lam ^ 2 - (T : ℂ) * lam + (Δ : ℂ) = 1 * (lam * lam) + (-(T : ℂ)) * lam + (Δ : ℂ) := by
    intro lam; ring
  simp_rw [hform]
  by_cases hd : 0 ≤ T ^ 2 - 4 * Δ
  · set r : ℝ := Real.sqrt (T ^ 2 - 4 * Δ)
    have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
    have hr_sq : r ^ 2 = T ^ 2 - 4 * Δ := Real.sq_sqrt hd
    have hdisc : discrim (1 : ℂ) (-(T : ℂ)) (Δ : ℂ) = (r : ℂ) * (r : ℂ) := by
      have hrc : (r : ℂ) * (r : ℂ) = ((T ^ 2 - 4 * Δ : ℝ) : ℂ) := by
        calc
          (r : ℂ) * (r : ℂ) = ((r ^ 2 : ℝ) : ℂ) := by push_cast; ring
          _ = ((T ^ 2 - 4 * Δ : ℝ) : ℂ) := by rw [hr_sq]
      rw [hrc, discrim]
      push_cast
      ring
    simp_rw [quadratic_eq_zero_iff (one_ne_zero : (1 : ℂ) ≠ 0) hdisc]
    constructor
    · rintro ⟨lam, hlam | hlam, hre⟩
      · have hre_eq : lam.re = (T + r) / 2 := by
          rw [hlam]
          simp [Complex.add_re, Complex.ofReal_re]
        rw [hre_eq] at hre
        have hTr : 0 < T + r := by linarith
        by_cases hT : 0 < T
        · exact Or.inl hT
        · right
          push Not at hT
          have h1 : -T < r := by linarith
          have h2 : (-T) ^ 2 < r ^ 2 := sq_lt_sq.mpr (by
            rw [abs_of_nonneg (by linarith), abs_of_nonneg hr_nonneg]
            exact h1)
          rw [hr_sq] at h2
          linarith
      · have hre_eq : lam.re = (T - r) / 2 := by
          rw [hlam]
          simp [Complex.sub_re, Complex.ofReal_re]
        rw [hre_eq] at hre
        have hTr : 0 < T + r := by linarith
        by_cases hT : 0 < T
        · exact Or.inl hT
        · right
          push Not at hT
          have h1 : -T < r := by linarith
          have h2 : (-T) ^ 2 < r ^ 2 := sq_lt_sq.mpr (by
            rw [abs_of_nonneg (by linarith), abs_of_nonneg hr_nonneg]
            exact h1)
          rw [hr_sq] at h2
          linarith
    · intro hcond
      refine ⟨(-(-(T : ℂ)) + (r : ℂ)) / (2 * 1), Or.inl rfl, ?_⟩
      simp only [neg_neg, mul_one, Complex.div_ofNat_re, Complex.add_re, Complex.ofReal_re]
      rcases hcond with hT | hΔ
      · linarith
      · have hTr : 0 < T + r := by
          by_contra hle
          push Not at hle
          have h1 : r ≤ -T := by linarith
          have h2 : r ^ 2 ≤ (-T) ^ 2 := sq_le_sq.mpr (by
            rw [abs_of_nonneg hr_nonneg, abs_of_nonneg (by linarith)]
            exact h1)
          rw [hr_sq] at h2
          linarith
        linarith
  · push Not at hd
    set r : ℝ := Real.sqrt (-(T ^ 2 - 4 * Δ))
    have hr_sq : r ^ 2 = -(T ^ 2 - 4 * Δ) := Real.sq_sqrt (by linarith)
    have hdisc : discrim (1 : ℂ) (-(T : ℂ)) (Δ : ℂ) =
        ((r : ℂ) * Complex.I) * ((r : ℂ) * Complex.I) := by
      have hrc : ((r : ℂ) * Complex.I) * ((r : ℂ) * Complex.I) = ((T ^ 2 - 4 * Δ : ℝ) : ℂ) := by
        calc
          ((r : ℂ) * Complex.I) * ((r : ℂ) * Complex.I)
            = ((r ^ 2 : ℝ) : ℂ) * (Complex.I * Complex.I) := by push_cast; ring
          _ = ((-(T ^ 2 - 4 * Δ) : ℝ) : ℂ) * (-1) := by rw [hr_sq, Complex.I_mul_I]
          _ = ((T ^ 2 - 4 * Δ : ℝ) : ℂ) := by push_cast; ring
      rw [hrc, discrim]
      push_cast
      ring
    simp_rw [quadratic_eq_zero_iff (one_ne_zero : (1 : ℂ) ≠ 0) hdisc]
    constructor
    · rintro ⟨lam, hlam | hlam, hre⟩
      · have hre_eq : lam.re = T / 2 := by
          rw [hlam]
          simp [Complex.add_re, Complex.ofReal_re]
        rw [hre_eq] at hre
        exact Or.inl (by linarith)
      · have hre_eq : lam.re = T / 2 := by
          rw [hlam]
          simp [Complex.sub_re, Complex.ofReal_re]
        rw [hre_eq] at hre
        exact Or.inl (by linarith)
    · intro hcond
      have hT : 0 < T := by
        rcases hcond with hT | hΔ
        · exact hT
        · exfalso
          have hT2 : 0 ≤ T ^ 2 := sq_nonneg T
          linarith
      refine ⟨(-(-(T : ℂ)) + (r : ℂ) * Complex.I) / (2 * 1), Or.inl rfl, ?_⟩
      simp only [neg_neg, mul_one, Complex.div_ofNat_re, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
        sub_self, add_zero]
      linarith

/-- **Routh-Hurwitz / Dispersion Instability Equivalence (`CarlettiFanelli.tex:469-470`)**:
the mode dispersion quadratic `\eqref{eq:reldisp}` has a root with strictly positive real part
if and only if either its trace term $(f_u + g_v) + \Lambda_H(D_u + D_v)$ is strictly positive
or its determinant term $(f_u g_v - f_v g_u) + \Lambda_H(D_u g_v + D_v f_u) + D_u D_v \Lambda_H^2$
is strictly negative. -/
theorem turingUnstableAtMode_iff (fu fv gu gv Du Dv ΛH : ℝ) :
    turingUnstableAtMode fu fv gu gv Du Dv ΛH ↔
      0 < (fu + gv) + ΛH * (Du + Dv) ∨
        (fu * gv - fv * gu) + ΛH * (Du * gv + Dv * fu) + Du * Dv * ΛH ^ 2 < 0 := by
  rw [turingUnstableAtMode_def]
  have hrew : ∀ lam : ℂ,
      turingDispersionPoly fu fv gu gv Du Dv ΛH lam =
        lam ^ 2 - (((fu + gv) + ΛH * (Du + Dv) : ℝ) : ℂ) * lam +
          (((fu * gv - fv * gu) + ΛH * (Du * gv + Dv * fu) + Du * Dv * ΛH ^ 2 : ℝ) : ℂ) := by
    intro lam
    simp only [turingDispersionPoly_apply]
  simp_rw [hrew]
  exact monic_real_quad_root_re_gt_zero_iff _ _
/-- **Stability when the dispersion relation is negative (`CarlettiFanelli.tex:469-470`)**:
when the mode trace term is strictly negative and the mode determinant term is strictly positive,
no root of `\eqref{eq:reldisp}` has positive real part (every perturbation decays exponentially
back to the homogeneous equilibrium). -/
theorem not_turingUnstable_of_stable_mode {fu fv gu gv Du Dv ΛH : ℝ}
    (htr : (fu + gv) + ΛH * (Du + Dv) < 0)
    (hdet : 0 < (fu * gv - fv * gu) + ΛH * (Du * gv + Dv * fu) + Du * Dv * ΛH ^ 2) :
    ¬ turingUnstableAtMode fu fv gu gv Du Dv ΛH := by
  rw [turingUnstableAtMode_iff]
  push Not
  exact ⟨by linarith, by linarith⟩

end DispersionRelation

section BrusselatorModel

/-- First species reaction term $f(u, v) = 1 - (b + 1)u + c u^2 v$ of the Brusselator model
(`CarlettiFanelli.tex:472`). -/
def brusselatorF (b c u v : ℝ) : ℝ :=
  1 - (b + 1) * u + c * u ^ 2 * v

lemma brusselatorF_def (b c u v : ℝ) :
    brusselatorF b c u v = 1 - (b + 1) * u + c * u ^ 2 * v := by
  unfold brusselatorF; rfl

@[simp]
lemma brusselatorF_apply (b c u v : ℝ) :
    brusselatorF b c u v = 1 - (b + 1) * u + c * u ^ 2 * v := by
  unfold brusselatorF; rfl

/-- Second species reaction term $g(u, v) = b u - c u^2 v$ of the Brusselator model
(`CarlettiFanelli.tex:472`). -/
def brusselatorG (b c u v : ℝ) : ℝ :=
  b * u - c * u ^ 2 * v

lemma brusselatorG_def (b c u v : ℝ) :
    brusselatorG b c u v = b * u - c * u ^ 2 * v := by
  unfold brusselatorG; rfl

@[simp]
lemma brusselatorG_apply (b c u v : ℝ) :
    brusselatorG b c u v = b * u - c * u ^ 2 * v := by
  unfold brusselatorG; rfl

/-- First Brusselator reaction vanishes at $(u_0, v_0) = (1, b / c)$ for $c \neq 0$
(`CarlettiFanelli.tex:486`). -/
theorem brusselatorF_eq_zero (b : ℝ) {c : ℝ} (hc : c ≠ 0) :
    brusselatorF b c 1 (b / c) = 0 := by
  rw [brusselatorF_apply]
  field_simp [hc]
  ring

/-- Second Brusselator reaction vanishes at $(u_0, v_0) = (1, b / c)$ for $c \neq 0$
(`CarlettiFanelli.tex:486`). -/
theorem brusselatorG_eq_zero (b : ℝ) {c : ℝ} (hc : c ≠ 0) :
    brusselatorG b c 1 (b / c) = 0 := by
  rw [brusselatorG_apply]
  field_simp [hc]
  ring

/-- The spatially homogeneous configuration $u_i \equiv 1$, $v_i \equiv b / c$ is an exact
equilibrium of the hypergraph reaction-diffusion system (`\eqref{eq:glodyn}`) on every finite
hypergraph (`CarlettiFanelli.tex:486`). -/
theorem reactionDiffusionHypergraphRHS_brusselator_eq_zero
    {V : Type*} (H : Hypergraph V) [Fintype H.vertexSet] [Fintype H.edgeSet]
    (φ : ℕ → ℝ) (Du Dv b : ℝ) {c : ℝ} (hc : c ≠ 0) :
    reactionDiffusionHypergraphRHS H φ Du Dv (brusselatorF b c) (brusselatorG b c)
      (fun _ ↦ 1, fun _ ↦ b / c) = (0, 0) := by
  ext i
  · simp only [reactionDiffusionHypergraphRHS_fst, Pi.zero_apply, brusselatorF_eq_zero b hc,
      zero_add, mul_one, combHyperLaplacian_row_sum, mul_zero]
  · simp only [reactionDiffusionHypergraphRHS_snd, Pi.zero_apply, brusselatorG_eq_zero b hc,
      zero_add, ← Finset.sum_mul, combHyperLaplacian_row_sum, zero_mul, mul_zero]

/-- Continuous linear map on $\mathbb{R} \times \mathbb{R}$ represented by a $2 \times 2$ real
matrix in the standard coordinates. -/
noncomputable def matrixToProdCLM (J : Matrix (Fin 2) (Fin 2) ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (J 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + J 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (J 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + J 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma matrixToProdCLM_def (J : Matrix (Fin 2) (Fin 2) ℝ) :
    matrixToProdCLM J =
      (J 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + J 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (J 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + J 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
  unfold matrixToProdCLM; rfl

@[simp]
lemma matrixToProdCLM_fst (J : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) :
    (matrixToProdCLM J p).1 = J 0 0 * p.1 + J 0 1 * p.2 := by
  unfold matrixToProdCLM; rfl

@[simp]
lemma matrixToProdCLM_snd (J : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) :
    (matrixToProdCLM J p).2 = J 1 0 * p.1 + J 1 1 * p.2 := by
  unfold matrixToProdCLM; rfl

/-- Exact Fréchet derivative of the Brusselator reaction vector field $(f, g)$ at the
homogeneous steady state $(1, b / c)$ (`c ≠ 0`), proving that its Jacobian matrix is
$\mathbf{J}_0 = \begin{pmatrix} b - 1 & c \\ -b & -c \end{pmatrix}$. -/
theorem hasFDerivAt_brusselator (b : ℝ) {c : ℝ} (hc : c ≠ 0) :
    HasFDerivAt
      (fun p : ℝ × ℝ ↦ (brusselatorF b c p.1 p.2, brusselatorG b c p.1 p.2))
      (matrixToProdCLM (reactionJacobian (b - 1) c (-b) (-c)))
      (1, b / c) := by
  have hu : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) ((1 : ℝ), b / c) :=
    hasFDerivAt_fst
  have hv : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) ((1 : ℝ), b / c) :=
    hasFDerivAt_snd
  have hu2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2)
      ((2 • ((1 : ℝ), b / c).1 ^ (2 - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) ((1 : ℝ), b / c) :=
    hu.pow 2
  have hu2v : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2 * p.2)
      ((1 : ℝ) ^ 2 • ContinuousLinearMap.snd ℝ ℝ ℝ +
        (b / c) • ((2 • ((1 : ℝ), b / c).1 ^ (2 - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ))
      ((1 : ℝ), b / c) :=
    hu2.mul hv
  have hcu2v : HasFDerivAt (fun p : ℝ × ℝ ↦ c * (p.1 ^ 2 * p.2))
      (c • ((1 : ℝ) ^ 2 • ContinuousLinearMap.snd ℝ ℝ ℝ +
        (b / c) • ((2 • ((1 : ℝ), b / c).1 ^ (2 - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ)))
      ((1 : ℝ), b / c) :=
    hu2v.const_mul c
  have hf_raw : HasFDerivAt
      (fun p : ℝ × ℝ ↦ 1 - (b + 1) * p.1 + c * (p.1 ^ 2 * p.2))
      ((0 - (b + 1) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        c • ((1 : ℝ) ^ 2 • ContinuousLinearMap.snd ℝ ℝ ℝ +
          (b / c) • ((2 • ((1 : ℝ), b / c).1 ^ (2 - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ)))
      ((1 : ℝ), b / c) :=
    ((hasFDerivAt_const (1 : ℝ) ((1 : ℝ), b / c)).sub (hu.const_mul (b + 1))).add hcu2v
  have hg_raw : HasFDerivAt
      (fun p : ℝ × ℝ ↦ b * p.1 - c * (p.1 ^ 2 * p.2))
      (b • ContinuousLinearMap.fst ℝ ℝ ℝ -
        c • ((1 : ℝ) ^ 2 • ContinuousLinearMap.snd ℝ ℝ ℝ +
          (b / c) • ((2 • ((1 : ℝ), b / c).1 ^ (2 - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ)))
      ((1 : ℝ), b / c) :=
    (hu.const_mul b).sub hcu2v
  have hcb : c * (b / c) = b := mul_div_cancel₀ b hc
  have hf_eq :
      ((0 - (b + 1) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        c • ((1 : ℝ) ^ 2 • ContinuousLinearMap.snd ℝ ℝ ℝ +
          (b / c) • ((2 • ((1 : ℝ), b / c).1 ^ (2 - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ))) =
        (reactionJacobian (b - 1) c (-b) (-c)) 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (reactionJacobian (b - 1) c (-b) (-c)) 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    refine ContinuousLinearMap.ext fun p ↦ ?_
    simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply, sub_apply,
      zero_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      reactionJacobian_zero_zero, reactionJacobian_zero_one]
    calc
      0 - (b + 1) * p.1 + c * (1 ^ 2 * p.2 + b / c * (2 * 1 ^ (2 - 1) * p.1))
        = 0 - (b + 1) * p.1 + c * p.2 + 2 * (c * (b / c)) * p.1 := by norm_num; ring
      _ = (b - 1) * p.1 + c * p.2 := by rw [hcb]; ring
  have hg_eq :
      (b • ContinuousLinearMap.fst ℝ ℝ ℝ -
        c • ((1 : ℝ) ^ 2 • ContinuousLinearMap.snd ℝ ℝ ℝ +
          (b / c) • ((2 • ((1 : ℝ), b / c).1 ^ (2 - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ))) =
        (reactionJacobian (b - 1) c (-b) (-c)) 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (reactionJacobian (b - 1) c (-b) (-c)) 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    refine ContinuousLinearMap.ext fun p ↦ ?_
    simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', sub_apply, add_apply,
      smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      reactionJacobian_one_zero, reactionJacobian_one_one]
    calc
      b * p.1 - c * (1 ^ 2 * p.2 + b / c * (2 * 1 ^ (2 - 1) * p.1))
        = b * p.1 - c * p.2 - 2 * (c * (b / c)) * p.1 := by norm_num; ring
      _ = -b * p.1 + -c * p.2 := by rw [hcb]; ring
  rw [hf_eq] at hf_raw
  rw [hg_eq] at hg_raw
  have hfun :
      (fun p : ℝ × ℝ ↦ (1 - (b + 1) * p.1 + c * (p.1 ^ 2 * p.2),
        b * p.1 - c * (p.1 ^ 2 * p.2))) =
        fun p : ℝ × ℝ ↦ (brusselatorF b c p.1 p.2, brusselatorG b c p.1 p.2) := by
    ext p <;> simp [brusselatorF_apply, brusselatorG_apply, mul_assoc]
  rw [← hfun, matrixToProdCLM_def]
  exact hf_raw.prodMk hg_raw

/-- Trace and determinant of the Brusselator equilibrium Jacobian $\mathbf{J}_0$:
$\mathrm{tr}\,\mathbf{J}_0 = b - 1 - c$ and $\det\mathbf{J}_0 = c$. -/
theorem brusselator_trace_det (b c : ℝ) :
    Matrix.trace (reactionJacobian (b - 1) c (-b) (-c)) = b - 1 - c ∧
      (reactionJacobian (b - 1) c (-b) (-c)).det = c := by
  refine ⟨?_, ?_⟩
  · simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, reactionJacobian_zero_zero,
      reactionJacobian_one_one]
    ring
  · simp only [Matrix.det_fin_two, reactionJacobian_zero_zero, reactionJacobian_zero_one,
      reactionJacobian_one_zero, reactionJacobian_one_one]
    ring

/-- Homogeneous stability of the Brusselator steady state $(1, b / c)$ under spatially uniform
perturbations ($\Lambda_H = 0$) whenever $c > 0$ and $b < c + 1$. -/
theorem brusselator_homog_stable {b c Du Dv : ℝ} (hc : 0 < c) (hb : b < c + 1) :
    ¬ turingUnstableAtMode (b - 1) c (-b) (-c) Du Dv 0 := by
  refine not_turingUnstable_of_stable_mode ?_ ?_
  · linarith
  · have hdet : ((b - 1) * (-c) - c * (-b)) + 0 * (Du * (-c) + Dv * (b - 1)) +
        Du * Dv * 0 ^ 2 = c := by ring
    linarith

end BrusselatorModel

section FourVertexBenchmark

/-- Concrete $4$-vertex uniform hypergraph on `Fin 4` containing the single full hyperedge
`Set.univ` of cardinality $4$. -/
@[expose] def fourVertexFullEdgeHypergraph : Hypergraph (Fin 4) where
  vertexSet := Set.univ
  edgeSet := {Set.univ}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

@[simp]
lemma fourVertexFullEdgeHypergraph_vertexSet :
    fourVertexFullEdgeHypergraph.vertexSet = Set.univ := rfl

@[simp]
lemma fourVertexFullEdgeHypergraph_edgeSet :
    fourVertexFullEdgeHypergraph.edgeSet = {Set.univ} := rfl

noncomputable instance instFintypeFourVertexVertexSet :
    Fintype fourVertexFullEdgeHypergraph.vertexSet :=
  Fintype.ofEquiv (Fin 4) (Equiv.Set.univ (Fin 4)).symm

noncomputable instance instFintypeFourVertexEdgeSet :
    Fintype fourVertexFullEdgeHypergraph.edgeSet :=
  ⟨{⟨Set.univ, rfl⟩}, by
    intro α
    have hp : (α : Set (Fin 4)) ∈ ({Set.univ} : Set (Set (Fin 4))) := α.property
    exact Finset.mem_singleton.mpr (Subtype.ext (Set.mem_singleton_iff.mp hp))⟩

private lemma powerWeight_three_halves_four : powerWeight (3 / 2) 4 = 8 := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
  simp only [powerWeight_apply, Nat.cast_ofNat]
  rw [h4, ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp : ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  rw [hexp, Real.rpow_natCast, h8]

private lemma powerWeight_three_halves_one : powerWeight (3 / 2) 1 = 1 := by
  simp [powerWeight_apply]

/-- For every pair of distinct vertices $i \neq j$ in `fourVertexFullEdgeHypergraph`, the
weighted adjacency entry with $\varphi(c) = c^{3/2}$ equals $4^{3/2} = 8$. -/
theorem weightedAdjMatrix_fourVertexFullEdge_of_ne
    {i j : fourVertexFullEdgeHypergraph.vertexSet} (hij : i ≠ j) :
    weightedAdjMatrix fourVertexFullEdgeHypergraph (powerWeight (3 / 2)) i j = 8 := by
  rw [weightedAdjMatrix_apply_of_ne fourVertexFullEdgeHypergraph (powerWeight (3 / 2)) hij,
    rawWeightedAdjMatrix_apply]
  let α₀ : fourVertexFullEdgeHypergraph.edgeSet := ⟨Set.univ, rfl⟩
  rw [Finset.sum_eq_single α₀]
  · have hcard : (α₀ : Set (Fin 4)).ncard = 4 := by
      simp [α₀]
    rw [incidenceMatrix_apply_of_mem fourVertexFullEdgeHypergraph (by simp [α₀]),
      incidenceMatrix_apply_of_mem fourVertexFullEdgeHypergraph (by simp [α₀]),
      hcard, powerWeight_three_halves_four]
    ring
  · intro α _ hα
    exfalso
    apply hα
    have hp : (α : Set (Fin 4)) ∈ ({Set.univ} : Set (Set (Fin 4))) := α.property
    exact Subtype.ext (Set.mem_singleton_iff.mp hp)
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ α₀))

/-- Every vertex in `fourVertexFullEdgeHypergraph` has weighted degree
$d_i = \varphi(1) + 3 \cdot 4^{3/2} = 1 + 24 = 25$ under $\varphi(c) = c^{3/2}$. -/
theorem nodeWeightedDegree_fourVertexFullEdge
    (i : fourVertexFullEdgeHypergraph.vertexSet) :
    nodeWeightedDegree fourVertexFullEdgeHypergraph (powerWeight (3 / 2)) i = 25 := by
  classical
  rw [nodeWeightedDegree_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    weightedAdjMatrix_apply_diag, powerWeight_three_halves_one]
  have hsum :
      ∑ j ∈ Finset.univ.erase i,
        weightedAdjMatrix fourVertexFullEdgeHypergraph (powerWeight (3 / 2)) i j = 24 := by
    have hconst :
        ∑ j ∈ Finset.univ.erase i,
          weightedAdjMatrix fourVertexFullEdgeHypergraph (powerWeight (3 / 2)) i j =
          ∑ _j ∈ Finset.univ.erase i, (8 : ℝ) :=
      Finset.sum_congr rfl fun j hj ↦
        weightedAdjMatrix_fourVertexFullEdge_of_ne (Ne.symm (Finset.ne_of_mem_erase hj))
    have hcard : Fintype.card fourVertexFullEdgeHypergraph.vertexSet = 4 := by
      rw [@Fintype.card_congr fourVertexFullEdgeHypergraph.vertexSet (Fin 4) _ _
        (Equiv.Set.univ (Fin 4)), Fintype.card_fin]
    rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      hcard]
    norm_num
  rw [hsum]
  norm_num

/-- Every zero-sum vector $w$ on `fourVertexFullEdgeHypergraph` is an eigenvector of
$\mathbf{L}^H$ with exact integer eigenvalue $\Lambda_H = -32$ under $\varphi(c) = c^{3/2}$. -/
theorem combHyperLaplacian_fourVertexFullEdge_mulVec_of_sum_eq_zero
    (w : fourVertexFullEdgeHypergraph.vertexSet → ℝ) (hw : ∑ i, w i = 0) :
    combHyperLaplacian fourVertexFullEdgeHypergraph (powerWeight (3 / 2)) *ᵥ w = (-32 : ℝ) • w := by
  ext i
  simp only [Matrix.mulVec, dotProduct, combHyperLaplacian_apply, Pi.smul_apply, smul_eq_mul,
    sub_mul, Finset.sum_sub_distrib]
  have h1 :
      ∑ j : fourVertexFullEdgeHypergraph.vertexSet,
        weightedAdjMatrix fourVertexFullEdgeHypergraph (powerWeight (3 / 2)) i j * w j =
        ∑ j : fourVertexFullEdgeHypergraph.vertexSet,
          (8 * w j - if i = j then 7 * w j else 0) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, weightedAdjMatrix_apply_diag, powerWeight_three_halves_one]
      ring
    · simp only [hij, ↓reduceIte, sub_zero, weightedAdjMatrix_fourVertexFullEdge_of_ne hij]
  rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hw, mul_zero, zero_sub]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    nodeWeightedDegree_fourVertexFullEdge]
  ring

/-- The concrete zero-sum perturbation $w_0 = (1, -1, 0, 0)$ is a non-zero eigenvector of
$\mathbf{L}^H$ with eigenvalue $\Lambda_H = -32$ on `fourVertexFullEdgeHypergraph`. -/
theorem exists_eigenvector_neg_32_fourVertexFullEdge :
    ∃ w : fourVertexFullEdgeHypergraph.vertexSet → ℝ,
      w ≠ 0 ∧
        combHyperLaplacian fourVertexFullEdgeHypergraph (powerWeight (3 / 2)) *ᵥ w =
          (-32 : ℝ) • w := by
  let w₀ : fourVertexFullEdgeHypergraph.vertexSet → ℝ :=
    fun i ↦ (![1, -1, 0, 0] : Fin 4 → ℝ) (i : Fin 4)
  refine ⟨w₀, ?_, combHyperLaplacian_fourVertexFullEdge_mulVec_of_sum_eq_zero w₀ ?_⟩
  · intro hzero
    have h0 := congr_fun hzero ⟨0, trivial⟩
    simp [w₀] at h0
  · have hsum :
        (∑ i : fourVertexFullEdgeHypergraph.vertexSet, w₀ i) =
          ∑ x : Fin 4, (![1, -1, 0, 0] : Fin 4 → ℝ) x :=
      Equiv.sum_comp (Equiv.Set.univ (Fin 4)) (fun x : Fin 4 ↦ (![1, -1, 0, 0] : Fin 4 → ℝ) x)
    rw [hsum]
    simp [Fin.sum_univ_four]

/-- Under the benchmark parameters $b = 4, c = 6, D_u = 0.02, D_v = 0.17$
(`CarlettiFanelli.tex:472, 486`), the homogeneous Brusselator equilibrium $(1, 2/3)$ is stable
against spatially uniform perturbations ($\Lambda_H = 0$). -/
theorem brusselator_benchmark_homog_stable :
    ¬ turingUnstableAtMode (4 - 1) 6 (-4) (-6) 0.02 0.17 0 :=
  brusselator_homog_stable (by norm_num) (by norm_num)

/-- Under the benchmark parameters $b = 4, c = 6, D_u = 0.02, D_v = 0.17$, the constant term of
the dispersion quadratic (`\eqref{eq:reldisp}`) at $\Lambda_H = -32$ evaluates to $-2.9984 < 0$. -/
theorem brusselator_benchmark_constant_term_neg :
    ((4 - 1 : ℝ) * (-6) - 6 * (-4)) + (-32) * (0.02 * (-6) + 0.17 * (4 - 1)) +
      0.02 * 0.17 * (-32) ^ 2 < 0 := by
  norm_num

/-- Under the benchmark parameters $b = 4, c = 6, D_u = 0.02, D_v = 0.17$, the mode
$\Lambda_H = -32$ is Turing-unstable ($\exists \lambda \in \mathbb{C}$ solving
`\eqref{eq:reldisp}` with $\mathrm{Re}(\lambda) > 0$). -/
theorem brusselator_benchmark_turing_unstable :
    turingUnstableAtMode (4 - 1) 6 (-4) (-6) 0.02 0.17 (-32) :=
  (turingUnstableAtMode_iff _ _ _ _ _ _ _).mpr (Or.inr brusselator_benchmark_constant_term_neg)

/-- **Joint satisfiability and Turing instability witness (`CarlettiFanelli.tex:472-488`, Fig. 3)**:
on `fourVertexFullEdgeHypergraph` with $\varphi(c) = c^{3/2}$ and benchmark parameters $b = 4$,
$c = 6$, $D_u = 0.02$, $D_v = 0.17$:
1. the homogeneous state $(u_i, v_i) = (1, 4/6)$ is an exact equilibrium of `\eqref{eq:glodyn}`;
2. the homogeneous steady state is linearly stable in the uncoupled ($\Lambda_H = 0$) system;
3. $\mathbf{L}^H$ possesses a non-zero spatial eigenmode $w$ with eigenvalue $\Lambda_H = -32$; and
4. at $\Lambda_H = -32$, the dispersion relation `\eqref{eq:reldisp}` admits a root $\lambda$ with
   $\mathrm{Re}(\lambda) > 0$, triggering Turing pattern formation. -/
theorem brusselator_fourVertex_turing_instability :
    reactionDiffusionHypergraphRHS fourVertexFullEdgeHypergraph (powerWeight (3 / 2))
      0.02 0.17 (brusselatorF 4 6) (brusselatorG 4 6)
      (fun _ ↦ 1, fun _ ↦ (4 : ℝ) / 6) = (0, 0) ∧
    ¬ turingUnstableAtMode (4 - 1) 6 (-4) (-6) 0.02 0.17 0 ∧
    (∃ w : fourVertexFullEdgeHypergraph.vertexSet → ℝ,
      w ≠ 0 ∧
        combHyperLaplacian fourVertexFullEdgeHypergraph (powerWeight (3 / 2)) *ᵥ w =
          (-32 : ℝ) • w) ∧
    turingUnstableAtMode (4 - 1) 6 (-4) (-6) 0.02 0.17 (-32) :=
  ⟨reactionDiffusionHypergraphRHS_brusselator_eq_zero fourVertexFullEdgeHypergraph
    (powerWeight (3 / 2)) 0.02 0.17 4 (by norm_num),
   brusselator_benchmark_homog_stable,
   exists_eigenvector_neg_32_fourVertexFullEdge,
   brusselator_benchmark_turing_unstable⟩

end FourVertexBenchmark

end Papers.arxiv_2104_01973

end
