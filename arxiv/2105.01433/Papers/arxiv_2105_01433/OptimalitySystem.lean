module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Keil, Mario Ohlberger, "Model Reduction
   for Large Scale Systems", arXiv:2105.01433, https://arxiv.org/abs/2105.01433. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Basic
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# PDE-Constrained Quadratic Optimization and First-Order Optimality System

Formalizes Section 2 (`paper.tex:128–196`) of Keil and Ohlberger
(`arXiv:2105.01433v1`):

1. **Box-constrained parameter set**: `boxParamSet` on `EuclideanSpace ℝ (Fin P)`, establishing
   nonemptiness, closedness, boundedness, compactness (`isCompact_boxParamSet`), and convexity
   (`convex_boxParamSet`).
2. **Quadratic objective and state derivative**: `quadraticObjective`
   and its state Fréchet derivative `hasFDerivAt_quadraticObjective`
   ($\partial_u \mathcal{J}(u, \mu)[v] = j_\mu(v) + 2 k_\mu(v, u)$).
3. **Primal and dual variational equations**: `primalResidual`, `IsPrimalSolution`,
   `dualResidual`, `IsDualSolution`, unique solvability via the Lax–Milgram theorem
   (`existsUnique_primalSolution_of_isCoercive`, `existsUnique_dualSolution_of_isCoercive`), and
   automatic Fréchet differentiability of the primal solution map
   (`differentiableAt_primalSolution_of_isCoercive`).
4. **First-order necessary optimality system and adjoint gradient identity**:
   `IsFirstOrderOptimal`, equivalence with projected-gradient stationarity
   (`isFirstOrderOptimal_iff_metricProj`), the exact adjoint sensitivity derivative and Riesz
   gradient (`adjointFDeriv`, `adjointGrad`, `hasFDerivAt_reducedObjective_of_adjoint`,
   `hasFDerivAt_reducedObjective_of_isCoercive`), the convex local-minimum variational inequality
   (`inner_nonneg_of_isLocalMinOn_convex`), and the first-order necessary optimality theorems
   (`isFirstOrderOptimal_of_isLocalMinOn`, `isFirstOrderOptimal_of_isLocalMinOn_of_isCoercive`).

## Main declarations

- `Papers.arxiv_2105_01433.boxParamSet`, `Papers.arxiv_2105_01433.mem_boxParamSet_iff`,
  `Papers.arxiv_2105_01433.boxParamSet_nonempty_iff`,
  `Papers.arxiv_2105_01433.isClosed_boxParamSet`,
  `Papers.arxiv_2105_01433.convex_boxParamSet`,
  `Papers.arxiv_2105_01433.isCompact_boxParamSet`.
- `Papers.arxiv_2105_01433.quadraticObjective`,
  `Papers.arxiv_2105_01433.stateDerivative`,
  `Papers.arxiv_2105_01433.hasFDerivAt_quadraticObjective`.
- `Papers.arxiv_2105_01433.primalResidual`, `Papers.arxiv_2105_01433.IsPrimalSolution`,
  `Papers.arxiv_2105_01433.dualResidual`, `Papers.arxiv_2105_01433.IsDualSolution`,
  `Papers.arxiv_2105_01433.existsUnique_primalSolution_of_isCoercive`,
  `Papers.arxiv_2105_01433.existsUnique_dualSolution_of_isCoercive`,
  `Papers.arxiv_2105_01433.differentiableAt_primalSolution_of_isCoercive`.
- `Papers.arxiv_2105_01433.IsFirstOrderOptimal`,
  `Papers.arxiv_2105_01433.isFirstOrderOptimal_iff_metricProj`,
  `Papers.arxiv_2105_01433.adjointFDeriv`, `Papers.arxiv_2105_01433.adjointGrad`,
  `Papers.arxiv_2105_01433.hasFDerivAt_reducedObjective_of_adjoint`,
  `Papers.arxiv_2105_01433.hasFDerivAt_reducedObjective_of_isCoercive`,
  `Papers.arxiv_2105_01433.inner_nonneg_of_isLocalMinOn_convex`,
  `Papers.arxiv_2105_01433.isFirstOrderOptimal_of_isLocalMinOn`,
  `Papers.arxiv_2105_01433.isFirstOrderOptimal_of_isLocalMinOn_of_isCoercive`.

## Source correspondence

- `paper.tex` (`arXiv:2105.01433v1`), Section 2 (`paper.tex:128–196`):
  - Parameter box constraints (`paper.tex:156–160`): `boxParamSet`,
    `isClosed_boxParamSet`, `convex_boxParamSet`, `isCompact_boxParamSet`.
  - Objective `Eq. (P.a)` and primal equation `Eq. (P.b)`: `quadraticObjective`,
    `IsPrimalSolution`, `existsUnique_primalSolution_of_isCoercive`,
    `differentiableAt_primalSolution_of_isCoercive`.
  - Primal residual `Eq. (1)`: `primalResidual`.
  - First-order necessary optimality system `Eq. (2a)–(2c)`:
    `IsFirstOrderOptimal`, `isFirstOrderOptimal_iff_metricProj`, `adjointFDeriv`, `adjointGrad`,
    `hasFDerivAt_reducedObjective_of_adjoint`, `hasFDerivAt_reducedObjective_of_isCoercive`,
    `inner_nonneg_of_isLocalMinOn_convex`, `isFirstOrderOptimal_of_isLocalMinOn`,
    `isFirstOrderOptimal_of_isLocalMinOn_of_isCoercive`.
  - Dual equation `Eq. (3)` and dual residual `Eq. (4)`:
    `stateDerivative`, `hasFDerivAt_quadraticObjective`, `dualResidual`, `IsDualSolution`,
    `existsUnique_dualSolution_of_isCoercive`.

## Formalization notes

None.
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2105_01433

/-! ### 1. Box-Constrained Parameter Set -/

section ParameterBox

variable {P : ℕ}

/-- Componentwise box-constrained parameter set
$\mathcal{P} = \{\mu \in \mathbb{R}^P \mid \mu_{\mathsf{a}} \le \mu \le \mu_{\mathsf{b}}\}$ in
`EuclideanSpace ℝ (Fin P)`. -/
def boxParamSet (μa μb : EuclideanSpace ℝ (Fin P)) : Set (EuclideanSpace ℝ (Fin P)) :=
  {μ | ∀ i : Fin P, μa i ≤ μ i ∧ μ i ≤ μb i}

/-- Definitional unfolding of `boxParamSet`. -/
lemma boxParamSet_def (μa μb : EuclideanSpace ℝ (Fin P)) :
    boxParamSet μa μb = {μ | ∀ i : Fin P, μa i ≤ μ i ∧ μ i ≤ μb i} := by rfl

/-- Membership characterization for `boxParamSet`. -/
@[simp, grind =]
lemma mem_boxParamSet_iff {μa μb μ : EuclideanSpace ℝ (Fin P)} :
    μ ∈ boxParamSet μa μb ↔ ∀ i : Fin P, μa i ≤ μ i ∧ μ i ≤ μb i := by exact Iff.rfl

/-- `boxParamSet μa μb` is nonempty if and only if `μa i ≤ μb i` holds componentwise. -/
theorem boxParamSet_nonempty_iff {μa μb : EuclideanSpace ℝ (Fin P)} :
    (boxParamSet μa μb).Nonempty ↔ ∀ i : Fin P, μa i ≤ μb i := by
  refine ⟨fun ⟨μ, hμ⟩ i ↦ (hμ i).1.trans (hμ i).2, fun h ↦ ⟨μa, fun i ↦ ⟨le_rfl, h i⟩⟩⟩

/-- `boxParamSet μa μb` is a closed subset of `EuclideanSpace ℝ (Fin P)`. -/
theorem isClosed_boxParamSet (μa μb : EuclideanSpace ℝ (Fin P)) :
    IsClosed (boxParamSet μa μb) := by
  have heq : boxParamSet μa μb =
      ⋂ i : Fin P, {μ : EuclideanSpace ℝ (Fin P) | μ i ∈ Icc (μa i) (μb i)} := by
    ext μ; simp [mem_Icc]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj i).continuous

/-- `boxParamSet μa μb` is convex. -/
theorem convex_boxParamSet (μa μb : EuclideanSpace ℝ (Fin P)) :
    Convex ℝ (boxParamSet μa μb) := by
  intro x hx y hy a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · calc μa i = a * μa i + b * μa i := by linear_combination -hab * μa i
      _ ≤ a * x i + b * y i := add_le_add (mul_le_mul_of_nonneg_left (hx i).1 ha)
          (mul_le_mul_of_nonneg_left (hy i).1 hb)
  · calc a * x i + b * y i ≤ a * μb i + b * μb i :=
          add_le_add (mul_le_mul_of_nonneg_left (hx i).2 ha)
            (mul_le_mul_of_nonneg_left (hy i).2 hb)
      _ = μb i := by linear_combination hab * μb i

/-- `boxParamSet μa μb` is bounded in `EuclideanSpace ℝ (Fin P)`. -/
theorem isBounded_boxParamSet (μa μb : EuclideanSpace ℝ (Fin P)) :
    Bornology.IsBounded (boxParamSet μa μb) := by
  rw [Metric.isBounded_iff]
  refine ⟨4 * (‖μa‖ + ‖μb‖) + 1, fun x hx y hy ↦ ?_⟩
  have hnorm_le : ∀ z ∈ boxParamSet μa μb, ‖z‖ ≤ 2 * (‖μa‖ + ‖μb‖) := by
    intro z hz
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin P, ‖z i‖ ^ 2 ≤
        2 * (∑ i : Fin P, ‖μa i‖ ^ 2 + ∑ i : Fin P, ‖μb i‖ ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      have habs : |z i| ≤ |μa i| + |μb i| := by
        rw [abs_le]
        have h1 := (hz i).1
        have h2 := (hz i).2
        refine ⟨?_, ?_⟩
        · linarith [neg_abs_le (μa i), abs_nonneg (μb i)]
        · linarith [le_abs_self (μb i), abs_nonneg (μa i)]
      have hsq1 : |z i| ^ 2 ≤ (|μa i| + |μb i|) ^ 2 := by
        nlinarith [abs_nonneg (z i), abs_nonneg (μa i), abs_nonneg (μb i)]
      nlinarith [sq_nonneg (|μa i| - |μb i|)]
    have hrhs : 2 * (∑ i : Fin P, ‖μa i‖ ^ 2 + ∑ i : Fin P, ‖μb i‖ ^ 2) ≤
        (2 * (‖μa‖ + ‖μb‖)) ^ 2 := by
      have ha_sq : ∑ i : Fin P, ‖μa i‖ ^ 2 = ‖μa‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
      have hb_sq : ∑ i : Fin P, ‖μb i‖ ^ 2 = ‖μb‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
      rw [ha_sq, hb_sq]
      nlinarith [norm_nonneg μa, norm_nonneg μb]
    calc √(∑ i, ‖z i‖ ^ 2) ≤ √((2 * (‖μa‖ + ‖μb‖)) ^ 2) := Real.sqrt_le_sqrt (hsum.trans hrhs)
      _ = 2 * (‖μa‖ + ‖μb‖) := Real.sqrt_sq (by positivity)
  rw [dist_eq_norm]
  calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    _ ≤ 2 * (‖μa‖ + ‖μb‖) + 2 * (‖μa‖ + ‖μb‖) := add_le_add (hnorm_le x hx) (hnorm_le y hy)
    _ ≤ 4 * (‖μa‖ + ‖μb‖) + 1 := by linarith

/-- `boxParamSet μa μb` is compact in `EuclideanSpace ℝ (Fin P)`. -/
theorem isCompact_boxParamSet (μa μb : EuclideanSpace ℝ (Fin P)) :
    IsCompact (boxParamSet μa μb) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_boxParamSet μa μb)
    (isBounded_boxParamSet μa μb)

end ParameterBox

/-! ### 2. Quadratic Objective Functional and State Derivative -/

section ObjectiveAndResiduals

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Quadratic objective functional $\mathcal{J}(u, \mu) = \Theta(\mu) + j_\mu(u) + k_\mu(u, u)$
for a scalar parameter contribution `θ : ℝ`, continuous linear form `j : V →L[ℝ] ℝ`, and
continuous bilinear form `k : V →L[ℝ] V →L[ℝ] ℝ`. -/
def quadraticObjective (θ : ℝ) (j : V →L[ℝ] ℝ) (k : V →L[ℝ] V →L[ℝ] ℝ) (u : V) : ℝ :=
  θ + j u + k u u

/-- Definitional unfolding of `quadraticObjective`. -/
lemma quadraticObjective_def (θ : ℝ) (j : V →L[ℝ] ℝ) (k : V →L[ℝ] V →L[ℝ] ℝ) (u : V) :
    quadraticObjective θ j k u = θ + j u + k u u := by rfl

/-- Directional state derivative $\partial_u \mathcal{J}(u, \mu) = j_\mu + 2 k_\mu(\cdot, u)$
for symmetric `k`. -/
noncomputable def stateDerivative (j : V →L[ℝ] ℝ) (k : V →L[ℝ] V →L[ℝ] ℝ) (u : V) :
    V →L[ℝ] ℝ :=
  j + (2 : ℝ) • k.flip u

/-- Definitional unfolding of `stateDerivative`. -/
lemma stateDerivative_def (j : V →L[ℝ] ℝ) (k : V →L[ℝ] V →L[ℝ] ℝ) (u : V) :
    stateDerivative j k u = j + (2 : ℝ) • k.flip u := by rfl

/-- Evaluation formula `stateDerivative j k u v = j v + 2 * k v u`. -/
@[simp, grind =]
lemma stateDerivative_apply (j : V →L[ℝ] ℝ) (k : V →L[ℝ] V →L[ℝ] ℝ) (u v : V) :
    stateDerivative j k u v = j v + 2 * k v u := by
  simp [stateDerivative_def]

/-- Fréchet differentiability of `quadraticObjective θ j k` with derivative `stateDerivative j k u`
whenever `k` is symmetric (`∀ u v, k u v = k v u`). -/
theorem hasFDerivAt_quadraticObjective (θ : ℝ) (j : V →L[ℝ] ℝ) {k : V →L[ℝ] V →L[ℝ] ℝ}
    (hk_symm : ∀ u v : V, k u v = k v u) (u : V) :
    HasFDerivAt (quadraticObjective θ j k) (stateDerivative j k u) u := by
  have hk_quad : HasFDerivAt (fun w : V ↦ k w w) ((2 : ℝ) • k.flip u) u := by
    have h1 := k.hasFDerivAt_of_bilinear
      (hasFDerivAt_id u) (hasFDerivAt_id u)
    convert h1 using 1
    · rfl
    · ext v
      simp
      linarith [hk_symm u v]
  have hsum := ((hasFDerivAt_const θ u).add j.hasFDerivAt).add hk_quad
  have hderiv : (0 : V →L[ℝ] ℝ) + j + (2 : ℝ) • k.flip u = stateDerivative j k u := by
    rw [zero_add, stateDerivative_def]
  rw [hderiv] at hsum
  exact hsum

/-- Primal residual $r_\mu^{\mathrm{pr}}(u)[v] := l_\mu(v) - a_\mu(u, v)$ as a continuous linear
functional on `V`. -/
noncomputable def primalResidual (a : V →L[ℝ] V →L[ℝ] ℝ) (l : V →L[ℝ] ℝ) (u : V) :
    V →L[ℝ] ℝ :=
  l - a u

/-- Definitional unfolding of `primalResidual`. -/
lemma primalResidual_def (a : V →L[ℝ] V →L[ℝ] ℝ) (l : V →L[ℝ] ℝ) (u : V) :
    primalResidual a l u = l - a u := by rfl

/-- Evaluation formula `primalResidual a l u v = l v - a u v`. -/
@[simp, grind =]
lemma primalResidual_apply (a : V →L[ℝ] V →L[ℝ] ℝ) (l : V →L[ℝ] ℝ) (u v : V) :
    primalResidual a l u v = l v - a u v := by rfl

/-- Variational state (primal) equation $a_\mu(u, v) = l_\mu(v)$ for all $v \in V$. -/
def IsPrimalSolution (a : V →L[ℝ] V →L[ℝ] ℝ) (l : V →L[ℝ] ℝ) (u : V) : Prop :=
  ∀ v : V, a u v = l v

/-- Definitional unfolding of `IsPrimalSolution`. -/
lemma isPrimalSolution_def (a : V →L[ℝ] V →L[ℝ] ℝ) (l : V →L[ℝ] ℝ) (u : V) :
    IsPrimalSolution a l u = (∀ v : V, a u v = l v) := by rfl

/-- `IsPrimalSolution a l u` is equivalent to vanishing of `primalResidual a l u`. -/
@[simp, grind =]
theorem isPrimalSolution_iff_primalResidual_eq_zero (a : V →L[ℝ] V →L[ℝ] ℝ)
    (l : V →L[ℝ] ℝ) (u : V) :
    IsPrimalSolution a l u ↔ primalResidual a l u = 0 := by
  rw [isPrimalSolution_def, ContinuousLinearMap.ext_iff]
  exact forall_congr' fun v ↦ ⟨fun h ↦ by simp [h], fun h ↦ by simp at h; linarith⟩

/-- Dual residual $r_\mu^{\mathrm{du}}(u, p)[q] := j_\mu(q) + 2 k_\mu(q, u) - a_\mu(q, p)$ as a
continuous linear functional on `V`. -/
noncomputable def dualResidual (a : V →L[ℝ] V →L[ℝ] ℝ) (j : V →L[ℝ] ℝ)
    (k : V →L[ℝ] V →L[ℝ] ℝ) (u p : V) : V →L[ℝ] ℝ :=
  stateDerivative j k u - a.flip p

/-- Definitional unfolding of `dualResidual`. -/
lemma dualResidual_def (a : V →L[ℝ] V →L[ℝ] ℝ) (j : V →L[ℝ] ℝ)
    (k : V →L[ℝ] V →L[ℝ] ℝ) (u p : V) :
    dualResidual a j k u p = stateDerivative j k u - a.flip p := by rfl

/-- Evaluation formula `dualResidual a j k u p q = j q + 2 * k q u - a q p`. -/
@[simp, grind =]
lemma dualResidual_apply (a : V →L[ℝ] V →L[ℝ] ℝ) (j : V →L[ℝ] ℝ)
    (k : V →L[ℝ] V →L[ℝ] ℝ) (u p q : V) :
    dualResidual a j k u p q = j q + 2 * k q u - a q p := by
  simp [dualResidual_def]

/-- Variational adjoint (dual) equation $a_\mu(q, p) = j_\mu(q) + 2 k_\mu(q, u)$ for all
$q \in V$. -/
def IsDualSolution (a : V →L[ℝ] V →L[ℝ] ℝ) (j : V →L[ℝ] ℝ)
    (k : V →L[ℝ] V →L[ℝ] ℝ) (u p : V) : Prop :=
  ∀ q : V, a q p = j q + 2 * k q u

/-- Definitional unfolding of `IsDualSolution`. -/
lemma isDualSolution_def (a : V →L[ℝ] V →L[ℝ] ℝ) (j : V →L[ℝ] ℝ)
    (k : V →L[ℝ] V →L[ℝ] ℝ) (u p : V) :
    IsDualSolution a j k u p = (∀ q : V, a q p = j q + 2 * k q u) := by rfl

/-- `IsDualSolution a j k u p` is equivalent to vanishing of `dualResidual a j k u p`. -/
@[simp, grind =]
theorem isDualSolution_iff_dualResidual_eq_zero (a : V →L[ℝ] V →L[ℝ] ℝ) (j : V →L[ℝ] ℝ)
    (k : V →L[ℝ] V →L[ℝ] ℝ) (u p : V) :
    IsDualSolution a j k u p ↔ dualResidual a j k u p = 0 := by
  rw [isDualSolution_def, ContinuousLinearMap.ext_iff]
  exact forall_congr' fun q ↦ ⟨fun h ↦ by simp [h], fun h ↦ by simp at h; linarith⟩

/-- First-order necessary optimality conditions (`Eq. (2a)–(2c)`) for a pair
$(\bar{u}, \bar{p}) \in V \times V$ and parameter $\bar{\mu} \in \mathcal{P}$ with reduced
objective gradient `grad : E`: primal feasibility, dual feasibility, and the variational inequality
$\langle \mathrm{grad}, \nu - \bar{\mu} \rangle \ge 0$ for all $\nu \in \mathcal{P}$. -/
def IsFirstOrderOptimal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : V →L[ℝ] V →L[ℝ] ℝ) (l j : V →L[ℝ] ℝ) (k : V →L[ℝ] V →L[ℝ] ℝ)
    (Pset : Set E) (grad μBar : E) (uBar pBar : V) : Prop :=
  IsPrimalSolution a l uBar ∧ IsDualSolution a j k uBar pBar ∧
    μBar ∈ Pset ∧ ∀ ν ∈ Pset, ⟪grad, ν - μBar⟫_ℝ ≥ 0

/-- Definitional unfolding of `IsFirstOrderOptimal`. -/
lemma isFirstOrderOptimal_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : V →L[ℝ] V →L[ℝ] ℝ) (l j : V →L[ℝ] ℝ) (k : V →L[ℝ] V →L[ℝ] ℝ)
    (Pset : Set E) (grad μBar : E) (uBar pBar : V) :
    IsFirstOrderOptimal a l j k Pset grad μBar uBar pBar =
      (IsPrimalSolution a l uBar ∧ IsDualSolution a j k uBar pBar ∧
        μBar ∈ Pset ∧ ∀ ν ∈ Pset, ⟪grad, ν - μBar⟫_ℝ ≥ 0) := by rfl

/-- On a closed convex parameter set `Pset`, the variational inequality
`∀ ν ∈ Pset, ⟪grad, ν - μBar⟫_ℝ ≥ 0` holds if and only if
`‖μBar - Optimization.metricProj Pset (μBar - grad)‖ = 0`. -/
theorem isFirstOrderOptimal_iff_metricProj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (a : V →L[ℝ] V →L[ℝ] ℝ) (l j : V →L[ℝ] ℝ) (k : V →L[ℝ] V →L[ℝ] ℝ)
    {Pset : Set E} (hclosed : IsClosed Pset) (hconv : Convex ℝ Pset)
    {grad μBar : E} (hμ : μBar ∈ Pset) (uBar pBar : V) :
    IsFirstOrderOptimal a l j k Pset grad μBar uBar pBar ↔
      IsPrimalSolution a l uBar ∧ IsDualSolution a j k uBar pBar ∧
        ‖μBar - Optimization.metricProj Pset (μBar - grad)‖ = 0 := by
  have hne : Pset.Nonempty := ⟨μBar, hμ⟩
  refine ⟨fun ⟨hpr, hdu, _, hvi⟩ ↦ ⟨hpr, hdu, ?_⟩, fun ⟨hpr, hdu, hproj⟩ ↦ ⟨hpr, hdu, hμ, ?_⟩⟩
  · have heq : μBar = Optimization.metricProj Pset (μBar - grad) := by
      rw [Optimization.eq_metricProj_iff hne hclosed hconv]
      refine ⟨hμ, fun ν hν ↦ ?_⟩
      have h1 : ⟪μBar - grad - μBar, ν - μBar⟫_ℝ = -⟪grad, ν - μBar⟫_ℝ := by
        rw [sub_sub_cancel_left, inner_neg_left]
      linarith [hvi ν hν]
    simp [← heq]
  · rw [norm_eq_zero, sub_eq_zero] at hproj
    intro ν hν
    have hobt := Optimization.inner_sub_metricProj_le_zero hne hclosed hconv (μBar - grad) hν
    rw [← hproj] at hobt
    have h1 : ⟪μBar - grad - μBar, ν - μBar⟫_ℝ = -⟪grad, ν - μBar⟫_ℝ := by
      rw [sub_sub_cancel_left, inner_neg_left]
    linarith

end ObjectiveAndResiduals

/-! ### 3. Lax–Milgram Solvability -/

section WellPosedness

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Existence and uniqueness of the continuous primal solution $u_\mu \in V$ for a coercive
continuous bilinear form `a`. -/
theorem existsUnique_primalSolution_of_isCoercive {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a)
    (l : V →L[ℝ] ℝ) : ∃! u : V, IsPrimalSolution a l u := by
  let f : V := (InnerProductSpace.toDual ℝ V).symm l
  let e := ha.continuousLinearEquivOfBilin
  refine ⟨e.symm f, fun v ↦ ?_, fun u' hu' ↦ ?_⟩
  · have h := ha.continuousLinearEquivOfBilin_apply (e.symm f) v
    rw [e.apply_symm_apply] at h
    simpa [f] using h.symm
  · apply e.injective
    apply (InnerProductSpace.toDual ℝ V).injective
    ext v
    rw [InnerProductSpace.toDual_apply_apply, ha.continuousLinearEquivOfBilin_apply,
      e.apply_symm_apply]
    simpa [f] using hu' v

/-- Existence and uniqueness of the continuous dual/adjoint solution $p_\mu \in V$ for a coercive
continuous bilinear form `a`. -/
theorem existsUnique_dualSolution_of_isCoercive {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a)
    (j : V →L[ℝ] ℝ) (k : V →L[ℝ] V →L[ℝ] ℝ) (u : V) :
    ∃! p : V, IsDualSolution a j k u p := by
  have ha_flip : IsCoercive a.flip := by
    rcases ha with ⟨C, hC, hcoerc⟩
    exact ⟨C, hC, fun v ↦ hcoerc v⟩
  simpa [IsDualSolution, IsPrimalSolution] using
    existsUnique_primalSolution_of_isCoercive ha_flip (stateDerivative j k u)

/-- **Automatic Fréchet Differentiability of the Continuous Primal Solution Map**: If `a` and `l`
are Fréchet differentiable at `μ`, `a μ` is coercive on the Hilbert space `V`, and `u : E → V`
solves the primal variational equation `IsPrimalSolution (a ν) (l ν) (u ν)` in a neighborhood of
`μ`, then `u` is Fréchet differentiable at `μ`. -/
theorem differentiableAt_primalSolution_of_isCoercive {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    {a : E → V →L[ℝ] V →L[ℝ] ℝ} {Da : E →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ}
    {l : E → V →L[ℝ] ℝ} {Dl : E →L[ℝ] V →L[ℝ] ℝ}
    {u : E → V} {μ : E}
    (ha : HasFDerivAt a Da μ) (hl : HasFDerivAt l Dl μ)
    (ha_coerc : IsCoercive (a μ))
    (hu_sol : ∀ᶠ ν in 𝓝 μ, IsPrimalSolution (a ν) (l ν) (u ν)) :
    DifferentiableAt ℝ u μ := by
  let e : V ≃L[ℝ] V := ha_coerc.continuousLinearEquivOfBilin
  let R : StrongDual ℝ V ≃ₗᵢ[ℝ] V := (InnerProductSpace.toDual ℝ V).symm
  let S_inv : StrongDual ℝ V →L[ℝ] V :=
    e.symm.toContinuousLinearMap.comp R.toContinuousLinearEquiv.toContinuousLinearMap
  let Φ : (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] V) :=
    ContinuousLinearMap.compL ℝ V (StrongDual ℝ V) V S_inv
  let A : E → V →L[ℝ] V := fun ν ↦ Φ (a ν)
  let rhs : E → V := fun ν ↦ S_inv (l ν)
  have hA_diff : DifferentiableAt ℝ A μ := (Φ.hasFDerivAt.comp μ ha).differentiableAt
  have hrhs_diff : DifferentiableAt ℝ rhs μ := (S_inv.hasFDerivAt.comp μ hl).differentiableAt
  have hA_one : A μ = (1 : V →L[ℝ] V) := by
    refine ContinuousLinearMap.ext fun w ↦ ?_
    have hR : R (a μ w) = e w := by
      refine ext_inner_right ℝ fun v ↦ ?_
      rw [InnerProductSpace.toDual_symm_apply, ha_coerc.continuousLinearEquivOfBilin_apply]
    change e.symm (R (a μ w)) = w
    rw [hR, e.symm_apply_apply]
  have hRingInv :
      DifferentiableAt ℝ (Ring.inverse : (V →L[ℝ] V) → V →L[ℝ] V) (A μ) := by
    rw [hA_one]
    exact (hasFDerivAt_ringInverse (1 : (V →L[ℝ] V)ˣ)).differentiableAt
  have hInv_diff : DifferentiableAt ℝ (fun ν ↦ Ring.inverse (A ν)) μ := hRingInv.comp μ hA_diff
  have hprod_diff : DifferentiableAt ℝ (fun ν ↦ (Ring.inverse (A ν)) (rhs ν)) μ :=
    (hInv_diff.hasFDerivAt.clm_apply hrhs_diff.hasFDerivAt).differentiableAt
  have hunit_nhds : ∀ᶠ ν in 𝓝 μ, IsUnit (A ν) :=
    hA_diff.continuousAt.tendsto.eventually
      (Units.isOpen.mem_nhds (by rw [hA_one]; exact isUnit_one))
  have heq_nhds : ∀ᶠ ν in 𝓝 μ, u ν = (Ring.inverse (A ν)) (rhs ν) := by
    filter_upwards [hu_sol, hunit_nhds] with ν hν ⟨uA, huA⟩
    have hAu : A ν (u ν) = rhs ν := by
      have hau : a ν (u ν) = l ν := ContinuousLinearMap.ext hν
      change S_inv (a ν (u ν)) = S_inv (l ν)
      rw [hau]
    rw [← huA, Ring.inverse_unit uA, ← hAu, ← huA, ← mul_apply_eq_comp,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, one_apply_eq_self]
  exact hprod_diff.congr_of_eventuallyEq heq_nhds

end WellPosedness

/-! ### 4. Adjoint Sensitivity Identity for the Reduced Objective Functional -/

section AdjointSensitivity

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Adjoint sensitivity Fréchet derivative of the reduced objective functional
$\hat{\mathcal{J}}(\mu) = \mathcal{J}(u_\mu, \mu)$ at a state-adjoint pair `(u, p)`, obtained by
evaluating the partial parameter derivatives of $\mathcal{J}$ and the primal residual
$r_\mu^{\mathrm{pr}}(u)[p] = l_\mu(p) - a_\mu(u, p)$ at `(u, p)`. -/
noncomputable def adjointFDeriv
    (DΘ : E →L[ℝ] ℝ) (Da : E →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ)
    (Dl Dj : E →L[ℝ] V →L[ℝ] ℝ) (Dk : E →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ)
    (u p : V) : E →L[ℝ] ℝ :=
  DΘ + ((Dj.flip u + (Dk.flip u).flip u) + (Dl.flip p - (Da.flip u).flip p))

/-- Definitional unfolding of `adjointFDeriv`. -/
lemma adjointFDeriv_def
    (DΘ : E →L[ℝ] ℝ) (Da : E →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ)
    (Dl Dj : E →L[ℝ] V →L[ℝ] ℝ) (Dk : E →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ)
    (u p : V) :
    adjointFDeriv DΘ Da Dl Dj Dk u p =
      DΘ + ((Dj.flip u + (Dk.flip u).flip u) + (Dl.flip p - (Da.flip u).flip p)) := by rfl

/-- Evaluation formula for `adjointFDeriv` along a parameter direction `h : E`. -/
@[simp, grind =]
lemma adjointFDeriv_apply
    (DΘ : E →L[ℝ] ℝ) (Da : E →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ)
    (Dl Dj : E →L[ℝ] V →L[ℝ] ℝ) (Dk : E →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ)
    (u p : V) (h : E) :
    adjointFDeriv DΘ Da Dl Dj Dk u p h =
      DΘ h + ((Dj h u + Dk h u u) + (Dl h p - Da h u p)) := by
  simp [adjointFDeriv_def]

/-- Riesz gradient $\nabla_\mu \hat{\mathcal{J}}(\mu) \in E$ associated with the adjoint
sensitivity Fréchet derivative `adjointFDeriv`. -/
noncomputable def adjointGrad [CompleteSpace E]
    (DΘ : E →L[ℝ] ℝ) (Da : E →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ)
    (Dl Dj : E →L[ℝ] V →L[ℝ] ℝ) (Dk : E →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ)
    (u p : V) : E :=
  (InnerProductSpace.toDual ℝ E).symm (adjointFDeriv DΘ Da Dl Dj Dk u p)

/-- Definitional unfolding of `adjointGrad`. -/
lemma adjointGrad_def [CompleteSpace E]
    (DΘ : E →L[ℝ] ℝ) (Da : E →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ)
    (Dl Dj : E →L[ℝ] V →L[ℝ] ℝ) (Dk : E →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ)
    (u p : V) :
    adjointGrad DΘ Da Dl Dj Dk u p =
      (InnerProductSpace.toDual ℝ E).symm (adjointFDeriv DΘ Da Dl Dj Dk u p) := by rfl

/-- Inner product characterization of `adjointGrad`:
$\langle \nabla_\mu \hat{\mathcal{J}}, h \rangle_E = \mathrm{adjointFDeriv}(h)$. -/
@[simp, grind =]
lemma inner_adjointGrad_left [CompleteSpace E]
    (DΘ : E →L[ℝ] ℝ) (Da : E →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ)
    (Dl Dj : E →L[ℝ] V →L[ℝ] ℝ) (Dk : E →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ)
    (u p : V) (h : E) :
    ⟪adjointGrad DΘ Da Dl Dj Dk u p, h⟫_ℝ = adjointFDeriv DΘ Da Dl Dj Dk u p h := by
  rw [adjointGrad_def, ← InnerProductSpace.toDual_apply_apply,
    LinearIsometryEquiv.apply_symm_apply]

/-- **Adjoint Sensitivity Identity**: If a differentiable state map `u : E → V` satisfies
`a ν (u ν) p = l ν p` in a neighborhood of `μ` for a fixed adjoint vector `p : V` solving the dual
equation `a μ (Du h) p = j μ (Du h) + 2 * k μ (Du h) (u μ)` along every direction `h : E`, then
the reduced objective $\hat{\mathcal{J}}(\nu) = \mathcal{J}(u(\nu), \nu)$ has Fréchet derivative
`adjointFDeriv DΘ Da Dl Dj Dk (u μ) p` at `μ`, eliminating the state sensitivity `Du`. -/
theorem hasFDerivAt_reducedObjective_of_adjoint
    {Θ : E → ℝ} {DΘ : E →L[ℝ] ℝ}
    {a : E → V →L[ℝ] V →L[ℝ] ℝ} {Da : E →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ}
    {l : E → V →L[ℝ] ℝ} {Dl : E →L[ℝ] V →L[ℝ] ℝ}
    {j : E → V →L[ℝ] ℝ} {Dj : E →L[ℝ] V →L[ℝ] ℝ}
    {k : E → V →L[ℝ] V →L[ℝ] ℝ} {Dk : E →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ}
    {u : E → V} {Du : E →L[ℝ] V} {μ : E} {p : V}
    (hΘ : HasFDerivAt Θ DΘ μ) (ha : HasFDerivAt a Da μ) (hl : HasFDerivAt l Dl μ)
    (hj : HasFDerivAt j Dj μ) (hk : HasFDerivAt k Dk μ) (hu : HasFDerivAt u Du μ)
    (hk_symm : ∀ w₁ w₂ : V, k μ w₁ w₂ = k μ w₂ w₁)
    (hstate_p : ∀ᶠ ν in 𝓝 μ, a ν (u ν) p = l ν p)
    (hadj : ∀ h : E, a μ (Du h) p = j μ (Du h) + 2 * k μ (Du h) (u μ)) :
    HasFDerivAt (fun ν ↦ quadraticObjective (Θ ν) (j ν) (k ν) (u ν))
      (adjointFDeriv DΘ Da Dl Dj Dk (u μ) p) μ := by
  let appR : (V →L[ℝ] ℝ) →L[ℝ] V →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ).flip
  let appV : (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] V →L[ℝ] (V →L[ℝ] ℝ) :=
    (ContinuousLinearMap.apply ℝ (V →L[ℝ] ℝ)).flip
  have hj_u : HasFDerivAt (fun ν ↦ j ν (u ν))
      (appR.precompR E (j μ) Du + appR.precompL E Dj (u μ)) μ :=
    appR.hasFDerivAt_of_bilinear hj hu
  have hku : HasFDerivAt (fun ν ↦ k ν (u ν))
      (appV.precompR E (k μ) Du + appV.precompL E Dk (u μ)) μ :=
    appV.hasFDerivAt_of_bilinear hk hu
  have hk_uu : HasFDerivAt (fun ν ↦ k ν (u ν) (u ν))
      (appR.precompR E (k μ (u μ)) Du +
        appR.precompL E (appV.precompR E (k μ) Du + appV.precompL E Dk (u μ)) (u μ)) μ :=
    appR.hasFDerivAt_of_bilinear hku hu
  have hJ := (hΘ.add hj_u).add hk_uu
  have ha_u : HasFDerivAt (fun ν ↦ a ν (u ν))
      (appV.precompR E (a μ) Du + appV.precompL E Da (u μ)) μ :=
    appV.hasFDerivAt_of_bilinear ha hu
  have ha_up : HasFDerivAt (fun ν ↦ a ν (u ν) p)
      (appR.precompR E (a μ (u μ)) (0 : E →L[ℝ] V) +
        appR.precompL E (appV.precompR E (a μ) Du + appV.precompL E Da (u μ)) p) μ :=
    appR.hasFDerivAt_of_bilinear ha_u (hasFDerivAt_const p μ)
  have hl_p : HasFDerivAt (fun ν ↦ l ν p)
      (appR.precompR E (l μ) (0 : E →L[ℝ] V) + appR.precompL E Dl p) μ :=
    appR.hasFDerivAt_of_bilinear hl (hasFDerivAt_const p μ)
  have hres_zero : HasFDerivAt (fun ν ↦ l ν p - a ν (u ν) p) (0 : E →L[ℝ] ℝ) μ :=
    (hasFDerivAt_const (0 : ℝ) μ).congr_of_eventuallyEq
      (hstate_p.mono fun ν hν ↦ sub_eq_zero.mpr hν.symm)
  have hres_deriv :
      (appR.precompR E (l μ) (0 : E →L[ℝ] V) + appR.precompL E Dl p) -
      (appR.precompR E (a μ (u μ)) (0 : E →L[ℝ] V) +
        appR.precompL E (appV.precompR E (a μ) Du + appV.precompL E Da (u μ)) p) = 0 :=
    (hl_p.sub ha_up).unique hres_zero
  have htotal := hJ.add (hl_p.sub ha_up)
  rw [hres_deriv, add_zero] at htotal
  have hderiv_eq :
      DΘ + (appR.precompR E (j μ) Du + appR.precompL E Dj (u μ)) +
        (appR.precompR E (k μ (u μ)) Du +
          appR.precompL E (appV.precompR E (k μ) Du + appV.precompL E Dk (u μ)) (u μ)) =
      adjointFDeriv DΘ Da Dl Dj Dk (u μ) p := by
    ext h
    have hres_h := congrArg (fun φ : E →L[ℝ] ℝ ↦ φ h) hres_deriv
    simp [appR, appV, adjointFDeriv_apply] at hres_h ⊢
    have hadj_h := hadj h
    have hsymm_h := hk_symm (Du h) (u μ)
    linarith
  rw [hderiv_eq] at htotal
  exact htotal.congr_of_eventuallyEq
    (hstate_p.mono fun ν hν ↦ by simp [quadraticObjective_def, hν])

/-- **Adjoint Sensitivity Identity Under Coercivity**: Eliminates the explicit state-derivative
arguments `Du` and `hu` from `hasFDerivAt_reducedObjective_of_adjoint` by deducing Fréchet
differentiability of the primal solution map `u` at `μ` from `ha_coerc : IsCoercive (a μ)` via
`differentiableAt_primalSolution_of_isCoercive`. -/
theorem hasFDerivAt_reducedObjective_of_isCoercive [CompleteSpace V]
    {Θ : E → ℝ} {DΘ : E →L[ℝ] ℝ}
    {a : E → V →L[ℝ] V →L[ℝ] ℝ} {Da : E →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ}
    {l : E → V →L[ℝ] ℝ} {Dl : E →L[ℝ] V →L[ℝ] ℝ}
    {j : E → V →L[ℝ] ℝ} {Dj : E →L[ℝ] V →L[ℝ] ℝ}
    {k : E → V →L[ℝ] V →L[ℝ] ℝ} {Dk : E →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ}
    {u : E → V} {μ : E} {p : V}
    (hΘ : HasFDerivAt Θ DΘ μ) (ha : HasFDerivAt a Da μ) (hl : HasFDerivAt l Dl μ)
    (hj : HasFDerivAt j Dj μ) (hk : HasFDerivAt k Dk μ)
    (hk_symm : ∀ w₁ w₂ : V, k μ w₁ w₂ = k μ w₂ w₁)
    (ha_coerc : IsCoercive (a μ))
    (hu_sol : ∀ᶠ ν in 𝓝 μ, IsPrimalSolution (a ν) (l ν) (u ν))
    (hp_sol : IsDualSolution (a μ) (j μ) (k μ) (u μ) p) :
    HasFDerivAt (fun ν ↦ quadraticObjective (Θ ν) (j ν) (k ν) (u ν))
      (adjointFDeriv DΘ Da Dl Dj Dk (u μ) p) μ :=
  hasFDerivAt_reducedObjective_of_adjoint hΘ ha hl hj hk
    (differentiableAt_primalSolution_of_isCoercive ha hl ha_coerc hu_sol).hasFDerivAt
    hk_symm (hu_sol.mono fun _ hν ↦ hν p) (fun _ ↦ hp_sol _)

/-- **Convex First-Order Variational Inequality**: If `J : E → ℝ` has gradient `grad` (i.e.,
Fréchet derivative `InnerProductSpace.toDual ℝ E grad`) at a local minimizer `μBar ∈ Pset` on a
convex set `Pset ⊆ E`, then `⟪grad, ν - μBar⟫_ℝ ≥ 0` for all `ν ∈ Pset`. -/
theorem inner_nonneg_of_isLocalMinOn_convex [CompleteSpace E]
    {J : E → ℝ} {Pset : Set E} {grad μBar : E}
    (hconv : Convex ℝ Pset) (hμ : μBar ∈ Pset)
    (hJ : HasFDerivAt J (InnerProductSpace.toDual ℝ E grad) μBar)
    (hmin : IsLocalMinOn J Pset μBar) :
    ∀ ν ∈ Pset, ⟪grad, ν - μBar⟫_ℝ ≥ 0 := by
  intro ν hν
  let γ : ℝ → E := fun t ↦ μBar + t • (ν - μBar)
  have hγ0 : γ 0 = μBar := by simp [γ]
  have hγ_deriv : HasDerivAt γ (ν - μBar) 0 := by
    change HasDerivAt (fun t : ℝ ↦ μBar + t • (ν - μBar)) (ν - μBar) 0
    rw [hasDerivAt_const_add_iff]
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (ν - μBar)
  have hcomp : HasDerivAt (J ∘ γ) ⟪grad, ν - μBar⟫_ℝ 0 := by
    have hc := hJ.comp_hasDerivAt_of_eq 0 hγ_deriv hγ0.symm
    simpa [InnerProductSpace.toDual_apply_apply] using hc
  have hslope : Tendsto (slope (J ∘ γ) 0) (𝓝[>] (0 : ℝ)) (𝓝 ⟪grad, ν - μBar⟫_ℝ) :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp hcomp).2
  have hγ_tendsto : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 μBar) := by
    have hcont : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 μBar) := by
      simpa [hγ0] using hγ_deriv.continuousAt.tendsto
    exact hcont.mono_left nhdsWithin_le_nhds
  have hmin_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ Pset → J μBar ≤ J (γ t) :=
    hγ_tendsto.eventually (eventually_nhdsWithin_iff.mp hmin)
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), (0 : ℝ) < t := self_mem_nhdsWithin
  have hlt1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  have hnonneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), (0 : ℝ) ≤ slope (J ∘ γ) 0 t := by
    filter_upwards [hpos, hlt1, hmin_ev] with t ht0 ht1 hle
    have hmem : γ t ∈ Pset := by
      have hcomb : (1 - t) • μBar + t • ν = γ t := by
        simp only [γ]
        module
      rw [← hcomb]
      exact hconv hμ hν (by linarith) (by linarith) (by ring)
    have hJle : J μBar ≤ J (γ t) := hle hmem
    rw [slope_def_field, Function.comp_apply, Function.comp_apply, hγ0, sub_zero]
    exact div_nonneg (sub_nonneg.mpr hJle) ht0.le
  exact ge_of_tendsto hslope hnonneg

/-- **First-Order Necessary Optimality System (`Eq. (2a)–(2c)`)**: If `μBar`
is a local minimizer of the reduced quadratic objective
$\hat{\mathcal{J}}(\nu) = \mathcal{J}(u(\nu), \nu)$ over a convex parameter set `Pset ⊆ E`, where
`u` solves the primal equation in a neighborhood of `μBar`, `pBar` solves the dual equation at
`μBar`, and `Θ, a, l, j, k, u` are Fréchet differentiable at `μBar`, then `(μBar, u μBar, pBar)`
satisfies `IsFirstOrderOptimal` with the exact adjoint gradient
`adjointGrad DΘ Da Dl Dj Dk (u μBar) pBar`. -/
theorem isFirstOrderOptimal_of_isLocalMinOn [CompleteSpace E]
    {Θ : E → ℝ} {DΘ : E →L[ℝ] ℝ}
    {a : E → V →L[ℝ] V →L[ℝ] ℝ} {Da : E →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ}
    {l : E → V →L[ℝ] ℝ} {Dl : E →L[ℝ] V →L[ℝ] ℝ}
    {j : E → V →L[ℝ] ℝ} {Dj : E →L[ℝ] V →L[ℝ] ℝ}
    {k : E → V →L[ℝ] V →L[ℝ] ℝ} {Dk : E →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ}
    {u : E → V} {Du : E →L[ℝ] V} {Pset : Set E} {μBar : E} {pBar : V}
    (hconv : Convex ℝ Pset) (hμ : μBar ∈ Pset)
    (hΘ : HasFDerivAt Θ DΘ μBar) (ha : HasFDerivAt a Da μBar) (hl : HasFDerivAt l Dl μBar)
    (hj : HasFDerivAt j Dj μBar) (hk : HasFDerivAt k Dk μBar) (hu : HasFDerivAt u Du μBar)
    (hk_symm : ∀ w₁ w₂ : V, k μBar w₁ w₂ = k μBar w₂ w₁)
    (hpr_nhds : ∀ᶠ ν in 𝓝 μBar, IsPrimalSolution (a ν) (l ν) (u ν))
    (hdu : IsDualSolution (a μBar) (j μBar) (k μBar) (u μBar) pBar)
    (hmin : IsLocalMinOn (fun ν ↦ quadraticObjective (Θ ν) (j ν) (k ν) (u ν)) Pset μBar) :
    IsFirstOrderOptimal (a μBar) (l μBar) (j μBar) (k μBar) Pset
      (adjointGrad DΘ Da Dl Dj Dk (u μBar) pBar) μBar (u μBar) pBar := by
  have hpr : IsPrimalSolution (a μBar) (l μBar) (u μBar) := hpr_nhds.self_of_nhds
  have hJ : HasFDerivAt (fun ν ↦ quadraticObjective (Θ ν) (j ν) (k ν) (u ν))
      (adjointFDeriv DΘ Da Dl Dj Dk (u μBar) pBar) μBar :=
    hasFDerivAt_reducedObjective_of_adjoint hΘ ha hl hj hk hu hk_symm
      (hpr_nhds.mono fun ν hν ↦ hν pBar) (fun h ↦ hdu (Du h))
  have hJ_grad : HasFDerivAt (fun ν ↦ quadraticObjective (Θ ν) (j ν) (k ν) (u ν))
      (InnerProductSpace.toDual ℝ E (adjointGrad DΘ Da Dl Dj Dk (u μBar) pBar)) μBar := by
    rwa [adjointGrad_def, LinearIsometryEquiv.apply_symm_apply]
  exact ⟨hpr, hdu, hμ, inner_nonneg_of_isLocalMinOn_convex hconv hμ hJ_grad hmin⟩

/-- **First-Order Necessary Optimality System Under Coercivity
(`Eq. (2a)–(2c)`)**: Eliminates the explicit state-derivative arguments `Du`
and `hu` from `isFirstOrderOptimal_of_isLocalMinOn` by deducing Fréchet differentiability of `u`
at `μBar` from `ha_coerc : IsCoercive (a μBar)` via
`differentiableAt_primalSolution_of_isCoercive`. -/
theorem isFirstOrderOptimal_of_isLocalMinOn_of_isCoercive [CompleteSpace E] [CompleteSpace V]
    {Θ : E → ℝ} {DΘ : E →L[ℝ] ℝ}
    {a : E → V →L[ℝ] V →L[ℝ] ℝ} {Da : E →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ}
    {l : E → V →L[ℝ] ℝ} {Dl : E →L[ℝ] V →L[ℝ] ℝ}
    {j : E → V →L[ℝ] ℝ} {Dj : E →L[ℝ] V →L[ℝ] ℝ}
    {k : E → V →L[ℝ] V →L[ℝ] ℝ} {Dk : E →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ}
    {u : E → V} {Pset : Set E} {μBar : E} {pBar : V}
    (hconv : Convex ℝ Pset) (hμ : μBar ∈ Pset)
    (hΘ : HasFDerivAt Θ DΘ μBar) (ha : HasFDerivAt a Da μBar) (hl : HasFDerivAt l Dl μBar)
    (hj : HasFDerivAt j Dj μBar) (hk : HasFDerivAt k Dk μBar)
    (hk_symm : ∀ w₁ w₂ : V, k μBar w₁ w₂ = k μBar w₂ w₁)
    (ha_coerc : IsCoercive (a μBar))
    (hpr_nhds : ∀ᶠ ν in 𝓝 μBar, IsPrimalSolution (a ν) (l ν) (u ν))
    (hdu : IsDualSolution (a μBar) (j μBar) (k μBar) (u μBar) pBar)
    (hmin : IsLocalMinOn (fun ν ↦ quadraticObjective (Θ ν) (j ν) (k ν) (u ν)) Pset μBar) :
    IsFirstOrderOptimal (a μBar) (l μBar) (j μBar) (k μBar) Pset
      (adjointGrad DΘ Da Dl Dj Dk (u μBar) pBar) μBar (u μBar) pBar :=
  isFirstOrderOptimal_of_isLocalMinOn hconv hμ hΘ ha hl hj hk
    (differentiableAt_primalSolution_of_isCoercive ha hl ha_coerc hpr_nhds).hasFDerivAt
    hk_symm hpr_nhds hdu hmin

end AdjointSensitivity

end Papers.arxiv_2105_01433
