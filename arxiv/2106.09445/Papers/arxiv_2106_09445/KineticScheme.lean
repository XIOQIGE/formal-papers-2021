module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steffen Schotthöfer, Tianbai Xiao, Martin
   Frank, Cory D. Hauck, "A structure-preserving surrogate model for the closure of the moment
   system of the Boltzmann equation using convex deep neural networks", arXiv:2106.09445 (v1),
   https://arxiv.org/abs/2106.09445. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_09445.MinimalEntropy
public import Papers.arxiv_2106_09445.InputConvexNet
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Finite-Volume Kinetic Scheme, Velocity Quadrature, and Table 1 Parametrizations

This module formalizes under standard Lean axioms Section 4 and
the periodic spatial mesh setups of Section 5 of
`main.tex` (`arXiv:2106.09445v1`), building on
`Papers.arxiv_2106_09445.MinimalEntropy` and `Papers.arxiv_2106_09445.InputConvexNet`.

## Main declarations

* **Velocity quadrature & discrete collision operator**:
  `Papers.arxiv_2106_09445.quadAvg`,
  `Papers.arxiv_2106_09445.quadMomentVec`,
  `Papers.arxiv_2106_09445.quadLinearBoltzmannOp`,
  `Papers.arxiv_2106_09445.quadLinearBoltzmannOp_const_one_sum_eq_zero`,
  `Papers.arxiv_2106_09445.quadLinearBoltzmannOp_dissipation`,
  `Papers.arxiv_2106_09445.quadLinearBoltzmannOp_mbEntropy_dissipation`,
  `Papers.arxiv_2106_09445.quadRealizableSet`,
  `Papers.arxiv_2106_09445.convex_quadRealizableSet`.
* **Table 1 velocity parametrizations & source erratum**:
  `Papers.arxiv_2106_09445.sphereProjParam`,
  `Papers.arxiv_2106_09445.sphereParam`,
  `Papers.arxiv_2106_09445.sphereParam_norm_eq_one`,
  `Papers.arxiv_2106_09445.sphereProjParam_norm_le_one`,
  `Papers.arxiv_2106_09445.sphereProjParam_norm_lt_one`,
  `Papers.arxiv_2106_09445.table1ProjParam`,
  `Papers.arxiv_2106_09445.table1SphereParam`,
  `Papers.arxiv_2106_09445.table1_param_norm_gt_one`.
* **Finite-volume kinetic scheme, conservation, CFL & entropy dissipation**:
  `Papers.arxiv_2106_09445.FVGrid`,
  `Papers.arxiv_2106_09445.fvFluxTerm`,
  `Papers.arxiv_2106_09445.fvCollisionTerm`,
  `Papers.arxiv_2106_09445.fvCollisionTermLiteral`,
  `Papers.arxiv_2106_09445.fvEulerStep`,
  `Papers.arxiv_2106_09445.fvEulerStepLiteral`,
  `Papers.arxiv_2106_09445.fvTotalMoment`,
  `Papers.arxiv_2106_09445.fvFluxTerm_sum_eq_zero`,
  `Papers.arxiv_2106_09445.fvEulerStep_mass_conservation`,
  `Papers.arxiv_2106_09445.upwindFlux`,
  `Papers.arxiv_2106_09445.fvUpwindDensityStep`,
  `Papers.arxiv_2106_09445.fvUpwindStep_nonneg_of_cfl`,
  `Papers.arxiv_2106_09445.fvUpwindStep_pos_of_cfl`,
  `Papers.arxiv_2106_09445.fvUpwindMoment_realizable_of_cfl`,
  `Papers.arxiv_2106_09445.fvTotalEntropy`,
  `Papers.arxiv_2106_09445.fvUpwindStep_entropy_dissipation`,
  `Papers.arxiv_2106_09445.kuschFrankProj`,
  `Papers.arxiv_2106_09445.kuschFrank_projection_breaks_conservation`,
  `Papers.arxiv_2106_09445.fvEulerStepLiteral_not_realizable_under_cfl`.
* **Periodic 1D spatial mesh**:
  `Papers.arxiv_2106_09445.periodic1DGrid`,
  `Papers.arxiv_2106_09445.periodic1DVFlux`,
  `Papers.arxiv_2106_09445.periodic1DGrid100`.

## Source correspondence

Read against `main.tex` (`arXiv:2106.09445v1`):
* `\label{sec_kineticSolver}` (lines 722–803): `quadAvg`, `quadMomentVec`,
  `quadLinearBoltzmannOp`, `FVGrid`, `fvFluxTerm`, `fvCollisionTerm`, `fvCollisionTermLiteral`,
  `fvEulerStep`, `fvEulerStepLiteral`, `fvTotalMoment`, `fvUpwindDensityStep`,
  `fvUpwindMoment_realizable_of_cfl`, `fvUpwindStep_entropy_dissipation`,
  `kuschFrank_projection_breaks_conservation`, and `fvEulerStepLiteral_not_realizable_under_cfl`.
* `\label{tab_quad}` (lines 732–747): `sphereProjParam`, `sphereParam`, `table1ProjParam`,
  `table1SphereParam`, and `table1_param_norm_gt_one`.
* `\label{tab_2D_setup}` (lines 929–948): `periodic1DGrid` and `periodic1DGrid100`.

## Formalization Notes

* `\label{tab_quad}` (lines 741 and 743 of `arXiv:2106.09445v1`): the velocity parametrizations
  for the projected 2D unit disc and 3D unit sphere print $\sqrt{1 - \mu}$ instead of
  $\sqrt{1 - \mu^2}$, sending $(\mu, \phi) = (-1/2, 0)$ outside the unit disc and unit sphere
  (`table1_param_norm_gt_one`). Repaired in `sphereProjParam` and `sphereParam`.
* `\label{sec_kineticSolver}` (line 771 of `arXiv:2106.09445v1`): after defining $u^i$ as the
  control-volume average over cell $i$ of area $A_i$ (line 754), line 771 writes the discrete
  collision source with an extraneous $A_i^{-1}$ factor,
  $D(i) = A_i^{-1} \sum_{q=1}^{n_q} w_q m(\mathbf{v}_q) Q_n(f_{u,i}(\mathbf{v}_q))$. On meshes with
  $A_i \ne 1$, this factor breaks consistency with the kinetic upwind update and causes explicit
  Euler updates to leave `quadNonnegRealizableSet` even under the strict kinetic upwind CFL bound
  (`fvEulerStepLiteral_not_realizable_under_cfl`). Repaired in `fvCollisionTerm`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2106_09445

/-! ### 1. Velocity Quadrature and Discrete Linear Boltzmann Operator -/

section Quadrature

variable {V : Type*} {nq N : ℕ}

/-- Discrete velocity quadrature average $\sum_q w_q f(\mathbf{v}_q)$. -/
def quadAvg (w : Fin nq → ℝ) (pts : Fin nq → V) (f : V → ℝ) : ℝ :=
  ∑ q, w q * f (pts q)

theorem quadAvg_def (w : Fin nq → ℝ) (pts : Fin nq → V) (f : V → ℝ) :
    quadAvg w pts f = ∑ q, w q * f (pts q) := rfl

@[simp, grind =]
theorem quadAvg_apply (w : Fin nq → ℝ) (pts : Fin nq → V) (f : V → ℝ) :
    quadAvg w pts f = ∑ q, w q * f (pts q) := rfl

/-- Quadrature average of the zero function vanishes. -/
theorem quadAvg_zero (w : Fin nq → ℝ) (pts : Fin nq → V) :
    quadAvg w pts (0 : V → ℝ) = 0 := by
  simp

/-- Homogeneity of `quadAvg` under scalar multiplication of the integrand. -/
theorem quadAvg_const_mul (w : Fin nq → ℝ) (pts : Fin nq → V) (c : ℝ) (f : V → ℝ) :
    quadAvg w pts (fun v ↦ c * f v) = c * quadAvg w pts f := by
  simp only [quadAvg_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by ring

/-- Additivity of `quadAvg`. -/
theorem quadAvg_add (w : Fin nq → ℝ) (pts : Fin nq → V) (f g : V → ℝ) :
    quadAvg w pts (fun v ↦ f v + g v) = quadAvg w pts f + quadAvg w pts g := by
  simp only [quadAvg_def, mul_add, Finset.sum_add_distrib]

/-- Linearity of `quadAvg` with respect to subtraction. -/
theorem quadAvg_sub (w : Fin nq → ℝ) (pts : Fin nq → V) (f g : V → ℝ) :
    quadAvg w pts (fun v ↦ f v - g v) = quadAvg w pts f - quadAvg w pts g := by
  simp only [quadAvg_def, mul_sub, Finset.sum_sub_distrib]

/-- Nonnegativity of `quadAvg` when quadrature weights and nodal values are nonnegative. -/
theorem quadAvg_nonneg {w : Fin nq → ℝ} (hw : ∀ q, 0 ≤ w q) (pts : Fin nq → V)
    {f : V → ℝ} (hf : ∀ q, 0 ≤ f (pts q)) : 0 ≤ quadAvg w pts f :=
  Finset.sum_nonneg fun q _ ↦ mul_nonneg (hw q) (hf q)

/-- Discrete quadrature moment vector $\sum_q w_q g(\mathbf{v}_q) m(\mathbf{v}_q)$. -/
def quadMomentVec (w : Fin nq → ℝ) (pts : Fin nq → V) (m : V → MomentSpace N)
    (g : V → ℝ) : MomentSpace N :=
  ∑ q, w q • g (pts q) • m (pts q)

theorem quadMomentVec_def (w : Fin nq → ℝ) (pts : Fin nq → V) (m : V → MomentSpace N)
    (g : V → ℝ) :
    quadMomentVec w pts m g = ∑ q, w q • g (pts q) • m (pts q) := rfl

@[simp, grind =]
theorem quadMomentVec_apply (w : Fin nq → ℝ) (pts : Fin nq → V) (m : V → MomentSpace N)
    (g : V → ℝ) :
    quadMomentVec w pts m g = ∑ q, w q • g (pts q) • m (pts q) := rfl

/-- Quadrature moment vector of the zero density vanishes. -/
theorem quadMomentVec_zero (w : Fin nq → ℝ) (pts : Fin nq → V) (m : V → MomentSpace N) :
    quadMomentVec w pts m 0 = 0 := by
  simp

/-- Negation linearity of `quadMomentVec`. -/
theorem quadMomentVec_neg (w : Fin nq → ℝ) (pts : Fin nq → V) (m : V → MomentSpace N)
    (g : V → ℝ) :
    quadMomentVec w pts m (fun v ↦ -g v) = -quadMomentVec w pts m g := by
  simp only [quadMomentVec_def, neg_smul, smul_neg, Finset.sum_neg_distrib]

/-- Scalar homogeneity of `quadMomentVec`. -/
theorem quadMomentVec_smul (w : Fin nq → ℝ) (pts : Fin nq → V) (m : V → MomentSpace N)
    (c : ℝ) (g : V → ℝ) :
    quadMomentVec w pts m (fun v ↦ c * g v) = c • quadMomentVec w pts m g := by
  simp only [quadMomentVec_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [mul_smul, smul_comm]

/-- Additivity of `quadMomentVec`. -/
theorem quadMomentVec_add (w : Fin nq → ℝ) (pts : Fin nq → V) (m : V → MomentSpace N)
    (g₁ g₂ : V → ℝ) :
    quadMomentVec w pts m (fun v ↦ g₁ v + g₂ v) =
      quadMomentVec w pts m g₁ + quadMomentVec w pts m g₂ := by
  simp only [quadMomentVec_def, add_smul, smul_add, Finset.sum_add_distrib]

/-- Linearity of `quadMomentVec` with respect to subtraction. -/
theorem quadMomentVec_sub (w : Fin nq → ℝ) (pts : Fin nq → V) (m : V → MomentSpace N)
    (g₁ g₂ : V → ℝ) :
    quadMomentVec w pts m (fun v ↦ g₁ v - g₂ v) =
      quadMomentVec w pts m g₁ - quadMomentVec w pts m g₂ := by
  simp only [quadMomentVec_def, sub_smul, smul_sub, Finset.sum_sub_distrib]

/-- Finite linear combination identity for `quadMomentVec`. -/
theorem quadMomentVec_sum {ι : Type*} (s : Finset ι) (w : Fin nq → ℝ) (pts : Fin nq → V)
    (m : V → MomentSpace N) (c : ι → ℝ) (g : ι → V → ℝ) :
    quadMomentVec w pts m (fun v ↦ ∑ j ∈ s, c j * g j v) =
      ∑ j ∈ s, c j • quadMomentVec w pts m (g j) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hfun : (fun v ↦ c a * g a v + ∑ j ∈ s, c j * g j v) =
        fun v ↦ (fun u ↦ c a * g a u) v + (fun u ↦ ∑ j ∈ s, c j * g j u) v := rfl
    rw [hfun, quadMomentVec_add, quadMomentVec_smul, ih]

/-- Coordinatewise evaluation of `quadMomentVec w pts m g` in terms of `quadAvg`. -/
theorem quadMomentVec_ofLp_eq (w : Fin nq → ℝ) (pts : Fin nq → V) (m : V → MomentSpace N)
    (g : V → ℝ) (i : Fin (N + 1)) :
    (quadMomentVec w pts m g).ofLp i = quadAvg w pts (fun v ↦ g v * (m v).ofLp i) := by
  simp only [quadMomentVec_def, quadAvg_def, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]

/-- Discrete quadrature linear Boltzmann collision operator
$Q_n(f)(v) = \sum_q w_q B(\mathbf{v}_q, v) [f(\mathbf{v}_q) - f(v)]$. -/
def quadLinearBoltzmannOp (w : Fin nq → ℝ) (pts : Fin nq → V) (B : V → V → ℝ)
    (f : V → ℝ) (v : V) : ℝ :=
  ∑ q, w q * B (pts q) v * (f (pts q) - f v)

theorem quadLinearBoltzmannOp_def (w : Fin nq → ℝ) (pts : Fin nq → V) (B : V → V → ℝ)
    (f : V → ℝ) :
    quadLinearBoltzmannOp w pts B f =
      fun v ↦ ∑ q, w q * B (pts q) v * (f (pts q) - f v) := rfl

@[simp, grind =]
theorem quadLinearBoltzmannOp_apply (w : Fin nq → ℝ) (pts : Fin nq → V) (B : V → V → ℝ)
    (f : V → ℝ) (v : V) :
    quadLinearBoltzmannOp w pts B f v = ∑ q, w q * B (pts q) v * (f (pts q) - f v) := rfl

/-- **Discrete mass conservation**: for a symmetric collision kernel $B$, the quadrature sum of
`quadLinearBoltzmannOp` vanishes identically. -/
theorem quadLinearBoltzmannOp_const_one_sum_eq_zero (w : Fin nq → ℝ) (pts : Fin nq → V)
    {B : V → V → ℝ} (hB_sym : ∀ p q, B (pts p) (pts q) = B (pts q) (pts p)) (f : V → ℝ) :
    quadAvg w pts (quadLinearBoltzmannOp w pts B f) = 0 := by
  simp only [quadAvg_def, quadLinearBoltzmannOp_apply, Finset.mul_sum]
  set S : ℝ := ∑ r : Fin nq, ∑ q : Fin nq, w r * (w q * B (pts q) (pts r) * (f (pts q) - f (pts r)))
  have hswap : S = -S := by
    calc S = ∑ q : Fin nq, ∑ r : Fin nq,
          w r * (w q * B (pts q) (pts r) * (f (pts q) - f (pts r))) := Finset.sum_comm
      _ = ∑ q : Fin nq, ∑ r : Fin nq,
          -(w q * (w r * B (pts r) (pts q) * (f (pts r) - f (pts q)))) := by
          refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
          rw [hB_sym q r]
          ring
      _ = -S := by simp only [Finset.sum_neg_distrib, S]
  linarith

/-- **Symmetric discrete entropy dissipation identity** for `quadLinearBoltzmannOp`. -/
theorem quadAvg_mul_quadLinearBoltzmannOp_eq (w : Fin nq → ℝ) (pts : Fin nq → V)
    {B : V → V → ℝ} (hB_sym : ∀ p q, B (pts p) (pts q) = B (pts q) (pts p))
    (ηDeriv f : V → ℝ) :
    quadAvg w pts (fun v ↦ ηDeriv v * quadLinearBoltzmannOp w pts B f v) =
      -(1 / 2 : ℝ) * ∑ r : Fin nq, ∑ q : Fin nq,
        w r * w q * B (pts q) (pts r) *
          (ηDeriv (pts q) - ηDeriv (pts r)) * (f (pts q) - f (pts r)) := by
  set S := quadAvg w pts (fun v ↦ ηDeriv v * quadLinearBoltzmannOp w pts B f v)
  have hS1 : S = ∑ r : Fin nq, ∑ q : Fin nq,
      w r * w q * B (pts q) (pts r) * ηDeriv (pts r) * (f (pts q) - f (pts r)) := by
    simp only [S, quadAvg_def, quadLinearBoltzmannOp_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  have hS2 : S = -(∑ r : Fin nq, ∑ q : Fin nq,
      w r * w q * B (pts q) (pts r) * ηDeriv (pts q) * (f (pts q) - f (pts r))) := by
    rw [hS1, Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hB_sym r q]
    ring
  have hsum : S + S = -(∑ r : Fin nq, ∑ q : Fin nq,
      w r * w q * B (pts q) (pts r) *
        (ηDeriv (pts q) - ηDeriv (pts r)) * (f (pts q) - f (pts r))) := by
    conv_lhs => lhs; rw [hS1]
    conv_lhs => rhs; rw [hS2]
    rw [← sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  linarith

/-- **Discrete kinetic entropy dissipation**: for nonnegative quadrature weights, nonnegative
symmetric collision kernel `B`, and `φ` monotone on a set containing `f (pts q)`,
`quadAvg w pts (fun v ↦ φ (f v) * quadLinearBoltzmannOp w pts B f v) ≤ 0`. -/
theorem quadLinearBoltzmannOp_dissipation {w : Fin nq → ℝ} (hw : ∀ q, 0 ≤ w q)
    (pts : Fin nq → V) {B : V → V → ℝ}
    (hB_sym : ∀ p q, B (pts p) (pts q) = B (pts q) (pts p))
    (hB_nonneg : ∀ p q, 0 ≤ B (pts p) (pts q))
    {D : Set ℝ} {φ : ℝ → ℝ} (hφ : MonotoneOn φ D)
    {f : V → ℝ} (hfD : ∀ q, f (pts q) ∈ D) :
    quadAvg w pts (fun v ↦ φ (f v) * quadLinearBoltzmannOp w pts B f v) ≤ 0 := by
  rw [quadAvg_mul_quadLinearBoltzmannOp_eq w pts hB_sym (fun v ↦ φ (f v)) f]
  have hnn : 0 ≤ ∑ r : Fin nq, ∑ q : Fin nq,
      w r * w q * B (pts q) (pts r) *
        (φ (f (pts q)) - φ (f (pts r))) * (f (pts q) - f (pts r)) := by
    refine Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun q _ ↦ ?_
    have hprod : 0 ≤ (φ (f (pts q)) - φ (f (pts r))) * (f (pts q) - f (pts r)) := by
      rcases le_total (f (pts r)) (f (pts q)) with hle | hle
      · exact mul_nonneg (sub_nonneg.2 (hφ (hfD r) (hfD q) hle)) (sub_nonneg.2 hle)
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hφ (hfD q) (hfD r) hle))
          (sub_nonpos.2 hle)
    rw [mul_assoc (w r * w q * B (pts q) (pts r))]
    exact mul_nonneg (mul_nonneg (mul_nonneg (hw r) (hw q)) (hB_nonneg q r)) hprod
  linarith

/-- Specialization of `quadLinearBoltzmannOp_dissipation` to the Maxwell–Boltzmann entropy
derivative `mbEntropyDeriv` on strictly positive discrete densities. -/
theorem quadLinearBoltzmannOp_mbEntropy_dissipation {w : Fin nq → ℝ} (hw : ∀ q, 0 ≤ w q)
    (pts : Fin nq → V) {B : V → V → ℝ}
    (hB_sym : ∀ p q, B (pts p) (pts q) = B (pts q) (pts p))
    (hB_nonneg : ∀ p q, 0 ≤ B (pts p) (pts q))
    {f : V → ℝ} (hf_pos : ∀ q, 0 < f (pts q)) :
    quadAvg w pts (fun v ↦ mbEntropyDeriv (f v) * quadLinearBoltzmannOp w pts B f v) ≤ 0 :=
  quadLinearBoltzmannOp_dissipation hw pts hB_sym hB_nonneg
    strictMonoOn_mbEntropyDeriv.monotoneOn hf_pos

/-- Discrete positive-density moment cone generated by quadrature `(w, pts)` and basis `m`. -/
def quadRealizableSet (w : Fin nq → ℝ) (pts : Fin nq → V)
    (m : V → MomentSpace N) : Set (MomentSpace N) :=
  {u | ∃ g : V → ℝ, (∀ q, 0 < g (pts q)) ∧ quadMomentVec w pts m g = u}

@[simp, grind =]
theorem quadRealizableSet_iff (w : Fin nq → ℝ) (pts : Fin nq → V)
    (m : V → MomentSpace N) (u : MomentSpace N) :
    u ∈ quadRealizableSet w pts m ↔
      ∃ g : V → ℝ, (∀ q, 0 < g (pts q)) ∧ quadMomentVec w pts m g = u := Iff.rfl

/-- Discrete nonnegative-density moment cone generated by quadrature `(w, pts)` and basis `m`. -/
def quadNonnegRealizableSet (w : Fin nq → ℝ) (pts : Fin nq → V)
    (m : V → MomentSpace N) : Set (MomentSpace N) :=
  {u | ∃ g : V → ℝ, (∀ q, 0 ≤ g (pts q)) ∧ quadMomentVec w pts m g = u}

@[simp, grind =]
theorem quadNonnegRealizableSet_iff (w : Fin nq → ℝ) (pts : Fin nq → V)
    (m : V → MomentSpace N) (u : MomentSpace N) :
    u ∈ quadNonnegRealizableSet w pts m ↔
      ∃ g : V → ℝ, (∀ q, 0 ≤ g (pts q)) ∧ quadMomentVec w pts m g = u := Iff.rfl

/-- Positive quadrature realizability implies nonnegative quadrature realizability. -/
theorem quadRealizableSet_subset_quadNonnegRealizableSet (w : Fin nq → ℝ) (pts : Fin nq → V)
    (m : V → MomentSpace N) :
    quadRealizableSet w pts m ⊆ quadNonnegRealizableSet w pts m := by
  rintro u ⟨g, hg, rfl⟩
  exact ⟨g, fun q ↦ (hg q).le, rfl⟩

/-- The discrete positive-density moment cone `quadRealizableSet` is convex. -/
theorem convex_quadRealizableSet (w : Fin nq → ℝ) (pts : Fin nq → V)
    (m : V → MomentSpace N) : Convex ℝ (quadRealizableSet w pts m) := by
  rintro u₁ ⟨g₁, hg₁, rfl⟩ u₂ ⟨g₂, hg₂, rfl⟩ a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using ⟨g₂, hg₂, rfl⟩
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simpa using ⟨g₁, hg₁, rfl⟩
  refine ⟨fun v ↦ a * g₁ v + b * g₂ v, fun q ↦ add_pos (mul_pos ha_pos (hg₁ q))
    (mul_pos hb_pos (hg₂ q)), ?_⟩
  rw [quadMomentVec_add, quadMomentVec_smul, quadMomentVec_smul]

/-- The discrete nonnegative-density moment cone `quadNonnegRealizableSet` is convex. -/
theorem convex_quadNonnegRealizableSet (w : Fin nq → ℝ) (pts : Fin nq → V)
    (m : V → MomentSpace N) : Convex ℝ (quadNonnegRealizableSet w pts m) := by
  rintro u₁ ⟨g₁, hg₁, rfl⟩ u₂ ⟨g₂, hg₂, rfl⟩ a b ha hb _
  refine ⟨fun v ↦ a * g₁ v + b * g₂ v, fun q ↦ add_nonneg (mul_nonneg ha (hg₁ q))
    (mul_nonneg hb (hg₂ q)), ?_⟩
  rw [quadMomentVec_add, quadMomentVec_smul, quadMomentVec_smul]

/-- Positive cone invariance of `quadRealizableSet`. -/
theorem smul_mem_quadRealizableSet (w : Fin nq → ℝ) (pts : Fin nq → V)
    (m : V → MomentSpace N) {c : ℝ} (hc : 0 < c) {u : MomentSpace N}
    (hu : u ∈ quadRealizableSet w pts m) :
    c • u ∈ quadRealizableSet w pts m := by
  obtain ⟨g, hg, rfl⟩ := hu
  exact ⟨fun v ↦ c * g v, fun q ↦ mul_pos hc (hg q), quadMomentVec_smul w pts m c g⟩

end Quadrature

/-! ### 2. Table 1 Velocity Parametrizations and Source Erratum -/

section Table1Parametrization

/-- Repaired 2D projected unit-disc velocity parametrization
$(\sqrt{1 - \mu^2}\cos\phi, \sqrt{1 - \mu^2}\sin\phi)$. -/
def sphereProjParam (μ φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.sqrt (1 - μ ^ 2) * Real.cos φ, Real.sqrt (1 - μ ^ 2) * Real.sin φ]

theorem sphereProjParam_def (μ φ : ℝ) :
    sphereProjParam μ φ =
      WithLp.toLp 2 ![Real.sqrt (1 - μ ^ 2) * Real.cos φ, Real.sqrt (1 - μ ^ 2) * Real.sin φ] :=
  rfl

@[simp, grind =]
theorem sphereProjParam_ofLp (μ φ : ℝ) :
    (sphereProjParam μ φ).ofLp =
      ![Real.sqrt (1 - μ ^ 2) * Real.cos φ, Real.sqrt (1 - μ ^ 2) * Real.sin φ] := rfl

/-- Repaired 3D unit-sphere velocity parametrization
$(\sqrt{1 - \mu^2}\cos\phi, \sqrt{1 - \mu^2}\sin\phi, \mu)$. -/
def sphereParam (μ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sqrt (1 - μ ^ 2) * Real.cos φ, Real.sqrt (1 - μ ^ 2) * Real.sin φ, μ]

theorem sphereParam_def (μ φ : ℝ) :
    sphereParam μ φ =
      WithLp.toLp 2
        ![Real.sqrt (1 - μ ^ 2) * Real.cos φ, Real.sqrt (1 - μ ^ 2) * Real.sin φ, μ] := rfl

@[simp, grind =]
theorem sphereParam_ofLp (μ φ : ℝ) :
    (sphereParam μ φ).ofLp =
      ![Real.sqrt (1 - μ ^ 2) * Real.cos φ, Real.sqrt (1 - μ ^ 2) * Real.sin φ, μ] := rfl

private lemma norm_sq_toLp2_two (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

private lemma norm_sq_toLp2_three (a b c : ℝ) :
    ‖(WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs]

/-- For $\mu \in [-1, 1]$ and $\phi \in \mathbb{R}$, `sphereParam μ φ` lies on the unit sphere. -/
theorem sphereParam_norm_eq_one {μ : ℝ} (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) :
    ‖sphereParam μ φ‖ = 1 := by
  have h1 : 0 ≤ 1 - μ ^ 2 := by nlinarith [hμ.1, hμ.2]
  have hsq : ‖sphereParam μ φ‖ ^ 2 = 1 := by
    rw [sphereParam_def, norm_sq_toLp2_three]
    calc (Real.sqrt (1 - μ ^ 2) * Real.cos φ) ^ 2 +
          (Real.sqrt (1 - μ ^ 2) * Real.sin φ) ^ 2 + μ ^ 2
        = Real.sqrt (1 - μ ^ 2) ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + μ ^ 2 := by ring
      _ = (1 - μ ^ 2) * 1 + μ ^ 2 := by
          rw [Real.sq_sqrt h1, Real.cos_sq_add_sin_sq]
      _ = 1 := by ring
  nlinarith [norm_nonneg (sphereParam μ φ)]

/-- For $\mu \in [-1, 1]$ and $\phi \in \mathbb{R}$, `sphereProjParam μ φ` has norm $\le 1$. -/
theorem sphereProjParam_norm_le_one {μ : ℝ} (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) :
    ‖sphereProjParam μ φ‖ ≤ 1 := by
  have h1 : 0 ≤ 1 - μ ^ 2 := by nlinarith [hμ.1, hμ.2]
  have hsq : ‖sphereProjParam μ φ‖ ^ 2 = 1 - μ ^ 2 := by
    rw [sphereProjParam_def, norm_sq_toLp2_two]
    calc (Real.sqrt (1 - μ ^ 2) * Real.cos φ) ^ 2 +
          (Real.sqrt (1 - μ ^ 2) * Real.sin φ) ^ 2
        = Real.sqrt (1 - μ ^ 2) ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = 1 - μ ^ 2 := by rw [Real.sq_sqrt h1, Real.cos_sq_add_sin_sq, mul_one]
  nlinarith [norm_nonneg (sphereProjParam μ φ), sq_nonneg μ]

/-- At the equator $\mu = 0$, the projected point `sphereProjParam 0 φ` lies on the unit circle.
-/
theorem sphereProjParam_norm_zero (φ : ℝ) : ‖sphereProjParam 0 φ‖ = 1 := by
  have hsq : ‖sphereProjParam 0 φ‖ ^ 2 = 1 := by
    rw [sphereProjParam_def, norm_sq_toLp2_two]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, Real.sqrt_one,
      one_mul, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (sphereProjParam 0 φ)]

/-- For $\mu \in [-1, 1] \setminus \{0\}$, `sphereProjParam μ φ` lies strictly inside the 2D
velocity disc $\{v \mid \|v\| < 1\}$. -/
theorem sphereProjParam_norm_lt_one {μ : ℝ} (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) (hμ0 : μ ≠ 0)
    (φ : ℝ) :
    ‖sphereProjParam μ φ‖ < 1 := by
  have h1 : 0 ≤ 1 - μ ^ 2 := by nlinarith [hμ.1, hμ.2]
  have hsq : ‖sphereProjParam μ φ‖ ^ 2 = 1 - μ ^ 2 := by
    rw [sphereProjParam_def, norm_sq_toLp2_two]
    calc (Real.sqrt (1 - μ ^ 2) * Real.cos φ) ^ 2 +
          (Real.sqrt (1 - μ ^ 2) * Real.sin φ) ^ 2
        = Real.sqrt (1 - μ ^ 2) ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = 1 - μ ^ 2 := by rw [Real.sq_sqrt h1, Real.cos_sq_add_sin_sq, mul_one]
  have hμ_pos : 0 < μ ^ 2 := sq_pos_of_ne_zero hμ0
  have hlt_sq : ‖sphereProjParam μ φ‖ ^ 2 < 1 := by linarith
  nlinarith [norm_nonneg (sphereProjParam μ φ)]

/-- Literal 2D projected unit-disc formula using $\sqrt{1 - \mu}$ instead of $\sqrt{1 - \mu^2}$. -/
def table1ProjParam (μ φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.sqrt (1 - μ) * Real.cos φ, Real.sqrt (1 - μ) * Real.sin φ]

theorem table1ProjParam_def (μ φ : ℝ) :
    table1ProjParam μ φ =
      WithLp.toLp 2 ![Real.sqrt (1 - μ) * Real.cos φ, Real.sqrt (1 - μ) * Real.sin φ] := rfl

@[simp, grind =]
theorem table1ProjParam_ofLp (μ φ : ℝ) :
    (table1ProjParam μ φ).ofLp =
      ![Real.sqrt (1 - μ) * Real.cos φ, Real.sqrt (1 - μ) * Real.sin φ] := rfl

/-- Literal 3D unit-sphere formula using $\sqrt{1 - \mu}$ instead of $\sqrt{1 - \mu^2}$. -/
def table1SphereParam (μ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sqrt (1 - μ) * Real.cos φ, Real.sqrt (1 - μ) * Real.sin φ, μ]

theorem table1SphereParam_def (μ φ : ℝ) :
    table1SphereParam μ φ =
      WithLp.toLp 2 ![Real.sqrt (1 - μ) * Real.cos φ, Real.sqrt (1 - μ) * Real.sin φ, μ] := rfl

@[simp, grind =]
theorem table1SphereParam_ofLp (μ φ : ℝ) :
    (table1SphereParam μ φ).ofLp =
      ![Real.sqrt (1 - μ) * Real.cos φ, Real.sqrt (1 - μ) * Real.sin φ, μ] := rfl

/-- **Source erratum counterexample**: at $(\mu, \phi) = (-1/2, 0) \in [-1, 1] \times [0, 2\pi)$,
the literal velocity parametrizations satisfy $\|\mathbf{v}_{\mathrm{proj}}\| = \sqrt{3/2} > 1$ and
$\|\mathbf{v}_{\mathrm{sphere}}\| = \sqrt{7/4} > 1$, leaving the unit disc and unit sphere. -/
theorem table1_param_norm_gt_one :
    (-1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 ∧ (0 : ℝ) ∈ Set.Ico 0 (2 * Real.pi) ∧
    ‖table1ProjParam (-1 / 2) 0‖ = Real.sqrt (3 / 2) ∧
    1 < ‖table1ProjParam (-1 / 2) 0‖ ∧
    ‖table1SphereParam (-1 / 2) 0‖ = Real.sqrt (7 / 4) ∧
    1 < ‖table1SphereParam (-1 / 2) 0‖ := by
  have hμ : (-1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hφ : (0 : ℝ) ∈ Set.Ico 0 (2 * Real.pi) := ⟨le_rfl, mul_pos two_pos Real.pi_pos⟩
  have hproj_sq : ‖table1ProjParam (-1 / 2) 0‖ ^ 2 = (3 / 2 : ℝ) := by
    rw [table1ProjParam_def, norm_sq_toLp2_two, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
      zero_pow (by norm_num), add_zero, show (1 - (-1 / 2 : ℝ)) = 3 / 2 by norm_num,
      Real.sq_sqrt (by norm_num)]
  have hproj_eq : ‖table1ProjParam (-1 / 2) 0‖ = Real.sqrt (3 / 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hproj_sq]
  have hsph_sq : ‖table1SphereParam (-1 / 2) 0‖ ^ 2 = (7 / 4 : ℝ) := by
    rw [table1SphereParam_def, norm_sq_toLp2_three, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
      zero_pow (by norm_num), add_zero, show (1 - (-1 / 2 : ℝ)) = 3 / 2 by norm_num,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hsph_eq : ‖table1SphereParam (-1 / 2) 0‖ = Real.sqrt (7 / 4) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsph_sq]
  refine ⟨hμ, hφ, hproj_eq, ?_, hsph_eq, ?_⟩
  · nlinarith [norm_nonneg (table1ProjParam (-1 / 2) 0)]
  · nlinarith [norm_nonneg (table1SphereParam (-1 / 2) 0)]

end Table1Parametrization

/-! ### 3. Finite-Volume Kinetic Scheme, Conservation, CFL Realizability, and Entropy -/

section FiniteVolumeScheme

/-- Finite-volume spatial mesh on cell index type `I`, recording cell areas `A`, symmetric
neighbor lists `nbrs`, and nonnegative symmetric interface lengths `faceLen`. -/
@[ext]
structure FVGrid (I : Type*) where
  /-- Control-volume area (or length in 1D) $A_i$. -/
  A : I → ℝ
  /-- Neighboring cell finset $\mathcal{N}(i)$. -/
  nbrs : I → Finset I
  /-- Interface length $l_{i,j}$ between cell $i$ and cell $j$. -/
  faceLen : I → I → ℝ
  /-- Every control volume has strictly positive area $A_i > 0$. -/
  area_pos : ∀ i, 0 < A i
  /-- Adjacency symmetry: $j \in \mathcal{N}(i) \iff i \in \mathcal{N}(j)$. -/
  nbrs_symm : ∀ i j, j ∈ nbrs i ↔ i ∈ nbrs j
  /-- Interface length symmetry: $l_{i,j} = l_{j,i}$. -/
  faceLen_symm : ∀ i j, faceLen i j = faceLen j i
  /-- Nonnegativity of interface lengths: $l_{i,j} \ge 0$. -/
  faceLen_nonneg : ∀ i j, 0 ≤ faceLen i j

variable {I V : Type*} {nq N : ℕ}

/-- Finite-volume kinetic flux term
$G(i) = A_i^{-1} \sum_{j \in \mathcal{N}(i)} l_{i,j} \langle m\,F_n(i, j, \cdot) \rangle$. -/
def fvFluxTerm (grid : FVGrid I) (w : Fin nq → ℝ) (pts : Fin nq → V)
    (m : V → MomentSpace N) (numFlux : I → I → V → ℝ) (i : I) : MomentSpace N :=
  (grid.A i)⁻¹ • ∑ j ∈ grid.nbrs i, grid.faceLen i j • quadMomentVec w pts m (numFlux i j)

@[simp, grind =]
theorem fvFluxTerm_apply (grid : FVGrid I) (w : Fin nq → ℝ) (pts : Fin nq → V)
    (m : V → MomentSpace N) (numFlux : I → I → V → ℝ) (i : I) :
    fvFluxTerm grid w pts m numFlux i =
      (grid.A i)⁻¹ • ∑ j ∈ grid.nbrs i, grid.faceLen i j • quadMomentVec w pts m (numFlux i j) :=
  rfl

/-- Finite-volume cell collision source term
$D(i) = \langle m\,Q_n(f_i) \rangle$. -/
def fvCollisionTerm (w : Fin nq → ℝ) (pts : Fin nq → V) (m : V → MomentSpace N)
    (B : V → V → ℝ) (f : I → V → ℝ) (i : I) : MomentSpace N :=
  quadMomentVec w pts m (quadLinearBoltzmannOp w pts B (f i))

@[simp, grind =]
theorem fvCollisionTerm_apply (w : Fin nq → ℝ) (pts : Fin nq → V) (m : V → MomentSpace N)
    (B : V → V → ℝ) (f : I → V → ℝ) (i : I) :
    fvCollisionTerm w pts m B f i =
      quadMomentVec w pts m (quadLinearBoltzmannOp w pts B (f i)) := rfl

/-- Explicit Euler finite-volume moment update
$u^{n+1, i} = u^{n, i} + \Delta t\,(D(i) - G(i))$. -/
def fvEulerStep (grid : FVGrid I) (w : Fin nq → ℝ) (pts : Fin nq → V)
    (m : V → MomentSpace N) (B : V → V → ℝ) (numFlux : I → I → V → ℝ)
    (f : I → V → ℝ) (u : I → MomentSpace N) (Δt : ℝ) (i : I) : MomentSpace N :=
  u i + Δt • (fvCollisionTerm w pts m B f i - fvFluxTerm grid w pts m numFlux i)

@[simp, grind =]
theorem fvEulerStep_apply (grid : FVGrid I) (w : Fin nq → ℝ) (pts : Fin nq → V)
    (m : V → MomentSpace N) (B : V → V → ℝ) (numFlux : I → I → V → ℝ)
    (f : I → V → ℝ) (u : I → MomentSpace N) (Δt : ℝ) (i : I) :
    fvEulerStep grid w pts m B numFlux f u Δt i =
      u i + Δt • (fvCollisionTerm w pts m B f i - fvFluxTerm grid w pts m numFlux i) := rfl

/-- Literal cell collision source formula from line 771 of `arXiv:2106.09445v1`, carrying the
extraneous $A_i^{-1}$ factor $D_{\mathrm{lit}}(i) = A_i^{-1} \langle m\,Q_n(f_i) \rangle$. -/
def fvCollisionTermLiteral (grid : FVGrid I) (w : Fin nq → ℝ) (pts : Fin nq → V)
    (m : V → MomentSpace N) (B : V → V → ℝ) (f : I → V → ℝ) (i : I) : MomentSpace N :=
  (grid.A i)⁻¹ • fvCollisionTerm w pts m B f i

@[simp, grind =]
theorem fvCollisionTermLiteral_apply (grid : FVGrid I) (w : Fin nq → ℝ) (pts : Fin nq → V)
    (m : V → MomentSpace N) (B : V → V → ℝ) (f : I → V → ℝ) (i : I) :
    fvCollisionTermLiteral grid w pts m B f i =
      (grid.A i)⁻¹ • fvCollisionTerm w pts m B f i := rfl

/-- Explicit Euler moment update using the literal $A_i^{-1}$-scaled collision source
`fvCollisionTermLiteral` from line 771 of `arXiv:2106.09445v1`. -/
def fvEulerStepLiteral (grid : FVGrid I) (w : Fin nq → ℝ) (pts : Fin nq → V)
    (m : V → MomentSpace N) (B : V → V → ℝ) (numFlux : I → I → V → ℝ)
    (f : I → V → ℝ) (u : I → MomentSpace N) (Δt : ℝ) (i : I) : MomentSpace N :=
  u i + Δt • (fvCollisionTermLiteral grid w pts m B f i - fvFluxTerm grid w pts m numFlux i)

@[simp, grind =]
theorem fvEulerStepLiteral_apply (grid : FVGrid I) (w : Fin nq → ℝ) (pts : Fin nq → V)
    (m : V → MomentSpace N) (B : V → V → ℝ) (numFlux : I → I → V → ℝ)
    (f : I → V → ℝ) (u : I → MomentSpace N) (Δt : ℝ) (i : I) :
    fvEulerStepLiteral grid w pts m B numFlux f u Δt i =
      u i + Δt •
        (fvCollisionTermLiteral grid w pts m B f i - fvFluxTerm grid w pts m numFlux i) := rfl

/-- Total area-weighted moment across the mesh $\sum_i A_i u^i$. -/
def fvTotalMoment [Fintype I] (grid : FVGrid I) (u : I → MomentSpace N) : MomentSpace N :=
  ∑ i, grid.A i • u i

@[simp, grind =]
theorem fvTotalMoment_apply [Fintype I] (grid : FVGrid I) (u : I → MomentSpace N) :
    fvTotalMoment grid u = ∑ i, grid.A i • u i := rfl

/-- **Telescopic flux cancellation**: for an antisymmetric numerical flux
$F_n(i, j, v) + F_n(j, i, v) = 0$ on a finite `FVGrid`, $\sum_i A_i G(i) = 0$. -/
theorem fvFluxTerm_sum_eq_zero [Fintype I] (grid : FVGrid I) (w : Fin nq → ℝ)
    (pts : Fin nq → V) (m : V → MomentSpace N) (numFlux : I → I → V → ℝ)
    (hflux_anti : ∀ i j v, numFlux i j v + numFlux j i v = 0) :
    ∑ i, grid.A i • fvFluxTerm grid w pts m numFlux i = 0 := by
  classical
  have hcancel : ∀ i, grid.A i • fvFluxTerm grid w pts m numFlux i =
      ∑ j ∈ grid.nbrs i, grid.faceLen i j • quadMomentVec w pts m (numFlux i j) := fun i ↦ by
    rw [fvFluxTerm_apply, smul_smul, mul_inv_cancel₀ (grid.area_pos i).ne', one_smul]
  simp_rw [hcancel]
  let T : I → I → MomentSpace N := fun i j ↦
    if j ∈ grid.nbrs i then grid.faceLen i j • quadMomentVec w pts m (numFlux i j) else 0
  have hsum_T : (∑ i, ∑ j ∈ grid.nbrs i,
      grid.faceLen i j • quadMomentVec w pts m (numFlux i j)) = ∑ i, ∑ j, T i j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext j; simp) fun j _ ↦ rfl
  have hT_anti : ∀ i j, T i j + T j i = 0 := fun i j ↦ by
    dsimp only [T]
    by_cases hij : j ∈ grid.nbrs i
    · have hji : i ∈ grid.nbrs j := (grid.nbrs_symm i j).1 hij
      have hneg : numFlux j i = fun v ↦ -numFlux i j v :=
        funext fun v ↦ eq_neg_of_add_eq_zero_right (hflux_anti i j v)
      simp only [hij, hji, ↓reduceIte, grid.faceLen_symm j i, hneg, quadMomentVec_neg, smul_neg,
        add_neg_cancel]
    · have hji : i ∉ grid.nbrs j := fun h ↦ hij ((grid.nbrs_symm i j).2 h)
      simp only [hij, hji, ↓reduceIte, add_zero]
  set S : MomentSpace N := ∑ i, ∑ j, T i j
  have hS_add : S + S = 0 := by
    have hswap : S = ∑ i, ∑ j, T j i := Finset.sum_comm
    conv_lhs => rhs; rw [hswap]
    dsimp only [S]
    simp_rw [← Finset.sum_add_distrib, hT_anti, Finset.sum_const_zero]
  have h2S : (2 : ℝ) • S = 0 := by rw [two_smul, hS_add]
  rw [hsum_T]
  exact (smul_eq_zero.1 h2S).resolve_left (by norm_num)

/-- **Discrete mass conservation of explicit Euler finite-volume update**: when $m_0(v) = 1$,
$B$ is symmetric, and the numerical flux is antisymmetric, total mass
$\sum_i A_i u^{n, i}_0$ is invariant under `fvEulerStep`. -/
theorem fvEulerStep_mass_conservation [Fintype I] (grid : FVGrid I) (w : Fin nq → ℝ)
    (pts : Fin nq → V) {m : V → MomentSpace N} (hm0 : ∀ v, (m v).ofLp 0 = 1)
    {B : V → V → ℝ} (hB_sym : ∀ p q, B (pts p) (pts q) = B (pts q) (pts p))
    (numFlux : I → I → V → ℝ) (hflux_anti : ∀ i j v, numFlux i j v + numFlux j i v = 0)
    (f : I → V → ℝ) (u : I → MomentSpace N) (Δt : ℝ) :
    (fvTotalMoment grid (fvEulerStep grid w pts m B numFlux f u Δt)).ofLp 0 =
      (fvTotalMoment grid u).ofLp 0 := by
  have h1 : (∑ i, grid.A i • (Δt • fvCollisionTerm w pts m B f i)) =
      Δt • ∑ i, grid.A i • fvCollisionTerm w pts m B f i := by
    simp_rw [smul_comm (grid.A _) Δt, ← Finset.smul_sum]
  have h2 : (∑ i, grid.A i • (Δt • fvFluxTerm grid w pts m numFlux i)) =
      Δt • ∑ i, grid.A i • fvFluxTerm grid w pts m numFlux i := by
    simp_rw [smul_comm (grid.A _) Δt, ← Finset.smul_sum]
  have hstep : fvTotalMoment grid (fvEulerStep grid w pts m B numFlux f u Δt) =
      fvTotalMoment grid u + Δt • ((∑ i, grid.A i • fvCollisionTerm w pts m B f i) -
        ∑ i, grid.A i • fvFluxTerm grid w pts m numFlux i) := by
    simp only [fvTotalMoment_apply, fvEulerStep_apply, smul_add, smul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    rw [h1, h2, ← smul_sub]
  rw [hstep, fvFluxTerm_sum_eq_zero grid w pts m numFlux hflux_anti, sub_zero,
    WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    WithLp.ofLp_sum, Finset.sum_apply]
  have hcoll0 : ∀ i, (grid.A i • fvCollisionTerm w pts m B f i).ofLp 0 = 0 := fun i ↦ by
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, fvCollisionTerm_apply,
      quadMomentVec_ofLp_eq]
    have hfun : (fun v ↦ quadLinearBoltzmannOp w pts B (f i) v * (m v).ofLp 0) =
        quadLinearBoltzmannOp w pts B (f i) := funext fun v ↦ by rw [hm0 v, mul_one]
    rw [hfun, quadLinearBoltzmannOp_const_one_sum_eq_zero w pts hB_sym (f i), mul_zero]
  simp_rw [hcoll0, Finset.sum_const_zero, mul_zero, add_zero]

/-- Kinetic upwind numerical flux $F_{\mathrm{up}}(i, j, v) = v_{i,j} (f_i(v)$ if
$0 \le v_{i,j}$ else $f_j(v))$. -/
def upwindFlux (vFlux : I → I → V → ℝ) (f : I → V → ℝ) (i j : I) (v : V) : ℝ :=
  vFlux i j v * (if 0 ≤ vFlux i j v then f i v else f j v)

@[simp, grind =]
theorem upwindFlux_apply (vFlux : I → I → V → ℝ) (f : I → V → ℝ) (i j : I) (v : V) :
    upwindFlux vFlux f i j v = vFlux i j v * (if 0 ≤ vFlux i j v then f i v else f j v) := rfl

/-- Skew-symmetry of the kinetic upwind flux when the interface velocity is skew-symmetric. -/
theorem upwindFlux_antisymm {vFlux : I → I → V → ℝ}
    (hv_anti : ∀ i j v, vFlux j i v = -vFlux i j v) (f : I → V → ℝ) (i j : I) (v : V) :
    upwindFlux vFlux f i j v + upwindFlux vFlux f j i v = 0 := by
  simp only [upwindFlux_apply, hv_anti i j v]
  rcases lt_trichotomy (vFlux i j v) 0 with hlt | heq | hgt
  · have h1 : ¬ (0 ≤ vFlux i j v) := not_le.2 hlt
    have h2 : 0 ≤ -vFlux i j v := neg_nonneg.2 hlt.le
    simp only [h1, h2, ↓reduceIte]
    ring
  · simp [heq]
  · have h1 : 0 ≤ vFlux i j v := hgt.le
    have h2 : ¬ (0 ≤ -vFlux i j v) := not_le.2 (neg_lt_zero.2 hgt)
    simp only [h1, h2, ↓reduceIte]
    ring

/-- Positive-part splitting of `upwindFlux vFlux f i j v`. -/
theorem upwindFlux_eq_max (vFlux : I → I → V → ℝ) (f : I → V → ℝ) (i j : I) (v : V) :
    upwindFlux vFlux f i j v =
      max (vFlux i j v) 0 * f i v - max (-vFlux i j v) 0 * f j v := by
  simp only [upwindFlux_apply]
  split_ifs with h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), zero_mul, sub_zero]
  · have hlt := not_le.1 h
    rw [max_eq_right hlt.le, max_eq_left (neg_nonneg.2 hlt.le), zero_mul, zero_sub]
    ring

/-- Explicit Euler upwind kinetic density update at cell `i` and velocity `v`. -/
def fvUpwindDensityStep (grid : FVGrid I) (w : Fin nq → ℝ) (pts : Fin nq → V)
    (B : V → V → ℝ) (vFlux : I → I → V → ℝ) (Δt : ℝ) (f : I → V → ℝ) (i : I) (v : V) : ℝ :=
  f i v + Δt * (quadLinearBoltzmannOp w pts B (f i) v -
    (grid.A i)⁻¹ * ∑ j ∈ grid.nbrs i, grid.faceLen i j * upwindFlux vFlux f i j v)

@[simp, grind =]
theorem fvUpwindDensityStep_apply (grid : FVGrid I) (w : Fin nq → ℝ) (pts : Fin nq → V)
    (B : V → V → ℝ) (vFlux : I → I → V → ℝ) (Δt : ℝ) (f : I → V → ℝ) (i : I) (v : V) :
    fvUpwindDensityStep grid w pts B vFlux Δt f i v =
      f i v + Δt * (quadLinearBoltzmannOp w pts B (f i) v -
        (grid.A i)⁻¹ * ∑ j ∈ grid.nbrs i, grid.faceLen i j * upwindFlux vFlux f i j v) := rfl

/-- Exact algebraic decomposition of `fvUpwindDensityStep` into self, incoming-neighbor, and
collision-scattering combinations. -/
theorem fvUpwindDensityStep_eq_combo (grid : FVGrid I) (w : Fin nq → ℝ) (pts : Fin nq → V)
    (B : V → V → ℝ) (vFlux : I → I → V → ℝ) (Δt : ℝ) (f : I → V → ℝ) (i : I) (p : Fin nq) :
    fvUpwindDensityStep grid w pts B vFlux Δt f i (pts p) =
      (1 - Δt * ((grid.A i)⁻¹ * ∑ j ∈ grid.nbrs i, grid.faceLen i j * max (vFlux i j (pts p)) 0 +
          ∑ q, w q * B (pts q) (pts p))) * f i (pts p) +
        Δt * (grid.A i)⁻¹ *
          ∑ j ∈ grid.nbrs i, grid.faceLen i j * max (-vFlux i j (pts p)) 0 * f j (pts p) +
        Δt * ∑ q, w q * B (pts q) (pts p) * f i (pts q) := by
  rw [fvUpwindDensityStep_apply, quadLinearBoltzmannOp_apply]
  have hflux : ∑ j ∈ grid.nbrs i, grid.faceLen i j * upwindFlux vFlux f i j (pts p) =
      (∑ j ∈ grid.nbrs i, grid.faceLen i j * max (vFlux i j (pts p)) 0) * f i (pts p) -
        ∑ j ∈ grid.nbrs i, grid.faceLen i j * max (-vFlux i j (pts p)) 0 * f j (pts p) := by
    simp_rw [upwindFlux_eq_max, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hcoll : ∑ q, w q * B (pts q) (pts p) * (f i (pts q) - f i (pts p)) =
      (∑ q, w q * B (pts q) (pts p) * f i (pts q)) -
        (∑ q, w q * B (pts q) (pts p)) * f i (pts p) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [hflux, hcoll]
  ring

/-- The quadrature moment vector of `fvUpwindDensityStep` equals `fvEulerStep` with upwind
fluxes and cell moments `u k = quadMomentVec w pts m (f k)`. -/
theorem fvUpwindDensityStep_momentVec_eq_fvEulerStep (grid : FVGrid I) (w : Fin nq → ℝ)
    (pts : Fin nq → V) (m : V → MomentSpace N) (B : V → V → ℝ) (vFlux : I → I → V → ℝ)
    (Δt : ℝ) (f : I → V → ℝ) (i : I) :
    quadMomentVec w pts m (fvUpwindDensityStep grid w pts B vFlux Δt f i) =
      fvEulerStep grid w pts m B (upwindFlux vFlux f) f
        (fun k ↦ quadMomentVec w pts m (f k)) Δt i := by
  rw [fvEulerStep_apply, fvCollisionTerm_apply, fvFluxTerm_apply]
  have hfn : fvUpwindDensityStep grid w pts B vFlux Δt f i =
      fun v ↦ f i v + Δt * (quadLinearBoltzmannOp w pts B (f i) v +
        (-(grid.A i)⁻¹) * ∑ j ∈ grid.nbrs i, grid.faceLen i j * upwindFlux vFlux f i j v) := by
    ext v; rw [fvUpwindDensityStep_apply]; ring
  rw [hfn, quadMomentVec_add, quadMomentVec_smul, quadMomentVec_add, quadMomentVec_smul,
    quadMomentVec_sum]
  simp only [neg_smul, sub_eq_add_neg, smul_add, smul_neg]

/-- **Upwind kinetic CFL nonnegativity**: under `0 ≤ Δt`, `0 ≤ w`, `0 ≤ B`, `0 ≤ f`, and the
explicit CFL bound `≤ 1`, the updated kinetic density stays nonnegative. -/
theorem fvUpwindStep_nonneg_of_cfl (grid : FVGrid I) {w : Fin nq → ℝ} (hw : ∀ q, 0 ≤ w q)
    (pts : Fin nq → V) {B : V → V → ℝ} (hB_nn : ∀ q p, 0 ≤ B (pts q) (pts p))
    (vFlux : I → I → V → ℝ) {Δt : ℝ} (hΔt : 0 ≤ Δt)
    {f : I → V → ℝ} (hf_nn : ∀ i q, 0 ≤ f i (pts q))
    (hcfl : ∀ i p, Δt * ((grid.A i)⁻¹ *
      ∑ j ∈ grid.nbrs i, grid.faceLen i j * max (vFlux i j (pts p)) 0 +
      ∑ q, w q * B (pts q) (pts p)) ≤ 1)
    (i : I) (p : Fin nq) :
    0 ≤ fvUpwindDensityStep grid w pts B vFlux Δt f i (pts p) := by
  rw [fvUpwindDensityStep_eq_combo]
  have hself : 0 ≤ (1 - Δt * ((grid.A i)⁻¹ *
      ∑ j ∈ grid.nbrs i, grid.faceLen i j * max (vFlux i j (pts p)) 0 +
      ∑ q, w q * B (pts q) (pts p))) * f i (pts p) :=
    mul_nonneg (sub_nonneg.2 (hcfl i p)) (hf_nn i p)
  have hnbr : 0 ≤ Δt * (grid.A i)⁻¹ * ∑ j ∈ grid.nbrs i,
      grid.faceLen i j * max (-vFlux i j (pts p)) 0 * f j (pts p) :=
    mul_nonneg (mul_nonneg hΔt (inv_nonneg.2 (grid.area_pos i).le))
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (grid.faceLen_nonneg i j)
        (le_max_right _ _)) (hf_nn j p))
  have hcoll : 0 ≤ Δt * ∑ q, w q * B (pts q) (pts p) * f i (pts q) :=
    mul_nonneg hΔt (Finset.sum_nonneg fun q _ ↦
      mul_nonneg (mul_nonneg (hw q) (hB_nn q p)) (hf_nn i q))
  linarith

/-- **Upwind kinetic CFL positivity**: under `0 ≤ Δt`, `0 ≤ w`, `0 ≤ B`, `0 < f`, and the strict
CFL bound `< 1`, the updated kinetic density stays strictly positive. -/
theorem fvUpwindStep_pos_of_cfl (grid : FVGrid I) {w : Fin nq → ℝ} (hw : ∀ q, 0 ≤ w q)
    (pts : Fin nq → V) {B : V → V → ℝ} (hB_nn : ∀ q p, 0 ≤ B (pts q) (pts p))
    (vFlux : I → I → V → ℝ) {Δt : ℝ} (hΔt : 0 ≤ Δt)
    {f : I → V → ℝ} (hf_pos : ∀ i q, 0 < f i (pts q))
    (hcfl : ∀ i p, Δt * ((grid.A i)⁻¹ *
      ∑ j ∈ grid.nbrs i, grid.faceLen i j * max (vFlux i j (pts p)) 0 +
      ∑ q, w q * B (pts q) (pts p)) < 1)
    (i : I) (p : Fin nq) :
    0 < fvUpwindDensityStep grid w pts B vFlux Δt f i (pts p) := by
  rw [fvUpwindDensityStep_eq_combo]
  have hself : 0 < (1 - Δt * ((grid.A i)⁻¹ *
      ∑ j ∈ grid.nbrs i, grid.faceLen i j * max (vFlux i j (pts p)) 0 +
      ∑ q, w q * B (pts q) (pts p))) * f i (pts p) :=
    mul_pos (sub_pos.2 (hcfl i p)) (hf_pos i p)
  have hnbr : 0 ≤ Δt * (grid.A i)⁻¹ * ∑ j ∈ grid.nbrs i,
      grid.faceLen i j * max (-vFlux i j (pts p)) 0 * f j (pts p) :=
    mul_nonneg (mul_nonneg hΔt (inv_nonneg.2 (grid.area_pos i).le))
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (grid.faceLen_nonneg i j)
        (le_max_right _ _)) (hf_pos j p).le)
  have hcoll : 0 ≤ Δt * ∑ q, w q * B (pts q) (pts p) * f i (pts q) :=
    mul_nonneg hΔt (Finset.sum_nonneg fun q _ ↦
      mul_nonneg (mul_nonneg (hw q) (hB_nn q p)) (hf_pos i q).le)
  linarith

/-- Under the weak CFL bound `≤ 1` and nonnegative densities, `fvEulerStep` stays in
`quadNonnegRealizableSet`. -/
theorem fvUpwindMoment_nonnegRealizable_of_cfl (grid : FVGrid I) {w : Fin nq → ℝ}
    (hw : ∀ q, 0 ≤ w q) (pts : Fin nq → V) (m : V → MomentSpace N)
    {B : V → V → ℝ} (hB_nn : ∀ q p, 0 ≤ B (pts q) (pts p))
    (vFlux : I → I → V → ℝ) {Δt : ℝ} (hΔt : 0 ≤ Δt)
    {f : I → V → ℝ} (hf_nn : ∀ i q, 0 ≤ f i (pts q))
    (hcfl : ∀ i p, Δt * ((grid.A i)⁻¹ *
      ∑ j ∈ grid.nbrs i, grid.faceLen i j * max (vFlux i j (pts p)) 0 +
      ∑ q, w q * B (pts q) (pts p)) ≤ 1)
    (i : I) :
    fvEulerStep grid w pts m B (upwindFlux vFlux f) f
      (fun k ↦ quadMomentVec w pts m (f k)) Δt i ∈ quadNonnegRealizableSet w pts m :=
  ⟨fvUpwindDensityStep grid w pts B vFlux Δt f i,
    fvUpwindStep_nonneg_of_cfl grid hw pts hB_nn vFlux hΔt hf_nn hcfl i,
    fvUpwindDensityStep_momentVec_eq_fvEulerStep grid w pts m B vFlux Δt f i⟩

/-- **Upwind kinetic CFL realizability**: under the strict CFL bound `< 1` and positive
densities, `fvEulerStep` preserves membership in the positive-density moment cone
`quadRealizableSet w pts m`. -/
theorem fvUpwindMoment_realizable_of_cfl (grid : FVGrid I) {w : Fin nq → ℝ}
    (hw : ∀ q, 0 ≤ w q) (pts : Fin nq → V) (m : V → MomentSpace N)
    {B : V → V → ℝ} (hB_nn : ∀ q p, 0 ≤ B (pts q) (pts p))
    (vFlux : I → I → V → ℝ) {Δt : ℝ} (hΔt : 0 ≤ Δt)
    {f : I → V → ℝ} (hf_pos : ∀ i q, 0 < f i (pts q))
    (hcfl : ∀ i p, Δt * ((grid.A i)⁻¹ *
      ∑ j ∈ grid.nbrs i, grid.faceLen i j * max (vFlux i j (pts p)) 0 +
      ∑ q, w q * B (pts q) (pts p)) < 1)
    (i : I) :
    fvEulerStep grid w pts m B (upwindFlux vFlux f) f
      (fun k ↦ quadMomentVec w pts m (f k)) Δt i ∈ quadRealizableSet w pts m :=
  ⟨fvUpwindDensityStep grid w pts B vFlux Δt f i,
    fvUpwindStep_pos_of_cfl grid hw pts hB_nn vFlux hΔt hf_pos hcfl i,
    fvUpwindDensityStep_momentVec_eq_fvEulerStep grid w pts m B vFlux Δt f i⟩

/-- `mbEntropy` is convex on $[0, \infty)$. -/
theorem convexOn_mbEntropy_Ici : ConvexOn ℝ (Set.Ici (0 : ℝ)) mbEntropy := by
  have hmul : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun z : ℝ ↦ z * Real.log z) :=
    Real.convexOn_mul_log
  have hneg : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun z : ℝ ↦ -z) :=
    ⟨convex_Ici 0, fun x _ y _ a b _ _ _ ↦ by simp only [smul_eq_mul]; linarith⟩
  have hadd : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun z : ℝ ↦ z * Real.log z + -z) := hmul.add hneg
  have heq : (fun z : ℝ ↦ z * Real.log z + -z) = mbEntropy :=
    funext fun z ↦ by rw [mbEntropy_def, sub_eq_add_neg]
  exact heq ▸ hadd

/-- Total area- and quadrature-weighted discrete Maxwell–Boltzmann kinetic entropy across the
finite-volume grid. -/
def fvTotalEntropy [Fintype I] (grid : FVGrid I) (w : Fin nq → ℝ) (pts : Fin nq → V)
    (f : I → V → ℝ) : ℝ :=
  ∑ i, grid.A i * quadAvg w pts (fun v ↦ mbEntropy (f i v))

@[simp, grind =]
theorem fvTotalEntropy_apply [Fintype I] (grid : FVGrid I) (w : Fin nq → ℝ) (pts : Fin nq → V)
    (f : I → V → ℝ) :
    fvTotalEntropy grid w pts f =
      ∑ i, grid.A i * quadAvg w pts (fun v ↦ mbEntropy (f i v)) := rfl

private lemma fvUpwind_jensen_pointwise [Finite I] (grid : FVGrid I)
    {w : Fin nq → ℝ} (hw : ∀ q, 0 ≤ w q) (pts : Fin nq → V)
    {B : V → V → ℝ} (hB_nn : ∀ q p, 0 ≤ B (pts q) (pts p))
    {vFlux : I → I → V → ℝ}
    (hdiv : ∀ i p, ∑ j ∈ grid.nbrs i, grid.faceLen i j * vFlux i j (pts p) = 0)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) {f : I → V → ℝ} (hf_nn : ∀ i q, 0 ≤ f i (pts q))
    (hcfl : ∀ i p, Δt * ((grid.A i)⁻¹ *
      ∑ j ∈ grid.nbrs i, grid.faceLen i j * max (vFlux i j (pts p)) 0 +
      ∑ q, w q * B (pts q) (pts p)) ≤ 1)
    (i : I) (p : Fin nq) :
    mbEntropy (fvUpwindDensityStep grid w pts B vFlux Δt f i (pts p)) ≤
      mbEntropy (f i (pts p)) +
        Δt * (grid.A i)⁻¹ *
          ((∑ j ∈ grid.nbrs i,
              grid.faceLen i j * max (-vFlux i j (pts p)) 0 * mbEntropy (f j (pts p))) -
            (∑ j ∈ grid.nbrs i,
              grid.faceLen i j * max (vFlux i j (pts p)) 0 * mbEntropy (f i (pts p)))) +
        Δt * ∑ q, w q * B (pts q) (pts p) *
          (mbEntropy (f i (pts q)) - mbEntropy (f i (pts p))) := by
  classical
  have : Fintype I := Fintype.ofFinite I
  let cSelf : ℝ := 1 - Δt * ((grid.A i)⁻¹ *
    ∑ j ∈ grid.nbrs i, grid.faceLen i j * max (vFlux i j (pts p)) 0 +
    ∑ q, w q * B (pts q) (pts p))
  let α : Option (I ⊕ Fin nq) → ℝ := fun x ↦ match x with
    | none => cSelf
    | some (Sum.inl j) =>
        if j ∈ grid.nbrs i then
          Δt * (grid.A i)⁻¹ * grid.faceLen i j * max (-vFlux i j (pts p)) 0
        else 0
    | some (Sum.inr q) => Δt * w q * B (pts q) (pts p)
  let z : Option (I ⊕ Fin nq) → ℝ := fun x ↦ match x with
    | none => f i (pts p)
    | some (Sum.inl j) => f j (pts p)
    | some (Sum.inr q) => f i (pts q)
  have hα_nn : ∀ x ∈ (Finset.univ : Finset (Option (I ⊕ Fin nq))), 0 ≤ α x := by
    intro x _
    rcases x with _ | (j | q)
    · exact sub_nonneg.2 (hcfl i p)
    · dsimp only [α]
      split_ifs
      · exact mul_nonneg (mul_nonneg (mul_nonneg hΔt (inv_nonneg.2 (grid.area_pos i).le))
          (grid.faceLen_nonneg i j)) (le_max_right _ _)
      · exact le_rfl
    · exact mul_nonneg (mul_nonneg hΔt (hw q)) (hB_nn q p)
  have hnbr_eq : ∀ φ : I → ℝ,
      ∑ j : I, (if j ∈ grid.nbrs i then
          Δt * (grid.A i)⁻¹ * grid.faceLen i j * max (-vFlux i j (pts p)) 0 else 0) * φ j =
        Δt * (grid.A i)⁻¹ *
          ∑ j ∈ grid.nbrs i, grid.faceLen i j * max (-vFlux i j (pts p)) 0 * φ j := by
    intro φ
    have hite : ∀ j : I, (if j ∈ grid.nbrs i then
        Δt * (grid.A i)⁻¹ * grid.faceLen i j * max (-vFlux i j (pts p)) 0 else 0) * φ j =
        if j ∈ grid.nbrs i then
          Δt * (grid.A i)⁻¹ * (grid.faceLen i j * max (-vFlux i j (pts p)) 0 * φ j) else 0 :=
      fun j ↦ by split_ifs <;> ring
    simp_rw [hite, ← Finset.sum_filter]
    have hf_eq : Finset.univ.filter (fun j ↦ j ∈ grid.nbrs i) = grid.nbrs i := by
      ext j; simp
    rw [hf_eq, ← Finset.mul_sum]
  have hsum_α : ∑ x : Option (I ⊕ Fin nq), α x = 1 := by
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    have hnbr := by simpa only [mul_one] using hnbr_eq (fun _ ↦ 1)
    have hcoll : ∑ q : Fin nq, Δt * w q * B (pts q) (pts p) =
        Δt * ∑ q, w q * B (pts q) (pts p) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    have hbal : ∑ j ∈ grid.nbrs i, grid.faceLen i j * max (-vFlux i j (pts p)) 0 =
        ∑ j ∈ grid.nbrs i, grid.faceLen i j * max (vFlux i j (pts p)) 0 := by
      have hsub : (∑ j ∈ grid.nbrs i, grid.faceLen i j * max (-vFlux i j (pts p)) 0) -
          (∑ j ∈ grid.nbrs i, grid.faceLen i j * max (vFlux i j (pts p)) 0) =
          -(∑ j ∈ grid.nbrs i, grid.faceLen i j * vFlux i j (pts p)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rcases le_total 0 (vFlux i j (pts p)) with h | h
        · rw [max_eq_right (neg_nonpos.2 h), max_eq_left h]; ring
        · rw [max_eq_left (neg_nonneg.2 h), max_eq_right h]; ring
      rw [hdiv i p, neg_zero] at hsub
      linarith
    dsimp only [α, cSelf] at hnbr hcoll ⊢
    rw [hnbr, hcoll, hbal]
    ring
  have hz_mem : ∀ x ∈ (Finset.univ : Finset (Option (I ⊕ Fin nq))), z x ∈ Set.Ici (0 : ℝ) := by
    intro x _
    rcases x with _ | (j | q) <;> exact hf_nn _ _
  have hcombo_val : ∑ x : Option (I ⊕ Fin nq), α x • z x =
      fvUpwindDensityStep grid w pts B vFlux Δt f i (pts p) := by
    rw [fvUpwindDensityStep_eq_combo, Fintype.sum_option, Fintype.sum_sum_type]
    simp only [smul_eq_mul, α, z]
    rw [hnbr_eq (fun j ↦ f j (pts p))]
    have hcoll : ∑ q : Fin nq, Δt * w q * B (pts q) (pts p) * f i (pts q) =
        Δt * ∑ q, w q * B (pts q) (pts p) * f i (pts q) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hcoll]
    ring
  have hcombo_ent : ∑ x : Option (I ⊕ Fin nq), α x • mbEntropy (z x) =
      mbEntropy (f i (pts p)) +
        Δt * (grid.A i)⁻¹ *
          ((∑ j ∈ grid.nbrs i,
              grid.faceLen i j * max (-vFlux i j (pts p)) 0 * mbEntropy (f j (pts p))) -
            (∑ j ∈ grid.nbrs i,
              grid.faceLen i j * max (vFlux i j (pts p)) 0 * mbEntropy (f i (pts p)))) +
        Δt * ∑ q, w q * B (pts q) (pts p) *
          (mbEntropy (f i (pts q)) - mbEntropy (f i (pts p))) := by
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    simp only [smul_eq_mul, α, z]
    rw [hnbr_eq (fun j ↦ mbEntropy (f j (pts p)))]
    have h1 : (∑ q : Fin nq, Δt * w q * B (pts q) (pts p) * mbEntropy (f i (pts q))) -
        (Δt * ∑ q, w q * B (pts q) (pts p)) * mbEntropy (f i (pts p)) =
        Δt * ∑ q, w q * B (pts q) (pts p) *
          (mbEntropy (f i (pts q)) - mbEntropy (f i (pts p))) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    have h2 : (∑ j ∈ grid.nbrs i,
        grid.faceLen i j * max (vFlux i j (pts p)) 0 * mbEntropy (f i (pts p))) =
        (∑ j ∈ grid.nbrs i, grid.faceLen i j * max (vFlux i j (pts p)) 0) *
          mbEntropy (f i (pts p)) := by
      rw [Finset.sum_mul]
    dsimp only [cSelf]
    rw [h2, ← h1]
    ring
  have hj := convexOn_mbEntropy_Ici.map_sum_le hα_nn hsum_α hz_mem
  rwa [hcombo_val, hcombo_ent] at hj

private lemma fvUpwind_adv_sum_eq_zero [Fintype I] (grid : FVGrid I) (pts : Fin nq → V)
    {vFlux : I → I → V → ℝ} (hv_anti : ∀ i j v, vFlux j i v = -vFlux i j v)
    (f : I → V → ℝ) (p : Fin nq) :
    ∑ i : I, ((∑ j ∈ grid.nbrs i,
        grid.faceLen i j * max (-vFlux i j (pts p)) 0 * mbEntropy (f j (pts p))) -
      (∑ j ∈ grid.nbrs i,
        grid.faceLen i j * max (vFlux i j (pts p)) 0 * mbEntropy (f i (pts p)))) = 0 := by
  classical
  rw [Finset.sum_sub_distrib]
  suffices h : ∑ i : I, ∑ j ∈ grid.nbrs i,
      grid.faceLen i j * max (-vFlux i j (pts p)) 0 * mbEntropy (f j (pts p)) =
      ∑ i : I, ∑ j ∈ grid.nbrs i,
      grid.faceLen i j * max (vFlux i j (pts p)) 0 * mbEntropy (f i (pts p)) by linarith
  let U : I → I → ℝ := fun i j ↦
    if j ∈ grid.nbrs i then
      grid.faceLen i j * max (-vFlux i j (pts p)) 0 * mbEntropy (f j (pts p)) else 0
  have hL : (∑ i : I, ∑ j ∈ grid.nbrs i,
      grid.faceLen i j * max (-vFlux i j (pts p)) 0 * mbEntropy (f j (pts p))) =
      ∑ i : I, ∑ j : I, U i j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext j; simp) fun j _ ↦ rfl
  have hR : (∑ i : I, ∑ j ∈ grid.nbrs i,
      grid.faceLen i j * max (vFlux i j (pts p)) 0 * mbEntropy (f i (pts p))) =
      ∑ j : I, ∑ i : I, U i j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext i; simp [grid.nbrs_symm]) fun i _ ↦ ?_
    rw [grid.faceLen_symm j i, hv_anti i j (pts p)]
  rw [hL, hR, Finset.sum_comm]

private lemma fvUpwind_coll_sum_eq_zero (w : Fin nq → ℝ) (pts : Fin nq → V)
    {B : V → V → ℝ} (hB_sym : ∀ p q, B (pts p) (pts q) = B (pts q) (pts p))
    (g : V → ℝ) :
    ∑ p : Fin nq, ∑ q : Fin nq, w p * w q * B (pts q) (pts p) *
      (mbEntropy (g (pts q)) - mbEntropy (g (pts p))) = 0 := by
  set R : ℝ := ∑ p : Fin nq, ∑ q : Fin nq,
    w p * w q * B (pts q) (pts p) * (mbEntropy (g (pts q)) - mbEntropy (g (pts p)))
  have hswap : R = -R := by
    calc R = ∑ q : Fin nq, ∑ p : Fin nq, w p * w q * B (pts q) (pts p) *
          (mbEntropy (g (pts q)) - mbEntropy (g (pts p))) := Finset.sum_comm
      _ = ∑ q : Fin nq, ∑ p : Fin nq, -(w q * w p * B (pts p) (pts q) *
          (mbEntropy (g (pts p)) - mbEntropy (g (pts q)))) := by
          refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
          rw [hB_sym q p]; ring
      _ = -R := by simp only [Finset.sum_neg_distrib, R]
  linarith

/-- **Periodic upwind discrete kinetic entropy dissipation**: for an antisymmetric,
cell-divergence-free velocity flux on a finite `FVGrid`, symmetric nonnegative collision kernel `B`,
nonnegative quadrature weights, nonnegative densities, and CFL `≤ 1`, the total discrete
Maxwell–Boltzmann entropy `fvTotalEntropy` is non-increasing by Jensen convexity. -/
theorem fvUpwindStep_entropy_dissipation [Fintype I] (grid : FVGrid I)
    {w : Fin nq → ℝ} (hw : ∀ q, 0 ≤ w q) (pts : Fin nq → V)
    {B : V → V → ℝ} (hB_sym : ∀ p q, B (pts p) (pts q) = B (pts q) (pts p))
    (hB_nn : ∀ q p, 0 ≤ B (pts q) (pts p))
    {vFlux : I → I → V → ℝ} (hv_anti : ∀ i j v, vFlux j i v = -vFlux i j v)
    (hdiv : ∀ i p, ∑ j ∈ grid.nbrs i, grid.faceLen i j * vFlux i j (pts p) = 0)
    {Δt : ℝ} (hΔt : 0 ≤ Δt)
    {f : I → V → ℝ} (hf_nn : ∀ i q, 0 ≤ f i (pts q))
    (hcfl : ∀ i p, Δt * ((grid.A i)⁻¹ *
      ∑ j ∈ grid.nbrs i, grid.faceLen i j * max (vFlux i j (pts p)) 0 +
      ∑ q, w q * B (pts q) (pts p)) ≤ 1) :
    fvTotalEntropy grid w pts (fvUpwindDensityStep grid w pts B vFlux Δt f) ≤
      fvTotalEntropy grid w pts f := by
  have hle : ∑ i, ∑ p, grid.A i * w p *
      mbEntropy (fvUpwindDensityStep grid w pts B vFlux Δt f i (pts p)) ≤
      ∑ i, ∑ p, grid.A i * w p * (mbEntropy (f i (pts p)) +
        Δt * (grid.A i)⁻¹ * ((∑ j ∈ grid.nbrs i,
            grid.faceLen i j * max (-vFlux i j (pts p)) 0 * mbEntropy (f j (pts p))) -
          (∑ j ∈ grid.nbrs i,
            grid.faceLen i j * max (vFlux i j (pts p)) 0 * mbEntropy (f i (pts p)))) +
        Δt * ∑ q, w q * B (pts q) (pts p) *
          (mbEntropy (f i (pts q)) - mbEntropy (f i (pts p)))) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun p _ ↦
      mul_le_mul_of_nonneg_left
        (fvUpwind_jensen_pointwise grid hw pts hB_nn hdiv hΔt hf_nn hcfl i p)
        (mul_nonneg (grid.area_pos i).le (hw p))
  have hL : fvTotalEntropy grid w pts (fvUpwindDensityStep grid w pts B vFlux Δt f) =
      ∑ i, ∑ p, grid.A i * w p *
        mbEntropy (fvUpwindDensityStep grid w pts B vFlux Δt f i (pts p)) := by
    simp only [fvTotalEntropy_apply, quadAvg_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
  have hR_base : fvTotalEntropy grid w pts f =
      ∑ i, ∑ p, grid.A i * w p * mbEntropy (f i (pts p)) := by
    simp only [fvTotalEntropy_apply, quadAvg_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
  have hR_adv : ∑ i : I, ∑ p : Fin nq, grid.A i * w p * (Δt * (grid.A i)⁻¹ *
      ((∑ j ∈ grid.nbrs i,
          grid.faceLen i j * max (-vFlux i j (pts p)) 0 * mbEntropy (f j (pts p))) -
        (∑ j ∈ grid.nbrs i,
          grid.faceLen i j * max (vFlux i j (pts p)) 0 * mbEntropy (f i (pts p))))) = 0 := by
    have hpt : ∀ i p (X : ℝ), grid.A i * w p * (Δt * (grid.A i)⁻¹ * X) =
        Δt * (w p * X) := fun i p X ↦ by
      have hA : grid.A i ≠ 0 := (grid.area_pos i).ne'
      calc grid.A i * w p * (Δt * (grid.A i)⁻¹ * X)
          = Δt * (w p * ((grid.A i * (grid.A i)⁻¹) * X)) := by ring
        _ = Δt * (w p * X) := by rw [mul_inv_cancel₀ hA, one_mul]
    simp_rw [hpt, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, fvUpwind_adv_sum_eq_zero grid pts hv_anti f, mul_zero,
      Finset.sum_const_zero, mul_zero]
  have hR_coll : ∑ i : I, ∑ p : Fin nq, grid.A i * w p * (Δt * ∑ q : Fin nq,
      w q * B (pts q) (pts p) * (mbEntropy (f i (pts q)) - mbEntropy (f i (pts p)))) = 0 := by
    have hpt : ∀ i p, grid.A i * w p * (Δt * ∑ q : Fin nq,
        w q * B (pts q) (pts p) * (mbEntropy (f i (pts q)) - mbEntropy (f i (pts p)))) =
        Δt * (grid.A i * ∑ q : Fin nq,
          w p * w q * B (pts q) (pts p) *
            (mbEntropy (f i (pts q)) - mbEntropy (f i (pts p)))) := by
      intro i p
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ by ring
    simp_rw [hpt, ← Finset.mul_sum, fvUpwind_coll_sum_eq_zero w pts hB_sym (f _), mul_zero,
      Finset.sum_const_zero, mul_zero]
  have hR_split : ∑ i : I, ∑ p : Fin nq, grid.A i * w p * (mbEntropy (f i (pts p)) +
      Δt * (grid.A i)⁻¹ * ((∑ j ∈ grid.nbrs i,
          grid.faceLen i j * max (-vFlux i j (pts p)) 0 * mbEntropy (f j (pts p))) -
        (∑ j ∈ grid.nbrs i,
          grid.faceLen i j * max (vFlux i j (pts p)) 0 * mbEntropy (f i (pts p)))) +
      Δt * ∑ q, w q * B (pts q) (pts p) *
        (mbEntropy (f i (pts q)) - mbEntropy (f i (pts p)))) =
      fvTotalEntropy grid w pts f := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hR_base, hR_adv, hR_coll, add_zero, add_zero]
  linarith [hle]

/-- Kusch–Frank realizability projection resetting cell moments to the quadrature moments of the
reconstructed kinetic density `fRec`. -/
def kuschFrankProj (w : Fin nq → ℝ) (pts : Fin nq → V) (m : V → MomentSpace N)
    (fRec : I → V → ℝ) (i : I) : MomentSpace N :=
  quadMomentVec w pts m (fRec i)

@[simp, grind =]
theorem kuschFrankProj_apply (w : Fin nq → ℝ) (pts : Fin nq → V) (m : V → MomentSpace N)
    (fRec : I → V → ℝ) (i : I) :
    kuschFrankProj w pts m fRec i = quadMomentVec w pts m (fRec i) := rfl

end FiniteVolumeScheme

/-! ### 4. Periodic 1D/2D Meshes and Kusch–Frank Conservation Tradeoff -/

section BenchmarkMeshes

/-- Periodic 1D finite-volume grid on `[0, L]` with `n` uniform control volumes of length `L / n`.
-/
def periodic1DGrid (n : ℕ) [NeZero n] (L : ℝ) (hL : 0 < L) : FVGrid (Fin n) where
  A _ := L / n
  nbrs i := {i - 1, i + 1}
  faceLen _ _ := 1
  area_pos _ := div_pos hL (Nat.cast_pos.2 (NeZero.pos n))
  nbrs_symm i j := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl)
    · right; exact (sub_add_cancel _ _).symm
    · left; exact (add_sub_cancel_right _ _).symm
    · right; exact (sub_add_cancel _ _).symm
    · left; exact (add_sub_cancel_right _ _).symm
  faceLen_symm _ _ := rfl
  faceLen_nonneg _ _ := zero_le_one

@[simp, grind =]
theorem periodic1DGrid_area (n : ℕ) [NeZero n] (L : ℝ) (hL : 0 < L) (i : Fin n) :
    (periodic1DGrid n L hL).A i = L / n := rfl

@[simp, grind =]
theorem periodic1DGrid_nbrs (n : ℕ) [NeZero n] (L : ℝ) (hL : 0 < L) (i : Fin n) :
    (periodic1DGrid n L hL).nbrs i = {i - 1, i + 1} := rfl

@[simp, grind =]
theorem periodic1DGrid_faceLen (n : ℕ) [NeZero n] (L : ℝ) (hL : 0 < L) (i j : Fin n) :
    (periodic1DGrid n L hL).faceLen i j = 1 := rfl

/-- Canonical 1D periodic interface velocity flux $v_{i,j}$ (outward normal $\pm 1$). -/
def periodic1DVFlux (n : ℕ) [NeZero n] (i j : Fin n) (v : ℝ) : ℝ :=
  if j = i + 1 then v else if j = i - 1 then -v else 0

private lemma fin_succ_ne_pred {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) : i + 1 ≠ i - 1 := by
  intro h
  have h2 : (1 : Fin n) + 1 = 0 := by
    calc (1 : Fin n) + 1 = ((i + 1) - i) + (i - (i - 1)) := by abel
      _ = (i + 1) - (i - 1) := by abel
      _ = 0 := by rw [h, sub_self]
  have hmod : (((1 : Fin n) + 1 : Fin n) : ℕ) = ((0 : Fin n) : ℕ) := congrArg Fin.val h2
  have hv1 : ((1 : Fin n) : ℕ) = 1 % n := rfl
  rw [Fin.val_add, hv1, Nat.mod_eq_of_lt (by omega : 1 < n),
    Nat.mod_eq_of_lt (by omega : 2 < n), Fin.val_zero] at hmod
  omega

private lemma fin_add_one_ne_self {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) : i + 1 ≠ i := by
  intro h
  have h1 : (1 : Fin n) = 0 := by
    calc (1 : Fin n) = (i + 1) - i := by abel
      _ = 0 := by rw [h, sub_self]
  have hmod : ((1 : Fin n) : ℕ) = ((0 : Fin n) : ℕ) := congrArg Fin.val h1
  simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at hmod

private lemma fin_sub_one_ne_self {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) : i - 1 ≠ i :=
  fun h ↦ fin_add_one_ne_self hn (i - 1) (by rw [sub_add_cancel, h])

/-- Rightward interface velocity flux on `periodic1DGrid n` equals `v`. -/
@[simp]
theorem periodic1DVFlux_succ {n : ℕ} [NeZero n] (i : Fin n) (v : ℝ) :
    periodic1DVFlux n i (i + 1) v = v := by
  simp [periodic1DVFlux]

/-- Leftward interface velocity flux on `periodic1DGrid n` (`3 ≤ n`) equals `-v`. -/
@[simp]
theorem periodic1DVFlux_pred {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) (v : ℝ) :
    periodic1DVFlux n i (i - 1) v = -v := by
  have hne : i - 1 ≠ i + 1 := (fin_succ_ne_pred hn i).symm
  dsimp only [periodic1DVFlux]
  split_ifs with h1 h2
  · exact absurd h1 hne
  · rfl
  · exact absurd rfl h2

/-- Skew-symmetry of `periodic1DVFlux n` across neighboring cells (`3 ≤ n`). -/
theorem periodic1DVFlux_antisymm {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i j : Fin n) (v : ℝ) :
    periodic1DVFlux n j i v = -periodic1DVFlux n i j v := by
  by_cases h1 : j = i + 1
  · subst h1
    have heq : i = (i + 1) - 1 := by abel
    nth_rw 2 [heq]
    rw [periodic1DVFlux_pred hn, periodic1DVFlux_succ]
  · by_cases h2 : j = i - 1
    · subst h2
      have heq : i = (i - 1) + 1 := by abel
      nth_rw 2 [heq]
      rw [periodic1DVFlux_succ, periodic1DVFlux_pred hn, neg_neg]
    · have h3 : i ≠ j + 1 := fun h ↦ h2 (by rw [h]; abel)
      have h4 : i ≠ j - 1 := fun h ↦ h1 (by rw [h]; abel)
      simp [periodic1DVFlux, h1, h2, h3, h4]

/-- Net outward velocity flux divergence vanishes on every 1D periodic cell (`3 ≤ n`). -/
theorem periodic1DVFlux_div_eq_zero {n : ℕ} [NeZero n] (hn : 3 ≤ n) (L : ℝ) (hL : 0 < L)
    (i : Fin n) (v : ℝ) :
    ∑ j ∈ (periodic1DGrid n L hL).nbrs i,
      (periodic1DGrid n L hL).faceLen i j * periodic1DVFlux n i j v = 0 := by
  have hne : i - 1 ≠ i + 1 := (fin_succ_ne_pred hn i).symm
  rw [periodic1DGrid_nbrs, Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
  simp only [periodic1DGrid_faceLen, periodic1DVFlux_pred hn i v, periodic1DVFlux_succ i v,
    one_mul]
  ring

/-- Instantiated 1D $M_1/M_2$ periodic spatial mesh on `[0, 1]` with `100` cells. -/
def periodic1DGrid100 : FVGrid (Fin 100) :=
  periodic1DGrid 100 1 zero_lt_one

/-- **Kusch–Frank projection vs conservation tradeoff**:
on the 2-cell periodic 1D grid `periodic1DGrid 2 1` with 2-point quadrature `pts = ![-1, 1]`,
`w = ![1, 1]`, basis `monomialBasis 1`, strict CFL `< 1` (`Δt = 1/4`), realizable initial moments
`u ≡ (1, 0)`, and a strictly positive surrogate density `fRec` having residual error:
1. Kusch–Frank projection `kuschFrankProj` restores exact moment-density realization in
   `quadRealizableSet w pts m`,
2. Kusch–Frank projection breaks total mass conservation (`fvTotalMoment`),
3. `fvEulerStep` preserves total mass (`fvTotalMoment`), and
4. `fvEulerStep` leaves `quadNonnegRealizableSet w pts m` (hence `quadRealizableSet w pts m`) due
   to the moment-reconstruction residual even under strict CFL `< 1`. -/
theorem kuschFrank_projection_breaks_conservation :
    let grid := periodic1DGrid 2 1 zero_lt_one
    let w : Fin 2 → ℝ := ![1, 1]
    let pts : Fin 2 → ℝ := ![-1, 1]
    let m : ℝ → MomentSpace 1 := monomialBasis 1
    let B : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let vFlux : Fin 2 → Fin 2 → ℝ → ℝ :=
      fun i j v ↦ if i = 0 ∧ j = 1 then v else if i = 1 ∧ j = 0 then -v else 0
    let Δt : ℝ := 1 / 4
    let u : Fin 2 → MomentSpace 1 := fun _ ↦ WithLp.toLp 2 ![1, 0]
    let fRec : Fin 2 → ℝ → ℝ := fun i _ ↦ if i = 0 then 4 else 1 / 2
    (∀ i, u i ∈ quadRealizableSet w pts m) ∧
    (∀ i q, 0 < fRec i (pts q)) ∧
    (∀ i p, Δt * ((grid.A i)⁻¹ *
        ∑ j ∈ grid.nbrs i, grid.faceLen i j * max (vFlux i j (pts p)) 0 +
        ∑ q, w q * B (pts q) (pts p)) < 1) ∧
    (∀ i, kuschFrankProj w pts m fRec i ∈ quadRealizableSet w pts m) ∧
    ((fvTotalMoment grid (kuschFrankProj w pts m fRec)).ofLp 0 ≠
      (fvTotalMoment grid u).ofLp 0) ∧
    ((fvTotalMoment grid (fvEulerStep grid w pts m B (upwindFlux vFlux fRec) fRec u Δt)).ofLp 0 =
      (fvTotalMoment grid u).ofLp 0) ∧
    fvEulerStep grid w pts m B (upwindFlux vFlux fRec) fRec u Δt 0 ∉
      quadNonnegRealizableSet w pts m := by
  intro grid w pts m B vFlux Δt u fRec
  have hnbr0 : grid.nbrs 0 = {1} := by ext j; fin_cases j <;> simp [grid]
  have hnbr1 : grid.nbrs 1 = {0} := by ext j; fin_cases j <;> simp [grid]
  have hu_real : ∀ i, u i ∈ quadRealizableSet w pts m := fun i ↦ by
    refine ⟨fun _ ↦ 1 / 2, fun _ ↦ by norm_num, ?_⟩
    ext k
    fin_cases k
    · simp [w, pts, m, u, Fin.sum_univ_two]; norm_num
    · simp [w, pts, m, u, Fin.sum_univ_two]
  have hf_pos : ∀ i q, 0 < fRec i (pts q) := fun i q ↦ by
    dsimp only [fRec]; split_ifs <;> norm_num
  have hv_anti : ∀ i j v, vFlux j i v = -vFlux i j v := fun i j v ↦ by
    fin_cases i <;> fin_cases j <;> simp [vFlux]
  have hflux_anti : ∀ i j v, upwindFlux vFlux fRec i j v + upwindFlux vFlux fRec j i v = 0 :=
    fun i j v ↦ upwindFlux_antisymm hv_anti fRec i j v
  have hcfl : ∀ i p, Δt * ((grid.A i)⁻¹ *
      ∑ j ∈ grid.nbrs i, grid.faceLen i j * max (vFlux i j (pts p)) 0 +
      ∑ q, w q * B (pts q) (pts p)) < 1 := by
    intro i p
    fin_cases i
    · change Δt * ((grid.A 0)⁻¹ *
          ∑ j ∈ grid.nbrs 0, grid.faceLen 0 j * max (vFlux 0 j (pts p)) 0 +
          ∑ q, w q * B (pts q) (pts p)) < 1
      rw [hnbr0, Finset.sum_singleton]
      fin_cases p <;> simp [grid, Δt, w, pts, B, vFlux]; norm_num
    · change Δt * ((grid.A 1)⁻¹ *
          ∑ j ∈ grid.nbrs 1, grid.faceLen 1 j * max (vFlux 1 j (pts p)) 0 +
          ∑ q, w q * B (pts q) (pts p)) < 1
      rw [hnbr1, Finset.sum_singleton]
      fin_cases p <;> simp [grid, Δt, w, pts, B, vFlux]; norm_num
  have hproj_real : ∀ i, kuschFrankProj w pts m fRec i ∈ quadRealizableSet w pts m := fun i ↦
    ⟨fRec i, hf_pos i, rfl⟩
  have hproj_mass : (fvTotalMoment grid (kuschFrankProj w pts m fRec)).ofLp 0 ≠
      (fvTotalMoment grid u).ofLp 0 := by
    have hL : (fvTotalMoment grid (kuschFrankProj w pts m fRec)).ofLp 0 = 9 / 2 := by
      simp [fvTotalMoment_apply, kuschFrankProj_apply, grid, w, pts, m, fRec, Fin.sum_univ_two]
      norm_num
    have hR : (fvTotalMoment grid u).ofLp 0 = 1 := by
      simp [fvTotalMoment_apply, grid, u]
    rw [hL, hR]
    norm_num
  have heuler_mass :
      (fvTotalMoment grid (fvEulerStep grid w pts m B (upwindFlux vFlux fRec) fRec u Δt)).ofLp 0 =
        (fvTotalMoment grid u).ofLp 0 :=
    fvEulerStep_mass_conservation grid w pts (fun v ↦ rfl) (fun _ _ ↦ rfl)
      (upwindFlux vFlux fRec) hflux_anti fRec u Δt
  have heuler_not_real :
      fvEulerStep grid w pts m B (upwindFlux vFlux fRec) fRec u Δt 0 ∉
        quadNonnegRealizableSet w pts m := by
    have h0_val : (fvEulerStep grid w pts m B (upwindFlux vFlux fRec) fRec u Δt 0).ofLp 0 =
        -(3 / 4 : ℝ) := by
      rw [fvEulerStep_apply, fvCollisionTerm_apply, fvFluxTerm_apply, hnbr0, Finset.sum_singleton]
      simp [grid, Δt, u, w, pts, m, B, upwindFlux_apply, vFlux, fRec, Fin.sum_univ_two]
      norm_num
    rintro ⟨g, hg_nn, hg_eq⟩
    have h0_nn : 0 ≤ (quadMomentVec w pts m g).ofLp 0 := by
      rw [quadMomentVec_ofLp_eq]
      exact quadAvg_nonneg (fun q ↦ by fin_cases q <;> simp [w]) pts fun q ↦ by
        simp [m, hg_nn q]
    rw [hg_eq, h0_val] at h0_nn
    norm_num at h0_nn
  exact ⟨hu_real, hf_pos, hcfl, hproj_real, hproj_mass, heuler_mass, heuler_not_real⟩

/-- **Source erratum counterexample (`main.tex` line 771)**:
on the 4-cell periodic 1D mesh `periodic1DGrid 4 1` ($A_i = 1/4$) with `periodic1DVFlux 4`,
2-point quadrature `pts = ![-1/4, 1/4]`, `w = ![1, 1]`, basis `monomialBasis 1`, symmetric positive
kernel `B ≡ 2`, step size `Δt = 1/6`, and spatially homogeneous positive density
`f_i(v) = 1/2 + (7/4) v > 0` with exact moments `u_i = quadMomentVec w pts m (f_i)`:
1. the strict kinetic upwind CFL condition `< 1` (`5/6 < 1`) holds everywhere,
2. the repaired `fvEulerStep` stays in `quadRealizableSet w pts m` and matches the moment of
   `fvUpwindDensityStep`, whereas
3. the literal $A_i^{-1}$-scaled `fvCollisionTermLiteral` disagrees with `fvCollisionTerm` and its
   update `fvEulerStepLiteral` leaves `quadNonnegRealizableSet w pts m` (hence
   `quadRealizableSet`). -/
theorem fvEulerStepLiteral_not_realizable_under_cfl :
    let grid := periodic1DGrid 4 1 zero_lt_one
    let vFlux := periodic1DVFlux 4
    let w : Fin 2 → ℝ := ![1, 1]
    let pts : Fin 2 → ℝ := ![-1 / 4, 1 / 4]
    let m : ℝ → MomentSpace 1 := monomialBasis 1
    let B : ℝ → ℝ → ℝ := fun _ _ ↦ 2
    let Δt : ℝ := 1 / 6
    let f : Fin 4 → ℝ → ℝ := fun _ v ↦ 1 / 2 + (7 / 4) * v
    let u : Fin 4 → MomentSpace 1 := fun k ↦ quadMomentVec w pts m (f k)
    (∀ i q, 0 < f i (pts q)) ∧
    (∀ i p, Δt * ((grid.A i)⁻¹ *
        ∑ j ∈ grid.nbrs i, grid.faceLen i j * max (vFlux i j (pts p)) 0 +
        ∑ q, w q * B (pts q) (pts p)) < 1) ∧
    fvEulerStep grid w pts m B (upwindFlux vFlux f) f u Δt 0 ∈ quadRealizableSet w pts m ∧
    fvCollisionTermLiteral grid w pts m B f 0 ≠ fvCollisionTerm w pts m B f 0 ∧
    fvEulerStepLiteral grid w pts m B (upwindFlux vFlux f) f u Δt 0 ≠
      quadMomentVec w pts m (fvUpwindDensityStep grid w pts B vFlux Δt f 0) ∧
    fvEulerStepLiteral grid w pts m B (upwindFlux vFlux f) f u Δt 0 ∉
      quadNonnegRealizableSet w pts m := by
  intro grid vFlux w pts m B Δt f u
  have hw_nn : ∀ q, 0 ≤ w q := fun q ↦ by fin_cases q <;> simp [w]
  have hB_nn : ∀ q p, 0 ≤ B (pts q) (pts p) := fun _ _ ↦ by simp [B]
  have hf_pos : ∀ i q, 0 < f i (pts q) := fun _ q ↦ by fin_cases q <;> simp [f, pts] <;> norm_num
  have hcfl : ∀ i p, Δt * ((grid.A i)⁻¹ *
      ∑ j ∈ grid.nbrs i, grid.faceLen i j * max (vFlux i j (pts p)) 0 +
      ∑ q, w q * B (pts q) (pts p)) < 1 := by
    intro i p
    have hne : i - 1 ≠ i + 1 := (fin_succ_ne_pred (by omega : 3 ≤ 4) i).symm
    change Δt * (((periodic1DGrid 4 1 zero_lt_one).A i)⁻¹ *
        ∑ j ∈ (periodic1DGrid 4 1 zero_lt_one).nbrs i,
          (periodic1DGrid 4 1 zero_lt_one).faceLen i j *
            max (periodic1DVFlux 4 i j (pts p)) 0 +
        ∑ q, w q * B (pts q) (pts p)) < 1
    rw [periodic1DGrid_nbrs, Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
    simp only [periodic1DGrid_faceLen, periodic1DGrid_area,
      periodic1DVFlux_pred (by omega : 3 ≤ 4) i (pts p), periodic1DVFlux_succ i (pts p), one_mul]
    fin_cases p <;> simp [Δt, w, pts, B, Fin.sum_univ_two] <;> norm_num
  have hreal : fvEulerStep grid w pts m B (upwindFlux vFlux f) f u Δt 0 ∈
      quadRealizableSet w pts m :=
    fvUpwindMoment_realizable_of_cfl grid hw_nn pts m hB_nn vFlux (by norm_num) hf_pos hcfl 0
  have hflux0 : fvFluxTerm grid w pts m (upwindFlux vFlux f) 0 = 0 := by
    ext k
    rw [fvFluxTerm_apply, show grid.nbrs 0 = {(3 : Fin 4), (1 : Fin 4)} from rfl,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    fin_cases k <;>
      simp [grid, vFlux, periodic1DVFlux, upwindFlux_apply, w, pts, m, f, Fin.sum_univ_two,
        show (3 : Fin 4) = -1 by decide, show (-1 : Fin 4) ≠ 1 by decide]
  have hu1 : (u 0).ofLp 1 = 7 / 32 := by simp [u, w, pts, m, f, Fin.sum_univ_two]; norm_num
  have hcoll_val : (fvCollisionTerm w pts m B f 0).ofLp 1 = -(7 / 8 : ℝ) := by
    simp [fvCollisionTerm_apply, quadLinearBoltzmannOp_apply, w, pts, m, B, f, Fin.sum_univ_two]
    norm_num
  have hcoll_lit_val : (fvCollisionTermLiteral grid w pts m B f 0).ofLp 1 = -(7 / 2 : ℝ) := by
    rw [fvCollisionTermLiteral_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hcoll_val,
      show grid.A 0 = 1 / 4 from rfl]; norm_num
  have hcoll_ne : fvCollisionTermLiteral grid w pts m B f 0 ≠ fvCollisionTerm w pts m B f 0 :=
    fun heq ↦ by have h1 := congrArg (fun z : MomentSpace 1 ↦ z.ofLp 1) heq; linarith
  have hlit0 : (fvEulerStepLiteral grid w pts m B (upwindFlux vFlux f) f u Δt 0).ofLp 0 = 1 := by
    rw [fvEulerStepLiteral_apply, hflux0, sub_zero, WithLp.ofLp_add, Pi.add_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, fvCollisionTermLiteral_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    simp [u, fvCollisionTerm_apply, quadLinearBoltzmannOp_apply, w, pts, m, B, f, Fin.sum_univ_two]
    norm_num
  have hlit1 : (fvEulerStepLiteral grid w pts m B (upwindFlux vFlux f) f u Δt 0).ofLp 1 =
      -(35 / 96 : ℝ) := by
    rw [fvEulerStepLiteral_apply, hflux0, sub_zero, WithLp.ofLp_add, Pi.add_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hcoll_lit_val, hu1, show Δt = 1 / 6 from rfl]
    norm_num
  have hstep_ne : fvEulerStepLiteral grid w pts m B (upwindFlux vFlux f) f u Δt 0 ≠
      quadMomentVec w pts m (fvUpwindDensityStep grid w pts B vFlux Δt f 0) := by
    rw [fvUpwindDensityStep_momentVec_eq_fvEulerStep]
    intro heq
    have h1 := congrArg (fun z : MomentSpace 1 ↦ z.ofLp 1) heq
    rw [hlit1, fvEulerStep_apply, hflux0, sub_zero, WithLp.ofLp_add, Pi.add_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hcoll_val] at h1
    change -(35 / 96 : ℝ) = (u 0).ofLp 1 + Δt * -(7 / 8) at h1
    rw [hu1, show Δt = 1 / 6 from rfl] at h1; norm_num at h1
  have hnot_nn : fvEulerStepLiteral grid w pts m B (upwindFlux vFlux f) f u Δt 0 ∉
      quadNonnegRealizableSet w pts m := by
    rintro ⟨g, hg_nn, hg_eq⟩
    have hm0 : g (-1 / 4) + g (1 / 4) = 1 := by
      have h := congrArg (fun z : MomentSpace 1 ↦ z.ofLp 0) hg_eq
      rw [hlit0, quadMomentVec_ofLp_eq] at h
      simpa [quadAvg_apply, w, pts, m, Fin.sum_univ_two] using h
    have hm1 : -(1 / 4 : ℝ) * g (-1 / 4) + (1 / 4 : ℝ) * g (1 / 4) = -(35 / 96 : ℝ) := by
      have h := congrArg (fun z : MomentSpace 1 ↦ z.ofLp 1) hg_eq
      rw [hlit1, quadMomentVec_ofLp_eq] at h
      simp [quadAvg_apply, w, pts, m, Fin.sum_univ_two] at h; linarith
    have hp0 : 0 ≤ g (-1 / 4) := by simpa [pts] using hg_nn 0
    have hp1 : 0 ≤ g (1 / 4) := by simpa [pts] using hg_nn 1
    linarith
  exact ⟨hf_pos, hcfl, hreal, hcoll_ne, hstep_ne, hnot_nn⟩

end BenchmarkMeshes

end Papers.arxiv_2106_09445

end
