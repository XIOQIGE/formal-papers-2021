module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Clairon, Adeline Samson, "Optimal
   control for parameter estimation in partially observed hypoelliptic stochastic differential
   equations", arXiv:2108.05775 (v1), https://arxiv.org/abs/2108.05775. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_05775.HypoellipticModel
public import Papers.arxiv_2108_05775.OptimalControlSelection

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Hypoelliptic Neuronal Benchmark Models: Lie Brackets, Connexity, Dissipativity, and Observability

This module formalizes under standard Lean axioms the three partially observed hypoelliptic
neuronal stochastic differential equation models studied in Section 5.2 of Clairon and Samson
(`arXiv:2108.05775v1`): the neuronal monotone cyclic feedback system on
`EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)`, the cubic hypoelliptic FitzHugh--Nagumo model on
`EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)`, and the synaptic-conductance model with square-root conductance
diffusions on `EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)`.

## Main declarations

- **Neuronal monotone cyclic feedback model**: `cyclicSmoothDrift`, `cyclicRoughDrift`,
  `cyclicDrift`, `cyclicDiffB`, `cyclicLinearA`, `cyclicObsMat`, `isPseudoLinearDecomp_cyclic`,
  `cyclicLieBracket_zero`, `cyclicLieBracket_one`, `cyclicLieBracket_two`,
  `det_cyclicBracketMatrix`, `cyclicLieBracket_two_ne_prose_display`,
  `iteratedBracketSpanAt_cyclic_one_ne_top`, `iteratedBracketSpanAt_cyclic_two`,
  `satisfiesWeakHormanderOnTime_cyclic`, `isHypoellipticSplitSDE_cyclic`,
  `isHormanderDiffusion_cyclic`, `hasJacobianDichotomyOn_cyclic`,
  `isUniqueMinimalConnexitySeq_cyclic_zero`, `isUniqueMinimalConnexitySeq_cyclic_one`,
  `emSmoothPartialRough_cyclic_one_eq_zero`, `emSmoothPartialRough_cyclic_two`,
  `posDef_riccatiMatE_zero_cyclic`.
- **Hypoelliptic FitzHugh--Nagumo model**: `fhnSmoothDrift`, `fhnRoughDrift`, `fhnDrift`,
  `fhnDiffB`, `fhnPseudoLinearA`, `fhnResidual`, `fhnObsMat`, `isPseudoLinearDecomp_fhn`,
  `isDissipativeDrift_fhn`, `exists_isDissipativeDrift_fhn`, `itoDiffusionOp_lyapunovQuad_fhn_le`,
  `lieBracket_fhn`, `iteratedBracketSpanAt_fhn_one`, `satisfiesWeakHormanderOnTime_fhn`,
  `isHypoellipticSplitSDE_fhn`, `isHormanderDiffusion_fhn`, `smoothPartialU_fhn`,
  `isUniqueMinimalConnexitySeq_fhn`, `emSmoothPartialRough_fhn_one`, `posDef_riccatiMatE_zero_fhn`.
- **Synaptic-conductance model**: `SynapticParams`, `synapticSmoothDrift`, `synapticRoughDrift`,
  `synapticDrift`, `synapticDiffB`, `synapticPseudoLinearA`, `synapticResidual`, `synapticObsMat`,
  `positiveConductanceSet`, `isOpen_positiveConductanceSet`, `isPseudoLinearDecomp_synaptic`,
  `smoothPartialU_synaptic_zero`, `smoothPartialU_synaptic_one`,
  `exists_smoothPartialU_synaptic_ne_zero`, `isUniqueMinimalConnexitySeq_synaptic`,
  `lieBracket_synaptic_zero_inl`, `lieBracket_synaptic_one_inl`,
  `iteratedBracketSpanAt_synaptic_one`, `satisfiesWeakHormanderAt_synaptic`,
  `isHypoellipticSplitSDE_synaptic`.

## Source correspondence

Corresponds to `Manuscript.tex` (Section 5.2, lines 665--877, and
Section 2.2, lines 264--266):
- Section 5.2.1 (lines 665--734): monotone cyclic feedback system,
  Lie brackets $L_0, L_1, L_2$, depth-$2$ weak Hörmander condition, connexity chains, and $2$-step
  initial-state observability.
- Section 5.2.2 (lines 736--816) and Section 2.2 (lines 264--266):
  hypoelliptic FitzHugh--Nagumo model, dissipativity and quadratic Lyapunov generator bound,
  depth-$1$ weak Hörmander condition, connexity, and Riccati observability along every SDRE iterate.
- Section 5.2.3 (lines 817--877): synaptic-conductance model, everywhere
  full row rank of $\partial g_\theta / \partial (G_E, G_I)$ for $V_E \neq V_I$, and step-$1$ weak
  Hörmander hypoellipticity on $\{G_E > 0, G_I > 0\}$.

## Formalization Notes

In `arXiv:2108.05775v1`, Section 5.2.1 (line 687) writes $L_2 = [f_\theta(Z), L_1]^T =
(c, 0, \nu c^2)^T$. Because $f_\theta(Z) = A_\theta Z$ is linear and $L_1 = (0, -c, \nu c)^T$ is
constant, $L_2 = -A_\theta L_1 = (c, -2\nu c, \nu^2 c)^T$ (`cyclicLieBracket_two`). At the true
simulation parameters $(\nu, c) = (0.2, 0.15)$, both the second entry ($-0.06 \neq 0$) and third
entry ($0.006 \neq 0.0045 = \nu c^2$) differ from $(c, 0, \nu c^2)^T$
(`cyclicLieBracket_two_ne_prose_display`), while $\det(L_0\, L_1\, L_2) = c^3 \neq 0$
(`det_cyclicBracketMatrix`) still spans $\mathbb{R}^3$ (`iteratedBracketSpanAt_cyclic_two`).
-/

public section

open Set Filter Topology
open scoped ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2108_05775

section PrivateHelpers

@[simp]
private lemma euclidean_proj_apply {ι : Type*} (i : ι) (x : EuclideanSpace ℝ ι) :
    (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ) x = x.ofLp i := rfl

private lemma euclidean_eq_sum_single_local {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι) : v = ∑ m : ι, v.ofLp m • EuclideanSpace.single m 1 := by
  ext k
  change (EuclideanSpace.proj k : EuclideanSpace ℝ ι →L[ℝ] ℝ) v =
    (EuclideanSpace.proj k : EuclideanSpace ℝ ι →L[ℝ] ℝ)
      (∑ m : ι, v.ofLp m • EuclideanSpace.single m 1)
  rw [map_sum]; simp

private lemma isUnit_matrix_fin_one {M : Matrix (Fin 1) (Fin 1) ℝ} (h : M 0 0 ≠ 0) : IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one]; exact isUnit_iff_ne_zero.mpr h

end PrivateHelpers

/-! ### Neuronal Monotone Cyclic Feedback System -/

section CyclicFeedbackModel

/-- Smooth drift $g_\nu(v, u, t) = (-\nu v_0 + v_1,\, -\nu v_1 + u_0)$ of the cyclic model. -/
@[expose] noncomputable def cyclicSmoothDrift (ν : ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) (_t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-ν * v.ofLp 0 + v.ofLp 1, -ν * v.ofLp 1 + u.ofLp 0]
/-- Function-level definitional formula for `cyclicSmoothDrift`. -/
lemma cyclicSmoothDrift_def (ν : ℝ) : cyclicSmoothDrift ν = fun v u _t ↦
    WithLp.toLp 2 ![-ν * v.ofLp 0 + v.ofLp 1, -ν * v.ofLp 1 + u.ofLp 0] := rfl
/-- First smooth coordinate of `cyclicSmoothDrift`. -/
@[simp, grind =] lemma cyclicSmoothDrift_apply_zero (ν : ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    (cyclicSmoothDrift ν v u t).ofLp 0 = -ν * v.ofLp 0 + v.ofLp 1 := rfl
/-- Second smooth coordinate of `cyclicSmoothDrift`. -/
@[simp, grind =] lemma cyclicSmoothDrift_apply_one (ν : ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    (cyclicSmoothDrift ν v u t).ofLp 1 = -ν * v.ofLp 1 + u.ofLp 0 := rfl

/-- Rough drift $h_\nu(v, u, t) = (-\nu u_0)$ of the monotone cyclic feedback model. -/
@[expose] noncomputable def cyclicRoughDrift (ν : ℝ) (_v : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) (_t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![-ν * u.ofLp 0]
/-- Function-level definitional formula for `cyclicRoughDrift`. -/
lemma cyclicRoughDrift_def (ν : ℝ) :
    cyclicRoughDrift ν = fun _v u _t ↦ WithLp.toLp 2 ![-ν * u.ofLp 0] := rfl
/-- Rough coordinate evaluation of `cyclicRoughDrift`. -/
@[simp, grind =] lemma cyclicRoughDrift_apply (ν : ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) (t : ℝ) (j : Fin 1) :
    (cyclicRoughDrift ν v u t).ofLp j = -ν * u.ofLp 0 := by fin_cases j; rfl

/-- Full split drift $f_\nu(z, t)$ of the monotone cyclic feedback SDE on `Fin 2 ⊕ Fin 1`. -/
@[expose] noncomputable def cyclicDrift (ν : ℝ) :
    EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) → ℝ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) :=
  splitDrift (cyclicSmoothDrift ν) (cyclicRoughDrift ν)
/-- Function-level definitional formula for `cyclicDrift`. -/
lemma cyclicDrift_def (ν : ℝ) :
    cyclicDrift ν = splitDrift (cyclicSmoothDrift ν) (cyclicRoughDrift ν) := rfl
/-- First smooth coordinate of `cyclicDrift`. -/
@[simp, grind =] lemma cyclicDrift_apply_inl_zero (ν : ℝ) (z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1))
    (t : ℝ) : (cyclicDrift ν z t).ofLp (Sum.inl 0) = -ν * z.ofLp (Sum.inl 0) + z.ofLp (Sum.inl 1) :=
  rfl
/-- Second smooth coordinate of `cyclicDrift`. -/
@[simp, grind =] lemma cyclicDrift_apply_inl_one (ν : ℝ) (z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1))
    (t : ℝ) : (cyclicDrift ν z t).ofLp (Sum.inl 1) = -ν * z.ofLp (Sum.inl 1) + z.ofLp (Sum.inr 0) :=
  rfl
/-- Rough coordinate of `cyclicDrift`. -/
@[simp, grind =] lemma cyclicDrift_apply_inr (ν : ℝ) (z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) (t : ℝ)
    (j : Fin 1) : (cyclicDrift ν z t).ofLp (Sum.inr j) = -ν * z.ofLp (Sum.inr 0) := by
  fin_cases j; rfl

/-- Constant $1 \times 1$ rough diffusion matrix $B_c(z, t) = (c)$ of the cyclic model. -/
@[expose] def cyclicDiffB (c : ℝ) (_z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) (_t : ℝ) :
    Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ c
/-- Function-level definitional formula for `cyclicDiffB`. -/
lemma cyclicDiffB_def (c : ℝ) : cyclicDiffB c = fun _ _ ↦ Matrix.of fun _ _ ↦ c := rfl
/-- Entry evaluation of `cyclicDiffB`. -/
@[simp, grind =] lemma cyclicDiffB_apply (c : ℝ) (z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) (t : ℝ)
    (i j : Fin 1) : cyclicDiffB c z t i j = c := rfl

/-- Linear drift matrix $A_\nu = (-\nu, 1, 0;\; 0, -\nu, 1;\; 0, 0, -\nu)$ on `Fin 2 ⊕ Fin 1`. -/
@[expose] def cyclicLinearA (ν : ℝ) : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then -ν else 1) else (if j = 0 then 0 else -ν))
    (Matrix.of fun i (_ : Fin 1) ↦ if i = 0 then 0 else 1) 0 (Matrix.of fun _ _ : Fin 1 ↦ -ν)
/-- Definitional block representation of `cyclicLinearA`. -/
lemma cyclicLinearA_def (ν : ℝ) : cyclicLinearA ν = Matrix.fromBlocks
    (Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then -ν else 1) else (if j = 0 then 0 else -ν))
    (Matrix.of fun i (_ : Fin 1) ↦ if i = 0 then 0 else 1) 0 (Matrix.of fun _ _ : Fin 1 ↦ -ν) := rfl
/-- Smooth-smooth block entry of `cyclicLinearA`. -/
@[simp, grind =] lemma cyclicLinearA_inl_inl (ν : ℝ) (l q : Fin 2) :
    cyclicLinearA ν (Sum.inl l) (Sum.inl q) =
      if l = 0 then (if q = 0 then -ν else 1) else (if q = 0 then 0 else -ν) := rfl
/-- Smooth-rough block entry of `cyclicLinearA`. -/
@[simp, grind =] lemma cyclicLinearA_inl_inr (ν : ℝ) (l : Fin 2) (j : Fin 1) :
    cyclicLinearA ν (Sum.inl l) (Sum.inr j) = if l = 0 then 0 else 1 := rfl
/-- Rough-smooth block entry of `cyclicLinearA`. -/
@[simp, grind =] lemma cyclicLinearA_inr_inl (ν : ℝ) (i : Fin 1) (l : Fin 2) :
    cyclicLinearA ν (Sum.inr i) (Sum.inl l) = 0 := rfl
/-- Rough-rough block entry of `cyclicLinearA`. -/
@[simp, grind =] lemma cyclicLinearA_inr_inr (ν : ℝ) (i j : Fin 1) :
    cyclicLinearA ν (Sum.inr i) (Sum.inr j) = -ν := rfl

/-- Partial observation matrix $C = (1, 0, 0)$ observing only $X_1$ in the cyclic model. -/
@[expose] def cyclicObsMat : Matrix (Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
  Matrix.fromCols (Matrix.of fun _ (l : Fin 2) ↦ if l = 0 then 1 else 0) 0
/-- Definitional formula for `cyclicObsMat`. -/
lemma cyclicObsMat_def :
    cyclicObsMat = Matrix.fromCols (Matrix.of fun _ (l : Fin 2) ↦ if l = 0 then 1 else 0) 0 := rfl
/-- Smooth-column entry of `cyclicObsMat`. -/
@[simp, grind =] lemma cyclicObsMat_inl (i : Fin 1) (l : Fin 2) :
    cyclicObsMat i (Sum.inl l) = if l = 0 then 1 else 0 := rfl
/-- Rough-column entry of `cyclicObsMat`. -/
@[simp, grind =] lemma cyclicObsMat_inr (i j : Fin 1) : cyclicObsMat i (Sum.inr j) = 0 := rfl
/-- Action of `cyclicObsMat *ᵥ z` extracts the first smooth coordinate. -/
@[simp, grind =] lemma cyclicObsMat_mulVec_apply (z : Fin 2 ⊕ Fin 1 → ℝ) (i : Fin 1) :
    (cyclicObsMat *ᵥ z) i = z (Sum.inl 0) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
/-- The observation matrix `cyclicObsMat` annihilates `splitDiffusionMat (cyclicDiffB c) z t`. -/
@[simp, grind =] theorem cyclicObsMat_mul_splitDiffusionMat (c : ℝ)
    (z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) (t : ℝ) :
    cyclicObsMat * splitDiffusionMat (cyclicDiffB c) z t = 0 := by
  ext i j; simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-- Exact linear operator identity `(cyclicLinearA ν).toEuclideanLin z = cyclicDrift ν z t`. -/
theorem toEuclideanLin_cyclicLinearA (ν : ℝ) (z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) (t : ℝ) :
    (cyclicLinearA ν).toEuclideanLin z = cyclicDrift ν z t := by
  ext (l | j)
  · fin_cases l <;>
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
  · fin_cases j; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Zero-residual pseudo-linear decomposition $A_\nu z + 0 = f_\nu(z, t)$ for the cyclic model. -/
theorem isPseudoLinearDecomp_cyclic (ν : ℝ) :
    IsPseudoLinearDecomp (cyclicDrift ν) (fun _ _ ↦ cyclicLinearA ν) (fun _ ↦ 0) := by
  intro z t; rw [add_zero, toEuclideanLin_cyclicLinearA]

/-- Smoothness ($C^n$) of `x ↦ cyclicDrift ν x t` on `EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)`. -/
theorem contDiff_cyclicDrift (ν : ℝ) (t : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x ↦ cyclicDrift ν x t) := by
  let A : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) :=
    (cyclicLinearA ν).toEuclideanLin.toContinuousLinearMap
  have heq : (fun x ↦ cyclicDrift ν x t) = ⇑A :=
    funext fun x ↦ (toEuclideanLin_cyclicLinearA ν x t).symm
  rw [heq]; exact A.contDiff

/-- Smoothness ($C^n$) of each constant diffusion column of `cyclicDiffB c`. -/
theorem contDiff_cyclicDiffusionCol (c : ℝ) (j : Fin 1) (t : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x ↦ splitDiffusionCol (cyclicDiffB c) j x t) := by
  have heq : (fun x ↦ splitDiffusionCol (cyclicDiffB c) j x t) =
      fun _ ↦ joinState 0 (WithLp.toLp 2 ![c]) := by
    ext x (l | r); · fin_cases l <;> simp
    · fin_cases r; fin_cases j; simp
  rw [heq]; exact contDiff_const

/-- Depth-$0$ diffusion vector field $L_0(z) = (0, 0, c)^T$ of the cyclic model. -/
theorem cyclicLieBracket_zero (c : ℝ) (z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) (t : ℝ) :
    splitDiffusionCol (cyclicDiffB c) 0 z t =
      joinState (WithLp.toLp 2 ![0, 0]) (WithLp.toLp 2 ![c]) := by
  ext (l | r); · fin_cases l <;> simp
  · fin_cases r; simp

/-- First Lie bracket $L_1(z) = [f_\nu(\cdot, t), L_0](z) = (0, -c, \nu c)^T$. -/
theorem cyclicLieBracket_one (ν c : ℝ) (z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) (t : ℝ) :
    VectorField.lieBracket ℝ (fun x ↦ cyclicDrift ν x t)
        (fun x ↦ splitDiffusionCol (cyclicDiffB c) 0 x t) z =
      joinState (WithLp.toLp 2 ![0, -c]) (WithLp.toLp 2 ![ν * c]) := by
  let A : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) :=
    (cyclicLinearA ν).toEuclideanLin.toContinuousLinearMap
  let v₀ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) :=
    joinState (WithLp.toLp 2 ![0, 0]) (WithLp.toLp 2 ![c])
  have hF : (fun x ↦ cyclicDrift ν x t) = ⇑A :=
    funext fun x ↦ (toEuclideanLin_cyclicLinearA ν x t).symm
  have hL₀ : (fun x ↦ splitDiffusionCol (cyclicDiffB c) 0 x t) = fun _ ↦ v₀ :=
    funext fun x ↦ cyclicLieBracket_zero c x t
  rw [hF, hL₀, VectorField.lieBracket, (hasFDerivAt_const v₀ z).fderiv, A.fderiv]
  ext (l | r)
  · fin_cases l <;>
      simp [A, v₀, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_two]
  · fin_cases r; simp [A, v₀, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Second iterated Lie bracket $L_2(z) = [f_\nu(\cdot, t), L_1](z) = (c, -2\nu c, \nu^2 c)^T$. -/
theorem cyclicLieBracket_two (ν c : ℝ) (z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) (t : ℝ) :
    VectorField.lieBracket ℝ (fun x ↦ cyclicDrift ν x t)
        (VectorField.lieBracket ℝ (fun x ↦ cyclicDrift ν x t)
          (fun x ↦ splitDiffusionCol (cyclicDiffB c) 0 x t)) z =
      joinState (WithLp.toLp 2 ![c, -2 * ν * c]) (WithLp.toLp 2 ![ν ^ 2 * c]) := by
  let A : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) :=
    (cyclicLinearA ν).toEuclideanLin.toContinuousLinearMap
  let v₁ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) :=
    joinState (WithLp.toLp 2 ![0, -c]) (WithLp.toLp 2 ![ν * c])
  have hL₁ : VectorField.lieBracket ℝ (fun x ↦ cyclicDrift ν x t)
      (fun x ↦ splitDiffusionCol (cyclicDiffB c) 0 x t) = fun _ ↦ v₁ :=
    funext fun x ↦ cyclicLieBracket_one ν c x t
  have hF : (fun x ↦ cyclicDrift ν x t) = ⇑A :=
    funext fun x ↦ (toEuclideanLin_cyclicLinearA ν x t).symm
  rw [hL₁, VectorField.lieBracket, (hasFDerivAt_const v₁ z).fderiv, hF, A.fderiv]
  ext (l | r)
  · fin_cases l <;>
      simp [A, v₁, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_two]; ring
  · fin_cases r
    simp [A, v₁, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]; ring

/-- The $3 \times 3$ matrix on `Fin 3` with columns $(L_0, L_1, L_2)$ for the cyclic model. -/
def cyclicBracketMatrix (ν c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i.val, j.val with
    | 0, 2 => c | 1, 1 => -c | 1, 2 => -2 * ν * c
    | 2, 0 => c | 2, 1 => ν * c | 2, 2 => ν ^ 2 * c | _, _ => 0

/-- Exact determinant $\det(L_0\, L_1\, L_2) = c^3$ for all $\nu, c \in \mathbb{R}$. -/
theorem det_cyclicBracketMatrix (ν c : ℝ) : (cyclicBracketMatrix ν c).det = c ^ 3 := by
  rw [Matrix.det_fin_three]; simp [cyclicBracketMatrix]; ring

/-- Discrepancy witness at $(\nu, c) = (1/5, 3/20)$: $L_2(0) = (3/20, -3/50, 3/500)^T$ differs
from $(c, 0, \nu c^2)^T = (3/20, 0, 9/2000)^T$ in both its second and third entries, while
$\det(L_0\, L_1\, L_2) = c^3 \neq 0$. -/
theorem cyclicLieBracket_two_ne_prose_display :
    let ν : ℝ := 1 / 5
    let c : ℝ := 3 / 20
    let L₀ := fun z ↦ splitDiffusionCol (cyclicDiffB c) 0 z 0
    let L₁ := VectorField.lieBracket ℝ (fun z ↦ cyclicDrift ν z 0) L₀
    let L₂ := VectorField.lieBracket ℝ (fun z ↦ cyclicDrift ν z 0) L₁
    (L₂ 0).ofLp (Sum.inl 1) = -3 / 50 ∧ (L₂ 0).ofLp (Sum.inl 1) ≠ 0 ∧
      (L₂ 0).ofLp (Sum.inr 0) = 3 / 500 ∧ (L₂ 0).ofLp (Sum.inr 0) ≠ ν * c ^ 2 ∧
      L₂ 0 ≠ joinState (WithLp.toLp 2 ![c, 0]) (WithLp.toLp 2 ![ν * c ^ 2]) ∧
      (cyclicBracketMatrix ν c).det ≠ 0 := by
  intro ν c L₀ L₁ L₂
  have hL₂ : L₂ 0 = joinState (WithLp.toLp 2 ![c, -2 * ν * c]) (WithLp.toLp 2 ![ν ^ 2 * c]) :=
    cyclicLieBracket_two ν c 0 0
  have h1 : (L₂ 0).ofLp (Sum.inl 1) = -3 / 50 := by
    rw [hL₂, joinState_apply_inl]; dsimp [ν, c]; norm_num
  have h2 : (L₂ 0).ofLp (Sum.inr 0) = 3 / 500 := by
    rw [hL₂, joinState_apply_inr]; dsimp [ν, c]; norm_num
  refine ⟨h1, by linarith, h2, by rw [h2]; dsimp [ν, c]; norm_num, fun heq ↦ ?_, ?_⟩
  · have hcoord := congrArg (fun v ↦ v.ofLp (Sum.inl 1)) heq
    rw [h1, joinState_apply_inl] at hcoord; dsimp at hcoord; linarith
  · rw [det_cyclicBracketMatrix]; dsimp [c]; norm_num

/-- Bracket depth $1$ fails to span `EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)` for the cyclic model. -/
theorem iteratedBracketSpanAt_cyclic_one_ne_top (ν c : ℝ)
    (z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) (t : ℝ) :
    ProbabilityTheory.iteratedBracketSpanAt
      (fun x ↦ cyclicDrift ν x t) (fun j x ↦ splitDiffusionCol (cyclicDiffB c) j x t) 1 z ≠ ⊤ := by
  intro htop
  let F := fun x ↦ cyclicDrift ν x t
  let V := fun j x ↦ splitDiffusionCol (cyclicDiffB c) j x t
  have hV_eq : ∀ j : Fin 1, V j = V 0 := fun j ↦ by fin_cases j; rfl
  have hzero0 : ∀ W ∈ ProbabilityTheory.iteratedBracketSet F V 0,
      ∀ x, (W x).ofLp (Sum.inl 0) = 0 := by
    rintro _ ⟨j, rfl⟩ x; rw [hV_eq j]; dsimp only [V]; rw [cyclicLieBracket_zero]; rfl
  have hzero1 : ∀ W ∈ ProbabilityTheory.iteratedBracketSet F V 1,
      (W z).ofLp (Sum.inl 0) = 0 := by
    rintro W (hW0 | ⟨Y, hY0, ⟨k, rfl⟩ | rfl⟩)
    · exact hzero0 W hW0 z
    · rcases hY0 with ⟨j, rfl⟩
      rw [hV_eq k, hV_eq j, VectorField.lieBracket_self, Pi.zero_apply]; rfl
    · rcases hY0 with ⟨j, rfl⟩
      rw [hV_eq j]; dsimp only [F, V]; rw [cyclicLieBracket_one]; rfl
  let p₀ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) →ₗ[ℝ] ℝ := EuclideanSpace.projₗ (Sum.inl 0)
  have hle : ProbabilityTheory.iteratedBracketSpanAt F V 1 z ≤ LinearMap.ker p₀ := by
    rw [ProbabilityTheory.iteratedBracketSpanAt_apply, Submodule.span_le]
    rintro _ ⟨W, hW, rfl⟩; exact hzero1 W hW
  have he : (EuclideanSpace.single (Sum.inl 0 : Fin 2 ⊕ Fin 1) (1 : ℝ)) ∈ LinearMap.ker p₀ := by
    apply hle; rw [htop]; trivial
  change (EuclideanSpace.single (Sum.inl 0 : Fin 2 ⊕ Fin 1) (1 : ℝ)) (Sum.inl 0) = 0 at he
  simp at he

/-- At bracket depth $2$, `cyclicDrift ν` and `cyclicDiffB c` span the full state space whenever
$c \neq 0$. -/
theorem iteratedBracketSpanAt_cyclic_two (ν : ℝ) {c : ℝ} (hc : c ≠ 0)
    (z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) (t : ℝ) :
    ProbabilityTheory.iteratedBracketSpanAt
      (fun x ↦ cyclicDrift ν x t) (fun j x ↦ splitDiffusionCol (cyclicDiffB c) j x t) 2 z = ⊤ := by
  let F := fun x ↦ cyclicDrift ν x t
  let V := fun j x ↦ splitDiffusionCol (cyclicDiffB c) j x t
  let L₀ := V 0; let L₁ := VectorField.lieBracket ℝ F L₀; let L₂ := VectorField.lieBracket ℝ F L₁
  have h0_mem : L₀ ∈ ProbabilityTheory.iteratedBracketSet F V 0 := ⟨0, rfl⟩
  have h1_mem : L₁ ∈ ProbabilityTheory.iteratedBracketSet F V 1 := Or.inr ⟨L₀, h0_mem, Or.inr rfl⟩
  have h2_mem : L₂ ∈ ProbabilityTheory.iteratedBracketSet F V 2 := Or.inr ⟨L₁, h1_mem, Or.inr rfl⟩
  have hL₀_in : L₀ z ∈ ProbabilityTheory.iteratedBracketSpanAt F V 2 z :=
    Submodule.subset_span ⟨L₀, ProbabilityTheory.iteratedBracketSet_mono F V (Nat.zero_le 2) h0_mem,
      rfl⟩
  have hL₁_in : L₁ z ∈ ProbabilityTheory.iteratedBracketSpanAt F V 2 z :=
    Submodule.subset_span ⟨L₁, ProbabilityTheory.iteratedBracketSet_mono F V (Nat.le_succ 1) h1_mem,
      rfl⟩
  have hL₂_in : L₂ z ∈ ProbabilityTheory.iteratedBracketSpanAt F V 2 z :=
    Submodule.subset_span ⟨L₂, h2_mem, rfl⟩
  rw [eq_top_iff]; intro w _
  let w₀ := w.ofLp (Sum.inl 0); let w₁ := w.ofLp (Sum.inl 1); let w₂ := w.ofLp (Sum.inr 0)
  let α₂ := w₀ / c; let α₁ := -(w₁ + 2 * ν * w₀) / c; let α₀ := (w₂ + ν * w₁ + ν ^ 2 * w₀) / c
  have hw_eq : w = α₀ • L₀ z + α₁ • L₁ z + α₂ • L₂ z := by
    rw [show L₀ z = _ from cyclicLieBracket_zero c z t,
      show L₁ z = _ from cyclicLieBracket_one ν c z t,
      show L₂ z = _ from cyclicLieBracket_two ν c z t]
    ext (l | r)
    · fin_cases l
      · simp [α₀, α₁, α₂, w₀]; field_simp [hc]
      · simp [α₀, α₁, α₂, w₀, w₁]; field_simp [hc]; ring
    · fin_cases r; simp [α₀, α₁, α₂, w₀, w₁, w₂]; field_simp [hc]; ring
  rw [hw_eq]
  exact Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.smul_mem _ α₀ hL₀_in) (Submodule.smul_mem _ α₁ hL₁_in))
    (Submodule.smul_mem _ α₂ hL₂_in)

/-- Global-in-space weak Hörmander condition for the cyclic model whenever $c \neq 0$. -/
theorem satisfiesWeakHormanderOnTime_cyclic (ν : ℝ) {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    SatisfiesWeakHormanderOnTime (cyclicDrift ν) (cyclicDiffB c) t :=
  fun z ↦ ⟨2, iteratedBracketSpanAt_cyclic_two ν hc z t⟩

/-- Pointwise `IsHypoellipticSplitSDE` for the cyclic model whenever $c \neq 0$. -/
theorem isHypoellipticSplitSDE_cyclic (ν : ℝ) {c : ℝ} (hc : c ≠ 0)
    (z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) (t : ℝ) :
    IsHypoellipticSplitSDE (cyclicDrift ν) (cyclicDiffB c) z t :=
  ⟨by decide, isUnit_matrix_fin_one hc, 2, iteratedBracketSpanAt_cyclic_two ν hc z t⟩

/-- Smooth bracket-generating `ProbabilityTheory.IsHormanderDiffusion` theorem for the cyclic
model whenever $c \neq 0$. -/
theorem isHormanderDiffusion_cyclic (ν : ℝ) {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    ProbabilityTheory.IsHormanderDiffusion
      (fun x ↦ cyclicDrift ν x t) (fun j x ↦ splitDiffusionCol (cyclicDiffB c) j x t) where
  contDiff_drift := contDiff_cyclicDrift ν t
  contDiff_diffusion j := contDiff_cyclicDiffusionCol c j t
  hormander := satisfiesWeakHormanderOnTime_cyclic ν hc t

/-- Smooth-to-smooth partial derivatives of `cyclicSmoothDrift ν` at every `(z, t)`. -/
@[simp, grind =]
theorem smoothPartialV_cyclic (ν : ℝ) (l q : Fin 2) (z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1))
    (t : ℝ) : smoothPartialV (cyclicSmoothDrift ν) l q z t =
      if l = 0 then (if q = 0 then -ν else 1) else (if q = 0 then 0 else -ν) := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hf0 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦
      (cyclicSmoothDrift ν v (roughPart z) t).ofLp 0) ((-ν) • p0 + p1) (smoothPart z) :=
    (p0.hasFDerivAt.const_mul (-ν)).add p1.hasFDerivAt
  have hf1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦
      (cyclicSmoothDrift ν v (roughPart z) t).ofLp 1) ((-ν) • p1) (smoothPart z) :=
    (p1.hasFDerivAt.const_mul (-ν)).add_const ((roughPart z).ofLp 0)
  rw [smoothPartialV_apply]
  fin_cases l <;> fin_cases q <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;>
    [rw [hf0.fderiv]; rw [hf0.fderiv]; rw [hf1.fderiv]; rw [hf1.fderiv]] <;> simp [p0, p1]

/-- Smooth-to-rough partial derivatives of `cyclicSmoothDrift ν` at every `(z, t)`. -/
@[simp, grind =]
theorem smoothPartialU_cyclic (ν : ℝ) (l : Fin 2) (j : Fin 1)
    (z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) (t : ℝ) :
    smoothPartialU (cyclicSmoothDrift ν) l j z t = if l = 0 then 0 else 1 := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hf0 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) ↦
      (cyclicSmoothDrift ν (smoothPart z) u t).ofLp 0)
      (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) (roughPart z) :=
    hasFDerivAt_const (-ν * (smoothPart z).ofLp 0 + (smoothPart z).ofLp 1) (roughPart z)
  have hf1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) ↦
      (cyclicSmoothDrift ν (smoothPart z) u t).ofLp 1) p0 (roughPart z) :=
    p0.hasFDerivAt.const_add (-ν * (smoothPart z).ofLp 1)
  rw [smoothPartialU_apply, Fin.eq_zero j]
  fin_cases l <;> dsimp only [Fin.zero_eta, Fin.mk_one]
  · rw [hf0.fderiv]; simp
  · rw [hf1.fderiv]; simp [p0]

/-- Global Jacobian dichotomy `HasJacobianDichotomyOn (cyclicSmoothDrift ν) t Set.univ`. -/
theorem hasJacobianDichotomyOn_cyclic (ν : ℝ) (t : ℝ) :
    HasJacobianDichotomyOn (cyclicSmoothDrift ν) t Set.univ :=
  hasJacobianDichotomyOn_of_const_partials
    (fun a b ↦ ⟨_, fun z _ ↦ smoothPartialV_cyclic ν a b z t⟩)
    (fun a j ↦ ⟨_, fun z _ ↦ smoothPartialU_cyclic ν a j z t⟩)

/-- Connexity product $(\partial g_0/\partial x_1)(\partial g_1/\partial x_2) = 1$ on `[1]`. -/
theorem connexityProd_cyclic_zero (ν : ℝ) (z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) (t : ℝ) :
    connexityProd (cyclicSmoothDrift ν) 0 [1] 0 z t = 1 := by simp

/-- Connexity product $\partial g_1 / \partial x_2 = 1$ along `[]`. -/
theorem connexityProd_cyclic_one (ν : ℝ) (z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) (t : ℝ) :
    connexityProd (cyclicSmoothDrift ν) 1 [] 0 z t = 1 := by simp

/-- The chain `q = [1]` ($m_0 = 1$) is the unique minimal connexity sequence for $l = 0$ (`X_1`). -/
theorem isUniqueMinimalConnexitySeq_cyclic_zero (ν : ℝ) (z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1))
    (t : ℝ) : IsUniqueMinimalConnexitySeq (cyclicSmoothDrift ν) z t 0 [1] := by
  refine ⟨⟨0, by simp⟩, fun q' j' hlen hne ↦ ?_⟩
  fin_cases j'
  cases q' with
  | nil => simp at hne
  | cons q₁ qs =>
      have hqs : qs = [] := by cases qs <;> [rfl; simp at hlen]
      subst hqs; fin_cases q₁ <;> [simp at hne; rfl]

/-- The empty chain `q = []` ($m_1 = 0$) is the unique minimal connexity sequence for $l = 1$. -/
theorem isUniqueMinimalConnexitySeq_cyclic_one (ν : ℝ) (z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1))
    (t : ℝ) : IsUniqueMinimalConnexitySeq (cyclicSmoothDrift ν) z t 1 [] :=
  ⟨⟨0, by simp⟩, fun q' _ hlen _ ↦ List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)⟩

private lemma cyclic_rollout_reg (Δ ν c : ℝ) (t : ℕ → ℝ) (u : ℕ → EuclideanSpace ℝ (Fin 1))
    (i m : ℕ) (z_i : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) :
    ∀ s ≤ m,
      DifferentiableAt ℝ (fun x ↦ splitDrift (cyclicSmoothDrift ν) (cyclicRoughDrift ν) x
        (t (i + s))) (eulerMaruyamaRolloutFrom Δ (cyclicDrift ν) (cyclicDiffB c) t u i z_i s) ∧
      DifferentiableAt ℝ (fun x ↦ cyclicDiffB c x (t (i + s)))
        (eulerMaruyamaRolloutFrom Δ (cyclicDrift ν) (cyclicDiffB c) t u i z_i s) :=
  fun s _ ↦ ⟨(contDiff_cyclicDrift (n := 1) ν (t (i + s))).differentiable one_ne_zero _,
    differentiableAt_const _⟩

private lemma cyclic_step_dichotomy (Δ ν c : ℝ) (t : ℕ → ℝ) (u : ℕ → EuclideanSpace ℝ (Fin 1))
    (i m : ℕ) (z_i : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) :
    HasStepJacobianDichotomy (cyclicSmoothDrift ν) t
      (eulerMaruyamaRolloutFrom Δ (cyclicDrift ν) (cyclicDiffB c) t u i z_i) i m :=
  hasStepJacobianDichotomy_of_autonomous (fun _ _ _ ↦ rfl)
    (hasJacobianDichotomyOn_cyclic ν (t i)) (fun _ _ ↦ mem_univ _)

/-- One-step Euler--Maruyama rough-to-smooth sensitivity vanishes for $X_1$:
$\partial \tilde V_{0, i+1} / \partial \tilde U_{0, i} = 0$. -/
theorem emSmoothPartialRough_cyclic_one_eq_zero (Δ ν c : ℝ) (t : ℕ → ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin 1)) (i : ℕ) (z_i : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) :
    emSmoothPartialRough Δ (cyclicSmoothDrift ν) (cyclicRoughDrift ν) (cyclicDiffB c)
      t u i 1 0 0 z_i = 0 := by
  refine emSmoothPartialRough_eq_zero_of_forall_lt (cyclic_rollout_reg Δ ν c t u i 1 z_i)
    (cyclic_step_dichotomy Δ ν c t u i 1 z_i) (Nat.le_succ 1) 0 0 fun q pU hq ↦ ?_
  have hnil : q = [] := List.eq_nil_of_length_eq_zero (Nat.lt_one_iff.mp hq)
  subst hnil; fin_cases pU; simp

/-- Two-step Euler--Maruyama sensitivity $\partial \tilde V_{0, i+2} / \partial \tilde U_{0, i} =
\Delta^2$ for $X_1$ in the cyclic model. -/
theorem emSmoothPartialRough_cyclic_two (Δ ν c : ℝ) (t : ℕ → ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin 1)) (i : ℕ) (z_i : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) :
    emSmoothPartialRough Δ (cyclicSmoothDrift ν) (cyclicRoughDrift ν) (cyclicDiffB c)
      t u i 2 0 0 z_i = Δ ^ 2 := by
  have heq := emSmoothPartialRough_eq_pow_mul_steppedConnexityProd (Δ := Δ) (B := cyclicDiffB c)
    (u := u) (isUniqueMinimalConnexitySeq_cyclic_zero ν z_i (t i))
    (cyclic_rollout_reg Δ ν c t u i 1 z_i) (cyclic_step_dichotomy Δ ν c t u i 1 z_i) 0
  simpa using heq

/-- Discrete noise-propagation delay for $X_1$ when $\Delta > 0$: step-$1$ sensitivity vanishes and
step-$2$ sensitivity equals $\Delta^2 \neq 0$. -/
theorem emSmoothPartialRough_cyclic_delay {Δ : ℝ} (hΔ : 0 < Δ) (ν c : ℝ) (t : ℕ → ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin 1)) (i : ℕ) (z_i : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) :
    emSmoothPartialRough Δ (cyclicSmoothDrift ν) (cyclicRoughDrift ν) (cyclicDiffB c)
        t u i 1 0 0 z_i = 0 ∧
      emSmoothPartialRough Δ (cyclicSmoothDrift ν) (cyclicRoughDrift ν) (cyclicDiffB c)
        t u i 2 0 0 z_i = Δ ^ 2 ∧
      emSmoothPartialRough Δ (cyclicSmoothDrift ν) (cyclicRoughDrift ν) (cyclicDiffB c)
        t u i 2 0 0 z_i ≠ 0 :=
  ⟨emSmoothPartialRough_cyclic_one_eq_zero Δ ν c t u i z_i,
    emSmoothPartialRough_cyclic_two Δ ν c t u i z_i,
    by rw [emSmoothPartialRough_cyclic_two]; exact pow_ne_zero 2 hΔ.ne'⟩

/-- Strict positive definiteness of the initial Riccati matrix `E₀` for the cyclic model whenever
$w > 0$, $\Delta > 0$, and $n \ge 2$. -/
theorem posDef_riccatiMatE_zero_cyclic {w Δ : ℝ} (hw : 0 < w) (hΔ : 0 < Δ) (ν c : ℝ) {n : ℕ}
    (hn : 2 ≤ n) :
    (riccatiMatE w Δ (fun _ ↦ discreteTransMat Δ (cyclicLinearA ν))
      (fun _ ↦ splitDiffusionMat (cyclicDiffB c) 0 0) cyclicObsMat n 0).PosDef := by
  rw [posDef_riccatiMatE_zero_iff hw hΔ.le]; intro z hobs
  let M := discreteTransMat Δ (cyclicLinearA ν)
  have hz0 : z (Sum.inl 0) = 0 := by
    simpa [tvTransitionProd_zero] using congr_fun (hobs 0 (Nat.zero_le n)) 0
  have hM_inl0 : ∀ v : Fin 2 ⊕ Fin 1 → ℝ,
      (M *ᵥ v) (Sum.inl 0) = v (Sum.inl 0) + Δ * (-ν * v (Sum.inl 0) + v (Sum.inl 1)) := fun v ↦ by
    simp [M, discreteTransMat_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fin.sum_univ_two]; ring
  have hM_inl1 : ∀ v : Fin 2 ⊕ Fin 1 → ℝ,
      (M *ᵥ v) (Sum.inl 1) = v (Sum.inl 1) + Δ * (-ν * v (Sum.inl 1) + v (Sum.inr 0)) := fun v ↦ by
    simp [M, discreteTransMat_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fin.sum_univ_two]; ring
  have hz1 : z (Sum.inl 1) = 0 := by
    have h1 := congr_fun (hobs 1 (Nat.one_le_of_lt hn)) 0
    simp only [tvTransitionProd_succ, tvTransitionProd_zero, Matrix.mul_one,
      cyclicObsMat_mulVec_apply, Pi.zero_apply] at h1
    rw [hM_inl0 z, hz0] at h1
    exact (mul_eq_zero.mp (show Δ * z (Sum.inl 1) = 0 by linarith)).resolve_left hΔ.ne'
  have hz2 : z (Sum.inr 0) = 0 := by
    have h2 := congr_fun (hobs 2 hn) 0
    simp only [tvTransitionProd_succ, tvTransitionProd_zero, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, cyclicObsMat_mulVec_apply, Pi.zero_apply] at h2
    rw [hM_inl0 (M *ᵥ z), hM_inl0 z, hM_inl1 z, hz0, hz1] at h2
    exact (mul_eq_zero.mp (show Δ ^ 2 * z (Sum.inr 0) = 0 by linarith)).resolve_left
      (pow_ne_zero 2 hΔ.ne')
  ext (l | r); · fin_cases l <;> [exact hz0; exact hz1]
  · fin_cases r; exact hz2

/-- Single-step SDRE exactness on the linear cyclic model: iteration `2` equals iteration `1`. -/
theorem nonlinearPredictorIter_cyclic_two_eq_one (w Δ ν c : ℝ)
    (Y : ℕ → EuclideanSpace ℝ (Fin 1)) (t : ℕ → ℝ) (n : ℕ)
    (z₀ zInit : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) :
    nonlinearPredictorIter w Δ (fun _ _ ↦ cyclicLinearA ν) 0
      (fun z τ ↦ splitDiffusionMat (cyclicDiffB c) z τ) cyclicObsMat Y t n z₀ zInit 2 =
    nonlinearPredictorIter w Δ (fun _ _ ↦ cyclicLinearA ν) 0
      (fun z τ ↦ splitDiffusionMat (cyclicDiffB c) z τ) cyclicObsMat Y t n z₀ zInit 1 := rfl

end CyclicFeedbackModel

/-! ### Hypoelliptic FitzHugh--Nagumo Neuronal Model -/

section FitzHughNagumoModel

/-- Smooth cubic drift $g_{\varepsilon, s}(V, U, t) = \frac{1}{\varepsilon}(V - V^3 - U + s)$ of the
FitzHugh--Nagumo model. -/
@[expose] noncomputable def fhnSmoothDrift (ε s : ℝ) (v : EuclideanSpace ℝ (Fin 1))
    (u : EuclideanSpace ℝ (Fin 1)) (_t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![(1 / ε) * (v.ofLp 0 - v.ofLp 0 ^ 3 - u.ofLp 0 + s)]
/-- Function-level definitional formula for `fhnSmoothDrift`. -/
lemma fhnSmoothDrift_def (ε s : ℝ) : fhnSmoothDrift ε s = fun v u _t ↦
    WithLp.toLp 2 ![(1 / ε) * (v.ofLp 0 - v.ofLp 0 ^ 3 - u.ofLp 0 + s)] := rfl
/-- Coordinate evaluation of `fhnSmoothDrift`. -/
@[simp, grind =] lemma fhnSmoothDrift_apply (ε s : ℝ) (v : EuclideanSpace ℝ (Fin 1))
    (u : EuclideanSpace ℝ (Fin 1)) (t : ℝ) (l : Fin 1) :
    (fhnSmoothDrift ε s v u t).ofLp l = (1 / ε) * (v.ofLp 0 - v.ofLp 0 ^ 3 - u.ofLp 0 + s) := by
  fin_cases l; rfl

/-- Rough recovery drift $h_{\gamma, \beta}(V, U, t) = \gamma V - U + \beta$ of the
FitzHugh--Nagumo model. -/
@[expose] noncomputable def fhnRoughDrift (γ β : ℝ) (v : EuclideanSpace ℝ (Fin 1))
    (u : EuclideanSpace ℝ (Fin 1)) (_t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![γ * v.ofLp 0 - u.ofLp 0 + β]
/-- Function-level definitional formula for `fhnRoughDrift`. -/
lemma fhnRoughDrift_def (γ β : ℝ) :
    fhnRoughDrift γ β = fun v u _t ↦ WithLp.toLp 2 ![γ * v.ofLp 0 - u.ofLp 0 + β] := rfl
/-- Coordinate evaluation of `fhnRoughDrift`. -/
@[simp, grind =] lemma fhnRoughDrift_apply (γ β : ℝ) (v : EuclideanSpace ℝ (Fin 1))
    (u : EuclideanSpace ℝ (Fin 1)) (t : ℝ) (j : Fin 1) :
    (fhnRoughDrift γ β v u t).ofLp j = γ * v.ofLp 0 - u.ofLp 0 + β := by fin_cases j; rfl

/-- Full split drift $f_{\varepsilon, \gamma, \beta, s}(Z, t)$ of the FitzHugh--Nagumo SDE. -/
@[expose] noncomputable def fhnDrift (ε γ β s : ℝ) :
    EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
  splitDrift (fhnSmoothDrift ε s) (fhnRoughDrift γ β)
/-- Function-level definitional formula for `fhnDrift`. -/
lemma fhnDrift_def (ε γ β s : ℝ) :
    fhnDrift ε γ β s = splitDrift (fhnSmoothDrift ε s) (fhnRoughDrift γ β) := rfl
/-- Smooth coordinate evaluation of `fhnDrift`. -/
@[simp, grind =] lemma fhnDrift_apply_inl (ε γ β s : ℝ) (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
    (t : ℝ) (l : Fin 1) : (fhnDrift ε γ β s z t).ofLp (Sum.inl l) =
      (1 / ε) * (z.ofLp (Sum.inl 0) - z.ofLp (Sum.inl 0) ^ 3 - z.ofLp (Sum.inr 0) + s) := by
  fin_cases l; rfl
/-- Rough coordinate evaluation of `fhnDrift`. -/
@[simp, grind =] lemma fhnDrift_apply_inr (ε γ β s : ℝ) (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
    (t : ℝ) (j : Fin 1) :
    (fhnDrift ε γ β s z t).ofLp (Sum.inr j) = γ * z.ofLp (Sum.inl 0) - z.ofLp (Sum.inr 0) + β := by
  fin_cases j; rfl

/-- Constant $1 \times 1$ rough diffusion matrix $B_\sigma(Z, t) = (\sigma)$ of FHN. -/
@[expose] def fhnDiffB (σ : ℝ) (_z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (_t : ℝ) :
    Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ σ
/-- Function-level definitional formula for `fhnDiffB`. -/
lemma fhnDiffB_def (σ : ℝ) : fhnDiffB σ = fun _ _ ↦ Matrix.of fun _ _ ↦ σ := rfl
/-- Entry evaluation of `fhnDiffB`. -/
@[simp, grind =] lemma fhnDiffB_apply (σ : ℝ) (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (t : ℝ)
    (i j : Fin 1) : fhnDiffB σ z t i j = σ := rfl

/-- State-dependent pseudo-linear matrix
$A_{\varepsilon, \gamma}(Z, t) = ((1 - V^2)/\varepsilon,\, -1/\varepsilon;\; \gamma,\, -1)$. -/
@[expose] noncomputable def fhnPseudoLinearA (ε γ : ℝ) (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
    (_t : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ (1 - z.ofLp (Sum.inl 0) ^ 2) / ε)
    (Matrix.of fun _ _ : Fin 1 ↦ -1 / ε) (Matrix.of fun _ _ : Fin 1 ↦ γ)
    (Matrix.of fun _ _ : Fin 1 ↦ -1)
/-- Function-level definitional formula for `fhnPseudoLinearA`. -/
lemma fhnPseudoLinearA_def (ε γ : ℝ) : fhnPseudoLinearA ε γ = fun z _t ↦ Matrix.fromBlocks
    (Matrix.of fun _ _ : Fin 1 ↦ (1 - z.ofLp (Sum.inl 0) ^ 2) / ε)
    (Matrix.of fun _ _ : Fin 1 ↦ -1 / ε) (Matrix.of fun _ _ : Fin 1 ↦ γ)
    (Matrix.of fun _ _ : Fin 1 ↦ -1) := rfl
/-- Smooth-smooth entry of `fhnPseudoLinearA`. -/
@[simp, grind =] lemma fhnPseudoLinearA_inl_inl (ε γ : ℝ) (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
    (t : ℝ) (l q : Fin 1) :
    fhnPseudoLinearA ε γ z t (Sum.inl l) (Sum.inl q) = (1 - z.ofLp (Sum.inl 0) ^ 2) / ε := rfl
/-- Smooth-rough entry of `fhnPseudoLinearA`. -/
@[simp, grind =] lemma fhnPseudoLinearA_inl_inr (ε γ : ℝ) (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
    (t : ℝ) (l j : Fin 1) : fhnPseudoLinearA ε γ z t (Sum.inl l) (Sum.inr j) = -1 / ε := rfl
/-- Rough-smooth entry of `fhnPseudoLinearA`. -/
@[simp, grind =] lemma fhnPseudoLinearA_inr_inl (ε γ : ℝ) (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
    (t : ℝ) (r q : Fin 1) : fhnPseudoLinearA ε γ z t (Sum.inr r) (Sum.inl q) = γ := rfl
/-- Rough-rough entry of `fhnPseudoLinearA`. -/
@[simp, grind =] lemma fhnPseudoLinearA_inr_inr (ε γ : ℝ) (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
    (t : ℝ) (r j : Fin 1) : fhnPseudoLinearA ε γ z t (Sum.inr r) (Sum.inr j) = -1 := rfl

/-- Affine residual vector $r_{\varepsilon, \beta, s}(t) = (s / \varepsilon, \beta)^T$ of FHN. -/
@[expose] noncomputable def fhnResidual (ε β s : ℝ) (_t : ℝ) :
    EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
  joinState (WithLp.toLp 2 ![s / ε]) (WithLp.toLp 2 ![β])
/-- Function-level definitional formula for `fhnResidual`. -/
lemma fhnResidual_def (ε β s : ℝ) :
    fhnResidual ε β s = fun _t ↦ joinState (WithLp.toLp 2 ![s / ε]) (WithLp.toLp 2 ![β]) := rfl
/-- Smooth coordinate of `fhnResidual`. -/
@[simp, grind =] lemma fhnResidual_apply_inl (ε β s t : ℝ) (l : Fin 1) :
    (fhnResidual ε β s t).ofLp (Sum.inl l) = s / ε := by fin_cases l; rfl
/-- Rough coordinate of `fhnResidual`. -/
@[simp, grind =] lemma fhnResidual_apply_inr (ε β s t : ℝ) (j : Fin 1) :
    (fhnResidual ε β s t).ofLp (Sum.inr j) = β := by fin_cases j; rfl
/-- At $s = 0$, `fhnResidual ε β 0 t` reduces to $(0, \beta)^T$. -/
@[simp, grind =] lemma fhnResidual_zero_stim (ε β t : ℝ) :
    fhnResidual ε β 0 t = joinState 0 (WithLp.toLp 2 ![β]) := by
  ext (l | r) <;> [fin_cases l; fin_cases r] <;> simp [fhnResidual]

/-- Partial observation matrix $C = (1, 0)$ observing only $V$ in FHN. -/
@[expose] def fhnObsMat : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromCols 1 0
/-- Definitional formula for `fhnObsMat`. -/
lemma fhnObsMat_def : fhnObsMat = Matrix.fromCols (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 := rfl
/-- Smooth-column entry of `fhnObsMat`. -/
@[simp, grind =] lemma fhnObsMat_inl (i l : Fin 1) : fhnObsMat i (Sum.inl l) = 1 := by
  fin_cases i; fin_cases l; rfl
/-- Rough-column entry of `fhnObsMat`. -/
@[simp, grind =] lemma fhnObsMat_inr (i j : Fin 1) : fhnObsMat i (Sum.inr j) = 0 := rfl
/-- Action of `fhnObsMat *ᵥ z` extracts $V$. -/
@[simp, grind =] lemma fhnObsMat_mulVec_apply (z : Fin 1 ⊕ Fin 1 → ℝ) (i : Fin 1) :
    (fhnObsMat *ᵥ z) i = z (Sum.inl 0) := by
  fin_cases i; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
/-- Exact orthogonality $C \Gamma_\sigma = 0$ for FHN. -/
@[simp, grind =] theorem fhnObsMat_mul_splitDiffusionMat (σ : ℝ)
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (t : ℝ) :
    fhnObsMat * splitDiffusionMat (fhnDiffB σ) z t = 0 := by
  ext i j; simp [Matrix.mul_apply, Fintype.sum_sum_type]
/-- Exact one-step interaction product $C A_{\varepsilon, \gamma}(z', t') \Gamma_\sigma(z, t) =
(-\sigma / \varepsilon)$ for FHN. -/
@[simp, grind =] theorem fhnObsMat_mul_pseudoLinearA_mul_splitDiffusionMat (ε γ σ : ℝ)
    (z' z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (t' t : ℝ) :
    fhnObsMat * fhnPseudoLinearA ε γ z' t' * splitDiffusionMat (fhnDiffB σ) z t =
      Matrix.of fun _ _ ↦ -σ / ε := by
  ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fintype.sum_sum_type]; ring

/-- Unconditional pseudo-linear decomposition of `fhnDrift` for all real parameters. -/
theorem isPseudoLinearDecomp_fhn (ε γ β s : ℝ) :
    IsPseudoLinearDecomp (fhnDrift ε γ β s) (fhnPseudoLinearA ε γ) (fhnResidual ε β s) := by
  intro z t; ext (l | r)
  · fin_cases l; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]; ring
  · fin_cases r; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]; ring

/-- Explicit dissipativity constant $\alpha(\varepsilon, \gamma, \beta, s) > 0$ for `fhnDrift` with
decay rate $\delta = 1/4$ whenever $\varepsilon > 0$. -/
noncomputable def fhnDissipativeAlpha (ε γ β s : ℝ) : ℝ :=
  (ε / 4) * (1 / ε + 5 / 4 + (1 / 2) * (γ - 1 / ε) ^ 2) ^ 2 + β ^ 2 + s ^ 2 / (4 * ε ^ 2)

/-- Strict positivity of `fhnDissipativeAlpha` whenever $\varepsilon > 0$. -/
theorem fhnDissipativeAlpha_pos {ε : ℝ} (hε : 0 < ε) (γ β s : ℝ) :
    0 < fhnDissipativeAlpha ε γ β s := by
  unfold fhnDissipativeAlpha
  have hK : 0 < 1 / ε + 5 / 4 + (1 / 2) * (γ - 1 / ε) ^ 2 := by positivity
  positivity

/-- Global inner-product dissipativity `IsDissipativeDrift` of `fhnDrift ε γ β s · t` with rate
$\delta = 1/4$ for every $\varepsilon > 0$ and arbitrary $\gamma, \beta, s, t \in \mathbb{R}$. -/
theorem isDissipativeDrift_fhn {ε : ℝ} (hε : 0 < ε) (γ β s t : ℝ) :
    IsDissipativeDrift (fun z ↦ fhnDrift ε γ β s z t) (fhnDissipativeAlpha ε γ β s) (1 / 4) := by
  refine ⟨fhnDissipativeAlpha_pos hε γ β s, by norm_num, fun z ↦ ?_⟩
  let V := z.ofLp (Sum.inl 0); let U := z.ofLp (Sum.inr 0)
  let K := 1 / ε + 5 / 4 + (1 / 2) * (γ - 1 / ε) ^ 2
  have hinner : ⟪fhnDrift ε γ β s z t, z⟫ =
      (1 / ε) * (V - V ^ 3 - U + s) * V + (γ * V - U + β) * U := by
    rw [PiLp.inner_apply, Fintype.sum_sum_type]; simp [V, U, mul_comm]
  have hnorm : ‖z‖ ^ 2 = V ^ 2 + U ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]; simp [V, U]
  have hsq_nonneg : 0 ≤ (1 / ε) * (V ^ 2 - (ε / 2) * K) ^ 2 + (1 / 2) * (U - (γ - 1 / ε) * V) ^ 2 +
      (1 / 4) * (U - 2 * β) ^ 2 + (V - s / (2 * ε)) ^ 2 := by positivity
  have hid : fhnDissipativeAlpha ε γ β s - (1 / 4) * (V ^ 2 + U ^ 2) -
      ((1 / ε) * (V - V ^ 3 - U + s) * V + (γ * V - U + β) * U) =
      (1 / ε) * (V ^ 2 - (ε / 2) * K) ^ 2 + (1 / 2) * (U - (γ - 1 / ε) * V) ^ 2 +
        (1 / 4) * (U - 2 * β) ^ 2 + (V - s / (2 * ε)) ^ 2 := by
    dsimp [fhnDissipativeAlpha, K]; have hε0 : ε ≠ 0 := hε.ne'; field_simp [hε0]; ring
  rw [hinner, hnorm]; linarith

/-- Existence of $\alpha > 0$ such that `fhnDrift ε γ β s · 0` satisfies `IsDissipativeDrift` with
rate $\delta = 1/4$ whenever $\varepsilon > 0$. -/
theorem exists_isDissipativeDrift_fhn {ε : ℝ} (hε : 0 < ε) (γ β s : ℝ) :
    ∃ α > 0, IsDissipativeDrift (fun z ↦ fhnDrift ε γ β s z 0) α (1 / 4) :=
  ⟨fhnDissipativeAlpha ε γ β s, fhnDissipativeAlpha_pos hε γ β s, isDissipativeDrift_fhn hε γ β s 0⟩

/-- Foster--Lyapunov generator bound on $L(z) = 1 + \|z\|^2$ for the FitzHugh--Nagumo Itô diffusion
operator whenever $\varepsilon > 0$. -/
theorem itoDiffusionOp_lyapunovQuad_fhn_le {ε : ℝ} (hε : 0 < ε) (γ β s σ : ℝ)
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    itoDiffusionOp (fun x ↦ fhnDrift ε γ β s x 0)
        (fun x ↦ splitDiffusionMat (fhnDiffB σ) x 0) lyapunovQuad z ≤
      (2 * fhnDissipativeAlpha ε γ β s + 1 / 2 + σ ^ 2) - (1 / 2) * lyapunovQuad z := by
  have hΓ : ∀ x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      ∑ i : Fin 1 ⊕ Fin 1, ∑ k : Fin 1, (splitDiffusionMat (fhnDiffB σ) x 0 i k) ^ 2 ≤ σ ^ 2 :=
    fun _ ↦ by simp [Fintype.sum_sum_type]
  linarith [itoDiffusionOp_lyapunovQuad_le (isDissipativeDrift_fhn hε γ β s 0) hΓ z]

private lemma fhnDrift_eq_basis (ε γ β s t : ℝ) :
    (fun x ↦ fhnDrift ε γ β s x t) = fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
      ((1 / ε) * (EuclideanSpace.proj (Sum.inl 0) x - (EuclideanSpace.proj (Sum.inl 0) x) ^ 3 -
        EuclideanSpace.proj (Sum.inr 0) x + s)) •
          (EuclideanSpace.single (Sum.inl 0) 1 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) +
      (γ * EuclideanSpace.proj (Sum.inl 0) x - EuclideanSpace.proj (Sum.inr 0) x + β) •
          (EuclideanSpace.single (Sum.inr 0) 1 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) := by
  ext x (l | r) <;> [fin_cases l; fin_cases r] <;> simp

/-- Smoothness ($C^n$) of `x ↦ fhnDrift ε γ β s x t`. -/
theorem contDiff_fhnDrift (ε γ β s t : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x ↦ fhnDrift ε γ β s x t) := by
  let pV : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (Sum.inl 0)
  let pU : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (Sum.inr 0)
  rw [fhnDrift_eq_basis ε γ β s t]
  have h1 : ContDiff ℝ n (fun x ↦ (1 / ε) * (pV x - pV x ^ 3 - pU x + s)) :=
    contDiff_const.mul (((pV.contDiff.sub (pV.contDiff.pow 3)).sub pU.contDiff).add contDiff_const)
  have h2 : ContDiff ℝ n (fun x ↦ γ * pV x - pU x + β) :=
    ((contDiff_const.mul pV.contDiff).sub pU.contDiff).add contDiff_const
  exact (h1.smul contDiff_const).add (h2.smul contDiff_const)

/-- Smoothness ($C^n$) of each constant diffusion column of `fhnDiffB σ`. -/
theorem contDiff_fhnDiffusionCol (σ : ℝ) (j : Fin 1) (t : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x ↦ splitDiffusionCol (fhnDiffB σ) j x t) := by
  have heq : (fun x ↦ splitDiffusionCol (fhnDiffB σ) j x t) =
      fun _ ↦ joinState 0 (WithLp.toLp 2 ![σ]) := by
    ext x (l | r); · fin_cases l; simp
    · fin_cases r; fin_cases j; simp
  rw [heq]; exact contDiff_const

/-- Exact first Lie bracket $[f_{\varepsilon, \gamma, \beta, s}(\cdot, t), L_0](z) =
(\sigma / \varepsilon, \sigma)^T$ of FHN at every state $z$ and time $t$. -/
theorem lieBracket_fhn (ε γ β s σ : ℝ) (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (t : ℝ) :
    VectorField.lieBracket ℝ (fun x ↦ fhnDrift ε γ β s x t)
        (fun x ↦ splitDiffusionCol (fhnDiffB σ) 0 x t) z =
      joinState (WithLp.toLp 2 ![σ / ε]) (WithLp.toLp 2 ![σ]) := by
  let pV : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (Sum.inl 0)
  let pU : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (Sum.inr 0)
  let eV : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := EuclideanSpace.single (Sum.inl 0) 1
  let eU : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := EuclideanSpace.single (Sum.inr 0) 1
  have hL₀ : (fun x ↦ splitDiffusionCol (fhnDiffB σ) 0 x t) = fun _ ↦ σ • eU := by
    ext x (l | r) <;> [fin_cases l; fin_cases r] <;> simp [eU]
  have hpV3 : HasFDerivAt (fun x ↦ pV x ^ 3) ((3 * pV z ^ 2) • pV) z := by
    convert pV.hasFDerivAt.pow 3 using 1; ext w; simp [smul_eq_mul]
  have hφV : HasFDerivAt (fun x ↦ (1 / ε) * (pV x - pV x ^ 3 - pU x + s))
      ((1 / ε) • ((pV - (3 * pV z ^ 2) • pV) - pU)) z :=
    (((pV.hasFDerivAt.sub hpV3).sub pU.hasFDerivAt).add_const s).const_mul (1 / ε)
  have hφU : HasFDerivAt (fun x ↦ γ * pV x - pU x + β) (γ • pV - pU) z :=
    ((pV.hasFDerivAt.const_mul γ).sub pU.hasFDerivAt).add_const β
  have hF : HasFDerivAt (fun x ↦ fhnDrift ε γ β s x t)
      (((1 / ε) • ((pV - (3 * pV z ^ 2) • pV) - pU)).smulRight eV +
        (γ • pV - pU).smulRight eU) z := by
    rw [fhnDrift_eq_basis ε γ β s t]; exact (hφV.smul_const eV).add (hφU.smul_const eU)
  rw [hL₀, VectorField.lieBracket, (hasFDerivAt_const (σ • eU) z).fderiv, hF.fderiv]
  ext (l | r)
  · fin_cases l; simp [ContinuousLinearMap.smulRight_apply, pV, pU, eV, eU]; ring
  · fin_cases r; simp [ContinuousLinearMap.smulRight_apply, pV, pU, eV, eU]

/-- At bracket depth $1$, FHN spans `EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)` whenever $\varepsilon \neq 0$
and $\sigma \neq 0$. -/
theorem iteratedBracketSpanAt_fhn_one {ε : ℝ} (hε : ε ≠ 0) (γ β s : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (t : ℝ) :
    ProbabilityTheory.iteratedBracketSpanAt
      (fun x ↦ fhnDrift ε γ β s x t) (fun j x ↦ splitDiffusionCol (fhnDiffB σ) j x t) 1 z = ⊤ := by
  let F := fun x ↦ fhnDrift ε γ β s x t
  let V := fun j x ↦ splitDiffusionCol (fhnDiffB σ) j x t
  let L₀ := V 0; let L₁ := VectorField.lieBracket ℝ F L₀
  have h0_mem : L₀ ∈ ProbabilityTheory.iteratedBracketSet F V 0 := ⟨0, rfl⟩
  have h1_mem : L₁ ∈ ProbabilityTheory.iteratedBracketSet F V 1 := Or.inr ⟨L₀, h0_mem, Or.inr rfl⟩
  have hL₀_in : L₀ z ∈ ProbabilityTheory.iteratedBracketSpanAt F V 1 z :=
    Submodule.subset_span ⟨L₀, ProbabilityTheory.iteratedBracketSet_mono F V (Nat.zero_le 1) h0_mem,
      rfl⟩
  have hL₁_in : L₁ z ∈ ProbabilityTheory.iteratedBracketSpanAt F V 1 z :=
    Submodule.subset_span ⟨L₁, h1_mem, rfl⟩
  rw [eq_top_iff]; intro w _
  let wV := w.ofLp (Sum.inl 0); let wU := w.ofLp (Sum.inr 0)
  have hw_eq : w = ((wU - ε * wV) / σ) • L₀ z + ((ε / σ) * wV) • L₁ z := by
    rw [show L₁ z = _ from lieBracket_fhn ε γ β s σ z t]; ext (l | r)
    · fin_cases l; simp [L₀, V, wV]; field_simp [hε, hσ]
    · fin_cases r; simp [L₀, V, wV, wU]; field_simp [hσ]; ring
  rw [hw_eq]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hL₀_in) (Submodule.smul_mem _ _ hL₁_in)

/-- Global-in-space weak Hörmander condition for FHN whenever $\varepsilon \neq 0$ and
$\sigma \neq 0$. -/
theorem satisfiesWeakHormanderOnTime_fhn {ε : ℝ} (hε : ε ≠ 0) (γ β s : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (t : ℝ) : SatisfiesWeakHormanderOnTime (fhnDrift ε γ β s) (fhnDiffB σ) t :=
  fun z ↦ ⟨1, iteratedBracketSpanAt_fhn_one hε γ β s hσ z t⟩

/-- Pointwise `IsHypoellipticSplitSDE` for FHN whenever $\varepsilon \neq 0$ and $\sigma \neq 0$. -/
theorem isHypoellipticSplitSDE_fhn {ε : ℝ} (hε : ε ≠ 0) (γ β s : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (t : ℝ) :
    IsHypoellipticSplitSDE (fhnDrift ε γ β s) (fhnDiffB σ) z t :=
  ⟨Nat.zero_lt_one, isUnit_matrix_fin_one hσ, 1, iteratedBracketSpanAt_fhn_one hε γ β s hσ z t⟩

/-- Smooth bracket-generating `ProbabilityTheory.IsHormanderDiffusion` theorem for FHN whenever
$\varepsilon \neq 0$ and $\sigma \neq 0$. -/
theorem isHormanderDiffusion_fhn {ε : ℝ} (hε : ε ≠ 0) (γ β s : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (t : ℝ) :
    ProbabilityTheory.IsHormanderDiffusion
      (fun x ↦ fhnDrift ε γ β s x t) (fun j x ↦ splitDiffusionCol (fhnDiffB σ) j x t) where
  contDiff_drift := contDiff_fhnDrift ε γ β s t
  contDiff_diffusion j := contDiff_fhnDiffusionCol σ j t
  hormander := satisfiesWeakHormanderOnTime_fhn hε γ β s hσ t

/-- Exact smooth-to-rough partial derivative $\partial g_{\varepsilon, s} / \partial U =
-1 / \varepsilon$ of FHN. -/
@[simp, grind =]
theorem smoothPartialU_fhn (ε s : ℝ) (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (t : ℝ) :
    smoothPartialU (fhnSmoothDrift ε s) 0 0 z t = -1 / ε := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  rw [smoothPartialU_apply]
  have hfun : (fun u : EuclideanSpace ℝ (Fin 1) ↦
      (fhnSmoothDrift ε s (smoothPart z) u t).ofLp 0) =
      fun u ↦ (-1 / ε) * p0 u + (1 / ε) * ((smoothPart z).ofLp 0 -
        (smoothPart z).ofLp 0 ^ 3 + s) := by ext u; simp [p0]; ring
  rw [hfun, ((p0.hasFDerivAt.const_mul (-1 / ε)).add_const _).fderiv]; simp [p0]

/-- Non-vanishing $\partial g_{\varepsilon, s} / \partial U \neq 0$ for $\varepsilon \neq 0$. -/
theorem smoothPartialU_fhn_ne_zero {ε : ℝ} (hε : ε ≠ 0) (s : ℝ)
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (t : ℝ) :
    smoothPartialU (fhnSmoothDrift ε s) 0 0 z t ≠ 0 := by
  rw [smoothPartialU_fhn]; exact div_ne_zero (by norm_num) hε

/-- For $\varepsilon \neq 0$, `q = []` is the unique minimal connexity sequence of FHN. -/
theorem isUniqueMinimalConnexitySeq_fhn {ε : ℝ} (hε : ε ≠ 0) (s : ℝ)
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (t : ℝ) :
    IsUniqueMinimalConnexitySeq (fhnSmoothDrift ε s) z t 0 [] :=
  ⟨⟨0, by simpa using smoothPartialU_fhn_ne_zero hε s z t⟩, fun q' _ hlen _ ↦
    List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)⟩

/-- One-step Euler--Maruyama sensitivity
$\partial \tilde V_{0, i+1} / \partial \tilde U_{0, i} = -\Delta / \varepsilon$ of FHN for
$\varepsilon \neq 0$. -/
theorem emSmoothPartialRough_fhn_one (Δ : ℝ) {ε : ℝ} (hε : ε ≠ 0) (γ β s σ : ℝ) (t : ℕ → ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin 1)) (i : ℕ) (z_i : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    emSmoothPartialRough Δ (fhnSmoothDrift ε s) (fhnRoughDrift γ β) (fhnDiffB σ)
      t u i 1 0 0 z_i = -Δ / ε := by
  have hReg : ∀ r ≤ ([] : List (Fin 1)).length,
      DifferentiableAt ℝ (fun x ↦ splitDrift (fhnSmoothDrift ε s) (fhnRoughDrift γ β) x
        (t (i + r))) (eulerMaruyamaRolloutFrom Δ (fhnDrift ε γ β s) (fhnDiffB σ) t u i z_i r) ∧
      DifferentiableAt ℝ (fun x ↦ fhnDiffB σ x (t (i + r)))
        (eulerMaruyamaRolloutFrom Δ (fhnDrift ε γ β s) (fhnDiffB σ) t u i z_i r) := fun r _ ↦
    ⟨(contDiff_fhnDrift (n := 1) ε γ β s (t (i + r))).differentiable one_ne_zero _,
      differentiableAt_const _⟩
  have hDich : HasStepJacobianDichotomy (fhnSmoothDrift ε s) t
      (eulerMaruyamaRolloutFrom Δ (fhnDrift ε γ β s) (fhnDiffB σ) t u i z_i) i
      ([] : List (Fin 1)).length := by
    refine ⟨fun r hr _ _ ↦ ?_, fun r hr _ _ ↦ ?_⟩ <;>
      · obtain rfl := Nat.eq_zero_of_le_zero hr; simp
  have heq := emSmoothPartialRough_eq_pow_mul_steppedConnexityProd (Δ := Δ)
    (h := fhnRoughDrift γ β) (B := fhnDiffB σ) (u := u)
    (isUniqueMinimalConnexitySeq_fhn hε s z_i (t i)) hReg hDich 0
  simp only [List.length_nil, Nat.zero_add, pow_one, steppedConnexityProd_nil,
    eulerMaruyamaRolloutFrom_zero, smoothPartialU_fhn] at heq
  rw [heq]; ring

/-- Non-vanishing one-step sensitivity $-\Delta / \varepsilon \neq 0$ when $\Delta > 0$ and
$\varepsilon \neq 0$. -/
theorem emSmoothPartialRough_fhn_one_ne_zero {Δ : ℝ} (hΔ : 0 < Δ) {ε : ℝ} (hε : ε ≠ 0)
    (γ β s σ : ℝ) (t : ℕ → ℝ) (u : ℕ → EuclideanSpace ℝ (Fin 1)) (i : ℕ)
    (z_i : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    emSmoothPartialRough Δ (fhnSmoothDrift ε s) (fhnRoughDrift γ β) (fhnDiffB σ)
      t u i 1 0 0 z_i ≠ 0 := by
  rw [emSmoothPartialRough_fhn_one Δ hε]; exact div_ne_zero (neg_ne_zero.mpr hΔ.ne') hε

/-- Uniform Riccati initial-state observability `E₀.PosDef` for FHN along **every** frozen
trajectory `Z_prev` whenever $w > 0$, $\Delta > 0$, $\varepsilon \neq 0$, and $n \ge 1$. -/
theorem posDef_riccatiMatE_zero_fhn {w Δ : ℝ} (hw : 0 < w) (hΔ : 0 < Δ) {ε : ℝ} (hε : ε ≠ 0)
    (γ σ : ℝ) {n : ℕ} (hn : 1 ≤ n) (t : ℕ → ℝ)
    (Z_prev : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    (riccatiMatE w Δ (pseudoLinearTransMat Δ (fhnPseudoLinearA ε γ) t Z_prev)
      (pseudoLinearDiffMat (fun z τ ↦ splitDiffusionMat (fhnDiffB σ) z τ) t Z_prev)
      fhnObsMat n 0).PosDef := by
  rw [posDef_riccatiMatE_zero_iff hw hΔ.le]; intro z hobs
  have hzV : z (Sum.inl 0) = 0 := by
    simpa [tvTransitionProd_zero] using congr_fun (hobs 0 (Nat.zero_le n)) 0
  have hzU : z (Sum.inr 0) = 0 := by
    have h1 := congr_fun (hobs 1 hn) 0
    simp only [tvTransitionProd_succ, tvTransitionProd_zero, Matrix.mul_one,
      fhnObsMat_mulVec_apply, Pi.zero_apply] at h1
    simp only [pseudoLinearTransMat_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fin.sum_univ_one, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      reduceCtorEq, ↓reduceIte, fhnPseudoLinearA_inl_inr, hzV, mul_zero, zero_add] at h1
    exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hΔ.ne' (div_ne_zero (by norm_num) hε))
  ext (l | r) <;> [fin_cases l; fin_cases r] <;> [exact hzV; exact hzU]

/-- Strict positive definiteness of `E₀` at every iteration $l \in \mathbb{N}$ of
`nonlinearPredictorProfiledIter` on FHN when $w, \Delta > 0$, $\varepsilon \neq 0$, $n \ge 1$. -/
theorem posDef_riccatiMatE_zero_fhn_profiledIter {w Δ : ℝ} (hw : 0 < w) (hΔ : 0 < Δ) {ε : ℝ}
    (hε : ε ≠ 0) (γ σ : ℝ) (r : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
    (Y : ℕ → EuclideanSpace ℝ (Fin 1)) (t : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (zInit : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (l : ℕ) :
    let Z_prev := nonlinearPredictorProfiledIter w Δ (fhnPseudoLinearA ε γ) r
      (fun z τ ↦ splitDiffusionMat (fhnDiffB σ) z τ) fhnObsMat Y t n zInit l
    (riccatiMatE w Δ (pseudoLinearTransMat Δ (fhnPseudoLinearA ε γ) t Z_prev)
      (pseudoLinearDiffMat (fun z τ ↦ splitDiffusionMat (fhnDiffB σ) z τ) t Z_prev)
      fhnObsMat n 0).PosDef :=
  posDef_riccatiMatE_zero_fhn hw hΔ hε γ σ hn t _

end FitzHughNagumoModel

/-! ### Synaptic-Conductance Neuronal Model -/

section SynapticConductanceModel

/-- Biophysical parameter bundle for the synaptic-conductance neuronal SDE. -/
@[ext]
structure SynapticParams where
  /-- Total membrane capacitance $C_c$. -/
  Cc : ℝ
  /-- Leak conductance $G_L$. -/
  «GL» : ℝ
  /-- Leak reversal potential $V_L$. -/
  VL : ℝ
  /-- Excitatory synaptic reversal potential $V_E$. -/
  VE : ℝ
  /-- Inhibitory synaptic reversal potential $V_I$. -/
  VI : ℝ
  /-- Injected current $I_{\mathrm{inj}}$. -/
  Iinj : ℝ
  /-- Excitatory conductance relaxation time constant $\tau_E$. -/
  τE : ℝ
  /-- Inhibitory conductance relaxation time constant $\tau_I$. -/
  τI : ℝ
  /-- Mean excitatory conductance $g_E$. -/
  gE : ℝ
  /-- Mean inhibitory conductance $g_I$. -/
  gI : ℝ
  /-- Excitatory diffusion amplitude $\sigma_E$. -/
  σE : ℝ
  /-- Inhibitory diffusion amplitude $\sigma_I$. -/
  σI : ℝ

/-- Smooth membrane-voltage drift $g_p(V, (G_E, G_I), t)$ of the synaptic-conductance model. -/
@[expose] noncomputable def synapticSmoothDrift (p : SynapticParams) (v : EuclideanSpace ℝ (Fin 1))
    (u : EuclideanSpace ℝ (Fin 2)) (_t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![(-p.GL * (v.ofLp 0 - p.VL) - u.ofLp 0 * (v.ofLp 0 - p.VE) -
    u.ofLp 1 * (v.ofLp 0 - p.VI) + p.Iinj) / p.Cc]
/-- Function-level definitional formula for `synapticSmoothDrift`. -/
lemma synapticSmoothDrift_def (p : SynapticParams) : synapticSmoothDrift p = fun v u _t ↦
    WithLp.toLp 2 ![(-p.GL * (v.ofLp 0 - p.VL) - u.ofLp 0 * (v.ofLp 0 - p.VE) -
      u.ofLp 1 * (v.ofLp 0 - p.VI) + p.Iinj) / p.Cc] := rfl
/-- Coordinate evaluation of `synapticSmoothDrift`. -/
@[simp, grind =] lemma synapticSmoothDrift_apply (p : SynapticParams)
    (v : EuclideanSpace ℝ (Fin 1)) (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (l : Fin 1) :
    (synapticSmoothDrift p v u t).ofLp l =
      (-p.GL * (v.ofLp 0 - p.VL) - u.ofLp 0 * (v.ofLp 0 - p.VE) -
        u.ofLp 1 * (v.ofLp 0 - p.VI) + p.Iinj) / p.Cc := by fin_cases l; rfl

/-- Rough conductance drift $h_p(V, (G_E, G_I), t)$ of the synaptic-conductance model. -/
@[expose] noncomputable def synapticRoughDrift (p : SynapticParams) (_v : EuclideanSpace ℝ (Fin 1))
    (u : EuclideanSpace ℝ (Fin 2)) (_t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(1 / p.τE) * (u.ofLp 0 - p.gE), -(1 / p.τI) * (u.ofLp 1 - p.gI)]
/-- Function-level definitional formula for `synapticRoughDrift`. -/
lemma synapticRoughDrift_def (p : SynapticParams) : synapticRoughDrift p = fun _v u _t ↦
    WithLp.toLp 2 ![-(1 / p.τE) * (u.ofLp 0 - p.gE), -(1 / p.τI) * (u.ofLp 1 - p.gI)] := rfl
/-- Excitatory rough coordinate of `synapticRoughDrift`. -/
@[simp, grind =] lemma synapticRoughDrift_apply_zero (p : SynapticParams)
    (v : EuclideanSpace ℝ (Fin 1)) (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (synapticRoughDrift p v u t).ofLp 0 = -(1 / p.τE) * (u.ofLp 0 - p.gE) := rfl
/-- Inhibitory rough coordinate of `synapticRoughDrift`. -/
@[simp, grind =] lemma synapticRoughDrift_apply_one (p : SynapticParams)
    (v : EuclideanSpace ℝ (Fin 1)) (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (synapticRoughDrift p v u t).ofLp 1 = -(1 / p.τI) * (u.ofLp 1 - p.gI) := rfl

/-- Full split drift $f_p(Z, t)$ of the synaptic-conductance SDE on `Fin 1 ⊕ Fin 2`. -/
@[expose] noncomputable def synapticDrift (p : SynapticParams) :
    EuclideanSpace ℝ (Fin 1 ⊕ Fin 2) → ℝ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 2) :=
  splitDrift (synapticSmoothDrift p) (synapticRoughDrift p)
/-- Function-level definitional formula for `synapticDrift`. -/
lemma synapticDrift_def (p : SynapticParams) :
    synapticDrift p = splitDrift (synapticSmoothDrift p) (synapticRoughDrift p) := rfl
/-- Smooth membrane-voltage coordinate of `synapticDrift`. -/
@[simp, grind =] lemma synapticDrift_apply_inl (p : SynapticParams)
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)) (t : ℝ) (l : Fin 1) :
    (synapticDrift p z t).ofLp (Sum.inl l) =
      (-p.GL * (z.ofLp (Sum.inl 0) - p.VL) - z.ofLp (Sum.inr 0) * (z.ofLp (Sum.inl 0) - p.VE) -
        z.ofLp (Sum.inr 1) * (z.ofLp (Sum.inl 0) - p.VI) + p.Iinj) / p.Cc := by fin_cases l; rfl
/-- Excitatory rough coordinate of `synapticDrift`. -/
@[simp, grind =] lemma synapticDrift_apply_inr_zero (p : SynapticParams)
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)) (t : ℝ) :
    (synapticDrift p z t).ofLp (Sum.inr 0) = -(1 / p.τE) * (z.ofLp (Sum.inr 0) - p.gE) := rfl
/-- Inhibitory rough coordinate of `synapticDrift`. -/
@[simp, grind =] lemma synapticDrift_apply_inr_one (p : SynapticParams)
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)) (t : ℝ) :
    (synapticDrift p z t).ofLp (Sum.inr 1) = -(1 / p.τI) * (z.ofLp (Sum.inr 1) - p.gI) := rfl

/-- Diagonal $2 \times 2$ square-root diffusion matrix
$B_p(Z, t) = \mathrm{diag}(\sigma_E \sqrt{G_E},\, \sigma_I \sqrt{G_I})$. -/
@[expose] noncomputable def synapticDiffB (p : SynapticParams)
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)) (_t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![p.σE * Real.sqrt ((roughPart z).ofLp 0),
    p.σI * Real.sqrt ((roughPart z).ofLp 1)]
/-- Function-level definitional formula for `synapticDiffB`. -/
lemma synapticDiffB_def (p : SynapticParams) : synapticDiffB p = fun z _t ↦ Matrix.diagonal
    ![p.σE * Real.sqrt ((roughPart z).ofLp 0), p.σI * Real.sqrt ((roughPart z).ofLp 1)] := rfl
/-- Entry evaluation of `synapticDiffB`. -/
@[simp, grind =] lemma synapticDiffB_apply (p : SynapticParams)
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)) (t : ℝ) (i j : Fin 2) :
    synapticDiffB p z t i j =
      if i = j then
        if i = 0 then p.σE * Real.sqrt (z.ofLp (Sum.inr 0))
        else p.σI * Real.sqrt (z.ofLp (Sum.inr 1))
      else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- State-dependent $3 \times 3$ pseudo-linear drift matrix $A_p(Z, t)$ on `Fin 1 ⊕ Fin 2`. -/
@[expose] noncomputable def synapticPseudoLinearA (p : SynapticParams)
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)) (_t : ℝ) : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ -p.GL / p.Cc)
    (Matrix.of fun _ (j : Fin 2) ↦
      if j = 0 then -(z.ofLp (Sum.inl 0) - p.VE) / p.Cc
      else -(z.ofLp (Sum.inl 0) - p.VI) / p.Cc)
    0 (Matrix.diagonal ![-1 / p.τE, -1 / p.τI])
/-- Function-level definitional formula for `synapticPseudoLinearA`. -/
lemma synapticPseudoLinearA_def (p : SynapticParams) :
    synapticPseudoLinearA p = fun z _t ↦ Matrix.fromBlocks
      (Matrix.of fun _ _ : Fin 1 ↦ -p.GL / p.Cc)
      (Matrix.of fun _ (j : Fin 2) ↦
        if j = 0 then -(z.ofLp (Sum.inl 0) - p.VE) / p.Cc
        else -(z.ofLp (Sum.inl 0) - p.VI) / p.Cc)
      0 (Matrix.diagonal ![-1 / p.τE, -1 / p.τI]) := rfl
/-- Smooth-smooth entry of `synapticPseudoLinearA`. -/
@[simp, grind =] lemma synapticPseudoLinearA_inl_inl (p : SynapticParams)
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)) (t : ℝ) (l q : Fin 1) :
    synapticPseudoLinearA p z t (Sum.inl l) (Sum.inl q) = -p.GL / p.Cc := rfl
/-- Smooth-rough entry of `synapticPseudoLinearA`. -/
@[simp, grind =] lemma synapticPseudoLinearA_inl_inr (p : SynapticParams)
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)) (t : ℝ) (l : Fin 1) (j : Fin 2) :
    synapticPseudoLinearA p z t (Sum.inl l) (Sum.inr j) =
      if j = 0 then -(z.ofLp (Sum.inl 0) - p.VE) / p.Cc
      else -(z.ofLp (Sum.inl 0) - p.VI) / p.Cc := rfl
/-- Rough-smooth entry of `synapticPseudoLinearA`. -/
@[simp, grind =] lemma synapticPseudoLinearA_inr_inl (p : SynapticParams)
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)) (t : ℝ) (r : Fin 2) (q : Fin 1) :
    synapticPseudoLinearA p z t (Sum.inr r) (Sum.inl q) = 0 := rfl
/-- Rough-rough entry of `synapticPseudoLinearA`. -/
@[simp, grind =] lemma synapticPseudoLinearA_inr_inr (p : SynapticParams)
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)) (t : ℝ) (r j : Fin 2) :
    synapticPseudoLinearA p z t (Sum.inr r) (Sum.inr j) =
      if r = j then (if r = 0 then -1 / p.τE else -1 / p.τI) else 0 := by
  fin_cases r <;> fin_cases j <;> rfl

/-- Affine residual vector $r_p(t) = ((G_L V_L + I_{\mathrm{inj}})/C_c,\, g_E/\tau_E,\,
g_I/\tau_I)^T$ of the synaptic-conductance model. -/
@[expose] noncomputable def synapticResidual (p : SynapticParams) (_t : ℝ) :
    EuclideanSpace ℝ (Fin 1 ⊕ Fin 2) :=
  joinState (WithLp.toLp 2 ![(p.GL * p.VL + p.Iinj) / p.Cc])
    (WithLp.toLp 2 ![p.gE / p.τE, p.gI / p.τI])
/-- Function-level definitional formula for `synapticResidual`. -/
lemma synapticResidual_def (p : SynapticParams) : synapticResidual p = fun _t ↦
    joinState (WithLp.toLp 2 ![(p.GL * p.VL + p.Iinj) / p.Cc])
      (WithLp.toLp 2 ![p.gE / p.τE, p.gI / p.τI]) := rfl
/-- Smooth coordinate of `synapticResidual`. -/
@[simp, grind =] lemma synapticResidual_apply_inl (p : SynapticParams) (t : ℝ) (l : Fin 1) :
    (synapticResidual p t).ofLp (Sum.inl l) = (p.GL * p.VL + p.Iinj) / p.Cc := by fin_cases l; rfl
/-- Excitatory rough coordinate of `synapticResidual`. -/
@[simp, grind =] lemma synapticResidual_apply_inr_zero (p : SynapticParams) (t : ℝ) :
    (synapticResidual p t).ofLp (Sum.inr 0) = p.gE / p.τE := rfl
/-- Inhibitory rough coordinate of `synapticResidual`. -/
@[simp, grind =] lemma synapticResidual_apply_inr_one (p : SynapticParams) (t : ℝ) :
    (synapticResidual p t).ofLp (Sum.inr 1) = p.gI / p.τI := rfl

/-- Partial observation matrix $C = (1, 0, 0)$ observing only $V$ in the synaptic model. -/
@[expose] def synapticObsMat : Matrix (Fin 1) (Fin 1 ⊕ Fin 2) ℝ := Matrix.fromCols 1 0
/-- Definitional formula for `synapticObsMat`. -/
lemma synapticObsMat_def : synapticObsMat = Matrix.fromCols (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 := rfl
/-- Smooth-column entry of `synapticObsMat`. -/
@[simp, grind =] lemma synapticObsMat_inl (i l : Fin 1) : synapticObsMat i (Sum.inl l) = 1 := by
  fin_cases i; fin_cases l; rfl
/-- Rough-column entry of `synapticObsMat`. -/
@[simp, grind =] lemma synapticObsMat_inr (i : Fin 1) (j : Fin 2) :
    synapticObsMat i (Sum.inr j) = 0 := rfl
/-- Action of `synapticObsMat *ᵥ z` extracts $V$. -/
@[simp, grind =] lemma synapticObsMat_mulVec_apply (z : Fin 1 ⊕ Fin 2 → ℝ) (i : Fin 1) :
    (synapticObsMat *ᵥ z) i = z (Sum.inl 0) := by
  fin_cases i; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Open positive-conductance state domain $\{z \mid G_E > 0 \text{ and } G_I > 0\}$. -/
@[expose] def positiveConductanceSet : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)) :=
  {z | 0 < (roughPart z).ofLp 0 ∧ 0 < (roughPart z).ofLp 1}
/-- Definitional set formula for `positiveConductanceSet`. -/
lemma positiveConductanceSet_def :
    positiveConductanceSet = {z | 0 < (roughPart z).ofLp 0 ∧ 0 < (roughPart z).ofLp 1} := rfl
/-- Membership characterization of `positiveConductanceSet`. -/
@[simp, grind =] lemma mem_positiveConductanceSet_iff (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)) :
    z ∈ positiveConductanceSet ↔ 0 < z.ofLp (Sum.inr 0) ∧ 0 < z.ofLp (Sum.inr 1) := Iff.rfl

/-- The positive-conductance domain `positiveConductanceSet` is open. -/
theorem isOpen_positiveConductanceSet : IsOpen positiveConductanceSet :=
  (isOpen_lt continuous_const (EuclideanSpace.proj (Sum.inr 0)).continuous).inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (Sum.inr 1)).continuous)

/-- Unconditional pseudo-linear decomposition $A_p(Z, t) Z + r_p(t) = f_p(Z, t)$. -/
theorem isPseudoLinearDecomp_synaptic (p : SynapticParams) :
    IsPseudoLinearDecomp (synapticDrift p) (synapticPseudoLinearA p) (synapticResidual p) := by
  intro z t; rw [synapticDrift_def p]; ext (l | r)
  · fin_cases l
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
    ring
  · fin_cases r <;>
      · simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]; ring

/-- Exact orthogonality $C \Gamma_\sigma = (0, 0)$ for the synaptic-conductance model. -/
@[simp, grind =] theorem synapticObsMat_mul_splitDiffusionMat (p : SynapticParams)
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)) (t : ℝ) :
    synapticObsMat * splitDiffusionMat (synapticDiffB p) z t = 0 := by
  ext i j; fin_cases i; fin_cases j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-- Smooth-to-rough partial derivatives of `synapticSmoothDrift p`:
`-(V - V_E) / C_c` at `j = 0` and `-(V - V_I) / C_c` at `j = 1`. -/
@[simp, grind =]
theorem smoothPartialU_synaptic (p : SynapticParams) (l : Fin 1) (j : Fin 2)
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)) (t : ℝ) :
    smoothPartialU (synapticSmoothDrift p) l j z t =
      if j = 0 then -((smoothPart z).ofLp 0 - p.VE) / p.Cc
      else -((smoothPart z).ofLp 0 - p.VI) / p.Cc := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let V := (smoothPart z).ofLp 0
  rw [smoothPartialU_apply, Fin.eq_zero l]
  have hfun : (fun u : EuclideanSpace ℝ (Fin 2) ↦
      (synapticSmoothDrift p (smoothPart z) u t).ofLp 0) =
      fun u ↦ (-(V - p.VE) / p.Cc) * p0 u + (-(V - p.VI) / p.Cc) * p1 u +
        (-p.GL * (V - p.VL) + p.Iinj) / p.Cc := by ext u; simp [p0, p1, V]; ring
  have hf : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦
      (-(V - p.VE) / p.Cc) * p0 u + (-(V - p.VI) / p.Cc) * p1 u +
        (-p.GL * (V - p.VL) + p.Iinj) / p.Cc)
      ((-(V - p.VE) / p.Cc) • p0 + (-(V - p.VI) / p.Cc) • p1) (roughPart z) :=
    ((p0.hasFDerivAt.const_mul (-(V - p.VE) / p.Cc)).add
      (p1.hasFDerivAt.const_mul (-(V - p.VI) / p.Cc))).add_const _
  rw [hfun, hf.fderiv]; fin_cases j <;> simp [p0, p1, V]

/-- Excitatory partial derivative $\partial g_p / \partial G_E = -(V - V_E) / C_c$. -/
theorem smoothPartialU_synaptic_zero (p : SynapticParams)
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)) (t : ℝ) :
    smoothPartialU (synapticSmoothDrift p) 0 0 z t = -((smoothPart z).ofLp 0 - p.VE) / p.Cc := by
  simp [smoothPartialU_synaptic p]

/-- Inhibitory partial derivative $\partial g_p / \partial G_I = -(V - V_I) / C_c$. -/
theorem smoothPartialU_synaptic_one (p : SynapticParams)
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)) (t : ℝ) :
    smoothPartialU (synapticSmoothDrift p) 0 1 z t = -((smoothPart z).ofLp 0 - p.VI) / p.Cc := by
  simp [smoothPartialU_synaptic p]

/-- Everywhere full row rank ($1$) of $\partial g_p / \partial (G_E, G_I)$ when $C_c \neq 0$ and
$V_E \neq V_I$, with no restriction on $V$. -/
theorem exists_smoothPartialU_synaptic_ne_zero {p : SynapticParams} (hCc : p.Cc ≠ 0)
    (hVEI : p.VE ≠ p.VI) (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)) (t : ℝ) :
    ∃ j : Fin 2, smoothPartialU (synapticSmoothDrift p) 0 j z t ≠ 0 := by
  by_cases hVE : (smoothPart z).ofLp 0 - p.VE = 0
  · refine ⟨1, ?_⟩
    rw [smoothPartialU_synaptic_one]
    exact div_ne_zero (neg_ne_zero.mpr fun h0 ↦ hVEI (by linarith)) hCc
  · exact ⟨0, by rw [smoothPartialU_synaptic_zero]; exact div_ne_zero (neg_ne_zero.mpr hVE) hCc⟩

/-- Whenever $C_c \neq 0$ and $V_E \neq V_I$, `q = []` ($m_0 = 0$) is the unique minimal connexity
sequence of `synapticSmoothDrift p` at every $(z, t)$. -/
theorem isUniqueMinimalConnexitySeq_synaptic {p : SynapticParams} (hCc : p.Cc ≠ 0)
    (hVEI : p.VE ≠ p.VI) (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)) (t : ℝ) :
    IsUniqueMinimalConnexitySeq (synapticSmoothDrift p) z t 0 [] := by
  obtain ⟨j, hj⟩ := exists_smoothPartialU_synaptic_ne_zero hCc hVEI z t
  exact ⟨⟨j, by simpa using hj⟩, fun q' _ hlen _ ↦
    List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)⟩

/-- Non-vanishing $1 \times 2$ interaction row $C A_p(z', t') \Gamma_p(z, t) \neq 0$ on
`positiveConductanceSet` whenever $C_c \neq 0$, $V_E \neq V_I$, $\sigma_E \neq 0$, and
$\sigma_I \neq 0$. -/
theorem synapticObsMat_mul_pseudoLinearA_mul_splitDiffusionMat_ne_zero {p : SynapticParams}
    (hCc : p.Cc ≠ 0) (hVEI : p.VE ≠ p.VI) (hσE : p.σE ≠ 0) (hσI : p.σI ≠ 0)
    (z' : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)) {z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)}
    (hz : z ∈ positiveConductanceSet) (t' t : ℝ) :
    synapticObsMat * synapticPseudoLinearA p z' t' * splitDiffusionMat (synapticDiffB p) z t ≠
      0 := by
  rw [mem_positiveConductanceSet_iff] at hz
  rcases hz with ⟨hGE, hGI⟩
  intro hzero
  by_cases hVE : z'.ofLp (Sum.inl 0) - p.VE = 0
  · have hVI : z'.ofLp (Sum.inl 0) - p.VI ≠ 0 := fun h0 ↦ hVEI (by linarith)
    have hentry := congr_fun (congr_fun hzero 0) 1
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two,
      synapticObsMat_inl, synapticObsMat_inr, one_mul, zero_mul, add_zero,
      synapticPseudoLinearA_inl_inr, Fin.isValue, one_ne_zero, ↓reduceIte,
      splitDiffusionMat_inl, splitDiffusionMat_inr, synapticDiffB_apply, zero_ne_one, mul_zero,
      zero_add, Matrix.zero_apply] at hentry
    exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hVI) hCc)
      (mul_ne_zero hσI (Real.sqrt_pos.mpr hGI).ne') hentry
  · have hentry := congr_fun (congr_fun hzero 0) 0
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two,
      synapticObsMat_inl, synapticObsMat_inr, one_mul, zero_mul, add_zero,
      synapticPseudoLinearA_inl_inr, Fin.isValue, ↓reduceIte,
      splitDiffusionMat_inl, splitDiffusionMat_inr, synapticDiffB_apply, one_ne_zero, mul_zero,
      zero_add, Matrix.zero_apply] at hentry
    exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hVE) hCc)
      (mul_ne_zero hσE (Real.sqrt_pos.mpr hGE).ne') hentry

private lemma synapticDrift_eq_basis (p : SynapticParams) (t : ℝ) :
    (fun x ↦ synapticDrift p x t) = fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2) ↦
      ((-p.GL * (EuclideanSpace.proj (Sum.inl 0) x - p.VL) -
        EuclideanSpace.proj (Sum.inr 0) x * (EuclideanSpace.proj (Sum.inl 0) x - p.VE) -
        EuclideanSpace.proj (Sum.inr 1) x * (EuclideanSpace.proj (Sum.inl 0) x - p.VI) + p.Iinj) /
          p.Cc) •
        (EuclideanSpace.single (Sum.inl 0) 1 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)) +
      (-(1 / p.τE) * (EuclideanSpace.proj (Sum.inr 0) x - p.gE)) •
        (EuclideanSpace.single (Sum.inr 0) 1 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)) +
      (-(1 / p.τI) * (EuclideanSpace.proj (Sum.inr 1) x - p.gI)) •
        (EuclideanSpace.single (Sum.inr 1) 1 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)) := by
  ext x (l | r); · fin_cases l; simp
  · fin_cases r <;> simp

/-- Smoothness ($C^n$) of `x ↦ synapticDrift p x t` on `EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)`. -/
theorem contDiff_synapticDrift (p : SynapticParams) (t : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x ↦ synapticDrift p x t) := by
  let pV : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (Sum.inl 0)
  let pGE : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (Sum.inr 0)
  let pGI : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (Sum.inr 1)
  rw [synapticDrift_eq_basis p t]
  have hV : ContDiff ℝ n (fun x ↦
      (-p.GL * (pV x - p.VL) - pGE x * (pV x - p.VE) - pGI x * (pV x - p.VI) + p.Iinj) / p.Cc) :=
    (((((contDiff_const.mul (pV.contDiff.sub contDiff_const)).sub
      (pGE.contDiff.mul (pV.contDiff.sub contDiff_const))).sub
      (pGI.contDiff.mul (pV.contDiff.sub contDiff_const))).add contDiff_const)).div_const p.Cc
  have hGE : ContDiff ℝ n (fun x ↦ -(1 / p.τE) * (pGE x - p.gE)) :=
    contDiff_const.mul (pGE.contDiff.sub contDiff_const)
  have hGI : ContDiff ℝ n (fun x ↦ -(1 / p.τI) * (pGI x - p.gI)) :=
    contDiff_const.mul (pGI.contDiff.sub contDiff_const)
  exact ((hV.smul contDiff_const).add (hGE.smul contDiff_const)).add (hGI.smul contDiff_const)

/-- Excitatory diffusion column $L_{0,0}(z) = (0, \sigma_E \sqrt{G_E}, 0)^T$. -/
theorem synapticDiffusionCol_zero (p : SynapticParams) (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2))
    (t : ℝ) : splitDiffusionCol (synapticDiffB p) 0 z t =
      joinState 0 (WithLp.toLp 2 ![p.σE * Real.sqrt ((roughPart z).ofLp 0), 0]) := by
  rw [synapticDiffB_def p]; ext (l | r); · fin_cases l; simp
  · fin_cases r <;> simp

/-- Inhibitory diffusion column $L_{0,1}(z) = (0, 0, \sigma_I \sqrt{G_I})^T$. -/
theorem synapticDiffusionCol_one (p : SynapticParams) (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2))
    (t : ℝ) : splitDiffusionCol (synapticDiffB p) 1 z t =
      joinState 0 (WithLp.toLp 2 ![0, p.σI * Real.sqrt ((roughPart z).ofLp 1)]) := by
  rw [synapticDiffB_def p]; ext (l | r); · fin_cases l; simp
  · fin_cases r <;> simp

private lemma lieBracket_synaptic_inl_aux (p : SynapticParams) (j : Fin 2)
    {z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)} (hz : z ∈ positiveConductanceSet) (t : ℝ) :
    (VectorField.lieBracket ℝ (fun x ↦ synapticDrift p x t)
        (fun x ↦ splitDiffusionCol (synapticDiffB p) j x t) z).ofLp (Sum.inl 0) =
      -smoothPartialU (synapticSmoothDrift p) 0 j z t *
        synapticDiffB p z t j j := by
  let pj : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (Sum.inr j)
  let ej : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2) := EuclideanSpace.single (Sum.inr j) 1
  let amp : ℝ := if j = 0 then p.σE else p.σI
  have hpos : 0 < pj z := by fin_cases j <;> [exact hz.1; exact hz.2]
  have hL_eq : (fun x ↦ splitDiffusionCol (synapticDiffB p) j x t) =
      fun x ↦ (amp * Real.sqrt (pj x)) • ej := by
    ext x (l | r); · fin_cases l; simp [ej]
    · fin_cases r <;> fin_cases j <;> dsimp only [pj, ej, amp, Fin.zero_eta, Fin.mk_one] <;> simp
  have hDiffF : DifferentiableAt ℝ (fun x ↦ synapticDrift p x t) z :=
    (contDiff_synapticDrift (n := 1) p t).differentiable one_ne_zero z
  have hDiffL : DifferentiableAt ℝ (fun x ↦ splitDiffusionCol (synapticDiffB p) j x t) z := by
    rw [hL_eq]; exact ((pj.differentiableAt.sqrt hpos.ne').const_mul amp).smul_const ej
  rw [lieBracket_ofLp_eq_sum_fderiv hDiffF hDiffL (Sum.inl 0)]
  have hL_inl : (fun x ↦ (splitDiffusionCol (synapticDiffB p) j x t).ofLp (Sum.inl 0)) =
      fun _ ↦ (0 : ℝ) := funext fun _ ↦ rfl
  have hterm1 : ∑ m : Fin 1 ⊕ Fin 2,
      fderiv ℝ (fun x ↦ (splitDiffusionCol (synapticDiffB p) j x t).ofLp (Sum.inl 0)) z
        (EuclideanSpace.single m 1) * (synapticDrift p z t).ofLp m = 0 := by
    rw [hL_inl, (hasFDerivAt_const (0 : ℝ) z).fderiv]; simp
  have hterm2 : ∑ m : Fin 1 ⊕ Fin 2,
      fderiv ℝ (fun x ↦ (synapticDrift p x t).ofLp (Sum.inl 0)) z
        (EuclideanSpace.single m 1) * (splitDiffusionCol (synapticDiffB p) j z t).ofLp m =
      fderiv ℝ (fun x ↦ (synapticDrift p x t).ofLp (Sum.inl 0)) z
        (splitDiffusionCol (synapticDiffB p) j z t) := by
    conv_rhs => rw [euclidean_eq_sum_single_local (splitDiffusionCol (synapticDiffB p) j z t)]
    rw [map_sum]; exact Finset.sum_congr rfl fun m _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  rw [hterm1, hterm2, zero_sub, synapticDrift_def,
    fderiv_splitDrift_inl_apply hDiffF 0 (splitDiffusionCol (synapticDiffB p) j z t)]
  fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;>
    simp [splitDiffusionCol_apply]

/-- Smooth (`Sum.inl 0`) coordinate of $[f_p(\cdot, t), L_{0,0}](z)$ on `positiveConductanceSet`:
$([f_p, L_{0,0}](z))_V = \frac{V - V_E}{C_c} \sigma_E \sqrt{G_E}$. -/
theorem lieBracket_synaptic_zero_inl (p : SynapticParams)
    {z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)} (hz : z ∈ positiveConductanceSet) (t : ℝ) :
    (VectorField.lieBracket ℝ (fun x ↦ synapticDrift p x t)
        (fun x ↦ splitDiffusionCol (synapticDiffB p) 0 x t) z).ofLp (Sum.inl 0) =
      (((smoothPart z).ofLp 0 - p.VE) / p.Cc) * p.σE * Real.sqrt ((roughPart z).ofLp 0) := by
  rw [lieBracket_synaptic_inl_aux p 0 hz t]; simp; ring

/-- Smooth (`Sum.inl 0`) coordinate of $[f_p(\cdot, t), L_{0,1}](z)$ on `positiveConductanceSet`:
$([f_p, L_{0,1}](z))_V = \frac{V - V_I}{C_c} \sigma_I \sqrt{G_I}$. -/
theorem lieBracket_synaptic_one_inl (p : SynapticParams)
    {z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)} (hz : z ∈ positiveConductanceSet) (t : ℝ) :
    (VectorField.lieBracket ℝ (fun x ↦ synapticDrift p x t)
        (fun x ↦ splitDiffusionCol (synapticDiffB p) 1 x t) z).ofLp (Sum.inl 0) =
      (((smoothPart z).ofLp 0 - p.VI) / p.Cc) * p.σI * Real.sqrt ((roughPart z).ofLp 1) := by
  rw [lieBracket_synaptic_inl_aux p 1 hz t]; simp; ring

/-- Pointwise step-$1$ weak Hörmander spanning on `positiveConductanceSet` for the
synaptic-conductance model whenever $C_c \neq 0$, $V_E \neq V_I$, $\sigma_E \neq 0$, and
$\sigma_I \neq 0$. -/
theorem iteratedBracketSpanAt_synaptic_one {p : SynapticParams} (hCc : p.Cc ≠ 0)
    (hVEI : p.VE ≠ p.VI) (hσE : p.σE ≠ 0) (hσI : p.σI ≠ 0)
    {z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)} (hz : z ∈ positiveConductanceSet) (t : ℝ) :
    ProbabilityTheory.iteratedBracketSpanAt
      (fun x ↦ synapticDrift p x t) (fun j x ↦ splitDiffusionCol (synapticDiffB p) j x t) 1 z =
      ⊤ := by
  let F := fun x ↦ synapticDrift p x t
  let V := fun (j : Fin 2) x ↦ splitDiffusionCol (synapticDiffB p) j x t
  let S := ProbabilityTheory.iteratedBracketSpanAt F V 1 z
  let eV : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2) := EuclideanSpace.single (Sum.inl 0) 1
  let eGE : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2) := EuclideanSpace.single (Sum.inr 0) 1
  let eGI : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2) := EuclideanSpace.single (Sum.inr 1) 1
  have hsqE : Real.sqrt (z.ofLp (Sum.inr 0)) ≠ 0 := (Real.sqrt_pos.mpr hz.1).ne'
  have hsqI : Real.sqrt (z.ofLp (Sum.inr 1)) ≠ 0 := (Real.sqrt_pos.mpr hz.2).ne'
  have hVj_in : ∀ j : Fin 2, V j z ∈ S := fun j ↦
    Submodule.subset_span ⟨V j, ProbabilityTheory.iteratedBracketSet_mono F V (Nat.zero_le 1)
      ⟨j, rfl⟩, rfl⟩
  have heGE_in : eGE ∈ S := by
    have heq : (p.σE * Real.sqrt (z.ofLp (Sum.inr 0)))⁻¹ • V 0 z = eGE := by
      ext (l | r); · fin_cases l; simp [V, eGE]
      · fin_cases r
        · simp [V, eGE]; field_simp
        · simp [V, eGE]
    rw [← heq]; exact Submodule.smul_mem S _ (hVj_in 0)
  have heGI_in : eGI ∈ S := by
    have heq : (p.σI * Real.sqrt (z.ofLp (Sum.inr 1)))⁻¹ • V 1 z = eGI := by
      ext (l | r); · fin_cases l; simp [V, eGI]
      · fin_cases r
        · simp [V, eGI]
        · simp [V, eGI]; field_simp
    rw [← heq]; exact Submodule.smul_mem S _ (hVj_in 1)
  have heV_of_vec : ∀ W, W ∈ ProbabilityTheory.iteratedBracketSet F V 1 →
      (W z).ofLp (Sum.inl 0) ≠ 0 → eV ∈ S := by
    intro W hW hW0
    let u := W z - (W z).ofLp (Sum.inr 0) • eGE - (W z).ofLp (Sum.inr 1) • eGI
    have hu_in : u ∈ S := Submodule.sub_mem S
      (Submodule.sub_mem S (Submodule.subset_span ⟨W, hW, rfl⟩) (Submodule.smul_mem S _ heGE_in))
      (Submodule.smul_mem S _ heGI_in)
    have hu_eq : ((W z).ofLp (Sum.inl 0))⁻¹ • u = eV := by
      ext (l | r)
      · fin_cases l; simp [u, eV, eGE, eGI, inv_mul_cancel₀ hW0]
      · fin_cases r <;> simp [u, eV, eGE, eGI]
    rw [← hu_eq]; exact Submodule.smul_mem S _ hu_in
  have heV_in : eV ∈ S := by
    by_cases hVE : (smoothPart z).ofLp 0 - p.VE = 0
    · have hVI : (smoothPart z).ofLp 0 - p.VI ≠ 0 := fun h0 ↦ hVEI (by linarith)
      refine heV_of_vec (VectorField.lieBracket ℝ F (V 1)) (Or.inr ⟨V 1, ⟨1, rfl⟩, Or.inr rfl⟩) ?_
      rw [lieBracket_synaptic_one_inl p hz t]
      exact mul_ne_zero (mul_ne_zero (div_ne_zero hVI hCc) hσI) hsqI
    · refine heV_of_vec (VectorField.lieBracket ℝ F (V 0)) (Or.inr ⟨V 0, ⟨0, rfl⟩, Or.inr rfl⟩) ?_
      rw [lieBracket_synaptic_zero_inl p hz t]
      exact mul_ne_zero (mul_ne_zero (div_ne_zero hVE hCc) hσE) hsqE
  rw [eq_top_iff]; intro w _
  have hw_eq : w = w.ofLp (Sum.inl 0) • eV + w.ofLp (Sum.inr 0) • eGE +
      w.ofLp (Sum.inr 1) • eGI := by
    ext (l | r); · fin_cases l; simp [eV, eGE, eGI]
    · fin_cases r <;> simp [eV, eGE, eGI]
  rw [hw_eq]
  exact Submodule.add_mem S
    (Submodule.add_mem S (Submodule.smul_mem S _ heV_in) (Submodule.smul_mem S _ heGE_in))
    (Submodule.smul_mem S _ heGI_in)

/-- Pointwise weak Hörmander condition `SatisfiesWeakHormanderAt` on `positiveConductanceSet` for
the synaptic-conductance model whenever $C_c \neq 0$, $V_E \neq V_I$, $\sigma_E \neq 0$, and
$\sigma_I \neq 0$. -/
theorem satisfiesWeakHormanderAt_synaptic {p : SynapticParams} (hCc : p.Cc ≠ 0)
    (hVEI : p.VE ≠ p.VI) (hσE : p.σE ≠ 0) (hσI : p.σI ≠ 0)
    {z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)} (hz : z ∈ positiveConductanceSet) (t : ℝ) :
    SatisfiesWeakHormanderAt (synapticDrift p) (synapticDiffB p) z t :=
  ⟨1, iteratedBracketSpanAt_synaptic_one hCc hVEI hσE hσI hz t⟩

/-- Pointwise `IsHypoellipticSplitSDE` on `positiveConductanceSet` for the synaptic-conductance
model whenever $C_c \neq 0$, $V_E \neq V_I$, $\sigma_E \neq 0$, and $\sigma_I \neq 0$. -/
theorem isHypoellipticSplitSDE_synaptic {p : SynapticParams} (hCc : p.Cc ≠ 0)
    (hVEI : p.VE ≠ p.VI) (hσE : p.σE ≠ 0) (hσI : p.σI ≠ 0)
    {z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)} (hz : z ∈ positiveConductanceSet) (t : ℝ) :
    IsHypoellipticSplitSDE (synapticDrift p) (synapticDiffB p) z t := by
  refine ⟨Nat.zero_lt_one, ?_, satisfiesWeakHormanderAt_synaptic hCc hVEI hσE hσI hz t⟩
  rw [Matrix.isUnit_iff_isUnit_det, synapticDiffB, Matrix.det_diagonal, Fin.prod_univ_two]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero
    (mul_ne_zero hσE (Real.sqrt_pos.mpr hz.1).ne')
    (mul_ne_zero hσI (Real.sqrt_pos.mpr hz.2).ne'))

end SynapticConductanceModel

end Papers.arxiv_2108_05775
