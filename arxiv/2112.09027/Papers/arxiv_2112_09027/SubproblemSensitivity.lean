module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anirudh Subramanyam, Youngdae Kim, Michel
   Schanen, François Pacaud, Mihai Anitescu, "A Globally Convergent Distributed Jacobi Scheme
   for Block-Structured Nonconvex Constrained Optimization Problems", arXiv:2112.09027,
   https://arxiv.org/abs/2112.09027. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_09027.LocalBounds

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Subproblem Sensitivity (Lemma 9), Residual Convergence (Lemma 10), and Operator $R$ (Lemma 11)

Remaining intermediate local-convergence lemmas from `local_convergence.tex`
(Appendix B, Lemmas 9–11):

1. **Condensed iterate carrier $(D x, z, \lambda)$ & subproblem sensitivity (Lemma 9)**:
   `DiagVec`, `CondensedVec`, `BlockProblem.diagMap`, `BlockProblem.condensedState`, and
   `BlockEqProblem.exists_subproblem_sensitivity` (`\label{lemma:subproblem_sensitivity}`,
   `local_convergence.tex:163-169`).
2. **Convergence of perturbation residuals (Lemma 10)**:
   `BlockProblem.tendsto_perturbations_zero` (`\label{lemma:convergence_of_residuals}`,
   `local_convergence.tex:216-218`).
3. **Inner-product polarization and positive-definite operator $R$ (Lemma 11)**:
   `two_inner_eq_norm_add_sq_sub`, `two_inner_sub_eq_norm_sub_sq`, `weightedOpR`,
   `inner_weightedOpR_symm`, `inner_weightedOpR_bounds`, and
   `BlockProblem.sum_norm_sq_sub_coupling_eq_weightedOpR` (`\label{lemma:intermediate}`,
   `local_convergence.tex:227-244`).

## Formalization notes

In Lemma 9 (`local_convergence.tex:163-169`), the neighborhood radius $\varepsilon_5 > 0$ must be
chosen after fixing the penalty and proximal parameters $(\rho, \tau_x, \tau_z)$ (with
$\rho > \rho_3$), rather than uniformly over all $\rho > \rho_3$; see `ErrataWitnesses.lean` for a
smooth compact $S^1 \times S^1$ counterexample satisfying (A1)–(A9) where $\mu_1^1 = -\rho\delta$
diverges as $\rho \to \infty$ for any fixed $\delta > 0$.
-/

public section

namespace Papers.arxiv_2112_09027

open Filter Set Optimization
open scoped Topology BigOperators Matrix InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

/-! ### 1. Condensed Carrier $(Dx, z, \lambda)$ and Subproblem Sensitivity (Lemma 9) -/

section SubproblemSensitivity

/-- Block-diagonal image space $\mathbb{R}^{Tm} = (\mathbb{R}^m)^T$ with $\ell^2$ Euclidean norm
for $D x = (A_1 x_1, \dots, A_T x_T)$ (`algorithm.tex:157`). -/
abbrev DiagVec (T m : ℕ) : Type :=
  PiLp 2 (fun _ : Fin T ↦ DualVec m)

/-- Condensed iterate space $\mathbb{R}^{Tm} \times (\mathbb{R}^m \times \mathbb{R}^m)$ with
$\ell^2$ Euclidean norm for $(D x, z, \lambda)$
(`algorithm.tex:166`, `local_convergence.tex:164`). -/
abbrev CondensedVec (T m : ℕ) : Type :=
  WithLp 2 (DiagVec T m × WithLp 2 (DualVec m × DualVec m))

variable {T : ℕ} {n r : Fin T → ℕ} {m : ℕ}

/-- Block-diagonal coupling operator $D = \mathrm{diag}(A_1, \dots, A_T) : x \mapsto (A_t x_t)_t$
(`algorithm.tex:157`, `local_convergence.tex:247`). -/
@[expose] def BlockProblem.diagMap (P : BlockProblem T n m) : BlockVec n →L[ℝ] DiagVec T m :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin T ↦ DualVec m)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun t ↦
      (P.A t).toEuclideanLin.toContinuousLinearMap.comp (PiLp.proj 2 _ t))

@[simp]
theorem BlockProblem.diagMap_apply (P : BlockProblem T n m) (x : BlockVec n) (t : Fin T) :
    P.diagMap x t = (P.A t).toEuclideanLin (x t) := by
  simp [BlockProblem.diagMap]

theorem BlockProblem.norm_diagMap_sq (P : BlockProblem T n m) (x : BlockVec n) :
    ‖P.diagMap x‖ ^ 2 = ∑ t : Fin T, ‖(P.A t).toEuclideanLin (x t)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

/-- Condensed state $(D x, (z, \lambda))$ in `CondensedVec T m`. -/
@[expose] def BlockProblem.condensedState (P : BlockProblem T n m)
    (x : BlockVec n) (z lam : DualVec m) : CondensedVec T m :=
  WithLp.toLp 2 (P.diagMap x, WithLp.toLp 2 (z, lam))

theorem BlockProblem.condensedState_def (P : BlockProblem T n m)
    (x : BlockVec n) (z lam : DualVec m) :
    P.condensedState x z lam = WithLp.toLp 2 (P.diagMap x, WithLp.toLp 2 (z, lam)) := rfl

theorem BlockProblem.norm_condensedState_sub_sq (P : BlockProblem T n m)
    (x x' : BlockVec n) (z z' lam lam' : DualVec m) :
    ‖P.condensedState x z lam - P.condensedState x' z' lam'‖ ^ 2 =
      ‖P.diagMap (x - x')‖ ^ 2 + ‖z - z'‖ ^ 2 + ‖lam - lam'‖ ^ 2 := by
  have hsub : P.condensedState x z lam - P.condensedState x' z' lam' =
      WithLp.toLp 2 (P.diagMap (x - x'), WithLp.toLp 2 (z - z', lam - lam')) :=
    congr_arg (WithLp.toLp 2) (Prod.ext (by simp [BlockProblem.condensedState_def, map_sub]) rfl)
  rw [hsub, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  change ‖P.diagMap (x - x')‖ ^ 2 + (‖z - z'‖ ^ 2 + ‖lam - lam'‖ ^ 2) = _
  ring

private lemma injective_adjoint_of_surjective {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {L : V →L[ℝ] W} (hsurj : Function.Surjective L) :
    Function.Injective (ContinuousLinearMap.adjoint L) := by
  intro w₁ w₂ hw
  have h0 : ContinuousLinearMap.adjoint L (w₁ - w₂) = 0 := by
    rw [map_sub, hw, sub_self]
  have hall : ∀ u : W, ⟪w₁ - w₂, u⟫_ℝ = 0 := fun u ↦ by
    obtain ⟨v, rfl⟩ := hsurj u
    rw [← ContinuousLinearMap.adjoint_inner_left, h0, inner_zero_left]
  have hs := hall (w₁ - w₂)
  rw [real_inner_self_eq_norm_sq] at hs
  exact sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (w₁ - w₂)]))

/-- Continuous linear coordinate inclusion of block `t` into `BlockVec n`. -/
@[expose] def blockSingleCLM {T : ℕ} {n : Fin T → ℕ} (t : Fin T) :
    EuclideanSpace ℝ (Fin (n t)) →L[ℝ] BlockVec n :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun s : Fin T ↦ EuclideanSpace ℝ (Fin (n s)))).symm
    |>.toContinuousLinearMap.comp
      (ContinuousLinearMap.single (R := ℝ) (φ := fun s : Fin T ↦ EuclideanSpace ℝ (Fin (n s))) t)

@[simp]
theorem blockSingleCLM_apply {T : ℕ} {n : Fin T → ℕ} (t : Fin T)
    (v : EuclideanSpace ℝ (Fin (n t))) :
    blockSingleCLM t v = PiLp.single 2 t v := rfl

private lemma sndFDeriv_fullLagrangian_single (E : BlockEqProblem T n r m)
    (hf : ∀ t, ContDiff ℝ 2 (E.f t)) (hc : ∀ t, ContDiff ℝ 2 (E.c t))
    (xStar : BlockVec n) (muStar : BlockEqMult r) (lamStar : DualVec m)
    (t : Fin T) (v : EuclideanSpace ℝ (Fin (n t))) :
    let emb : EuclideanSpace ℝ (Fin (n t)) →L[ℝ] BlockVec n := blockSingleCLM t
    fderiv ℝ (fderiv ℝ (fun x ↦ E.fullLagrangian x muStar lamStar)) xStar (emb v) (emb v) =
      fderiv ℝ (fderiv ℝ (fun y ↦ E.f t y + ⟪muStar t, E.c t y⟫_ℝ)) (xStar t) v v := by
  intro emb
  classical
  let slice : EuclideanSpace ℝ (Fin (n t)) → BlockVec n :=
    fun y ↦ xStar + emb (y - xStar t)
  have hslice_0 : slice (xStar t) = xStar := by simp [slice]
  have hslice_d : ∀ y, HasFDerivAt slice emb y := fun y ↦ by
    have h1 : HasFDerivAt (fun z ↦ emb (z - xStar t)) emb y :=
      (emb.hasFDerivAt.comp (f := fun z ↦ z - xStar t) y
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n t)))).hasFDerivAt.sub_const
          (xStar t))).congr_fderiv (ContinuousLinearMap.comp_id emb)
    exact ((hasFDerivAt_const xStar y).fun_add h1).congr_fderiv (zero_add emb)
  have hfull_cd : ContDiff ℝ 2 (fun x : BlockVec n ↦ E.fullLagrangian x muStar lamStar) := by
    have hsum : ContDiff ℝ 2 (fun x : BlockVec n ↦
        ∑ s : Fin T, (E.f s (x s) + ⟪muStar s, E.c s (x s)⟫_ℝ)) := by
      suffices ∀ S : Finset (Fin T), ContDiff ℝ 2 (fun x : BlockVec n ↦
          ∑ s ∈ S, (E.f s (x s) + ⟪muStar s, E.c s (x s)⟫_ℝ)) from this Finset.univ
      intro S; induction S using Finset.induction_on with
      | empty => simpa using contDiff_const
      | insert s S hsS ih =>
          simp only [Finset.sum_insert hsS]
          let pr_s := PiLp.proj (𝕜 := ℝ) 2 (fun u : Fin T ↦ EuclideanSpace ℝ (Fin (n u))) s
          exact (((hf s).comp pr_s.contDiff).add
            ((innerSL ℝ (muStar s)).contDiff.comp ((hc s).comp pr_s.contDiff))).add ih
    exact hsum.add ((innerSL ℝ lamStar).contDiff.comp (E.couplingMap.contDiff.sub contDiff_const))
  let g_full : BlockVec n → ℝ := fun x ↦ E.fullLagrangian x muStar lamStar
  let g_t : EuclideanSpace ℝ (Fin (n t)) → ℝ := fun y ↦ E.f t y + ⟪muStar t, E.c t y⟫_ℝ
  let constRest : ℝ :=
    (∑ s ∈ Finset.univ.erase t, (E.f s (xStar s) + ⟪muStar s, E.c s (xStar s)⟫_ℝ)) +
      ⟪lamStar, E.couplingMapExcept t xStar - E.b⟫_ℝ
  have hcomp_eq : (fun y ↦ g_full (slice y)) =
      fun y ↦ g_t y + ⟪adjointMulVec (E.A t) lamStar, y⟫_ℝ + constRest := by
    ext y
    have hslice_s : ∀ s : Fin T, slice y s = if h : s = t then h ▸ y else xStar s := fun s ↦ by
      by_cases h : s = t
      · subst h; simp [slice, emb]
      · simp [slice, emb, h]
    have hsum_split : ∑ s : Fin T, (E.f s (slice y s) + ⟪muStar s, E.c s (slice y s)⟫_ℝ) =
        g_t y + ∑ s ∈ Finset.univ.erase t, (E.f s (xStar s) + ⟪muStar s, E.c s (xStar s)⟫_ℝ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
      congr 1
      · simp [hslice_s t, g_t]
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hne : s ≠ t := Finset.ne_of_mem_erase hs
        simp [hslice_s s, hne]
    have hcoup_slice : E.couplingMap (slice y) =
        (E.A t).toEuclideanLin y + E.couplingMapExcept t xStar := by
      rw [← E.add_couplingMapExcept t (slice y)]
      congr 1
      · simp [hslice_s t]
      · rw [BlockProblem.couplingMapExcept_apply, BlockProblem.couplingMapExcept_apply]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        simp [hslice_s s, Finset.ne_of_mem_erase hs]
    dsimp only [g_full, BlockEqProblem.fullLagrangian_apply, constRest]
    rw [hsum_split, hcoup_slice, inner_adjointMulVec_left]
    have hlin : ⟪lamStar, (E.A t).toEuclideanLin y + E.couplingMapExcept t xStar - E.b⟫_ℝ =
        ⟪lamStar, (E.A t).toEuclideanLin y⟫_ℝ + ⟪lamStar, E.couplingMapExcept t xStar - E.b⟫_ℝ := by
      rw [← inner_add_right]; congr 1; abel
    linarith
  have hd1_lhs : ∀ y, fderiv ℝ (fun z ↦ g_full (slice z)) y =
      (fderiv ℝ g_full (slice y)).comp emb := fun y ↦
    (((hfull_cd.differentiable (by norm_num) (slice y)).hasFDerivAt).comp y (hslice_d y)).fderiv
  have hgt_cd : ContDiff ℝ 2 g_t :=
    (hf t).add ((innerSL ℝ (muStar t)).contDiff.comp (hc t))
  have hd1_rhs : ∀ y,
      fderiv ℝ (fun z ↦ g_t z + ⟪adjointMulVec (E.A t) lamStar, z⟫_ℝ + constRest) y =
        fderiv ℝ g_t y + innerSL ℝ (adjointMulVec (E.A t) lamStar) := fun y ↦ by
    have h1 := (hgt_cd.differentiable (by norm_num) y).hasFDerivAt
    have h2 := (innerSL ℝ (adjointMulVec (E.A t) lamStar)).hasFDerivAt (x := y)
    exact ((h1.fun_add h2).add_const constRest).fderiv
  have hd1_eq : (fun y ↦ (fderiv ℝ g_full (slice y)).comp emb) =
      fun y ↦ fderiv ℝ g_t y + innerSL ℝ (adjointMulVec (E.A t) lamStar) := by
    ext y w
    rw [← hd1_lhs y, hcomp_eq, hd1_rhs y]
  let compEmb : StrongDual ℝ (BlockVec n) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin (n t))) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin (n t))) (BlockVec n) ℝ).flip emb
  have hd2_lhs : HasFDerivAt (fun y ↦ (fderiv ℝ g_full (slice y)).comp emb)
      (compEmb.comp ((fderiv ℝ (fderiv ℝ g_full) xStar).comp emb)) (xStar t) := by
    have hd2_full : DifferentiableAt ℝ (fderiv ℝ g_full) (slice (xStar t)) :=
      (hfull_cd.contDiffAt.fderiv_right (by norm_num)).differentiableAt one_ne_zero
    have h := compEmb.hasFDerivAt.comp (xStar t) (hd2_full.hasFDerivAt.comp (xStar t)
      (hslice_d (xStar t)))
    rwa [hslice_0] at h
  have hd2_rhs : HasFDerivAt (fun y ↦ fderiv ℝ g_t y + innerSL ℝ (adjointMulVec (E.A t) lamStar))
      (fderiv ℝ (fderiv ℝ g_t) (xStar t)) (xStar t) := by
    have hd2_gt : DifferentiableAt ℝ (fderiv ℝ g_t) (xStar t) :=
      (hgt_cd.contDiffAt.fderiv_right (by norm_num)).differentiableAt one_ne_zero
    exact (hd2_gt.hasFDerivAt.fun_add (hasFDerivAt_const _ (xStar t))).congr_fderiv (add_zero _)
  rw [hd1_eq] at hd2_lhs
  have heq_op := hd2_lhs.unique hd2_rhs
  have heval := congr_arg
    (fun L : EuclideanSpace ℝ (Fin (n t)) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin (n t))) ↦
      L v v) heq_op
  dsimp only [compEmb, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply] at heval
  exact heval

private def blockParamObj (E : BlockEqProblem T n r m) (ρ τ_x : ℝ) (t : Fin T)
    (u : CondensedVec T m) (y : EuclideanSpace ℝ (Fin (n t))) : ℝ :=
  E.f t y + ⟪u.snd.snd, (E.A t).toEuclideanLin y⟫_ℝ +
    (ρ / 2) * ‖(E.A t).toEuclideanLin y +
      (∑ s ∈ Finset.univ.erase t, u.fst s) + u.snd.fst - E.b‖ ^ 2 +
    (τ_x / 2) * ‖(E.A t).toEuclideanLin y - u.fst t‖ ^ 2

private lemma blockParamObj_eq (E : BlockEqProblem T n r m) (ρ τ_x : ℝ)
    (t : Fin T) (it : BlockIterate T n m) (y : EuclideanSpace ℝ (Fin (n t))) :
    blockParamObj E ρ τ_x t (E.condensedState it.x it.z it.lam) y =
      E.blockAugLag ρ t it.x it.z it.lam y +
        (τ_x / 2) * ‖(E.A t).toEuclideanLin (y - it.x t)‖ ^ 2 := by
  have hex : (∑ s ∈ Finset.univ.erase t, (E.condensedState it.x it.z it.lam).fst s) =
      E.couplingMapExcept t it.x := by
    rw [BlockProblem.couplingMapExcept_apply]
    exact Finset.sum_congr rfl fun s _ ↦ rfl
  have hdiff : (E.A t).toEuclideanLin y - (E.condensedState it.x it.z it.lam).fst t =
      (E.A t).toEuclideanLin (y - it.x t) := by
    simp [BlockProblem.condensedState, map_sub]
  dsimp only [blockParamObj, BlockProblem.blockAugLag_apply]
  rw [hex, hdiff]
  rfl

private lemma exists_block_param_localMinOn (E : BlockEqProblem T n r m)
    (hf : ∀ t, ContDiff ℝ 2 (E.f t)) (hEq : E.HasEqualityConstraints) {θ : ℝ}
    {xStar : BlockVec n} {zStar : DualVec m} {muStar : BlockEqMult r} {lamStar : DualVec m}
    (hA6 : E.HasPenalizedLICQ θ xStar zStar)
    (hA7 : E.HasPenalizedSSOSC θ xStar zStar muStar lamStar)
    {ρ₃ α_deb : ℝ} (hα_deb : 0 < α_deb)
    (hDebreu : ∀ xz : PrimalSlackVec n m,
      (∀ s, fderiv ℝ (E.c s) (xStar s) (xz.fst s) = 0) →
      α_deb * ‖xz‖ ^ 2 ≤
        fderiv ℝ (fderiv ℝ (fun x ↦ E.fullLagrangian x muStar lamStar)) xStar xz.fst xz.fst +
          θ * ‖xz.snd‖ ^ 2 + ρ₃ * ‖E.coupSlackCLM xz‖ ^ 2)
    {ρ τ_x : ℝ} (hρ : ρ > ρ₃) (hτx : τ_x > 0) (t : Fin T) :
    let uStar := E.condensedState xStar zStar lamStar
    ∃ (δ_t : ℝ) (gX : CondensedVec T m → EuclideanSpace ℝ (Fin (n t))),
      0 < δ_t ∧ ContinuousAt gX uStar ∧ gX uStar = xStar t ∧
      ∀ u ∈ Metric.ball uStar δ_t, gX u ∈ E.X t ∧
        IsLocalMinOn (blockParamObj E ρ τ_x t u) (E.X t) (gX u) := by
  intro uStar
  have hsurj_t : Function.Surjective (fderiv ℝ (E.c t) (xStar t)) :=
    E.surjective_fderiv_c_of_surjective_constraintJacobian hA6.2.2.2 t
  have hc_star_t : E.c t (xStar t) = 0 := by
    have ht := hA6.1 t; rwa [hEq.1 t, Set.mem_ofPred_eq] at ht
  let Vt := EuclideanSpace ℝ (Fin (n t))
  let eqCon_t : CondensedVec T m → Fin (r t) → Vt → ℝ := fun _ i y ↦ E.c t y i
  let uFstCLM : CondensedVec T m →L[ℝ] DiagVec T m :=
    (ContinuousLinearMap.fst ℝ (DiagVec T m) (WithLp 2 (DualVec m × DualVec m))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap
  let uZCLM : CondensedVec T m →L[ℝ] DualVec m :=
    (ContinuousLinearMap.fst ℝ (DualVec m) (DualVec m)).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (DualVec m) (DualVec m)).toContinuousLinearMap.comp
        ((ContinuousLinearMap.snd ℝ (DiagVec T m) _).comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap))
  let uLamCLM : CondensedVec T m →L[ℝ] DualVec m :=
    (ContinuousLinearMap.snd ℝ (DualVec m) (DualVec m)).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (DualVec m) (DualVec m)).toContinuousLinearMap.comp
        ((ContinuousLinearMap.snd ℝ (DiagVec T m) _).comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap))
  let AtCLM : Vt →L[ℝ] DualVec m := (E.A t).toEuclideanLin.toContinuousLinearMap
  let resAff : CondensedVec T m × Vt → DualVec m := fun p ↦
    AtCLM p.2 +
      (∑ s ∈ Finset.univ.erase t, PiLp.proj (𝕜 := ℝ) 2 _ s (uFstCLM p.1)) + uZCLM p.1 - E.b
  let proxAff : CondensedVec T m × Vt → DualVec m := fun p ↦
    AtCLM p.2 - PiLp.proj (𝕜 := ℝ) 2 _ t (uFstCLM p.1)
  have hres_cd : ContDiff ℝ 2 resAff := by
    have hsum_cd : ContDiff ℝ 2 (fun p : CondensedVec T m × Vt ↦
        ∑ s ∈ Finset.univ.erase t,
          PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin T ↦ DualVec m) s (uFstCLM p.1)) := by
      suffices ∀ S : Finset (Fin T), ContDiff ℝ 2 (fun p : CondensedVec T m × Vt ↦
          ∑ s ∈ S, PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin T ↦ DualVec m) s (uFstCLM p.1)) from
        this (Finset.univ.erase t)
      intro S; induction S using Finset.induction_on with
      | empty => simpa using contDiff_const
      | insert s S hsS ih =>
          simp only [Finset.sum_insert hsS]
          exact (((PiLp.proj (𝕜 := ℝ) 2 _ s).comp uFstCLM).contDiff.comp contDiff_fst).add ih
    exact (((AtCLM.contDiff.comp contDiff_snd).add hsum_cd).add
      (uZCLM.contDiff.comp contDiff_fst)).sub contDiff_const
  have hprox_cd : ContDiff ℝ 2 proxAff :=
    (AtCLM.contDiff.comp contDiff_snd).sub
      (((PiLp.proj (𝕜 := ℝ) 2 _ t).comp uFstCLM).contDiff.comp contDiff_fst)
  have hnorm_sq_cd : ContDiff ℝ 2 (fun w : DualVec m ↦ ‖w‖ ^ 2) := by
    have heq : (fun w : DualVec m ↦ ‖w‖ ^ 2) =
        ((fun q : DualVec m × DualVec m ↦ ⟪q.1, q.2⟫_ℝ) ∘ fun w ↦ (w, w)) := by
      ext w; exact (real_inner_self_eq_norm_sq w).symm
    rw [heq]
    exact ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := DualVec m)).contDiff).comp
      (contDiff_id.prodMk contDiff_id)
  have hObj_t_cd : ContDiff ℝ 2 (Function.uncurry (blockParamObj E ρ τ_x t)) := by
    have h1 : ContDiff ℝ 2 (fun p : CondensedVec T m × Vt ↦ E.f t p.2) :=
      (hf t).comp contDiff_snd
    have h2 : ContDiff ℝ 2 (fun p : CondensedVec T m × Vt ↦ ⟪uLamCLM p.1, AtCLM p.2⟫_ℝ) :=
      ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := DualVec m)).contDiff).comp
        ((uLamCLM.contDiff.comp contDiff_fst).prodMk (AtCLM.contDiff.comp contDiff_snd))
    have h3 : ContDiff ℝ 2 (fun p : CondensedVec T m × Vt ↦ (ρ / 2) * ‖resAff p‖ ^ 2) :=
      contDiff_const.mul (hnorm_sq_cd.comp hres_cd)
    have h4 : ContDiff ℝ 2 (fun p : CondensedVec T m × Vt ↦ (τ_x / 2) * ‖proxAff p‖ ^ 2) :=
      contDiff_const.mul (hnorm_sq_cd.comp hprox_cd)
    exact ((h1.add h2).add h3).add h4
  have hEq_t_cd : ∀ i : Fin (r t),
      ContDiff ℝ 2 (Function.uncurry (fun u ↦ eqCon_t u i)) := fun i ↦
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (r t) ↦ ℝ) i).contDiff.comp (hEq.2 t)).comp contDiff_snd
  let P_t0 : NonlinearProgram Vt (Fin (r t)) Empty :=
    ⟨blockParamObj E ρ τ_x t uStar, eqCon_t uStar, isEmptyElim⟩
  let ν_t0 : Fin (r t) → ℝ := fun i ↦ -(muStar t i)
  have hsum_ci : ∀ (y : Vt) (ν : Fin (r t) → ℝ),
      (∑ i : Fin (r t), ν i • fderiv ℝ (E.c t · i) y) =
        innerSL ℝ (cGradMul (E.c t) y (WithLp.toLp 2 ν)) := by
    intro y ν
    have hcd_y := (hEq.2 t).differentiable (by norm_num) y
    ext w
    have hpr : ∀ i, fderiv ℝ (E.c t · i) y =
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (r t) ↦ ℝ) i).comp (fderiv ℝ (E.c t) y) := fun i ↦
      (HasFDerivAt.comp (f := E.c t) y
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (r t) ↦ ℝ) i).hasFDerivAt)
        hcd_y.hasFDerivAt).fderiv
    simp only [sum_apply, smul_apply, smul_eq_mul,
      hpr, ContinuousLinearMap.comp_apply, PiLp.proj_apply]
    change ∑ i : Fin (r t), ν i * (fderiv ℝ (E.c t) y w) i =
      ⟪cGradMul (E.c t) y (WithLp.toLp 2 ν), w⟫_ℝ
    rw [inner_cGradMul_left, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hlicq_t0 : P_t0.HasLICQ (xStar t) := by
    rw [NonlinearProgram.hasLICQ_iff_forall_sum_eq_zero]
    intro ν _ _ hsum
    simp only [Fintype.sum_empty, add_zero, P_t0, eqCon_t] at hsum
    rw [hsum_ci (xStar t) ν] at hsum
    have hcg0 : cGradMul (E.c t) (xStar t) (WithLp.toLp 2 ν) = 0 :=
      (innerSL_inj (𝕜 := ℝ)).1 (hsum.trans (map_zero (innerSL ℝ)).symm)
    have hν0 : WithLp.toLp 2 ν = 0 :=
      injective_adjoint_of_surjective hsurj_t (by simpa [cGradMul_def] using hcg0)
    exact ⟨funext fun i ↦ congr_arg (fun q : EuclideanSpace ℝ (Fin (r t)) ↦ q i) hν0,
      funext isEmptyElim⟩
  have hsub0_eq : blockParamObj E ρ τ_x t uStar = fun y ↦
      E.blockAugLag ρ t xStar zStar lamStar y +
        (τ_x / 2) * ‖(E.A t).toEuclideanLin (y - xStar t)‖ ^ 2 := by
    ext y; exact blockParamObj_eq E ρ τ_x t ⟨xStar, zStar, lamStar⟩ y
  have hfd_sub0 := E.hasFDerivAt_subproblemObj (hf t) ρ τ_x ⟨xStar, zStar, lamStar⟩ (xStar t)
  have hres_star0 : (E.A t).toEuclideanLin (xStar t) + E.couplingMapExcept t xStar +
      zStar - E.b = 0 := by
    rw [E.add_couplingMapExcept t xStar, hA6.2.1, sub_self]
  have hkkt_t0 : P_t0.IsKKTPoint (xStar t) ν_t0 isEmptyElim := by
    rw [NonlinearProgram.isKKTPoint_iff, NonlinearProgram.isFeasible_iff]
    refine ⟨⟨fun i ↦ congr_arg (fun q ↦ q i) hc_star_t, isEmptyElim⟩,
      isEmptyElim, isEmptyElim, ?_⟩
    have hfd_p0 : fderiv ℝ P_t0.obj (xStar t) =
        innerSL ℝ (gradient (E.f t) (xStar t) + adjointMulVec (E.A t) lamStar) := by
      change fderiv ℝ (blockParamObj E ρ τ_x t uStar) (xStar t) = _
      rw [hsub0_eq, hfd_sub0.fderiv]
      dsimp only
      rw [hres_star0, sub_self]
      simp only [map_zero, smul_zero, add_zero]
    have hc_p0 : (∑ i : Fin (r t), ν_t0 i • fderiv ℝ (P_t0.eqCon i) (xStar t)) =
        -innerSL ℝ (cGradMul (E.c t) (xStar t) (muStar t)) := by
      change (∑ i : Fin (r t), ν_t0 i • fderiv ℝ (E.c t · i) (xStar t)) = _
      rw [hsum_ci (xStar t) ν_t0]
      have hneg : WithLp.toLp 2 ν_t0 = -(muStar t) := by ext i; rfl
      rw [hneg, cGradMul_def, map_neg, map_neg]; rfl
    simp only [Fintype.sum_empty, sub_zero, hfd_p0, hc_p0, sub_neg_eq_add, ← map_add]
    have h0 : (gradient (E.f t) (xStar t) + adjointMulVec (E.A t) lamStar) +
        cGradMul (E.c t) (xStar t) (muStar t) = 0 := by
      calc _ = gradient (E.f t) (xStar t) + cGradMul (E.c t) (xStar t) (muStar t) +
          adjointMulVec (E.A t) lamStar := by abel
        _ = 0 := hA7.1 t
    rw [h0, map_zero]
  have hssosc_t0 : P_t0.HasSSOSC (xStar t) ν_t0 isEmptyElim := by
    intro w hw_ker hw_ne
    rw [NonlinearProgram.mem_activeKernel_iff] at hw_ker
    have hwc : fderiv ℝ (E.c t) (xStar t) w = 0 := by
      have hcd_x := (hEq.2 t).differentiable (by norm_num) (xStar t)
      ext i
      have hi := hw_ker.1 i
      have hpr : fderiv ℝ (P_t0.eqCon i) (xStar t) =
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (r t) ↦ ℝ) i).comp (fderiv ℝ (E.c t) (xStar t)) :=
        (HasFDerivAt.comp (f := E.c t) (xStar t)
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (r t) ↦ ℝ) i).hasFDerivAt)
          hcd_x.hasFDerivAt).fderiv
      rw [hpr] at hi; simpa using hi
    let pen1 : Vt → ℝ := fun y ↦ ‖(E.A t).toEuclideanLin (y - xStar t)‖ ^ 2
    have hlag_eq : (fun y : Vt ↦ P_t0.lagrangian y ν_t0 isEmptyElim) =
        fun y ↦ (E.f t y + ⟪muStar t, E.c t y⟫_ℝ) +
          ⟪lamStar, (E.A t).toEuclideanLin y⟫_ℝ +
          ((ρ + τ_x) / 2) * pen1 y := by
      ext y
      rw [NonlinearProgram.lagrangian_apply]
      simp only [P_t0, Fintype.sum_empty, sub_zero, eqCon_t, ν_t0]
      rw [hsub0_eq]; dsimp only [BlockProblem.blockAugLag_apply, pen1]
      have h1 : (E.A t).toEuclideanLin y + E.couplingMapExcept t xStar + zStar - E.b =
          (E.A t).toEuclideanLin (y - xStar t) := by
        calc _ = (E.A t).toEuclideanLin (y - xStar t) +
            ((E.A t).toEuclideanLin (xStar t) + E.couplingMapExcept t xStar + zStar - E.b) := by
              rw [map_sub]; abel
          _ = (E.A t).toEuclideanLin (y - xStar t) := by rw [hres_star0, add_zero]
      have hmu_sum : ∑ i : Fin (r t), -(muStar t i) * E.c t y i = -⟪muStar t, E.c t y⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
          ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1, hmu_sum]; ring
    rw [NonlinearProgram.lagrangianSecondDeriv_def, hlag_eq]
    have hpen1_sum : pen1 =
        fun y ↦ ∑ j : Fin m, ((E.A t).toEuclideanLin (y - xStar t) j) ^ 2 := by
      ext y; simp only [pen1, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    have hj_sq := fun j : Fin m ↦ fderiv_and_sndFDeriv_sq_of_eq_zero
      (h := fun y : Vt ↦ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m ↦ ℝ) j) (AtCLM (y - xStar t)))
      (y₀ := xStar t)
      (((PiLp.proj (𝕜 := ℝ) 2 _ j).comp AtCLM).contDiff.comp (contDiff_id.sub contDiff_const))
      (by simp)
    have hpen1_cd : ContDiff ℝ 2 pen1 := by
      rw [hpen1_sum]
      suffices ∀ S_m : Finset (Fin m), ContDiff ℝ 2
          (fun y : Vt ↦ ∑ j ∈ S_m, ((E.A t).toEuclideanLin (y - xStar t) j) ^ 2) from
        this Finset.univ
      intro S_m; induction S_m using Finset.induction_on with
      | empty => simpa using contDiff_const
      | insert j S_m hjS ih => simp only [Finset.sum_insert hjS]; exact (hj_sq j).1.add ih
    have hpen1_d2 : fderiv ℝ (fderiv ℝ pen1) (xStar t) w w = 2 * ‖AtCLM w‖ ^ 2 := by
      rw [hpen1_sum]
      have hfd_s : fderiv ℝ (fun z : Vt ↦
            ∑ j : Fin m, ((E.A t).toEuclideanLin (z - xStar t) j) ^ 2) =
          fun y ↦ ∑ j : Fin m,
            fderiv ℝ (fun z : Vt ↦ ((E.A t).toEuclideanLin (z - xStar t) j) ^ 2) y := by
        ext y u
        have hy := HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
          (((hj_sq j).1.differentiable (by norm_num) y).hasFDerivAt)
        change HasFDerivAt (fun z : Vt ↦
          ∑ j : Fin m, ((E.A t).toEuclideanLin (z - xStar t) j) ^ 2) _ y at hy
        rw [hy.fderiv]
        rfl
      rw [hfd_s]
      have hd2_s := HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
        (((hj_sq j).1.contDiffAt (x := xStar t) |>.fderiv_right (by norm_num)).differentiableAt
          one_ne_zero).hasFDerivAt
      change HasFDerivAt (fun y : Vt ↦ ∑ j : Fin m,
        fderiv ℝ (fun z : Vt ↦ ((E.A t).toEuclideanLin (z - xStar t) j) ^ 2) y) _ (xStar t)
        at hd2_s
      rw [hd2_s.fderiv, sum_apply, sum_apply]
      have hj_eval : ∀ j : Fin m,
          fderiv ℝ (fderiv ℝ
            (fun y : Vt ↦ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m ↦ ℝ) j) (AtCLM (y - xStar t)) ^ 2))
            (xStar t) w w = 2 * (AtCLM w j) ^ 2 := fun j ↦ by
        have he := (hj_sq j).2.2 w
        have hlin_d : fderiv ℝ
            (fun z : Vt ↦ (PiLp.proj (𝕜 := ℝ) 2 _ j) (AtCLM (z - xStar t))) (xStar t) =
            (PiLp.proj (𝕜 := ℝ) 2 _ j).comp AtCLM := by
          have h1 := (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m ↦ ℝ) j).comp AtCLM).hasFDerivAt.comp
            (f := fun z : Vt ↦ z - xStar t) (xStar t)
            ((ContinuousLinearMap.id ℝ Vt).hasFDerivAt.sub_const (xStar t))).congr_fderiv
            (ContinuousLinearMap.comp_id _)
          exact h1.fderiv
        rw [hlin_d] at he
        exact he
      rw [Finset.sum_congr rfl fun j _ ↦ hj_eval j, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
    let g_t : Vt → ℝ := fun y ↦ E.f t y + ⟪muStar t, E.c t y⟫_ℝ
    have hgt_cd : ContDiff ℝ 2 g_t :=
      (hf t).add ((innerSL ℝ (muStar t)).contDiff.comp (hEq.2 t))
    let linTerm : Vt → ℝ := fun y ↦ ⟪lamStar, AtCLM y⟫_ℝ
    have h1_sum : fderiv ℝ (fun z ↦ g_t z + linTerm z + ((ρ + τ_x) / 2) * pen1 z) =
        (fun y ↦ fderiv ℝ g_t y + (innerSL ℝ lamStar).comp AtCLM) +
          ((ρ + τ_x) / 2) • fderiv ℝ pen1 := by
      ext y u
      have ha := (hgt_cd.differentiable (by norm_num) y).hasFDerivAt
      have hb : HasFDerivAt linTerm ((innerSL ℝ lamStar).comp AtCLM) y :=
        ((innerSL ℝ lamStar).comp AtCLM).hasFDerivAt
      have hc_p := (hpen1_cd.differentiable (by norm_num) y).hasFDerivAt.const_mul ((ρ + τ_x) / 2)
      rw [((ha.fun_add hb).fun_add hc_p).fderiv]
      simp
    change 0 < fderiv ℝ (fderiv ℝ (fun z ↦ g_t z + linTerm z +
      ((ρ + τ_x) / 2) * pen1 z)) (xStar t) w w
    rw [h1_sum]
    have hd2_gt : DifferentiableAt ℝ (fderiv ℝ g_t) (xStar t) :=
      (hgt_cd.contDiffAt.fderiv_right (by norm_num)).differentiableAt one_ne_zero
    have hd2_p : DifferentiableAt ℝ (fderiv ℝ pen1) (xStar t) :=
      (hpen1_cd.contDiffAt.fderiv_right (by norm_num)).differentiableAt one_ne_zero
    rw [(((hd2_gt.hasFDerivAt.fun_add (hasFDerivAt_const _ (xStar t))).congr_fderiv
      (add_zero _)).add (hd2_p.hasFDerivAt.const_smul ((ρ + τ_x) / 2))).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, hpen1_d2]
    let emb : EuclideanSpace ℝ (Fin (n t)) →L[ℝ] BlockVec n := blockSingleCLM t
    let xz_w : PrimalSlackVec n m := WithLp.toLp 2 (emb w, 0)
    have hxz_S : ∀ s, fderiv ℝ (E.c s) (xStar s) (xz_w.fst s) = 0 := by
      intro s
      change fderiv ℝ (E.c s) (xStar s) (blockSingleCLM t w s) = 0
      rw [blockSingleCLM_apply]
      by_cases hs : s = t
      · subst hs; simpa using hwc
      · simp [hs]
    have hQ_emb :
        fderiv ℝ (fderiv ℝ (fun x ↦ E.fullLagrangian x muStar lamStar)) xStar
          xz_w.fst xz_w.fst + θ * ‖xz_w.snd‖ ^ 2 =
        fderiv ℝ (fderiv ℝ g_t) (xStar t) w w := by
      change fderiv ℝ (fderiv ℝ (fun x ↦ E.fullLagrangian x muStar lamStar)) xStar
        (emb w) (emb w) + θ * ‖(0 : DualVec m)‖ ^ 2 = _
      rw [norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
      exact sndFDeriv_fullLagrangian_single E hf hEq.2 xStar muStar lamStar t w
    have hK_emb : E.coupSlackCLM xz_w = AtCLM w := by
      change E.couplingMap (emb w) + 0 = AtCLM w
      rw [add_zero, ← E.add_couplingMapExcept t (emb w)]
      have hex0 : E.couplingMapExcept t (emb w) = 0 := by
        rw [BlockProblem.couplingMapExcept_apply]
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        dsimp only [emb]
        rw [blockSingleCLM_apply, PiLp.single_eq_of_ne 2 (Finset.ne_of_mem_erase hs), map_zero]
      rw [hex0, add_zero]
      dsimp only [emb, AtCLM]
      rw [blockSingleCLM_apply, PiLp.single_eq_same]
      rfl
    have hnorm_emb : ‖xz_w‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖blockSingleCLM t w‖ ^ 2 + ‖(0 : DualVec m)‖ ^ 2 = ‖w‖ ^ 2
      rw [blockSingleCLM_apply, PiLp.norm_single, norm_zero, zero_pow two_ne_zero, add_zero]
    have hdeb_w := hDebreu xz_w hxz_S
    rw [hQ_emb, hK_emb, hnorm_emb] at hdeb_w
    have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hw_ne)
    have hρ_le : ρ₃ * ‖AtCLM w‖ ^ 2 ≤ ((ρ + τ_x) / 2) * (2 * ‖AtCLM w‖ ^ 2) := by
      have h1 : ρ₃ ≤ ρ + τ_x := by linarith
      nlinarith [sq_nonneg ‖AtCLM w‖]
    linarith [mul_pos hα_deb hw_sq_pos, hdeb_w, hρ_le]
  obtain ⟨δ_t, hδ_t, _, _, _, _, gX, _, hcd_gX, _, hgX0, _, hprops_t, _⟩ :=
    Optimization.exists_parametric_contDiff_localMinOn_of_licq_ssosc
      (blockParamObj E ρ τ_x t) eqCon_t uStar (xStar t) ν_t0
      hObj_t_cd.contDiffAt (fun i ↦ (hEq_t_cd i).contDiffAt) hkkt_t0 hlicq_t0 hssosc_t0
  refine ⟨δ_t, gX, hδ_t,
    (hcd_gX.contDiffAt (Metric.ball_mem_nhds uStar hδ_t)).continuousAt, hgX0,
    fun u hu ↦ ?_⟩
  have hset_t : (⟨blockParamObj E ρ τ_x t u, eqCon_t u, isEmptyElim⟩ :
      NonlinearProgram Vt (Fin (r t)) Empty).feasibleSet = E.X t := by
    ext y
    simp only [NonlinearProgram.mem_feasibleSet_iff, NonlinearProgram.isFeasible_iff,
      eqCon_t, hEq.1 t]
    exact ⟨fun h ↦ by ext i; exact h.1 i,
      fun h ↦ ⟨fun i ↦ congr_arg (fun q ↦ q i) h, isEmptyElim⟩⟩
  obtain ⟨hmem_rt, hkkt_u, _, _, hmin_rt, _⟩ := hprops_t u hu
  have hgx_X : gX u ∈ E.X t := by
    rw [← hset_t, NonlinearProgram.mem_feasibleSet_iff]; exact hkkt_u.1
  refine ⟨hgx_X, ?_⟩
  rw [← hset_t, IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
  exact Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hmem_rt) fun y hy hy_feas ↦
    hmin_rt y hy ((NonlinearProgram.mem_feasibleSet_iff _).1 hy_feas)

private lemma eventually_multiplier_error_lt (E : BlockEqProblem T n r m)
    (hf : ∀ t, ContDiff ℝ 2 (E.f t)) (hEq : E.HasEqualityConstraints)
    {xStar : BlockVec n} {muStar : BlockEqMult r} {lamStar : DualVec m}
    (hstat_star : ∀ t, gradient (E.f t) (xStar t) + cGradMul (E.c t) (xStar t) (muStar t) +
      adjointMulVec (E.A t) lamStar = 0)
    (hsurj_star : ∀ t, Function.Surjective (fderiv ℝ (E.c t) (xStar t)))
    {ρ τ_x : ℝ} (hρ_pos : 0 < ρ) (hτx : 0 < τ_x)
    (uStar : CondensedVec T m)
    (B_blk : Fin T → CondensedVec T m → ℝ)
    (B_x B_z B_lam : CondensedVec T m → ℝ)
    (hB_blk_0 : ∀ t, B_blk t uStar = 0) (hB_blk_cont : ∀ t, ContinuousAt (B_blk t) uStar)
    (hBx_0 : B_x uStar = 0) (hBx_cont : ContinuousAt B_x uStar)
    (hBz_0 : B_z uStar = 0) (hBz_cont : ContinuousAt B_z uStar)
    (hBlam_0 : B_lam uStar = 0) (hBlam_cont : ContinuousAt B_lam uStar)
    {ε_mu : ℝ} (hε_mu : 0 < ε_mu) (t : Fin T) :
    ∀ᶠ u in 𝓝 uStar,
      ∀ (x_tk : EuclideanSpace ℝ (Fin (n t))) (μ_t : EuclideanSpace ℝ (Fin (r t)))
        (dx : BlockVec n) (dz lam_next : DualVec m),
        ‖x_tk - xStar t‖ ≤ B_blk t u →
        ‖lam_next - lamStar‖ ≤ B_lam u →
        ‖E.diagMap dx‖ ≤ ‖E.diagMap‖ * B_x u + ‖u - uStar‖ →
        ‖dz‖ ≤ B_z u + ‖u - uStar‖ →
        gradient (E.f t) x_tk + cGradMul (E.c t) x_tk μ_t + adjointMulVec (E.A t) lam_next -
          E.dualPerturbX ρ τ_x t dx dz = 0 →
        ‖μ_t - muStar t‖ < ε_mu := by
  let L₀ := ContinuousLinearMap.adjoint (fderiv ℝ (E.c t) (xStar t))
  obtain ⟨β_t, hβ_t, hβ_le⟩ :=
    exists_norm_le_of_injective (injective_adjoint_of_surjective (hsurj_star t))
  have hc_dcont : ContinuousAt (fderiv ℝ (E.c t)) (xStar t) :=
    (hEq.2 t).contDiffAt.continuousAt_fderiv (by norm_num)
  have hf_gcont : ContinuousAt (gradient (E.f t)) (xStar t) := by
    let toDualInv :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n t)))).symm.toContinuousLinearMap
    exact toDualInv.continuous.continuousAt.comp
      ((hf t).contDiffAt.continuousAt_fderiv (by norm_num))
  let r_c_tol : ℝ := min (β_t / 2) ((β_t / 8) * ε_mu / (‖muStar t‖ + 1))
  have hr_c_tol : 0 < r_c_tol := lt_min (by positivity) (by positivity)
  obtain ⟨r_y, hr_y, hy_bounds⟩ := Metric.eventually_nhds_iff.1
    (((hc_dcont.sub continuousAt_const).norm.tendsto.eventually
      (Iio_mem_nhds (by simp [r_c_tol, hr_c_tol] : ‖fderiv ℝ (E.c t) (xStar t) -
        fderiv ℝ (E.c t) (xStar t)‖ < r_c_tol))).and
    ((hf_gcont.sub continuousAt_const).norm.tendsto.eventually
      (Iio_mem_nhds (by simp only [sub_self, norm_zero]; positivity :
        ‖gradient (E.f t) (xStar t) - gradient (E.f t) (xStar t)‖ < (β_t / 8) * ε_mu))))
  let B_rem : CondensedVec T m → ℝ := fun u ↦
    ‖E.A t‖ * B_lam u +
      (ρ * ‖E.A t‖ * (T : ℝ) + τ_x * ‖E.A t‖) * (‖E.diagMap‖ * B_x u + ‖u - uStar‖) +
      ρ * ‖E.A t‖ * (B_z u + ‖u - uStar‖)
  have hBrem_0 : B_rem uStar = 0 := by simp [B_rem, hBlam_0, hBx_0, hBz_0]
  have hBrem_cont : ContinuousAt B_rem uStar :=
    ((continuousAt_const.mul hBlam_cont).add
      (continuousAt_const.mul ((continuousAt_const.mul hBx_cont).add
        (continuousAt_id.sub continuousAt_const).norm))).add
      (continuousAt_const.mul (hBz_cont.add (continuousAt_id.sub continuousAt_const).norm))
  have hev1 : ∀ᶠ u in 𝓝 uStar, B_blk t u < r_y :=
    (hB_blk_cont t).tendsto.eventually (by rw [hB_blk_0 t]; exact Iio_mem_nhds hr_y)
  have hb_rem_pos : 0 < (β_t / 8) * ε_mu := by positivity
  have hev2 : ∀ᶠ u in 𝓝 uStar, B_rem u < (β_t / 8) * ε_mu :=
    hBrem_cont.tendsto.eventually (by rw [hBrem_0]; exact Iio_mem_nhds hb_rem_pos)
  filter_upwards [hev1, hev2] with u hu_blk hu_rem x_tk μ_t dx dz lam_next hx_le hlam_le
    hdx_le hdz_le hstat
  have hx_ry : dist x_tk (xStar t) < r_y := by
    rw [dist_eq_norm]; exact lt_of_le_of_lt hx_le hu_blk
  obtain ⟨hc_diff, hg_diff⟩ := hy_bounds hx_ry
  have hadj_diff : ‖ContinuousLinearMap.adjoint (fderiv ℝ (E.c t) x_tk) - L₀‖ < r_c_tol := by
    rw [← map_sub ContinuousLinearMap.adjoint, LinearIsometryEquiv.norm_map]; exact hc_diff
  have hcg_eq : cGradMul (E.c t) x_tk μ_t - L₀ (muStar t) =
      -(gradient (E.f t) x_tk - gradient (E.f t) (xStar t)) -
        adjointMulVec (E.A t) (lam_next - lamStar) + E.dualPerturbX ρ τ_x t dx dz := by
    have hs0 := hstat_star t
    have h1 : cGradMul (E.c t) x_tk μ_t = -(gradient (E.f t) x_tk +
        adjointMulVec (E.A t) lam_next - E.dualPerturbX ρ τ_x t dx dz) :=
      eq_neg_of_add_eq_zero_right (by calc
        (gradient (E.f t) x_tk + adjointMulVec (E.A t) lam_next -
            E.dualPerturbX ρ τ_x t dx dz) + cGradMul (E.c t) x_tk μ_t
          = gradient (E.f t) x_tk + cGradMul (E.c t) x_tk μ_t +
              adjointMulVec (E.A t) lam_next - E.dualPerturbX ρ τ_x t dx dz := by abel
        _ = 0 := hstat)
    have h2 : L₀ (muStar t) = -(gradient (E.f t) (xStar t) + adjointMulVec (E.A t) lamStar) :=
      eq_neg_of_add_eq_zero_right (by
        change _ + cGradMul (E.c t) (xStar t) (muStar t) = 0
        calc _ = gradient (E.f t) (xStar t) + cGradMul (E.c t) (xStar t) (muStar t) +
            adjointMulVec (E.A t) lamStar := by abel
          _ = 0 := hs0)
    rw [h1, h2, map_sub]; abel
  have hdp_norm : ‖E.dualPerturbX ρ τ_x t dx dz‖ ≤
      (ρ * ‖E.A t‖ * (T : ℝ) + τ_x * ‖E.A t‖) * ‖E.diagMap dx‖ + ρ * ‖E.A t‖ * ‖dz‖ := by
    rw [BlockProblem.dualPerturbX_apply]
    have hex_le : ‖E.couplingMapExcept t dx‖ ≤ (T : ℝ) * ‖E.diagMap dx‖ := by
      rw [BlockProblem.couplingMapExcept_apply]
      calc ‖∑ s ∈ Finset.univ.erase t, (E.A s).toEuclideanLin (dx s)‖
          ≤ ∑ s ∈ Finset.univ.erase t, ‖E.diagMap dx s‖ := norm_sum_le _ _
        _ ≤ ∑ _s ∈ Finset.univ.erase t, ‖E.diagMap dx‖ :=
            Finset.sum_le_sum fun s _ ↦ PiLp.norm_apply_le (E.diagMap dx) s
        _ ≤ (T : ℝ) * ‖E.diagMap dx‖ := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right
              (Nat.cast_le.2 ((Finset.card_erase_le).trans (by simp))) (norm_nonneg _)
    have hAt_dx : ‖(E.A t).toEuclideanLin (dx t)‖ ≤ ‖E.diagMap dx‖ :=
      PiLp.norm_apply_le (E.diagMap dx) t
    have hn1 : ‖ρ • adjointMulVec (E.A t) (E.couplingMapExcept t dx)‖ ≤
        ρ * (‖E.A t‖ * ((T : ℝ) * ‖E.diagMap dx‖)) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]
      exact mul_le_mul_of_nonneg_left
        ((norm_adjointMulVec_le (E.A t) _).trans
          (mul_le_mul_of_nonneg_left hex_le (norm_nonneg _))) hρ_pos.le
    have hn2 : ‖ρ • adjointMulVec (E.A t) dz‖ ≤ ρ * (‖E.A t‖ * ‖dz‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]
      exact mul_le_mul_of_nonneg_left (norm_adjointMulVec_le (E.A t) dz) hρ_pos.le
    have hn3 : ‖τ_x • adjointMulVec (E.A t) ((E.A t).toEuclideanLin (dx t))‖ ≤
        τ_x * (‖E.A t‖ * ‖E.diagMap dx‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτx]
      exact mul_le_mul_of_nonneg_left
        ((norm_adjointMulVec_le (E.A t) _).trans
          (mul_le_mul_of_nonneg_left hAt_dx (norm_nonneg _))) hτx.le
    calc ‖ρ • adjointMulVec (E.A t) (E.couplingMapExcept t dx) +
            ρ • adjointMulVec (E.A t) dz -
            τ_x • adjointMulVec (E.A t) ((E.A t).toEuclideanLin (dx t))‖
        ≤ (‖ρ • adjointMulVec (E.A t) (E.couplingMapExcept t dx)‖ +
            ‖ρ • adjointMulVec (E.A t) dz‖) +
            ‖τ_x • adjointMulVec (E.A t) ((E.A t).toEuclideanLin (dx t))‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (ρ * (‖E.A t‖ * ((T : ℝ) * ‖E.diagMap dx‖)) + ρ * (‖E.A t‖ * ‖dz‖)) +
            τ_x * (‖E.A t‖ * ‖E.diagMap dx‖) :=
          add_le_add (add_le_add hn1 hn2) hn3
      _ = (ρ * ‖E.A t‖ * (T : ℝ) + τ_x * ‖E.A t‖) * ‖E.diagMap dx‖ +
            ρ * ‖E.A t‖ * ‖dz‖ := by ring
  have hcg_norm : ‖cGradMul (E.c t) x_tk μ_t - L₀ (muStar t)‖ < (2 * β_t / 8) * ε_mu := by
    have hlam_part : ‖adjointMulVec (E.A t) (lam_next - lamStar)‖ ≤ ‖E.A t‖ * B_lam u :=
      (norm_adjointMulVec_le (E.A t) _).trans
        (mul_le_mul_of_nonneg_left hlam_le (norm_nonneg _))
    have hdp_part : ‖E.dualPerturbX ρ τ_x t dx dz‖ ≤
        (ρ * ‖E.A t‖ * (T : ℝ) + τ_x * ‖E.A t‖) * (‖E.diagMap‖ * B_x u + ‖u - uStar‖) +
          ρ * ‖E.A t‖ * (B_z u + ‖u - uStar‖) :=
      hdp_norm.trans (add_le_add
        (mul_le_mul_of_nonneg_left hdx_le
          (add_nonneg (mul_nonneg (mul_nonneg hρ_pos.le (norm_nonneg _))
            (Nat.cast_nonneg T)) (mul_nonneg hτx.le (norm_nonneg _))))
        (mul_le_mul_of_nonneg_left hdz_le
          (mul_nonneg hρ_pos.le (norm_nonneg _))))
    rw [hcg_eq]
    calc ‖-(gradient (E.f t) x_tk - gradient (E.f t) (xStar t)) -
            adjointMulVec (E.A t) (lam_next - lamStar) + E.dualPerturbX ρ τ_x t dx dz‖
        ≤ ‖gradient (E.f t) x_tk - gradient (E.f t) (xStar t)‖ +
            (‖adjointMulVec (E.A t) (lam_next - lamStar)‖ + ‖E.dualPerturbX ρ τ_x t dx dz‖) := by
          have h1 := norm_add_le (-(gradient (E.f t) x_tk - gradient (E.f t) (xStar t)) -
            adjointMulVec (E.A t) (lam_next - lamStar)) (E.dualPerturbX ρ τ_x t dx dz)
          have h2 := norm_sub_le (-(gradient (E.f t) x_tk - gradient (E.f t) (xStar t)))
            (adjointMulVec (E.A t) (lam_next - lamStar))
          rw [norm_neg] at h2
          linarith
      _ ≤ ‖gradient (E.f t) x_tk - gradient (E.f t) (xStar t)‖ + B_rem u :=
          add_le_add le_rfl
            ((add_le_add hlam_part hdp_part).trans_eq (by dsimp only [B_rem]; ring))
      _ < (β_t / 8) * ε_mu + (β_t / 8) * ε_mu := add_lt_add hg_diff hu_rem
      _ = (2 * β_t / 8) * ε_mu := by ring
  let L_x := ContinuousLinearMap.adjoint (fderiv ℝ (E.c t) x_tk)
  have hsplit : L₀ (μ_t - muStar t) =
      (L₀ - L_x) (μ_t - muStar t) + (L₀ - L_x) (muStar t) +
        (cGradMul (E.c t) x_tk μ_t - L₀ (muStar t)) := by
    change L₀ (μ_t - muStar t) =
      (L₀ - L_x) (μ_t - muStar t) + (L₀ - L_x) (muStar t) + (L_x μ_t - L₀ (muStar t))
    simp only [sub_apply, map_sub]; abel
  have hnorm_Ldiff : ‖L₀ - L_x‖ ≤ r_c_tol := by
    rw [norm_sub_rev]; exact hadj_diff.le
  have hterm1 : ‖(L₀ - L_x) (μ_t - muStar t)‖ ≤ (β_t / 2) * ‖μ_t - muStar t‖ :=
    ((L₀ - L_x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hnorm_Ldiff.trans (min_le_left _ _)) (norm_nonneg _))
  have hterm2 : ‖(L₀ - L_x) (muStar t)‖ < (β_t / 8) * ε_mu := by
    calc ‖(L₀ - L_x) (muStar t)‖
        ≤ r_c_tol * ‖muStar t‖ :=
          ((L₀ - L_x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hnorm_Ldiff (norm_nonneg _))
      _ ≤ ((β_t / 8) * ε_mu / (‖muStar t‖ + 1)) * ‖muStar t‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      _ < (β_t / 8) * ε_mu := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          exact mul_lt_mul_of_pos_left (lt_add_one _) (by positivity)
  have hmain_mu : β_t * ‖μ_t - muStar t‖ <
      (β_t / 2) * ‖μ_t - muStar t‖ + (3 * β_t / 8) * ε_mu := by
    calc β_t * ‖μ_t - muStar t‖
        ≤ ‖L₀ (μ_t - muStar t)‖ := hβ_le (μ_t - muStar t)
      _ ≤ ‖(L₀ - L_x) (μ_t - muStar t)‖ + ‖(L₀ - L_x) (muStar t)‖ +
            ‖cGradMul (E.c t) x_tk μ_t - L₀ (muStar t)‖ := by
          rw [hsplit]
          exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ < ((β_t / 2) * ‖μ_t - muStar t‖ + (β_t / 8) * ε_mu) + (2 * β_t / 8) * ε_mu :=
          add_lt_add (add_lt_add_of_le_of_lt hterm1 hterm2) hcg_norm
      _ = (β_t / 2) * ‖μ_t - muStar t‖ + (3 * β_t / 8) * ε_mu := by ring
  have hhalf_lt : (β_t / 2) * ‖μ_t - muStar t‖ < (β_t / 2) * ε_mu := by
    have hprod_pos : 0 < (β_t / 8) * ε_mu := by positivity
    have halg_mu :
        ((β_t / 2) * ‖μ_t - muStar t‖ + (3 * β_t / 8) * ε_mu) - β_t * ‖μ_t - muStar t‖ +
          (β_t / 8) * ε_mu =
        (β_t / 2) * ε_mu - (β_t / 2) * ‖μ_t - muStar t‖ := by ring
    linarith [hmain_mu, hprod_pos, halg_mu]
  exact lt_of_mul_lt_mul_left hhalf_lt (by positivity)

/-- **Lemma 9: Subproblem sensitivity** (`\label{lemma:subproblem_sensitivity}`,
`local_convergence.tex:163-169`, with repaired quantifier order): under Assumptions (A2) and
(A5)–(A9), there exists $\rho_3 > 0$ such that for every $\rho > \rho_3$, $\tau_x > 0$,
$\tau_z > 0$ (with $\tau_z + \rho + \theta > 0$), and target tolerance
$\varepsilon_{\mathrm{out}} > 0$ (in particular
$\varepsilon_{\mathrm{out}} = \min\{\varepsilon_2, \varepsilon_3\}$), there exists
$\varepsilon_5 > 0$ such that along any Algorithm 1 sequence `seq` satisfying (A8) and (A9),
whenever $\|(Dx^{k-1}, z^{k-1}, \lambda^{k-1}) - (Dx^*, z^*, \lambda^*)\| < \varepsilon_5$
($k \ge 1$), the updated iterate and unique subproblem multiplier satisfy
$\|x^k - x^*\| < \varepsilon_{\mathrm{out}}$, $\|z^k - z^*\| < \varepsilon_{\mathrm{out}}$,
$\|\mu^k - \mu^*\| < \varepsilon_{\mathrm{out}}$, and
$\|\lambda^k - \lambda^*\| < \varepsilon_{\mathrm{out}}$. -/
theorem BlockEqProblem.exists_subproblem_sensitivity (E : BlockEqProblem T n r m)
    (hf : ∀ t, ContDiff ℝ 2 (E.f t)) (hEq : E.HasEqualityConstraints) {θ : ℝ}
    {xStar : BlockVec n} {zStar : DualVec m} {muStar : BlockEqMult r} {lamStar : DualVec m}
    (hA6 : E.HasPenalizedLICQ θ xStar zStar)
    (hA7 : E.HasPenalizedSSOSC θ xStar zStar muStar lamStar) :
    ∃ ρ₃ > 0, ∀ ρ > ρ₃, ∀ τ_x > 0, ∀ τ_z > 0, τ_z + ρ + θ > 0 →
      ∀ ε_out > 0, ∃ ε₅ > 0,
        ∀ (seq : ℕ → BlockIterate T n m),
          E.IsJacobiSeq ρ θ τ_x τ_z seq →
          E.HasSubproblemLICQ seq →
          E.HasRegularSubproblemSelection ρ τ_x xStar seq →
          ∀ (j : ℕ) (μ_next : BlockEqMult r),
            (∀ t, gradient (E.f t) ((seq (j + 1)).x t) +
              cGradMul (E.c t) ((seq (j + 1)).x t) (μ_next t) +
              adjointMulVec (E.A t) (seq (j + 1)).lam -
              E.dualPerturbX ρ τ_x t (deltaX seq (j + 1)) (deltaZ θ τ_z seq (j + 1)) = 0) →
            ‖E.condensedState (seq j).x (seq j).z (seq j).lam -
              E.condensedState xStar zStar lamStar‖ < ε₅ →
            ‖(seq (j + 1)).x - xStar‖ < ε_out ∧
              ‖(seq (j + 1)).z - zStar‖ < ε_out ∧
              ‖μ_next - muStar‖ < ε_out ∧
              ‖(seq (j + 1)).lam - lamStar‖ < ε_out := by
  -- Step 1: Obtain `ρ₃ > 0` via Debreu on `S = {xz | ∀ t, D c_t(x_t^*) (xz.fst t) = 0}`
  let S : Submodule ℝ (PrimalSlackVec n m) :=
    { carrier := {xz | ∀ t, fderiv ℝ (E.c t) (xStar t) (xz.fst t) = 0}
      add_mem' := fun ha hb t ↦ by
        rw [WithLp.add_fst, PiLp.add_apply, map_add, ha t, hb t, add_zero]
      zero_mem' := fun t ↦ by simp
      smul_mem' := fun c _ ha t ↦ by
        rw [WithLp.smul_fst, PiLp.smul_apply, map_smul, ha t, smul_zero] }
  let g_full : BlockVec n → ℝ := fun x ↦ E.fullLagrangian x muStar lamStar
  let H_x := fderiv ℝ (fderiv ℝ g_full) xStar
  let Q : PrimalSlackVec n m → ℝ := fun xz ↦ H_x xz.fst xz.fst + θ * ‖xz.snd‖ ^ 2
  have hQ_cont : Continuous Q :=
    (H_x.isBoundedBilinearMap.continuous.comp
      (fstSlackCLM.continuous.prodMk fstSlackCLM.continuous)).add
      (continuous_const.mul (sndSlackCLM.continuous.norm.pow 2))
  have hQ_hom : ∀ (c : ℝ) (xz : PrimalSlackVec n m), Q (c • xz) = c ^ 2 * Q xz := fun c xz ↦ by
    simp only [Q, WithLp.smul_fst, WithLp.smul_snd, map_smul, smul_apply,
      smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hS_pos : ∀ xz ∈ S, E.coupSlackCLM xz = 0 → xz ≠ 0 → 0 < Q xz := by
    intro xz hxz hK hne
    have hor : xz.fst ≠ 0 ∨ xz.snd ≠ 0 := by
      by_contra h0; push Not at h0; apply hne; exact primalSlackVec_ext h0.1 h0.2
    exact hA7.2.2 xz.fst xz.snd hxz hK hor
  obtain ⟨ρ₃, hρ₃, α_deb, hα_deb, hDebreu⟩ :=
    exists_quadForm_add_norm_sq_pos_on_subspace S hQ_cont hQ_hom E.coupSlackCLM hS_pos
  refine ⟨ρ₃, hρ₃, fun ρ hρ τ_x hτx τ_z hτz hdenom_pos ε_out hε_out ↦ ?_⟩
  let uStar : CondensedVec T m := E.condensedState xStar zStar lamStar
  have hsurj_star : ∀ t, Function.Surjective (fderiv ℝ (E.c t) (xStar t)) :=
    E.surjective_fderiv_c_of_surjective_constraintJacobian hA6.2.2.2
  have hblock_sens : ∀ t : Fin T,
      ∃ (δ_t : ℝ) (gX : CondensedVec T m → EuclideanSpace ℝ (Fin (n t))),
      0 < δ_t ∧ ContinuousAt gX uStar ∧ gX uStar = xStar t ∧
      ∀ u ∈ Metric.ball uStar δ_t, gX u ∈ E.X t ∧
        IsLocalMinOn (blockParamObj E ρ τ_x t u) (E.X t) (gX u) :=
    fun t ↦ exists_block_param_localMinOn E hf hEq hA6 hA7 hα_deb hDebreu hρ hτx t
  -- Step 3: Build majorizing continuous error bounds `B_x, B_z, B_lam` vanishing at `uStar`
  choose δ_blk gX hδ_blk hgX_cont hgX0 hgX_min using hblock_sens
  classical
  let B_blk : Fin T → CondensedVec T m → ℝ := fun t u ↦
    ‖gX t u - xStar t‖ +
      if h : Function.Injective (E.A t).toEuclideanLin then
        2 * (exists_norm_le_of_injective
          (L := (E.A t).toEuclideanLin.toContinuousLinearMap) h).choose⁻¹ * ‖u - uStar‖
      else 0
  have hB_blk_0 : ∀ t, B_blk t uStar = 0 := fun t ↦ by simp [B_blk, hgX0 t]
  have hB_blk_cont : ∀ t, ContinuousAt (B_blk t) uStar := fun t ↦ by
    dsimp only [B_blk]
    refine (((hgX_cont t).sub continuousAt_const).norm).add ?_
    split_ifs
    · exact continuousAt_const.mul (continuousAt_id.sub continuousAt_const).norm
    · exact continuousAt_const
  let B_x : CondensedVec T m → ℝ := fun u ↦ Real.sqrt (∑ t : Fin T, (B_blk t u) ^ 2)
  have hBx_0 : B_x uStar = 0 := by simp [B_x, hB_blk_0]
  have hBx_cont : ContinuousAt B_x uStar := by
    suffices ∀ S_t : Finset (Fin T),
        ContinuousAt (fun u ↦ ∑ t ∈ S_t, (B_blk t u) ^ 2) uStar from
      (this Finset.univ).sqrt
    intro S_t; induction S_t using Finset.induction_on with
    | empty => simpa using continuousAt_const
    | insert t S_t htS ih =>
        simp only [Finset.sum_insert htS]; exact ((hB_blk_cont t).pow 2).add ih
  let B_z : CondensedVec T m → ℝ := fun u ↦
    (τ_z + ρ + θ)⁻¹ * ((τ_z + 1) * ‖u - uStar‖ + ρ * ‖E.couplingMap‖ * B_x u)
  have hBz_0 : B_z uStar = 0 := by simp [B_z, hBx_0]
  have hBz_cont : ContinuousAt B_z uStar :=
    continuousAt_const.mul
      ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const).norm).add
        (continuousAt_const.mul hBx_cont))
  let B_lam : CondensedVec T m → ℝ := fun u ↦
    ‖u - uStar‖ + ρ * (‖E.couplingMap‖ * B_x u + B_z u)
  have hBlam_0 : B_lam uStar = 0 := by simp [B_lam, hBx_0, hBz_0]
  have hBlam_cont : ContinuousAt B_lam uStar :=
    (continuousAt_id.sub continuousAt_const).norm.add
      (continuousAt_const.mul ((continuousAt_const.mul hBx_cont).add hBz_cont))
  -- Step 4: Adjoint coercivity and continuity for each multiplier block `μ_next t`
  let ε_mu : ℝ := ε_out / Real.sqrt ((T : ℝ) + 1)
  have hε_mu : 0 < ε_mu := div_pos hε_out (Real.sqrt_pos.2 (by positivity))
  have hmu_blk_ev : ∀ t : Fin T, ∀ᶠ u in 𝓝 uStar,
      ∀ (x_tk : EuclideanSpace ℝ (Fin (n t))) (μ_t : EuclideanSpace ℝ (Fin (r t)))
        (dx : BlockVec n) (dz lam_next : DualVec m),
        ‖x_tk - xStar t‖ ≤ B_blk t u →
        ‖lam_next - lamStar‖ ≤ B_lam u →
        ‖E.diagMap dx‖ ≤ ‖E.diagMap‖ * B_x u + ‖u - uStar‖ →
        ‖dz‖ ≤ B_z u + ‖u - uStar‖ →
        gradient (E.f t) x_tk + cGradMul (E.c t) x_tk μ_t + adjointMulVec (E.A t) lam_next -
          E.dualPerturbX ρ τ_x t dx dz = 0 →
        ‖μ_t - muStar t‖ < ε_mu :=
    fun t ↦ eventually_multiplier_error_lt E hf hEq hA7.1 hsurj_star (lt_trans hρ₃ hρ) hτx uStar
      B_blk B_x B_z B_lam hB_blk_0 hB_blk_cont hBx_0 hBx_cont hBz_0 hBz_cont hBlam_0 hBlam_cont
      hε_mu t
  -- Step 5: Intersect all `Eventually` conditions at `𝓝 uStar` to obtain `ε₅ > 0`
  have hev_all : ∀ᶠ u in 𝓝 uStar,
      (∀ t, u ∈ Metric.ball uStar (δ_blk t)) ∧
      B_x u < ε_out ∧ B_z u < ε_out ∧ B_lam u < ε_out ∧
      ∀ t : Fin T, ∀ (x_tk : EuclideanSpace ℝ (Fin (n t))) (μ_t : EuclideanSpace ℝ (Fin (r t)))
        (dx : BlockVec n) (dz lam_next : DualVec m),
        ‖x_tk - xStar t‖ ≤ B_blk t u →
        ‖lam_next - lamStar‖ ≤ B_lam u →
        ‖E.diagMap dx‖ ≤ ‖E.diagMap‖ * B_x u + ‖u - uStar‖ →
        ‖dz‖ ≤ B_z u + ‖u - uStar‖ →
        gradient (E.f t) x_tk + cGradMul (E.c t) x_tk μ_t + adjointMulVec (E.A t) lam_next -
          E.dualPerturbX ρ τ_x t dx dz = 0 →
        ‖μ_t - muStar t‖ < ε_mu := by
    have h1 : ∀ᶠ u in 𝓝 uStar, ∀ t, u ∈ Metric.ball uStar (δ_blk t) :=
      Filter.eventually_all.2 fun t ↦ Metric.ball_mem_nhds uStar (hδ_blk t)
    have h2 : ∀ᶠ u in 𝓝 uStar, B_x u < ε_out :=
      hBx_cont.tendsto.eventually (by rw [hBx_0]; exact Iio_mem_nhds hε_out)
    have h3 : ∀ᶠ u in 𝓝 uStar, B_z u < ε_out :=
      hBz_cont.tendsto.eventually (by rw [hBz_0]; exact Iio_mem_nhds hε_out)
    have h4 : ∀ᶠ u in 𝓝 uStar, B_lam u < ε_out :=
      hBlam_cont.tendsto.eventually (by rw [hBlam_0]; exact Iio_mem_nhds hε_out)
    have h5 := Filter.eventually_all.2 hmu_blk_ev
    filter_upwards [h1, h2, h3, h4, h5] with u a b c d e using ⟨a, b, c, d, e⟩
  obtain ⟨ε₅, hε₅, hball_ε₅⟩ := Metric.eventually_nhds_iff.1 hev_all
  refine ⟨ε₅, hε₅, fun seq hseq _hA8 hA9 j μ_next hμ_k hu_dist ↦ ?_⟩
  let u_prev := E.condensedState (seq j).x (seq j).z (seq j).lam
  have hu_mem : dist u_prev uStar < ε₅ := by rwa [dist_eq_norm]
  obtain ⟨hu_δ, hBx_lt, hBz_lt, hBlam_lt, hmu_imp⟩ := hball_ε₅ hu_mem
  have hx_blk_le : ∀ t : Fin T, ‖(seq (j + 1)).x t - xStar t‖ ≤ B_blk t u_prev := fun t ↦ by
    obtain ⟨hgx_X, hgx_min⟩ := hgX_min t u_prev (hu_δ t)
    have hgx_min' : IsLocalMinOn
        (fun y ↦ E.blockAugLag ρ t (seq j).x (seq j).z (seq j).lam y +
          (τ_x / 2) * ‖(E.A t).toEuclideanLin (y - (seq j).x t)‖ ^ 2)
        (E.X t) (gX t u_prev) := by
      have heq_fn : (fun y ↦ E.blockAugLag ρ t (seq j).x (seq j).z (seq j).lam y +
          (τ_x / 2) * ‖(E.A t).toEuclideanLin (y - (seq j).x t)‖ ^ 2) =
          blockParamObj E ρ τ_x t u_prev := by
        ext y; exact (blockParamObj_eq E ρ τ_x t (seq j) y).symm
      rwa [heq_fn]
    have hsel := hA9 j t (gX t u_prev) hgx_X hgx_min'
    dsimp only [B_blk]
    split_ifs with hinj
    · simp only [hinj, ↓reduceIte] at hsel
      let γ_t := (exists_norm_le_of_injective
        (L := (E.A t).toEuclideanLin.toContinuousLinearMap) hinj).choose
      have hγ_spec := (exists_norm_le_of_injective
        (L := (E.A t).toEuclideanLin.toContinuousLinearMap) hinj).choose_spec
      have hprev_le : ‖(seq j).x t - xStar t‖ ≤ γ_t⁻¹ * ‖u_prev - uStar‖ := by
        rw [le_inv_mul_iff₀ hγ_spec.1]
        calc γ_t * ‖(seq j).x t - xStar t‖
            ≤ ‖(E.A t).toEuclideanLin ((seq j).x t - xStar t)‖ := hγ_spec.2 _
          _ = ‖(u_prev - uStar).fst t‖ := by
              simp [u_prev, uStar, BlockProblem.condensedState, map_sub]
          _ ≤ ‖(u_prev - uStar).fst‖ := PiLp.norm_apply_le (u_prev - uStar).fst t
          _ ≤ ‖u_prev - uStar‖ := by
              have hsq : ‖(u_prev - uStar).fst‖ ^ 2 ≤ ‖u_prev - uStar‖ ^ 2 := by
                rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖(u_prev - uStar).snd‖]
              exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2
      have htri1 := norm_sub_le_norm_sub_add_norm_sub ((seq (j + 1)).x t) ((seq j).x t) (xStar t)
      have htri2 := norm_sub_le_norm_sub_add_norm_sub (gX t u_prev) (xStar t) ((seq j).x t)
      rw [norm_sub_rev (xStar t) ((seq j).x t)] at htri2
      linarith
    · simp only [hinj, ↓reduceIte] at hsel
      linarith
  have hx_le : ‖(seq (j + 1)).x - xStar‖ ≤ B_x u_prev := by
    have hsq : ‖(seq (j + 1)).x - xStar‖ ^ 2 ≤ ∑ t : Fin T, (B_blk t u_prev) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      simpa [sq] using mul_self_le_mul_self (norm_nonneg _) (hx_blk_le t)
    exact Real.le_sqrt_of_sq_le hsq
  have hu_norm_sq : ‖u_prev - uStar‖ ^ 2 =
      ‖E.diagMap ((seq j).x - xStar)‖ ^ 2 + ‖(seq j).z - zStar‖ ^ 2 +
        ‖(seq j).lam - lamStar‖ ^ 2 :=
    E.norm_condensedState_sub_sq (seq j).x xStar (seq j).z zStar (seq j).lam lamStar
  have hu_z_le : ‖(seq j).z - zStar‖ ≤ ‖u_prev - uStar‖ := by
    have hsq : ‖(seq j).z - zStar‖ ^ 2 ≤ ‖u_prev - uStar‖ ^ 2 := by
      linarith [hu_norm_sq, sq_nonneg ‖E.diagMap ((seq j).x - xStar)‖,
        sq_nonneg ‖(seq j).lam - lamStar‖]
    exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2
  have hu_lam_le : ‖(seq j).lam - lamStar‖ ≤ ‖u_prev - uStar‖ := by
    have hsq : ‖(seq j).lam - lamStar‖ ^ 2 ≤ ‖u_prev - uStar‖ ^ 2 := by
      linarith [hu_norm_sq, sq_nonneg ‖E.diagMap ((seq j).x - xStar)‖,
        sq_nonneg ‖(seq j).z - zStar‖]
    exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2
  have hz_le : ‖(seq (j + 1)).z - zStar‖ ≤ B_z u_prev := by
    have hstar_fixed : (τ_z + ρ + θ)⁻¹ •
        (τ_z • zStar - ρ • (E.couplingMap xStar - E.b) - lamStar) = zStar := by
      have hc0 : E.couplingMap xStar - E.b = -zStar :=
        sub_eq_of_eq_add (by rw [← hA6.2.1]; abel)
      have hl0 : lamStar = -(θ • zStar) := eq_neg_of_add_eq_zero_right hA7.2.1
      have hcomb : τ_z • zStar - ρ • (-zStar) - -(θ • zStar) = (τ_z + ρ + θ) • zStar := by
        ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
      rw [hc0, hl0, hcomb, smul_smul, inv_mul_cancel₀ hdenom_pos.ne', one_smul]
    have hz_diff : (seq (j + 1)).z - zStar = (τ_z + ρ + θ)⁻¹ •
        (τ_z • ((seq j).z - zStar) - ((seq j).lam - lamStar) -
          ρ • E.couplingMap ((seq (j + 1)).x - xStar)) := by
      nth_rw 1 [(hseq.step j).z_eq, ← hstar_fixed]
      rw [← smul_sub]
      congr 1; rw [map_sub]
      ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hz_diff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hdenom_pos]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : ‖τ_z • ((seq j).z - zStar)‖ ≤ τ_z * ‖u_prev - uStar‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτz]
      exact mul_le_mul_of_nonneg_left hu_z_le hτz.le
    have h2 : ‖ρ • E.couplingMap ((seq (j + 1)).x - xStar)‖ ≤ ρ * ‖E.couplingMap‖ * B_x u_prev := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_trans hρ₃ hρ), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((E.couplingMap.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hx_le (norm_nonneg _))) (lt_trans hρ₃ hρ).le
    have htri : ‖τ_z • ((seq j).z - zStar) - ((seq j).lam - lamStar) -
          ρ • E.couplingMap ((seq (j + 1)).x - xStar)‖ ≤
        ‖τ_z • ((seq j).z - zStar)‖ + ‖(seq j).lam - lamStar‖ +
          ‖ρ • E.couplingMap ((seq (j + 1)).x - xStar)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    rw [add_one_mul]
    linarith [htri, h1, hu_lam_le, h2]
  have hlam_le : ‖(seq (j + 1)).lam - lamStar‖ ≤ B_lam u_prev := by
    have hlam_diff : (seq (j + 1)).lam - lamStar =
        ((seq j).lam - lamStar) +
          ρ • (E.couplingMap ((seq (j + 1)).x - xStar) + ((seq (j + 1)).z - zStar)) := by
      rw [(hseq.step j).lam_eq, ← hA6.2.1, map_sub]
      ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hlam_diff]
    have h1 : ‖ρ • (E.couplingMap ((seq (j + 1)).x - xStar) + ((seq (j + 1)).z - zStar))‖ ≤
        ρ * (‖E.couplingMap‖ * B_x u_prev + B_z u_prev) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_trans hρ₃ hρ)]
      exact mul_le_mul_of_nonneg_left
        ((norm_add_le _ _).trans (add_le_add
          ((E.couplingMap.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left hx_le (norm_nonneg _))) hz_le))
        (lt_trans hρ₃ hρ).le
    exact (norm_add_le _ _).trans (add_le_add hu_lam_le h1)
  have hdx_diag_le : ‖E.diagMap (deltaX seq (j + 1))‖ ≤
      ‖E.diagMap‖ * B_x u_prev + ‖u_prev - uStar‖ := by
    have hsplit : E.diagMap (deltaX seq (j + 1)) =
        E.diagMap ((seq (j + 1)).x - xStar) - (u_prev - uStar).fst := by
      ext t; simp [deltaX_succ, u_prev, uStar, BlockProblem.condensedState, map_sub]
    have hufst : ‖(u_prev - uStar).fst‖ ≤ ‖u_prev - uStar‖ := by
      have hsq : ‖(u_prev - uStar).fst‖ ^ 2 ≤ ‖u_prev - uStar‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖(u_prev - uStar).snd‖]
      exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2
    rw [hsplit]
    exact (norm_sub_le _ _).trans (add_le_add
      ((E.diagMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx_le (norm_nonneg _))) hufst)
  have hdz_le : ‖deltaZ θ τ_z seq (j + 1)‖ ≤ B_z u_prev + ‖u_prev - uStar‖ := by
    have hsplit : deltaZ θ τ_z seq (j + 1) = ((seq (j + 1)).z - zStar) - ((seq j).z - zStar) := by
      rw [deltaZ_succ]; abel
    rw [hsplit]
    exact (norm_sub_le _ _).trans (add_le_add hz_le hu_z_le)
  have hmu_norm_lt : ‖μ_next - muStar‖ < ε_out := by
    have hsq_lt : ‖μ_next - muStar‖ ^ 2 < ε_out ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hterm_le : ∀ t : Fin T, ‖μ_next t - muStar t‖ ^ 2 ≤ ε_mu ^ 2 := fun t ↦ by
        have hlt := hmu_imp t ((seq (j + 1)).x t) (μ_next t) (deltaX seq (j + 1))
          (deltaZ θ τ_z seq (j + 1)) (seq (j + 1)).lam (hx_blk_le t) hlam_le hdx_diag_le hdz_le
          (hμ_k t)
        simpa [sq] using mul_self_le_mul_self (norm_nonneg _) hlt.le
      have hsum_le : (∑ t : Fin T, ‖μ_next t - muStar t‖ ^ 2) ≤ (T : ℝ) * ε_mu ^ 2 := by
        calc (∑ t : Fin T, ‖μ_next t - muStar t‖ ^ 2)
            ≤ ∑ _t : Fin T, ε_mu ^ 2 := Finset.sum_le_sum fun t _ ↦ hterm_le t
          _ = (T : ℝ) * ε_mu ^ 2 := by simp [nsmul_eq_mul]
      have hT_lt : (T : ℝ) * ε_mu ^ 2 < ε_out ^ 2 := by
        have hT1_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
        dsimp only [ε_mu]
        rw [div_pow, Real.sq_sqrt hT1_pos.le, mul_div_assoc', div_lt_iff₀ hT1_pos,
          mul_comm (ε_out ^ 2)]
        exact mul_lt_mul_of_pos_right (lt_add_one (T : ℝ)) (sq_pos_of_pos hε_out)
      exact lt_of_le_of_lt hsum_le hT_lt
    by_contra! hge
    exact not_le_of_gt hsq_lt (by simpa [sq] using mul_self_le_mul_self hε_out.le hge)
  exact ⟨lt_of_le_of_lt hx_le hBx_lt, lt_of_le_of_lt hz_le hBz_lt,
    hmu_norm_lt, lt_of_le_of_lt hlam_le hBlam_lt⟩

end SubproblemSensitivity


/-! ### 2. Convergence of Perturbation Residuals (Lemma 10) -/

section ResidualConvergence

variable {T : ℕ} {n : Fin T → ℕ} {m : ℕ}

/-- **Lemma 10: Convergence of primal and dual perturbation residuals to zero**
(`\label{lemma:convergence_of_residuals}`, `local_convergence.tex:216-218`): under Assumptions
(A1)–(A4) and $\rho, \theta, \tau_z > 0$, $\tau_x \ge 0$ with $\eta_x > 0$ and $\eta_z > 0$,
along any Algorithm 1 sequence `seq`, the increments $\Delta z^k$, $D \Delta x^k$, and the
perturbation sequences $p^k$ and $d^k$ (hence $(p^k, d^k)$) all converge to $0$ as
$k \to \infty$. -/
theorem BlockProblem.tendsto_perturbations_zero (P : BlockProblem T n m)
    (hP : P.HasStandingAssumptions)
    {ρ θ τ_x τ_z : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (hτx : 0 ≤ τ_x) (hτz : 0 < τ_z)
    (hηx : 0 < etaX T ρ τ_x) (hηz : 0 < etaZ θ ρ τ_z)
    {seq : ℕ → BlockIterate T n m} (hseq : P.IsJacobiSeq ρ θ τ_x τ_z seq) :
    Tendsto (deltaZ θ τ_z seq) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ P.diagMap (deltaX seq k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ P.primalPerturb (seq k)) atTop (𝓝 0) ∧
      Tendsto (P.dualPerturb ρ θ τ_x τ_z seq) atTop (𝓝 0) ∧
      Tendsto (P.perturbParam ρ θ τ_x τ_z seq) atTop (𝓝 0) := by
  let term : ℕ → ℝ := fun j ↦
    etaX T ρ τ_x * (∑ t : Fin T, ‖(P.A t).toEuclideanLin (deltaX seq (j + 1) t)‖ ^ 2) +
      etaZ θ ρ τ_z * (‖deltaZ θ τ_z seq (j + 1)‖ ^ 2 + ‖deltaZ θ τ_z seq j‖ ^ 2)
  have hterm_nn : ∀ j, 0 ≤ term j := fun j ↦
    add_nonneg (mul_nonneg hηx.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (mul_nonneg hηz.le (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hterm_le : ∀ j, term j ≤
      P.lyapunovSeq ρ θ τ_x τ_z seq j - P.lyapunovSeq ρ θ τ_x τ_z seq (j + 1) := fun j ↦ by
    have hd := P.lyapunov_descent hP.one_le_blocks hρ hθ hτz hseq (Nat.succ_pos j)
    rw [BlockProblem.deltaPhi_def] at hd
    dsimp only [term] at hd ⊢
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hd
    have hx_le_both :
        etaX T ρ τ_x * (∑ t : Fin T, ‖(P.A t).toEuclideanLin (deltaX seq (j + 1) t)‖ ^ 2) ≤
          etaX T ρ τ_x * ∑ t : Fin T,
            (‖(P.A t).toEuclideanLin (deltaX seq (j + 1) t)‖ ^ 2 +
              ‖(P.A t).toEuclideanLin (deltaX seq j t)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun _ _ ↦ le_add_of_nonneg_right (sq_nonneg _)) hηx.le
    linarith [hd, hx_le_both]
  let M_top : ℝ := max (P.lyapunovSeq ρ θ τ_x τ_z seq 0 - P.lyapunovLowerBound) 0
  have hsum_le : ∀ N : ℕ, (∑ j ∈ Finset.range N, term j) ≤ M_top := fun N ↦ by
    have htele : (∑ j ∈ Finset.range N,
        (P.lyapunovSeq ρ θ τ_x τ_z seq j - P.lyapunovSeq ρ θ τ_x τ_z seq (j + 1))) =
        P.lyapunovSeq ρ θ τ_x τ_z seq 0 - P.lyapunovSeq ρ θ τ_x τ_z seq N := by
      induction N with
      | zero => simp
      | succ r ih => rw [Finset.sum_range_succ, ih]; ring
    have h1 : (∑ j ∈ Finset.range N, term j) ≤
        P.lyapunovSeq ρ θ τ_x τ_z seq 0 - P.lyapunovSeq ρ θ τ_x τ_z seq N :=
      (Finset.sum_le_sum fun j _ ↦ hterm_le j).trans (le_of_eq htele)
    rcases eq_or_ne N 0 with rfl | hN
    · simp only [sub_self] at h1
      exact h1.trans (le_max_right _ _)
    · have hlb := (P.lyapunovSeq_ge_lowerBound hP hρ hθ hτx hτz hηx.le hηz.le hseq
        (Nat.pos_of_ne_zero hN)).1
      exact h1.trans ((by linarith : P.lyapunovSeq ρ θ τ_x τ_z seq 0 -
        P.lyapunovSeq ρ θ τ_x τ_z seq N ≤
          P.lyapunovSeq ρ θ τ_x τ_z seq 0 - P.lyapunovLowerBound).trans (le_max_left _ _))
  have hterm_zero : Tendsto term atTop (𝓝 0) :=
    (summable_of_sum_range_le hterm_nn hsum_le).tendsto_atTop_zero
  -- 1. `deltaZ → 0`
  have hdz_succ_sq : Tendsto (fun j ↦ ‖deltaZ θ τ_z seq (j + 1)‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun j ↦ (le_div_iff₀ hηz).2 ?_)
      (by simpa using hterm_zero.div_const (etaZ θ ρ τ_z))
    have hnn1 : 0 ≤ etaX T ρ τ_x *
        ∑ t : Fin T, ‖(P.A t).toEuclideanLin (deltaX seq (j + 1) t)‖ ^ 2 :=
      mul_nonneg hηx.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hnn2 : 0 ≤ etaZ θ ρ τ_z * ‖deltaZ θ τ_z seq j‖ ^ 2 :=
      mul_nonneg hηz.le (sq_nonneg _)
    dsimp only [term]
    rw [mul_add, mul_comm _ (etaZ θ ρ τ_z)]
    linarith
  have hdz_succ_norm : Tendsto (fun j ↦ ‖deltaZ θ τ_z seq (j + 1)‖) atTop (𝓝 0) := by
    have h := hdz_succ_sq.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using h
  have hdz_zero : Tendsto (deltaZ θ τ_z seq) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).1 (tendsto_zero_iff_norm_tendsto_zero.2 hdz_succ_norm)
  -- 2. `P.diagMap (deltaX seq k) → 0`
  have hdx_succ_sq : Tendsto (fun j ↦ ‖P.diagMap (deltaX seq (j + 1))‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun j ↦ (le_div_iff₀ hηx).2 ?_)
      (by simpa using hterm_zero.div_const (etaX T ρ τ_x))
    rw [P.norm_diagMap_sq]
    have hnn2 : 0 ≤ etaZ θ ρ τ_z *
        (‖deltaZ θ τ_z seq (j + 1)‖ ^ 2 + ‖deltaZ θ τ_z seq j‖ ^ 2) :=
      mul_nonneg hηz.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
    dsimp only [term]
    rw [mul_comm _ (etaX T ρ τ_x)]
    linarith
  have hdx_succ_norm : Tendsto (fun j ↦ ‖P.diagMap (deltaX seq (j + 1))‖) atTop (𝓝 0) := by
    have h := hdx_succ_sq.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using h
  have hdx_zero : Tendsto (fun k ↦ P.diagMap (deltaX seq k)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).1 (tendsto_zero_iff_norm_tendsto_zero.2 hdx_succ_norm)
  -- 3. `p^k = P.primalPerturb (seq k) → 0`
  have hdenom_ne : τ_z + ρ + θ ≠ 0 := by linarith
  have hp_succ : Tendsto (fun j ↦ P.primalPerturb (seq (j + 1))) atTop (𝓝 0) := by
    have heq : (fun j ↦ P.primalPerturb (seq (j + 1))) = fun j ↦
        ρ⁻¹ • (-((θ + τ_z) • deltaZ θ τ_z seq (j + 1)) + τ_z • deltaZ θ τ_z seq j) := by
      ext j i
      have h1 : P.primalPerturb (seq (j + 1)) = ρ⁻¹ • deltaLam seq (j + 1) := by
        have hd : deltaLam seq (j + 1) = ρ • P.primalPerturb (seq (j + 1)) := by
          simp [deltaLam_succ, (hseq.step j).lam_eq, BlockProblem.primalPerturb_apply]
        rw [hd, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
      have h2 := P.deltaLam_eq hτz.ne' hdenom_ne hseq (Nat.succ_pos j)
      rw [h1, h2]
      rfl
    rw [heq]
    have hdz1 : Tendsto (fun j ↦ deltaZ θ τ_z seq (j + 1)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).2 hdz_zero
    simpa using (((hdz1.const_smul (θ + τ_z)).neg).add (hdz_zero.const_smul τ_z)).const_smul ρ⁻¹
  have hp_zero : Tendsto (fun k ↦ P.primalPerturb (seq k)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).1 hp_succ
  -- 4. `d^k = P.dualPerturb ρ θ τ_x τ_z seq k → 0` and `(p^k, d^k) → 0`
  have hd_t_zero : ∀ t : Fin T,
      Tendsto (fun k ↦ P.dualPerturbX ρ τ_x t (deltaX seq k) (deltaZ θ τ_z seq k))
        atTop (𝓝 0) := fun t ↦ by
    have h_s : ∀ s : Fin T, Tendsto (fun k ↦ (P.A s).toEuclideanLin (deltaX seq k s))
        atTop (𝓝 0) := fun s ↦
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin T ↦ DualVec m) s).continuous.tendsto 0).comp hdx_zero
    have hex : Tendsto (fun k ↦ P.couplingMapExcept t (deltaX seq k)) atTop (𝓝 0) := by
      rw [show (fun k ↦ P.couplingMapExcept t (deltaX seq k)) =
          fun k ↦ ∑ s ∈ Finset.univ.erase t, (P.A s).toEuclideanLin (deltaX seq k s) by
        ext k i; simp [BlockProblem.couplingMapExcept_apply]]
      suffices ∀ S_t : Finset (Fin T),
          Tendsto (fun k ↦ ∑ s ∈ S_t, (P.A s).toEuclideanLin (deltaX seq k s)) atTop (𝓝 0) from
        this (Finset.univ.erase t)
      intro S_t; induction S_t using Finset.induction_on with
      | empty => simp
      | insert s S_t hsS ih =>
          simp only [Finset.sum_insert hsS]
          simpa [add_zero] using (h_s s).add ih
    have ht1 : Tendsto (fun k ↦ ρ • adjointMulVec (P.A t) (P.couplingMapExcept t (deltaX seq k)))
        atTop (𝓝 0) := by
      simpa using ((adjointMulVec (P.A t)).continuous.tendsto 0 |>.comp hex).const_smul ρ
    have ht2 : Tendsto (fun k ↦ ρ • adjointMulVec (P.A t) (deltaZ θ τ_z seq k))
        atTop (𝓝 0) := by
      simpa using ((adjointMulVec (P.A t)).continuous.tendsto 0 |>.comp hdz_zero).const_smul ρ
    have ht3 : Tendsto
        (fun k ↦ τ_x • adjointMulVec (P.A t) ((P.A t).toEuclideanLin (deltaX seq k t)))
        atTop (𝓝 0) := by
      simpa using ((adjointMulVec (P.A t)).continuous.tendsto 0 |>.comp (h_s t)).const_smul τ_x
    simpa [BlockProblem.dualPerturbX_apply] using (ht1.add ht2).sub ht3
  have hd_x_zero : Tendsto
      (fun k ↦ WithLp.toLp 2 (fun t ↦ P.dualPerturbX ρ τ_x t (deltaX seq k) (deltaZ θ τ_z seq k)))
      atTop (𝓝 0) := by
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun t : Fin T ↦ EuclideanSpace ℝ (Fin (n t)))).symm
    rw [← e.map_zero]
    exact (e.continuous.tendsto 0).comp (tendsto_pi_nhds.2 hd_t_zero)
  have hd_z_zero : Tendsto (fun k ↦ dualPerturbZ τ_z (deltaZ θ τ_z seq k)) atTop (𝓝 0) := by
    simpa [dualPerturbZ_apply] using (hdz_zero.const_smul τ_z).neg
  have hd_zero : Tendsto (P.dualPerturb ρ θ τ_x τ_z seq) atTop (𝓝 0) := by
    let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (BlockVec n) (DualVec m)).symm
    rw [BlockProblem.dualPerturb_def, ← e.map_zero]
    exact (e.continuous.tendsto (0, 0)).comp (hd_x_zero.prodMk_nhds hd_z_zero)
  have hpd_zero : Tendsto (P.perturbParam ρ θ τ_x τ_z seq) atTop (𝓝 0) := by
    let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (DualVec m) (DualPerturbVec n m)).symm
    rw [BlockProblem.perturbParam_def, ← e.map_zero]
    exact (e.continuous.tendsto (0, 0)).comp (hp_zero.prodMk_nhds hd_zero)
  exact ⟨hdz_zero, hdx_zero, hp_zero, hd_zero, hpd_zero⟩

end ResidualConvergence

/-! ### 3. Polarization Identities and Positive-Definite Operator $R$ (Lemma 11) -/

section OperatorR

/-- **Lemma 11, Part 1: Inner-product polarization identity** (`\label{lemma:intermediate}`,
`local_convergence.tex:229-232`):
$2 \langle a_1, a_2\rangle = \|a_1 + a_2\|^2 - \|a_1\|^2 - \|a_2\|^2$. -/
theorem two_inner_eq_norm_add_sq_sub {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a₁ a₂ : V) :
    2 * ⟪a₁, a₂⟫_ℝ = ‖a₁ + a₂‖ ^ 2 - ‖a₁‖ ^ 2 - ‖a₂‖ ^ 2 := by
  have h := norm_add_sq_real a₁ a₂
  linarith

/-- Three-point difference form of Lemma 11.1 (`local_convergence.tex:286, 292, 304, 317`):
$2 \langle u - v, w - u\rangle = \|w - v\|^2 - \|w - u\|^2 - \|u - v\|^2$. -/
theorem two_inner_sub_eq_norm_sub_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u v w : V) :
    2 * ⟪u - v, w - u⟫_ℝ = ‖w - v‖ ^ 2 - ‖w - u‖ ^ 2 - ‖u - v‖ ^ 2 := by
  have h := two_inner_eq_norm_add_sq_sub (u - v) (w - u)
  have hadd : (u - v) + (w - u) = w - v := by abel
  rw [hadd] at h
  linarith

/-- Summation operator $E^\top : (u_1, \dots, u_T) \mapsto \sum_{t=1}^T u_t$ on `DiagVec T m`
(`local_convergence.tex:238-240`). -/
@[expose] def sumDiagCLM (T m : ℕ) : DiagVec T m →L[ℝ] DualVec m :=
  ∑ t : Fin T, PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin T ↦ DualVec m) t

@[simp]
theorem sumDiagCLM_apply (T m : ℕ) (u : DiagVec T m) :
    sumDiagCLM T m u = ∑ t : Fin T, u t := by
  simp [sumDiagCLM, sum_apply]

/-- Replication operator $E : v \mapsto (v, \dots, v)$ from `DualVec m` into `DiagVec T m`
(`local_convergence.tex:238-240`). -/
@[expose] def constDiagCLM (T m : ℕ) : DualVec m →L[ℝ] DiagVec T m :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin T ↦ DualVec m)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ (DualVec m))

@[simp]
theorem constDiagCLM_apply (T m : ℕ) (v : DualVec m) (t : Fin T) :
    constDiagCLM T m v t = v := by
  simp [constDiagCLM]

/-- **Weight operator $R = (\rho + \tau_x) I - \rho E E^\top$** on `DiagVec T m`
(`local_convergence.tex:237`). -/
@[expose] def weightedOpR (T m : ℕ) (ρ τ_x : ℝ) : DiagVec T m →L[ℝ] DiagVec T m :=
  (ρ + τ_x) • ContinuousLinearMap.id ℝ (DiagVec T m) -
    ρ • (constDiagCLM T m).comp (sumDiagCLM T m)

@[simp]
theorem weightedOpR_apply (T m : ℕ) (ρ τ_x : ℝ) (u : DiagVec T m) (t : Fin T) :
    weightedOpR T m ρ τ_x u t = (ρ + τ_x) • u t - ρ • ∑ s : Fin T, u s := by
  simp [weightedOpR]

/-- Bilinear evaluation identity $\langle u, R v\rangle = (\rho + \tau_x)\langle u, v\rangle -
\rho \langle \sum_t u_t, \sum_t v_t\rangle$. -/
theorem inner_weightedOpR (T m : ℕ) (ρ τ_x : ℝ) (u v : DiagVec T m) :
    ⟪u, weightedOpR T m ρ τ_x v⟫_ℝ =
      (ρ + τ_x) * ⟪u, v⟫_ℝ - ρ * ⟪∑ t : Fin T, u t, ∑ t : Fin T, v t⟫_ℝ := by
  simp only [weightedOpR, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    inner_sub_right, inner_smul_right]
  congr 2
  rw [PiLp.inner_apply]
  simp only [constDiagCLM_apply, sumDiagCLM_apply, ← sum_inner]

/-- Symmetry of $R$: $\langle u, R v\rangle = \langle v, R u\rangle$. -/
theorem inner_weightedOpR_symm (T m : ℕ) (ρ τ_x : ℝ) (u v : DiagVec T m) :
    ⟪u, weightedOpR T m ρ τ_x v⟫_ℝ = ⟪v, weightedOpR T m ρ τ_x u⟫_ℝ := by
  rw [inner_weightedOpR, inner_weightedOpR, real_inner_comm u v,
    real_inner_comm (∑ t, u t) (∑ t, v t)]

/-- Quadratic-form formula $\|u\|_R^2 = \langle u, R u\rangle = (\rho + \tau_x)\|u\|^2 -
\rho \|\sum_t u_t\|^2$. -/
theorem inner_weightedOpR_self (T m : ℕ) (ρ τ_x : ℝ) (u : DiagVec T m) :
    ⟪u, weightedOpR T m ρ τ_x u⟫_ℝ =
      (ρ + τ_x) * ‖u‖ ^ 2 - ρ * ‖∑ t : Fin T, u t‖ ^ 2 := by
  rw [inner_weightedOpR, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Three-point polarization identity for the $R$-weighted quadratic form
(`local_convergence.tex:304-310`). -/
theorem two_inner_weightedOpR_sub (T m : ℕ) (ρ τ_x : ℝ) (u v w : DiagVec T m) :
    2 * ⟪u - v, weightedOpR T m ρ τ_x (w - u)⟫_ℝ =
      ⟪w - v, weightedOpR T m ρ τ_x (w - v)⟫_ℝ -
        ⟪w - u, weightedOpR T m ρ τ_x (w - u)⟫_ℝ -
        ⟪u - v, weightedOpR T m ρ τ_x (u - v)⟫_ℝ := by
  have hsum_uv : (∑ t : Fin T, (u - v) t) = (∑ t : Fin T, u t) - ∑ t : Fin T, v t := by
    simp [Finset.sum_sub_distrib]
  have hsum_wu : (∑ t : Fin T, (w - u) t) = (∑ t : Fin T, w t) - ∑ t : Fin T, u t := by
    simp [Finset.sum_sub_distrib]
  have hsum_wv : (∑ t : Fin T, (w - v) t) = (∑ t : Fin T, w t) - ∑ t : Fin T, v t := by
    simp [Finset.sum_sub_distrib]
  rw [inner_weightedOpR, inner_weightedOpR_self, inner_weightedOpR_self, inner_weightedOpR_self,
    hsum_uv, hsum_wu, hsum_wv]
  have h1 := two_inner_sub_eq_norm_sub_sq u v w
  have h2 := two_inner_sub_eq_norm_sub_sq (∑ t : Fin T, u t) (∑ t : Fin T, v t) (∑ t : Fin T, w t)
  linear_combination (ρ + τ_x) * h1 - ρ * h2

/-- **Lemma 11, Part 2a: Spectral positive-definiteness bounds for $R$**
(`local_convergence.tex:237, 256-261`): for $\rho \ge 0$ and $T \ge 1$,
$4\,\eta_x \|u\|^2 \le (\tau_x - (T - 1)\rho)\|u\|^2 \le \langle u, R u\rangle \le
(\rho + \tau_x)\|u\|^2$ for all $u \in \mathbb{R}^{Tm}$ (in particular $R \succ 0$ whenever
$\eta_x > 0$). -/
theorem inner_weightedOpR_bounds {T m : ℕ} (hT : 1 ≤ T) {ρ τ_x : ℝ} (hρ : 0 ≤ ρ)
    (u : DiagVec T m) :
    4 * etaX T ρ τ_x * ‖u‖ ^ 2 ≤ (τ_x - ((T : ℝ) - 1) * ρ) * ‖u‖ ^ 2 ∧
      (τ_x - ((T : ℝ) - 1) * ρ) * ‖u‖ ^ 2 ≤ ⟪u, weightedOpR T m ρ τ_x u⟫_ℝ ∧
      ⟪u, weightedOpR T m ρ τ_x u⟫_ℝ ≤ (ρ + τ_x) * ‖u‖ ^ 2 := by
  have hT_ge1 : (1 : ℝ) ≤ T := Nat.one_le_cast.2 hT
  have hcs : ‖∑ t : Fin T, u t‖ ^ 2 ≤ (T : ℝ) * ‖u‖ ^ 2 := by
    have htri : ‖∑ t : Fin T, u t‖ ≤ ∑ t : Fin T, 1 * ‖u t‖ := by
      simpa using norm_sum_le Finset.univ (fun t ↦ u t)
    have hsq1 : ‖∑ t : Fin T, u t‖ ^ 2 ≤ (∑ t : Fin T, 1 * ‖u t‖) ^ 2 := by
      simpa [sq] using mul_self_le_mul_self (norm_nonneg _) htri
    have hsq2 : (∑ t : Fin T, (1 : ℝ) * ‖u t‖) ^ 2 ≤
        (∑ _t : Fin T, (1 : ℝ) ^ 2) * ∑ t : Fin T, ‖u t‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) (fun t ↦ ‖u t‖)
    rw [PiLp.norm_sq_eq_of_L2 _ u]
    refine hsq1.trans (hsq2.trans (le_of_eq ?_))
    simp [nsmul_eq_mul]
  rw [inner_weightedOpR_self]
  refine ⟨?_, ?_, ?_⟩
  · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ‖u‖)
    rw [etaX_apply]
    nlinarith
  · have hmul := mul_le_mul_of_nonneg_left hcs hρ
    have halg : (ρ + τ_x) * ‖u‖ ^ 2 - (τ_x - ((T : ℝ) - 1) * ρ) * ‖u‖ ^ 2 =
        ρ * ((T : ℝ) * ‖u‖ ^ 2) := by ring
    linarith [hmul, halg]
  · linarith [mul_nonneg hρ (sq_nonneg ‖∑ t : Fin T, u t‖)]

/-- **Lemma 11, Part 2b: Quadratic coupling identity** (`\label{lemma:intermediate}`,
`local_convergence.tex:236`): $(\rho + \tau_x)\sum_t \|A_t w_t\|^2 - \rho \|A w\|^2 =
\langle D w, R (D w)\rangle$. -/
theorem BlockProblem.sum_norm_sq_sub_coupling_eq_weightedOpR {T : ℕ} {n : Fin T → ℕ} {m : ℕ}
    (P : BlockProblem T n m) (ρ τ_x : ℝ) (w : BlockVec n) :
    (ρ + τ_x) * (∑ t : Fin T, ‖(P.A t).toEuclideanLin (w t)‖ ^ 2) - ρ * ‖P.couplingMap w‖ ^ 2 =
      ⟪P.diagMap w, weightedOpR T m ρ τ_x (P.diagMap w)⟫_ℝ := by
  rw [inner_weightedOpR_self, P.norm_diagMap_sq]
  congr 2
  rw [BlockProblem.couplingMap_apply]
  rfl

end OperatorR

end

end Papers.arxiv_2112_09027

end
