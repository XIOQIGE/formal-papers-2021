module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehanzeb Chaudhry, Donald Estep, Simon
   Tavener, "A posteriori error analysis for a space-time parallel discretization of parabolic
   partial differential equations", arXiv:2111.00606, https://arxiv.org/abs/2111.00606. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00606.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.BigOperators.Fin

/-!
# Variational Methods, Single-Subdomain Error Accumulation, and Implicit Euler Equivalence

This module formalizes Section 3 of the paper:
1. Space-time polynomial subspaces $W_{p,n}^{q_t, q_s}$ over a spatial finite element subspace
   $V_s^{q_s} \le V$ and temporal polynomial degree $q_t$.
2. The continuous Galerkin (`cG(q_t)`) and discontinuous Galerkin (`dG(q_t)`) variational time
   discretizations (`IsCGSolutionOn`, `IsDGSolutionOn`).
3. Single-slab integration by parts and the single-subdomain error representation lemma
   (Lemma 1, `\eqref{eq:var_prop}` and `\eqref{eq:res_cg_dg}`) for both `cG` and `dG`.
4. The nodal equivalence between the implicit Euler step (`IsImplicitEulerStep`) and the `dG(0)`
   method using right-endpoint quadrature (`implicitEuler_iff_dG0Step`).
5. The discrete `dG(0)` / implicit Euler residual functionals $\mathcal{R}^p(w, v)$ and
   $\widehat{\mathcal{R}}^p(w, v)$ (`implicitEulerResidualSub`) and the fine/coarse single-subdomain
   error accumulation equations `\eqref{eq:fres}` and `\eqref{eq:cres}`.

## Main declarations

- `SlabPoly`: space-time polynomial $w(t) = \sum_{j=0}^{q_t} t^j v_j$ with spatial coefficients
  $v_j \in V_s$.
- `IsCGSolutionOn`, `IsDGSolutionOn`: variational space-time `cG` and `dG` formulations on a
  subdomain subgrid.
- `slabResidual`, `varResidualCG`, `varResidualDG`: adjoint-weighted space-time residuals.
- `singleSubdomain_error_rep_dg`, `singleSubdomain_error_rep_cg`: Lemma 1 (`\eqref{eq:var_prop}`).
- `IsImplicitEulerStep`, `IsDG0RightRuleStep`, `implicitEuler_iff_dG0Step`: Section 3.3 nodal
  equivalence between implicit Euler and `dG(0)`.
- `implicitEulerResidualStep`, `implicitEulerResidualSub`, `implicitEuler_error_rep`: discrete
  Euler residual and `\eqref{eq:fres}` / `\eqref{eq:cres}`.

## Source correspondence

- `\eqref{Vspacetimef}`, `\eqref{eq:fine_solv_one_dt_cg}`, `\eqref{eq:fine_solv_one_dt_dg}`
  (`Parareal_PDE.tex`): `SlabPoly`, `IsCGSolutionOn`,
  `IsDGSolutionOn`.
- Lemma 1 (`\eqref{eq:var_prop}`, `\eqref{eq:res_cg_dg}`): `varResidualCG`, `varResidualDG`,
  `singleSubdomain_error_rep_dg`, `singleSubdomain_error_rep_cg`.
- Section 3.3 (`\label{sec:be_as_dg0}`, `\eqref{eq:be_step_fine}`): `IsImplicitEulerStep`,
  `IsDG0RightRuleStep`, `implicitEuler_iff_dG0Step`.
- `\eqref{eq:fine_scale_residual_I}`–`\eqref{eq:cres}`: `implicitEulerResidualStep`,
  `implicitEulerResidualSub`, `implicitEuler_error_rep`.

## Formalization Notes

- In `\eqref{eq:var_prop}` (`Parareal_PDE.tex`, line 621) and `\eqref{eq:err_sing_int}` (line 654),
  the jump term is written with $[\fsolnDG]_{n,p}$ inside the proof text while the statement has
  $[\fsolnDG]_{n-1,p}$. Using `[w]_{n-1} = w_{n-1}^+ - w_{n-1}^-` at the left endpoint $t_{n-1}$
  telescopes $\sum_{n=1}^N$ cleanly to $(w_N^- - w_0^-) + \dots$ as proved below.
-/

namespace Papers.arxiv_2111_00606

open scoped InnerProductSpace
open MeasureTheory intervalIntegral

public section

universe u v

section SpaceTimePolynomials

variable {H : Type u} {V : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Continuous Galerkin `cG(q_t)` solution predicate on a subgrid: each slab restriction is in
$W_{p,n}^{q_t, q_s}$, matches endpoints continuously ($U_n^+ = U_n^-$ and
$U_{n+1}^- = U_n(t_{n+1})$), and satisfies `\eqref{eq:fine_solv_one_dt_cg}` against all degree
$q_t - 1$ test functions. -/
def IsCGSolutionOn (sys : ParabolicSystem H V) {a₀ b₀ : ℝ} (grid : SubgridPartition a₀ b₀)
    (q_t : ℕ) (Vs : Submodule ℝ V) (tr : PiecewiseTrajectory a₀ b₀ grid V) : Prop :=
  (∀ n : Fin grid.N, ∃ w : SlabPoly q_t Vs,
    (∀ t, tr.slab n t = w.eval t) ∧ (∀ t, tr.slabDot n t = w.derivV t) ∧
      tr.rightLim n = w.eval (grid.t n.castSucc) ∧
      tr.leftLim n = w.eval (grid.t n.succ)) ∧
  (∀ n : Fin grid.N, tr.jump n = 0) ∧
  (∀ n : Fin grid.N, ∀ v : SlabPoly (q_t - 1) Vs,
    ∫ t in grid.t n.castSucc..grid.t n.succ, ⟪sys.ι (tr.slabDot n t), sys.ι (v.eval t)⟫_ℝ =
      ∫ t in grid.t n.castSucc..grid.t n.succ, -sys.a (tr.slab n t) (v.eval t) +
        sys.l (v.eval t))

/-- Discontinuous Galerkin `dG(q_t)` solution predicate on a subgrid: each slab restriction is in
$W_{p,n}^{q_t, q_s}$ and satisfies `\eqref{eq:fine_solv_one_dt_dg}` against all degree $q_t$ test
functions. -/
def IsDGSolutionOn (sys : ParabolicSystem H V) {a₀ b₀ : ℝ} (grid : SubgridPartition a₀ b₀)
    (q_t : ℕ) (Vs : Submodule ℝ V) (tr : PiecewiseTrajectory a₀ b₀ grid V) : Prop :=
  (∀ n : Fin grid.N, ∃ w : SlabPoly q_t Vs,
    (∀ t, tr.slab n t = w.eval t) ∧ (∀ t, tr.slabDot n t = w.derivV t) ∧
      tr.rightLim n = w.eval (grid.t n.castSucc) ∧
      tr.leftLim n = w.eval (grid.t n.succ)) ∧
  (∀ n : Fin grid.N, ∀ v : SlabPoly q_t Vs,
    (∫ t in grid.t n.castSucc..grid.t n.succ, ⟪sys.ι (tr.slabDot n t), sys.ι (v.eval t)⟫_ℝ) +
        ⟪sys.ι (tr.jump n), sys.ι (v.eval (grid.t n.castSucc))⟫_ℝ =
      ∫ t in grid.t n.castSucc..grid.t n.succ, -sys.a (tr.slab n t) (v.eval t) +
        sys.l (v.eval t))

end SpaceTimePolynomials

section SingleSubdomainAnalysis

variable {H : Type u} {V : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Single-slab variational residual without jump term:
$\int_{t_n}^{t_{n+1}} \bigl(l(\phi(t)) - a(U_n(t), \phi(t)) -
(\dot{U}_n(t), \phi(t))_H\bigr)\,dt$. -/
noncomputable def slabResidual (sys : ParabolicSystem H V) {a₀ b₀ : ℝ}
    (grid : SubgridPartition a₀ b₀) (n : Fin grid.N) (uSlab uDot : ℝ → V)
    (φ : ℝ → V) : ℝ :=
  ∫ t in grid.t n.castSucc..grid.t n.succ,
    sys.l (φ t) - sys.a (uSlab t) (φ t) - ⟪sys.ι (uDot t), sys.ι (φ t)⟫_ℝ

/-- Adjoint-weighted continuous Galerkin residual $\mathcal{R}_{\mathrm{Var}}^p(U_{CG}, \phi)$ on a
temporal subdomain (Equation `\eqref{eq:res_cg_dg}`, `Var = CG`). -/
noncomputable def varResidualCG (sys : ParabolicSystem H V) {a₀ b₀ : ℝ}
    (grid : SubgridPartition a₀ b₀) (tr : PiecewiseTrajectory a₀ b₀ grid V)
    (φ : ℝ → V) : ℝ :=
  ∑ n : Fin grid.N, slabResidual sys grid n (tr.slab n) (tr.slabDot n) φ

/-- Adjoint-weighted discontinuous Galerkin residual $\mathcal{R}_{\mathrm{Var}}^p(U_{DG}, \phi)$
on a temporal subdomain (Equation `\eqref{eq:res_cg_dg}`, `Var = DG`). -/
noncomputable def varResidualDG (sys : ParabolicSystem H V) {a₀ b₀ : ℝ}
    (grid : SubgridPartition a₀ b₀) (tr : PiecewiseTrajectory a₀ b₀ grid V)
    (φ : ℝ → V) : ℝ :=
  ∑ n : Fin grid.N,
    (slabResidual sys grid n (tr.slab n) (tr.slabDot n) φ -
      ⟪sys.ι (tr.jump n), sys.ι (φ (grid.t n.castSucc))⟫_ℝ)

/-- Unfolding lemma for `slabResidual`. -/
lemma slabResidual_def (sys : ParabolicSystem H V) {a₀ b₀ : ℝ}
    (grid : SubgridPartition a₀ b₀) (n : Fin grid.N) (uSlab uDot φ : ℝ → V) :
    slabResidual sys grid n uSlab uDot φ =
      ∫ t in grid.t n.castSucc..grid.t n.succ,
        sys.l (φ t) - sys.a (uSlab t) (φ t) - ⟪sys.ι (uDot t), sys.ι (φ t)⟫_ℝ := by
  unfold slabResidual
  rfl

/-- Unfolding lemma for `varResidualCG`. -/
lemma varResidualCG_def (sys : ParabolicSystem H V) {a₀ b₀ : ℝ}
    (grid : SubgridPartition a₀ b₀) (tr : PiecewiseTrajectory a₀ b₀ grid V) (φ : ℝ → V) :
    varResidualCG sys grid tr φ =
      ∑ n : Fin grid.N, slabResidual sys grid n (tr.slab n) (tr.slabDot n) φ := by
  unfold varResidualCG
  rfl

/-- Unfolding lemma for `varResidualDG`. -/
lemma varResidualDG_def (sys : ParabolicSystem H V) {a₀ b₀ : ℝ}
    (grid : SubgridPartition a₀ b₀) (tr : PiecewiseTrajectory a₀ b₀ grid V) (φ : ℝ → V) :
    varResidualDG sys grid tr φ =
      ∑ n : Fin grid.N,
        (slabResidual sys grid n (tr.slab n) (tr.slabDot n) φ -
          ⟪sys.ι (tr.jump n), sys.ι (φ (grid.t n.castSucc))⟫_ℝ) := by
  unfold varResidualDG
  rfl

/-- When jumps vanish (`tr.jump n = 0`), the `dG` residual coincides with the `cG` residual. -/
lemma varResidualDG_eq_varResidualCG_of_jump_eq_zero (sys : ParabolicSystem H V) {a₀ b₀ : ℝ}
    (grid : SubgridPartition a₀ b₀) (tr : PiecewiseTrajectory a₀ b₀ grid V) (φ : ℝ → V)
    (hjump : ∀ n : Fin grid.N, tr.jump n = 0) :
    varResidualDG sys grid tr φ = varResidualCG sys grid tr φ := by
  rw [varResidualDG_def, varResidualCG_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [hjump n, map_zero, inner_zero_left, sub_zero]

/-- Single-slab integration by parts for the error $e_n(t) = u(t) - U_n(t)$ paired with the
backward adjoint $\phi(t)$ (Equations `\eqref{eq:lem_err_acc_1}`–`\eqref{eq:err_sing_int}`). -/
lemma slab_error_accumulation (sys : ParabolicSystem H V)
    {a₀ b₀ : ℝ} (grid : SubgridPartition a₀ b₀) (n : Fin grid.N)
    {u uDot φ φDot : ℝ → V}
    (hu_sol : IsWeakParabolicSolutionOn sys a₀ b₀ u (fun t ↦ sys.ι (uDot t)))
    (hφ_sol : IsWeakAdjointSolutionOn sys a₀ b₀ φ (fun t ↦ sys.ι (φDot t)))
    (hu_cont : ContinuousOn (fun t ↦ sys.ι (u t)) (Set.Icc (grid.t n.castSucc) (grid.t n.succ)))
    (hφ_cont : ContinuousOn (fun t ↦ sys.ι (φ t)) (Set.Icc (grid.t n.castSucc) (grid.t n.succ)))
    (hu_deriv : ∀ t ∈ Set.Ioo (grid.t n.castSucc) (grid.t n.succ),
      HasDerivAt (fun s ↦ sys.ι (u s)) (sys.ι (uDot t)) t)
    (hφ_deriv : ∀ t ∈ Set.Ioo (grid.t n.castSucc) (grid.t n.succ),
      HasDerivAt (fun s ↦ sys.ι (φ s)) (sys.ι (φDot t)) t)
    {uSlab uDotSlab : ℝ → V}
    (huSlab_cont : ContinuousOn (fun t ↦ sys.ι (uSlab t))
      (Set.Icc (grid.t n.castSucc) (grid.t n.succ)))
    (huSlab_deriv : ∀ t ∈ Set.Ioo (grid.t n.castSucc) (grid.t n.succ),
      HasDerivAt (fun s ↦ sys.ι (uSlab s)) (sys.ι (uDotSlab t)) t)
    (hIoc_sub : Set.Ioc (grid.t n.castSucc) (grid.t n.succ) ⊆ Set.Ioc a₀ b₀)
    (hint_dt : IntervalIntegrable
      (fun t ↦ ⟪sys.ι (φ t), sys.ι (uDot t - uDotSlab t)⟫_ℝ +
        ⟪sys.ι (φDot t), sys.ι (u t - uSlab t)⟫_ℝ)
      volume (grid.t n.castSucc) (grid.t n.succ)) :
    ⟪sys.ι (φ (grid.t n.succ)), sys.ι (u (grid.t n.succ) - uSlab (grid.t n.succ))⟫_ℝ =
      ⟪sys.ι (φ (grid.t n.castSucc)),
          sys.ι (u (grid.t n.castSucc) - uSlab (grid.t n.castSucc))⟫_ℝ +
        slabResidual sys grid n uSlab uDotSlab φ := by
  let t₀ := grid.t n.castSucc
  let t₁ := grid.t n.succ
  have hle : t₀ ≤ t₁ := grid.node_le_succ n
  let err : ℝ → H := fun t ↦ sys.ι (u t - uSlab t)
  have herr_eq : err = fun t ↦ sys.ι (u t) - sys.ι (uSlab t) := by
    ext t; simp [err, map_sub]
  have herr_cont : ContinuousOn err (Set.Icc t₀ t₁) := by
    rw [herr_eq]
    exact hu_cont.sub huSlab_cont
  have herr_deriv : ∀ t ∈ Set.Ioo t₀ t₁,
      HasDerivAt err (sys.ι (uDot t - uDotSlab t)) t := by
    intro t ht
    rw [herr_eq, map_sub]
    exact (hu_deriv t ht).sub (huSlab_deriv t ht)
  have hprod_cont : ContinuousOn (fun t ↦ ⟪sys.ι (φ t), err t⟫_ℝ) (Set.Icc t₀ t₁) :=
    hφ_cont.inner herr_cont
  have hprod_deriv : ∀ t ∈ Set.Ioo t₀ t₁,
      HasDerivAt (fun s ↦ ⟪sys.ι (φ s), err s⟫_ℝ)
        (⟪sys.ι (φ t), sys.ι (uDot t - uDotSlab t)⟫_ℝ + ⟪sys.ι (φDot t), err t⟫_ℝ) t :=
    fun t ht ↦ HasDerivAt.inner ℝ (hφ_deriv t ht) (herr_deriv t ht)
  have hftc :
      (∫ t in t₀..t₁,
        (⟪sys.ι (φ t), sys.ι (uDot t - uDotSlab t)⟫_ℝ + ⟪sys.ι (φDot t), err t⟫_ℝ)) =
        ⟪sys.ι (φ t₁), err t₁⟫_ℝ - ⟪sys.ι (φ t₀), err t₀⟫_ℝ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hprod_cont hprod_deriv hint_dt
  rw [isWeakAdjointSolutionOn_iff] at hφ_sol
  rw [isWeakParabolicSolutionOn_iff] at hu_sol
  have hweak_pt : ∀ t ∈ Set.Ioc t₀ t₁,
      ⟪sys.ι (-φDot t), err t⟫_ℝ = -sys.a (u t - uSlab t) (φ t) := by
    intro t ht
    have ht_sub := hIoc_sub ht
    simpa [err, map_neg] using hφ_sol t ht_sub (u t - uSlab t)
  have hprimal_pt : ∀ t ∈ Set.Ioc t₀ t₁,
      ⟪sys.ι (uDot t), sys.ι (φ t)⟫_ℝ + sys.a (u t) (φ t) = sys.l (φ t) :=
    fun t ht ↦ hu_sol t (hIoc_sub ht) (φ t)
  have hcomb_pt : ∀ t ∈ Set.Ioc t₀ t₁,
      (⟪sys.ι (φ t), sys.ι (uDot t - uDotSlab t)⟫_ℝ + ⟪sys.ι (φDot t), err t⟫_ℝ) =
        (sys.l (φ t) - sys.a (uSlab t) (φ t) - ⟪sys.ι (uDotSlab t), sys.ι (φ t)⟫_ℝ) := by
    intro t ht
    have hadj := hweak_pt t ht
    have hp := hprimal_pt t ht
    have hlin_a : sys.a (u t - uSlab t) (φ t) = sys.a (u t) (φ t) - sys.a (uSlab t) (φ t) := by
      rw [map_sub, sub_apply]
    have hneg_phi : ⟪sys.ι (-φDot t), err t⟫_ℝ = -⟪sys.ι (φDot t), err t⟫_ℝ := by
      simp [map_neg, inner_neg_left]
    have hswap1 : ⟪sys.ι (φ t), sys.ι (uDot t - uDotSlab t)⟫_ℝ =
        ⟪sys.ι (uDot t), sys.ι (φ t)⟫_ℝ - ⟪sys.ι (uDotSlab t), sys.ι (φ t)⟫_ℝ := by
      rw [real_inner_comm, map_sub, inner_sub_left]
    linarith
  have hint_eq :
      (∫ t in t₀..t₁,
        (⟪sys.ι (φ t), sys.ι (uDot t - uDotSlab t)⟫_ℝ + ⟪sys.ι (φDot t), err t⟫_ℝ)) =
      (∫ t in t₀..t₁,
        (sys.l (φ t) - sys.a (uSlab t) (φ t) - ⟪sys.ι (uDotSlab t), sys.ι (φ t)⟫_ℝ)) :=
    intervalIntegral.integral_congr_ae
      (MeasureTheory.ae_of_all _ fun t ht ↦ hcomb_pt t (Set.uIoc_of_le hle ▸ ht))
  rw [slabResidual_def]
  change ⟪sys.ι (φ t₁), err t₁⟫_ℝ = ⟪sys.ι (φ t₀), err t₀⟫_ℝ +
    ∫ t in t₀..t₁, sys.l (φ t) - sys.a (uSlab t) (φ t) - ⟪sys.ι (uDotSlab t), sys.ι (φ t)⟫_ℝ
  linarith [hftc, hint_eq]

/-- Telescoping jump identity over `grid.N` slabs: summing the per-slab jumps and endpoint
differences yields the exact subdomain boundary pairing. -/
lemma sum_slab_endpoints (a₀ b₀ : ℝ) (grid : SubgridPartition a₀ b₀)
    {u φ : ℝ → V} (sys : ParabolicSystem H V)
    (tr : PiecewiseTrajectory a₀ b₀ grid V)
    (hmatch : ∀ n : Fin grid.N, tr.slab n (grid.t n.castSucc) = tr.rightLim n ∧
      tr.slab n (grid.t n.succ) = tr.leftLim n)
    (hstep : ∀ n : Fin grid.N,
      ⟪sys.ι (φ (grid.t n.succ)), sys.ι (u (grid.t n.succ) - tr.slab n (grid.t n.succ))⟫_ℝ =
        ⟪sys.ι (φ (grid.t n.castSucc)),
            sys.ι (u (grid.t n.castSucc) - tr.slab n (grid.t n.castSucc))⟫_ℝ +
          slabResidual sys grid n (tr.slab n) (tr.slabDot n) φ) :
    ⟪sys.ι (φ b₀), sys.ι (u b₀ - tr.finalVal)⟫_ℝ =
      ⟪sys.ι (φ a₀), sys.ι (u a₀ - tr.initLeft)⟫_ℝ + varResidualDG sys grid tr φ := by
  have hstep' : ∀ n : Fin grid.N,
      ⟪sys.ι (φ (grid.t n.succ)), sys.ι (u (grid.t n.succ) - tr.leftLim n)⟫_ℝ -
        ⟪sys.ι (φ (grid.t n.castSucc)), sys.ι (u (grid.t n.castSucc) - tr.nodeLeft n)⟫_ℝ =
      slabResidual sys grid n (tr.slab n) (tr.slabDot n) φ -
        ⟪sys.ι (tr.jump n), sys.ι (φ (grid.t n.castSucc))⟫_ℝ := by
    intro n
    have hn := hstep n
    have hL := (hmatch n).1
    have hR := (hmatch n).2
    rw [hL, hR] at hn
    have hsplit : u (grid.t n.castSucc) - tr.nodeLeft n =
        (u (grid.t n.castSucc) - tr.rightLim n) + tr.jump n := by
      simp [PiecewiseTrajectory.jump_apply, sub_add_sub_cancel]
    rw [hsplit, map_add, inner_add_right, real_inner_comm (sys.ι (φ (grid.t n.castSucc)))
      (sys.ι (tr.jump n))]
    linarith
  have hsum :
      (∑ n : Fin grid.N,
        (⟪sys.ι (φ (grid.t n.succ)), sys.ι (u (grid.t n.succ) - tr.leftLim n)⟫_ℝ -
          ⟪sys.ι (φ (grid.t n.castSucc)), sys.ι (u (grid.t n.castSucc) - tr.nodeLeft n)⟫_ℝ)) =
      varResidualDG sys grid tr φ := by
    rw [varResidualDG_def]
    exact Finset.sum_congr rfl fun n _ ↦ hstep' n
  let g : ℕ → ℝ := fun k ↦
    if hk : k = 0 then
      ⟪sys.ι (φ (grid.t 0)), sys.ι (u (grid.t 0) - tr.initLeft)⟫_ℝ
    else if hkN : k - 1 < grid.N then
      ⟪sys.ι (φ (grid.t ⟨k, by omega⟩)),
        sys.ι (u (grid.t ⟨k, by omega⟩) - tr.leftLim ⟨k - 1, hkN⟩)⟫_ℝ
    else 0
  have hterm : ∀ n : Fin grid.N,
      ⟪sys.ι (φ (grid.t n.succ)), sys.ι (u (grid.t n.succ) - tr.leftLim n)⟫_ℝ -
        ⟪sys.ι (φ (grid.t n.castSucc)), sys.ι (u (grid.t n.castSucc) - tr.nodeLeft n)⟫_ℝ =
      g ((n : ℕ) + 1) - g (n : ℕ) := by
    intro ⟨k, hk⟩
    congr 1
    · simp only [g, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel, hk, Fin.succ_mk]
    · cases k with
      | zero =>
          simp only [g, ↓reduceDIte, PiecewiseTrajectory.nodeLeft_zero]
          rfl
      | succ k' =>
          have hk' : k' < grid.N := Nat.lt_of_succ_lt hk
          simp only [g, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
            Nat.add_sub_cancel, hk', Fin.castSucc_mk, PiecewiseTrajectory.nodeLeft_succ]
  have hfin : (∑ n : Fin grid.N, (g ((n : ℕ) + 1) - g (n : ℕ))) =
      ∑ k ∈ Finset.range grid.N, (g (k + 1) - g k) :=
    Fin.sum_univ_eq_sum_range (fun k ↦ g (k + 1) - g k) grid.N
  have htele : ∑ k ∈ Finset.range grid.N, (g (k + 1) - g k) = g grid.N - g 0 :=
    Finset.sum_range_sub g grid.N
  have hg0 : g 0 = ⟪sys.ι (φ a₀), sys.ι (u a₀ - tr.initLeft)⟫_ℝ := by
    simp only [g, ↓reduceDIte, grid.hZero]
  have hgN : g grid.N = ⟪sys.ι (φ b₀), sys.ι (u b₀ - tr.finalVal)⟫_ℝ := by
    have hNe : grid.N ≠ 0 := grid.hN.ne'
    have hNm1 : grid.N - 1 < grid.N := Nat.sub_lt grid.hN Nat.one_pos
    have hidx : (⟨grid.N, Nat.lt_succ_self grid.N⟩ : Fin (grid.N + 1)) =
        ⟨grid.N, by omega⟩ := rfl
    simp only [g, hNe, ↓reduceDIte, hNm1, PiecewiseTrajectory.finalVal_def]
    rw [← hidx, grid.hEnd]
  have heq_sum : ∑ n : Fin grid.N,
      (⟪sys.ι (φ (grid.t n.succ)), sys.ι (u (grid.t n.succ) - tr.leftLim n)⟫_ℝ -
        ⟪sys.ι (φ (grid.t n.castSucc)), sys.ι (u (grid.t n.castSucc) - tr.nodeLeft n)⟫_ℝ) =
      g grid.N - g 0 := by
    calc
      _ = ∑ n : Fin grid.N, (g ((n : ℕ) + 1) - g (n : ℕ)) := Finset.sum_congr rfl fun n _ ↦ hterm n
      _ = ∑ k ∈ Finset.range grid.N, (g (k + 1) - g k) := hfin
      _ = g grid.N - g 0 := htele
  linarith [hsum, heq_sum, hg0, hgN]

/-- Lemma 1 (`\eqref{eq:var_prop}` for `dG`): single-subdomain error accumulation for a `dG`
trajectory $U_{DG}$ paired with an adjoint solution $\phi$. -/
theorem singleSubdomain_error_rep_dg (sys : ParabolicSystem H V)
    {a₀ b₀ : ℝ} (grid : SubgridPartition a₀ b₀)
    {u uDot φ φDot : ℝ → V}
    (hu_sol : IsWeakParabolicSolutionOn sys a₀ b₀ u (fun t ↦ sys.ι (uDot t)))
    (hφ_sol : IsWeakAdjointSolutionOn sys a₀ b₀ φ (fun t ↦ sys.ι (φDot t)))
    (hu_cont : ∀ n : Fin grid.N,
      ContinuousOn (fun t ↦ sys.ι (u t)) (Set.Icc (grid.t n.castSucc) (grid.t n.succ)))
    (hφ_cont : ∀ n : Fin grid.N,
      ContinuousOn (fun t ↦ sys.ι (φ t)) (Set.Icc (grid.t n.castSucc) (grid.t n.succ)))
    (hu_deriv : ∀ n : Fin grid.N, ∀ t ∈ Set.Ioo (grid.t n.castSucc) (grid.t n.succ),
      HasDerivAt (fun s ↦ sys.ι (u s)) (sys.ι (uDot t)) t)
    (hφ_deriv : ∀ n : Fin grid.N, ∀ t ∈ Set.Ioo (grid.t n.castSucc) (grid.t n.succ),
      HasDerivAt (fun s ↦ sys.ι (φ s)) (sys.ι (φDot t)) t)
    (tr : PiecewiseTrajectory a₀ b₀ grid V)
    (htr_cont : ∀ n : Fin grid.N,
      ContinuousOn (fun t ↦ sys.ι (tr.slab n t)) (Set.Icc (grid.t n.castSucc) (grid.t n.succ)))
    (htr_deriv : ∀ n : Fin grid.N, ∀ t ∈ Set.Ioo (grid.t n.castSucc) (grid.t n.succ),
      HasDerivAt (fun s ↦ sys.ι (tr.slab n s)) (sys.ι (tr.slabDot n t)) t)
    (hmatch : ∀ n : Fin grid.N, tr.slab n (grid.t n.castSucc) = tr.rightLim n ∧
      tr.slab n (grid.t n.succ) = tr.leftLim n)
    (hIoc_sub : ∀ n : Fin grid.N, Set.Ioc (grid.t n.castSucc) (grid.t n.succ) ⊆ Set.Ioc a₀ b₀)
    (hint : ∀ n : Fin grid.N,
      IntervalIntegrable
        (fun t ↦ ⟪sys.ι (φ t), sys.ι (uDot t - tr.slabDot n t)⟫_ℝ +
          ⟪sys.ι (φDot t), sys.ι (u t - tr.slab n t)⟫_ℝ)
        volume (grid.t n.castSucc) (grid.t n.succ)) :
    ⟪sys.ι (φ b₀), sys.ι (u b₀ - tr.finalVal)⟫_ℝ =
      ⟪sys.ι (φ a₀), sys.ι (u a₀ - tr.initLeft)⟫_ℝ + varResidualDG sys grid tr φ := by
  refine sum_slab_endpoints a₀ b₀ grid sys tr hmatch fun n ↦ ?_
  exact slab_error_accumulation sys grid n hu_sol hφ_sol (hu_cont n) (hφ_cont n)
    (hu_deriv n) (hφ_deriv n) (htr_cont n) (htr_deriv n) (hIoc_sub n) (hint n)

/-- Lemma 1 (`\eqref{eq:var_prop}` for `cG`): single-subdomain error accumulation for a continuous
Galerkin trajectory `tr` (`IsCGSolutionOn`), where the jump terms vanish. -/
theorem singleSubdomain_error_rep_cg (sys : ParabolicSystem H V)
    {a₀ b₀ : ℝ} (grid : SubgridPartition a₀ b₀)
    {u uDot φ φDot : ℝ → V}
    (hu_sol : IsWeakParabolicSolutionOn sys a₀ b₀ u (fun t ↦ sys.ι (uDot t)))
    (hφ_sol : IsWeakAdjointSolutionOn sys a₀ b₀ φ (fun t ↦ sys.ι (φDot t)))
    (hu_cont : ∀ n : Fin grid.N,
      ContinuousOn (fun t ↦ sys.ι (u t)) (Set.Icc (grid.t n.castSucc) (grid.t n.succ)))
    (hφ_cont : ∀ n : Fin grid.N,
      ContinuousOn (fun t ↦ sys.ι (φ t)) (Set.Icc (grid.t n.castSucc) (grid.t n.succ)))
    (hu_deriv : ∀ n : Fin grid.N, ∀ t ∈ Set.Ioo (grid.t n.castSucc) (grid.t n.succ),
      HasDerivAt (fun s ↦ sys.ι (u s)) (sys.ι (uDot t)) t)
    (hφ_deriv : ∀ n : Fin grid.N, ∀ t ∈ Set.Ioo (grid.t n.castSucc) (grid.t n.succ),
      HasDerivAt (fun s ↦ sys.ι (φ s)) (sys.ι (φDot t)) t)
    (q_t : ℕ) (Vs : Submodule ℝ V) (tr : PiecewiseTrajectory a₀ b₀ grid V)
    (hcg : IsCGSolutionOn sys grid q_t Vs tr)
    (htr_cont : ∀ n : Fin grid.N,
      ContinuousOn (fun t ↦ sys.ι (tr.slab n t)) (Set.Icc (grid.t n.castSucc) (grid.t n.succ)))
    (htr_deriv : ∀ n : Fin grid.N, ∀ t ∈ Set.Ioo (grid.t n.castSucc) (grid.t n.succ),
      HasDerivAt (fun s ↦ sys.ι (tr.slab n s)) (sys.ι (tr.slabDot n t)) t)
    (hmatch : ∀ n : Fin grid.N, tr.slab n (grid.t n.castSucc) = tr.rightLim n ∧
      tr.slab n (grid.t n.succ) = tr.leftLim n)
    (hIoc_sub : ∀ n : Fin grid.N, Set.Ioc (grid.t n.castSucc) (grid.t n.succ) ⊆ Set.Ioc a₀ b₀)
    (hint : ∀ n : Fin grid.N,
      IntervalIntegrable
        (fun t ↦ ⟪sys.ι (φ t), sys.ι (uDot t - tr.slabDot n t)⟫_ℝ +
          ⟪sys.ι (φDot t), sys.ι (u t - tr.slab n t)⟫_ℝ)
        volume (grid.t n.castSucc) (grid.t n.succ)) :
    ⟪sys.ι (φ b₀), sys.ι (u b₀ - tr.finalVal)⟫_ℝ =
      ⟪sys.ι (φ a₀), sys.ι (u a₀ - tr.initLeft)⟫_ℝ + varResidualCG sys grid tr φ := by
  rw [← varResidualDG_eq_varResidualCG_of_jump_eq_zero sys grid tr φ hcg.2.1]
  exact singleSubdomain_error_rep_dg sys grid hu_sol hφ_sol hu_cont hφ_cont hu_deriv hφ_deriv
    tr htr_cont htr_deriv hmatch hIoc_sub hint

end SingleSubdomainAnalysis

section ImplicitEulerDG0Equivalence

variable {H : Type u} {V : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Implicit (backward) Euler single-step equation `\eqref{eq:be_step_fine}` on $\mathcal{I}_n$:
$(U_n, v)_H = (U_{n-1}, v)_H + \Delta t_n (-a(U_n, v) + l(v))$ for all $v \in V_s$. -/
def IsImplicitEulerStep (sys : ParabolicSystem H V) (Vs : Submodule ℝ V)
    (dt : ℝ) (U_prev U_curr : V) : Prop :=
  U_curr ∈ Vs ∧
    ∀ v ∈ Vs, ⟪sys.ι U_curr, sys.ι v⟫_ℝ =
      ⟪sys.ι U_prev, sys.ι v⟫_ℝ + dt * (-sys.a U_curr v + sys.l v)

/-- `dG(0)` single-step variational formulation (`\eqref{eq:fine_solv_one_dt_dg}` with $q_t = 0$ and
right-endpoint quadrature): constant-in-time test and trial functions on $\mathcal{I}_n$ with
jump $[U]_{n-1} = U_n - U_{n-1}$. -/
def IsDG0RightRuleStep (sys : ParabolicSystem H V) {a₀ b₀ : ℝ}
    (grid : SubgridPartition a₀ b₀) (n : Fin grid.N) (Vs : Submodule ℝ V)
    (U_prev U_curr : V) : Prop :=
  ∃ w : SlabPoly 0 Vs, w.eval (grid.t n.succ) = U_curr ∧
    ∀ v : SlabPoly 0 Vs,
      (∫ _t in grid.t n.castSucc..grid.t n.succ,
          ⟪sys.ι (w.derivV _t), sys.ι (v.eval _t)⟫_ℝ) +
        ⟪sys.ι (w.eval (grid.t n.castSucc) - U_prev), sys.ι (v.eval (grid.t n.castSucc))⟫_ℝ =
      grid.dt n * (-sys.a (w.eval (grid.t n.succ)) (v.eval (grid.t n.succ)) +
        sys.l (v.eval (grid.t n.succ)))

/-- Nodal equivalence (Section 3.3): the implicit Euler step
`\eqref{eq:be_step_fine}` is equivalent to the `dG(0)` right-rule step. -/
theorem implicitEuler_iff_dG0Step (sys : ParabolicSystem H V) {a₀ b₀ : ℝ}
    (grid : SubgridPartition a₀ b₀) (n : Fin grid.N) (Vs : Submodule ℝ V)
    (U_prev U_curr : V) :
    IsImplicitEulerStep sys Vs (grid.dt n) U_prev U_curr ↔
      IsDG0RightRuleStep sys grid n Vs U_prev U_curr := by
  constructor
  · rintro ⟨hmem, hbe⟩
    refine ⟨⟨fun _ ↦ ⟨U_curr, hmem⟩⟩, by simp, fun v ↦ ?_⟩
    simp only [SlabPoly.derivV_zero, map_zero, inner_zero_left, intervalIntegral.integral_zero,
      zero_add, SlabPoly.eval_zero_deg]
    rw [map_sub, inner_sub_left]
    have hv := hbe (v.coeff 0 : V) (v.coeff 0).2
    linarith
  · rintro ⟨w, hw, hdg⟩
    have hmem : U_curr ∈ Vs := by
      rw [← hw]
      simp only [SlabPoly.eval_zero_deg]
      exact (w.coeff 0).2
    refine ⟨hmem, fun v hv ↦ ?_⟩
    have htest := hdg ⟨fun _ ↦ ⟨v, hv⟩⟩
    simp only [SlabPoly.derivV_zero, map_zero, inner_zero_left, intervalIntegral.integral_zero,
      zero_add, SlabPoly.eval_zero_deg] at htest
    have hw0 : (w.coeff 0 : V) = U_curr := by
      simpa [SlabPoly.eval_zero_deg] using hw
    rw [hw0, map_sub, inner_sub_left] at htest
    linarith

/-- Single-step residual $\mathcal{R}_n^p(w, v)$ (`\eqref{eq:fine_scale_residual_I}` /
`\eqref{eq:coarse_scale_residual_I}`) for a piecewise-constant (`dG(0)`) trajectory $w_n$ on
subgrid interval $\mathcal{I}_n^p$ with jump $w_n - w_{n-1}$ at $t_{n-1}^p$:
$\int_{t_{n-1}}^{t_n} (l(v(t)) - a(w_n, v(t)))\,dt - (w_n - w_{n-1}, v^+(t_{n-1}))_H$. -/
noncomputable def implicitEulerResidualStep (sys : ParabolicSystem H V) {a₀ b₀ : ℝ}
    (grid : SubgridPartition a₀ b₀) (n : Fin grid.N) (w_prev w_curr : V)
    (v : ℝ → V) : ℝ :=
  (∫ t in grid.t n.castSucc..grid.t n.succ, sys.l (v t) - sys.a w_curr (v t)) -
    ⟪sys.ι (w_curr - w_prev), sys.ι (v (grid.t n.castSucc))⟫_ℝ

/-- Unfolding lemma for `implicitEulerResidualStep`. -/
lemma implicitEulerResidualStep_def (sys : ParabolicSystem H V) {a₀ b₀ : ℝ}
    (grid : SubgridPartition a₀ b₀) (n : Fin grid.N) (w_prev w_curr : V)
    (v : ℝ → V) :
    implicitEulerResidualStep sys grid n w_prev w_curr v =
      (∫ t in grid.t n.castSucc..grid.t n.succ, sys.l (v t) - sys.a w_curr (v t)) -
        ⟪sys.ι (w_curr - w_prev), sys.ι (v (grid.t n.castSucc))⟫_ℝ := by
  unfold implicitEulerResidualStep
  rfl

/-- Subdomain implicit Euler (`dG(0)`) residual $\mathcal{R}^p(w, v) = \sum_{n=1}^{N_p}
\mathcal{R}_n^p(w, v)$ (`\eqref{eq:fine_scale_residual}` / `\eqref{eq:coarse_scale_residual}`). -/
noncomputable def implicitEulerResidualSub (sys : ParabolicSystem H V) {a₀ b₀ : ℝ}
    (grid : SubgridPartition a₀ b₀) (w : Fin (grid.N + 1) → V) (v : ℝ → V) : ℝ :=
  ∑ n : Fin grid.N, implicitEulerResidualStep sys grid n (w n.castSucc) (w n.succ) v

/-- Unfolding lemma for `implicitEulerResidualSub`. -/
lemma implicitEulerResidualSub_def (sys : ParabolicSystem H V) {a₀ b₀ : ℝ}
    (grid : SubgridPartition a₀ b₀) (w : Fin (grid.N + 1) → V) (v : ℝ → V) :
    implicitEulerResidualSub sys grid w v =
      ∑ n : Fin grid.N, implicitEulerResidualStep sys grid n (w n.castSucc) (w n.succ) v := by
  unfold implicitEulerResidualSub
  rfl

/-- Canonical `PiecewiseTrajectory` representation of a piecewise-constant (`dG(0)`) nodal sequence
`w : Fin (grid.N + 1) → V`. -/
def nodalConstTrajectory {a₀ b₀ : ℝ} (grid : SubgridPartition a₀ b₀)
    (w : Fin (grid.N + 1) → V) : PiecewiseTrajectory a₀ b₀ grid V where
  slab n _ := w n.succ
  slabDot _ _ := 0
  rightLim n := w n.succ
  leftLim n := w n.succ
  initLeft := w 0

/-- `varResidualDG` evaluated on `nodalConstTrajectory` equals `implicitEulerResidualSub`. -/
lemma varResidualDG_nodalConstTrajectory (sys : ParabolicSystem H V) {a₀ b₀ : ℝ}
    (grid : SubgridPartition a₀ b₀) (w : Fin (grid.N + 1) → V) (φ : ℝ → V) :
    varResidualDG sys grid (nodalConstTrajectory grid w) φ =
      implicitEulerResidualSub sys grid w φ := by
  rw [varResidualDG_def, implicitEulerResidualSub_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hnode : (nodalConstTrajectory grid w).nodeLeft n = w n.castSucc := by
    cases n with
    | mk k hk =>
        cases k with
        | zero => simp only [nodalConstTrajectory, PiecewiseTrajectory.nodeLeft_zero]; rfl
        | succ k' => simp only [nodalConstTrajectory, PiecewiseTrajectory.nodeLeft_succ]; rfl
  simp only [slabResidual_def, nodalConstTrajectory, map_zero, inner_zero_left, sub_zero,
    PiecewiseTrajectory.jump_apply, implicitEulerResidualStep_def]
  change (∫ (t : ℝ) in grid.t n.castSucc..grid.t n.succ,
      sys.l (φ t) - (sys.a (w n.succ)) (φ t)) -
      ⟪sys.ι (w n.succ - (nodalConstTrajectory grid w).nodeLeft n),
        sys.ι (φ (grid.t n.castSucc))⟫_ℝ = _
  rw [hnode]

/-- Single-subdomain error accumulation for piecewise-constant (`dG(0)` / implicit Euler) nodal
solutions (`\eqref{eq:fres}` and `\eqref{eq:cres}`). -/
theorem implicitEuler_error_rep (sys : ParabolicSystem H V)
    {a₀ b₀ : ℝ} (grid : SubgridPartition a₀ b₀)
    {u uDot φ φDot : ℝ → V}
    (hu_sol : IsWeakParabolicSolutionOn sys a₀ b₀ u (fun t ↦ sys.ι (uDot t)))
    (hφ_sol : IsWeakAdjointSolutionOn sys a₀ b₀ φ (fun t ↦ sys.ι (φDot t)))
    (hu_cont : ∀ n : Fin grid.N,
      ContinuousOn (fun t ↦ sys.ι (u t)) (Set.Icc (grid.t n.castSucc) (grid.t n.succ)))
    (hφ_cont : ∀ n : Fin grid.N,
      ContinuousOn (fun t ↦ sys.ι (φ t)) (Set.Icc (grid.t n.castSucc) (grid.t n.succ)))
    (hu_deriv : ∀ n : Fin grid.N, ∀ t ∈ Set.Ioo (grid.t n.castSucc) (grid.t n.succ),
      HasDerivAt (fun s ↦ sys.ι (u s)) (sys.ι (uDot t)) t)
    (hφ_deriv : ∀ n : Fin grid.N, ∀ t ∈ Set.Ioo (grid.t n.castSucc) (grid.t n.succ),
      HasDerivAt (fun s ↦ sys.ι (φ s)) (sys.ι (φDot t)) t)
    (w : Fin (grid.N + 1) → V)
    (hIoc_sub : ∀ n : Fin grid.N, Set.Ioc (grid.t n.castSucc) (grid.t n.succ) ⊆ Set.Ioc a₀ b₀)
    (hint : ∀ n : Fin grid.N,
      IntervalIntegrable
        (fun t ↦ ⟪sys.ι (φ t), sys.ι (uDot t - 0)⟫_ℝ +
          ⟪sys.ι (φDot t), sys.ι (u t - w n.succ)⟫_ℝ)
        volume (grid.t n.castSucc) (grid.t n.succ)) :
    ⟪sys.ι (φ b₀), sys.ι (u b₀ - w ⟨grid.N, Nat.lt_succ_self grid.N⟩)⟫_ℝ =
      ⟪sys.ι (φ a₀), sys.ι (u a₀ - w 0)⟫_ℝ + implicitEulerResidualSub sys grid w φ := by
  let tr := nodalConstTrajectory grid w
  have htr_final : tr.finalVal = w ⟨grid.N, Nat.lt_succ_self grid.N⟩ := by
    simp only [tr, nodalConstTrajectory, PiecewiseTrajectory.finalVal_def]
    congr 1
    exact Fin.ext (Nat.sub_add_cancel grid.hN)
  have htr_init : tr.initLeft = w 0 := rfl
  rw [← htr_final, ← htr_init, ← varResidualDG_nodalConstTrajectory sys grid w φ]
  refine singleSubdomain_error_rep_dg sys grid hu_sol hφ_sol hu_cont hφ_cont hu_deriv hφ_deriv
    tr (fun n ↦ by dsimp [tr, nodalConstTrajectory]; exact continuousOn_const)
    (fun n t _ ↦ by
      dsimp [tr, nodalConstTrajectory]
      simpa only [map_zero] using hasDerivAt_const t (sys.ι (w n.succ)))
    (fun _ ↦ ⟨rfl, rfl⟩) hIoc_sub hint

end ImplicitEulerDG0Equivalence

end

end Papers.arxiv_2111_00606
