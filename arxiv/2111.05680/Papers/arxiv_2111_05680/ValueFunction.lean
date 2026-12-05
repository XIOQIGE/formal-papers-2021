module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hong Dai, Liwei Zhang, "Stability for
   Constrained Minimax Optimization", arXiv:2111.05680v1, https://arxiv.org/abs/2111.05680.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05680.LowerQuadraticGrowth

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Optimal Value Function Calculus (`prop:value-function`)

Formalizes first- and second-order differentiability and the Schur-complement Hessian identity
for the lower-level
value function `\varphi(x) = f(x, y(x))` along an implicit KKT trajectory `(y, \mu, \lambda)`
from Section 2 of Dai and Zhang (2021, `arXiv:2111.05680v1`).

## Main declarations

- `hasFDerivAt_valueFunction`: first derivative.
- `contDiffAt_valueFunction`: `$C^2$` regularity of `\varphi`.
- `hessianMatrix_valueFunction_eq`, `hessianMatrix_upperLagrangian_valueFunction_eq`:
  second-order Schur-complement Hessian formulas.
-/

public section

open Filter Set Matrix
open scoped BigOperators ContDiff Topology

namespace Papers.arxiv_2111_05680

/-! ### Value Function Differentiability & Schur-Complement Hessian (`prop:value-function`) -/

section ValueFunctionCalculus

private lemma hasFDerivAt_fderiv_y_graph {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : X × Y → ℝ} {y : X → Y} {x : X}
    (hF : ContDiffAt ℝ 2 F (x, y x)) (hy : DifferentiableAt ℝ y x) (dy : Y) :
    HasFDerivAt (fun x' ↦ fderiv ℝ (fun y' ↦ F (x', y')) (y x') dy)
      (((fderiv ℝ (fderiv ℝ F) (x, y x)).flip (0, dy)).comp
        ((ContinuousLinearMap.id ℝ X).prod (fderiv ℝ y x))) x := by
  have hev : (fun x' ↦ fderiv ℝ F (x', y x') (0, dy)) =ᶠ[𝓝 x]
      fun x' ↦ fderiv ℝ (fun y' ↦ F (x', y')) (y x') dy := by
    filter_upwards [(continuousAt_id.prodMk hy.continuousAt).eventually
      ((hF.eventually (by simp)).mono fun _ h ↦ h.differentiableAt two_ne_zero)] with x' hx'
    have hx'' : DifferentiableAt ℝ F (x', y x') := hx'
    rw [TauCeti.fderiv_slice_right hx'', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply]
  have hg := (ContDiffAt.hasFDerivAt_fderiv_apply hF le_rfl (0, dy)).comp x
    ((hasFDerivAt_id x).prodMk hy.hasFDerivAt)
  exact hg.congr_of_eventuallyEq (by simpa [Function.comp_def] using hev.symm)

private lemma hasFDerivAt_fderiv_x_graph {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : X × Y → ℝ} {y : X → Y} {x : X}
    (hF : ContDiffAt ℝ 2 F (x, y x)) (hy : DifferentiableAt ℝ y x) (dx : X) :
    HasFDerivAt (fun x' ↦ fderiv ℝ (fun z ↦ F (z, y x')) x' dx)
      (((fderiv ℝ (fderiv ℝ F) (x, y x)).flip (dx, 0)).comp
        ((ContinuousLinearMap.id ℝ X).prod (fderiv ℝ y x))) x := by
  have hev : (fun x' ↦ fderiv ℝ F (x', y x') (dx, 0)) =ᶠ[𝓝 x]
      fun x' ↦ fderiv ℝ (fun z ↦ F (z, y x')) x' dx := by
    filter_upwards [(continuousAt_id.prodMk hy.continuousAt).eventually
      ((hF.eventually (by simp)).mono fun _ h ↦ h.differentiableAt two_ne_zero)] with x' hx'
    have hx'' : DifferentiableAt ℝ F (x', y x') := hx'
    rw [TauCeti.fderiv_slice_left hx'', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply]
  have hg := (ContDiffAt.hasFDerivAt_fderiv_apply hF le_rfl (dx, 0)).comp x
    ((hasFDerivAt_id x).prodMk hy.hasFDerivAt)
  exact hg.congr_of_eventuallyEq (by simpa [Function.comp_def] using hev.symm)

private lemma cross_fderiv_yx_eq_fderiv2 {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : X × Y → ℝ} {x : X} {y : Y}
    (hF : ContDiffAt ℝ 2 F (x, y)) (dx : X) (dy : Y) :
    fderiv ℝ (fun x' ↦ fderiv ℝ (fun y' ↦ F (x', y')) y dy) x dx =
      fderiv ℝ (fderiv ℝ F) (x, y) (dx, 0) (0, dy) := by
  have hev : (fun x' ↦ fderiv ℝ (fun y' ↦ F (x', y')) y dy) =ᶠ[𝓝 x]
      fun x' ↦ fderiv ℝ F (x', y) (0, dy) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
      ((hF.eventually (by simp)).mono fun _ h ↦ h.differentiableAt two_ne_zero)] with x' hx'
    have hx'' : DifferentiableAt ℝ F (x', y) := hx'
    rw [TauCeti.fderiv_slice_right hx'', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply]
  have h0 := (hF.hasFDerivAt_fderiv_apply le_rfl (0, dy)).comp x
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)
  simpa [ContinuousLinearMap.flip_apply] using
    congr_arg (fun L : StrongDual ℝ X ↦ L dx) (h0.congr_of_eventuallyEq hev).fderiv

/-- **First derivative of the lower optimal value function**: along a
differentiable lower-KKT trajectory `(y, μ, lam)` with continuous `lam`,
`HasFDerivAt (fun x' ↦ P.obj x' (y x')) (fderiv ℝ (fun x' ↦ P.lagrangian x' (y x) (μ x)
(lam x)) x) x`. -/
theorem hasFDerivAt_valueFunction {X Y ιH ιG ιh ιg : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg) {x : X} {y : X → Y} {μ : X → ιh → ℝ}
    {lam : X → ιg → ℝ} (hf : DifferentiableAt ℝ (fun p : X × Y ↦ P.obj p.1 p.2) (x, y x))
    (hh : ∀ i, DifferentiableAt ℝ (fun p : X × Y ↦ P.lowerEq i p.1 p.2) (x, y x))
    (hg : ∀ j, DifferentiableAt ℝ (fun p : X × Y ↦ P.lowerIneq j p.1 p.2) (x, y x))
    (hy : DifferentiableAt ℝ y x) (hlam_cont : ContinuousAt lam x)
    (hkkt : ∀ᶠ x' in 𝓝 x, P.HasLowerKKT x' (y x') (μ x') (lam x')) :
    HasFDerivAt (fun x' ↦ P.obj x' (y x'))
      (fderiv ℝ (fun x' ↦ P.lagrangian x' (y x) (μ x) (lam x)) x) x := by
  let L_fixed : X × Y → ℝ := fun p ↦ P.lagrangian p.1 p.2 (μ x) (lam x)
  have hL_diff : DifferentiableAt ℝ L_fixed (x, y x) := by
    rw [show L_fixed = fun p : X × Y ↦ P.obj p.1 p.2 + (∑ i : ιh, μ x i * P.lowerEq i p.1 p.2) -
        (∑ j : ιg, lam x j * P.lowerIneq j p.1 p.2) from
      funext fun p ↦ P.lagrangian_apply p.1 p.2 (μ x) (lam x)]
    exact (hf.add (DifferentiableAt.fun_sum fun i _ ↦ (hh i).const_mul (μ x i))).sub
      (DifferentiableAt.fun_sum fun j _ ↦ (hg j).const_mul (lam x j))
  have hslice := hL_diff.hasFDerivAt.fderiv_comp_graph_eq_fderiv_slice_of_fderiv_right_eq_zero
    hy hkkt.self_of_nhds.2.2.2
  have hgraph : HasFDerivAt (fun x' ↦ L_fixed (x', y x'))
      (fderiv ℝ (fun x' ↦ L_fixed (x', y x)) x) x := by
    rw [← hslice]
    exact (hL_diff.comp x (differentiableAt_id.prodMk hy)).hasFDerivAt
  have hlam_zero : ∀ᶠ x' in 𝓝 x, ∀ j : ιg, lam x j * P.lowerIneq j x' (y x') = 0 :=
    Filter.eventually_all.2 fun j ↦ by
      by_cases hj : lam x j = 0
      · exact Eventually.of_forall fun _ ↦ by rw [hj, zero_mul]
      · have hpos : 0 < lam x j := lt_of_le_of_ne (hkkt.self_of_nhds.2.1 j) (Ne.symm hj)
        filter_upwards [hkkt, (tendsto_pi_nhds.1 hlam_cont.tendsto j).eventually
          (Ioi_mem_nhds hpos)] with x' hk' hl'
        rw [(mul_eq_zero.1 (hk'.2.2.1 j)).resolve_left hl'.ne', mul_zero]
  refine hgraph.congr_of_eventuallyEq ?_
  filter_upwards [hkkt, hlam_zero] with x' hk' hlz
  dsimp only [L_fixed]; rw [P.lagrangian_apply]
  rw [Finset.sum_eq_zero (fun i _ ↦ by rw [hk'.1.1 i, mul_zero]),
    Finset.sum_eq_zero (fun j _ ↦ hlz j)]; ring

/-- **`$C^2$` regularity of the lower optimal value function**: under `$C^2$` lower data and
`$C^1$` KKT trajectories `(y, μ, lam)` near `x`, `x' ↦ P.obj x' (y x')` is `$C^2$` at `x`. -/
theorem contDiffAt_valueFunction {X Y ιH ιG ιh ιg : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg) {x : X} {y : X → Y} {μ : X → ιh → ℝ}
    {lam : X → ιg → ℝ} (hf : ContDiffAt ℝ 2 (fun p : X × Y ↦ P.obj p.1 p.2) (x, y x))
    (hh : ∀ i, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerEq i p.1 p.2) (x, y x))
    (hg : ∀ j, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerIneq j p.1 p.2) (x, y x))
    (hy : ContDiffAt ℝ 1 y x) (hμ : ContDiffAt ℝ 1 μ x) (hlam : ContDiffAt ℝ 1 lam x)
    (hkkt : ∀ᶠ x' in 𝓝 x, P.HasLowerKKT x' (y x') (μ x') (lam x')) :
    ContDiffAt ℝ 2 (fun x' ↦ P.obj x' (y x')) x := by
  let φ' : X → StrongDual ℝ X := fun x' ↦ fderiv ℝ (fun z ↦ P.obj z (y x')) x' +
    (∑ i : ιh, μ x' i • fderiv ℝ (fun z ↦ P.lowerEq i z (y x')) x') -
    (∑ j : ιg, lam x' j • fderiv ℝ (fun z ↦ P.lowerIneq j z (y x')) x')
  rw [show (2 : ℕ∞ω) = (1 : ℕ) + 1 by norm_num, contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨φ', ?_, ?_⟩
  · obtain ⟨u, hu_mem, hu⟩ := eventually_iff_exists_mem.1
      ((eventually_contDiffAt_lower_graph P hf hh hg hy.continuousAt).and
        ((hy.eventually (by simp)).and ((hμ.eventually (by simp)).and
          ((hlam.eventually (by simp)).and (eventually_eventually_nhds.2 hkkt)))))
    refine ⟨u, hu_mem, fun x' hx' ↦ ?_⟩
    obtain ⟨hcd', hy', _, hlam', hkkt'⟩ := hu x' hx'
    have h1 := hasFDerivAt_valueFunction P (hcd'.1.differentiableAt two_ne_zero)
      (fun i ↦ (hcd'.2.1 i).differentiableAt two_ne_zero)
      (fun j ↦ (hcd'.2.2 j).differentiableAt two_ne_zero)
      (hy'.differentiableAt one_ne_zero) hlam'.continuousAt hkkt'
    have hfx : DifferentiableAt ℝ (fun z ↦ P.obj z (y x')) x' :=
      (hcd'.1.comp x' (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt two_ne_zero
    have hhx : ∀ i, DifferentiableAt ℝ (fun z ↦ P.lowerEq i z (y x')) x' := fun i ↦
      ((hcd'.2.1 i).comp x' (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt two_ne_zero
    have hgx : ∀ j, DifferentiableAt ℝ (fun z ↦ P.lowerIneq j z (y x')) x' := fun j ↦
      ((hcd'.2.2 j).comp x' (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt two_ne_zero
    rw [show (fun z ↦ P.lagrangian z (y x') (μ x') (lam x')) = fun z ↦ P.obj z (y x') +
        (∑ i : ιh, μ x' i * P.lowerEq i z (y x')) -
        (∑ j : ιg, lam x' j * P.lowerIneq j z (y x')) from
      funext fun z ↦ P.lagrangian_apply z (y x') (μ x') (lam x')] at h1
    rwa [fderiv_combo _ _ _ (μ x') (lam x') x' hfx hhx hgx] at h1
  · have hxy : ContDiffAt ℝ 1 (fun x' ↦ (x', y x')) x := contDiffAt_id.prodMk hy
    exact (((contDiffAt_fst_fderiv hf (by norm_num)).comp x hxy).add (ContDiffAt.sum fun i _ ↦
      (contDiffAt_pi.1 hμ i).smul ((contDiffAt_fst_fderiv (hh i) (by norm_num)).comp x hxy))).sub
      (ContDiffAt.sum fun j _ ↦ (contDiffAt_pi.1 hlam j).smul
        ((contDiffAt_fst_fderiv (hg j) (by norm_num)).comp x hxy))

private noncomputable def lfun {n m : ℕ} {ιH ιG ιh ιg : Type*} [Fintype ιh]
    (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) ιH ιG ιh ιg)
    (α : Finset ιg)
    (q : EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin m) × (ιh → ℝ) × (α → ℝ))) : ℝ :=
  P.obj q.1 q.2.1 + (∑ l : ιh, q.2.2.1 l * P.lowerEq l q.1 q.2.1) -
    (∑ r : α, q.2.2.2 r * P.lowerIneq r.1 q.1 q.2.1)

private lemma hasFDerivAt_lfun_snd {n m : ℕ} {ιH ιG ιh ιg : Type*} [Fintype ιh]
    (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) ιH ιG ιh ιg)
    (α : Finset ιg) (x' : EuclideanSpace ℝ (Fin n))
    (w dw : EuclideanSpace ℝ (Fin m) × (ιh → ℝ) × (α → ℝ))
    (hfd : DifferentiableAt ℝ (P.obj x') w.1) (hhd : ∀ l, DifferentiableAt ℝ (P.lowerEq l x') w.1)
    (hgd : ∀ r, DifferentiableAt ℝ (P.lowerIneq r x') w.1) :
    fderiv ℝ (fun w' ↦ lfun P α (x', w')) w dw = fderiv ℝ (P.obj x') w.1 dw.1 +
      (∑ l : ιh, w.2.1 l * fderiv ℝ (P.lowerEq l x') w.1 dw.1) -
      (∑ r : α, w.2.2 r * fderiv ℝ (P.lowerIneq r.1 x') w.1 dw.1) +
      (∑ l : ιh, dw.2.1 l * P.lowerEq l x' w.1) -
      (∑ r : α, dw.2.2 r * P.lowerIneq r.1 x' w.1) := by
  let Y := EuclideanSpace ℝ (Fin m)
  let p1 := ContinuousLinearMap.fst ℝ Y ((ιh → ℝ) × (α → ℝ))
  let p2 := (ContinuousLinearMap.fst ℝ (ιh → ℝ) (α → ℝ)).comp
    (ContinuousLinearMap.snd ℝ Y ((ιh → ℝ) × (α → ℝ)))
  let p3 := (ContinuousLinearMap.snd ℝ (ιh → ℝ) (α → ℝ)).comp
    (ContinuousLinearMap.snd ℝ Y ((ιh → ℝ) × (α → ℝ)))
  have hd := ((hfd.hasFDerivAt.comp w p1.hasFDerivAt).add
    (HasFDerivAt.fun_sum (u := (Finset.univ : Finset ιh)) fun l _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιh ↦ ℝ) l).comp p2).hasFDerivAt.mul
        ((hhd l).hasFDerivAt.comp w p1.hasFDerivAt))).sub
    (HasFDerivAt.fun_sum (u := (Finset.univ : Finset α)) fun r _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α ↦ ℝ) r).comp p3).hasFDerivAt.mul
        ((hgd r.1).hasFDerivAt.comp w p1.hasFDerivAt))
  have hd' : HasFDerivAt (fun w' ↦ lfun P α (x', w')) _ w :=
    hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  rw [hd'.fderiv]
  simp only [sub_apply, add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_apply,
    p1, p2, p3, Finset.sum_add_distrib]
  simp_rw [mul_comm (P.lowerEq _ x' w.1), mul_comm (P.lowerIneq _ x' w.1)]
  ring

private lemma hessianMatrix_valueFunction_eq_of_isUnit {n m : ℕ} {ιH ιG ιh ιg : Type*}
    [Fintype ιh] [Fintype ιg] [DecidableEq ιh] [DecidableEq ιg]
    (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) ιH ιG ιh ιg)
    (α : Finset ιg) {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {μ : EuclideanSpace ℝ (Fin n) → ιh → ℝ} {lam : EuclideanSpace ℝ (Fin n) → ιg → ℝ}
    (hf : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      P.obj p.1 p.2) (x, y x))
    (hh : ∀ i : ιh, ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      P.lowerEq i p.1 p.2) (x, y x))
    (hg : ∀ j : ιg, ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      P.lowerIneq j p.1 p.2) (x, y x))
    (hy : ContDiffAt ℝ 1 y x) (hμ : ContDiffAt ℝ 1 μ x) (hlam : ContDiffAt ℝ 1 lam x)
    (hkkt : ∀ᶠ x' in 𝓝 x, P.HasLowerKKT x' (y x') (μ x') (lam x'))
    (hact : ∀ᶠ x' in 𝓝 x,
      (∀ j ∈ α, P.lowerIneq j x' (y x') = 0) ∧ (∀ j, j ∉ α → lam x' j = 0))
    (hunit : IsUnit (P.kktMatrix α x (y x) (μ x) (lam x))) :
    Optimization.hessianMatrix (fun x' ↦ P.obj x' (y x')) x =
      Optimization.hessianMatrix (fun x' ↦ P.lagrangian x' (y x) (μ x) (lam x)) x -
        (P.crossBlock α x (y x) (μ x) (lam x))ᵀ *
          (P.kktMatrix α x (y x) (μ x) (lam x))⁻¹ *
          (P.crossBlock α x (y x) (μ x) (lam x)) := by
  let X := EuclideanSpace ℝ (Fin n); let Y := EuclideanSpace ℝ (Fin m)
  let Z := Y × (ιh → ℝ) × (α → ℝ); let z : X → Z := fun x' ↦ (y x', μ x', fun r : α ↦ lam x' r.1)
  have hz_cd : ContDiffAt ℝ 1 z x :=
    hy.prodMk (hμ.prodMk (contDiffAt_pi.2 fun r ↦ contDiffAt_pi.1 hlam r.1))
  have hz_diff : DifferentiableAt ℝ z x := hz_cd.differentiableAt one_ne_zero
  have hL_cd : ContDiffAt ℝ 2 (lfun P α) (x, z x) := by
    have hq : ContDiffAt ℝ 2 (id : X × Z → X × Z) (x, z x) := contDiffAt_id
    have hp := hq.fst.prodMk hq.snd.fst
    have hμq := hq.snd.snd.fst; have hlamq := hq.snd.snd.snd
    exact ((hf.comp (x, z x) hp).add (ContDiffAt.sum fun l _ ↦
      (contDiffAt_pi.1 hμq l).mul ((hh l).comp (x, z x) hp))).sub
      (ContDiffAt.sum fun r _ ↦ (contDiffAt_pi.1 hlamq r).mul ((hg r.1).comp (x, z x) hp))
  have hL_eq_fix : ∀ x' y', lfun P α (x', (y', μ x, fun r : α ↦ lam x r.1)) =
      P.lagrangian x' y' (μ x) (lam x) := fun x' y' ↦ by
    dsimp only [lfun]; rw [P.lagrangian_apply]
    rw [sum_finset_eq_univ α (fun r ↦ lam x r * P.lowerIneq r x' y')
      fun r hr ↦ by rw [hact.self_of_nhds.2 r hr, zero_mul]]
  let p1 : Z →L[ℝ] Y := ContinuousLinearMap.fst ℝ Y ((ιh → ℝ) × (α → ℝ))
  let eX : Fin n → X := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let eY : Fin m → Y := fun j ↦ EuclideanSpace.single j (1 : ℝ)
  let eZ : Fin m ⊕ (ιh ⊕ α) → Z := fun
    | .inl j => (eY j, 0, 0) | .inr (.inl l) => (0, Pi.single l 1, 0)
    | .inr (.inr r) => (0, 0, Pi.single r 1)
  let coeff (w : Z) : Fin m ⊕ (ιh ⊕ α) → ℝ := fun
    | .inl j => w.1.ofLp j | .inr (.inl l) => w.2.1 l | .inr (.inr r) => w.2.2 r
  have hsum_eZ : ∀ w : Z, ∑ b, coeff w b • eZ b = w := fun w ↦ by
    dsimp only [Z] at w ⊢
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    dsimp only [coeff, eZ]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero,
        add_zero]
      exact sum_ofLp_smul_single w.1
    · ext l
      simp only [Prod.snd_add, Prod.fst_add, Prod.snd_sum, Prod.fst_sum, Prod.smul_snd,
        Prod.smul_fst, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_const_zero, zero_add, add_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    · ext r
      simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Pi.add_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_const_zero, zero_add, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
  let K := P.kktMatrix α x (y x) (μ x) (lam x); let N := P.crossBlock α x (y x) (μ x) (lam x)
  let DY : Matrix (Fin m ⊕ (ιh ⊕ α)) (Fin n) ℝ :=
    Matrix.of fun b i ↦ coeff (fderiv ℝ z x (eX i)) b
  have hexp : ∀ i : Fin n, (eX i, fderiv ℝ z x (eX i)) = (eX i, (0 : Z)) +
      ∑ b, DY b i • ((0 : X), eZ b) := fun i ↦ by
    have hz := hsum_eZ (fderiv ℝ z x (eX i))
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero,
        add_zero]
    · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, DY, Matrix.of_apply, zero_add]
      exact hz.symm
  let L_x : Z → ℝ := fun w ↦ lfun P α (x, w)
  have hLx_cd : ContDiffAt ℝ 2 L_x (z x) :=
    hL_cd.comp (z x) (contDiffAt_const.prodMk contDiffAt_id)
  have hwx_cd : ∀ᶠ w : Z in 𝓝 (z x), ContDiffAt ℝ 2 (fun p : X × Y ↦ P.obj p.1 p.2) (x, w.1) ∧
      (∀ l, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerEq l p.1 p.2) (x, w.1)) ∧
      (∀ r, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerIneq r p.1 p.2) (x, w.1)) :=
    (continuousAt_const.prodMk (continuousAt_fst (p := z x))).eventually
      ((hf.eventually (by simp)).and ((Filter.eventually_all.2 fun l ↦ (hh l).eventually
        (by simp)).and (Filter.eventually_all.2 fun r ↦ (hg r).eventually (by simp))))
  have hK_row : ∀ (a : ιh ⊕ α) (b : Fin m ⊕ (ιh ⊕ α)),
      fderiv ℝ (fderiv ℝ L_x) (z x) (eZ (.inr a)) (eZ b) = K (.inr a) b := fun a b ↦ by
    rw [hLx_cd.isSymmSndFDerivAt (by norm_num) (eZ (.inr a)) (eZ b),
      ← ContinuousLinearMap.flip_apply,
      ← (hLx_cd.hasFDerivAt_fderiv_apply le_rfl (eZ (.inr a))).fderiv]
    rcases a with l | r
    · have hev : (fun w ↦ fderiv ℝ L_x w (eZ (.inr (.inl l)))) =ᶠ[𝓝 (z x)]
          fun w ↦ P.lowerEq l x w.1 := hwx_cd.mono fun w hw ↦ by
        obtain ⟨h1, h2, h3⟩ := lower_differentiableAt_y P hw.1 hw.2.1 hw.2.2
        dsimp only [L_x]
        rw [hasFDerivAt_lfun_snd P α x w (eZ (.inr (.inl l))) h1 h2 h3]
        simp [eZ, Pi.single_apply, Finset.sum_ite_eq']
      have hdl := ((lower_differentiableAt_y P hf hh hg).2.1 l).hasFDerivAt.comp (z x)
        p1.hasFDerivAt
      rw [hev.fderiv_eq, show (fun w : Z ↦ P.lowerEq l x w.1) = P.lowerEq l x ∘ ⇑p1 from rfl,
        hdl.fderiv, ContinuousLinearMap.comp_apply]
      have hf0 (w' : (ιh → ℝ) × (↥α → ℝ)) :
          ContinuousLinearMap.fst ℝ Y ((ιh → ℝ) × (↥α → ℝ)) (0, w') = 0 := rfl
      have hfY (u : Y) (w' : (ιh → ℝ) × (↥α → ℝ)) :
          ContinuousLinearMap.fst ℝ Y ((ιh → ℝ) × (↥α → ℝ)) (u, w') = u := rfl
      dsimp only [K, p1, eZ, eY]; rw [P.kktMatrix_def]
      rcases b with k | (l' | r') <;>
        simp [ConstrainedMinimax.jacobianMatrix_apply, hf0, hfY]
    · have hev : (fun w ↦ fderiv ℝ L_x w (eZ (.inr (.inr r)))) =ᶠ[𝓝 (z x)]
          fun w ↦ -P.lowerIneq r.1 x w.1 := hwx_cd.mono fun w hw ↦ by
        obtain ⟨h1, h2, h3⟩ := lower_differentiableAt_y P hw.1 hw.2.1 hw.2.2
        dsimp only [L_x]
        rw [hasFDerivAt_lfun_snd P α x w (eZ (.inr (.inr r))) h1 h2 h3]
        simp [eZ, Pi.single_apply, Finset.sum_ite_eq']
      have hdr := ((lower_differentiableAt_y P hf hh hg).2.2 r.1).neg.hasFDerivAt.comp (z x)
        p1.hasFDerivAt
      rw [hev.fderiv_eq,
        show (fun w : Z ↦ -P.lowerIneq r.1 x w.1) = (-P.lowerIneq r.1 x) ∘ ⇑p1 from rfl,
        hdr.fderiv, ContinuousLinearMap.comp_apply, fderiv_neg, neg_apply]
      have hf0 (w' : (ιh → ℝ) × (↥α → ℝ)) :
          ContinuousLinearMap.fst ℝ Y ((ιh → ℝ) × (↥α → ℝ)) (0, w') = 0 := rfl
      have hfY (u : Y) (w' : (ιh → ℝ) × (↥α → ℝ)) :
          ContinuousLinearMap.fst ℝ Y ((ιh → ℝ) × (↥α → ℝ)) (u, w') = u := rfl
      dsimp only [K, p1, eZ, eY]; rw [P.kktMatrix_def]
      rcases b with k | (l' | r') <;>
        simp [ConstrainedMinimax.jacobianMatrix_apply, hf0, hfY]
  have hK_eq : ∀ a b,
      fderiv ℝ (fderiv ℝ (lfun P α)) (x, z x) (0, eZ a) (0, eZ b) = K a b := fun a b ↦ by
    rw [← TauCeti.fderiv_fderiv_slice_right_apply hL_cd (eZ a) (eZ b)]
    rcases a with j | a <;> [rcases b with k | b; exact hK_row a b]
    · let ιY : Y → Z := fun y' ↦ (y', μ x, fun r : α ↦ lam x r.1)
      have hDι : ∀ y' : Y, HasFDerivAt ιY (ContinuousLinearMap.inl ℝ Y ((ιh → ℝ) × (α → ℝ))) y' :=
        fun y' ↦ hasFDerivAt_prodMk_left y' _
      have hD2ι : fderiv ℝ (fderiv ℝ ιY) (y x) = 0 := by
        rw [show fderiv ℝ ιY = fun _ ↦ ContinuousLinearMap.inl ℝ Y ((ιh → ℝ) × (α → ℝ)) from
          funext fun y' ↦ (hDι y').fderiv]; simp
      have hcomp := TauCeti.fderiv_fderiv_comp_apply (φ := ιY) hLx_cd
        (contDiffAt_id.prodMk contDiffAt_const) (eY j) (eY k)
      rw [(hDι (y x)).fderiv, hD2ι, show L_x ∘ ιY = fun y' ↦ P.lagrangian x y' (μ x) (lam x) from
        funext fun y' ↦ hL_eq_fix x y'] at hcomp
      dsimp only [L_x, ιY, z] at hcomp
      change fderiv ℝ (fderiv ℝ (fun y' ↦ P.lagrangian x y' (μ x) (lam x))) (y x) (eY j) (eY k) =
          fderiv ℝ (fderiv ℝ (fun w ↦ lfun P α (x, w))) (y x, μ x, fun r ↦ lam x r.1)
            (eY j, 0, 0) (eY k, 0, 0) +
          (fderiv ℝ (fun w ↦ lfun P α (x, w)) (y x, μ x, fun r ↦ lam x r.1)) 0 at hcomp
      rw [map_zero, add_zero] at hcomp
      dsimp only [K, eZ, eY]; rw [P.kktMatrix_def, Matrix.fromBlocks_apply₁₁]
      simpa [Optimization.hessianMatrix_apply, eY] using hcomp.symm
    · rw [hLx_cd.isSymmSndFDerivAt (by norm_num) (eZ (.inl j)) (eZ (.inr b)), hK_row b (.inl j)]
      dsimp only [K]; rw [P.kktMatrix_def]
      rcases b with l | r <;> simp [Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply]
  have hK_symm : K.IsSymm := by
    ext a b; rw [Matrix.transpose_apply, ← hK_eq b a, ← hK_eq a b]
    exact hL_cd.isSymmSndFDerivAt (by norm_num) (0, eZ b) (0, eZ a)
  have hx_cd := eventually_contDiffAt_lower_graph (y := fun _ ↦ y x) P hf hh hg continuousAt_const
  have hN_eq : ∀ a i,
      fderiv ℝ (fderiv ℝ (lfun P α)) (x, z x) (eX i, 0) (0, eZ a) = N a i := fun a i ↦ by
    rw [← cross_fderiv_yx_eq_fderiv2 hL_cd (eX i) (eZ a)]
    rcases a with j | (l | r)
    · have hev : (fun x' ↦ fderiv ℝ (fun w' ↦ lfun P α (x', w')) (z x) (eZ (.inl j))) =ᶠ[𝓝 x]
          fun x' ↦ fderiv ℝ (fun y' ↦ P.lagrangian x' y' (μ x) (lam x)) (y x) (eY j) :=
        hx_cd.mono fun x' hx' ↦ by
          dsimp only
          obtain ⟨h1, h2, h3⟩ := lower_differentiableAt_y P hx'.1 hx'.2.1 hx'.2.2
          rw [hasFDerivAt_lfun_snd P α x' (z x) (eZ (.inl j)) h1 h2 h3,
            fderiv_y_lagrangian P x' (y x) (μ x) (lam x) h1 h2 h3]
          simp only [eZ, z, sub_apply, add_apply, FunLike.coe_sum, Finset.sum_apply,
            smul_apply, smul_eq_mul]
          rw [sum_finset_eq_univ α (fun r ↦ lam x r * fderiv ℝ (P.lowerIneq r x') (y x) (eY j))
            fun r hr ↦ by rw [hact.self_of_nhds.2 r hr, zero_mul]]
          simp
      rw [hev.fderiv_eq]; simp [N, P.crossBlock_def, eX, eY]
    · have hev : (fun x' ↦
          fderiv ℝ (fun w' ↦ lfun P α (x', w')) (z x) (eZ (.inr (.inl l)))) =ᶠ[𝓝 x]
          fun x' ↦ P.lowerEq l x' (y x) := hx_cd.mono fun x' hx' ↦ by
        obtain ⟨h1, h2, h3⟩ := lower_differentiableAt_y P hx'.1 hx'.2.1 hx'.2.2
        dsimp only
        rw [hasFDerivAt_lfun_snd P α x' (z x) (eZ (.inr (.inl l))) h1 h2 h3]
        simp [eZ, z, Pi.single_apply, Finset.sum_ite_eq']
      rw [hev.fderiv_eq]; simp [N, P.crossBlock_def, ConstrainedMinimax.jacobianMatrix_apply, eX]
    · have hev : (fun x' ↦
          fderiv ℝ (fun w' ↦ lfun P α (x', w')) (z x) (eZ (.inr (.inr r)))) =ᶠ[𝓝 x]
          fun x' ↦ -P.lowerIneq r.1 x' (y x) := hx_cd.mono fun x' hx' ↦ by
        obtain ⟨h1, h2, h3⟩ := lower_differentiableAt_y P hx'.1 hx'.2.1 hx'.2.2
        dsimp only
        rw [hasFDerivAt_lfun_snd P α x' (z x) (eZ (.inr (.inr r))) h1 h2 h3]
        simp [eZ, z, Pi.single_apply, Finset.sum_ite_eq']
      rw [hev.fderiv_eq, fderiv_fun_neg]
      simp [N, P.crossBlock_def, ConstrainedMinimax.jacobianMatrix_apply, eX]
  have hxy_cd := eventually_contDiffAt_lower_graph P hf hh hg hy.continuousAt
  have hstat_ev : ∀ᶠ x' in 𝓝 x, fderiv ℝ (fun w' ↦ lfun P α (x', w')) (z x') = 0 := by
    filter_upwards [hkkt, hact, hxy_cd] with x' hk' ha' hc'
    obtain ⟨h1, h2, h3⟩ := lower_differentiableAt_y P hc'.1 hc'.2.1 hc'.2.2
    refine ContinuousLinearMap.ext fun dw ↦ ?_
    rw [hasFDerivAt_lfun_snd P α x' (z x') dw h1 h2 h3, zero_apply]
    have hs1 := congr_arg (fun L : StrongDual ℝ Y ↦ L dw.1) hk'.2.2.2
    rw [fderiv_y_lagrangian P x' (y x') (μ x') (lam x') h1 h2 h3] at hs1
    simp only [sub_apply, add_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, smul_eq_mul, zero_apply] at hs1
    have hsum_a := sum_finset_eq_univ α
      (fun r ↦ lam x' r * fderiv ℝ (P.lowerIneq r x') (y x') dw.1)
      fun r hr ↦ by rw [ha'.2 r hr, zero_mul]
    dsimp only [z]
    rw [show (∑ l : ιh, dw.2.1 l * P.lowerEq l x' (y x')) = 0 from
        Finset.sum_eq_zero fun l _ ↦ by rw [hk'.1.1 l, mul_zero],
      show (∑ r : α, dw.2.2 r * P.lowerIneq r.1 x' (y x')) = 0 from
        Finset.sum_eq_zero fun r _ ↦ by rw [ha'.1 r.1 r.2, mul_zero],
      add_zero, sub_zero, hsum_a]
    exact hs1
  have hKDY : K * DY = -N := by
    ext a i
    have h0 := congr_arg (fun L : StrongDual ℝ X ↦ L (eX i))
      ((hasFDerivAt_fderiv_y_graph hL_cd hz_diff (eZ a)).unique
        ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
          (hstat_ev.mono fun x' h' ↦ by simp [h'])))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.prod_apply, zero_apply] at h0
    rw [ContinuousLinearMap.id_apply] at h0
    rw [hexp i, map_add, add_apply, map_sum, FunLike.coe_sum, Finset.sum_apply, hN_eq a i] at h0
    have hsum_k : (∑ b, (fderiv ℝ (fderiv ℝ (lfun P α)) (x, z x) (DY b i • ((0 : X), eZ b)))
        (0, eZ a)) = (K * DY) a i := by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_smul, smul_apply, smul_eq_mul,
        hL_cd.isSymmSndFDerivAt (by norm_num) (0, eZ b) (0, eZ a), hK_eq a b, mul_comm]
    rw [hsum_k] at h0; rw [Matrix.neg_apply]; linarith
  have hDY_eq : DY = -(K⁻¹ * N) := by
    calc DY = K⁻¹ * (K * DY) := (Matrix.nonsing_inv_mul_cancel_left K DY
          ((Matrix.isUnit_iff_isUnit_det _).1 hunit)).symm
      _ = K⁻¹ * (-N) := by rw [hKDY]
      _ = -(K⁻¹ * N) := Matrix.mul_neg _ _
  let φ : X → ℝ := fun x' ↦ P.obj x' (y x')
  have hφ_cd := contDiffAt_valueFunction P hf hh hg hy hμ hlam hkkt
  have hφ'_ev : ∀ k : Fin n, (fun x' ↦ fderiv ℝ φ x' (eX k)) =ᶠ[𝓝 x]
      fun x' ↦ fderiv ℝ (fun z' ↦ lfun P α (z', z x')) x' (eX k) := fun k ↦ by
    filter_upwards [hxy_cd, hy.eventually (by simp), hlam.eventually (by simp),
      eventually_eventually_nhds.2 hkkt, hact] with x' hc' hy' hl' hk' ha'
    have h1 := hasFDerivAt_valueFunction P (hc'.1.differentiableAt two_ne_zero)
      (fun l ↦ (hc'.2.1 l).differentiableAt two_ne_zero)
      (fun r ↦ (hc'.2.2 r).differentiableAt two_ne_zero)
      (hy'.differentiableAt one_ne_zero) hl'.continuousAt hk'
    have hL_eq' : (fun z' ↦ P.lagrangian z' (y x') (μ x') (lam x')) =
        fun z' ↦ lfun P α (z', z x') := funext fun z' ↦ by
      dsimp only [lfun, z]; rw [P.lagrangian_apply]
      rw [sum_finset_eq_univ α (fun r ↦ lam x' r * P.lowerIneq r z' (y x'))
        fun r hr ↦ by rw [ha'.2 r hr, zero_mul]]
    rw [h1.fderiv, hL_eq']
  have hSchur_symm : (Nᵀ * K⁻¹ * N).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      show (K⁻¹)ᵀ = K⁻¹ from by rw [Matrix.transpose_nonsing_inv, hK_symm], Matrix.mul_assoc]
  ext i k; rw [Matrix.sub_apply, Optimization.hessianMatrix_apply]
  have hφ_k : HasFDerivAt (fun x' ↦ fderiv ℝ φ x' (eX k))
      ((ContinuousLinearMap.apply ℝ ℝ (eX k)).comp (fderiv ℝ (fderiv ℝ φ) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ (eX k)).hasFDerivAt.comp x
      ((hφ_cd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have heq := congr_arg (fun L : StrongDual ℝ X ↦ L (eX i))
    ((hφ_k.congr_of_eventuallyEq (hφ'_ev k).symm).unique
      (hasFDerivAt_fderiv_x_graph hL_cd hz_diff (eX k)))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.prod_apply] at heq
  rw [ContinuousLinearMap.id_apply] at heq
  rw [hexp i, map_add, add_apply, map_sum, FunLike.coe_sum, Finset.sum_apply] at heq
  have hLxx : fderiv ℝ (fderiv ℝ (lfun P α)) (x, z x) (eX i, 0) (eX k, 0) =
      Optimization.hessianMatrix (fun x' ↦ P.lagrangian x' (y x) (μ x) (lam x)) x i k := by
    have hD : fderiv ℝ (fun x' : X ↦ (x', z x)) = fun _ ↦ ContinuousLinearMap.inl ℝ X Z :=
      funext fun x' ↦ (hasFDerivAt_prodMk_left x' (z x)).fderiv
    have h2 := TauCeti.fderiv_fderiv_comp_apply (φ := fun x' : X ↦ (x', z x)) hL_cd
      (contDiffAt_id.prodMk contDiffAt_const) (eX i) (eX k)
    simp only [Function.comp_def, hD] at h2
    rw [show (fun x' ↦ lfun P α (x', z x)) = fun x' ↦ P.lagrangian x' (y x) (μ x) (lam x) from
      funext fun x' ↦ hL_eq_fix x' (y x)] at h2
    simpa [Optimization.hessianMatrix_apply, eX] using h2.symm
  have hNDY : (∑ b, fderiv ℝ (fderiv ℝ (lfun P α)) (x, z x)
      (DY b i • ((0 : X), eZ b)) (eX k, 0)) = -(Nᵀ * K⁻¹ * N) i k := by
    rw [hSchur_symm.apply k i, Matrix.mul_assoc, ← Matrix.neg_apply,
      ← Matrix.mul_neg, ← hDY_eq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, smul_apply, smul_eq_mul,
      hL_cd.isSymmSndFDerivAt (by norm_num) (0, eZ b) (eX k, 0), hN_eq b k,
      Matrix.transpose_apply, mul_comm]
  rw [heq, hLxx, hNDY]; ring

/-- **Second-order Hessian formula for the lower optimal value function**:
along a `$C^1$` KKT trajectory `(y, μ, lam)` satisfying `HasLowerJUC` at `x` with active set
`α = P.lowerActive x (y x)`, `Optimization.hessianMatrix (fun x' ↦ P.obj x' (y x')) x =
\nabla^2_{xx} L - N_\alpha^T K_\alpha^{-1} N_\alpha`. -/
theorem hessianMatrix_valueFunction_eq {n m : ℕ} {ιH ιG ιh ιg : Type*} [Fintype ιh] [Fintype ιg]
    [DecidableEq ιh] [DecidableEq ιg]
    (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) ιH ιG ιh ιg)
    (α : Finset ιg) {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {μ : EuclideanSpace ℝ (Fin n) → ιh → ℝ} {lam : EuclideanSpace ℝ (Fin n) → ιg → ℝ}
    (hf : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      P.obj p.1 p.2) (x, y x))
    (hh : ∀ i : ιh, ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      P.lowerEq i p.1 p.2) (x, y x))
    (hg : ∀ j : ιg, ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      P.lowerIneq j p.1 p.2) (x, y x))
    (hy : ContDiffAt ℝ 1 y x) (hμ : ContDiffAt ℝ 1 μ x) (hlam : ContDiffAt ℝ 1 lam x)
    (hkkt : ∀ᶠ x' in 𝓝 x, P.HasLowerKKT x' (y x') (μ x') (lam x'))
    (hjuc : P.HasLowerJUC x (y x) (μ x) (lam x))
    (hα : ∀ j, j ∈ α ↔ j ∈ P.lowerActive x (y x)) :
    Optimization.hessianMatrix (fun x' ↦ P.obj x' (y x')) x =
      Optimization.hessianMatrix (fun x' ↦ P.lagrangian x' (y x) (μ x) (lam x)) x -
        (P.crossBlock α x (y x) (μ x) (lam x))ᵀ *
          (P.kktMatrix α x (y x) (μ x) (lam x))⁻¹ *
          (P.crossBlock α x (y x) (μ x) (lam x)) := by
  have hxy_cont : ContinuousAt (fun x' ↦ (x', y x')) x := continuousAt_id.prodMk hy.continuousAt
  have hact : ∀ᶠ x' in 𝓝 x,
      (∀ j ∈ α, P.lowerIneq j x' (y x') = 0) ∧ (∀ j, j ∉ α → lam x' j = 0) :=
    (Filter.eventually_all.2 fun j ↦ by
      by_cases hj : j ∈ α
      · have hpos : 0 < lam x j := by
          linarith [(P.mem_lowerActive_iff).1 ((hα j).1 hj), hjuc.2.2.1 j]
        filter_upwards [hkkt, (tendsto_pi_nhds.1 hlam.continuousAt.tendsto j).eventually
          (Ioi_mem_nhds hpos)] with x' hk' hl' _
        exact (mul_eq_zero.1 (hk'.2.2.1 j)).resolve_left hl'.ne'
      · exact Eventually.of_forall fun _ h ↦ absurd h hj).and
    (Filter.eventually_all.2 fun j ↦ by
      by_cases hj : j ∈ α
      · exact Eventually.of_forall fun _ h ↦ absurd hj h
      · have hlt :=
          lt_of_le_of_ne (hjuc.1.1.2 j) ((P.mem_lowerActive_iff).not.1 ((hα j).not.1 hj))
        filter_upwards [hkkt, ((hg j).continuousAt.comp_of_eq hxy_cont rfl).tendsto.eventually
          (Iio_mem_nhds hlt)] with x' hk' hlt' _
        exact (mul_eq_zero.1 (hk'.2.2.1 j)).resolve_right hlt'.ne)
  obtain ⟨hf_d, hh_d, hg_d⟩ := lower_differentiableAt_y P hf hh hg
  exact hessianMatrix_valueFunction_eq_of_isUnit P α hf hh hg hy hμ hlam hkkt hact
    (isUnit_kktMatrix_of_active_iff P α x (y x) (μ x) (lam x) hα hf_d hh_d hg_d hjuc)

/-- **Upper-level Lagrangian Hessian equals `P.schurReducedHessian`**:
for any multipliers `(u, v)`, `Optimization.hessianMatrix (fun x' ↦ P.obj x' (y x') +
∑ j, u j * P.upperEq j x' + ∑ i, v i * P.upperIneq i x') x =
P.schurReducedHessian α x u v (y x) (μ x) (lam x)`. -/
theorem hessianMatrix_upperLagrangian_valueFunction_eq {n m : ℕ} {ιH ιG ιh ιg : Type*}
    [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) ιH ιG ιh ιg)
    (α : Finset ιg) {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {μ : EuclideanSpace ℝ (Fin n) → ιh → ℝ} {lam : EuclideanSpace ℝ (Fin n) → ιg → ℝ}
    (u : ιH → ℝ) (v : ιG → ℝ)
    (hf : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      P.obj p.1 p.2) (x, y x))
    (hh : ∀ i : ιh, ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      P.lowerEq i p.1 p.2) (x, y x))
    (hg : ∀ j : ιg, ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      P.lowerIneq j p.1 p.2) (x, y x))
    (hH : ∀ j : ιH, ContDiffAt ℝ 2 (P.upperEq j) x)
    (hG : ∀ i : ιG, ContDiffAt ℝ 2 (P.upperIneq i) x)
    (hy : ContDiffAt ℝ 1 y x) (hμ : ContDiffAt ℝ 1 μ x) (hlam : ContDiffAt ℝ 1 lam x)
    (hkkt : ∀ᶠ x' in 𝓝 x, P.HasLowerKKT x' (y x') (μ x') (lam x'))
    (hjuc : P.HasLowerJUC x (y x) (μ x) (lam x))
    (hα : ∀ j, j ∈ α ↔ j ∈ P.lowerActive x (y x)) :
    Optimization.hessianMatrix
        (fun x' ↦ P.obj x' (y x') + (∑ j : ιH, u j * P.upperEq j x') +
          (∑ i : ιG, v i * P.upperIneq i x')) x =
      P.schurReducedHessian α x u v (y x) (μ x) (lam x) := by
  classical
  have hφ := contDiffAt_valueFunction P hf hh hg hy hμ hlam hkkt
  have hev : (fun x' ↦ fderiv ℝ (fun z ↦ P.obj z (y z) +
      (∑ j : ιH, u j * P.upperEq j z) + (∑ i : ιG, v i * P.upperIneq i z)) x') =ᶠ[𝓝 x]
      fun x' ↦ fderiv ℝ (fun z ↦ P.obj z (y z)) x' +
        (∑ j : ιH, u j • fderiv ℝ (P.upperEq j) x') +
        (∑ i : ιG, v i • fderiv ℝ (P.upperIneq i) x') := by
    filter_upwards [(hφ.eventually (by simp)).mono fun _ h ↦ h.differentiableAt two_ne_zero,
      Filter.eventually_all.2 fun j ↦
        ((hH j).eventually (by simp)).mono fun _ h ↦ h.differentiableAt two_ne_zero,
      Filter.eventually_all.2 fun i ↦
        ((hG i).eventually (by simp)).mono fun _ h ↦ h.differentiableAt two_ne_zero]
      with x' hφ' hH' hG'
    exact ((hφ'.hasFDerivAt.add (HasFDerivAt.fun_sum fun j _ ↦
      (hH' j).hasFDerivAt.const_mul (u j))).add
      (HasFDerivAt.fun_sum fun i _ ↦ (hG' i).hasFDerivAt.const_mul (v i))).fderiv
  have hf2 : fderiv ℝ (fun x' ↦ fderiv ℝ (fun z ↦ P.obj z (y z) +
      (∑ j : ιH, u j * P.upperEq j z) + (∑ i : ιG, v i * P.upperIneq i z)) x') x =
      fderiv ℝ (fderiv ℝ fun z ↦ P.obj z (y z)) x +
        (∑ j : ιH, u j • fderiv ℝ (fderiv ℝ (P.upperEq j)) x) +
        (∑ i : ιG, v i • fderiv ℝ (fderiv ℝ (P.upperIneq i)) x) := by
    rw [hev.fderiv_eq]
    exact (((hφ.hasFDerivAt_fderiv le_rfl).fun_add (HasFDerivAt.fun_sum fun j _ ↦
      ((hH j).hasFDerivAt_fderiv le_rfl).const_smul (u j))).fun_add
      (HasFDerivAt.fun_sum fun i _ ↦
        ((hG i).hasFDerivAt_fderiv le_rfl).const_smul (v i))).fderiv
  have hmat : Optimization.hessianMatrix
      (fun x' ↦ P.obj x' (y x') + (∑ j : ιH, u j * P.upperEq j x') +
        (∑ i : ιG, v i * P.upperIneq i x')) x =
      Optimization.hessianMatrix (fun x' ↦ P.obj x' (y x')) x +
        (∑ j : ιH, u j • Optimization.hessianMatrix (P.upperEq j) x) +
        (∑ i : ιG, v i • Optimization.hessianMatrix (P.upperIneq i) x) := by
    ext j k
    simp only [Optimization.hessianMatrix_apply, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, hf2, add_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_apply]
  rw [hmat, hessianMatrix_valueFunction_eq P α hf hh hg hy hμ hlam hkkt hjuc hα,
    P.schurReducedHessian_def]
  abel

end ValueFunctionCalculus

end Papers.arxiv_2111_05680
