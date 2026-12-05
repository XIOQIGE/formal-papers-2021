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

public import Papers.arxiv_2111_05680.KojimaCalculus

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Injectivity of `kojimaLinear` and Nonsingularity Under Upper JUC (`lem:nsing`)

Formalizes the unified injectivity theorem `injective_kojimaLinear` for the linearized Kojima
operator `P.kojimaLinear` (valid both at strict complementarity and across Clarke generalized
Jacobian weights `wgt i ∈ [0, 1]` under Property A) and derives strict differentiability and
invertibility of `P.kojimaMap` under `HasUpperJUC` from Dai and Zhang
(2021, `arXiv:2111.05680v1`).

## Main declarations

- `injective_kojimaLinear`: unified injectivity theorem under Property A with arbitrary
  boundary weights `wgt i ∈ [0, 1]`.
- `hasStrictFDerivAt_and_isInvertible_kojimaMap_of_hasUpperJUC`: strict differentiability and
  invertibility of `P.kojimaMap` under `HasUpperJUC`.
-/

public section

open Filter Set Matrix
open scoped BigOperators ContDiff Topology

namespace Papers.arxiv_2111_05680

section InjectivityAndNsing

private lemma pd_ext_euclid {X Y ιH ιG ιh ιg : Type*} {a b : PrimalDual X Y ιH ιG ιh ιg}
    (hx : a.1.1 = b.1.1) (hu : a.1.2.1 = b.1.2.1) (hw : a.1.2.2 = b.1.2.2)
    (hy : a.2.1 = b.2.1) (hμ : a.2.2.1 = b.2.2.1) (hξ : a.2.2.2 = b.2.2.2) : a = b :=
  Prod.ext (Prod.ext hx (Prod.ext hu hw)) (Prod.ext hy (Prod.ext hμ hξ))

private lemma crossHessian_symm_apply {n m : ℕ} {ιH ιG ιh ιg : Type*} [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) ιH ιG ιh ιg)
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)}
    {μ : ιh → ℝ} {lam : ιg → ℝ}
    (hobj : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      P.obj p.1 p.2) (x, y))
    (hlowerEq : ∀ i : ιh, ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦ P.lowerEq i p.1 p.2) (x, y))
    (hlowerIneq : ∀ j : ιg, ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦ P.lowerIneq j p.1 p.2) (x, y))
    (i : Fin n) (j : Fin m) :
    fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ P.lagrangian x' y' μ lam) x) y
        (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) =
      P.crossHessian x y μ lam i j := by
  let L_xy : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ :=
    fun p ↦ P.lagrangian p.1 p.2 μ lam
  have hL_cd : ContDiffAt ℝ 2 L_xy (x, y) := by
    rw [show L_xy = fun p ↦ P.obj p.1 p.2 + (∑ i : ιh, μ i * P.lowerEq i p.1 p.2) -
        (∑ j : ιg, lam j * P.lowerIneq j p.1 p.2) from
      funext fun p ↦ P.lagrangian_apply ..]
    exact (hobj.add (ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (hlowerEq i))).sub
      (ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul (hlowerIneq j))
  let ei := EuclideanSpace.single i (1 : ℝ)
  let ej := EuclideanSpace.single j (1 : ℝ)
  have hev_y : (fun y' ↦ fderiv ℝ (fun x' ↦ L_xy (x', y')) x ei) =ᶠ[𝓝 y]
      fun y' ↦ fderiv ℝ L_xy (x, y') (ei, 0) := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
      ((hL_cd.eventually (by simp)).mono fun _ h ↦ h.differentiableAt two_ne_zero)] with y' hy'
    have hslice := congr_arg (fun L : StrongDual ℝ _ ↦ L ei) (TauCeti.fderiv_slice_left hy').symm
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] using hslice.symm
  have hev_x : (fun x' ↦ fderiv ℝ (fun y' ↦ L_xy (x', y')) y ej) =ᶠ[𝓝 x]
      fun x' ↦ fderiv ℝ L_xy (x', y) (0, ej) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
      ((hL_cd.eventually (by simp)).mono fun _ h ↦ h.differentiableAt two_ne_zero)] with x' hx'
    have hslice := congr_arg (fun L : StrongDual ℝ _ ↦ L ej) (TauCeti.fderiv_slice_right hx').symm
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using hslice.symm
  have hfd2 : HasFDerivAt (fderiv ℝ L_xy) (fderiv ℝ (fderiv ℝ L_xy) (x, y)) (x, y) :=
    ((hL_cd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have hL := ((ContinuousLinearMap.apply ℝ ℝ (0, ej)).hasFDerivAt.comp (x, y) hfd2).comp x
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)
  have hR := ((ContinuousLinearMap.apply ℝ ℝ (ei, 0)).hasFDerivAt.comp (x, y) hfd2).comp y
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)
  have hsym : fderiv ℝ (fderiv ℝ L_xy) (x, y) (0, ej) (ei, 0) =
      fderiv ℝ (fderiv ℝ L_xy) (x, y) (ei, 0) (0, ej) :=
    ContDiffAt.isSymmSndFDerivAt hL_cd (by simp) (0, ej) (ei, 0)
  have h1 : fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ L_xy (x', y')) x) y ej ei =
      fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ L_xy (x', y')) x ei) y ej := by
    have hd : DifferentiableAt ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ L_xy (x', y')) x) y :=
      ((contDiffAt_fst_fderiv hL_cd le_rfl).comp y
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero
    exact ((ContinuousLinearMap.apply ℝ ℝ ei).hasFDerivAt.comp y hd.hasFDerivAt).fderiv.symm ▸ rfl
  have hR' := congr_arg (fun T : StrongDual ℝ _ ↦ T ej) (hR.congr_of_eventuallyEq hev_y).fderiv
  have hL' := congr_arg (fun T : StrongDual ℝ _ ↦ T ei) (hL.congr_of_eventuallyEq hev_x).fderiv
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.inr_apply, ContinuousLinearMap.inl_apply] at hR' hL'
  rw [h1, hR', hsym, ← hL']
  rfl

/-- **Unified injectivity of `ConstrainedMinimax.kojimaLinear`**: under upper KKT, upper LICQ,
lower JUC, and strict positivity of the reduced Schur Hessian on nonzero vectors of
`\mathrm{Aff}\, C(x)` (Property A's Schur condition), `P.kojimaLinear α x u v y μ lam wgt` is
injective for every weight vector `wgt : ιG → ℝ` satisfying `wgt i = 1` on `I_+`,
`wgt i = 0` off `I`, and `wgt i ∈ [0, 1]`. -/
theorem injective_kojimaLinear {n m : ℕ} {ιH ιG ιh ιg : Type*}
    [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg] [DecidableEq ιg]
    (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) ιH ιG ιh ιg)
    (α : Finset ιg) {x : EuclideanSpace ℝ (Fin n)} {u : ιH → ℝ} {v : ιG → ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {μ : ιh → ℝ} {lam : ιg → ℝ} {wgt : ιG → ℝ}
    (hobj : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      P.obj p.1 p.2) (x, y))
    (hlowerEq : ∀ i : ιh, ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦ P.lowerEq i p.1 p.2) (x, y))
    (hlowerIneq : ∀ j : ιg, ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦ P.lowerIneq j p.1 p.2) (x, y))
    (hkkt : P.HasUpperKKT x u v y μ lam) (hlicq : P.HasUpperLICQ x)
    (hlow : P.HasLowerJUC x y μ lam) (hα : ∀ j : ιg, j ∈ α ↔ j ∈ P.lowerActive x y)
    (hwgt_pos : ∀ i ∈ P.upperActive x, 0 < v i → wgt i = 1)
    (hwgt_off : ∀ i : ιG, i ∉ P.upperActive x → wgt i = 0)
    (hwgt_bd : ∀ i : ιG, wgt i ∈ Set.Icc 0 1)
    (hschur : ∀ d ∈ (affineSpan ℝ (P.upperCriticalCone x y μ lam) :
        Set (EuclideanSpace ℝ (Fin n))), d ≠ 0 →
      0 < d.ofLp ⬝ᵥ (P.schurReducedHessian α x u v y μ lam *ᵥ d.ofLp)) :
    Function.Injective (P.kojimaLinear α x u v y μ lam wgt) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro d hd
  rcases d with ⟨⟨dx, du, dw⟩, ⟨dy, dμ, dξ⟩⟩
  rw [P.kojimaLinear_apply] at hd
  have h11 : fderiv ℝ (fun x' ↦ fderiv ℝ (fun z ↦ P.lagrangian z y μ lam) x') x dx +
      fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ P.lagrangian x' y' μ lam) x) y dy +
      (∑ i : ιh, dμ i • fderiv ℝ (fun x' ↦ P.lowerEq i x' y) x) -
      (∑ j ∈ α, dξ j • fderiv ℝ (fun x' ↦ P.lowerIneq j x' y) x) +
      (∑ j : ιH, u j • fderiv ℝ (fderiv ℝ (P.upperEq j)) x dx) +
      (∑ j : ιH, du j • fderiv ℝ (P.upperEq j) x) +
      (∑ i : ιG, v i • fderiv ℝ (fderiv ℝ (P.upperIneq i)) x dx) +
      (∑ i : ιG, (wgt i * dw i) • fderiv ℝ (P.upperIneq i) x) = 0 :=
    (InnerProductSpace.toDual ℝ _).symm.injective (by
      simpa using congr_arg (fun z : PrimalDual .. ↦ z.1.1) hd)
  have h121 : ∀ j : ιH, fderiv ℝ (P.upperEq j) x dx = 0 := fun j ↦
    congr_fun (congr_arg (fun z : PrimalDual .. ↦ z.1.2.1) hd) j
  have h122 : ∀ i : ιG, fderiv ℝ (P.upperIneq i) x dx - (1 - wgt i) * dw i = 0 := fun i ↦
    congr_fun (congr_arg (fun z : PrimalDual .. ↦ z.1.2.2) hd) i
  have h21 : fderiv ℝ (fun x' ↦ fderiv ℝ (fun y' ↦ P.lagrangian x' y' μ lam) y) x dx +
      fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ P.lagrangian x z μ lam) y') y dy +
      (∑ i : ιh, dμ i • fderiv ℝ (P.lowerEq i x) y) -
      (∑ j ∈ α, dξ j • fderiv ℝ (P.lowerIneq j x) y) = 0 :=
    (InnerProductSpace.toDual ℝ _).symm.injective (by
      simpa using congr_arg (fun z : PrimalDual .. ↦ z.2.1) hd)
  have h221 : ∀ i : ιh,
      fderiv ℝ (fun x' ↦ P.lowerEq i x' y) x dx + fderiv ℝ (P.lowerEq i x) y dy = 0 := fun i ↦
    congr_fun (congr_arg (fun z : PrimalDual .. ↦ z.2.2.1) hd) i
  have h222 : ∀ j : ιg, -(fderiv ℝ (fun x' ↦ P.lowerIneq j x' y) x dx +
      fderiv ℝ (P.lowerIneq j x) y dy) + (if j ∈ α then 0 else dξ j) = 0 := fun j ↦
    congr_fun (congr_arg (fun z : PrimalDual .. ↦ z.2.2.2) hd) j
  let K := P.kktMatrix α x y μ lam
  let N := P.crossBlock α x y μ lam
  let z_low : Fin m ⊕ (ιh ⊕ α) → ℝ := Sum.elim dy.ofLp (Sum.elim dμ fun r ↦ dξ r.1)
  have hK_unit : IsUnit K := by
    obtain ⟨hf_d, hh_d, hg_d⟩ := lower_differentiableAt_y P hobj hlowerEq hlowerIneq
    exact isUnit_kktMatrix_of_active_iff P α x y μ lam hα hf_d hh_d hg_d hlow
  have hKN : K *ᵥ z_low + N *ᵥ dx.ofLp = 0 := by
    have hLxy_cd : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        P.lagrangian p.1 p.2 μ lam) (x, y) := by
      rw [show (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
          P.lagrangian p.1 p.2 μ lam) = fun p ↦ P.obj p.1 p.2 +
          (∑ i : ιh, μ i * P.lowerEq i p.1 p.2) -
          (∑ j : ιg, lam j * P.lowerIneq j p.1 p.2) from
        funext fun p ↦ P.lagrangian_apply ..]
      exact (hobj.add (ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (hlowerEq i))).sub
        (ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul (hlowerIneq j))
    have hLy_cd : ContDiffAt ℝ 2 (fun y' ↦ P.lagrangian x y' μ lam) y :=
      hLxy_cd.comp y (contDiffAt_const.prodMk contDiffAt_id)
    ext a
    rcases a with l | (i | r)
    · have h21_l := congr_arg (fun L : StrongDual ℝ _ ↦ L (EuclideanSpace.single l (1 : ℝ))) h21
      simp only [add_apply, sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
        smul_eq_mul, zero_apply] at h21_l
      have hG22 : (Optimization.hessianMatrix (fun y' ↦ P.lagrangian x y' μ lam) y *ᵥ dy.ofLp) l =
          fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ P.lagrangian x z μ lam) y') y dy
            (EuclideanSpace.single l 1) := by
        conv_rhs => rw [← sum_ofLp_smul_single dy, map_sum]
        simp only [FunLike.coe_sum, Finset.sum_apply, map_smul, smul_apply, smul_eq_mul,
          Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Optimization.hessianMatrix_apply,
          (ContDiffAt.isSymmSndFDerivAt hLy_cd (by simp)).eq, mul_comm]
      have hN1 : ((P.crossHessian x y μ lam)ᵀ *ᵥ dx.ofLp) l =
          fderiv ℝ (fun x' ↦ fderiv ℝ (fun y' ↦ P.lagrangian x' y' μ lam) y) x dx
            (EuclideanSpace.single l 1) := by
        have hdL : DifferentiableAt ℝ
            (fun x' ↦ fderiv ℝ (fun y' ↦ P.lagrangian x' y' μ lam) y) x :=
          ((hLxy_cd.fderiv_slice (m := 1) le_rfl).comp x
            (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero
        have happ : ∀ k, fderiv ℝ (fun x' ↦ fderiv ℝ (fun y' ↦ P.lagrangian x' y' μ lam) y
              (EuclideanSpace.single l 1)) x (EuclideanSpace.single k 1) =
            fderiv ℝ (fun x' ↦ fderiv ℝ (fun y' ↦ P.lagrangian x' y' μ lam) y) x
              (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) := fun k ↦ by
          have h := congr_arg (fun T : StrongDual ℝ _ ↦ T (EuclideanSpace.single k 1))
            ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l 1)).hasFDerivAt.comp x
              hdL.hasFDerivAt).fderiv
          simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.apply_apply] using h
        conv_rhs => rw [← sum_ofLp_smul_single dx, map_sum]
        simp only [FunLike.coe_sum, Finset.sum_apply, map_smul, smul_apply, smul_eq_mul,
          Matrix.mulVec, dotProduct, Matrix.transpose_apply, P.crossHessian_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [happ k, mul_comm]
      have hg_sum : (∑ j ∈ α, dξ j * fderiv ℝ (P.lowerIneq j x) y (EuclideanSpace.single l 1)) =
          ∑ r : α, dξ r.1 * fderiv ℝ (P.lowerIneq r.1 x) y (EuclideanSpace.single l 1) :=
        (Finset.sum_coe_sort α _).symm
      dsimp only [K, N, z_low]
      rw [P.kktMatrix_def, P.crossBlock_def]
      simp only [Pi.add_apply, Pi.zero_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
        Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Matrix.transpose_apply, Matrix.neg_apply, ConstrainedMinimax.jacobianMatrix_apply] at *
      rw [← h21_l, ← hG22, ← hN1, hg_sum]
      simp only [neg_mul, Finset.sum_neg_distrib]
      have h_eq1 : (∑ x_1 : ιh, fderiv ℝ (fun z ↦ P.lowerEq x_1 x z) y
          (EuclideanSpace.single l 1) * dμ x_1) =
          ∑ x_1 : ιh, dμ x_1 * fderiv ℝ (P.lowerEq x_1 x) y (EuclideanSpace.single l 1) :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have h_eq2 : (∑ x_1 : α, fderiv ℝ (fun z ↦ P.lowerIneq x_1.1 x z) y
          (EuclideanSpace.single l 1) * dξ x_1.1) =
          ∑ x_1 : α, dξ x_1.1 * fderiv ℝ (P.lowerIneq x_1.1 x) y (EuclideanSpace.single l 1) :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [h_eq1, h_eq2]
      ring
    · have hi := h221 i
      rw [ConstrainedMinimax.fderiv_eq_jacobianMatrix_mulVec
          (fun x' (i : ιh) ↦ P.lowerEq i x' y) x dx i,
        ConstrainedMinimax.fderiv_eq_jacobianMatrix_mulVec
          (fun y' (i : ιh) ↦ P.lowerEq i x y') y dy i] at hi
      dsimp only [K, N, z_low]
      rw [P.kktMatrix_def, P.crossBlock_def]
      simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero] at hi ⊢
      linarith
    · have hr := h222 r.1
      simp only [r.2, ↓reduceIte, add_zero, neg_eq_zero] at hr
      rw [ConstrainedMinimax.fderiv_eq_jacobianMatrix_mulVec
          (fun x' (r' : α) ↦ P.lowerIneq r'.1 x' y) x dx r,
        ConstrainedMinimax.fderiv_eq_jacobianMatrix_mulVec
          (fun y' (r' : α) ↦ P.lowerIneq r'.1 x y') y dy r] at hr
      dsimp only [K, N, z_low]
      rw [P.kktMatrix_def, P.crossBlock_def]
      simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.fromRows_apply_inr, Matrix.neg_apply, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero] at hr ⊢
      simp only [neg_mul, Finset.sum_neg_distrib]
      linarith
  have hz_low_eq : z_low = -(K⁻¹ * N) *ᵥ dx.ofLp := by
    have hmul := congr_arg (K⁻¹ *ᵥ ·) hKN
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul K ((Matrix.isUnit_iff_isUnit_det K).1 hK_unit),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
    rw [Matrix.neg_mulVec]
    exact eq_neg_of_add_eq_zero_left hmul
  have hdx_cone : dx ∈ (affineSpan ℝ (P.upperCriticalCone x y μ lam) :
      Set (EuclideanSpace ℝ (Fin n))) := by
    rw [affineSpan_upperCriticalCone_eq P hkkt hlicq]
    refine ⟨h121, fun i hi hv ↦ ?_⟩
    have h1 := h122 i
    rw [hwgt_pos i hi hv, sub_self, zero_mul, sub_zero] at h1
    exact h1
  have h11_dx := congr_arg (fun L : StrongDual ℝ _ ↦ L dx) h11
  simp only [add_apply, sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    zero_apply] at h11_dx
  have hdu_zero : ∑ j : ιH, du j * fderiv ℝ (P.upperEq j) x dx = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [h121 j, mul_zero]
  have hdw_sum : ∑ i : ιG, (wgt i * dw i) * fderiv ℝ (P.upperIneq i) x dx =
      ∑ i : ιG, wgt i * (1 - wgt i) * dw i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hi : fderiv ℝ (P.upperIneq i) x dx = (1 - wgt i) * dw i := sub_eq_zero.1 (h122 i)
      rw [hi]; ring
  have hhess_quad : fderiv ℝ (fun x' ↦ fderiv ℝ (fun z ↦ P.lagrangian z y μ lam) x') x dx dx +
      (∑ j : ιH, u j * fderiv ℝ (fderiv ℝ (P.upperEq j)) x dx dx) +
      (∑ i : ιG, v i * fderiv ℝ (fderiv ℝ (P.upperIneq i)) x dx dx) =
      dx.ofLp ⬝ᵥ ((Optimization.hessianMatrix (fun x' ↦ P.lagrangian x' y μ lam) x +
        (∑ j : ιH, u j • Optimization.hessianMatrix (P.upperEq j) x) +
        (∑ i : ιG, v i • Optimization.hessianMatrix (P.upperIneq i) x)) *ᵥ dx.ofLp) := by
    simp only [Matrix.add_mulVec, dotProduct_add, Matrix.sum_mulVec, Matrix.smul_mulVec,
      dotProduct_sum, dotProduct_smul, smul_eq_mul,
      Optimization.fderiv_fderiv_eq_dotProduct_mulVec]
  have hcross_quad : fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ P.lagrangian x' y' μ lam) x) y dy dx +
      (∑ i : ιh, dμ i * fderiv ℝ (fun x' ↦ P.lowerEq i x' y) x dx) -
      (∑ j ∈ α, dξ j * fderiv ℝ (fun x' ↦ P.lowerIneq j x' y) x dx) =
      -(dx.ofLp ⬝ᵥ ((Nᵀ * K⁻¹ * N) *ᵥ dx.ofLp)) := by
    have hxy_d : fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ P.lagrangian x' y' μ lam) x) y dy dx =
        dx.ofLp ⬝ᵥ (P.crossHessian x y μ lam *ᵥ dy.ofLp) := by
      have hdx_sum : dx = ∑ i : Fin n, dx.ofLp i • EuclideanSpace.single i (1 : ℝ) :=
        (sum_ofLp_smul_single dx).symm
      have hdy_sum : dy = ∑ l : Fin m, dy.ofLp l • EuclideanSpace.single l (1 : ℝ) :=
        (sum_ofLp_smul_single dy).symm
      have h1 : fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ P.lagrangian x' y' μ lam) x) y dy dx =
          ∑ i : Fin n, ∑ l : Fin m, dx.ofLp i * dy.ofLp l * P.crossHessian x y μ lam i l := by
        have hdy_exp : fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ P.lagrangian x' y' μ lam) x) y dy dx =
            ∑ l : Fin m, dy.ofLp l * (fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦
              P.lagrangian x' y' μ lam) x) y (EuclideanSpace.single l 1) dx) := by
          conv_lhs => rw [hdy_sum, map_sum, FunLike.coe_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [map_smul, smul_apply, smul_eq_mul]
        have hdx_exp (l : Fin m) :
            fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ P.lagrangian x' y' μ lam) x) y
              (EuclideanSpace.single l 1) dx =
            ∑ i : Fin n, dx.ofLp i * P.crossHessian x y μ lam i l := by
          conv_lhs => rw [hdx_sum, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, smul_eq_mul, crossHessian_symm_apply P hobj hlowerEq hlowerIneq i l]
        rw [hdy_exp]
        simp_rw [hdx_exp, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        ring
      rw [h1]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    have hh_x : ∑ i : ιh, dμ i * fderiv ℝ (fun x' ↦ P.lowerEq i x' y) x dx =
        dμ ⬝ᵥ (ConstrainedMinimax.jacobianMatrix (fun x' i ↦ P.lowerEq i x' y) x *ᵥ dx.ofLp) := by
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ConstrainedMinimax.fderiv_eq_jacobianMatrix_mulVec
        (fun x' i ↦ P.lowerEq i x' y) x dx i]
    have hg_x : ∑ j ∈ α, dξ j * fderiv ℝ (fun x' ↦ P.lowerIneq j x' y) x dx =
        (fun r : α ↦ dξ r.1) ⬝ᵥ (ConstrainedMinimax.jacobianMatrix
          (fun x' (r : α) ↦ P.lowerIneq r.1 x' y) x *ᵥ dx.ofLp) := by
      rw [← Finset.sum_coe_sort α _]
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [ConstrainedMinimax.fderiv_eq_jacobianMatrix_mulVec
        (fun x' (r : α) ↦ P.lowerIneq r.1 x' y) x dx r]
    have hNx : z_low ⬝ᵥ (N *ᵥ dx.ofLp) =
        dx.ofLp ⬝ᵥ (P.crossHessian x y μ lam *ᵥ dy.ofLp) +
          dμ ⬝ᵥ (ConstrainedMinimax.jacobianMatrix
            (fun x' i ↦ P.lowerEq i x' y) x *ᵥ dx.ofLp) -
          (fun r : α ↦ dξ r.1) ⬝ᵥ (ConstrainedMinimax.jacobianMatrix
            (fun x' (r : α) ↦ P.lowerIneq r.1 x' y) x *ᵥ dx.ofLp) := by
      have h1 : dy.ofLp ⬝ᵥ ((P.crossHessian x y μ lam)ᵀ *ᵥ dx.ofLp) =
          dx.ofLp ⬝ᵥ (P.crossHessian x y μ lam *ᵥ dy.ofLp) := by
        rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
      dsimp only [z_low, N]; rw [P.crossBlock_def]
      simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Matrix.mulVec, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
        Matrix.neg_apply, Matrix.transpose_apply] at h1 ⊢
      simp only [mul_neg, neg_mul, Finset.sum_neg_distrib]
      linarith
    have hdot_NT : dx.ofLp ⬝ᵥ (Nᵀ *ᵥ z_low) = z_low ⬝ᵥ (N *ᵥ dx.ofLp) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    rw [hxy_d, hh_x, hg_x, ← hNx, ← hdot_NT, hz_low_eq, Matrix.neg_mulVec, Matrix.mulVec_neg,
      dotProduct_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
  have hschur_add : dx.ofLp ⬝ᵥ (P.schurReducedHessian α x u v y μ lam *ᵥ dx.ofLp) +
      (∑ i : ιG, wgt i * (1 - wgt i) * dw i ^ 2) = 0 := by
    rw [P.schurReducedHessian_def, Matrix.sub_mulVec, dotProduct_sub, ← hhess_quad, sub_eq_add_neg,
      show -(dx.ofLp ⬝ᵥ (((P.crossBlock α x y μ lam)ᵀ * (P.kktMatrix α x y μ lam)⁻¹ *
          P.crossBlock α x y μ lam) *ᵥ dx.ofLp)) =
        fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ P.lagrangian x' y' μ lam) x) y dy dx +
          (∑ i : ιh, dμ i * fderiv ℝ (fun x' ↦ P.lowerEq i x' y) x dx) -
          (∑ j ∈ α, dξ j * fderiv ℝ (fun x' ↦ P.lowerIneq j x' y) x dx) from hcross_quad.symm]
    linarith [h11_dx, hdu_zero, hdw_sum]
  have hdw_nn : 0 ≤ ∑ i : ιG, wgt i * (1 - wgt i) * dw i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (hwgt_bd i).1 (sub_nonneg.2 (hwgt_bd i).2)) (sq_nonneg (dw i))
  have hdx0 : dx = 0 := by
    by_contra hne
    linarith [hschur dx hdx_cone hne, hschur_add, hdw_nn]
  have hz_low0 : z_low = 0 := by
    have hdx_lp : dx.ofLp = 0 := by simp [hdx0]
    rw [hz_low_eq, hdx_lp, Matrix.mulVec_zero]
  have hdy0 : dy = 0 := by
    apply WithLp.ofLp_injective 2
    exact funext fun l ↦ congr_fun hz_low0 (.inl l)
  have hdμ0 : dμ = 0 := funext fun i ↦ congr_fun hz_low0 (.inr (.inl i))
  have hdξ0 : dξ = 0 := funext fun j ↦ by
    by_cases hj : j ∈ α
    · exact congr_fun hz_low0 (.inr (.inr ⟨j, hj⟩))
    · have hj' := h222 j
      simp only [hdx0, hdy0, map_zero, add_zero, neg_zero, zero_add, hj, ↓reduceIte] at hj'
      exact hj'
  have hdw_off : ∀ i : ιG, i ∉ P.upperActive x → dw i = 0 := fun i hi ↦ by
    have hi' := h122 i
    rw [hdx0, map_zero, zero_sub, hwgt_off i hi, sub_zero, one_mul, neg_eq_zero] at hi'
    exact hi'
  have hdw_mul : ∀ i : ιG, wgt i * dw i = if i ∈ P.upperActive x then dw i else 0 := fun i ↦ by
    by_cases hi : i ∈ P.upperActive x
    · have hi' := h122 i
      rw [hdx0, map_zero, zero_sub, neg_eq_zero, sub_mul, one_mul, sub_eq_zero] at hi'
      rw [ite_eq_left hi]; exact hi'.symm
    · simp [hdw_off i hi]
  let w_act : ιG → ℝ := fun i ↦ if i ∈ P.upperActive x then dw i else 0
  have hstat0 : (∑ j : ιH, du j • fderiv ℝ (P.upperEq j) x) +
      (∑ i : ιG, w_act i • fderiv ℝ (P.upperIneq i) x) = 0 := by
    have h11' := h11
    simp only [hdx0, hdy0, hdμ0, hdξ0, Pi.zero_apply, map_zero, zero_smul, smul_zero,
      Finset.sum_const_zero, add_zero, sub_zero, zero_add] at h11'
    simpa only [w_act, hdw_mul] using h11'
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x' ↦ P.lagrangian x' y μ lam
  have hlicq_prog := (Optimization.NonlinearProgram.hasLICQ_iff_forall_sum_eq_zero
      (P.upperProgram φ) x).1 ((P.hasUpperLICQ_iff_upperProgram φ x).1 hlicq)
    du (-w_act) (fun i hi ↦ by
      rw [P.upperProgram_activeSet] at hi
      dsimp [w_act]; simp [hi])
    (by
      have hneg : ∀ i : ιG, fderiv ℝ ((P.upperProgram φ).ineqCon i) x =
          -fderiv ℝ (P.upperIneq i) x := fun i ↦ by
        change fderiv ℝ (fun z ↦ -P.upperIneq i z) x = _; exact fderiv_fun_neg
      simp only [hneg, Pi.neg_apply, neg_smul, smul_neg, neg_neg]
      exact hstat0)
  have hdu0 : du = 0 := hlicq_prog.1
  have hdw0 : dw = 0 := funext fun i ↦ by
    by_cases hi : i ∈ P.upperActive x
    · have hi0 := neg_eq_zero.1 (congr_fun hlicq_prog.2 i)
      dsimp [w_act] at hi0; rwa [ite_eq_left hi] at hi0
    · exact hdw_off i hi
  exact pd_ext_euclid hdx0 hdu0 hdw0 hdy0 hdμ0 hdξ0

/-- **Strict differentiability and invertibility of `P.kojimaMap` under `HasUpperJUC`**: under
`$C^2$` regularity and `HasUpperJUC`, `P.kojimaMap` is locally
`$C^1$` near `zStar` with strict Fréchet derivative `P.kojimaLinear ...` which is bijective
(invertible as a continuous linear map). -/
theorem hasStrictFDerivAt_and_isInvertible_kojimaMap_of_hasUpperJUC {n m : ℕ}
    {ιH ιG ιh ιg : Type*} [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    [DecidableEq ιG] [DecidableEq ιg]
    (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) ιH ιG ιh ιg)
    {xStar : EuclideanSpace ℝ (Fin n)} {uStar : ιH → ℝ} {vStar : ιG → ℝ}
    {yStar : EuclideanSpace ℝ (Fin m)} {μStar : ιh → ℝ} {lamStar : ιg → ℝ}
    (hobj : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      P.obj p.1 p.2) (xStar, yStar))
    (hlowerEq : ∀ i : ιh, ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦ P.lowerEq i p.1 p.2) (xStar, yStar))
    (hlowerIneq : ∀ j : ιg, ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦ P.lowerIneq j p.1 p.2) (xStar, yStar))
    (hupperEq : ∀ j : ιH, ContDiffAt ℝ 2 (P.upperEq j) xStar)
    (hupperIneq : ∀ i : ιG, ContDiffAt ℝ 2 (P.upperIneq i) xStar)
    (hjuc : P.HasUpperJUC xStar uStar vStar yStar μStar lamStar) :
    let wStar := vStar + fun i ↦ P.upperIneq i xStar
    let ξStar := lamStar + fun j ↦ P.lowerIneq j xStar yStar
    let zStar : PrimalDual (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
        ιH ιG ιh ιg := ((xStar, uStar, wStar), (yStar, μStar, ξStar))
    let β := Finset.univ.filter fun i : ιG ↦ P.upperIneq i xStar = 0
    let α := P.lowerActiveFinset xStar yStar
    let L := P.kojimaLinear α xStar uStar vStar yStar μStar lamStar
      (fun i ↦ if i ∈ β then 1 else 0)
    P.kojimaMap =ᶠ[𝓝 zStar] P.kojimaSmooth β α ∧
      ContDiffAt ℝ 1 P.kojimaMap zStar ∧
      HasStrictFDerivAt P.kojimaMap L zStar ∧
      L.IsInvertible := by
  classical
  intro wStar ξStar zStar β α L
  rcases hjuc with ⟨hkkt, hlicq, hsc_up, hlow, hssosc_up⟩
  have hup_sc : (∀ i ∈ β, 0 < wStar i) ∧ (∀ i ∉ β, wStar i < 0) := by
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have hi' : i ∈ P.upperActive xStar :=
        P.mem_upperActive_iff.2 (Finset.mem_filter.1 hi).2
      simpa [wStar, P.mem_upperActive_iff.1 hi'] using hsc_up i hi'
    · have hi' : i ∉ P.upperActive xStar := fun h ↦
        hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, P.mem_upperActive_iff.1 h⟩)
      have hv0 : vStar i = 0 :=
        (mul_eq_zero.1 (hkkt.2.2.1 i)).resolve_right (P.mem_upperActive_iff.not.1 hi')
      have hlt : P.upperIneq i xStar < 0 := lt_of_le_of_ne (hkkt.1.2 i) hi'
      simpa [wStar, hv0] using hlt
  have hlow_sc : (∀ j ∈ α, 0 < ξStar j) ∧ (∀ j ∉ α, ξStar j < 0) := by
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have hj' : j ∈ P.lowerActive xStar yStar := P.mem_lowerActiveFinset_iff.1 hj
      simpa [ξStar, P.mem_lowerActive_iff.1 hj'] using hlow.2.2.1 j
    · have hj' : j ∉ P.lowerActive xStar yStar := P.mem_lowerActiveFinset_iff.not.1 hj
      have hlam0 : lamStar j = 0 :=
        (mul_eq_zero.1 (hlow.1.2.2.1 j)).resolve_right hj'
      have hlt : P.lowerIneq j xStar yStar < 0 := lt_of_le_of_ne (hlow.1.1.2 j) hj'
      simpa [ξStar, hlam0] using hlt
  have hw_ev : ∀ᶠ z : PrimalDual (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
      ιH ιG ιh ιg in 𝓝 zStar,
      (∀ i ∈ β, 0 ≤ z.1.2.2 i) ∧ (∀ i ∉ β, z.1.2.2 i ≤ 0) :=
    (Filter.eventually_all.2 fun i ↦ by
      by_cases hi : i ∈ β
      · exact ((((continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp
          continuous_fst))).continuousAt.tendsto).eventually (Ioi_mem_nhds (hup_sc.1 i hi))).mono
          fun _ h _ ↦ h.le
      · exact Eventually.of_forall fun _ h ↦ absurd h hi).and
    (Filter.eventually_all.2 fun i ↦ by
      by_cases hi : i ∈ β
      · exact Eventually.of_forall fun _ h ↦ absurd hi h
      · exact ((((continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp
          continuous_fst))).continuousAt.tendsto).eventually (Iio_mem_nhds (hup_sc.2 i hi))).mono
          fun _ h _ ↦ h.le)
  have hξ_ev : ∀ᶠ z : PrimalDual (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
      ιH ιG ιh ιg in 𝓝 zStar,
      (∀ j ∈ α, 0 ≤ z.2.2.2 j) ∧ (∀ j ∉ α, z.2.2.2 j ≤ 0) :=
    (Filter.eventually_all.2 fun j ↦ by
      by_cases hj : j ∈ α
      · exact ((((continuous_apply j).comp (continuous_snd.comp (continuous_snd.comp
          continuous_snd))).continuousAt.tendsto).eventually (Ioi_mem_nhds (hlow_sc.1 j hj))).mono
          fun _ h _ ↦ h.le
      · exact Eventually.of_forall fun _ h ↦ absurd h hj).and
    (Filter.eventually_all.2 fun j ↦ by
      by_cases hj : j ∈ α
      · exact Eventually.of_forall fun _ h ↦ absurd hj h
      · exact ((((continuous_apply j).comp (continuous_snd.comp (continuous_snd.comp
          continuous_snd))).continuousAt.tendsto).eventually (Iio_mem_nhds (hlow_sc.2 j hj))).mono
          fun _ h _ ↦ h.le)
  have hev_eq : P.kojimaMap =ᶠ[𝓝 zStar] P.kojimaSmooth β α := by
    filter_upwards [hw_ev, hξ_ev] with z hw hξ
    exact P.kojimaMap_eq_kojimaSmooth β α hw hξ
  have hsm_cd : ContDiffAt ℝ 1 (P.kojimaSmooth β α) zStar :=
    contDiffAt_kojimaSmooth P β α hobj hlowerEq hlowerIneq hupperEq hupperIneq
  have hkoj_cd : ContDiffAt ℝ 1 P.kojimaMap zStar := hsm_cd.congr_of_eventuallyEq hev_eq
  have hsm_fd := hasFDerivAt_kojimaSmooth P β α (z := zStar)
    hobj hlowerEq hlowerIneq hupperEq hupperIneq
  have hmask_v : (fun i ↦ if i ∈ β then wStar i else 0) = vStar := funext fun i ↦ by
    by_cases hi : i ∈ β
    · have hi' : i ∈ P.upperActive xStar :=
        P.mem_upperActive_iff.2 (Finset.mem_filter.1 hi).2
      simp [hi, wStar, P.mem_upperActive_iff.1 hi']
    · have hi' : i ∉ P.upperActive xStar := fun h ↦
        hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, P.mem_upperActive_iff.1 h⟩)
      have hv0 : vStar i = 0 :=
        (mul_eq_zero.1 (hkkt.2.2.1 i)).resolve_right (P.mem_upperActive_iff.not.1 hi')
      simp [hi, hv0]
  have hmask_lam : (fun j ↦ if j ∈ α then ξStar j else 0) = lamStar := funext fun j ↦ by
    by_cases hj : j ∈ α
    · have hj' : j ∈ P.lowerActive xStar yStar := P.mem_lowerActiveFinset_iff.1 hj
      simp [hj, ξStar, P.mem_lowerActive_iff.1 hj']
    · have hj' : j ∉ P.lowerActive xStar yStar := P.mem_lowerActiveFinset_iff.not.1 hj
      have hl0 : lamStar j = 0 :=
        (mul_eq_zero.1 (hlow.1.2.2.1 j)).resolve_right hj'
      simp [hj, hl0]
  have hL_eq : fderiv ℝ P.kojimaMap zStar = L := by
    rw [hev_eq.fderiv_eq]
    simpa only [zStar, hmask_v, hmask_lam] using hsm_fd.fderiv
  have hstrict : HasStrictFDerivAt P.kojimaMap L zStar :=
    hL_eq ▸ hkoj_cd.hasStrictFDerivAt_fderiv one_ne_zero
  have hpropA := ConstrainedMinimax.HasUpperJUC.hasPropertyA P
    ⟨hkkt, hlicq, hsc_up, hlow, hssosc_up⟩
  have hinj : Function.Injective L := injective_kojimaLinear P α hobj hlowerEq hlowerIneq
    hkkt hlicq hlow (fun _ ↦ P.mem_lowerActiveFinset_iff)
    (fun i hi _ ↦ by simp [β, P.mem_upperActive_iff.1 hi])
    (fun i hi ↦ by simp [β, P.mem_upperActive_iff.not.1 hi])
    (fun i ↦ by by_cases hi : i ∈ β <;> simp [hi])
    hpropA.2.2.2
  have hbij : Function.Bijective L :=
    ⟨hinj, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hinj⟩
  let e := (LinearEquiv.ofBijective L.toLinearMap hbij).toContinuousLinearEquiv
  have he_inv : (L : _ →L[ℝ] _) = (e : _ →L[ℝ] _) := ContinuousLinearMap.ext fun _ ↦ rfl
  exact ⟨hev_eq, hkoj_cd, hstrict, he_inv ▸ ContinuousLinearMap.isInvertible_equiv (f := e)⟩

end InjectivityAndNsing

end Papers.arxiv_2111_05680
