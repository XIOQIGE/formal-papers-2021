/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, "Bohr Neighborhoods in
   Generalized Difference Sets", arXiv:2108.01302, https://arxiv.org/abs/2108.01302, DOI:
   https://doi.org/10.37236/10622. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01302.MeanErgodic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.PositiveDefinite.Function.GNS
import TauCeti.MeasureTheory.Function.Lp.Product
import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# Weak-Mixing Correlations, van der Corput Lemma, and Roth Reduction

Formalization of weak-mixing correlation decay in density (Lemma 3.5), the Hilbert-space van der
Corput lemma along Følner sequences (Lemma 3.6), and the bilinear correlation vanishing lemmas
(Lemmas 3.7–3.8) from Section 3 of John T. Griesmer,
*Bohr neighborhoods in generalized difference sets*
(`BohrNhoodsGeneralDiffs.tex`, lines 394–458).

## Main declarations

- **Weak-mixing correlations (Lemma 3.5)**:
  `tendstoInDensity_inner_koopman_of_mem_weakMixing`,
  `tendstoInDensity_integral_mul_koopman_of_mem_weakMixing`,
  `tendstoInDensity_norm_actionInvariantProjection_mul`,
  `tendstoInDensity_norm_actionInvariantProjection_mul_of_memLp_top_left`.
- **Hilbert-space van der Corput lemma (Lemma 3.6)**:
  `tendsto_norm_folnerAverage_zero_of_vanDerCorput`.
- **Bilinear correlation vanishing (Lemmas 3.7–3.8)**:
  `tendsto_folnerAverage_ap_mul_wm_zero`,
  `tendsto_folnerAverage_ap_mul_wm_zero_of_memLp_top`,
  `tendsto_folnerAverage_mul_wm_zero_of_ergodic`.

See `Papers/arxiv-2108.01302/WeakMixingCounterexamples.lean` (`WeakMixingCounterexamples`) for
precision notes and compiling counterexamples demonstrating why the `L²`-product / `L^∞` and
ergodicity hypotheses in Lemmas 3.5(ii), 3.7, and 3.8 are needed.

## Formalization notes

- Lemmas 3.5(ii), 3.7, and 3.8 (`BohrNhoodsGeneralDiffs.tex`, lines 397–442): the formalizations
  include explicit `L²`-product / `L^∞` integrability hypotheses (in Lemmas 3.5(ii), 3.7, and 3.8)
  and `[ErgodicVAdd G X μ]` (in Lemma 3.8), matching the counterexamples in
  `WeakMixingCounterexamples`.
-/

public section

open Filter Finset Function MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Pointwise symmDiff Topology

namespace Papers.arxiv_2108_01302

/-! ### 1. Weak-Mixing Correlation Decay in Density (Lemma 3.5) -/

section WeakMixingCorrelations

private noncomputable def hsKernelOp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (K : Lp ℂ 2 (μ.prod μ)) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ star ((InnerProductSpace.toDual ℂ (Lp ℂ 2 μ)).symm
        ((innerSL ℂ K).comp (Lp.prodMulL u)))
      map_add' := fun u₁ u₂ ↦ by
        have hlin : (InnerProductSpace.toDual ℂ (Lp ℂ 2 μ)).symm
            ((innerSL ℂ K).comp (Lp.prodMulL (u₁ + u₂))) =
            (InnerProductSpace.toDual ℂ (Lp ℂ 2 μ)).symm
              ((innerSL ℂ K).comp (Lp.prodMulL u₁)) +
            (InnerProductSpace.toDual ℂ (Lp ℂ 2 μ)).symm
              ((innerSL ℂ K).comp (Lp.prodMulL u₂)) := ext_inner_right ℂ fun v ↦ by
          rw [inner_add_left, InnerProductSpace.toDual_symm_apply,
            InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
          simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, Lp.prodMulL_apply,
            Lp.prodMul_add_left, inner_add_right]
        rw [hlin, star_add]
      map_smul' := fun c u ↦ by
        simp only [RingHom.id_apply]
        have hlin : (InnerProductSpace.toDual ℂ (Lp ℂ 2 μ)).symm
            ((innerSL ℂ K).comp (Lp.prodMulL (c • u))) =
            star c • (InnerProductSpace.toDual ℂ (Lp ℂ 2 μ)).symm
              ((innerSL ℂ K).comp (Lp.prodMulL u)) := ext_inner_right ℂ fun v ↦ by
          rw [inner_smul_left, InnerProductSpace.toDual_symm_apply,
            InnerProductSpace.toDual_symm_apply]
          simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, Lp.prodMulL_apply,
            Lp.prodMul_smul_left, inner_smul_right, RCLike.star_def, Complex.conj_conj]
        rw [hlin, star_smul, star_star] }
    ‖K‖ fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_star, LinearIsometryEquiv.norm_map]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, Lp.prodMulL_apply]
      calc ‖⟪K, Lp.prodMul u v⟫_ℂ‖ ≤ ‖K‖ * ‖Lp.prodMul u v‖ := norm_inner_le_norm _ _
        _ = ‖K‖ * ‖u‖ * ‖v‖ := by rw [Lp.norm_prodMul, mul_assoc]

private lemma inner_hsKernelOp_right {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (K : Lp ℂ 2 (μ.prod μ)) (u v : Lp ℂ 2 μ) :
    ⟪hsKernelOp K u, v⟫_ℂ = ⟪Lp.prodMul u (star v), K⟫_ℂ := by
  let w := (InnerProductSpace.toDual ℂ (Lp ℂ 2 μ)).symm ((innerSL ℂ K).comp (Lp.prodMulL u))
  have hw : ∀ z, ⟪w, z⟫_ℂ = ⟪K, Lp.prodMul u z⟫_ℂ := fun z ↦ by
    rw [← inner_conj_symm]; simp [w]
  change ⟪star w, v⟫_ℂ = _
  have h1 := inner_star_star_lp w (star v); rw [star_star] at h1
  rw [h1, hw (star v), inner_conj_symm]

private lemma inner_hsKernelOp_left {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (K : Lp ℂ 2 (μ.prod μ)) (u v : Lp ℂ 2 μ) :
    ⟪v, hsKernelOp K u⟫_ℂ = ⟪K, Lp.prodMul u (star v)⟫_ℂ := by
  rw [← inner_conj_symm, inner_hsKernelOp_right, inner_conj_symm]

private lemma isCompactOperator_hsKernelOp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (K : Lp ℂ 2 (μ.prod μ)) :
    IsCompactOperator (hsKernelOp K) := by
  classical
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 μ)
  have sb : Orthonormal ℂ (fun i : ι ↦ star (b i)) := orthonormal_iff_ite.mpr fun i j ↦ by
    rw [inner_star_star_lp, orthonormal_iff_ite.mp b.orthonormal]; split_ifs <;> simp
  let b_star : HilbertBasis ι ℂ (Lp ℂ 2 μ) := HilbertBasis.mkOfOrthogonalEqBot sb <| by
    rw [Submodule.eq_bot_iff]; intro v hv; rw [Submodule.mem_orthogonal] at hv
    have hsv : star v ∈ (Submodule.span ℂ (Set.range b))ᗮ := by
      rw [Submodule.mem_orthogonal]
      refine fun w hw ↦ Submodule.span_induction (p := fun w _ ↦ ⟪w, star v⟫_ℂ = 0) ?_
        (inner_zero_left _) (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_left, h1, h2, add_zero])
        (fun _ _ _ h1 ↦ by rw [inner_smul_left, h1, mul_zero]) hw
      rintro _ ⟨i, rfl⟩
      have heq := inner_star_star_lp (b i) (star v)
      rw [star_star, hv (star (b i)) (Submodule.subset_span ⟨i, rfl⟩)] at heq
      simpa using congrArg conj heq.symm
    have hbot : (Submodule.span ℂ (Set.range b))ᗮ = ⊥ := by
      rw [← Submodule.orthogonal_closure]
      change (Submodule.span ℂ (Set.range b)).topologicalClosureᗮ = ⊥
      rw [b.dense_span, Submodule.top_orthogonal_eq_bot]
    have h0 := congrArg star ((Submodule.mem_bot ℂ).mp (hbot ▸ hsv))
    simpa [star_star] using h0
  refine ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top (b := b) ?_
  have heq : (hsKernelOp K).hilbertSchmidtEnergy b = ‖K‖ₑ ^ 2 := by
    rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
    have hcol (i : ι) : ‖hsKernelOp K (b i)‖ₑ ^ 2 =
        ∑' j : ι, ‖⟪(b.prod b_star) (i, j), K⟫_ℂ‖ₑ ^ 2 := by
      rw [← b.tsum_enorm_sq_inner (hsKernelOp K (b i))]
      refine tsum_congr fun j ↦ ?_
      rw [inner_hsKernelOp_left, HilbertBasis.prod_apply, ← inner_conj_symm]
      simp only [b_star, HilbertBasis.coe_mkOfOrthogonalEqBot, eNorm_eq_nnNorm, RCLike.nnNorm_conj]
    simp_rw [hcol, ← tsum_prod]; exact (b.prod b_star).tsum_enorm_sq_inner K
  rw [heq]; exact ENNReal.pow_ne_top eNorm_ne_top

private noncomputable def swapSymmProd {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (K : Lp ℂ 2 (μ.prod μ)) : Lp ℂ 2 (μ.prod μ) :=
  K + star (Lp.compMeasurePreserving MeasurableEquiv.prodComm Measure.measurePreserving_swap K)

private lemma inner_prodMul_star_swap {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (K : Lp ℂ 2 (μ.prod μ)) (w₁ w₂ : Lp ℂ 2 μ) :
    ⟪Lp.prodMul w₁ (star w₂), star (Lp.compMeasurePreserving MeasurableEquiv.prodComm
      Measure.measurePreserving_swap K)⟫_ℂ = ⟪K, Lp.prodMul w₂ (star w₁)⟫_ℂ := by
  let e : (X × X) ≃ᵐ (X × X) := MeasurableEquiv.prodComm
  have mpS : MeasurePreserving e (μ.prod μ) (μ.prod μ) := Measure.measurePreserving_swap
  let S := Lp.compMeasurePreserving MeasurableEquiv.prodComm Measure.measurePreserving_swap K
  rw [L2.inner_def, L2.inner_def, ← mpS.integral_comp']
  refine integral_congr_ae ?_
  filter_upwards [mpS.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_prodMul w₁ (star w₂)),
    TauCeti.ae_of_ae_fst (ν := μ) (Lp.coeFn_star w₂),
    TauCeti.ae_of_ae_snd (μ := μ) (Lp.coeFn_star w₁),
    mpS.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_star S),
    mpS.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving K mpS),
    Lp.coeFn_prodMul w₂ (star w₁)] with p hp1 hp2 hp3 hp4 hp5 hp6
  have hp1' : ((Lp.prodMul w₁ (star w₂) : Lp ℂ 2 (μ.prod μ)) : X × X → ℂ) (e p) =
      (w₁ : X → ℂ) p.2 * ((star w₂ : Lp ℂ 2 μ) : X → ℂ) p.1 := hp1
  have hp2' : ((star w₂ : Lp ℂ 2 μ) : X → ℂ) p.1 = star ((w₂ : X → ℂ) p.1) := hp2
  have hp3' : ((star w₁ : Lp ℂ 2 μ) : X → ℂ) p.2 = star ((w₁ : X → ℂ) p.2) := hp3
  have hp4' : ((star S : Lp ℂ 2 (μ.prod μ)) : X × X → ℂ) (e p) =
      star ((S : X × X → ℂ) (e p)) := hp4
  have hp5' : (S : X × X → ℂ) (e p) = (K : X × X → ℂ) p := hp5
  change ⟪((Lp.prodMul w₁ (star w₂) : Lp ℂ 2 (μ.prod μ)) : X × X → ℂ) (e p),
      ((star S : Lp ℂ 2 (μ.prod μ)) : X × X → ℂ) (e p)⟫_ℂ =
    ⟪(K : X × X → ℂ) p, ((Lp.prodMul w₂ (star w₁) : Lp ℂ 2 (μ.prod μ)) : X × X → ℂ) p⟫_ℂ
  rw [hp1', hp2', hp4', hp5', hp6, hp3']
  simp only [RCLike.inner_apply, map_mul, RCLike.star_def, Complex.conj_conj]; ring

private lemma isSymmetric_hsKernelOp_swapSymmProd {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (K : Lp ℂ 2 (μ.prod μ)) :
    (hsKernelOp (swapSymmProd K)).IsSymmetric := fun u v ↦ by
  change ⟪hsKernelOp (swapSymmProd K) u, v⟫_ℂ = ⟪u, hsKernelOp (swapSymmProd K) v⟫_ℂ
  rw [inner_hsKernelOp_right, inner_hsKernelOp_left]
  dsimp only [swapSymmProd]
  rw [inner_add_right, inner_add_left, inner_prodMul_star_swap K u v, ← inner_conj_symm (star _),
    inner_prodMul_star_swap K v u, inner_conj_symm (Lp.prodMul u (star v)), add_comm]

private lemma measurePreserving_diag_vadd {G X : Type*} [AddGroup G] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [AddAction G X] [MeasurableConstVAdd G X]
    [VAddInvariantMeasure G X μ] (g : G) :
    MeasurePreserving (g +ᵥ · : X × X → X × X) (μ.prod μ) (μ.prod μ) := by
  have heq : (g +ᵥ · : X × X → X × X) = Prod.map (g +ᵥ ·) (g +ᵥ ·) := by ext ⟨x, y⟩ <;> rfl
  rw [heq]; exact (measurePreserving_vadd g μ).prod (measurePreserving_vadd g μ)

private lemma comp_diag_vadd {G X : Type*} [AddGroup G] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [AddAction G X] [MeasurableConstVAdd G X]
    [VAddInvariantMeasure G X μ] (g₁ g₂ : G) (K : Lp ℂ 2 (μ.prod μ)) :
    Lp.compMeasurePreserving (g₁ +ᵥ ·) (measurePreserving_diag_vadd μ g₁)
      (Lp.compMeasurePreserving (g₂ +ᵥ ·) (measurePreserving_diag_vadd μ g₂) K) =
      Lp.compMeasurePreserving ((g₂ + g₁) +ᵥ ·) (measurePreserving_diag_vadd μ (g₂ + g₁)) K := by
  apply Lp.ext
  have mp1 := measurePreserving_diag_vadd μ g₁; have mp2 := measurePreserving_diag_vadd μ g₂
  let K2 := Lp.compMeasurePreserving (g₂ +ᵥ ·) mp2 K
  filter_upwards [Lp.coeFn_compMeasurePreserving K2 mp1,
    mp1.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving K mp2),
    Lp.coeFn_compMeasurePreserving K (measurePreserving_diag_vadd μ (g₂ + g₁))] with p h1 h2 h3
  dsimp only [Function.comp_apply] at h1 h2 h3; rw [h1, h2, h3, ← add_vadd]

private lemma comp_diag_zero {G X : Type*} [AddGroup G] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [AddAction G X] [MeasurableConstVAdd G X]
    [VAddInvariantMeasure G X μ] (K : Lp ℂ 2 (μ.prod μ)) :
    Lp.compMeasurePreserving ((0 : G) +ᵥ ·) (measurePreserving_diag_vadd μ 0) K = K := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving K (measurePreserving_diag_vadd μ (0 : G))]
    with p hp
  rw [hp, Function.comp_apply, zero_vadd]

private noncomputable def diagProdUnitary (G X : Type*) [AddCommGroup G] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [AddAction G X] [MeasurableConstVAdd G X]
    [VAddInvariantMeasure G X μ] :
    Multiplicative G →* (Lp ℂ 2 (μ.prod μ) ≃ₗᵢ[ℂ] Lp ℂ 2 (μ.prod μ)) where
  toFun u :=
    let g := Multiplicative.toAdd u
    LinearIsometryEquiv.ofLinearIsometry
      (Lp.compMeasurePreservingₗᵢ ℂ (g +ᵥ ·) (measurePreserving_diag_vadd μ g))
      (Lp.compMeasurePreservingₗᵢ ℂ ((-g) +ᵥ ·) (measurePreserving_diag_vadd μ (-g))).toLinearMap
      (LinearMap.ext fun K ↦ by
        change Lp.compMeasurePreserving (g +ᵥ ·) _ (Lp.compMeasurePreserving ((-g) +ᵥ ·) _ K) = K
        rw [comp_diag_vadd, neg_add_cancel, comp_diag_zero])
      (LinearMap.ext fun K ↦ by
        change Lp.compMeasurePreserving ((-g) +ᵥ ·) _ (Lp.compMeasurePreserving (g +ᵥ ·) _ K) = K
        rw [comp_diag_vadd, add_neg_cancel, comp_diag_zero])
  map_one' := LinearIsometryEquiv.ext (comp_diag_zero μ)
  map_mul' u₁ u₂ := LinearIsometryEquiv.ext fun K ↦ by
    let g₁ := Multiplicative.toAdd u₁; let g₂ := Multiplicative.toAdd u₂
    change Lp.compMeasurePreserving ((g₁ + g₂) +ᵥ ·) _ K =
      Lp.compMeasurePreserving (g₁ +ᵥ ·) _ (Lp.compMeasurePreserving (g₂ +ᵥ ·) _ K)
    rw [comp_diag_vadd, add_comm g₂ g₁]

private lemma diagProdUnitary_apply_coeFn {G X : Type*} [AddCommGroup G] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [AddAction G X] [MeasurableConstVAdd G X]
    [VAddInvariantMeasure G X μ] (g : G) (K : Lp ℂ 2 (μ.prod μ)) :
    (diagProdUnitary G X μ (Multiplicative.ofAdd g) K : X × X → ℂ) =ᵐ[μ.prod μ]
      fun p ↦ (K : X × X → ℂ) (g +ᵥ p.1, g +ᵥ p.2) :=
  Lp.coeFn_compMeasurePreserving K (measurePreserving_diag_vadd μ g)

private lemma diagProdUnitary_prodMul {G X : Type*} [AddCommGroup G] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [AddAction G X] [MeasurableConstVAdd G X]
    [VAddInvariantMeasure G X μ] (g : G) (u v : Lp ℂ 2 μ) :
    diagProdUnitary G X μ (Multiplicative.ofAdd g) (Lp.prodMul u v) =
      Lp.prodMul (koopmanUnitary G X μ (Multiplicative.ofAdd g) u)
        (koopmanUnitary G X μ (Multiplicative.ofAdd g) v) := by
  apply Lp.ext
  have mp := measurePreserving_diag_vadd μ g
  filter_upwards [diagProdUnitary_apply_coeFn μ g (Lp.prodMul u v),
    mp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_prodMul u v),
    Lp.coeFn_prodMul (koopmanUnitary G X μ (Multiplicative.ofAdd g) u)
      (koopmanUnitary G X μ (Multiplicative.ofAdd g) v),
    TauCeti.ae_of_ae_fst (ν := μ) (koopmanUnitary_apply_coeFn μ g u),
    TauCeti.ae_of_ae_snd (μ := μ) (koopmanUnitary_apply_coeFn μ g v)] with p h1 h2 h3 h4 h5
  have h2' : (Lp.prodMul u v : X × X → ℂ) (g +ᵥ p.1, g +ᵥ p.2) =
      (u : X → ℂ) (g +ᵥ p.1) * (v : X → ℂ) (g +ᵥ p.2) := h2
  rw [h1, h2', h3, h4, h5]

private lemma diagProdUnitary_swapSymmProd_mem {G X : Type*} [AddCommGroup G] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [AddAction G X] [MeasurableConstVAdd G X]
    [VAddInvariantMeasure G X μ] {K : Lp ℂ 2 (μ.prod μ)}
    (hK : K ∈ unitaryInvariantSubspace (diagProdUnitary G X μ)) :
    swapSymmProd K ∈ unitaryInvariantSubspace (diagProdUnitary G X μ) := by
  rw [mem_unitaryInvariantSubspace_iff] at hK ⊢
  intro g; dsimp only [swapSymmProd]; rw [map_add, hK g]; congr 1
  let e : (X × X) ≃ᵐ (X × X) := MeasurableEquiv.prodComm
  have mpS : MeasurePreserving e (μ.prod μ) (μ.prod μ) := Measure.measurePreserving_swap
  let S := Lp.compMeasurePreserving MeasurableEquiv.prodComm Measure.measurePreserving_swap K
  have mp := measurePreserving_diag_vadd μ g
  have hS_ae : (fun p : X × X ↦ (S : X × X → ℂ) (g +ᵥ p.1, g +ᵥ p.2)) =ᵐ[μ.prod μ] S := by
    have hKg := hK g
    filter_upwards [mp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving K mpS),
      Lp.coeFn_compMeasurePreserving K mpS,
      mpS.quasiMeasurePreserving.ae_eq_comp (hKg ▸ diagProdUnitary_apply_coeFn μ g K)]
      with p h1 h2 h3
    have h1' : (S : X × X → ℂ) (g +ᵥ p.1, g +ᵥ p.2) =
        (K : X × X → ℂ) (g +ᵥ p.2, g +ᵥ p.1) := h1
    have h3' : (K : X × X → ℂ) (p.2, p.1) = (K : X × X → ℂ) (g +ᵥ p.2, g +ᵥ p.1) := h3
    change (S : X × X → ℂ) (g +ᵥ p.1, g +ᵥ p.2) = (S : X × X → ℂ) p
    rw [h1', ← h3', h2]; rfl
  apply Lp.ext
  filter_upwards [diagProdUnitary_apply_coeFn μ g (star S),
    mp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_star S), Lp.coeFn_star S, hS_ae]
    with p h1 h2 h3 h4
  have h1' : (diagProdUnitary G X μ (Multiplicative.ofAdd g) (star S) : X × X → ℂ) p =
      ((star S : Lp ℂ 2 (μ.prod μ)) : X × X → ℂ) (g +ᵥ p.1, g +ᵥ p.2) := h1
  have h2' : ((star S : Lp ℂ 2 (μ.prod μ)) : X × X → ℂ) (g +ᵥ p.1, g +ᵥ p.2) =
      star ((S : X × X → ℂ) (g +ᵥ p.1, g +ᵥ p.2)) := h2
  have h3' : ((star S : Lp ℂ 2 (μ.prod μ)) : X × X → ℂ) p = star ((S : X × X → ℂ) p) := h3
  have h4' : (S : X × X → ℂ) (g +ᵥ p.1, g +ᵥ p.2) = (S : X × X → ℂ) p := h4
  exact h1'.trans (h2'.trans ((congrArg star h4').trans h3'.symm))

private lemma hsKernelOp_comm_koopman {G X : Type*} [AddCommGroup G] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [AddAction G X] [MeasurableConstVAdd G X]
    [VAddInvariantMeasure G X μ] {K : Lp ℂ 2 (μ.prod μ)}
    (hK : K ∈ unitaryInvariantSubspace (diagProdUnitary G X μ)) (g : G) (u : Lp ℂ 2 μ) :
    hsKernelOp K (koopmanUnitary G X μ (Multiplicative.ofAdd g) u) =
      koopmanUnitary G X μ (Multiplicative.ofAdd g) (hsKernelOp K u) := by
  refine ext_inner_right ℂ fun v ↦ ?_
  rw [inner_hsKernelOp_right]
  have hiso := (koopmanUnitary G X μ (Multiplicative.ofAdd (-g))).inner_map_map
    (koopmanUnitary G X μ (Multiplicative.ofAdd g) (hsKernelOp K u)) v
  rw [koopmanUnitary_neg_cancel] at hiso
  rw [← hiso, inner_hsKernelOp_right, ← koopmanUnitary_star]
  have hprod := (diagProdUnitary G X μ (Multiplicative.ofAdd (-g))).inner_map_map
    (Lp.prodMul (koopmanUnitary G X μ (Multiplicative.ofAdd g) u) (star v)) K
  rw [(mem_unitaryInvariantSubspace_iff.mp hK) (-g), diagProdUnitary_prodMul,
    koopmanUnitary_neg_cancel] at hprod
  exact hprod.symm

private lemma hsKernelOp_mem_weakMixing {G X : Type*} [AddCommGroup G] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [AddAction G X] [MeasurableConstVAdd G X]
    [VAddInvariantMeasure G X μ] {K : Lp ℂ 2 (μ.prod μ)}
    (hK : K ∈ unitaryInvariantSubspace (diagProdUnitary G X μ))
    (hKs : (hsKernelOp K).IsSymmetric) {u : Lp ℂ 2 μ} (hu : u ∈ weakMixingSubspace G X μ) :
    hsKernelOp K u ∈ weakMixingSubspace G X μ := by
  rw [mem_weakMixingSubspace_iff, Submodule.mem_orthogonal] at hu ⊢
  intro φ hφ
  have hKφ_ap : hsKernelOp K φ ∈ almostPeriodicSubspace G X μ :=
    almostPeriodicSubspace_le_of_eigenfunction (hsKernelOp K)
      (fun {χ _} hz ↦ mem_almostPeriodicSubspace_of_isActionEigenfunction (χ := χ)
        (isActionEigenfunction_iff.mpr fun g ↦ by
          rw [← hsKernelOp_comm_koopman hK g _, isActionEigenfunction_iff.mp hz g, map_smul])) hφ
  have hsym : ⟪hsKernelOp K φ, u⟫_ℂ = ⟪φ, hsKernelOp K u⟫_ℂ := hKs φ u
  rw [← hsym, hu _ hKφ_ap]

private lemma compact_symm_vanishing_on_closed_subspace {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] {T : ℋ →L[ℂ] ℋ} (hT_comp : IsCompactOperator T)
    (hT_symm : T.IsSymmetric) (W : Submodule ℂ ℋ) (hW_closed : IsClosed (W : Set ℋ))
    (hW_inv : ∀ u ∈ W, T u ∈ W)
    (hno : ∀ c : ℂ, c ≠ 0 →
      (W ⊓ Module.End.eigenspace T.toLinearMap c : Submodule ℂ ℋ) = ⊥)
    {f : ℋ} (hf : f ∈ W) : T f = 0 := by
  have _ : CompleteSpace W := hW_closed.completeSpace_coe
  let S : W →L[ℂ] W := T.restrict hW_inv
  have hS_zero : S = 0 := by
    rw [← ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero
      (hT_comp.restrict' hW_inv) (hT_symm.restrict_invariant hW_inv)]
    intro c hc; by_contra hc0
    obtain ⟨w, hw, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
    have hwT : w.1 ∈ W ⊓ Module.End.eigenspace T.toLinearMap c :=
      ⟨w.2, Module.End.mem_eigenspace_iff.mpr
        (congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hw))⟩
    exact hw_ne (Subtype.ext ((Submodule.mem_bot ℂ).mp (hno c hc0 ▸ hwT)))
  exact congrArg Subtype.val (DFunLike.congr_fun hS_zero ⟨f, hf⟩)

private lemma hsKernelOp_eq_zero_on_weakMixing {G X : Type*} [AddCommGroup G] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [AddAction G X] [MeasurableConstVAdd G X]
    [VAddInvariantMeasure G X μ] {K : Lp ℂ 2 (μ.prod μ)}
    (hK : K ∈ unitaryInvariantSubspace (diagProdUnitary G X μ))
    (hKs : (hsKernelOp K).IsSymmetric) {f : Lp ℂ 2 μ} (hf : f ∈ weakMixingSubspace G X μ) :
    hsKernelOp K f = 0 := by
  refine compact_symm_vanishing_on_closed_subspace (isCompactOperator_hsKernelOp K) hKs
    (weakMixingSubspace G X μ) (isClosed_weakMixingSubspace μ)
    (fun _ hu ↦ hsKernelOp_mem_weakMixing hK hKs hu) (fun c hc0 ↦ ?_) hf
  let Ec : Submodule ℂ (Lp ℂ 2 μ) :=
    weakMixingSubspace G X μ ⊓ Module.End.eigenspace (hsKernelOp K).toLinearMap c
  have _ : FiniteDimensional ℂ (Module.End.eigenspace (hsKernelOp K).toLinearMap c) :=
    ContinuousLinearMap.finite_dimensional_eigenspace (isCompactOperator_hsKernelOp K) c hc0
  have _ : FiniteDimensional ℂ Ec := FiniteDimensional.of_injective
    (Submodule.inclusion inf_le_right) (Submodule.inclusion_injective inf_le_right)
  have hEc_inv : ∀ (g : G) (v : Lp ℂ 2 μ), v ∈ Ec →
      koopmanUnitary G X μ (Multiplicative.ofAdd g) v ∈ Ec := fun g v ⟨hv_wm, hv_eig⟩ ↦
    ⟨koopmanUnitary_mem_weakMixingSubspace g hv_wm, Module.End.mem_eigenspace_iff.mpr <| by
      have hv_eq : hsKernelOp K v = c • v := Module.End.mem_eigenspace_iff.mp hv_eig
      change hsKernelOp K (koopmanUnitary G X μ (Multiplicative.ofAdd g) v) = _
      rw [hsKernelOp_comm_koopman hK g v, hv_eq, map_smul]⟩
  exact eq_bot_iff.mpr fun v hv ↦ inner_self_eq_zero.mp ((mem_weakMixingSubspace_iff.mp hv.1) v
    (mem_almostPeriodicSubspace_of_finiteDimensional_invariant Ec hEc_inv hv))

/-- **Weak-mixing inner-product correlation decay in density** (Lemma 3.5(i), inner-product form):
for `f ∈ weakMixingSubspace G X μ` and `h : Lp ℂ 2 μ`, `g ↦ ⟪f, T_g h⟫_ℂ` tends to `0` in
density. -/
theorem tendstoInDensity_inner_koopman_of_mem_weakMixing {G X : Type*} [AddCommGroup G]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [AddAction G X]
    [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ]
    {f : Lp ℂ 2 μ} (hf : f ∈ weakMixingSubspace G X μ) (h : Lp ℂ 2 μ) :
    TendstoInDensity (fun g : G ↦ ⟪f, koopmanUnitary G X μ (Multiplicative.ofAdd g) h⟫_ℂ) := by
  rw [tendstoInDensity_iff]; intro F hF
  let H₀ := Lp.prodMul h (star h)
  let K₀ := unitaryInvariantProjection (diagProdUnitary G X μ) H₀
  have hKs_f0 := hsKernelOp_eq_zero_on_weakMixing
    (diagProdUnitary_swapSymmProd_mem (unitaryInvariantProjection_mem _ H₀))
    (isSymmetric_hsKernelOp_swapSymmProd K₀) hf
  have hinner_Ks : ⟪Lp.prodMul f (star f), swapSymmProd K₀⟫_ℂ = 0 := by
    have h0 : ⟪hsKernelOp (swapSymmProd K₀) f, f⟫_ℂ = 0 := by rw [hKs_f0, inner_zero_left]
    rwa [inner_hsKernelOp_right] at h0
  have hre_K₀ : (⟪Lp.prodMul f (star f), K₀⟫_ℂ).re = 0 := by
    dsimp only [swapSymmProd] at hinner_Ks
    rw [inner_add_right, inner_prodMul_star_swap K₀ f f,
      ← inner_conj_symm K₀ (Lp.prodMul f (star f))] at hinner_Ks
    have hre0 := congrArg Complex.re hinner_Ks
    simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at hre0
    linarith
  have hmet := tendsto_folnerAverage_unitaryInvariantProjection (diagProdUnitary G X μ) hF H₀
  have hlim_re : Tendsto (fun n ↦ (((F n).card : ℝ)⁻¹) * ∑ g ∈ F n,
      ‖⟪f, koopmanUnitary G X μ (Multiplicative.ofAdd g) h⟫_ℂ‖ ^ 2) atTop (𝓝 0) := by
    have hre := (Complex.continuous_re.tendsto _).comp
      (((innerSL ℂ (Lp.prodMul f (star f))).continuous.tendsto K₀).comp hmet)
    simp only [Function.comp_def, innerSL_apply_apply, hre_K₀] at hre
    refine hre.congr fun n ↦ ?_
    rw [inner_smul_right, inner_sum]
    have hterm (g : G) :
        ⟪Lp.prodMul f (star f), diagProdUnitary G X μ (Multiplicative.ofAdd g) H₀⟫_ℂ =
          ((‖⟪f, koopmanUnitary G X μ (Multiplicative.ofAdd g) h⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [H₀]; rw [diagProdUnitary_prodMul, Lp.inner_prodMul, koopmanUnitary_star,
        inner_star_star_lp, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hterm]
    have hcast : (((F n).card : ℂ)⁻¹) * ∑ g ∈ F n,
        ((‖⟪f, koopmanUnitary G X μ (Multiplicative.ofAdd g) h⟫_ℂ‖ ^ 2 : ℝ) : ℂ) =
        ((((F n).card : ℝ)⁻¹ * ∑ g ∈ F n,
          ‖⟪f, koopmanUnitary G X μ (Multiplicative.ofAdd g) h⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hlim_re
  simp only [Function.comp_def, Real.sqrt_zero] at hsqrt
  refine squeeze_zero (fun n ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (fun n ↦ ?_) hsqrt
  have hpos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hF.card_pos n)
  rw [Real.le_sqrt
    (mul_nonneg (inv_nonneg.mpr hpos.le) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    (mul_nonneg (inv_nonneg.mpr hpos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)), mul_pow]
  calc (((F n).card : ℝ)⁻¹) ^ 2 *
        (∑ g ∈ F n, ‖⟪f, koopmanUnitary G X μ (Multiplicative.ofAdd g) h⟫_ℂ‖) ^ 2
      ≤ (((F n).card : ℝ)⁻¹) ^ 2 * (((F n).card : ℝ) *
          ∑ g ∈ F n, ‖⟪f, koopmanUnitary G X μ (Multiplicative.ofAdd g) h⟫_ℂ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq (sq_nonneg _)
    _ = (((F n).card : ℝ)⁻¹) *
          ∑ g ∈ F n, ‖⟪f, koopmanUnitary G X μ (Multiplicative.ofAdd g) h⟫_ℂ‖ ^ 2 := by
        field_simp [hpos.ne']

/-- **Weak-mixing integral correlation decay in density** (Lemma 3.5(i)): for any
probability-preserving `G`-system `(X, μ)`, `f ∈ weakMixingSubspace G X μ`, and `h : Lp ℂ 2 μ`,
the correlation sequence `g ↦ ∫ x, f x * (T_g h) x ∂μ` tends to `0` in density. -/
theorem tendstoInDensity_integral_mul_koopman_of_mem_weakMixing {G X : Type*} [AddCommGroup G]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [AddAction G X]
    [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ]
    {f : Lp ℂ 2 μ} (hf : f ∈ weakMixingSubspace G X μ) (h : Lp ℂ 2 μ) :
    TendstoInDensity (fun g : G ↦
      ∫ x, (f : X → ℂ) x * (koopmanUnitary G X μ (Multiplicative.ofAdd g) h : X → ℂ) x ∂μ) := by
  refine (tendstoInDensity_inner_koopman_of_mem_weakMixing μ
    (star_mem_weakMixingSubspace hf) h).mono fun g ↦ ?_
  have heq : ∫ x, (f : X → ℂ) x * (koopmanUnitary G X μ (Multiplicative.ofAdd g) h : X → ℂ) x ∂μ =
      ⟪star f, koopmanUnitary G X μ (Multiplicative.ofAdd g) h⟫_ℂ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_star f] with x hx
    rw [hx, Pi.star_apply, RCLike.inner_apply, RCLike.star_def, Complex.conj_conj, mul_comm]
  rw [heq]

/-- **Invariant-projection weak-mixing correlation decay in density**: when `(X, μ)` has finitely
many ergodic components, `f ∈ 𝒲ℳ`, `h : Lp ℂ 2 μ`, and every pointwise product `f * T_g h` lies in
`L²(μ)` (see `WeakMixingCounterexamples.exists_mem_weakMixing_not_memLp_two_mul` for a
counterexample without this integrability hypothesis), `g ↦ ‖P_ℐ(f * T_g h)‖` tends to `0` in
density. -/
theorem tendstoInDensity_norm_actionInvariantProjection_mul {G X : Type*} [AddCommGroup G]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [AddAction G X]
    [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ]
    (hfin : HasFinitelyManyErgodicComponents G X μ)
    {f : Lp ℂ 2 μ} (hf : f ∈ weakMixingSubspace G X μ) (h : Lp ℂ 2 μ)
    (hf_mul : ∀ g : G, MemLp (fun x ↦
      (f : X → ℂ) x * (koopmanUnitary G X μ (Multiplicative.ofAdd g) h : X → ℂ) x) 2 μ) :
    TendstoInDensity (fun g : G ↦
      ((‖actionInvariantProjection G X μ ((hf_mul g).toLp _)‖ : ℝ) : ℂ)) := by
  obtain ⟨k, _, X_part, hmeas, hinv, _, _, _, hproj⟩ :=
    exists_invariant_partition_projection_eq μ hfin
  have hind_top (i : Fin k) : MemLp ((indicatorLpTwo μ (X_part i) (hmeas i) : X → ℂ)) ⊤ μ :=
    (memLp_indicator_const ⊤ (hmeas i).nullMeasurableSet (1 : ℂ)
      (Or.inr (measure_ne_top μ _))).ae_eq (indicatorLpTwo_coeFn μ (X_part i) (hmeas i)).symm
  have hind_ap (i : Fin k) :
      indicatorLpTwo μ (X_part i) (hmeas i) ∈ almostPeriodicSubspace G X μ := by
    refine actionInvariantSubspace_le_almostPeriodicSubspace μ
      (mem_actionInvariantSubspace_iff.mpr fun g ↦ Lp.ext ?_)
    have hae_set : (g +ᵥ ·) ⁻¹' X_part i =ᵐ[μ] X_part i := by
      have hpre : (-g) +ᵥ X_part i = (g +ᵥ ·) ⁻¹' X_part i := by
        ext x; simp only [Set.mem_vadd_set, Set.mem_preimage]
        exact ⟨fun ⟨y, hy, hxy⟩ ↦ by subst hxy; simpa [vadd_vadd] using hy,
          fun hx ↦ ⟨g +ᵥ x, hx, by simp [vadd_vadd]⟩⟩
      have h0 := hinv i (-g); rw [hpre, symmDiff_comm] at h0
      exact measure_symmDiff_eq_zero_iff.mp h0
    filter_upwards [koopmanUnitary_apply_coeFn μ g (indicatorLpTwo μ (X_part i) (hmeas i)),
      (measurePreserving_vadd g μ).quasiMeasurePreserving.ae_eq_comp
        (indicatorLpTwo_coeFn μ (X_part i) (hmeas i)),
      indicatorLpTwo_coeFn μ (X_part i) (hmeas i), hae_set] with x h1 h2 h3 h4
    dsimp only [Function.comp_apply] at h2; rw [h1, h2, h3]
    have hmem_iff : g +ᵥ x ∈ X_part i ↔ x ∈ X_part i := h4
    by_cases hx : x ∈ X_part i <;> simp [hx, hmem_iff.mpr, mt hmem_iff.mp]
  have hterm (i : Fin k) : TendstoInDensity (fun g : G ↦
      ((‖(((μ.real (X_part i) : ℂ))⁻¹ *
        ∫ x in X_part i, ((hf_mul g).toLp _ : X → ℂ) x ∂μ) •
        indicatorLpTwo μ (X_part i) (hmeas i)‖ : ℝ) : ℂ)) := by
    let e_i := indicatorLpTwo μ (X_part i) (hmeas i)
    have hef_mem := memLp_two_mul_top (hind_top i) (Lp.memLp f)
    have hef_wm := mul_mem_weakMixingSubspace_of_mem_almostPeriodicSubspace
      (hind_top i) (hind_ap i) hf hef_mem
    refine ((tendstoInDensity_integral_mul_koopman_of_mem_weakMixing μ hef_wm h).smul
      (((μ.real (X_part i) : ℂ))⁻¹ * (‖e_i‖ : ℂ))).mono fun g ↦ ?_
    have hint_eq : ∫ x in X_part i, ((hf_mul g).toLp _ : X → ℂ) x ∂μ =
        ∫ x, (hef_mem.toLp _ : X → ℂ) x *
          (koopmanUnitary G X μ (Multiplicative.ofAdd g) h : X → ℂ) x ∂μ := by
      rw [← integral_indicator (hmeas i)]; refine integral_congr_ae ?_
      filter_upwards [(hf_mul g).coeFn_toLp, hef_mem.coeFn_toLp,
        indicatorLpTwo_coeFn μ (X_part i) (hmeas i)] with x h1 h2 h3
      have h3' : (e_i : X → ℂ) x = (X_part i).indicator 1 x := h3
      by_cases hx : x ∈ X_part i
      · rw [Set.indicator_of_mem hx, h1, h2, h3', Set.indicator_of_mem hx, Pi.one_apply, one_mul]
      · rw [Set.indicator_of_notMem hx, h2, h3', Set.indicator_of_notMem hx, zero_mul, zero_mul]
    dsimp only [Pi.smul_apply, smul_eq_mul]
    rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), norm_smul, norm_mul, norm_mul,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), hint_eq]
    exact le_of_eq (by ring)
  refine (TendstoInDensity.finset_sum (s := Finset.univ) fun i _ ↦ hterm i).mono fun g ↦ ?_
  rw [Finset.sum_apply, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    hproj ((hf_mul g).toLp _)]
  have hcast : ∑ i : Fin k, ((‖(((μ.real (X_part i) : ℂ))⁻¹ *
        ∫ x in X_part i, ((hf_mul g).toLp _ : X → ℂ) x ∂μ) •
        indicatorLpTwo μ (X_part i) (hmeas i)‖ : ℝ) : ℂ) =
      ((∑ i : Fin k, ‖(((μ.real (X_part i) : ℂ))⁻¹ *
        ∫ x in X_part i, ((hf_mul g).toLp _ : X → ℂ) x ∂μ) •
        indicatorLpTwo μ (X_part i) (hmeas i)‖ : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
  exact norm_sum_le _ _

/-- Bounded-factor invariant-projection weak-mixing correlation decay in density: when
`f ∈ 𝒲ℳ ∩ L^∞(μ)` and `h : Lp ℂ 2 μ`, `g ↦ ‖P_ℐ(f * T_g h)‖` tends to `0` in density. -/
theorem tendstoInDensity_norm_actionInvariantProjection_mul_of_memLp_top_left {G X : Type*}
    [AddCommGroup G] [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [AddAction G X]
    [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ]
    (hfin : HasFinitelyManyErgodicComponents G X μ)
    {f : Lp ℂ 2 μ} (hf : f ∈ weakMixingSubspace G X μ) (hf_top : MemLp (f : X → ℂ) ⊤ μ)
    (h : Lp ℂ 2 μ) :
    TendstoInDensity (fun g : G ↦
      ((‖actionInvariantProjection G X μ
        ((hf_top.mul (Lp.memLp (koopmanUnitary G X μ (Multiplicative.ofAdd g) h))).toLp _)‖ : ℝ) :
          ℂ)) :=
  tendstoInDensity_norm_actionInvariantProjection_mul μ hfin hf h
    (fun g ↦ hf_top.mul (Lp.memLp (koopmanUnitary G X μ (Multiplicative.ofAdd g) h)))

end WeakMixingCorrelations

/-! ### 2. Hilbert-Space van der Corput Lemma (Lemma 3.6) -/

section VanDerCorput

private lemma tendsto_folnerAverage_inner_shift {G ℋ : Type*} [AddCommGroup G]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] {x : G → ℋ} {B : ℝ}
    (hx : ∀ g : G, ‖x g‖ ≤ B) {F : ℕ → Finset G} (hF : IsFolnerSeq F) {c : G → ℂ}
    (hc : ∀ h : G, Tendsto (fun n ↦ (((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, ⟪x (g + h), x g⟫_ℂ)
      atTop (𝓝 (c h))) (a b : G) :
    Tendsto (fun n ↦ (((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, ⟪x (g + a), x (g + b)⟫_ℂ)
      atTop (𝓝 (c (a - b))) := by
  classical
  let f : G → ℂ := fun g ↦ ⟪x (g + (a - b)), x g⟫_ℂ
  have hf_bound (g : G) : ‖f g‖ ≤ |B| * |B| :=
    (norm_inner_le_norm _ _).trans (mul_le_mul ((hx _).trans (le_abs_self B))
      ((hx _).trans (le_abs_self B)) (norm_nonneg _) (abs_nonneg B))
  have hdiff : Tendsto (fun n ↦ (((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, (f (g + b) - f g))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using ((isFolnerSeq_iff_finset_symmDiff.mp hF).2 b).mul_const (|B| * |B|))
    simpa [smul_eq_mul] using norm_folnerAverage_shift_sub_le hF hf_bound b n
  have hsum := (hc (a - b)).add hdiff
  rw [add_zero] at hsum
  refine hsum.congr fun n ↦ ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hg : (g + b) + (a - b) = g + a := by abel
  simp [f, hg]

private lemma tendsto_finset_sum_lim {ι : Type*} (M : Type*) [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset ι) {f : ι → ℕ → M} {a : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert x s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf x (Finset.mem_insert_self x s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Hilbert-space van der Corput lemma** (Lemma 3.6): if `(x g)_{g ∈ G}` is a bounded family in a
complex Hilbert space `ℋ`, `F` is a Følner sequence in `G`, the correlation limits
`c h = lim_{n → ∞} |F n|⁻¹ ∑_{g ∈ F n} ⟪x (g + h), x g⟫_ℂ` exist for all `h : G`, and
`lim_{k → ∞} |F k|⁻¹ ∑_{h ∈ F k} c h = 0`, then `lim_{n → ∞} ‖|F n|⁻¹ • ∑_{g ∈ F n} x g‖ = 0`. -/
theorem tendsto_norm_folnerAverage_zero_of_vanDerCorput {G ℋ : Type*} [AddCommGroup G]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {x : G → ℋ} {B : ℝ} (hx : ∀ g : G, ‖x g‖ ≤ B)
    {F : ℕ → Finset G} (hF : IsFolnerSeq F) {c : G → ℂ}
    (hc : ∀ h : G, Tendsto (fun n ↦ (((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, ⟪x (g + h), x g⟫_ℂ)
      atTop (𝓝 (c h)))
    (hc_zero : Tendsto (fun k ↦ (((F k).card : ℂ)⁻¹) * ∑ h ∈ F k, c h) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖(((F n).card : ℂ)⁻¹) • ∑ g ∈ F n, x g‖) atTop (𝓝 0) := by
  classical
  open scoped ComplexOrder in
  have hc_pd : TauCeti.IsPositiveDefiniteSub c := by
    rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
    intro m α v
    let S (g : G) : ℋ := ∑ i : Fin m, conj (α i) • x (g + v i)
    have hinner_S (g : G) : ⟪S g, S g⟫_ℂ =
        ∑ i : Fin m, ∑ j : Fin m, α i * conj (α j) * ⟪x (g + v i), x (g + v j)⟫_ℂ := by
      simp only [S, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        Complex.conj_conj, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have htend : Tendsto (fun n ↦ (((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, ⟪S g, S g⟫_ℂ)
        atTop (𝓝 (∑ i : Fin m, ∑ j : Fin m, α i * conj (α j) * c (v i - v j))) := by
      let s : Finset (Fin m) := Finset.univ
      have h1 : Tendsto (fun n ↦ ∑ i ∈ s, ∑ j ∈ s,
          α i * conj (α j) * ((((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, ⟪x (g + v i), x (g + v j)⟫_ℂ))
          atTop (𝓝 (∑ i ∈ s, ∑ j ∈ s, α i * conj (α j) * c (v i - v j))) :=
        tendsto_finset_sum_lim ℂ s fun i _ ↦
          tendsto_finset_sum_lim ℂ s fun j _ ↦
            (tendsto_folnerAverage_inner_shift hx hF hc (v i) (v j)).const_mul (α i * conj (α j))
      refine h1.congr fun n ↦ ?_
      simp only [hinner_S, Finset.mul_sum]
      trans ∑ i ∈ s, ∑ g ∈ F n, ∑ j ∈ s,
          α i * conj (α j) * ((((F n).card : ℂ)⁻¹) * ⟪x (g + v i), x (g + v j)⟫_ℂ)
      · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      · rw [Finset.sum_comm (s := s) (t := F n)]
        exact Finset.sum_congr rfl fun g _ ↦
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    refine isClosed_Ici.mem_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
    have hcast : (((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, ⟪S g, S g⟫_ℂ =
        ((((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, ‖S g‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
        Complex.ofReal_sum, Complex.ofReal_pow]
      congr 1; refine Finset.sum_congr rfl fun g _ ↦ ?_
      exact Complex.ext (by simp) (by simp)
    rw [hcast]
    exact Complex.zero_le_real.mpr
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  let ξ₀ : hc_pd.gnsSpace := hc_pd.gnsVector 0
  let y (k : ℕ) : hc_pd.gnsSpace :=
    (((F k).card : ℂ)⁻¹) • ∑ h ∈ F k, hc_pd.gnsRepresentation (Multiplicative.ofAdd h) ξ₀
  let p : hc_pd.gnsSpace := unitaryInvariantProjection hc_pd.gnsRepresentation ξ₀
  have hy_tend : Tendsto y atTop (𝓝 p) :=
    tendsto_folnerAverage_unitaryInvariantProjection hc_pd.gnsRepresentation hF ξ₀
  have hp_inner : ⟪p, ξ₀⟫_ℂ = 0 := by
    have h1 : Tendsto (fun k ↦ ⟪y k, ξ₀⟫_ℂ) atTop (𝓝 ⟪p, ξ₀⟫_ℂ) := hy_tend.inner tendsto_const_nhds
    have h2 : Tendsto (fun k ↦ ⟪y k, ξ₀⟫_ℂ) atTop (𝓝 0) := hc_zero.congr fun k ↦ by
      dsimp only [y]
      rw [inner_smul_left, sum_inner, map_inv₀, Complex.conj_natCast]
      congr 1; exact Finset.sum_congr rfl fun h _ ↦ hc_pd.eq_inner_gnsRepresentation h
    exact tendsto_nhds_unique h1 h2
  have hp_zero : p = 0 := by
    have hp_mem : p ∈ unitaryInvariantSubspace hc_pd.gnsRepresentation :=
      unitaryInvariantProjection_mem hc_pd.gnsRepresentation ξ₀
    have horth : ξ₀ - p ∈ (unitaryInvariantSubspace hc_pd.gnsRepresentation)ᗮ := by
      simpa only [p, unitaryInvariantProjection_def] using
        Submodule.sub_starProjection_mem_orthogonal ξ₀
    have h0 : ⟪p, ξ₀ - p⟫_ℂ = 0 := horth p hp_mem
    rw [inner_sub_right, sub_eq_zero, hp_inner] at h0
    exact inner_self_eq_zero.mp h0.symm
  rw [hp_zero] at hy_tend
  have hy_sq : Tendsto (fun k ↦ ‖y k‖ ^ 2) atTop (𝓝 0) := by simpa using (hy_tend.norm.pow 2)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hy_sq ((ε / 2) ^ 2) (sq_pos_of_pos (half_pos hε))
  have hyk_lt : ‖y k‖ ^ 2 < (ε / 2) ^ 2 := by
    have h1 := hk k le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
  have hyk_inner : ((‖y k‖ ^ 2 : ℝ) : ℂ) = (((F k).card : ℂ)⁻¹) * (((F k).card : ℂ)⁻¹) *
      ∑ h₁ ∈ F k, ∑ h₂ ∈ F k, c (h₁ - h₂) := by
    have hself : ((‖y k‖ ^ 2 : ℝ) : ℂ) = ⟪y k, y k⟫_ℂ := Complex.ext (by simp) (by simp)
    rw [hself]; dsimp only [y, ξ₀]
    rw [inner_smul_left, inner_smul_right, sum_inner, map_inv₀, Complex.conj_natCast, ← mul_assoc]
    congr 1; refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun h₂ _ ↦ ?_
    rw [hc_pd.gnsRepresentation_gnsVector, hc_pd.gnsRepresentation_gnsVector, add_zero, add_zero,
      hc_pd.inner_gnsVector]
  let z (g : G) : ℋ := (((F k).card : ℂ)⁻¹) • ∑ h ∈ F k, x (g + h)
  have hdiff_tend : Tendsto (fun n ↦ ‖(((F n).card : ℂ)⁻¹) • ∑ g ∈ F n, x g -
      (((F n).card : ℂ)⁻¹) • ∑ g ∈ F n, z g‖) atTop (𝓝 0) := by
    have hterm_tend (h : G) : Tendsto (fun n ↦
        (((F n).card : ℂ)⁻¹) • ∑ g ∈ F n, (x g - x (g + h))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa using ((isFolnerSeq_iff_finset_symmDiff.mp hF).2 h).mul_const |B|)
      have hneg : (((F n).card : ℂ)⁻¹) • ∑ g ∈ F n, (x g - x (g + h)) =
          -((((F n).card : ℂ)⁻¹) • ∑ g ∈ F n, (x (g + h) - x g)) := by
        rw [← smul_neg, ← Finset.sum_neg_distrib]; congr 1
        exact Finset.sum_congr rfl fun g _ ↦ (neg_sub _ _).symm
      rw [hneg, norm_neg]
      exact norm_folnerAverage_shift_sub_le hF (fun g ↦ (hx g).trans (le_abs_self B)) h n
    have h1 := (tendsto_finset_sum_lim ℋ (F k) fun h _ ↦ hterm_tend h).const_smul
      (((F k).card : ℂ)⁻¹)
    rw [Finset.sum_const_zero, smul_zero] at h1
    refine (tendsto_zero_iff_norm_tendsto_zero.mp h1).congr fun n ↦ ?_
    congr 1
    have hne : ((F k).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hF.card_pos k).ne'
    have hpull : (((F k).card : ℂ)⁻¹) • ∑ h ∈ F k,
        (((F n).card : ℂ)⁻¹) • ∑ g ∈ F n, (x g - x (g + h)) =
        (((F n).card : ℂ)⁻¹) • ∑ h ∈ F k, (((F k).card : ℂ)⁻¹) • ∑ g ∈ F n, (x g - x (g + h)) := by
      rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun h _ ↦ smul_comm _ _ _
    rw [hpull, ← smul_sub]; congr 1
    simp only [z, ← Finset.sum_sub_distrib, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hterm : x g - ∑ h ∈ F k, (((F k).card : ℂ)⁻¹) • x (g + h) =
        ∑ h ∈ F k, (((F k).card : ℂ)⁻¹) • (x g - x (g + h)) := by
      rw [← Finset.smul_sum, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        ← Nat.cast_smul_eq_nsmul ℂ, smul_sub, inv_smul_smul₀ hne]
    exact hterm.symm
  have hz_sq_tend : Tendsto (fun n ↦ (((F n).card : ℝ)⁻¹) * ∑ g ∈ F n, ‖z g‖ ^ 2)
      atTop (𝓝 (‖y k‖ ^ 2)) := by
    have hc_tend : Tendsto (fun n ↦ (((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, ((‖z g‖ ^ 2 : ℝ) : ℂ))
        atTop (𝓝 ((‖y k‖ ^ 2 : ℝ) : ℂ)) := by
      rw [hyk_inner]
      have h2 : Tendsto (fun n ↦ (((F k).card : ℂ)⁻¹) * (((F k).card : ℂ)⁻¹) *
          ∑ h₁ ∈ F k, ∑ h₂ ∈ F k,
            (((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, ⟪x (g + h₁), x (g + h₂)⟫_ℂ)
          atTop (𝓝 ((((F k).card : ℂ)⁻¹) * (((F k).card : ℂ)⁻¹) *
            ∑ h₁ ∈ F k, ∑ h₂ ∈ F k, c (h₁ - h₂))) :=
        (tendsto_finset_sum_lim ℂ (F k) fun h₁ _ ↦
          tendsto_finset_sum_lim ℂ (F k) fun h₂ _ ↦
            tendsto_folnerAverage_inner_shift hx hF hc h₁ h₂).const_mul _
      have hz_self (g : G) : ((‖z g‖ ^ 2 : ℝ) : ℂ) = ⟪z g, z g⟫_ℂ :=
        Complex.ext (by simp) (by simp)
      refine h2.congr fun n ↦ ?_
      simp_rw [hz_self]
      simp only [z, inner_smul_left, inner_smul_right, sum_inner, inner_sum, map_inv₀,
        Complex.conj_natCast, Finset.mul_sum]
      trans ∑ g ∈ F n, ∑ h₁ ∈ F k, ∑ h₂ ∈ F k,
          (((F n).card : ℂ)⁻¹) * ((((F k).card : ℂ)⁻¹) *
            ((((F k).card : ℂ)⁻¹) * ⟪x (g + h₁), x (g + h₂)⟫_ℂ))
      · symm; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h₂ _ ↦ Finset.sum_congr rfl fun g _ ↦ by ring
      · refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_comm
    have heq_re (n : ℕ) :
        ((((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, ((‖z g‖ ^ 2 : ℝ) : ℂ)).re =
          (((F n).card : ℝ)⁻¹) * ∑ g ∈ F n, ‖z g‖ ^ 2 := by
      rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have hre := (Complex.continuous_re.tendsto _).comp hc_tend
    simpa only [Function.comp_def, heq_re, Complex.ofReal_re] using hre
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hdiff_tend (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hz_sq_tend)
    ((ε / 2) ^ 2 - ‖y k‖ ^ 2) (sub_pos.mpr hyk_lt)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hd1 := hN₁ n ((le_max_left N₁ N₂).trans hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd1
  have hd2 := hN₂ n ((le_max_right N₁ N₂).trans hn)
  have hpos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hF.card_pos n)
  have hz_bound : ‖(((F n).card : ℂ)⁻¹) • ∑ g ∈ F n, z g‖ < ε / 2 := by
    have hsq_lt : (((F n).card : ℝ)⁻¹) * ∑ g ∈ F n, ‖z g‖ ^ 2 < (ε / 2) ^ 2 := by
      have := lt_of_abs_lt (by simpa [Real.dist_eq] using hd2)
      linarith
    have hcs : ‖(((F n).card : ℂ)⁻¹) • ∑ g ∈ F n, z g‖ ^ 2 ≤
        (((F n).card : ℝ)⁻¹) * ∑ g ∈ F n, ‖z g‖ ^ 2 := by
      rw [norm_smul, norm_inv, Complex.norm_natCast, mul_pow]
      calc (((F n).card : ℝ)⁻¹) ^ 2 * ‖∑ g ∈ F n, z g‖ ^ 2
          ≤ (((F n).card : ℝ)⁻¹) ^ 2 * (∑ g ∈ F n, ‖z g‖) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2)
              (sq_nonneg _)
        _ ≤ (((F n).card : ℝ)⁻¹) ^ 2 * (((F n).card : ℝ) * ∑ g ∈ F n, ‖z g‖ ^ 2) :=
            mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq (sq_nonneg _)
        _ = (((F n).card : ℝ)⁻¹) * ∑ g ∈ F n, ‖z g‖ ^ 2 := by field_simp [hpos.ne']
    have habs : |‖(((F n).card : ℂ)⁻¹) • ∑ g ∈ F n, z g‖| < |ε / 2| :=
      sq_lt_sq.mp (hcs.trans_lt hsq_lt)
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos (half_pos hε)] at habs
  calc ‖(((F n).card : ℂ)⁻¹) • ∑ g ∈ F n, x g‖
      = ‖((((F n).card : ℂ)⁻¹) • ∑ g ∈ F n, x g - (((F n).card : ℂ)⁻¹) • ∑ g ∈ F n, z g) +
          (((F n).card : ℂ)⁻¹) • ∑ g ∈ F n, z g‖ := by rw [sub_add_cancel]
    _ ≤ ‖(((F n).card : ℂ)⁻¹) • ∑ g ∈ F n, x g - (((F n).card : ℂ)⁻¹) • ∑ g ∈ F n, z g‖ +
          ‖(((F n).card : ℂ)⁻¹) • ∑ g ∈ F n, z g‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hd1 hz_bound
    _ = ε := add_halves ε

end VanDerCorput

/-! ### 3. Bilinear Weak-Mixing Correlations and Ergodic Roth Reduction (Lemmas 3.7–3.8) -/

section BilinearCorrelations

/-- **Bilinear correlation vanishing for almost-periodic × weak-mixing**: for any
probability-preserving `G`-system `(X, μ)`, Følner sequence `F`, `a, b : ℤ` with `b • G` of finite
index in `G`, `f₀ ∈ L²(μ) ∩ 𝒜𝒫`, and `f₁ ∈ L^∞(μ) ∩ 𝒲ℳ` (see
`WeakMixingCounterexamples.exists_ap_wm_not_memLp_two_mul` for why `f₁ ∈ L^∞` is sharp), the
Følner averages `|F n|⁻¹ • ∑ g ∈ F n, (f₀ ∘ (a • g +ᵥ ·)) * (f₁ ∘ (b • g +ᵥ ·))` converge to `0`
in `Lp ℂ 2 μ`. -/
theorem tendsto_folnerAverage_ap_mul_wm_zero {G X : Type*} [AddCommGroup G] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [AddAction G X] [MeasurableConstVAdd G X]
    [VAddInvariantMeasure G X μ] {F : ℕ → Finset G} (hF : IsFolnerSeq F)
    (a b : ℤ) (hb : (zsmulAddGroupHom b : G →+ G).range.FiniteIndex)
    {f₀ : X → ℂ} (hf₀ : MemLp f₀ 2 μ) (hf₀_ap : hf₀.toLp f₀ ∈ almostPeriodicSubspace G X μ)
    {f₁ : X → ℂ} (hf₁ : MemLp f₁ ⊤ μ)
    (hf₁_wm : (hf₁.mono_exponent le_top).toLp f₁ ∈ weakMixingSubspace G X μ) :
    Tendsto (fun n ↦ (((F n).card : ℂ)⁻¹) • ∑ g ∈ F n,
        ((hf₀.comp_measurePreserving (measurePreserving_vadd (a • g) μ)).mul
          (hf₁.comp_measurePreserving (measurePreserving_vadd (b • g) μ))).toLp
          (fun x ↦ f₀ ((a • g) +ᵥ x) * f₁ ((b • g) +ᵥ x)))
      atTop (𝓝 (0 : Lp ℂ 2 μ)) := by
  let u₁ : Lp ℂ 2 μ := (hf₁.mono_exponent le_top).toLp f₁
  have hu₁_ae (g : G) :
      ((koopmanUnitary G X μ (Multiplicative.ofAdd (b • g)) u₁ : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ]
        fun x ↦ f₁ ((b • g) +ᵥ x) :=
    (koopmanUnitary_apply_coeFn μ (b • g) u₁).trans
      ((measurePreserving_vadd (b • g) μ).quasiMeasurePreserving.ae_eq_comp
        (hf₁.mono_exponent le_top).coeFn_toLp)
  have hu₁_top (g : G) :
      MemLp ((koopmanUnitary G X μ (Multiplicative.ofAdd (b • g)) u₁ : Lp ℂ 2 μ) : X → ℂ) ⊤ μ :=
    (hf₁.comp_measurePreserving (measurePreserving_vadd (b • g) μ)).ae_eq (hu₁_ae g).symm
  let M₁ : ℝ := (eLpNorm f₁ ⊤ μ).toReal
  have hu₁_norm (g : G) :
      (eLpNorm ((koopmanUnitary G X μ (Multiplicative.ofAdd (b • g)) u₁ : Lp ℂ 2 μ) : X → ℂ)
        ⊤ μ).toReal = M₁ := by
    rw [eLpNorm_congr_ae (hu₁_ae g)]
    exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hf₁.aestronglyMeasurable
      (measurePreserving_vadd (b • g) μ))
  let A (n : ℕ) (w : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
    (((F n).card : ℂ)⁻¹) • ∑ g ∈ F n,
      mulLpTop (koopmanUnitary G X μ (Multiplicative.ofAdd (b • g)) u₁) (hu₁_top g)
        (koopmanUnitary G X μ (Multiplicative.ofAdd (a • g)) w)
  have hA_norm (n : ℕ) (w : Lp ℂ 2 μ) : ‖A n w‖ ≤ M₁ * ‖w‖ :=
    norm_folnerAverage_le_bound hF (fun g ↦ by
      have hmul_le := ContinuousLinearMap.le_opNorm
        (mulLpTop (koopmanUnitary G X μ (Multiplicative.ofAdd (b • g)) u₁) (hu₁_top g))
        (koopmanUnitary G X μ (Multiplicative.ofAdd (a • g)) w)
      have hop_le : ‖mulLpTop (koopmanUnitary G X μ (Multiplicative.ofAdd (b • g)) u₁)
          (hu₁_top g)‖ ≤ M₁ := by
        rw [← hu₁_norm g]
        exact norm_mulLpTop_le _ (hu₁_top g)
      rw [(koopmanUnitary G X μ (Multiplicative.ofAdd (a • g))).norm_map] at hmul_le
      exact hmul_le.trans (mul_le_mul_of_nonneg_right hop_le (norm_nonneg w))) n
  have hA_add (n : ℕ) (w₁ w₂ : Lp ℂ 2 μ) : A n (w₁ + w₂) = A n w₁ + A n w₂ := by
    simp only [A, map_add, Finset.sum_add_distrib, smul_add]
  have hA_smul (n : ℕ) (c : ℂ) (w : Lp ℂ 2 μ) : A n (c • w) = c • A n w := by
    simp only [A, map_smul, ← Finset.smul_sum]; rw [smul_comm]
  have heig_zero : ∀ (w : Lp ℂ 2 μ) (hw_top : MemLp (w : X → ℂ) ⊤ μ)
      {χ : Multiplicative G →* Circle}, IsActionEigenfunction G X μ χ w →
      Tendsto (fun n ↦ A n w) atTop (𝓝 0) := fun w hw_top {χ} hw_eig ↦ by
    let ψ : Multiplicative G →* Circle :=
      { toFun := fun u ↦ χ (Multiplicative.ofAdd (a • Multiplicative.toAdd u))
        map_one' := by simp
        map_mul' := fun u₁ u₂ ↦ by simp [toAdd_mul, smul_add, ofAdd_add] }
    have hswap (g : G) :
        mulLpTop (koopmanUnitary G X μ (Multiplicative.ofAdd (b • g)) u₁) (hu₁_top g)
          (koopmanUnitary G X μ (Multiplicative.ofAdd (a • g)) w) =
        mulLpTop w hw_top (twistedKoopmanUnitary G X μ b ψ (Multiplicative.ofAdd g) u₁) := by
      apply Lp.ext
      let cg : ℂ := (ψ (Multiplicative.ofAdd g) : ℂ)
      have hwg : (koopmanUnitary G X μ (Multiplicative.ofAdd (a • g)) w : X → ℂ) =ᵐ[μ]
          fun x ↦ cg * (w : X → ℂ) x :=
        (isActionEigenfunction_iff.mp hw_eig (a • g)) ▸ Lp.coeFn_smul cg w
      have htg : (twistedKoopmanUnitary G X μ b ψ (Multiplicative.ofAdd g) u₁ : X → ℂ) =ᵐ[μ]
          fun x ↦ cg * (koopmanUnitary G X μ (Multiplicative.ofAdd (b • g)) u₁ : X → ℂ) x := by
        rw [twistedKoopmanUnitary_apply]
        exact Lp.coeFn_smul cg (koopmanUnitary G X μ (Multiplicative.ofAdd (b • g)) u₁)
      filter_upwards [mulLpTop_coeFn (koopmanUnitary G X μ (Multiplicative.ofAdd (b • g)) u₁)
          (hu₁_top g) (koopmanUnitary G X μ (Multiplicative.ofAdd (a • g)) w),
        mulLpTop_coeFn w hw_top (twistedKoopmanUnitary G X μ b ψ (Multiplicative.ofAdd g) u₁),
        hwg, htg] with x h1 h2 h3 h4
      rw [h1, h2, h3, h4]; ring
    have hAn_eq (n : ℕ) : A n w = mulLpTop w hw_top
        ((((F n).card : ℂ)⁻¹) • ∑ g ∈ F n,
          twistedKoopmanUnitary G X μ b ψ (Multiplicative.ofAdd g) u₁) := by
      simp only [A, hswap, map_smul, map_sum]
    let p := unitaryInvariantProjection (twistedKoopmanUnitary G X μ b ψ) u₁
    have hp_ap : p ∈ almostPeriodicSubspace G X μ :=
      unitaryInvariantSubspace_twistedKoopmanUnitary_le_almostPeriodicSubspace b hb ψ
        (unitaryInvariantProjection_mem _ u₁)
    have hp_inner : ⟪p, u₁⟫_ℂ = 0 := (mem_weakMixingSubspace_iff.mp hf₁_wm) p hp_ap
    have hp_zero : p = 0 := by
      have hp_mem := unitaryInvariantProjection_mem (twistedKoopmanUnitary G X μ b ψ) u₁
      have horth : u₁ - p ∈ (unitaryInvariantSubspace (twistedKoopmanUnitary G X μ b ψ))ᗮ := by
        simpa only [p, unitaryInvariantProjection_def] using
          Submodule.sub_starProjection_mem_orthogonal u₁
      have h0 : ⟪p, u₁ - p⟫_ℂ = 0 := horth p hp_mem
      rw [inner_sub_right, sub_eq_zero, hp_inner] at h0
      exact inner_self_eq_zero.mp h0.symm
    have hmet := tendsto_folnerAverage_unitaryInvariantProjection
      (twistedKoopmanUnitary G X μ b ψ) hF u₁
    have hmet0 : Tendsto (fun n ↦ (((F n).card : ℂ)⁻¹) • ∑ g ∈ F n,
        twistedKoopmanUnitary G X μ b ψ (Multiplicative.ofAdd g) u₁) atTop (𝓝 0) :=
      hp_zero ▸ hmet
    have hlim := ((mulLpTop w hw_top).continuous.tendsto 0).comp hmet0
    rw [map_zero] at hlim
    exact hlim.congr fun n ↦ (hAn_eq n).symm
  let B_set : Set (Lp ℂ 2 μ) :=
    {w : Lp ℂ 2 μ | MemLp (w : X → ℂ) ⊤ μ ∧
      ∃ χ : Multiplicative G →* Circle, IsActionEigenfunction G X μ χ w}
  have hspan_zero : ∀ w ∈ Submodule.span ℂ B_set, Tendsto (fun n ↦ A n w) atTop (𝓝 0) :=
    fun w hw ↦ Submodule.span_induction (p := fun w _ ↦ Tendsto (fun n ↦ A n w) atTop (𝓝 0))
      (by rintro _ ⟨hw_top, _, hw_eig⟩; exact heig_zero _ hw_top hw_eig)
      (by simp [A]) (fun _ _ _ _ hu hv ↦ by simpa only [hA_add, add_zero] using hu.add hv)
      (fun c _ _ hu ↦ by simpa only [hA_smul, smul_zero] using hu.const_smul c) hw
  have hf₀_cl : hf₀.toLp f₀ ∈ (Submodule.span ℂ B_set).topologicalClosure :=
    (span_bounded_eigenfunctions_closure_eq_almostPeriodicSubspace (G := G) μ).symm ▸ hf₀_ap
  have hcl_zero : Tendsto (fun n ↦ A n (hf₀.toLp f₀)) atTop (𝓝 0) := by
    let M : ℝ := max M₁ 1
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₁ 1)
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨w₀, hw₀S, hw₀_dist⟩ := Metric.mem_closure_iff.mp hf₀_cl (ε / (2 * M))
      (div_pos hε (by positivity))
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hspan_zero w₀ hw₀S)) (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_zero_right]
    have h1 := hN n hn; rw [dist_zero_right] at h1
    have hdist : ‖hf₀.toLp f₀ - w₀‖ < ε / (2 * M) := by rwa [← dist_eq_norm]
    have hbd1 : ‖A n (hf₀.toLp f₀ - w₀)‖ < ε / 2 := by
      calc ‖A n (hf₀.toLp f₀ - w₀)‖ ≤ M₁ * ‖hf₀.toLp f₀ - w₀‖ := hA_norm n _
        _ ≤ M * ‖hf₀.toLp f₀ - w₀‖ :=
            mul_le_mul_of_nonneg_right (le_max_left M₁ 1) (norm_nonneg _)
        _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hdist hMpos
        _ = ε / 2 := by field_simp [hMpos.ne']
    calc ‖A n (hf₀.toLp f₀)‖
        = ‖A n (hf₀.toLp f₀ - w₀) + A n w₀‖ := by rw [← hA_add, sub_add_cancel]
      _ ≤ ‖A n (hf₀.toLp f₀ - w₀)‖ + ‖A n w₀‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hbd1 h1
      _ = ε := add_halves ε
  refine hcl_zero.congr fun n ↦ ?_
  dsimp only [A]; congr 1
  refine Finset.sum_congr rfl fun g _ ↦ Lp.ext ?_
  have hprod_mem : MemLp (fun x ↦ f₀ ((a • g) +ᵥ x) * f₁ ((b • g) +ᵥ x)) 2 μ :=
    (hf₀.comp_measurePreserving (measurePreserving_vadd (a • g) μ)).mul
      (hf₁.comp_measurePreserving (measurePreserving_vadd (b • g) μ))
  filter_upwards [mulLpTop_coeFn (koopmanUnitary G X μ (Multiplicative.ofAdd (b • g)) u₁)
      (hu₁_top g) (koopmanUnitary G X μ (Multiplicative.ofAdd (a • g)) (hf₀.toLp f₀)),
    hprod_mem.coeFn_toLp, hu₁_ae g,
    koopmanUnitary_apply_coeFn μ (a • g) (hf₀.toLp f₀),
    (measurePreserving_vadd (a • g) μ).quasiMeasurePreserving.ae_eq_comp hf₀.coeFn_toLp]
    with x h1 h2 h3 h4 h5
  dsimp only [Function.comp_apply] at h5
  rw [h1, h2, h3, h4, h5, mul_comm]

/-- Bounded-pair specialization of bilinear correlation vanishing (`f₀, f₁ ∈ L^∞(μ)`). -/
theorem tendsto_folnerAverage_ap_mul_wm_zero_of_memLp_top {G X : Type*} [AddCommGroup G]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [AddAction G X]
    [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] {F : ℕ → Finset G} (hF : IsFolnerSeq F)
    (a b : ℤ) (hb : (zsmulAddGroupHom b : G →+ G).range.FiniteIndex)
    {f₀ : X → ℂ} (hf₀ : MemLp f₀ ⊤ μ)
    (hf₀_ap : (hf₀.mono_exponent le_top).toLp f₀ ∈ almostPeriodicSubspace G X μ)
    {f₁ : X → ℂ} (hf₁ : MemLp f₁ ⊤ μ)
    (hf₁_wm : (hf₁.mono_exponent le_top).toLp f₁ ∈ weakMixingSubspace G X μ) :
    Tendsto (fun n ↦ (((F n).card : ℂ)⁻¹) • ∑ g ∈ F n,
        (((hf₀.comp_measurePreserving (measurePreserving_vadd (a • g) μ)).mul
          (hf₁.comp_measurePreserving (measurePreserving_vadd (b • g) μ))).mono_exponent
            le_top).toLp (fun x ↦ f₀ ((a • g) +ᵥ x) * f₁ ((b • g) +ᵥ x)))
      atTop (𝓝 (0 : Lp ℂ 2 μ)) :=
  tendsto_folnerAverage_ap_mul_wm_zero μ hF a b hb (hf₀.mono_exponent le_top) hf₀_ap hf₁ hf₁_wm

private structure ZsmulAct (m : ℤ) (X : Type*) where
  val : X

private instance instMeasurableSpaceZsmulAct (m : ℤ) (X : Type*) [MeasurableSpace X] :
    MeasurableSpace (ZsmulAct m X) :=
  MeasurableSpace.comap ZsmulAct.val inferInstance

private def zsmulActMeasurableEquiv (m : ℤ) (X : Type*) [mX : MeasurableSpace X] :
    ZsmulAct m X ≃ᵐ X where
  toFun := ZsmulAct.val
  invFun := ZsmulAct.mk
  left_inv := fun ⟨_⟩ ↦ rfl
  right_inv := fun _ ↦ rfl
  measurable_toFun := measurable_iff_comap_le.mpr le_rfl
  measurable_invFun := measurable_iff_comap_le.mpr <| by
    change MeasurableSpace.comap ZsmulAct.mk (MeasurableSpace.comap ZsmulAct.val mX) ≤ mX
    rw [MeasurableSpace.comap_comp]
    change MeasurableSpace.comap id mX ≤ mX
    rw [MeasurableSpace.comap_id]

private instance instAddActionZsmulAct (G X : Type*) [AddCommGroup G] [AddAction G X] (m : ℤ) :
    AddAction G (ZsmulAct m X) where
  vadd g x := ⟨(m • g) +ᵥ x.val⟩
  zero_vadd := fun ⟨x⟩ ↦ congrArg ZsmulAct.mk (by rw [smul_zero, zero_vadd])
  add_vadd := fun g₁ g₂ ⟨x⟩ ↦ congrArg ZsmulAct.mk (by rw [smul_add, add_vadd]; rfl)

private instance instMeasurableConstVAddZsmulAct (G X : Type*) [AddCommGroup G]
    [MeasurableSpace X] [AddAction G X] [MeasurableConstVAdd G X] (m : ℤ) :
    MeasurableConstVAdd G (ZsmulAct m X) where
  measurable_const_vadd g :=
    (zsmulActMeasurableEquiv m X).symm.measurable.comp
      ((measurable_const_vadd (m • g)).comp (zsmulActMeasurableEquiv m X).measurable)

private lemma tendstoInDensity_integral_mul_zsmul_koopman_of_mem_weakMixing {G X : Type*}
    [AddCommGroup G] [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [AddAction G X]
    [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ]
    (b : ℤ) (hb : (zsmulAddGroupHom b : G →+ G).range.FiniteIndex)
    {w : Lp ℂ 2 μ} (hw : w ∈ weakMixingSubspace G X μ) (v : Lp ℂ 2 μ) :
    TendstoInDensity (fun h : G ↦
      ∫ z, (w : X → ℂ) z *
        (koopmanUnitary G X μ (Multiplicative.ofAdd (b • h)) v : X → ℂ) z ∂μ) := by
  let e : ZsmulAct b X ≃ᵐ X := zsmulActMeasurableEquiv b X
  let μb : Measure (ZsmulAct b X) := Measure.map e.symm μ
  have hprob : IsProbabilityMeasure μb :=
    ⟨by simp [μb, Measure.map_apply e.symm.measurable MeasurableSet.univ]⟩
  have mp_symm : MeasurePreserving e.symm μ μb := ⟨e.symm.measurable, rfl⟩
  have mp_e : MeasurePreserving e μb μ :=
    ⟨e.measurable, by
      simp [μb, Measure.map_map e.measurable e.symm.measurable, Function.comp_def, e]⟩
  have hinv_b : VAddInvariantMeasure G (ZsmulAct b X) μb :=
    ⟨fun g ↦ fun s hs ↦ by
      have heq : (g +ᵥ · : ZsmulAct b X → ZsmulAct b X) = e.symm ∘ ((b • g) +ᵥ ·) ∘ e :=
        funext fun ⟨x⟩ ↦ rfl
      rw [heq]
      exact (mp_symm.comp ((measurePreserving_vadd (b • g) μ).comp mp_e)).measure_preimage
        hs.nullMeasurableSet⟩
  let Φ : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μb :=
    LinearIsometryEquiv.ofLinearIsometry
      (Lp.compMeasurePreservingₗᵢ ℂ e mp_e)
      (Lp.compMeasurePreservingₗᵢ ℂ e.symm mp_symm).toLinearMap
      (LinearMap.ext fun u ↦ Lp.ext <| by
        filter_upwards [Lp.coeFn_compMeasurePreserving
            (Lp.compMeasurePreserving e.symm mp_symm u) mp_e,
          mp_e.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving u mp_symm)]
          with x h1 h2
        dsimp only [Function.comp_apply] at h1 h2
        change (Lp.compMeasurePreserving e mp_e
            (Lp.compMeasurePreserving e.symm mp_symm u) : ZsmulAct b X → ℂ) x =
          (u : ZsmulAct b X → ℂ) x
        rw [h1, h2]; simp [e])
      (LinearMap.ext fun u ↦ Lp.ext <| by
        filter_upwards [Lp.coeFn_compMeasurePreserving
            (Lp.compMeasurePreserving e mp_e u) mp_symm,
          mp_symm.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving u mp_e)]
          with x h1 h2
        dsimp only [Function.comp_apply] at h1 h2
        change (Lp.compMeasurePreserving e.symm mp_symm
            (Lp.compMeasurePreserving e mp_e u) : X → ℂ) x = (u : X → ℂ) x
        rw [h1, h2]; simp [e])
  have hΦ_coe (u : Lp ℂ 2 μ) : (Φ u : ZsmulAct b X → ℂ) =ᵐ[μb] fun x ↦ (u : X → ℂ) (e x) :=
    Lp.coeFn_compMeasurePreserving u mp_e
  have hΦ_comm (g : G) (u : Lp ℂ 2 μ) :
      koopmanUnitary G (ZsmulAct b X) μb (Multiplicative.ofAdd g) (Φ u) =
        Φ (koopmanUnitary G X μ (Multiplicative.ofAdd (b • g)) u) := by
    apply Lp.ext
    filter_upwards [koopmanUnitary_apply_coeFn μb g (Φ u),
      (measurePreserving_vadd g μb).quasiMeasurePreserving.ae_eq_comp (hΦ_coe u),
      hΦ_coe (koopmanUnitary G X μ (Multiplicative.ofAdd (b • g)) u),
      mp_e.quasiMeasurePreserving.ae_eq_comp (koopmanUnitary_apply_coeFn μ (b • g) u)]
      with x h1 h2 h3 h4
    dsimp only [Function.comp_apply] at h2 h4
    rw [h1, h2, h3, h4]; rfl
  have hΦw_wm : Φ w ∈ weakMixingSubspace G (ZsmulAct b X) μb := by
    rw [mem_weakMixingSubspace_iff_forall_inner_eq_zero]
    intro χ φ hφ
    have hinv : Φ.symm φ ∈ unitaryInvariantSubspace (twistedKoopmanUnitary G X μ b χ⁻¹) := by
      rw [mem_unitaryInvariantSubspace_iff]; intro g
      apply Φ.injective
      rw [twistedKoopmanUnitary_apply, map_smul, ← hΦ_comm g (Φ.symm φ), Φ.apply_symm_apply,
        isActionEigenfunction_iff.mp hφ g, MonoidHom.inv_apply, Circle.coe_inv_eq_conj, smul_smul,
        Complex.conj_mul', Circle.norm_coe]; simp
    have hap : Φ.symm φ ∈ almostPeriodicSubspace G X μ :=
      unitaryInvariantSubspace_twistedKoopmanUnitary_le_almostPeriodicSubspace b hb χ⁻¹ hinv
    have h0 : ⟪Φ.symm φ, w⟫_ℂ = 0 := (mem_weakMixingSubspace_iff.mp hw) (Φ.symm φ) hap
    have hiso := Φ.inner_map_map (Φ.symm φ) w
    rwa [Φ.apply_symm_apply, h0] at hiso
  refine (tendstoInDensity_integral_mul_koopman_of_mem_weakMixing μb hΦw_wm (Φ v)).mono fun h ↦ ?_
  have heq : ∫ z, (w : X → ℂ) z *
      (koopmanUnitary G X μ (Multiplicative.ofAdd (b • h)) v : X → ℂ) z ∂μ =
      ∫ x, (Φ w : ZsmulAct b X → ℂ) x *
        (koopmanUnitary G (ZsmulAct b X) μb (Multiplicative.ofAdd h) (Φ v) : ZsmulAct b X → ℂ) x
          ∂μb := by
    rw [← mp_e.integral_comp']
    refine integral_congr_ae ?_
    filter_upwards [hΦ_coe w,
      hΦ_comm h v ▸ hΦ_coe (koopmanUnitary G X μ (Multiplicative.ofAdd (b • h)) v)]
      with x hx1 hx2
    rw [hx1, hx2]
  rw [heq]

/-- **Ergodic Roth-reduction correlation vanishing**: for an ergodic probability-preserving
`G`-system `(X, μ)` (`[ErgodicVAdd G X μ]`), Følner sequence `F`, `a, b : ℤ` such that `b • G` and
`(b - a) • G` have finite index in `G`, and `p, q ∈ L^∞(μ)` with `q ∈ 𝒲ℳ` (see
`WeakMixingCounterexamples.exists_nonErgodic_bounded_rothReduce_ne_zero` and
`WeakMixingCounterexamples.exists_ergodic_unbounded_rothReduce_not_memLp_two` for sharpness of
ergodicity and `L^∞` boundedness), the Følner averages
`|F n|⁻¹ • ∑ g ∈ F n, (p ∘ (a • g +ᵥ ·)) * (q ∘ (b • g +ᵥ ·))` converge to `0` in `Lp ℂ 2 μ`. -/
theorem tendsto_folnerAverage_mul_wm_zero_of_ergodic {G X : Type*} [AddCommGroup G]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [AddAction G X]
    [MeasurableConstVAdd G X] [ErgodicVAdd G X μ]
    {F : ℕ → Finset G} (hF : IsFolnerSeq F) (a b : ℤ)
    (hb : (zsmulAddGroupHom b : G →+ G).range.FiniteIndex)
    (hba : (zsmulAddGroupHom (b - a) : G →+ G).range.FiniteIndex)
    {p q : X → ℂ} (hp : MemLp p ⊤ μ) (hq : MemLp q ⊤ μ)
    (hq_wm : (hq.mono_exponent le_top).toLp q ∈ weakMixingSubspace G X μ) :
    Tendsto (fun n ↦ (((F n).card : ℂ)⁻¹) • ∑ g ∈ F n,
        (((hp.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)).comp_measurePreserving
          (measurePreserving_vadd (a • g) μ)).mul
          (hq.comp_measurePreserving (measurePreserving_vadd (b • g) μ))).toLp
          (fun x ↦ p ((a • g) +ᵥ x) * q ((b • g) +ᵥ x)))
      atTop (𝓝 (0 : Lp ℂ 2 μ)) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let x (g : G) : Lp ℂ 2 μ :=
    (((hp.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)).comp_measurePreserving
      (measurePreserving_vadd (a • g) μ)).mul
      (hq.comp_measurePreserving (measurePreserving_vadd (b • g) μ))).toLp
      (fun y ↦ p ((a • g) +ᵥ y) * q ((b • g) +ᵥ y))
  let Mp : ℝ := (eLpNorm p ⊤ μ).toReal
  let Mq : ℝ := (eLpNorm q ⊤ μ).toReal
  have hx_bound (g : G) : ‖x g‖ ≤ Mp * Mq := by
    dsimp only [x]; rw [Lp.norm_toLp]
    have hp_top : MemLp (fun y ↦ p ((a • g) +ᵥ y)) ⊤ μ :=
      hp.comp_measurePreserving (measurePreserving_vadd (a • g) μ)
    have hq_top : MemLp (fun y ↦ q ((b • g) +ᵥ y)) ⊤ μ :=
      hq.comp_measurePreserving (measurePreserving_vadd (b • g) μ)
    have hmul_top : eLpNorm (fun y ↦ p ((a • g) +ᵥ y) * q ((b • g) +ᵥ y)) ⊤ μ ≤
        eLpNorm p ⊤ μ * eLpNorm q ⊤ μ := by
      have h1 : eLpNorm (fun y ↦ p ((a • g) +ᵥ y) * q ((b • g) +ᵥ y)) ⊤ μ ≤
          eLpNorm (fun y ↦ p ((a • g) +ᵥ y)) ⊤ μ * eLpNorm (fun y ↦ q ((b • g) +ᵥ y)) ⊤ μ :=
        eLpNorm_smul_le_mul_eLpNorm (p := ⊤) (q := ⊤) (r := ⊤) (μ := μ)
          hp_top.aestronglyMeasurable hq_top.aestronglyMeasurable
      have hp_eq : eLpNorm (fun y ↦ p ((a • g) +ᵥ y)) ⊤ μ = eLpNorm p ⊤ μ :=
        eLpNorm_comp_measurePreserving hp.aestronglyMeasurable (measurePreserving_vadd (a • g) μ)
      have hq_eq : eLpNorm (fun y ↦ q ((b • g) +ᵥ y)) ⊤ μ = eLpNorm q ⊤ μ :=
        eLpNorm_comp_measurePreserving hq.aestronglyMeasurable (measurePreserving_vadd (b • g) μ)
      rwa [hp_eq, hq_eq] at h1
    have h2_mem : MemLp (fun y ↦ p ((a • g) +ᵥ y) * q ((b • g) +ᵥ y)) 2 μ :=
      ((hp.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)).comp_measurePreserving
        (measurePreserving_vadd (a • g) μ)).mul hq_top
    have h2_le : eLpNorm (fun y ↦ p ((a • g) +ᵥ y) * q ((b • g) +ᵥ y)) 2 μ ≤
        eLpNorm p ⊤ μ * eLpNorm q ⊤ μ := by
      have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 2) (q := ⊤) le_top
        h2_mem.aestronglyMeasurable
      simp only [measure_univ, ENNReal.one_rpow, mul_one] at hle
      exact hle.trans hmul_top
    simpa [Mp, Mq, ENNReal.toReal_mul] using (ENNReal.toReal_le_toReal
      h2_mem.eLpNorm_lt_top.ne
      (ENNReal.mul_ne_top hp.eLpNorm_lt_top.ne hq.eLpNorm_lt_top.ne)).mpr h2_le
  have hp_conj : MemLp (fun y ↦ conj (p y)) ⊤ μ :=
    (RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.comp_memLp' hp
  have hq_conj : MemLp (fun y ↦ conj (q y)) ⊤ μ :=
    (RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.comp_memLp' hq
  have hP_mem (h : G) : MemLp (fun y ↦ p ((a • h) +ᵥ y) * conj (p y)) 2 μ :=
    ((hp.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)).comp_measurePreserving
      (measurePreserving_vadd (a • h) μ)).mul hp_conj
  have hQ_mem (h : G) : MemLp (fun y ↦ conj (q ((b • h) +ᵥ y)) * q y) 2 μ :=
    ((hq_conj.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)).comp_measurePreserving
      (measurePreserving_vadd (b • h) μ)).mul hq
  let P (h : G) : Lp ℂ 2 μ := (hP_mem h).toLp (fun y ↦ p ((a • h) +ᵥ y) * conj (p y))
  let Q (h : G) : Lp ℂ 2 μ := (hQ_mem h).toLp (fun y ↦ conj (q ((b • h) +ᵥ y)) * q y)
  have hP_bound (h : G) : ‖P h‖ ≤ Mp * Mp := by
    dsimp only [P]; rw [Lp.norm_toLp]
    have hp_top : MemLp (fun y ↦ p ((a • h) +ᵥ y)) ⊤ μ :=
      hp.comp_measurePreserving (measurePreserving_vadd (a • h) μ)
    have hconj_eq : eLpNorm (fun y ↦ conj (p y)) ⊤ μ = eLpNorm p ⊤ μ :=
      eLpNorm_congr_norm_ae hp_conj.aestronglyMeasurable hp.aestronglyMeasurable
        (Eventually.of_forall fun y ↦ RCLike.norm_conj (p y))
    have h1 : eLpNorm (fun y ↦ p ((a • h) +ᵥ y) * conj (p y)) ⊤ μ ≤
        eLpNorm (fun y ↦ p ((a • h) +ᵥ y)) ⊤ μ * eLpNorm (fun y ↦ conj (p y)) ⊤ μ :=
      eLpNorm_smul_le_mul_eLpNorm (p := ⊤) (q := ⊤) (r := ⊤) (μ := μ)
        hp_top.aestronglyMeasurable hp_conj.aestronglyMeasurable
    have hp_eq : eLpNorm (fun y ↦ p ((a • h) +ᵥ y)) ⊤ μ = eLpNorm p ⊤ μ :=
      eLpNorm_comp_measurePreserving hp.aestronglyMeasurable (measurePreserving_vadd (a • h) μ)
    have h2_le : eLpNorm (fun y ↦ p ((a • h) +ᵥ y) * conj (p y)) 2 μ ≤
        eLpNorm p ⊤ μ * eLpNorm p ⊤ μ := by
      have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 2) (q := ⊤) le_top
        (hP_mem h).aestronglyMeasurable
      simp only [measure_univ, ENNReal.one_rpow, mul_one, hp_eq, hconj_eq] at hle h1
      exact hle.trans h1
    simpa [Mp, ENNReal.toReal_mul] using (ENNReal.toReal_le_toReal
      (hP_mem h).eLpNorm_lt_top.ne
      (ENNReal.mul_ne_top hp.eLpNorm_lt_top.ne hp.eLpNorm_lt_top.ne)).mpr h2_le
  let U_ba := twistedKoopmanUnitary G X μ (b - a) 1
  let c (h : G) : ℂ := ⟪P h, unitaryInvariantProjection U_ba (Q h)⟫_ℂ
  have hx_mem (g : G) : MemLp (fun y ↦ p ((a • g) +ᵥ y) * q ((b • g) +ᵥ y)) 2 μ :=
    ((hp.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)).comp_measurePreserving
      (measurePreserving_vadd (a • g) μ)).mul
      (hq.comp_measurePreserving (measurePreserving_vadd (b • g) μ))
  have hinner_shift (g h : G) :
      ⟪x (g + h), x g⟫_ℂ = ⟪P h, U_ba (Multiplicative.ofAdd g) (Q h)⟫_ℂ := by
    have hU_lp : U_ba (Multiplicative.ofAdd g) (Q h) =
        koopmanUnitary G X μ (Multiplicative.ofAdd ((b - a) • g)) (Q h) := by
      dsimp only [U_ba]
      rw [twistedKoopmanUnitary_apply, MonoidHom.one_apply, Circle.coe_one, one_smul]
    let e_ag : X ≃ᵐ X :=
      { toFun := ((a • g) +ᵥ ·)
        invFun := ((-(a • g)) +ᵥ ·)
        left_inv := neg_vadd_vadd (a • g)
        right_inv := vadd_neg_vadd (a • g)
        measurable_toFun := measurable_const_vadd (a • g)
        measurable_invFun := measurable_const_vadd (-(a • g)) }
    have mp_ag : MeasurePreserving e_ag μ μ := measurePreserving_vadd (a • g) μ
    rw [hU_lp, L2.inner_def, L2.inner_def]
    symm
    rw [← mp_ag.integral_comp']
    refine integral_congr_ae ?_
    filter_upwards [(hx_mem (g + h)).coeFn_toLp,
      (hx_mem g).coeFn_toLp,
      (measurePreserving_vadd (a • g) μ).quasiMeasurePreserving.ae_eq_comp (hP_mem h).coeFn_toLp,
      (measurePreserving_vadd (a • g) μ).quasiMeasurePreserving.ae_eq_comp
        (koopmanUnitary_apply_coeFn μ ((b - a) • g) (Q h)),
      (measurePreserving_vadd (b • g) μ).quasiMeasurePreserving.ae_eq_comp (hQ_mem h).coeFn_toLp]
      with z h1 h2 h3 h4 h5
    dsimp only [Function.comp_apply, e_ag, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk] at h3 h4 h5 ⊢
    have h1' : (x (g + h) : X → ℂ) z = p ((a • (g + h)) +ᵥ z) * q ((b • (g + h)) +ᵥ z) := h1
    have h2' : (x g : X → ℂ) z = p ((a • g) +ᵥ z) * q ((b • g) +ᵥ z) := h2
    have h3' : (P h : X → ℂ) ((a • g) +ᵥ z) =
        p ((a • h) +ᵥ ((a • g) +ᵥ z)) * conj (p ((a • g) +ᵥ z)) := h3
    have h4' : (koopmanUnitary G X μ (Multiplicative.ofAdd ((b - a) • g)) (Q h) : X → ℂ)
        ((a • g) +ᵥ z) = (Q h : X → ℂ) (((b - a) • g) +ᵥ ((a • g) +ᵥ z)) := h4
    have h5' : (Q h : X → ℂ) ((b • g) +ᵥ z) =
        conj (q ((b • h) +ᵥ ((b • g) +ᵥ z))) * q ((b • g) +ᵥ z) := h5
    have ha_vadd : (a • (g + h)) +ᵥ z = (a • h) +ᵥ ((a • g) +ᵥ z) := by
      rw [smul_add, add_comm (a • g) (a • h), add_vadd]
    have hb_vadd1 : ((b - a) • g) +ᵥ ((a • g) +ᵥ z) = (b • g) +ᵥ z := by
      rw [← add_vadd, ← add_smul, sub_add_cancel]
    have hb_vadd2 : (b • (g + h)) +ᵥ z = (b • h) +ᵥ ((b • g) +ᵥ z) := by
      rw [smul_add, add_comm (b • g) (b • h), add_vadd]
    rw [h1', h2', h3', h4', hb_vadd1, h5']
    simp only [RCLike.inner_apply, ha_vadd, hb_vadd2, map_mul, Complex.conj_conj]
    ring
  have hc_lim (h : G) :
      Tendsto (fun n ↦ (((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, ⟪x (g + h), x g⟫_ℂ)
        atTop (𝓝 (c h)) := by
    have h1 := ((innerSL ℂ (P h)).continuous.tendsto _).comp
      (tendsto_folnerAverage_unitaryInvariantProjection U_ba hF (Q h))
    refine h1.congr fun n ↦ ?_
    simp only [Function.comp_def, innerSL_apply_apply, inner_smul_right, inner_sum, hinner_shift]
  let H : AddSubgroup G := (zsmulAddGroupHom (b - a) : G →+ G).range
  have _ : H.FiniteIndex := hba
  have hfin_H : HasFinitelyManyErgodicComponents H X μ :=
    hasFinitelyManyErgodicComponents_of_finiteIndex (G := G) (H := H) μ
  have hkoop_H (h : H) (v : Lp ℂ 2 μ) :
      koopmanUnitary H X μ (Multiplicative.ofAdd h) v =
        koopmanUnitary G X μ (Multiplicative.ofAdd (h : G)) v :=
    Lp.ext <| (koopmanUnitary_apply_coeFn μ h v).trans (koopmanUnitary_apply_coeFn μ (h : G) v).symm
  have hinv_eq : unitaryInvariantSubspace U_ba = actionInvariantSubspace H X μ := by
    ext v; simp only [mem_unitaryInvariantSubspace_iff, mem_actionInvariantSubspace_iff, U_ba,
      twistedKoopmanUnitary_apply, MonoidHom.one_apply, Circle.coe_one, one_smul]
    refine ⟨fun hv ⟨_, g, rfl⟩ ↦ ?_, fun hv g ↦ ?_⟩
    · rw [hkoop_H]; exact hv g
    · simpa [hkoop_H] using hv ⟨(b - a) • g, g, rfl⟩
  have hproj_eq (v : Lp ℂ 2 μ) :
      unitaryInvariantProjection U_ba v = actionInvariantProjection H X μ v := by
    simp only [unitaryInvariantProjection_def, actionInvariantProjection_def,
      actionInvariantSubspace_def, hinv_eq]
  obtain ⟨k, _, X_part, hmeas, hinv_part, _, _, _, hproj_part⟩ :=
    exists_invariant_partition_projection_eq (G := H) μ hfin_H
  let u_q : Lp ℂ 2 μ := (hq.mono_exponent le_top).toLp q
  have hc_tend_dens : TendstoInDensity c := by
    have hterm_dens (i : Fin k) : TendstoInDensity (fun h : G ↦
        ⟪P h, indicatorLpTwo μ (X_part i) (hmeas i)⟫_ℂ *
          (((μ.real (X_part i) : ℂ))⁻¹ * ∫ z in X_part i, (Q h : X → ℂ) z ∂μ)) := by
      let e_i := indicatorLpTwo μ (X_part i) (hmeas i)
      have he_top : MemLp (e_i : X → ℂ) ⊤ μ :=
        (memLp_indicator_const ⊤ (hmeas i).nullMeasurableSet (1 : ℂ)
          (Or.inr (measure_ne_top μ _))).ae_eq (indicatorLpTwo_coeFn μ (X_part i) (hmeas i)).symm
      have he_inv : e_i ∈ unitaryInvariantSubspace U_ba := by
        rw [hinv_eq, mem_actionInvariantSubspace_iff]; rintro ⟨_, g, rfl⟩
        rw [hkoop_H]
        apply Lp.ext
        have hae_set : (((b - a) • g) +ᵥ ·) ⁻¹' X_part i =ᵐ[μ] X_part i := by
          have hpre : (-((b - a) • g)) +ᵥ X_part i = (((b - a) • g) +ᵥ ·) ⁻¹' X_part i := by
            ext z; simp only [Set.mem_vadd_set, Set.mem_preimage]
            exact ⟨fun ⟨y, hy, hxy⟩ ↦ by subst hxy; simpa [vadd_vadd] using hy,
              fun hz ↦ ⟨((b - a) • g) +ᵥ z, hz, by simp [vadd_vadd]⟩⟩
          have h0 : μ (X_part i ∆ ((-((b - a) • g)) +ᵥ X_part i)) = 0 :=
            hinv_part i ⟨-((b - a) • g), -g, by simp [smul_neg]⟩
          rw [hpre, symmDiff_comm] at h0
          exact measure_symmDiff_eq_zero_iff.mp h0
        filter_upwards [koopmanUnitary_apply_coeFn μ ((b - a) • g) e_i,
          (measurePreserving_vadd ((b - a) • g) μ).quasiMeasurePreserving.ae_eq_comp
            (indicatorLpTwo_coeFn μ (X_part i) (hmeas i)),
          indicatorLpTwo_coeFn μ (X_part i) (hmeas i), hae_set] with z h1 h2 h3 h4
        dsimp only [Function.comp_apply] at h2; rw [zsmulAddGroupHom_apply, h1, h2, h3]
        have hmem_iff : ((b - a) • g) +ᵥ z ∈ X_part i ↔ z ∈ X_part i := h4
        by_cases hz : z ∈ X_part i <;> simp [hz, hmem_iff.mpr, mt hmem_iff.mp]
      have he_ap : e_i ∈ almostPeriodicSubspace G X μ :=
        unitaryInvariantSubspace_twistedKoopmanUnitary_le_almostPeriodicSubspace (b - a) hba 1
          he_inv
      have hw_mem := memLp_two_mul_top he_top (Lp.memLp u_q)
      have hw_wm : hw_mem.toLp _ ∈ weakMixingSubspace G X μ :=
        mul_mem_weakMixingSubspace_of_mem_almostPeriodicSubspace he_top he_ap hq_wm hw_mem
      have hzd := (tendstoInDensity_integral_mul_zsmul_koopman_of_mem_weakMixing μ b hb hw_wm
        (star u_q)).smul ((((Mp * Mp * ‖e_i‖ : ℝ) : ℂ)) * ((μ.real (X_part i) : ℂ))⁻¹)
      refine hzd.mono fun h ↦ ?_
      have hint_eq : ∫ z in X_part i, (Q h : X → ℂ) z ∂μ =
          ∫ z, (hw_mem.toLp _ : X → ℂ) z *
            (koopmanUnitary G X μ (Multiplicative.ofAdd (b • h)) (star u_q) : X → ℂ) z ∂μ := by
        rw [← integral_indicator (hmeas i)]; refine integral_congr_ae ?_
        filter_upwards [(hQ_mem h).coeFn_toLp,
          hw_mem.coeFn_toLp, indicatorLpTwo_coeFn μ (X_part i) (hmeas i),
          koopmanUnitary_apply_coeFn μ (b • h) (star u_q),
          (measurePreserving_vadd (b • h) μ).quasiMeasurePreserving.ae_eq_comp
            (Lp.coeFn_star u_q),
          (measurePreserving_vadd (b • h) μ).quasiMeasurePreserving.ae_eq_comp
            (hq.mono_exponent le_top).coeFn_toLp,
          (hq.mono_exponent le_top).coeFn_toLp] with z h1 h2 h3 h4 h5 h6 h7
        have h1' : (Q h : X → ℂ) z = conj (q ((b • h) +ᵥ z)) * q z := h1
        have h3' : (e_i : X → ℂ) z = (X_part i).indicator 1 z := h3
        dsimp only [Function.comp_apply] at h5 h6
        have h45 : (koopmanUnitary G X μ (Multiplicative.ofAdd (b • h)) (star u_q) : X → ℂ) z =
            conj (q ((b • h) +ᵥ z)) := by
          rw [h4, h5, Pi.star_apply, h6, RCLike.star_def]
        by_cases hz : z ∈ X_part i
        · rw [Set.indicator_of_mem hz, h1', h2, h3', Set.indicator_of_mem hz,
            Pi.one_apply, one_mul, h7, h45]; ring
        · rw [Set.indicator_of_notMem hz, h2, h3', Set.indicator_of_notMem hz, zero_mul, zero_mul]
      dsimp only [Pi.smul_apply, smul_eq_mul]
      rw [hint_eq, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      have hPe : ‖⟪P h, e_i⟫_ℂ‖ ≤ Mp * Mp * ‖e_i‖ :=
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hP_bound h) (norm_nonneg _))
      calc ‖⟪P h, e_i⟫_ℂ‖ * (‖((μ.real (X_part i) : ℂ))⁻¹‖ *
              ‖∫ z, (hw_mem.toLp _ : X → ℂ) z *
                (koopmanUnitary G X μ (Multiplicative.ofAdd (b • h)) (star u_q) : X → ℂ) z ∂μ‖)
          ≤ (Mp * Mp * ‖e_i‖) * (‖((μ.real (X_part i) : ℂ))⁻¹‖ *
              ‖∫ z, (hw_mem.toLp _ : X → ℂ) z *
                (koopmanUnitary G X μ (Multiplicative.ofAdd (b • h)) (star u_q) : X → ℂ) z ∂μ‖) :=
            mul_le_mul_of_nonneg_right hPe (by positivity)
        _ = _ := by ring
    refine (TendstoInDensity.finset_sum (s := Finset.univ) fun i _ ↦ hterm_dens i).mono fun h ↦ ?_
    have hc_eq : c h = ∑ i : Fin k, ⟪P h, indicatorLpTwo μ (X_part i) (hmeas i)⟫_ℂ *
        (((μ.real (X_part i) : ℂ))⁻¹ * ∫ z in X_part i, (Q h : X → ℂ) z ∂μ) := by
      dsimp only [c]; rw [hproj_eq, hproj_part (Q h), inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_right, mul_comm]
    rw [hc_eq, Finset.sum_apply]
  have hc_zero : Tendsto (fun k ↦ (((F k).card : ℂ)⁻¹) * ∑ h ∈ F k, c h) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (tendstoInDensity_iff.mp hc_tend_dens F hF)
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact tendsto_norm_folnerAverage_zero_of_vanDerCorput hx_bound hF hc_lim hc_zero

end BilinearCorrelations

end Papers.arxiv_2108_01302
