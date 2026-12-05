/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Muthukumar, Jaydeb Sarkar, "Model spaces
   invariant under composition operators", arXiv:2108.05729, https://arxiv.org/abs/2108.05729,
   DOI: https://doi.org/10.4153/s0008439522000236. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_05729.BeurlingInvariant

import PaperLib.Analysis.InnerProductSpace.DouglasFactorization

/-!
# Model Spaces Invariant under Linear Fractional Composition Operators

Characterizes invariance of inner model spaces $\mathcal{Q}_\theta = H^2(\mathbb{D}) \ominus
\theta H^2(\mathbb{D})$ under composition operators $C_\varphi$ on `TauCeti.HardySpace` whose
symbols $\varphi$ are constant, affine, or general linear fractional self-maps of the open unit
disk, formalizing Section 4 of P. Muthukumar and Jaydeb Sarkar,
*Model spaces invariant under composition operators* (`arXiv:2108.05729v1`).

## Main declarations

- `Papers.arxiv_2108_05729.innerModelSpace_mem_operatorLat_iff_exists_adjoint_comp_toeplitz`,
  `Papers.arxiv_2108_05729.innerModelSpace_mem_operatorLat_iff_exists_mul_clm`,
  `Papers.arxiv_2108_05729.innerModelSpace_mem_operatorLat_iff_exists_quotient_clm`: Douglas
  range-inclusion and quotient-operator characterizations of $\mathcal{Q}_\theta \in
  \mathrm{Lat}\, C_\varphi$.
- `Papers.arxiv_2108_05729.cowenDualMap`, `Papers.arxiv_2108_05729.cowenDualMap_mapsTo_ball`,
  `Papers.arxiv_2108_05729.cowenDualMap_differentiableOn`,
  `Papers.arxiv_2108_05729.cowenAuxG`, `Papers.arxiv_2108_05729.cowenAuxH`,
  `Papers.arxiv_2108_05729.adjoint_compositionOp_linearFractionalMap_of_ne_zero`,
  `Papers.arxiv_2108_05729.adjoint_compositionOp_linearFractionalMap`: Cowen's dual symbol
  $\sigma(z) = (\overline{a} z - \overline{c}) / (-\overline{b} z + \overline{d})$, its self-map
  regularity on $B(0, 1)$, auxiliary multipliers $g(z) = (-\overline{b} z + \overline{d})^{-1}$
  and $h(z) = c z + d$, and Cowen's adjoint formula $C_\varphi^* = T_g C_\sigma T_h^*$.
- `Papers.arxiv_2108_05729.compositionOp_const_apply`,
  `Papers.arxiv_2108_05729.innerModelSpace_mem_operatorLat_compositionOp_const_iff`,
  `Papers.arxiv_2108_05729.innerModelSpace_mem_operatorLat_compositionOp_const_iff_of_ne_bot`:
  invariance of $\mathcal{Q}_\theta$ under composition operators with constant symbols.
- `Papers.arxiv_2108_05729.affineDualMap`,
  `Papers.arxiv_2108_05729.affineDualMap_mapsTo_ball`,
  `Papers.arxiv_2108_05729.affineDualMap_differentiableOn`,
  `Papers.arxiv_2108_05729.innerModelSpace_mem_operatorLat_affine_tfae`,
  `Papers.arxiv_2108_05729.innerModelSpace_mem_operatorLat_affine_iff_beurlingSubspace`,
  `Papers.arxiv_2108_05729.innerModelSpace_mem_operatorLat_affine_iff_hardyTwo`,
  `Papers.arxiv_2108_05729.innerModelSpace_mem_operatorLat_affine_iff_boundedHolomorphic`:
  equivalence between $\mathcal{Q}_\theta \in \mathrm{Lat}\, C_\varphi$ for nonconstant affine
  $\varphi(z) = a z + b$, quotient membership $(\theta \circ \sigma) / \theta \in H^2(\mathbb{D})$
  or $H^\infty(\mathbb{D})$, and $\theta H^2(\mathbb{D}) \in \mathrm{Lat}\, C_\sigma$ for
  $\sigma(z) = \overline{a} z / (1 - \overline{b} z)$.
- `Papers.arxiv_2108_05729.deriv_cowenDualMap_of_ne_zero`,
  `Papers.arxiv_2108_05729.deriv_cowenDualMap`,
  `Papers.arxiv_2108_05729.diskFunction_adjoint_compositionOp_linearFractionalMap_of_zero`,
  `Papers.arxiv_2108_05729.diskFunction_adjoint_compositionOp_linearFractionalMap_div`: Shapiro's
  adjoint formula $C_\varphi^* f(z) = z \sigma'(z) (S^* f)(\sigma(z)) =
  z \sigma'(z) f(\sigma(z)) / \sigma(z)$ for $f \in H^2(\mathbb{D})$ with $f(0) = 0$.
- `Papers.arxiv_2108_05729.divShiftInner`,
  `Papers.arxiv_2108_05729.isInnerMultiplier_divShiftInner`,
  `Papers.arxiv_2108_05729.fourierLp_one_mul_divShiftInner`,
  `Papers.arxiv_2108_05729.divShiftInner_fourierLp_one_mul`,
  `Papers.arxiv_2108_05729.divShiftInner_fourierLp_one`,
  `Papers.arxiv_2108_05729.mul_innerDiskFunction_divShiftInner`,
  `Papers.arxiv_2108_05729.innerDiskFunction_divShiftInner_of_ne_zero`,
  `Papers.arxiv_2108_05729.innerModelSpace_mem_operatorLat_linearFractionalMap_tfae_of_ne_zero`,
  `Papers.arxiv_2108_05729.innerModelSpace_mem_operatorLat_linearFractionalMap_tfae`,
  `innerModelSpace_mem_operatorLat_linearFractionalMap_iff_beurlingSubspace`,
  `innerModelSpace_mem_operatorLat_linearFractionalMap_iff_hardyTwo`,
  `innerModelSpace_mem_operatorLat_linearFractionalMap_iff_boundedHolomorphic`,
  `Papers.arxiv_2108_05729.exists_nonAffine_linearFractionalMap_mem_and_notMem_operatorLat`:
  classification of $\mathcal{Q}_\theta \in \mathrm{Lat}\, C_\varphi$ for linear fractional
  self-maps $\varphi$ when $\theta(0) = 0$ via $\omega = \theta / z$ and $C_\sigma$-invariance of
  $\omega H^2(\mathbb{D})$, together with positive and negative witnesses on a non-affine symbol.

## Source correspondence

- `main.tex` (`arXiv:2108.05729v1`):
  - Section 4 (`\label{sec: LFS}`, lines 434–443) and Lemma 4.1 (`\label{eqn: Xf}`,
    lines 445–447): `innerModelSpace_mem_operatorLat_iff_exists_adjoint_comp_toeplitz`,
    `innerModelSpace_mem_operatorLat_iff_exists_mul_clm`,
    `innerModelSpace_mem_operatorLat_iff_exists_quotient_clm`.
  - Theorem 4.2 (`\label{adjoint}`, lines 452–455): `cowenDualMap`, `cowenDualMap_mapsTo_ball`,
    `cowenDualMap_differentiableOn`, `cowenAuxG`, `cowenAuxH`,
    `adjoint_compositionOp_linearFractionalMap_of_ne_zero`,
    `adjoint_compositionOp_linearFractionalMap`.
  - Section 4 constant-symbol remark (line 458): `compositionOp_const_apply`,
    `innerModelSpace_mem_operatorLat_compositionOp_const_iff`,
    `innerModelSpace_mem_operatorLat_compositionOp_const_iff_of_ne_bot`.
  - Theorem 4.3 (`\label{tm: FLT 1}`, lines 463–492): `affineDualMap`,
    `affineDualMap_mapsTo_ball`, `affineDualMap_differentiableOn`,
    `innerModelSpace_mem_operatorLat_affine_tfae`,
    `innerModelSpace_mem_operatorLat_affine_iff_beurlingSubspace`,
    `innerModelSpace_mem_operatorLat_affine_iff_hardyTwo`,
    `innerModelSpace_mem_operatorLat_affine_iff_boundedHolomorphic`.
  - Lemma 4.4 (`\label{Shapiro:adjoint}`, lines 497–503): `deriv_cowenDualMap_of_ne_zero`,
    `deriv_cowenDualMap`, `diskFunction_adjoint_compositionOp_linearFractionalMap_of_zero`,
    `diskFunction_adjoint_compositionOp_linearFractionalMap_div`.
  - Theorem 4.5 (`\label{modelinv}`, lines 508–536): `divShiftInner`,
    `isInnerMultiplier_divShiftInner`, `fourierLp_one_mul_divShiftInner`,
    `divShiftInner_fourierLp_one_mul`, `divShiftInner_fourierLp_one`,
    `mul_innerDiskFunction_divShiftInner`, `innerDiskFunction_divShiftInner_of_ne_zero`,
    `innerModelSpace_mem_operatorLat_linearFractionalMap_tfae_of_ne_zero`,
    `innerModelSpace_mem_operatorLat_linearFractionalMap_tfae`,
    `innerModelSpace_mem_operatorLat_linearFractionalMap_iff_beurlingSubspace`,
    `innerModelSpace_mem_operatorLat_linearFractionalMap_iff_hardyTwo`,
    `innerModelSpace_mem_operatorLat_linearFractionalMap_iff_boundedHolomorphic`,
    `exists_nonAffine_linearFractionalMap_mem_and_notMem_operatorLat`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Metric Real Set Submodule Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2108_05729

/-! ### Private Hardy-Space and Multiplier Helpers -/

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
private abbrev LinfT := Lp ℂ ∞ μT

private lemma ext_diskFunction {x y : TauCeti.HardySpace}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, x.diskFunction z = y.diskFunction z) : x = y := by
  rw [← sub_eq_zero, ← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]
  intro z hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [sub_eq_add_neg, TauCeti.HardySpace.diskFunction_add _ _ hz1, ← neg_one_smul ℂ y,
    TauCeti.HardySpace.diskFunction_smul, neg_one_mul, ← sub_eq_add_neg, Pi.zero_apply, h z hz,
    sub_self]

private lemma eq_of_forall_reproducingKernel (S T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)
    (h : ∀ w : Metric.ball (0 : ℂ) 1,
      S (TauCeti.HardySpace.reproducingKernel w) = T (TauCeti.HardySpace.reproducingKernel w)) :
    S = T := by
  apply ContinuousLinearMap.adjoint.injective
  ext1 f; refine ext_diskFunction fun z hz ↦ ?_
  let w : Metric.ball (0 : ℂ) 1 := ⟨z, hz⟩
  rw [← TauCeti.HardySpace.inner_reproducingKernel w (S.adjoint f),
    ContinuousLinearMap.adjoint_inner_right S _ f, h w,
    ← ContinuousLinearMap.adjoint_inner_right T _ f,
    TauCeti.HardySpace.inner_reproducingKernel w (T.adjoint f)]

private lemma toeplitz_one :
    TauCeti.toeplitz (1 : LinfT) = ContinuousLinearMap.id ℂ TauCeti.HardySpace := by
  rw [← Subalgebra.coe_one TauCeti.hardyMultiplierAlgebra, ← TauCeti.hardyMultiplierHom_apply,
    map_one, ContinuousLinearMap.one_def]

private lemma toeplitz_mul_of_mem {a b : LinfT}
    (ha : a ∈ TauCeti.hardyMultiplierAlgebra) (hb : b ∈ TauCeti.hardyMultiplierAlgebra) :
    TauCeti.toeplitz (a * b) = (TauCeti.toeplitz a).comp (TauCeti.toeplitz b) := by
  have hab : a * b = ((⟨a, ha⟩ * ⟨b, hb⟩ : TauCeti.hardyMultiplierAlgebra) : LinfT) := rfl
  rw [hab, ← TauCeti.hardyMultiplierHom_apply, map_mul, ContinuousLinearMap.mul_def,
    TauCeti.hardyMultiplierHom_apply, TauCeti.hardyMultiplierHom_apply]

private lemma innerDiskFunction_add (a b : LinfT) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    innerDiskFunction (a + b) z = innerDiskFunction a z + innerDiskFunction b z := by
  rw [innerDiskFunction_def, map_add, add_apply,
    TauCeti.HardySpace.diskFunction_add _ _ (mem_ball_zero_iff.mp hz),
    ← innerDiskFunction_def, ← innerDiskFunction_def]

private lemma hardyBackwardShift_hardyShift (u : TauCeti.HardySpace) :
    TauCeti.hardyBackwardShift (TauCeti.hardyShift u) = u := by
  have hS : TauCeti.hardyShift.adjoint ∘L TauCeti.hardyShift = 1 :=
    (ContinuousLinearMap.isometry_iff_adjoint_comp_self _).mp TauCeti.isometry_hardyShift
  rw [TauCeti.hardyBackwardShift_def]
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_apply] using DFunLike.congr_fun hS u

private lemma hardyShift_hardyBackwardShift_of_diskFunction_zero {f : TauCeti.HardySpace}
    (hf0 : f.diskFunction 0 = 0) :
    TauCeti.hardyShift (TauCeti.hardyBackwardShift f) = f := by
  refine ext_diskFunction fun z hz ↦ ?_
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [TauCeti.diskFunction_hardyShift _ hz1, TauCeti.diskFunction_hardyBackwardShift f hz1,
    hf0, sub_zero]

/-! ### Douglas Range-Inclusion and Quotient Operator Characterization -/

section DouglasAndQuotientCLM

/-- By orthogonal-adjoint duality and Douglas's range-inclusion theorem, an inner model space
$\mathcal{Q}_\theta$ is invariant under $C_\varphi$ if and only if $C_\varphi^* T_\theta$ factors
as $T_\theta X$ for some bounded linear operator $X$ on `TauCeti.HardySpace`. -/
theorem innerModelSpace_mem_operatorLat_iff_exists_adjoint_comp_toeplitz
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ)
    {φ : ℂ → ℂ} (hφdiff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφmaps : Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1)) :
    innerModelSpace θ ∈ operatorLat (TauCeti.HardySpace.compositionOp φ hφdiff hφmaps) ↔
      ∃ X : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace,
        (TauCeti.HardySpace.compositionOp φ hφdiff hφmaps).adjoint ∘L TauCeti.toeplitz θ =
          TauCeti.toeplitz θ ∘L X := by
  let Cφ := TauCeti.HardySpace.compositionOp φ hφdiff hφmaps
  rw [innerModelSpace_mem_operatorLat_iff_beurlingSubspace_adjoint hθ Cφ,
    mem_operatorLat_iff, and_iff_right (isClosed_beurlingSubspace hθ)]
  have hrange : (∀ x ∈ beurlingSubspace θ, Cφ.adjoint x ∈ beurlingSubspace θ) ↔
      (Cφ.adjoint ∘L TauCeti.toeplitz θ).range ≤ (TauCeti.toeplitz θ).range := by
    rw [beurlingSubspace_def]
    constructor
    · rintro hinv _ ⟨f, rfl⟩; exact hinv (TauCeti.toeplitz θ f) ⟨f, rfl⟩
    · rintro hle _ ⟨f, rfl⟩; exact hle ⟨f, rfl⟩
  rw [hrange, ContinuousLinearMap.range_le_iff_exists_comp_eq]
  exact exists_congr fun _ ↦ eq_comm

/-- Disk-function multiplication form of the Douglas factorization criterion:
$\mathcal{Q}_\theta \in \mathrm{Lat}\, C_\varphi$ if and only if there exists a bounded linear
operator $X$ on `TauCeti.HardySpace` such that $(C_\varphi^* (T_\theta f))(z) =
\theta(z) (X f)(z)$ for all $f \in H^2(\mathbb{D})$ and $z \in B(0, 1)$. -/
theorem innerModelSpace_mem_operatorLat_iff_exists_mul_clm
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ)
    {φ : ℂ → ℂ} (hφdiff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφmaps : Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1)) :
    innerModelSpace θ ∈ operatorLat (TauCeti.HardySpace.compositionOp φ hφdiff hφmaps) ↔
      ∃ X : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace,
        ∀ (f : TauCeti.HardySpace), ∀ z ∈ Metric.ball (0 : ℂ) 1,
          ((TauCeti.HardySpace.compositionOp φ hφdiff hφmaps).adjoint
            (TauCeti.toeplitz θ f)).diskFunction z =
            innerDiskFunction θ z * (X f).diskFunction z := by
  rw [innerModelSpace_mem_operatorLat_iff_exists_adjoint_comp_toeplitz hθ hφdiff hφmaps]
  refine exists_congr fun X ↦ ?_
  rw [ContinuousLinearMap.ext_iff]
  refine forall_congr' fun f ↦ ⟨fun h z hz ↦ ?_, fun h ↦ ext_diskFunction fun z hz ↦ ?_⟩
  · simp only [ContinuousLinearMap.comp_apply] at h
    rw [h, diskFunction_toeplitz_eq_innerDiskFunction_mul hθ.mem_hardyMultiplierAlgebra (X f) hz]
  · simp only [ContinuousLinearMap.comp_apply]
    rw [h z hz,
      diskFunction_toeplitz_eq_innerDiskFunction_mul hθ.mem_hardyMultiplierAlgebra (X f) hz]

/-- Quotient-operator characterization of model-space invariance: $\mathcal{Q}_\theta$ is
invariant under $C_\varphi$ if and only if $f \mapsto \theta^{-1} C_\varphi^* (T_\theta f)$
extends to a bounded linear operator $X$ on `TauCeti.HardySpace`. -/
theorem innerModelSpace_mem_operatorLat_iff_exists_quotient_clm
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ)
    {φ : ℂ → ℂ} (hφdiff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφmaps : Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1)) :
    innerModelSpace θ ∈ operatorLat (TauCeti.HardySpace.compositionOp φ hφdiff hφmaps) ↔
      ∃ X : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace,
        ∀ (f : TauCeti.HardySpace), ∀ z ∈ Metric.ball (0 : ℂ) 1,
          innerDiskFunction θ z ≠ 0 →
            (X f).diskFunction z =
              ((TauCeti.HardySpace.compositionOp φ hφdiff hφmaps).adjoint
                (TauCeti.toeplitz θ f)).diskFunction z / innerDiskFunction θ z := by
  rw [innerModelSpace_mem_operatorLat_iff_exists_mul_clm hθ hφdiff hφmaps]
  refine exists_congr fun X ↦ forall_congr' fun f ↦ ?_
  have hiff := hasHolomorphicQuotientIn_iff_eq_div_off_zeros
    (P := fun ψ ↦ ψ = (X f).diskFunction)
    (F := ((TauCeti.HardySpace.compositionOp φ hφdiff hφmaps).adjoint
      (TauCeti.toeplitz θ f)).diskFunction)
    (G := innerDiskFunction θ)
    ((TauCeti.HardySpace.compositionOp φ hφdiff hφmaps).adjoint
      (TauCeti.toeplitz θ f)).differentiableOn_diskFunction.continuousOn
    (analyticOnNhd_innerDiskFunction θ) (exists_mem_ball_innerDiskFunction_ne_zero hθ)
    (fun _ hψ ↦ hψ ▸ (X f).differentiableOn_diskFunction.continuousOn)
  refine ⟨fun hmul z hz hθz ↦ by rw [hmul z hz, mul_div_cancel_left₀ _ hθz], fun hdiv ↦ ?_⟩
  obtain ⟨_, rfl, hmul⟩ := hasHolomorphicQuotientIn_iff.mp (hiff.mpr ⟨_, rfl, hdiv⟩)
  exact hmul

end DouglasAndQuotientCLM

/-! ### Cowen's Adjoint Formula for Linear Fractional Composition Operators -/

section CowenAdjoint

/-- The Cowen dual linear fractional symbol
$\sigma(z) = (\overline{a} z - \overline{c}) / (-\overline{b} z + \overline{d})$ associated to
$\varphi(z) = (a z + b) / (c z + d)$. -/
def cowenDualMap (a b c d : ℂ) : ℂ → ℂ :=
  linearFractionalMap (starRingEnd ℂ a) (-starRingEnd ℂ c) (-starRingEnd ℂ b) (starRingEnd ℂ d)

/-- Explicit definition of `Papers.arxiv_2108_05729.cowenDualMap` in terms of
`Papers.arxiv_2108_05729.linearFractionalMap`. -/
theorem cowenDualMap_def (a b c d : ℂ) :
    cowenDualMap a b c d =
      linearFractionalMap (starRingEnd ℂ a) (-starRingEnd ℂ c)
        (-starRingEnd ℂ b) (starRingEnd ℂ d) := (rfl)

@[simp, grind =]
theorem cowenDualMap_apply (a b c d z : ℂ) :
    cowenDualMap a b c d z =
      (starRingEnd ℂ a * z - starRingEnd ℂ c) / (-starRingEnd ℂ b * z + starRingEnd ℂ d) := by
  rw [cowenDualMap_def, linearFractionalMap_apply, sub_eq_add_neg, neg_mul]

private lemma det_cowenDualMap_eq (a b c d : ℂ) :
    starRingEnd ℂ a * starRingEnd ℂ d - (-starRingEnd ℂ c) * (-starRingEnd ℂ b) =
      starRingEnd ℂ (a * d - b * c) := by
  rw [map_sub, map_mul, map_mul]; ring

private lemma det_cowenDualMap_ne_zero {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) :
    starRingEnd ℂ a * starRingEnd ℂ d - (-starRingEnd ℂ c) * (-starRingEnd ℂ b) ≠ 0 := by
  rw [det_cowenDualMap_eq, map_ne_zero]; exact hdet

private lemma norm_sq_sub_det_sq_primal (a b c d : ℂ) :
    ‖b * starRingEnd ℂ d - a * starRingEnd ℂ c‖ ^ 2 - ‖a * d - b * c‖ ^ 2 =
      (‖d‖ ^ 2 - ‖c‖ ^ 2) * (‖b‖ ^ 2 - ‖a‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

private lemma norm_sq_sub_det_sq_dual (a b c d : ℂ) :
    ‖starRingEnd ℂ a * b - starRingEnd ℂ c * d‖ ^ 2 - ‖a * d - b * c‖ ^ 2 =
      (‖d‖ ^ 2 - ‖b‖ ^ 2) * (‖c‖ ^ 2 - ‖a‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

/-- If $\varphi(z) = (a z + b) / (c z + d)$ ($a d - b c \ne 0$) maps $B(0, 1)$ into $B(0, 1)$,
then its Cowen dual $\sigma(z) = (\overline{a} z - \overline{c}) / (-\overline{b} z +
\overline{d})$ also maps $B(0, 1)$ into $B(0, 1)$. -/
theorem cowenDualMap_mapsTo_ball {a b c d : ℂ} (hdet : a * d - b * c ≠ 0)
    (hmaps : Set.MapsTo (linearFractionalMap a b c d) (Metric.ball (0 : ℂ) 1)
      (Metric.ball (0 : ℂ) 1)) :
    Set.MapsTo (cowenDualMap a b c d) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
  have hineq := (mapsTo_linearFractionalMap_ball_iff hdet).mp hmaps
  rw [cowenDualMap_def, mapsTo_linearFractionalMap_ball_iff (det_cowenDualMap_ne_zero hdet)]
  have htarget_eq :
      ‖(-starRingEnd ℂ c) * starRingEnd ℂ (starRingEnd ℂ d) -
          starRingEnd ℂ a * starRingEnd ℂ (-starRingEnd ℂ b)‖ +
        ‖starRingEnd ℂ a * starRingEnd ℂ d - (-starRingEnd ℂ c) * (-starRingEnd ℂ b)‖ =
      ‖starRingEnd ℂ a * b - starRingEnd ℂ c * d‖ + ‖a * d - b * c‖ := by
    rw [det_cowenDualMap_eq, Complex.norm_conj, map_neg]
    simp only [RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [show (-starRingEnd ℂ c) * d - starRingEnd ℂ a * (-b) =
      starRingEnd ℂ a * b - starRingEnd ℂ c * d by ring]
  rw [htarget_eq, Complex.norm_conj, norm_neg, Complex.norm_conj]
  set u := ‖a‖; set v := ‖b‖; set w := ‖c‖; set t := ‖d‖; set δ := ‖a * d - b * c‖
  set P := b * starRingEnd ℂ d - a * starRingEnd ℂ c
  set Q := starRingEnd ℂ a * b - starRingEnd ℂ c * d
  set K := t ^ 2 + u ^ 2 - v ^ 2 - w ^ 2 - 2 * δ
  have hδ_pos : 0 < δ := norm_pos_iff.mpr hdet
  have htw_ge : δ ≤ t ^ 2 - w ^ 2 := by linarith [norm_nonneg P]
  have hP_sq : ‖P‖ ^ 2 ≤ (t ^ 2 - w ^ 2 - δ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg P) (by linarith) 2
  have hid1 : (t ^ 2 - w ^ 2 - δ) ^ 2 - ‖P‖ ^ 2 = (t ^ 2 - w ^ 2) * K := by
    linear_combination -(norm_sq_sub_det_sq_primal a b c d)
  have hK_nonneg : 0 ≤ K :=
    nonneg_of_mul_nonneg_right (by linarith) (hδ_pos.trans_le htw_ge)
  have hut_sq : u ^ 2 * t ^ 2 ≤ (δ + v * w) ^ 2 := by
    have hrev : ‖a * d‖ - ‖b * c‖ ≤ ‖a * d - b * c‖ := norm_sub_norm_le (a * d) (b * c)
    rw [norm_mul, norm_mul] at hrev
    nlinarith [pow_le_pow_left₀ (mul_nonneg (norm_nonneg a) (norm_nonneg d))
      (show u * t ≤ δ + v * w by linarith) 2]
  have hfactor : ((δ + v * w) ^ 2 - u ^ 2 * t ^ 2) + t ^ 2 * K + δ * (v - w) ^ 2 =
      (δ - (t ^ 2 - v ^ 2)) * (δ - (t ^ 2 - w ^ 2)) := by ring
  have htv_ge : δ ≤ t ^ 2 - v ^ 2 := by
    have ht2K : 0 ≤ t ^ 2 * K := mul_nonneg (sq_nonneg t) hK_nonneg
    have hvw_sq : 0 ≤ (v - w) ^ 2 := sq_nonneg (v - w)
    rcases htw_ge.lt_or_eq with htw_gt | htw_eq
    · by_contra! htv_lt
      nlinarith [mul_neg_of_pos_of_neg (show 0 < δ - (t ^ 2 - v ^ 2) by linarith)
        (show δ - (t ^ 2 - w ^ 2) < 0 by linarith)]
    · have hvw_zero : δ * (v - w) ^ 2 ≤ 0 := by
        rw [← htw_eq, sub_self, mul_zero] at hfactor; linarith
      have hv_eq_w : v = w := sub_eq_zero.mp <| sq_eq_zero_iff.mp <|
        le_antisymm (nonpos_of_mul_nonpos_right hvw_zero hδ_pos) hvw_sq
      rw [hv_eq_w, ← htw_eq]
  have hid2 : (t ^ 2 - v ^ 2 - δ) ^ 2 - ‖Q‖ ^ 2 = (t ^ 2 - v ^ 2) * K := by
    linear_combination -(norm_sq_sub_det_sq_dual a b c d)
  have hQ_sq : ‖Q‖ ^ 2 ≤ (t ^ 2 - v ^ 2 - δ) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ t ^ 2 - v ^ 2 by linarith) hK_nonneg]
  nlinarith [norm_nonneg Q, sq_nonneg (t ^ 2 - v ^ 2 - δ - ‖Q‖)]

/-- The Cowen dual $\sigma$ of a nondegenerate linear fractional self-map of $B(0, 1)$ has no poles
on $\overline{B}(0, 1)$. -/
theorem denom_cowenDualMap_ne_zero {a b c d : ℂ} (hdet : a * d - b * c ≠ 0)
    (hmaps : Set.MapsTo (linearFractionalMap a b c d) (Metric.ball (0 : ℂ) 1)
      (Metric.ball (0 : ℂ) 1)) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1, -starRingEnd ℂ b * z + starRingEnd ℂ d ≠ 0 :=
  denom_ne_zero_of_mapsTo_linearFractionalMap_ball (det_cowenDualMap_ne_zero hdet)
    (cowenDualMap_mapsTo_ball hdet hmaps)

/-- The Cowen dual $\sigma$ of a nondegenerate linear fractional self-map of $B(0, 1)$ is
complex-differentiable on $B(0, 1)$. -/
theorem cowenDualMap_differentiableOn {a b c d : ℂ} (hdet : a * d - b * c ≠ 0)
    (hmaps : Set.MapsTo (linearFractionalMap a b c d) (Metric.ball (0 : ℂ) 1)
      (Metric.ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (cowenDualMap a b c d) (Metric.ball (0 : ℂ) 1) :=
  differentiableOn_linearFractionalMap_of_mapsTo_ball (det_cowenDualMap_ne_zero hdet)
    (cowenDualMap_mapsTo_ball hdet hmaps)

private lemma isBoundedHolomorphicOn_inv_denom_cowenDualMap {a b c d : ℂ}
    (hdet : a * d - b * c ≠ 0)
    (hmaps : Set.MapsTo (linearFractionalMap a b c d) (Metric.ball (0 : ℂ) 1)
      (Metric.ball (0 : ℂ) 1)) :
    Complex.IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1)
      (fun z ↦ (-starRingEnd ℂ b * z + starRingEnd ℂ d)⁻¹) := by
  have hden := denom_cowenDualMap_ne_zero hdet hmaps
  have hdiff : DifferentiableOn ℂ (fun z ↦ (-starRingEnd ℂ b * z + starRingEnd ℂ d)⁻¹)
      (Metric.ball (0 : ℂ) 1) :=
    (((differentiableOn_const _).mul differentiableOn_id).add (differentiableOn_const _)).inv
      fun z hz ↦ hden z (ball_subset_closedBall hz)
  have hcont : ContinuousOn (fun z ↦ (-starRingEnd ℂ b * z + starRingEnd ℂ d)⁻¹)
      (Metric.closedBall (0 : ℂ) 1) :=
    ((continuousOn_const.mul continuousOn_id).add continuousOn_const).inv₀ hden
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont
  exact Complex.isBoundedHolomorphicOn_iff.mpr ⟨hdiff, max M 0, le_max_right M 0,
    fun z hz ↦ (hM z (ball_subset_closedBall hz)).trans (le_max_left M 0)⟩

/-- The bounded analytic multiplier $g \in H^\infty(\mathbb{T})$ with disk function
$g(z) = (-\overline{b} z + \overline{d})^{-1}$ on $B(0, 1)$ in Cowen's adjoint formula. -/
def cowenAuxG (a b c d : ℂ) (hdet : a * d - b * c ≠ 0)
    (hmaps : Set.MapsTo (linearFractionalMap a b c d) (Metric.ball (0 : ℂ) 1)
      (Metric.ball (0 : ℂ) 1)) :
    Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
  (isBoundedHolomorphicOn_ball_iff_exists_multiplier.mp
    (isBoundedHolomorphicOn_inv_denom_cowenDualMap hdet hmaps)).choose

/-- `cowenAuxG a b c d hdet hmaps` belongs to $H^\infty(\mathbb{T})$. -/
theorem cowenAuxG_mem_hardyMultiplierAlgebra {a b c d : ℂ} (hdet : a * d - b * c ≠ 0)
    (hmaps : Set.MapsTo (linearFractionalMap a b c d) (Metric.ball (0 : ℂ) 1)
      (Metric.ball (0 : ℂ) 1)) :
    cowenAuxG a b c d hdet hmaps ∈ TauCeti.hardyMultiplierAlgebra :=
  (isBoundedHolomorphicOn_ball_iff_exists_multiplier.mp
    (isBoundedHolomorphicOn_inv_denom_cowenDualMap hdet hmaps)).choose_spec.1

/-- On $B(0, 1)$, the disk function of `cowenAuxG a b c d hdet hmaps` is
$z \mapsto (-\overline{b} z + \overline{d})^{-1}$. -/
theorem innerDiskFunction_cowenAuxG {a b c d : ℂ} (hdet : a * d - b * c ≠ 0)
    (hmaps : Set.MapsTo (linearFractionalMap a b c d) (Metric.ball (0 : ℂ) 1)
      (Metric.ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    innerDiskFunction (cowenAuxG a b c d hdet hmaps) z =
      (-starRingEnd ℂ b * z + starRingEnd ℂ d)⁻¹ :=
  (isBoundedHolomorphicOn_ball_iff_exists_multiplier.mp
    (isBoundedHolomorphicOn_inv_denom_cowenDualMap hdet hmaps)).choose_spec.2 hz

/-- The affine analytic multiplier $h = d \cdot 1 + c \cdot e_1 \in H^\infty(\mathbb{T})$ with disk
function $h(z) = c z + d$ on $B(0, 1)$ in Cowen's adjoint formula. -/
def cowenAuxH (c d : ℂ) : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
  d • 1 + c • fourierLp (T := 1) ∞ 1

/-- Explicit definition of `Papers.arxiv_2108_05729.cowenAuxH`. -/
theorem cowenAuxH_def (c d : ℂ) : cowenAuxH c d = d • 1 + c • fourierLp (T := 1) ∞ 1 := (rfl)

/-- `cowenAuxH c d` belongs to $H^\infty(\mathbb{T})$. -/
theorem cowenAuxH_mem_hardyMultiplierAlgebra (c d : ℂ) :
    cowenAuxH c d ∈ TauCeti.hardyMultiplierAlgebra :=
  Subalgebra.add_mem _ (Subalgebra.smul_mem _ (one_mem _) d)
    (Subalgebra.smul_mem _ ((TauCeti.fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr zero_le_one) c)

/-- On $B(0, 1)$, the disk function of `cowenAuxH c d` is $z \mapsto c z + d$. -/
theorem innerDiskFunction_cowenAuxH (c d : ℂ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    innerDiskFunction (cowenAuxH c d) z = c * z + d := by
  rw [cowenAuxH_def, innerDiskFunction_add _ _ hz, innerDiskFunction_smul, innerDiskFunction_one,
    innerDiskFunction_smul, innerDiskFunction_fourierLp_one]; ring

private lemma adjoint_toeplitz_cowenAuxH (c d : ℂ) :
    (TauCeti.toeplitz (cowenAuxH c d)).adjoint =
      starRingEnd ℂ d • ContinuousLinearMap.id ℂ TauCeti.HardySpace +
        starRingEnd ℂ c • TauCeti.hardyBackwardShift := by
  have htoe : TauCeti.toeplitz (cowenAuxH c d) =
      d • ContinuousLinearMap.id ℂ TauCeti.HardySpace + c • TauCeti.hardyShift := by
    rw [cowenAuxH_def, map_add, map_smul, map_smul, toeplitz_one, ← TauCeti.hardyShift_def]
  rw [htoe, map_add, map_smulₛₗ, map_smulₛₗ, ContinuousLinearMap.adjoint_id,
    ← TauCeti.hardyBackwardShift_def]

/-- **Cowen's Adjoint Formula** (general nonzero-determinant form): for any linear fractional
self-map $\varphi(z) = (a z + b) / (c z + d)$ of $B(0, 1)$ with $a d - b c \ne 0$,
$C_\varphi^* = T_g C_\sigma T_h^*$ on `TauCeti.HardySpace`. -/
theorem adjoint_compositionOp_linearFractionalMap_of_ne_zero {a b c d : ℂ}
    (hdet : a * d - b * c ≠ 0)
    (hmaps : Set.MapsTo (linearFractionalMap a b c d) (Metric.ball (0 : ℂ) 1)
      (Metric.ball (0 : ℂ) 1)) :
    (TauCeti.HardySpace.compositionOp (linearFractionalMap a b c d)
      (differentiableOn_linearFractionalMap_of_mapsTo_ball hdet hmaps) hmaps).adjoint =
      TauCeti.toeplitz (cowenAuxG a b c d hdet hmaps) ∘L
        TauCeti.HardySpace.compositionOp (cowenDualMap a b c d)
          (cowenDualMap_differentiableOn hdet hmaps) (cowenDualMap_mapsTo_ball hdet hmaps) ∘L
        (TauCeti.toeplitz (cowenAuxH c d)).adjoint := by
  refine eq_of_forall_reproducingKernel _ _ fun w ↦ ext_diskFunction fun z hz ↦ ?_
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hσz_mem := cowenDualMap_mapsTo_ball hdet hmaps hz
  rw [TauCeti.HardySpace.adjoint_compositionOp_reproducingKernel,
    TauCeti.HardySpace.diskFunction_reproducingKernel _ hz1,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    adjoint_toeplitz_reproducingKernel_eq (cowenAuxH_mem_hardyMultiplierAlgebra c d) w,
    innerDiskFunction_cowenAuxH c d w.2, map_smul, map_smul, TauCeti.HardySpace.diskFunction_smul,
    diskFunction_toeplitz_eq_innerDiskFunction_mul
      (cowenAuxG_mem_hardyMultiplierAlgebra hdet hmaps) _ hz,
    innerDiskFunction_cowenAuxG hdet hmaps hz,
    TauCeti.HardySpace.diskFunction_compositionOp _ _ _ hz,
    TauCeti.HardySpace.diskFunction_reproducingKernel w (mem_ball_zero_iff.mp hσz_mem),
    Subtype.coe_mk, linearFractionalMap_apply, cowenDualMap_apply]
  have hden_wc : starRingEnd ℂ (c * (w : ℂ) + d) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr <|
    denom_ne_zero_of_mapsTo_linearFractionalMap_ball hdet hmaps w (ball_subset_closedBall w.2)
  have hden_z := denom_cowenDualMap_ne_zero hdet hmaps z (ball_subset_closedBall hz)
  let D : ℂ := (-starRingEnd ℂ b * z + starRingEnd ℂ d) -
    starRingEnd ℂ (w : ℂ) * (starRingEnd ℂ a * z - starRingEnd ℂ c)
  have hlhs : 1 - starRingEnd ℂ ((a * (w : ℂ) + b) / (c * (w : ℂ) + d)) * z =
      D / starRingEnd ℂ (c * (w : ℂ) + d) := by
    rw [map_div₀, div_mul_eq_mul_div, one_sub_div hden_wc]
    congr 1; simp only [D, map_add, map_mul]; ring
  have hrhs : (-starRingEnd ℂ b * z + starRingEnd ℂ d) *
      (1 - starRingEnd ℂ (w : ℂ) *
        ((starRingEnd ℂ a * z - starRingEnd ℂ c) / (-starRingEnd ℂ b * z + starRingEnd ℂ d))) =
      D := by
    rw [mul_div_assoc', one_sub_div hden_z, mul_div_cancel₀ _ hden_z]
  rw [hlhs, inv_div, ← mul_inv, hrhs, div_eq_mul_inv]

/-- **Cowen's Adjoint Formula**: for a linear fractional self-map
$\varphi(z) = (a z + b) / (c z + d)$ of $B(0, 1)$ normalized by $a d - b c = 1$,
$C_\varphi^* = T_g C_\sigma T_h^*$ on `TauCeti.HardySpace`. -/
theorem adjoint_compositionOp_linearFractionalMap {a b c d : ℂ} (hdet : a * d - b * c = 1)
    (hmaps : Set.MapsTo (linearFractionalMap a b c d) (Metric.ball (0 : ℂ) 1)
      (Metric.ball (0 : ℂ) 1)) :
    (TauCeti.HardySpace.compositionOp (linearFractionalMap a b c d)
      (differentiableOn_linearFractionalMap_of_mapsTo_ball
        (by rw [hdet]; exact one_ne_zero) hmaps) hmaps).adjoint =
      TauCeti.toeplitz (cowenAuxG a b c d (by rw [hdet]; exact one_ne_zero) hmaps) ∘L
        TauCeti.HardySpace.compositionOp (cowenDualMap a b c d)
          (cowenDualMap_differentiableOn (by rw [hdet]; exact one_ne_zero) hmaps)
          (cowenDualMap_mapsTo_ball (by rw [hdet]; exact one_ne_zero) hmaps) ∘L
        (TauCeti.toeplitz (cowenAuxH c d)).adjoint :=
  adjoint_compositionOp_linearFractionalMap_of_ne_zero (by rw [hdet]; exact one_ne_zero) hmaps

end CowenAdjoint

/-! ### Constant Composition Symbols -/

section ConstantSymbol

/-- The composition operator $C_c$ induced by a constant map $z \mapsto c \in B(0, 1)$ sends every
$f \in H^2(\mathbb{D})$ to $f(c) e_0$. -/
theorem compositionOp_const_apply {c : ℂ} (hc : c ∈ Metric.ball (0 : ℂ) 1)
    (f : TauCeti.HardySpace) :
    TauCeti.HardySpace.compositionOp (fun _ ↦ c) (differentiableOn_const c) (fun _ _ ↦ hc) f =
      f.diskFunction c • TauCeti.hardyBasis 0 :=
  ext_diskFunction fun _ hz ↦ by
    rw [TauCeti.HardySpace.diskFunction_compositionOp (differentiableOn_const c)
      (fun _ _ ↦ hc) f hz, TauCeti.HardySpace.diskFunction_smul,
      TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero, mul_one]

/-- For an inner multiplier $\theta$ and a constant symbol $c \in B(0, 1)$, the model space
$\mathcal{Q}_\theta$ is invariant under $C_c$ if and only if $\theta(0) = 0$ or
$\mathcal{Q}_\theta = \{0\}$ (the latter occurring precisely when $\theta$ is a unimodular
constant). -/
theorem innerModelSpace_mem_operatorLat_compositionOp_const_iff
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ)
    {c : ℂ} (hc : c ∈ Metric.ball (0 : ℂ) 1) :
    innerModelSpace θ ∈
      operatorLat (TauCeti.HardySpace.compositionOp (fun _ ↦ c) (differentiableOn_const c)
        (fun _ _ ↦ hc)) ↔
      innerDiskFunction θ 0 = 0 ∨ innerModelSpace θ = ⊥ := by
  constructor
  · intro hlat
    by_cases hex : ∃ f ∈ innerModelSpace θ, f.diskFunction c ≠ 0
    · left
      obtain ⟨f, hf, hfc⟩ := hex
      have hmem := (mem_operatorLat_iff.mp hlat).2 f hf
      rw [compositionOp_const_apply hc f] at hmem
      exact (hardyBasis_zero_mem_innerModelSpace_iff hθ).mp <| by
        simpa only [inv_smul_smul₀ hfc] using (innerModelSpace θ).smul_mem (f.diskFunction c)⁻¹ hmem
    · right
      push Not at hex
      let wc : Metric.ball (0 : ℂ) 1 := ⟨c, hc⟩
      have hker_orth : TauCeti.HardySpace.reproducingKernel wc ∈ (innerModelSpace θ)ᗮ := by
        rw [Submodule.mem_orthogonal]; intro f hf
        rw [← inner_conj_symm, TauCeti.HardySpace.inner_reproducingKernel, hex f hf, map_zero]
      rw [orthogonal_innerModelSpace hθ] at hker_orth
      obtain ⟨g, hg⟩ := mem_beurlingSubspace_iff.mp hker_orth
      have hgnorm : ‖g‖ = ‖TauCeti.HardySpace.reproducingKernel wc‖ := by
        rw [← TauCeti.norm_toeplitz_apply_eq_of_isInnerMultiplier hθ g, hg]
      have hc1 : ‖c‖ < 1 := mem_ball_zero_iff.mp hc
      have hpos : 0 < 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
      have hinv_pos : 0 < (1 - ‖c‖ ^ 2)⁻¹ := inv_pos.mpr hpos
      have hprod_norm : ‖innerDiskFunction θ c‖ * ‖g.diskFunction c‖ = (1 - ‖c‖ ^ 2)⁻¹ := by
        have h := congrArg (fun u : TauCeti.HardySpace ↦ ‖u.diskFunction c‖) hg
        rwa [diskFunction_toeplitz_eq_innerDiskFunction_mul hθ.mem_hardyMultiplierAlgebra g hc,
          TauCeti.HardySpace.diskFunction_reproducingKernel wc hc1, norm_mul, norm_inv,
          Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos] at h
      have hgc_le : ‖g.diskFunction c‖ ≤ (1 - ‖c‖ ^ 2)⁻¹ :=
        calc ‖g.diskFunction c‖
            = ‖⟪TauCeti.HardySpace.reproducingKernel wc, g⟫_ℂ‖ := by
              rw [TauCeti.HardySpace.inner_reproducingKernel]
          _ ≤ ‖TauCeti.HardySpace.reproducingKernel wc‖ * ‖g‖ := norm_inner_le_norm _ _
          _ = ‖TauCeti.HardySpace.reproducingKernel wc‖ ^ 2 := by rw [hgnorm, sq]
          _ = (1 - ‖c‖ ^ 2)⁻¹ := TauCeti.HardySpace.norm_reproducingKernel_sq wc
      have hθc_eq : ‖innerDiskFunction θ c‖ = 1 := by
        nlinarith [norm_innerDiskFunction_le_one hθ hc, norm_nonneg (innerDiskFunction θ c),
          norm_nonneg (g.diskFunction c)]
      exact (innerModelSpace_eq_bot_iff hθ).mpr
        (eq_circle_smul_one_of_norm_innerDiskFunction_eq_one hθ hc hθc_eq)
  · rintro (hθ0 | hbot)
    · refine mem_operatorLat_iff.mpr ⟨isClosed_innerModelSpace θ, fun f _ ↦ ?_⟩
      rw [compositionOp_const_apply hc f]
      exact (innerModelSpace θ).smul_mem _ ((hardyBasis_zero_mem_innerModelSpace_iff hθ).mpr hθ0)
    · rw [hbot]; exact bot_mem_operatorLat _

/-- For a nontrivial inner model space $\mathcal{Q}_\theta \ne \{0\}$ and any constant symbol
$c \in B(0, 1)$, $\mathcal{Q}_\theta \in \mathrm{Lat}\, C_c$ if and only if $\theta(0) = 0$. -/
theorem innerModelSpace_mem_operatorLat_compositionOp_const_iff_of_ne_bot
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ)
    (hne : innerModelSpace θ ≠ ⊥) {c : ℂ} (hc : c ∈ Metric.ball (0 : ℂ) 1) :
    innerModelSpace θ ∈
      operatorLat (TauCeti.HardySpace.compositionOp (fun _ ↦ c) (differentiableOn_const c)
        (fun _ _ ↦ hc)) ↔ innerDiskFunction θ 0 = 0 := by
  rw [innerModelSpace_mem_operatorLat_compositionOp_const_iff hθ hc, or_iff_left hne]

end ConstantSymbol

/-! ### Nonconstant Affine Self-Maps -/

section AffineSymbol

/-- The dual linear fractional symbol $\sigma(z) = \overline{a} z / (1 - \overline{b} z)$
associated to an affine map $\varphi(z) = a z + b$. -/
def affineDualMap (a b z : ℂ) : ℂ := (starRingEnd ℂ a * z) / (1 - starRingEnd ℂ b * z)

/-- Explicit function-level formula for `Papers.arxiv_2108_05729.affineDualMap`. -/
theorem affineDualMap_def (a b : ℂ) :
    affineDualMap a b = fun z ↦ (starRingEnd ℂ a * z) / (1 - starRingEnd ℂ b * z) := (rfl)

@[simp, grind =]
theorem affineDualMap_apply (a b z : ℂ) :
    affineDualMap a b z = (starRingEnd ℂ a * z) / (1 - starRingEnd ℂ b * z) := (rfl)

/-- `affineDualMap a b` coincides with `cowenDualMap a b 0 1`. -/
theorem affineDualMap_eq_cowenDualMap (a b : ℂ) : affineDualMap a b = cowenDualMap a b 0 1 := by
  ext z; rw [affineDualMap_apply, cowenDualMap_apply, map_zero, map_one, sub_zero]; ring

private lemma mapsTo_linearFractionalMap_of_affine {a b : ℂ}
    (hmaps : Set.MapsTo (fun z ↦ a * z + b) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    Set.MapsTo (linearFractionalMap a b 0 1) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
  fun _ hz ↦ by simpa only [linearFractionalMap_apply, zero_mul, zero_add, div_one] using hmaps hz

/-- If a nonconstant affine map $\varphi(z) = a z + b$ ($a \ne 0$) maps $B(0, 1)$ into $B(0, 1)$,
then its dual symbol $\sigma(z) = \overline{a} z / (1 - \overline{b} z)$ also maps $B(0, 1)$ into
$B(0, 1)$. -/
theorem affineDualMap_mapsTo_ball {a b : ℂ} (ha : a ≠ 0)
    (hmaps : Set.MapsTo (fun z ↦ a * z + b) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    Set.MapsTo (affineDualMap a b) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
  rw [affineDualMap_eq_cowenDualMap]
  exact cowenDualMap_mapsTo_ball (by simpa using ha) (mapsTo_linearFractionalMap_of_affine hmaps)

/-- If a nonconstant affine map $\varphi(z) = a z + b$ ($a \ne 0$) maps $B(0, 1)$ into $B(0, 1)$,
then $\sigma(z) = \overline{a} z / (1 - \overline{b} z)$ is complex-differentiable on $B(0, 1)$. -/
theorem affineDualMap_differentiableOn {a b : ℂ} (ha : a ≠ 0)
    (hmaps : Set.MapsTo (fun z ↦ a * z + b) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (affineDualMap a b) (Metric.ball (0 : ℂ) 1) := by
  rw [affineDualMap_eq_cowenDualMap]
  exact cowenDualMap_differentiableOn (by simpa using ha)
    (mapsTo_linearFractionalMap_of_affine hmaps)

private lemma adjoint_compositionOp_affine {a b : ℂ} (ha : a ≠ 0)
    (hmaps : Set.MapsTo (fun z ↦ a * z + b) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    (TauCeti.HardySpace.compositionOp (fun z ↦ a * z + b)
      (((differentiableOn_const a).mul differentiableOn_id).add (differentiableOn_const b))
      hmaps).adjoint =
      TauCeti.toeplitz
        (cowenAuxG a b 0 1 (by simpa using ha) (mapsTo_linearFractionalMap_of_affine hmaps)) ∘L
        TauCeti.HardySpace.compositionOp (affineDualMap a b)
          (affineDualMap_differentiableOn ha hmaps) (affineDualMap_mapsTo_ball ha hmaps) := by
  have hdet : a * 1 - b * 0 ≠ 0 := by simpa using ha
  have hmaps' := mapsTo_linearFractionalMap_of_affine hmaps
  have hcongr : TauCeti.HardySpace.compositionOp (fun z ↦ a * z + b)
      (((differentiableOn_const a).mul differentiableOn_id).add (differentiableOn_const b)) hmaps =
      TauCeti.HardySpace.compositionOp (linearFractionalMap a b 0 1)
        (differentiableOn_linearFractionalMap_of_mapsTo_ball hdet hmaps') hmaps' :=
    TauCeti.HardySpace.compositionOp_congr _ _ _ _ fun _ _ ↦ by simp
  have hσ_congr : TauCeti.HardySpace.compositionOp (cowenDualMap a b 0 1)
      (cowenDualMap_differentiableOn hdet hmaps') (cowenDualMap_mapsTo_ball hdet hmaps') =
      TauCeti.HardySpace.compositionOp (affineDualMap a b)
        (affineDualMap_differentiableOn ha hmaps) (affineDualMap_mapsTo_ball ha hmaps) :=
    TauCeti.HardySpace.compositionOp_congr _ _ _ _ fun _ _ ↦ by rw [← affineDualMap_eq_cowenDualMap]
  have hh : (TauCeti.toeplitz (cowenAuxH 0 1)).adjoint =
      ContinuousLinearMap.id ℂ TauCeti.HardySpace := by
    have hc01 : cowenAuxH 0 1 = 1 := by rw [cowenAuxH_def, one_smul, zero_smul, add_zero]
    rw [hc01, toeplitz_one, ContinuousLinearMap.adjoint_id]
  rw [hcongr, adjoint_compositionOp_linearFractionalMap_of_ne_zero hdet hmaps', hh,
    ContinuousLinearMap.comp_id, hσ_congr]

/-- For an inner multiplier $\theta$ and a nonconstant affine self-map $\varphi(z) = a z + b$
($a \ne 0$) of $B(0, 1)$ with dual symbol $\sigma(z) = \overline{a} z / (1 - \overline{b} z)$, the
following are equivalent:
1. $\mathcal{Q}_\theta \in \mathrm{Lat}\, C_\varphi$;
2. $(\theta \circ \sigma) / \theta \in H^2(\mathbb{D})$;
3. $(\theta \circ \sigma) / \theta \in H^\infty(\mathbb{D})$;
4. $\theta H^2(\mathbb{D}) \in \mathrm{Lat}\, C_\sigma$. -/
theorem innerModelSpace_mem_operatorLat_affine_tfae
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ)
    {a b : ℂ} (ha : a ≠ 0)
    (hmaps : Set.MapsTo (fun z ↦ a * z + b) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    List.TFAE
      [ innerModelSpace θ ∈ operatorLat
          (TauCeti.HardySpace.compositionOp (fun z ↦ a * z + b)
            (((differentiableOn_const a).mul differentiableOn_id).add (differentiableOn_const b))
            hmaps),
        HasHolomorphicQuotientIn IsHardyTwoOnDisk
          (innerDiskFunction θ ∘ affineDualMap a b) (innerDiskFunction θ),
        HasHolomorphicQuotientIn (Complex.IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1))
          (innerDiskFunction θ ∘ affineDualMap a b) (innerDiskFunction θ),
        beurlingSubspace θ ∈ operatorLat
          (TauCeti.HardySpace.compositionOp (affineDualMap a b)
            (affineDualMap_differentiableOn ha hmaps) (affineDualMap_mapsTo_ball ha hmaps)) ] := by
  have hdet : a * 1 - b * 0 ≠ 0 := by simpa using ha
  have hmaps' := mapsTo_linearFractionalMap_of_affine hmaps
  have hσdiff := affineDualMap_differentiableOn ha hmaps
  have hσmaps := affineDualMap_mapsTo_ball ha hmaps
  have hbeurl := beurlingSubspace_mem_operatorLat_compositionOp_tfae hθ hσdiff hσmaps
  tfae_have 2 ↔ 4 := (hbeurl.out 1 4).symm
  tfae_have 3 ↔ 4 := (hbeurl.out 1 3).symm
  tfae_have 1 → 2 := fun hlat ↦ by
    obtain ⟨X, hX⟩ := (innerModelSpace_mem_operatorLat_iff_exists_mul_clm hθ _ hmaps).mp hlat
    let q := TauCeti.toeplitz (cowenAuxH (-starRingEnd ℂ b) 1) (X (TauCeti.hardyBasis 0))
    refine hasHolomorphicQuotientIn_iff.mpr
      ⟨q.diskFunction, isHardyTwoOnDisk_iff_exists_hardySpace.mpr ⟨q, Set.eqOn_refl _ _⟩,
        fun z hz ↦ ?_⟩
    have hXz := hX (TauCeti.hardyBasis 0) z hz
    rw [adjoint_compositionOp_affine ha hmaps, ContinuousLinearMap.comp_apply,
      diskFunction_toeplitz_eq_innerDiskFunction_mul
        (cowenAuxG_mem_hardyMultiplierAlgebra hdet hmaps') _ hz,
      innerDiskFunction_cowenAuxG hdet hmaps' hz,
      TauCeti.HardySpace.diskFunction_compositionOp _ _ _ hz, ← innerDiskFunction_def,
      map_one] at hXz
    have hden : -starRingEnd ℂ b * z + 1 ≠ 0 := by
      simpa only [map_one] using
        denom_cowenDualMap_ne_zero hdet hmaps' z (ball_subset_closedBall hz)
    rw [Function.comp_apply,
      diskFunction_toeplitz_eq_innerDiskFunction_mul
        (cowenAuxH_mem_hardyMultiplierAlgebra _ _) _ hz,
      innerDiskFunction_cowenAuxH _ _ hz]
    calc innerDiskFunction θ (affineDualMap a b z)
        = (-starRingEnd ℂ b * z + 1) *
            ((-starRingEnd ℂ b * z + 1)⁻¹ * innerDiskFunction θ (affineDualMap a b z)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hden, one_mul]
      _ = (-starRingEnd ℂ b * z + 1) *
            (innerDiskFunction θ z * (X (TauCeti.hardyBasis 0)).diskFunction z) := by rw [hXz]
      _ = innerDiskFunction θ z *
            ((-starRingEnd ℂ b * z + 1) * (X (TauCeti.hardyBasis 0)).diskFunction z) := by ring
  tfae_have 3 → 1 := fun h3 ↦ by
    obtain ⟨ψ, hψ_bdd, hquot⟩ := hasHolomorphicQuotientIn_iff.mp h3
    obtain ⟨m, hm_alg, hm_eq⟩ := isBoundedHolomorphicOn_ball_iff_exists_multiplier.mp hψ_bdd
    let g := cowenAuxG a b 0 1 hdet hmaps'
    let Cσ := TauCeti.HardySpace.compositionOp (affineDualMap a b) hσdiff hσmaps
    refine (innerModelSpace_mem_operatorLat_iff_exists_mul_clm hθ _ hmaps).mpr
      ⟨TauCeti.toeplitz g ∘L TauCeti.toeplitz m ∘L Cσ, fun f z hz ↦ ?_⟩
    rw [adjoint_compositionOp_affine ha hmaps, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      diskFunction_toeplitz_eq_innerDiskFunction_mul
        (cowenAuxG_mem_hardyMultiplierAlgebra hdet hmaps') _ hz,
      diskFunction_toeplitz_eq_innerDiskFunction_mul
        (cowenAuxG_mem_hardyMultiplierAlgebra hdet hmaps') _ hz,
      diskFunction_toeplitz_eq_innerDiskFunction_mul hm_alg _ hz,
      TauCeti.HardySpace.diskFunction_compositionOp _ _ _ hz,
      TauCeti.HardySpace.diskFunction_compositionOp _ _ _ hz,
      diskFunction_toeplitz_eq_innerDiskFunction_mul hθ.mem_hardyMultiplierAlgebra f (hσmaps hz),
      hm_eq hz, show innerDiskFunction θ (affineDualMap a b z) = innerDiskFunction θ z * ψ z from
        hquot z hz]
    ring
  tfae_finish

/-- For an inner multiplier $\theta$ and a nonconstant affine self-map $\varphi(z) = a z + b$
($a \ne 0$) of $B(0, 1)$, $\mathcal{Q}_\theta \in \mathrm{Lat}\, C_\varphi$ if and only if
$\theta H^2(\mathbb{D}) \in \mathrm{Lat}\, C_\sigma$. -/
theorem innerModelSpace_mem_operatorLat_affine_iff_beurlingSubspace
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ)
    {a b : ℂ} (ha : a ≠ 0)
    (hmaps : Set.MapsTo (fun z ↦ a * z + b) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    innerModelSpace θ ∈ operatorLat
      (TauCeti.HardySpace.compositionOp (fun z ↦ a * z + b)
        (((differentiableOn_const a).mul differentiableOn_id).add (differentiableOn_const b))
        hmaps) ↔
      beurlingSubspace θ ∈ operatorLat
        (TauCeti.HardySpace.compositionOp (affineDualMap a b)
          (affineDualMap_differentiableOn ha hmaps) (affineDualMap_mapsTo_ball ha hmaps)) :=
  (innerModelSpace_mem_operatorLat_affine_tfae hθ ha hmaps).out 1 4

/-- For an inner multiplier $\theta$ and a nonconstant affine self-map $\varphi(z) = a z + b$
($a \ne 0$) of $B(0, 1)$, $\mathcal{Q}_\theta \in \mathrm{Lat}\, C_\varphi$ if and only if
$(\theta \circ \sigma) / \theta \in H^2(\mathbb{D})$. -/
theorem innerModelSpace_mem_operatorLat_affine_iff_hardyTwo
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ)
    {a b : ℂ} (ha : a ≠ 0)
    (hmaps : Set.MapsTo (fun z ↦ a * z + b) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    innerModelSpace θ ∈ operatorLat
      (TauCeti.HardySpace.compositionOp (fun z ↦ a * z + b)
        (((differentiableOn_const a).mul differentiableOn_id).add (differentiableOn_const b))
        hmaps) ↔
      HasHolomorphicQuotientIn IsHardyTwoOnDisk
        (innerDiskFunction θ ∘ affineDualMap a b) (innerDiskFunction θ) :=
  (innerModelSpace_mem_operatorLat_affine_tfae hθ ha hmaps).out 1 2

/-- For an inner multiplier $\theta$ and a nonconstant affine self-map $\varphi(z) = a z + b$
($a \ne 0$) of $B(0, 1)$, $\mathcal{Q}_\theta \in \mathrm{Lat}\, C_\varphi$ if and only if
$(\theta \circ \sigma) / \theta \in H^\infty(\mathbb{D})$. -/
theorem innerModelSpace_mem_operatorLat_affine_iff_boundedHolomorphic
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ)
    {a b : ℂ} (ha : a ≠ 0)
    (hmaps : Set.MapsTo (fun z ↦ a * z + b) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    innerModelSpace θ ∈ operatorLat
      (TauCeti.HardySpace.compositionOp (fun z ↦ a * z + b)
        (((differentiableOn_const a).mul differentiableOn_id).add (differentiableOn_const b))
        hmaps) ↔
      HasHolomorphicQuotientIn (Complex.IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1))
        (innerDiskFunction θ ∘ affineDualMap a b) (innerDiskFunction θ) :=
  (innerModelSpace_mem_operatorLat_affine_tfae hθ ha hmaps).out 1 3

end AffineSymbol

/-! ### Shapiro's Adjoint Formula for Functions Vanishing at the Origin -/

section ShapiroAdjoint

/-- Complex derivative of `cowenDualMap a b c d` at any point $z \in \overline{B}(0, 1)$ when
$a d - b c \ne 0$ and $\varphi$ maps $B(0, 1)$ into $B(0, 1)$:
$\sigma'(z) = \overline{a d - b c} / (-\overline{b} z + \overline{d})^2$. -/
theorem deriv_cowenDualMap_of_ne_zero {a b c d : ℂ} (hdet : a * d - b * c ≠ 0)
    (hmaps : Set.MapsTo (linearFractionalMap a b c d) (Metric.ball (0 : ℂ) 1)
      (Metric.ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    deriv (cowenDualMap a b c d) z =
      starRingEnd ℂ (a * d - b * c) / (-starRingEnd ℂ b * z + starRingEnd ℂ d) ^ 2 := by
  have hden := denom_cowenDualMap_ne_zero hdet hmaps z hz
  have hfn : cowenDualMap a b c d =
      (fun w ↦ starRingEnd ℂ a * w - starRingEnd ℂ c) /
        (fun w ↦ -starRingEnd ℂ b * w + starRingEnd ℂ d) :=
    funext (cowenDualMap_apply a b c d)
  have hd_num := ((hasDerivAt_id' z).const_mul (starRingEnd ℂ a)).sub_const (starRingEnd ℂ c)
  have hd_den := ((hasDerivAt_id' z).const_mul (-starRingEnd ℂ b)).add_const (starRingEnd ℂ d)
  rw [hfn, (hd_num.div hd_den hden).deriv, map_sub, map_mul, map_mul]
  ring

/-- Under the normalization $a d - b c = 1$, the derivative of `cowenDualMap a b c d` on
$\overline{B}(0, 1)$ is $\sigma'(z) = (-\overline{b} z + \overline{d})^{-2}$. -/
theorem deriv_cowenDualMap {a b c d : ℂ} (hdet : a * d - b * c = 1)
    (hmaps : Set.MapsTo (linearFractionalMap a b c d) (Metric.ball (0 : ℂ) 1)
      (Metric.ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    deriv (cowenDualMap a b c d) z = ((-starRingEnd ℂ b * z + starRingEnd ℂ d) ^ 2)⁻¹ := by
  rw [deriv_cowenDualMap_of_ne_zero (by rw [hdet]; exact one_ne_zero) hmaps hz, hdet, map_one,
    one_div]

/-- General nonzero-determinant form of Shapiro's adjoint formula on $B(0, 1)$: for every
$f \in H^2(\mathbb{D})$ with $f(0) = 0$, $(C_\varphi^* f)(z) = z \sigma'(z) (S^* f)(\sigma(z))$. -/
theorem diskFunction_adjoint_compositionOp_linearFractionalMap_of_zero_of_ne_zero
    {a b c d : ℂ} (hdet : a * d - b * c ≠ 0)
    (hmaps : Set.MapsTo (linearFractionalMap a b c d) (Metric.ball (0 : ℂ) 1)
      (Metric.ball (0 : ℂ) 1)) {f : TauCeti.HardySpace} (hf0 : f.diskFunction 0 = 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ((TauCeti.HardySpace.compositionOp (linearFractionalMap a b c d)
      (differentiableOn_linearFractionalMap_of_mapsTo_ball hdet hmaps)
      hmaps).adjoint f).diskFunction z =
      z * deriv (cowenDualMap a b c d) z *
        (TauCeti.hardyBackwardShift f).diskFunction (cowenDualMap a b c d z) := by
  let u := TauCeti.hardyBackwardShift f
  have hfu : TauCeti.hardyShift u = f := hardyShift_hardyBackwardShift_of_diskFunction_zero hf0
  have hσz1 : ‖cowenDualMap a b c d z‖ < 1 :=
    mem_ball_zero_iff.mp (cowenDualMap_mapsTo_ball hdet hmaps hz)
  have hden := denom_cowenDualMap_ne_zero hdet hmaps z (ball_subset_closedBall hz)
  have hadj_f : (TauCeti.toeplitz (cowenAuxH c d)).adjoint f =
      starRingEnd ℂ d • TauCeti.hardyShift u + starRingEnd ℂ c • u := by
    rw [← hfu, adjoint_toeplitz_cowenAuxH, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      smul_apply, hardyBackwardShift_hardyShift]
  rw [adjoint_compositionOp_linearFractionalMap_of_ne_zero hdet hmaps,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hadj_f,
    diskFunction_toeplitz_eq_innerDiskFunction_mul
      (cowenAuxG_mem_hardyMultiplierAlgebra hdet hmaps) _ hz,
    innerDiskFunction_cowenAuxG hdet hmaps hz,
    TauCeti.HardySpace.diskFunction_compositionOp _ _ _ hz,
    TauCeti.HardySpace.diskFunction_add _ _ hσz1, TauCeti.HardySpace.diskFunction_smul,
    TauCeti.HardySpace.diskFunction_smul, TauCeti.diskFunction_hardyShift u hσz1,
    deriv_cowenDualMap_of_ne_zero hdet hmaps (ball_subset_closedBall hz)]
  change (-starRingEnd ℂ b * z + starRingEnd ℂ d)⁻¹ *
      (starRingEnd ℂ d * (cowenDualMap a b c d z * u.diskFunction (cowenDualMap a b c d z)) +
        starRingEnd ℂ c * u.diskFunction (cowenDualMap a b c d z)) =
    z * (starRingEnd ℂ (a * d - b * c) / (-starRingEnd ℂ b * z + starRingEnd ℂ d) ^ 2) *
      u.diskFunction (cowenDualMap a b c d z)
  have hlin : starRingEnd ℂ d * cowenDualMap a b c d z + starRingEnd ℂ c =
      (starRingEnd ℂ (a * d - b * c) * z) / (-starRingEnd ℂ b * z + starRingEnd ℂ d) := by
    rw [cowenDualMap_apply, mul_div_assoc', div_add' _ _ _ hden, div_eq_div_iff hden hden,
      map_sub, map_mul, map_mul]; ring
  calc (-starRingEnd ℂ b * z + starRingEnd ℂ d)⁻¹ *
        (starRingEnd ℂ d * (cowenDualMap a b c d z * u.diskFunction (cowenDualMap a b c d z)) +
          starRingEnd ℂ c * u.diskFunction (cowenDualMap a b c d z))
      = (-starRingEnd ℂ b * z + starRingEnd ℂ d)⁻¹ *
          (starRingEnd ℂ d * cowenDualMap a b c d z + starRingEnd ℂ c) *
          u.diskFunction (cowenDualMap a b c d z) := by ring
    _ = (-starRingEnd ℂ b * z + starRingEnd ℂ d)⁻¹ *
          ((starRingEnd ℂ (a * d - b * c) * z) / (-starRingEnd ℂ b * z + starRingEnd ℂ d)) *
          u.diskFunction (cowenDualMap a b c d z) := by rw [hlin]
    _ = z * (starRingEnd ℂ (a * d - b * c) / (-starRingEnd ℂ b * z + starRingEnd ℂ d) ^ 2) *
          u.diskFunction (cowenDualMap a b c d z) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, sq, mul_inv_rev]; ring

/-- **Shapiro's Adjoint Formula** (singularity-free backward-shift form): for a linear fractional
self-map $\varphi(z) = (a z + b) / (c z + d)$ of $B(0, 1)$ with $a d - b c = 1$ and every
$f \in H^2(\mathbb{D})$ with $f(0) = 0$,
$(C_\varphi^* f)(z) = z \sigma'(z) (S^* f)(\sigma(z))$ for all $z \in B(0, 1)$. -/
theorem diskFunction_adjoint_compositionOp_linearFractionalMap_of_zero
    {a b c d : ℂ} (hdet : a * d - b * c = 1)
    (hmaps : Set.MapsTo (linearFractionalMap a b c d) (Metric.ball (0 : ℂ) 1)
      (Metric.ball (0 : ℂ) 1)) {f : TauCeti.HardySpace} (hf0 : f.diskFunction 0 = 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ((TauCeti.HardySpace.compositionOp (linearFractionalMap a b c d)
      (differentiableOn_linearFractionalMap_of_mapsTo_ball
        (by rw [hdet]; exact one_ne_zero) hmaps) hmaps).adjoint f).diskFunction z =
      z * deriv (cowenDualMap a b c d) z *
        (TauCeti.hardyBackwardShift f).diskFunction (cowenDualMap a b c d z) :=
  diskFunction_adjoint_compositionOp_linearFractionalMap_of_zero_of_ne_zero
    (by rw [hdet]; exact one_ne_zero) hmaps hf0 hz

/-- **Shapiro's Adjoint Formula** (quotient form away from $\sigma(z) = 0$): for a linear
fractional self-map $\varphi(z) = (a z + b) / (c z + d)$ of $B(0, 1)$ with $a d - b c = 1$,
every $f \in H^2(\mathbb{D})$ with $f(0) = 0$, and every $z \in B(0, 1)$ with $\sigma(z) \ne 0$,
$(C_\varphi^* f)(z) = z \sigma'(z) (f(\sigma(z)) / \sigma(z))$. -/
theorem diskFunction_adjoint_compositionOp_linearFractionalMap_div
    {a b c d : ℂ} (hdet : a * d - b * c = 1)
    (hmaps : Set.MapsTo (linearFractionalMap a b c d) (Metric.ball (0 : ℂ) 1)
      (Metric.ball (0 : ℂ) 1)) {f : TauCeti.HardySpace} (hf0 : f.diskFunction 0 = 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hσz : cowenDualMap a b c d z ≠ 0) :
    ((TauCeti.HardySpace.compositionOp (linearFractionalMap a b c d)
      (differentiableOn_linearFractionalMap_of_mapsTo_ball
        (by rw [hdet]; exact one_ne_zero) hmaps) hmaps).adjoint f).diskFunction z =
      z * deriv (cowenDualMap a b c d) z *
        (f.diskFunction (cowenDualMap a b c d z) / cowenDualMap a b c d z) := by
  rw [diskFunction_adjoint_compositionOp_linearFractionalMap_of_zero hdet hmaps hf0 hz]
  have hσz1 : ‖cowenDualMap a b c d z‖ < 1 :=
    mem_ball_zero_iff.mp (cowenDualMap_mapsTo_ball (by rw [hdet]; exact one_ne_zero) hmaps hz)
  have hback := TauCeti.diskFunction_hardyBackwardShift f hσz1
  rw [hf0, sub_zero] at hback
  rw [show (TauCeti.hardyBackwardShift f).diskFunction (cowenDualMap a b c d z) =
      f.diskFunction (cowenDualMap a b c d z) / cowenDualMap a b c d z by
    rw [eq_div_iff hσz, mul_comm, hback]]

end ShapiroAdjoint

/-! ### Model Spaces Vanishing at the Origin under Linear Fractional Symbols -/

section OriginVanishingLFT

/-- For a boundary symbol $\theta \in L^\infty(\mathbb{T})$, `divShiftInner θ` is the shifted
boundary symbol $e_{-1} \theta \in L^\infty(\mathbb{T})$; when $\theta$ is an inner multiplier
satisfying $\theta(0) = 0$, this is the inner multiplier with disk function $z \mapsto \theta(z)/z$
away from the origin. -/
def divShiftInner (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
  fourierLp (T := 1) ∞ (-1) * θ

/-- Explicit definition of `Papers.arxiv_2108_05729.divShiftInner`. -/
theorem divShiftInner_def (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    divShiftInner θ = fourierLp (T := 1) ∞ (-1) * θ := (rfl)

/-- Multiplying `divShiftInner θ` by the first Fourier mode $e_1$ recovers $\theta$. -/
@[simp, grind =]
theorem fourierLp_one_mul_divShiftInner (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    fourierLp (T := 1) ∞ 1 * divShiftInner θ = θ := by
  rw [divShiftInner_def, ← smul_eq_mul, ← smul_eq_mul, TauCeti.fourierLp_smul_fourierLp_smul,
    show (1 : ℤ) + (-1) = 0 by omega, TauCeti.fourierLp_zero_smul]

/-- Applying `divShiftInner` after multiplying by $e_1$ recovers the original symbol. -/
@[simp, grind =]
theorem divShiftInner_fourierLp_one_mul (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    divShiftInner (fourierLp (T := 1) ∞ 1 * a) = a := by
  rw [divShiftInner_def, mul_left_comm, ← divShiftInner_def, fourierLp_one_mul_divShiftInner]

/-- `divShiftInner` sends the coordinate multiplier $e_1$ to the unit multiplier $1$. -/
@[simp, grind =]
theorem divShiftInner_fourierLp_one : divShiftInner (fourierLp (T := 1) ∞ 1) = 1 := by
  simpa only [mul_one] using divShiftInner_fourierLp_one_mul 1

/-- If $\theta$ is an inner multiplier satisfying $\theta(0) = 0$, then `divShiftInner θ` is also
an inner multiplier. -/
theorem isInnerMultiplier_divShiftInner
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ)
    (hθ0 : innerDiskFunction θ 0 = 0) :
    TauCeti.IsInnerMultiplier (divShiftInner θ) := by
  have hfc0 : fourierCoeff θ 0 = 0 := by
    have h0 := hθ0
    have hrepr := TauCeti.hardyBasis_repr (TauCeti.toeplitz θ (TauCeti.hardyBasis 0)) 0
    simp only [Nat.cast_zero] at hrepr
    rwa [innerDiskFunction_def, TauCeti.HardySpace.diskFunction_apply_zero, ← hrepr,
      TauCeti.hardyBasis_repr_toeplitz_apply, TauCeti.coe_hardyBasis,
      TauCeti.fourierCoeff_smul_fourierBasis, Nat.cast_zero, sub_self] at h0
  refine TauCeti.isInnerMultiplier_iff.mpr ⟨(TauCeti.mem_hardyMultiplierAlgebra_iff _).mpr ?_, ?_⟩
  · intro n hn
    rw [divShiftInner_def, ← smul_eq_mul, TauCeti.fourierCoeff_fourierLp_smul]
    rcases (show n - (-1) < 0 ∨ n - (-1) = 0 by omega) with hlt | heq
    · exact (TauCeti.mem_hardyMultiplierAlgebra_iff θ).mp hθ.mem_hardyMultiplierAlgebra _ hlt
    · rw [heq, hfc0]
  · filter_upwards [Lp.coeFn_mul (fourierLp (T := 1) ∞ (-1)) θ,
      TauCeti.ae_norm_fourierLp_eq_one ∞ (-1), hθ.ae_norm_eq_one] with t ht h1 h2
    rw [divShiftInner_def, ht, Pi.mul_apply, norm_mul, h1, h2, one_mul]

/-- For an inner multiplier $\theta$ with $\theta(0) = 0$ and every $z \in B(0, 1)$,
$z \cdot \mathrm{innerDiskFunction}(\mathrm{divShiftInner}\, \theta)(z) =
\mathrm{innerDiskFunction}\, \theta(z)$. -/
theorem mul_innerDiskFunction_divShiftInner
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ)
    (hθ0 : innerDiskFunction θ 0 = 0) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z * innerDiskFunction (divShiftInner θ) z = innerDiskFunction θ z := by
  have hdiv := (isInnerMultiplier_divShiftInner hθ hθ0).mem_hardyMultiplierAlgebra
  have hf1 : fourierLp (T := 1) ∞ 1 ∈ TauCeti.hardyMultiplierAlgebra :=
    (TauCeti.fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr zero_le_one
  calc z * innerDiskFunction (divShiftInner θ) z
      = innerDiskFunction (fourierLp (T := 1) ∞ 1) z *
          innerDiskFunction (divShiftInner θ) z := by rw [innerDiskFunction_fourierLp_one]
    _ = innerDiskFunction (fourierLp (T := 1) ∞ 1 * divShiftInner θ) z :=
        (innerDiskFunction_mul hf1 hdiv hz).symm
    _ = innerDiskFunction θ z := by rw [fourierLp_one_mul_divShiftInner]

/-- Away from the origin on $B(0, 1)$, the disk function of `divShiftInner θ` is $\theta(z) / z$. -/
theorem innerDiskFunction_divShiftInner_of_ne_zero
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ)
    (hθ0 : innerDiskFunction θ 0 = 0) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    innerDiskFunction (divShiftInner θ) z = innerDiskFunction θ z / z := by
  rw [eq_div_iff hz0, mul_comm, mul_innerDiskFunction_divShiftInner hθ hθ0 hz]

private lemma hardyBackwardShift_toeplitz_eq_toeplitz_divShiftInner
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ)
    (hθ0 : innerDiskFunction θ 0 = 0) (f : TauCeti.HardySpace) :
    TauCeti.hardyBackwardShift (TauCeti.toeplitz θ f) =
      TauCeti.toeplitz (divShiftInner θ) f := by
  have hdiv := (isInnerMultiplier_divShiftInner hθ hθ0).mem_hardyMultiplierAlgebra
  have hf1 : fourierLp (T := 1) ∞ 1 ∈ TauCeti.hardyMultiplierAlgebra :=
    (TauCeti.fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr zero_le_one
  calc TauCeti.hardyBackwardShift (TauCeti.toeplitz θ f)
      = TauCeti.hardyBackwardShift
          (TauCeti.toeplitz (fourierLp (T := 1) ∞ 1 * divShiftInner θ) f) := by
        rw [fourierLp_one_mul_divShiftInner]
    _ = TauCeti.hardyBackwardShift
          (TauCeti.hardyShift (TauCeti.toeplitz (divShiftInner θ) f)) := by
        rw [toeplitz_mul_of_mem hf1 hdiv, ContinuousLinearMap.comp_apply,
          ← TauCeti.hardyShift_def]
    _ = TauCeti.toeplitz (divShiftInner θ) f := hardyBackwardShift_hardyShift _

private lemma eq_of_mul_z_eq_on_ball {F G : ℂ → ℂ}
    (hF : ContinuousOn F (Metric.ball (0 : ℂ) 1)) (hG : ContinuousOn G (Metric.ball (0 : ℂ) 1))
    (hmul : ∀ z ∈ Metric.ball (0 : ℂ) 1, z * F z = z * G z) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, F z = G z := by
  intro z hz
  by_cases hz0 : z = 0
  · subst hz0
    let u : ℕ → ℂ := fun n ↦ ((1 / ((n : ℝ) + 2) : ℝ) : ℂ)
    have hu_pos (n : ℕ) : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have hu_lt (n : ℕ) : 1 / ((n : ℝ) + 2) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg' (α := ℝ) n])
    have hu_ball (n : ℕ) : u n ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg (hu_pos n).le]; exact hu_lt n
    have hu_ne (n : ℕ) : u n ≠ 0 := Complex.ofReal_ne_zero.mpr (hu_pos n).ne'
    have hu_lim : Tendsto u atTop (𝓝 (0 : ℂ)) := by
      have hreal : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)).congr fun n ↦ by
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
      exact (Complex.continuous_ofReal.tendsto 0).comp hreal
    have heq_u (n : ℕ) : F (u n) = G (u n) :=
      mul_left_cancel₀ (hu_ne n) (hmul (u n) (hu_ball n))
    exact tendsto_nhds_unique ((hF.continuousAt (isOpen_ball.mem_nhds hz)).tendsto.comp hu_lim)
      (((hG.continuousAt (isOpen_ball.mem_nhds hz)).tendsto.comp hu_lim).congr
        fun n ↦ (heq_u n).symm)
  · exact mul_left_cancel₀ hz0 (hmul z hz)

/-- General nonzero-determinant equivalence for model spaces vanishing at the origin under linear
fractional composition operators: if $\theta$ is an inner multiplier with $\theta(0) = 0$ and
$\varphi(z) = (a z + b) / (c z + d)$ ($a d - b c \ne 0$) maps $B(0, 1)$ into $B(0, 1)$ with Cowen
dual $\sigma$ and $\omega = \mathrm{divShiftInner}\, \theta$, then the following are equivalent:
1. $\mathcal{Q}_\theta \in \mathrm{Lat}\, C_\varphi$;
2. $(\omega \circ \sigma) / \omega \in H^2(\mathbb{D})$;
3. $(\omega \circ \sigma) / \omega \in H^\infty(\mathbb{D})$;
4. $\omega H^2(\mathbb{D}) \in \mathrm{Lat}\, C_\sigma$. -/
theorem innerModelSpace_mem_operatorLat_linearFractionalMap_tfae_of_ne_zero
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ)
    (hθ0 : innerDiskFunction θ 0 = 0) {a b c d : ℂ} (hdet : a * d - b * c ≠ 0)
    (hmaps : Set.MapsTo (linearFractionalMap a b c d) (Metric.ball (0 : ℂ) 1)
      (Metric.ball (0 : ℂ) 1)) :
    List.TFAE
      [ innerModelSpace θ ∈ operatorLat
          (TauCeti.HardySpace.compositionOp (linearFractionalMap a b c d)
            (differentiableOn_linearFractionalMap_of_mapsTo_ball hdet hmaps) hmaps),
        HasHolomorphicQuotientIn IsHardyTwoOnDisk
          (innerDiskFunction (divShiftInner θ) ∘ cowenDualMap a b c d)
          (innerDiskFunction (divShiftInner θ)),
        HasHolomorphicQuotientIn (Complex.IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1))
          (innerDiskFunction (divShiftInner θ) ∘ cowenDualMap a b c d)
          (innerDiskFunction (divShiftInner θ)),
        beurlingSubspace (divShiftInner θ) ∈ operatorLat
          (TauCeti.HardySpace.compositionOp (cowenDualMap a b c d)
            (cowenDualMap_differentiableOn hdet hmaps)
            (cowenDualMap_mapsTo_ball hdet hmaps)) ] := by
  let ω := divShiftInner θ
  have hω := isInnerMultiplier_divShiftInner hθ hθ0
  have hσdiff := cowenDualMap_differentiableOn hdet hmaps
  have hσmaps := cowenDualMap_mapsTo_ball hdet hmaps
  have hbeurl := beurlingSubspace_mem_operatorLat_compositionOp_tfae hω hσdiff hσmaps
  have hadj_θf (f : TauCeti.HardySpace) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
      ((TauCeti.HardySpace.compositionOp (linearFractionalMap a b c d)
        (differentiableOn_linearFractionalMap_of_mapsTo_ball hdet hmaps) hmaps).adjoint
          (TauCeti.toeplitz θ f)).diskFunction z =
        z * deriv (cowenDualMap a b c d) z *
          innerDiskFunction ω (cowenDualMap a b c d z) *
          f.diskFunction (cowenDualMap a b c d z) := by
    have hθf0 : (TauCeti.toeplitz θ f).diskFunction 0 = 0 := by
      rw [diskFunction_toeplitz_eq_innerDiskFunction_mul hθ.mem_hardyMultiplierAlgebra f
        (mem_ball_self zero_lt_one), hθ0, zero_mul]
    rw [diskFunction_adjoint_compositionOp_linearFractionalMap_of_zero_of_ne_zero
        hdet hmaps hθf0 hz,
      hardyBackwardShift_toeplitz_eq_toeplitz_divShiftInner hθ hθ0 f,
      diskFunction_toeplitz_eq_innerDiskFunction_mul hω.mem_hardyMultiplierAlgebra f (hσmaps hz)]
    ring
  tfae_have 2 ↔ 4 := (hbeurl.out 1 4).symm
  tfae_have 3 ↔ 4 := (hbeurl.out 1 3).symm
  tfae_have 1 → 2 := fun hlat ↦ by
    obtain ⟨X, hX⟩ := (innerModelSpace_mem_operatorLat_iff_exists_mul_clm hθ _ hmaps).mp hlat
    have hΔc : starRingEnd ℂ (a * d - b * c) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hdet
    let invDerivSym : LinfT := (starRingEnd ℂ (a * d - b * c))⁻¹ •
      (cowenAuxH (-starRingEnd ℂ b) (starRingEnd ℂ d) *
        cowenAuxH (-starRingEnd ℂ b) (starRingEnd ℂ d))
    have hinv_alg : invDerivSym ∈ TauCeti.hardyMultiplierAlgebra :=
      Subalgebra.smul_mem _ (Subalgebra.mul_mem _ (cowenAuxH_mem_hardyMultiplierAlgebra _ _)
        (cowenAuxH_mem_hardyMultiplierAlgebra _ _)) _
    let q := TauCeti.toeplitz invDerivSym (X (TauCeti.hardyBasis 0))
    have hd_cont : ContinuousOn (deriv (cowenDualMap a b c d)) (Metric.ball (0 : ℂ) 1) :=
      ((continuousOn_const.div
        (((continuousOn_const.mul continuousOn_id).add continuousOn_const).pow 2) fun z hz ↦
          pow_ne_zero 2 (denom_cowenDualMap_ne_zero hdet hmaps z
            (ball_subset_closedBall hz))).congr fun _ hz ↦
        deriv_cowenDualMap_of_ne_zero hdet hmaps (ball_subset_closedBall hz))
    have hcancel := eq_of_mul_z_eq_on_ball
      (F := fun z ↦ deriv (cowenDualMap a b c d) z * innerDiskFunction ω (cowenDualMap a b c d z))
      (G := fun z ↦ innerDiskFunction ω z * (X (TauCeti.hardyBasis 0)).diskFunction z)
      (hd_cont.mul ((differentiableOn_innerDiskFunction ω).continuousOn.comp
        hσdiff.continuousOn hσmaps))
      ((differentiableOn_innerDiskFunction ω).continuousOn.mul
        (X (TauCeti.hardyBasis 0)).differentiableOn_diskFunction.continuousOn)
      fun z hz ↦ by
        have hXz := hX (TauCeti.hardyBasis 0) z hz
        rw [hadj_θf (TauCeti.hardyBasis 0) hz, TauCeti.HardySpace.diskFunction_hardyBasis,
          pow_zero, mul_one, ← mul_innerDiskFunction_divShiftInner hθ hθ0 hz] at hXz
        linear_combination hXz
    refine hasHolomorphicQuotientIn_iff.mpr
      ⟨q.diskFunction, isHardyTwoOnDisk_iff_exists_hardySpace.mpr ⟨q, Set.eqOn_refl _ _⟩,
        fun z hz ↦ ?_⟩
    have hden := denom_cowenDualMap_ne_zero hdet hmaps z (ball_subset_closedBall hz)
    have hinv_disk : innerDiskFunction invDerivSym z * deriv (cowenDualMap a b c d) z = 1 := by
      rw [innerDiskFunction_smul,
        innerDiskFunction_mul (cowenAuxH_mem_hardyMultiplierAlgebra _ _)
          (cowenAuxH_mem_hardyMultiplierAlgebra _ _) hz,
        innerDiskFunction_cowenAuxH _ _ hz,
        deriv_cowenDualMap_of_ne_zero hdet hmaps (ball_subset_closedBall hz), ← sq, div_eq_mul_inv,
        show (starRingEnd ℂ (a * d - b * c))⁻¹ * (-starRingEnd ℂ b * z + starRingEnd ℂ d) ^ 2 *
            (starRingEnd ℂ (a * d - b * c) * ((-starRingEnd ℂ b * z + starRingEnd ℂ d) ^ 2)⁻¹) =
          ((starRingEnd ℂ (a * d - b * c))⁻¹ * starRingEnd ℂ (a * d - b * c)) *
            ((-starRingEnd ℂ b * z + starRingEnd ℂ d) ^ 2 *
              ((-starRingEnd ℂ b * z + starRingEnd ℂ d) ^ 2)⁻¹) by ring,
        inv_mul_cancel₀ hΔc, mul_inv_cancel₀ (pow_ne_zero 2 hden), mul_one]
    rw [Function.comp_apply, diskFunction_toeplitz_eq_innerDiskFunction_mul hinv_alg _ hz]
    calc innerDiskFunction ω (cowenDualMap a b c d z)
        = innerDiskFunction invDerivSym z *
            (deriv (cowenDualMap a b c d) z * innerDiskFunction ω (cowenDualMap a b c d z)) := by
          rw [← mul_assoc, hinv_disk, one_mul]
      _ = innerDiskFunction invDerivSym z *
            (innerDiskFunction ω z * (X (TauCeti.hardyBasis 0)).diskFunction z) := by
          rw [hcancel z hz]
      _ = innerDiskFunction ω z *
            (innerDiskFunction invDerivSym z * (X (TauCeti.hardyBasis 0)).diskFunction z) := by
          ring
  tfae_have 3 → 1 := fun h3 ↦ by
    obtain ⟨ψ, hψ_bdd, hquot⟩ := hasHolomorphicQuotientIn_iff.mp h3
    obtain ⟨m, hm_alg, hm_eq⟩ := isBoundedHolomorphicOn_ball_iff_exists_multiplier.mp hψ_bdd
    let g := cowenAuxG a b c d hdet hmaps
    have hg_alg := cowenAuxG_mem_hardyMultiplierAlgebra hdet hmaps
    let dSym : LinfT := starRingEnd ℂ (a * d - b * c) • (g * g)
    have hd_alg : dSym ∈ TauCeti.hardyMultiplierAlgebra :=
      Subalgebra.smul_mem _ (Subalgebra.mul_mem _ hg_alg hg_alg) _
    let Cσ := TauCeti.HardySpace.compositionOp (cowenDualMap a b c d) hσdiff hσmaps
    refine (innerModelSpace_mem_operatorLat_iff_exists_mul_clm hθ _ hmaps).mpr
      ⟨TauCeti.toeplitz dSym ∘L TauCeti.toeplitz m ∘L Cσ, fun f z hz ↦ ?_⟩
    have hd_disk : innerDiskFunction dSym z = deriv (cowenDualMap a b c d) z := by
      rw [innerDiskFunction_smul, innerDiskFunction_mul hg_alg hg_alg hz,
        innerDiskFunction_cowenAuxG hdet hmaps hz,
        deriv_cowenDualMap_of_ne_zero hdet hmaps (ball_subset_closedBall hz),
        div_eq_mul_inv, sq, mul_inv]
    rw [hadj_θf f hz, ← mul_innerDiskFunction_divShiftInner hθ hθ0 hz,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      diskFunction_toeplitz_eq_innerDiskFunction_mul hd_alg _ hz,
      diskFunction_toeplitz_eq_innerDiskFunction_mul hm_alg _ hz,
      TauCeti.HardySpace.diskFunction_compositionOp _ _ _ hz, hd_disk, hm_eq hz,
      show innerDiskFunction ω (cowenDualMap a b c d z) = innerDiskFunction ω z * ψ z from
        hquot z hz]
    ring
  tfae_finish

/-- For an inner multiplier $\theta$ with $\theta(0) = 0$ and a linear fractional self-map
$\varphi(z) = (a z + b) / (c z + d)$ of $B(0, 1)$ normalized by $a d - b c = 1$, with Cowen dual
$\sigma(z) = (\overline{a} z - \overline{c}) / (-\overline{b} z + \overline{d})$ and
$\omega = \mathrm{divShiftInner}\, \theta$, the following are equivalent:
1. $\mathcal{Q}_\theta \in \mathrm{Lat}\, C_\varphi$;
2. $(\omega \circ \sigma) / \omega \in H^2(\mathbb{D})$;
3. $(\omega \circ \sigma) / \omega \in H^\infty(\mathbb{D})$;
4. $\omega H^2(\mathbb{D}) \in \mathrm{Lat}\, C_\sigma$. -/
theorem innerModelSpace_mem_operatorLat_linearFractionalMap_tfae
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ)
    (hθ0 : innerDiskFunction θ 0 = 0) {a b c d : ℂ} (hdet : a * d - b * c = 1)
    (hmaps : Set.MapsTo (linearFractionalMap a b c d) (Metric.ball (0 : ℂ) 1)
      (Metric.ball (0 : ℂ) 1)) :
    List.TFAE
      [ innerModelSpace θ ∈ operatorLat
          (TauCeti.HardySpace.compositionOp (linearFractionalMap a b c d)
            (differentiableOn_linearFractionalMap_of_mapsTo_ball
              (by rw [hdet]; exact one_ne_zero) hmaps) hmaps),
        HasHolomorphicQuotientIn IsHardyTwoOnDisk
          (innerDiskFunction (divShiftInner θ) ∘ cowenDualMap a b c d)
          (innerDiskFunction (divShiftInner θ)),
        HasHolomorphicQuotientIn (Complex.IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1))
          (innerDiskFunction (divShiftInner θ) ∘ cowenDualMap a b c d)
          (innerDiskFunction (divShiftInner θ)),
        beurlingSubspace (divShiftInner θ) ∈ operatorLat
          (TauCeti.HardySpace.compositionOp (cowenDualMap a b c d)
            (cowenDualMap_differentiableOn (by rw [hdet]; exact one_ne_zero) hmaps)
            (cowenDualMap_mapsTo_ball (by rw [hdet]; exact one_ne_zero) hmaps)) ] :=
  innerModelSpace_mem_operatorLat_linearFractionalMap_tfae_of_ne_zero hθ hθ0
    (by rw [hdet]; exact one_ne_zero) hmaps

/-- For an inner multiplier $\theta$ with $\theta(0) = 0$ and a linear fractional self-map
$\varphi(z) = (a z + b) / (c z + d)$ of $B(0, 1)$ with $a d - b c = 1$,
$\mathcal{Q}_\theta \in \mathrm{Lat}\, C_\varphi$ if and only if
$(\theta / z) H^2(\mathbb{D}) \in \mathrm{Lat}\, C_\sigma$. -/
theorem innerModelSpace_mem_operatorLat_linearFractionalMap_iff_beurlingSubspace
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ)
    (hθ0 : innerDiskFunction θ 0 = 0) {a b c d : ℂ} (hdet : a * d - b * c = 1)
    (hmaps : Set.MapsTo (linearFractionalMap a b c d) (Metric.ball (0 : ℂ) 1)
      (Metric.ball (0 : ℂ) 1)) :
    innerModelSpace θ ∈ operatorLat
      (TauCeti.HardySpace.compositionOp (linearFractionalMap a b c d)
        (differentiableOn_linearFractionalMap_of_mapsTo_ball
          (by rw [hdet]; exact one_ne_zero) hmaps) hmaps) ↔
      beurlingSubspace (divShiftInner θ) ∈ operatorLat
        (TauCeti.HardySpace.compositionOp (cowenDualMap a b c d)
          (cowenDualMap_differentiableOn (by rw [hdet]; exact one_ne_zero) hmaps)
          (cowenDualMap_mapsTo_ball (by rw [hdet]; exact one_ne_zero) hmaps)) :=
  (innerModelSpace_mem_operatorLat_linearFractionalMap_tfae hθ hθ0 hdet hmaps).out 1 4

/-- For an inner multiplier $\theta$ with $\theta(0) = 0$ and a linear fractional self-map
$\varphi(z) = (a z + b) / (c z + d)$ of $B(0, 1)$ with $a d - b c = 1$,
$\mathcal{Q}_\theta \in \mathrm{Lat}\, C_\varphi$ if and only if
$((\theta / z) \circ \sigma) / (\theta / z) \in H^2(\mathbb{D})$. -/
theorem innerModelSpace_mem_operatorLat_linearFractionalMap_iff_hardyTwo
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ)
    (hθ0 : innerDiskFunction θ 0 = 0) {a b c d : ℂ} (hdet : a * d - b * c = 1)
    (hmaps : Set.MapsTo (linearFractionalMap a b c d) (Metric.ball (0 : ℂ) 1)
      (Metric.ball (0 : ℂ) 1)) :
    innerModelSpace θ ∈ operatorLat
      (TauCeti.HardySpace.compositionOp (linearFractionalMap a b c d)
        (differentiableOn_linearFractionalMap_of_mapsTo_ball
          (by rw [hdet]; exact one_ne_zero) hmaps) hmaps) ↔
      HasHolomorphicQuotientIn IsHardyTwoOnDisk
        (innerDiskFunction (divShiftInner θ) ∘ cowenDualMap a b c d)
        (innerDiskFunction (divShiftInner θ)) :=
  (innerModelSpace_mem_operatorLat_linearFractionalMap_tfae hθ hθ0 hdet hmaps).out 1 2

/-- For an inner multiplier $\theta$ with $\theta(0) = 0$ and a linear fractional self-map
$\varphi(z) = (a z + b) / (c z + d)$ of $B(0, 1)$ with $a d - b c = 1$,
$\mathcal{Q}_\theta \in \mathrm{Lat}\, C_\varphi$ if and only if
$((\theta / z) \circ \sigma) / (\theta / z) \in H^\infty(\mathbb{D})$. -/
theorem innerModelSpace_mem_operatorLat_linearFractionalMap_iff_boundedHolomorphic
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ)
    (hθ0 : innerDiskFunction θ 0 = 0) {a b c d : ℂ} (hdet : a * d - b * c = 1)
    (hmaps : Set.MapsTo (linearFractionalMap a b c d) (Metric.ball (0 : ℂ) 1)
      (Metric.ball (0 : ℂ) 1)) :
    innerModelSpace θ ∈ operatorLat
      (TauCeti.HardySpace.compositionOp (linearFractionalMap a b c d)
        (differentiableOn_linearFractionalMap_of_mapsTo_ball
          (by rw [hdet]; exact one_ne_zero) hmaps) hmaps) ↔
      HasHolomorphicQuotientIn (Complex.IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1))
        (innerDiskFunction (divShiftInner θ) ∘ cowenDualMap a b c d)
        (innerDiskFunction (divShiftInner θ)) :=
  (innerModelSpace_mem_operatorLat_linearFractionalMap_tfae hθ hθ0 hdet hmaps).out 1 3

/-- Concrete non-affine witness ($a d - b c = 1$, $c \ne 0$) separating invariant and non-invariant
origin-vanishing model spaces: for $\varphi(z) = \frac{1}{2} z / (\frac{1}{4} z + 2)$,
$\mathcal{Q}_{e_1} \in \mathrm{Lat}\, C_\varphi$ whereas
$\mathcal{Q}_{e_1^2} \notin \mathrm{Lat}\, C_\varphi$. -/
theorem exists_nonAffine_linearFractionalMap_mem_and_notMem_operatorLat :
    ∃ (a b c d : ℂ) (hdet : a * d - b * c = 1)
      (hmaps : Set.MapsTo (linearFractionalMap a b c d) (Metric.ball (0 : ℂ) 1)
        (Metric.ball (0 : ℂ) 1)),
      c ≠ 0 ∧
        innerModelSpace (fourierLp (T := 1) ∞ 1) ∈ operatorLat
          (TauCeti.HardySpace.compositionOp (linearFractionalMap a b c d)
            (differentiableOn_linearFractionalMap_of_mapsTo_ball
              (by rw [hdet]; exact one_ne_zero) hmaps) hmaps) ∧
        innerModelSpace (fourierLp (T := 1) ∞ 1 * fourierLp (T := 1) ∞ 1) ∉ operatorLat
          (TauCeti.HardySpace.compositionOp (linearFractionalMap a b c d)
            (differentiableOn_linearFractionalMap_of_mapsTo_ball
              (by rw [hdet]; exact one_ne_zero) hmaps) hmaps) := by
  have hdet : (1 / 2 : ℂ) * 2 - 0 * (1 / 4) = 1 := by norm_num
  have hmaps : Set.MapsTo (linearFractionalMap (1 / 2) 0 (1 / 4) 2)
      (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
    rw [mapsTo_linearFractionalMap_ball_iff (by rw [hdet]; exact one_ne_zero)]
    simp only [map_div₀, map_one, map_ofNat]
    norm_num
  have hθ₁ : TauCeti.IsInnerMultiplier (fourierLp (T := 1) ∞ 1) :=
    TauCeti.isInnerMultiplier_fourierLp_natCast 1
  have hθ₁0 : innerDiskFunction (fourierLp (T := 1) ∞ 1) 0 = 0 := innerDiskFunction_fourierLp_one 0
  have hθ₂ : TauCeti.IsInnerMultiplier (fourierLp (T := 1) ∞ 1 * fourierLp (T := 1) ∞ 1) :=
    hθ₁.mul hθ₁
  have hθ₂0 : innerDiskFunction (fourierLp (T := 1) ∞ 1 * fourierLp (T := 1) ∞ 1) 0 = 0 := by
    rw [innerDiskFunction_mul hθ₁.mem_hardyMultiplierAlgebra hθ₁.mem_hardyMultiplierAlgebra
      (mem_ball_self zero_lt_one), hθ₁0, zero_mul]
  refine ⟨1 / 2, 0, 1 / 4, 2, hdet, hmaps, by norm_num, ?_, ?_⟩
  · rw [innerModelSpace_mem_operatorLat_linearFractionalMap_iff_beurlingSubspace
      hθ₁ hθ₁0 hdet hmaps, divShiftInner_fourierLp_one,
      (beurlingSubspace_eq_top_iff TauCeti.isInnerMultiplier_one).mpr
        ⟨1, by rw [Circle.coe_one, one_smul]⟩]
    exact top_mem_operatorLat _
  · intro hlat
    obtain ⟨ψ, _, hquot⟩ := hasHolomorphicQuotientIn_iff.mp <|
      (innerModelSpace_mem_operatorLat_linearFractionalMap_iff_hardyTwo
        hθ₂ hθ₂0 hdet hmaps).mp hlat
    have h0 := hquot 0 (mem_ball_self zero_lt_one)
    rw [divShiftInner_fourierLp_one_mul, Function.comp_apply, innerDiskFunction_fourierLp_one,
      innerDiskFunction_fourierLp_one, zero_mul, cowenDualMap_apply] at h0
    simp only [map_zero, map_div₀, map_one, map_ofNat] at h0
    norm_num at h0

end OriginVanishingLFT

end Papers.arxiv_2108_05729
