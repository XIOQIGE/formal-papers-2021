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

public import PaperLib.Analysis.Complex.HardySpace.CanonicalFactorization
public import Papers.arxiv_2108_05729.BeurlingInvariant

import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor
import Mathlib.Analysis.Complex.AbsMax

/-!
# Extremal Beurling Invariance and Blaschke Zero-Multiplicity Criterion

Applications of the Schur-quotient Beurling invariance criterion to extremal invariance questions
and Blaschke-generated Beurling subspaces for composition operators on the Hardy space
$H^2(\mathbb{D})$, formalizing Section 5 (lines 549–582, 615, and 618–622) of P. Muthukumar and
Jaydeb Sarkar, *Model spaces invariant under composition operators* (`arXiv:2108.05729v1`).

## Main declarations

- `Papers.arxiv_2108_05729.forall_beurlingSubspace_mem_operatorLat_iff_eqOn_id`: a holomorphic
  self-map $\varphi$ of $B(0, 1)$ leaves every Beurling subspace $\theta H^2(\mathbb{D})$ invariant
  under $C_\varphi$ if and only if $\varphi(z) = z$ for all $z \in B(0, 1)$.
- `Papers.arxiv_2108_05729.beurlingSubspace_mem_operatorLat_iff_eqOn_comp_of_fixedPt`,
  `Papers.arxiv_2108_05729.eq_circle_smul_one_of_beurlingSubspace_mem_operatorLat_half`: interior
  fixed-point invariance criteria — if $\varphi(w) = w$ at $w \in B(0, 1)$ and $\theta(w) \ne 0$,
  then $\theta H^2(\mathbb{D}) \in \mathrm{Lat}\, C_\varphi$ iff $\theta \circ \varphi = \theta$ on
  $B(0, 1)$; in particular, invariance under $C_{z/2}$ with $\theta(0) \ne 0$ forces $\theta$ to be
  a unimodular constant.
- `Papers.arxiv_2108_05729.forall_selfMap_beurlingSubspace_mem_operatorLat_iff`,
  `Papers.arxiv_2108_05729.forall_selfMap_beurlingSubspace_mem_operatorLat_iff_disk`: for an inner
  multiplier $\theta$, $\theta H^2(\mathbb{D}) \in \mathrm{Lat}\, C_\varphi$ for every holomorphic
  self-map $\varphi$ of $B(0, 1)$ if and only if $\theta$ is a unimodular constant.
- `Papers.arxiv_2108_05729.isBlaschkeMultiplier_blaschkeBoundaryMultiplier`,
  `Papers.arxiv_2108_05729.isBlaschkeMultiplier_fourierLp_natCast`,
  `Papers.arxiv_2108_05729.blaschke_beurlingSubspace_mem_operatorLat_compositionOp_iff`: finite
  Blaschke boundary multipliers and monomial multipliers are Blaschke multipliers, and for any
  (finite or countable infinite) Blaschke multiplier $B$ and holomorphic self-map $\varphi$ of
  $B(0, 1)$, $B H^2(\mathbb{D}) \in \mathrm{Lat}\, C_\varphi$ if and only if the analytic vanishing
  order of $B$ at every zero $w \in B(0, 1)$ is at most that of $B \circ \varphi$ at $w$.

## Source correspondence

- `main.tex` (`arXiv:2108.05729v1`):
  - Section 5 (`\label{Mjay2-sec5}`, lines 549–558):
    `Papers.arxiv_2108_05729.forall_beurlingSubspace_mem_operatorLat_iff_eqOn_id`.
  - Section 5 (`\label{Mjay2-sec5}`, lines 563–565, 615):
    `Papers.arxiv_2108_05729.beurlingSubspace_mem_operatorLat_iff_eqOn_comp_of_fixedPt`,
    `Papers.arxiv_2108_05729.eq_circle_smul_one_of_beurlingSubspace_mem_operatorLat_half`.
  - Section 5 (`\label{thm: all phi}`, lines 567–582):
    `Papers.arxiv_2108_05729.forall_selfMap_beurlingSubspace_mem_operatorLat_iff`,
    `Papers.arxiv_2108_05729.forall_selfMap_beurlingSubspace_mem_operatorLat_iff_disk`.
  - Section 5 (`\label{Blaschke}`, lines 618–622):
    `Papers.arxiv_2108_05729.isBlaschkeMultiplier_blaschkeBoundaryMultiplier`,
    `Papers.arxiv_2108_05729.isBlaschkeMultiplier_fourierLp_natCast`,
    `Papers.arxiv_2108_05729.blaschke_beurlingSubspace_mem_operatorLat_compositionOp_iff`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2108_05729

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
private abbrev LinfT := Lp ℂ ∞ μT

/-! ### Composition Operators Leaving All Beurling Subspaces Invariant -/

section AllBeurlingInvariant

/-- A holomorphic self-map $\varphi$ of $B(0, 1)$ leaves $\theta H^2(\mathbb{D})$ invariant under
$C_\varphi$ for every inner multiplier $\theta$ if and only if $\varphi$ coincides with the
identity map on $B(0, 1)$. -/
theorem forall_beurlingSubspace_mem_operatorLat_iff_eqOn_id
    {φ : ℂ → ℂ} (hφdiff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hφmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    (∀ θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
      TauCeti.IsInnerMultiplier θ →
        beurlingSubspace θ ∈ operatorLat (TauCeti.HardySpace.compositionOp φ hφdiff hφmaps)) ↔
      ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = z := by
  constructor
  · intro hall α hα
    let σ : Fin 1 → ℂ := fun _ ↦ α
    have hσ : ∀ i : Fin 1, σ i ∈ Metric.ball (0 : ℂ) 1 := fun _ ↦ hα
    let b : LinfT := TauCeti.blaschkeBoundaryMultiplier σ hσ
    have hb : TauCeti.IsInnerMultiplier b :=
      TauCeti.isInnerMultiplier_blaschkeBoundaryMultiplier σ hσ
    obtain ⟨ψ, _, hquot⟩ := hasHolomorphicQuotientIn_iff.mp
      ((beurlingSubspace_mem_operatorLat_iff_schur hb hφdiff hφmaps).mp (hall b hb))
    have hb_eval (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
        innerDiskFunction b w = (w - α) / (1 - starRingEnd ℂ α * w) := by
      rw [innerDiskFunction_blaschkeBoundaryMultiplier σ hσ hw, Complex.finiteBlaschkeProd_apply,
        Fin.prod_univ_one, Complex.blaschkeFactor_def]
    have h0 : innerDiskFunction b (φ α) = 0 := by
      rw [← Function.comp_apply (f := innerDiskFunction b), hquot α hα, hb_eval α hα, sub_self,
        zero_div, zero_mul]
    rw [hb_eval (φ α) (hφmaps hα), div_eq_zero_iff] at h0
    rcases h0 with hnum | hden
    · exact sub_eq_zero.mp hnum
    · exact absurd hden (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball (hφmaps hα) hα)
  · intro heq θ hθ
    have hcongr : TauCeti.HardySpace.compositionOp φ hφdiff hφmaps =
        ContinuousLinearMap.id ℂ TauCeti.HardySpace := by
      rw [TauCeti.HardySpace.compositionOp_congr hφdiff hφmaps differentiableOn_id
        (mapsTo_id (Metric.ball (0 : ℂ) 1)) heq, TauCeti.HardySpace.compositionOp_id]
    rw [hcongr, operatorLat_id]
    exact isClosed_beurlingSubspace hθ

end AllBeurlingInvariant

/-! ### Fixed-Point Invariance and Inner Multipliers Invariant Under All Composition Operators -/

section FixedPointAndAllSelfMaps

/-- Let $\varphi$ be a holomorphic self-map of $B(0, 1)$ with an interior fixed point
$w \in B(0, 1)$ ($\varphi(w) = w$), and let $\theta$ be an inner multiplier with
$\theta(w) \ne 0$. Then $\theta H^2(\mathbb{D}) \in \mathrm{Lat}\, C_\varphi$ if and only if
$\theta \circ \varphi = \theta$ on $B(0, 1)$. -/
theorem beurlingSubspace_mem_operatorLat_iff_eqOn_comp_of_fixedPt
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ)
    {φ : ℂ → ℂ} (hφdiff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hφmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) (hfix : φ w = w)
    (hθw : innerDiskFunction θ w ≠ 0) :
    beurlingSubspace θ ∈ operatorLat (TauCeti.HardySpace.compositionOp φ hφdiff hφmaps) ↔
      Set.EqOn (innerDiskFunction θ ∘ φ) (innerDiskFunction θ) (Metric.ball (0 : ℂ) 1) := by
  rw [beurlingSubspace_mem_operatorLat_iff_schur hθ hφdiff hφmaps, hasHolomorphicQuotientIn_iff]
  constructor
  · rintro ⟨ψ, hψ, hquot⟩
    obtain ⟨hψdiff, hψle⟩ := isSchurOnDisk_iff.mp hψ
    have hψw : ψ w = 1 := by
      have hw_eq := hquot w hw
      rw [Function.comp_apply, hfix] at hw_eq
      exact mul_left_cancel₀ hθw (hw_eq.symm.trans (mul_one _).symm)
    have hmax : IsMaxOn (norm ∘ ψ) (Metric.ball (0 : ℂ) 1) w := fun z hz ↦ by
      change ‖ψ z‖ ≤ ‖ψ w‖
      rw [hψw, norm_one]
      exact hψle z hz
    have hconst := Complex.eq_const_of_exists_max hψdiff hw hmax
    intro z hz
    rw [hquot z hz, hconst hz, Function.const_apply, hψw, mul_one]
  · intro heq
    refine ⟨fun _ ↦ 1, isSchurOnDisk_iff.mpr ⟨differentiableOn_const 1, fun _ _ ↦ by simp⟩,
      fun z hz ↦ ?_⟩
    rw [heq hz, mul_one]

/-- If an inner multiplier $\theta$ satisfies $\theta(0) \ne 0$ and leaves $\theta H^2(\mathbb{D})$
invariant under the dilation composition operator $C_{z/2}$, then $\theta$ is a unimodular scalar
multiple of $1$. -/
theorem eq_circle_smul_one_of_beurlingSubspace_mem_operatorLat_half
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ)
    (hθ0 : innerDiskFunction θ 0 ≠ 0)
    {hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ z / 2) (Metric.ball (0 : ℂ) 1)}
    {hmaps : Set.MapsTo (fun z : ℂ ↦ z / 2) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)}
    (hlat : beurlingSubspace θ ∈
      operatorLat (TauCeti.HardySpace.compositionOp (fun z : ℂ ↦ z / 2) hdiff hmaps)) :
    ∃ u : Circle, θ = (u : ℂ) • 1 := by
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have heq := (beurlingSubspace_mem_operatorLat_iff_eqOn_comp_of_fixedPt hθ hdiff hmaps
    h0_mem (zero_div 2) hθ0).mp hlat
  have hiter (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) (k : ℕ) :
      z / (2 : ℂ) ^ k ∈ Metric.ball (0 : ℂ) 1 ∧
        innerDiskFunction θ (z / (2 : ℂ) ^ k) = innerDiskFunction θ z := by
    induction k with
    | zero => simp [hz]
    | succ k ih =>
      have hstep : z / (2 : ℂ) ^ (k + 1) = (z / (2 : ℂ) ^ k) / 2 := by
        rw [pow_succ, div_div]
      rw [hstep]
      exact ⟨hmaps ih.1, (heq ih.1).trans ih.2⟩
  have hconst_zero_val (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
      innerDiskFunction θ z = innerDiskFunction θ 0 := by
    have hhalf_norm : ‖(2⁻¹ : ℂ)‖ < 1 := by norm_num
    have hseq : Tendsto (fun k : ℕ ↦ z / (2 : ℂ) ^ k) atTop (𝓝 0) := by
      have hpow : Tendsto (fun k : ℕ ↦ z * (2⁻¹ : ℂ) ^ k) atTop (𝓝 (z * 0)) :=
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hhalf_norm)
      simpa only [mul_zero, div_eq_mul_inv, inv_pow] using hpow
    have hcont : ContinuousAt (innerDiskFunction θ) 0 :=
      (analyticOnNhd_innerDiskFunction θ 0 h0_mem).continuousAt
    have hlim1 : Tendsto (fun k : ℕ ↦ innerDiskFunction θ (z / (2 : ℂ) ^ k)) atTop
        (𝓝 (innerDiskFunction θ 0)) := hcont.tendsto.comp hseq
    have hlim2 : Tendsto (fun k : ℕ ↦ innerDiskFunction θ (z / (2 : ℂ) ^ k)) atTop
        (𝓝 (innerDiskFunction θ z)) :=
      tendsto_const_nhds.congr fun k ↦ ((hiter z hz k).2).symm
    exact tendsto_nhds_unique hlim2 hlim1
  let c : ℂ := innerDiskFunction θ 0
  have hθ_eq : θ = c • 1 :=
    eq_of_eqOn_innerDiskFunction hθ.mem_hardyMultiplierAlgebra
      (Subalgebra.smul_mem TauCeti.hardyMultiplierAlgebra (one_mem _) c) fun z hz ↦ by
        rw [hconst_zero_val z hz, innerDiskFunction_smul, innerDiskFunction_one, mul_one]
  have hc_norm : ‖c‖ = 1 := by
    have h1 : ‖(1 : LinfT)‖ = 1 := TauCeti.isInnerMultiplier_one.norm_eq_one
    have hn : ‖θ‖ = ‖c‖ * ‖(1 : LinfT)‖ := by rw [hθ_eq, norm_smul]
    rwa [hθ.norm_eq_one, h1, mul_one, eq_comm] at hn
  exact ⟨⟨c, mem_sphere_zero_iff_norm.mpr hc_norm⟩, hθ_eq⟩

/-- For an inner multiplier $\theta$, $\theta H^2(\mathbb{D}) \in \mathrm{Lat}\, C_\varphi$ for
every holomorphic self-map $\varphi$ of $B(0, 1)$ if and only if $\theta$ is a unimodular scalar
multiple of $1$. -/
theorem forall_selfMap_beurlingSubspace_mem_operatorLat_iff
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ) :
    (∀ (φ : ℂ → ℂ) (hφdiff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
        (hφmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)),
      beurlingSubspace θ ∈ operatorLat (TauCeti.HardySpace.compositionOp φ hφdiff hφmaps)) ↔
      ∃ α : Circle, θ = (α : ℂ) • 1 := by
  constructor
  · intro hall
    have hθ0 : innerDiskFunction θ 0 ≠ 0 := by
      intro h0
      obtain ⟨β, hβ, hθβ⟩ := exists_mem_ball_innerDiskFunction_ne_zero hθ
      have hlat_β := hall (fun _ ↦ β) (differentiableOn_const β) (fun _ _ ↦ hβ)
      obtain ⟨ψ, _, hquot⟩ := hasHolomorphicQuotientIn_iff.mp
        ((beurlingSubspace_mem_operatorLat_iff_schur hθ (differentiableOn_const β)
          (fun _ _ ↦ hβ)).mp hlat_β)
      have hzero := hquot 0 (mem_ball_self zero_lt_one)
      rw [Function.comp_apply, h0, zero_mul] at hzero
      exact hθβ hzero
    have hdiff_half : DifferentiableOn ℂ (fun z : ℂ ↦ z / 2) (Metric.ball (0 : ℂ) 1) :=
      differentiableOn_id.div_const 2
    have hmaps_half : Set.MapsTo (fun z : ℂ ↦ z / 2) (Metric.ball (0 : ℂ) 1)
        (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_div, Complex.norm_ofNat]
      linarith [norm_nonneg z]
    exact eq_circle_smul_one_of_beurlingSubspace_mem_operatorLat_half hθ hθ0
      (hall (fun z ↦ z / 2) hdiff_half hmaps_half)
  · intro hconst φ hφdiff hφmaps
    rw [(beurlingSubspace_eq_top_iff hθ).mpr hconst]
    exact top_mem_operatorLat _

/-- Disk-function formulation of `forall_selfMap_beurlingSubspace_mem_operatorLat_iff`: an inner
multiplier $\theta$ leaves $\theta H^2(\mathbb{D})$ invariant under all composition operators on
$H^2(\mathbb{D})$ if and only if its disk function is a unimodular constant on $B(0, 1)$. -/
theorem forall_selfMap_beurlingSubspace_mem_operatorLat_iff_disk
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ) :
    (∀ (φ : ℂ → ℂ) (hφdiff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
        (hφmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)),
      beurlingSubspace θ ∈ operatorLat (TauCeti.HardySpace.compositionOp φ hφdiff hφmaps)) ↔
      ∃ α : ℂ, ‖α‖ = 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, innerDiskFunction θ z = α := by
  rw [forall_selfMap_beurlingSubspace_mem_operatorLat_iff hθ]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨(u : ℂ), Circle.norm_coe u, fun z _ ↦ innerDiskFunction_circle_smul_one u z⟩
  · rintro ⟨α, hα_norm, hα_eq⟩
    let u : Circle := ⟨α, mem_sphere_zero_iff_norm.mpr hα_norm⟩
    refine ⟨u, eq_of_eqOn_innerDiskFunction hθ.mem_hardyMultiplierAlgebra
      (TauCeti.isInnerMultiplier_one.smul_circle u).mem_hardyMultiplierAlgebra fun z hz ↦ ?_⟩
    rw [hα_eq z hz, innerDiskFunction_circle_smul_one]

end FixedPointAndAllSelfMaps

/-! ### Zero-Multiplicity Criterion for Blaschke-Generated Beurling Subspaces -/

section BlaschkeMultiplicity

private def blaschkeFactorPhase (a : ℂ) : Circle :=
  if ha0 : a = 0 then 1
  else ⟨-(starRingEnd ℂ a / (‖a‖ : ℂ)), mem_sphere_zero_iff_norm.mpr <| by
    rw [norm_neg, norm_div, Complex.norm_conj, Complex.norm_of_nonneg (norm_nonneg a),
      div_self (norm_pos_iff.mpr ha0).ne']⟩

private lemma normalizedBlaschkeFactor_eq_phase_mul_blaschkeFactor (a w : ℂ) :
    Complex.normalizedBlaschkeFactor a w =
      (blaschkeFactorPhase a : ℂ) * Complex.blaschkeFactor a w := by
  by_cases ha0 : a = 0
  · simp [Complex.normalizedBlaschkeFactor_def, blaschkeFactorPhase, ha0,
      Complex.blaschkeFactor_def]
  · simp only [Complex.normalizedBlaschkeFactor_def, blaschkeFactorPhase, ha0, ↓reduceIte,
      ↓reduceDIte, Complex.blaschkeFactor_def]
    ring

/-- Every finite Blaschke boundary multiplier `TauCeti.blaschkeBoundaryMultiplier σ hσ` is a
Blaschke multiplier in the sense of `TauCeti.IsBlaschkeMultiplier`. -/
theorem isBlaschkeMultiplier_blaschkeBoundaryMultiplier {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    TauCeti.IsBlaschkeMultiplier (TauCeti.blaschkeBoundaryMultiplier σ hσ) := by
  rw [TauCeti.isBlaschkeMultiplier_iff]
  let P : Circle := ∏ i : Fin q, blaschkeFactorPhase (σ i)
  refine ⟨TauCeti.isInnerMultiplier_blaschkeBoundaryMultiplier σ hσ,
    Fin q, inferInstance, P⁻¹, σ, Complex.isBlaschkeSeq_of_finite hσ, fun w hw ↦ ?_⟩
  rw [← innerDiskFunction_def, innerDiskFunction_blaschkeBoundaryMultiplier σ hσ hw,
    Complex.finiteBlaschkeProd_apply, Complex.blaschkeSeqMap_def, tprod_fintype]
  have hprod : ∏ i : Fin q, Complex.normalizedBlaschkeFactor (σ i) w =
      (P : ℂ) * ∏ i : Fin q, Complex.blaschkeFactor (σ i) w := by
    rw [show (P : ℂ) = ∏ i : Fin q, (blaschkeFactorPhase (σ i) : ℂ) from
      map_prod (Submonoid.subtype (Submonoid.unitSphere ℂ)) _ Finset.univ,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦
      normalizedBlaschkeFactor_eq_phase_mul_blaschkeFactor (σ i) w
  rw [hprod, Circle.coe_inv, ← mul_assoc, inv_mul_cancel₀ (Circle.coe_ne_zero P), one_mul]

/-- Every Fourier monomial `fourierLp ∞ (n : ℤ)` ($z^n$) is a Blaschke multiplier. -/
theorem isBlaschkeMultiplier_fourierLp_natCast (n : ℕ) :
    TauCeti.IsBlaschkeMultiplier (fourierLp (T := 1) ∞ (n : ℤ)) := by
  rw [TauCeti.isBlaschkeMultiplier_iff]
  refine ⟨TauCeti.isInnerMultiplier_fourierLp_natCast n, Fin n, inferInstance, 1, fun _ ↦ 0,
    Complex.isBlaschkeSeq_of_finite fun _ ↦ mem_ball_self zero_lt_one, fun w _ ↦ ?_⟩
  rw [← innerDiskFunction_def, innerDiskFunction_fourierLp_natCast,
    Complex.blaschkeSeqMap_def, tprod_fintype]
  simp

private lemma exists_radius_norm_prod_normalizedBlaschkeFactor_ge {ι : Type*} (s : Finset ι)
    {z : ι → ℂ} (hz : ∀ k ∈ s, z k ∈ Metric.ball (0 : ℂ) 1) {r₀ : ℝ} (hr₀0 : 0 ≤ r₀)
    (hr₀1 : r₀ < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r ∈ Set.Ioo r₀ 1, ∀ v : ℂ, ‖v‖ = r →
      1 - δ ≤ ‖∏ k ∈ s, Complex.normalizedBlaschkeFactor (z k) v‖ := by
  let P : ℂ → ℂ := fun v ↦ ∏ k ∈ s, Complex.normalizedBlaschkeFactor (z k) v
  have hP_cont : ContinuousOn P (Metric.closedBall (0 : ℂ) 1) := by
    refine continuousOn_finsetProd s fun k hk ↦ ?_
    by_cases hk0 : z k = 0
    · rw [show Complex.normalizedBlaschkeFactor (z k) = id from funext fun v ↦ by
        simp [Complex.normalizedBlaschkeFactor_zero, hk0]]
      exact continuousOn_id
    · rw [show Complex.normalizedBlaschkeFactor (z k) =
          fun v ↦ (starRingEnd ℂ (z k) / (‖z k‖ : ℂ)) *
            ((z k - v) / (1 - starRingEnd ℂ (z k) * v)) from
        funext fun _ ↦ by
          rw [Complex.normalizedBlaschkeFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk0]]
      exact continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).div
        (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
        fun v hv ↦ TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
          (mem_closedBall_zero_iff.mp hv) (mem_ball_zero_iff.mp (hz k hk)))
  have hP_sphere : ∀ v ∈ Metric.sphere (0 : ℂ) 1, ‖P v‖ = 1 := fun v hv ↦ by
    dsimp only [P]
    rw [norm_prod]
    exact Finset.prod_eq_one fun k hk ↦
      Complex.norm_normalizedBlaschkeFactor_eq_one_of_norm_eq_one
        (mem_ball_zero_iff.mp (hz k hk)) (mem_sphere_zero_iff_norm.mp hv)
  have hunif := (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hP_cont
  obtain ⟨η, hη, hη_bound⟩ := Metric.uniformContinuousOn_iff.mp hunif δ hδ
  let r : ℝ := max ((r₀ + 1) / 2) (1 - η / 2)
  have hr_gt : r₀ < r := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hr_pos : 0 < r := hr₀0.trans_lt hr_gt
  have hr_lt : r < 1 := max_lt (by linarith) (by linarith)
  refine ⟨r, ⟨hr_gt, hr_lt⟩, fun v hv ↦ ?_⟩
  have hv0 : v ≠ 0 := by intro h0; rw [h0, norm_zero] at hv; linarith
  let ζ : ℂ := ((‖v‖⁻¹ : ℝ) : ℂ) * v
  have hζ_norm : ‖ζ‖ = 1 := by
    rw [norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  have hdist : dist v ζ < η := by
    rw [dist_eq_norm]
    have hvζ : v - ζ = (((r - 1 : ℝ) : ℂ)) * ζ := by
      dsimp only [ζ]
      have hrv : (r : ℂ) * ((‖v‖⁻¹ : ℝ) : ℂ) = 1 := by
        rw [hv, ← Complex.ofReal_mul, mul_inv_cancel₀ hr_pos.ne', Complex.ofReal_one]
      calc v - ((‖v‖⁻¹ : ℝ) : ℂ) * v
          = (r : ℂ) * ((‖v‖⁻¹ : ℝ) : ℂ) * v - ((‖v‖⁻¹ : ℝ) : ℂ) * v := by rw [hrv, one_mul]
        _ = (((r - 1 : ℝ) : ℂ)) * (((‖v‖⁻¹ : ℝ) : ℂ) * v) := by push_cast; ring
    rw [hvζ, norm_mul, hζ_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (sub_neg.mpr hr_lt)]
    linarith [le_max_right ((r₀ + 1) / 2) (1 - η / 2)]
  have hP_diff := hη_bound v (mem_closedBall_zero_iff.mpr (hv.trans_le hr_lt.le))
    ζ (mem_closedBall_zero_iff.mpr hζ_norm.le) hdist
  rw [dist_eq_norm] at hP_diff
  have htri := norm_sub_norm_le (P ζ) (P v)
  rw [hP_sphere ζ (mem_sphere_zero_iff_norm.mpr hζ_norm), norm_sub_rev] at htri
  linarith

private lemma exists_holomorphic_quotient_of_analyticOrderAt_le {F B_fn : ℂ → ℂ}
    (hF_an : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) 1))
    (hB_an : AnalyticOnNhd ℂ B_fn (Metric.ball (0 : ℂ) 1))
    (hF_ne : ∃ w₁ ∈ Metric.ball (0 : ℂ) 1, F w₁ ≠ 0)
    (hB_ne : ∃ w₀ ∈ Metric.ball (0 : ℂ) 1, B_fn w₀ ≠ 0)
    (hord : ∀ a ∈ Metric.ball (0 : ℂ) 1, analyticOrderAt B_fn a ≤ analyticOrderAt F a) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (Metric.ball (0 : ℂ) 1) ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1, F w = B_fn w * G w := by
  classical
  have hB_not_ev_zero (a : ℂ) (ha : a ∈ Metric.ball (0 : ℂ) 1) : ¬ ∀ᶠ w in 𝓝 a, B_fn w = 0 := by
    intro hev
    obtain ⟨w₀, hw₀, hBw₀⟩ := hB_ne
    exact hBw₀ (hB_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected ha hev hw₀)
  have hF_not_ev_zero (a : ℂ) (ha : a ∈ Metric.ball (0 : ℂ) 1) : ¬ ∀ᶠ w in 𝓝 a, F w = 0 := by
    intro hev
    obtain ⟨w₁, hw₁, hFw₁⟩ := hF_ne
    exact hFw₁ (hF_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected ha hev hw₁)
  have hlocal : ∀ a ∈ Metric.ball (0 : ℂ) 1,
      ∃ g_loc : ℂ → ℂ, AnalyticAt ℂ g_loc a ∧ ∀ᶠ w in 𝓝 a, F w = B_fn w * g_loc w := by
    intro a ha
    obtain ⟨m, p, hp_an, hp_ne, hp_ev⟩ :=
      (hB_an a ha).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr (hB_not_ev_zero a ha)
    obtain ⟨n, q, hq_an, hq_ne, hq_ev⟩ :=
      (hF_an a ha).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr (hF_not_ev_zero a ha)
    have hm_ord : analyticOrderAt B_fn a = (m : ℕ∞) :=
      (hB_an a ha).analyticOrderAt_eq_natCast.mpr ⟨p, hp_an, hp_ne, hp_ev⟩
    have hn_ord : analyticOrderAt F a = (n : ℕ∞) :=
      (hF_an a ha).analyticOrderAt_eq_natCast.mpr ⟨q, hq_an, hq_ne, hq_ev⟩
    have hmn : m ≤ n := by
      have hle := hord a ha
      rw [hm_ord, hn_ord] at hle
      exact_mod_cast hle
    refine ⟨fun w ↦ ((w - a) ^ (n - m) * q w) / p w,
      (((analyticAt_id.sub analyticAt_const).pow (n - m)).mul hq_an).div hp_an hp_ne, ?_⟩
    filter_upwards [hp_ev, hq_ev, hp_an.continuousAt.eventually_ne hp_ne] with w hpw hqw hpw_ne
    rw [hpw, hqw, smul_eq_mul, smul_eq_mul]
    calc (w - a) ^ n * q w
        = (w - a) ^ (m + (n - m)) * q w := by rw [Nat.add_sub_of_le hmn]
      _ = (w - a) ^ m * ((w - a) ^ (n - m) * q w) := by rw [pow_add, mul_assoc]
      _ = ((w - a) ^ m * p w) * (((w - a) ^ (n - m) * q w) / p w) := by
          rw [mul_assoc, mul_div_cancel₀ _ hpw_ne]
  choose g_loc hg_an hg_ev using hlocal
  let G : ℂ → ℂ := fun w ↦ if hw : w ∈ Metric.ball (0 : ℂ) 1 then g_loc w hw w else 0
  have hG_mul : ∀ w ∈ Metric.ball (0 : ℂ) 1, F w = B_fn w * G w := fun w hw ↦ by
    simp only [G, hw, ↓reduceDIte]
    exact (hg_ev w hw).self_of_nhds
  have hG_eq_loc : ∀ a (ha : a ∈ Metric.ball (0 : ℂ) 1), G =ᶠ[𝓝 a] g_loc a ha := by
    intro a ha
    have hB_ev_ne : ∀ᶠ w in 𝓝[≠] a, B_fn w ≠ 0 :=
      ((hB_an a ha).eventually_eq_zero_or_eventually_ne_zero).resolve_left (hB_not_ev_zero a ha)
    have hG_punct : ∀ᶠ w in 𝓝[≠] a, G w = g_loc a ha w := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds ha),
        nhdsWithin_le_nhds (hg_ev a ha), hB_ev_ne] with w hw hFeq hBne
      have h1 := hG_mul w hw
      rw [hFeq] at h1
      exact mul_left_cancel₀ hBne h1.symm
    rw [eventually_nhdsWithin_iff] at hG_punct
    filter_upwards [hG_punct] with w hw
    rcases eq_or_ne w a with rfl | hne
    · simp only [G, ha, ↓reduceDIte]
    · exact hw hne
  refine ⟨G, fun a ha ↦
    ((hg_an a ha).congr (hG_eq_loc a ha).symm).differentiableAt.differentiableWithinAt, hG_mul⟩

private lemma norm_le_one_of_blaschkeSeqMap_mul_le_one {ι : Type*} (u : Circle) {z : ι → ℂ}
    (hz : Complex.IsBlaschkeSeq z) {F G : ℂ → ℂ}
    (hG_hol : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) 1))
    (hG_mul : ∀ w ∈ Metric.ball (0 : ℂ) 1, F w = Complex.blaschkeSeqMap u z w * G w)
    (hF_le : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖F w‖ ≤ 1)
    (hB_ne : ∃ w₀ ∈ Metric.ball (0 : ℂ) 1, Complex.blaschkeSeqMap u z w₀ ≠ 0) :
    ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖G w‖ ≤ 1 := by
  have hB_split (s : Finset ι) (v : ℂ) (hv : v ∈ Metric.ball (0 : ℂ) 1) :
      Complex.blaschkeSeqMap u z v =
        (u : ℂ) * (∏ k ∈ s, Complex.normalizedBlaschkeFactor (z k) v) *
          Complex.bcfZeroExtend (Complex.blaschkeSubProd 1 hz (s : Set ι)ᶜ).1 v := by
    let R_s := Complex.blaschkeSubProd 1 hz (s : Set ι)ᶜ
    have hcomp := Complex.blaschkeSubProd_compl u hz (s : Set ι)
    have happ := congrArg
      (fun x : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1) ↦ x.1 ⟨v, hv⟩) hcomp
    change Complex.blaschkeSeqMap u z v =
      (Complex.blaschkeSubProd u hz (s : Set ι)).1 ⟨v, hv⟩ * R_s.1 ⟨v, hv⟩ at happ
    have hBs : (Complex.blaschkeSubProd u hz (s : Set ι)).1 ⟨v, hv⟩ =
        (u : ℂ) * ∏ k ∈ s, Complex.normalizedBlaschkeFactor (z k) v := by
      simp only [Complex.blaschkeSubProd_def, Complex.coe_blaschkeSeqHInfty_apply,
        Complex.blaschkeSeqMap_def, tprod_fintype]
      congr 1
      exact Finset.prod_coe_sort s (fun k ↦ Complex.normalizedBlaschkeFactor (z k) v)
    rw [happ, hBs, Complex.bcfZeroExtend_of_mem R_s.1 hv]
  have hG_le_of_Bne (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1)
      (hBne : Complex.blaschkeSeqMap u z w ≠ 0) : ‖G w‖ ≤ 1 := by
    have hsub_le (s : Finset ι) :
        ‖F w / ∏ k ∈ s, Complex.normalizedBlaschkeFactor (z k) w‖ ≤ 1 := by
      let R_s := Complex.blaschkeSubProd 1 hz (s : Set ι)ᶜ
      let Hs : ℂ → ℂ := fun v ↦ (u : ℂ) * G v * Complex.bcfZeroExtend R_s.1 v
      have hHs_eq : ∀ v ∈ Metric.ball (0 : ℂ) 1,
          F v = (∏ k ∈ s, Complex.normalizedBlaschkeFactor (z k) v) * Hs v := fun v hv ↦ by
        rw [hG_mul v hv, hB_split s v hv]
        dsimp only [Hs]
        ring
      have hHs_hol : DifferentiableOn ℂ Hs (Metric.ball (0 : ℂ) 1) :=
        ((differentiableOn_const (u : ℂ)).mul hG_hol).mul
          (Complex.isBoundedHolomorphicOn_bcfZeroExtend R_s).1
      have hHs_le : ‖Hs w‖ ≤ 1 := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        let δ : ℝ := min (1 / 2) (ε / 4)
        have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
        obtain ⟨r₁, hr₁, hr₁_lb⟩ := exists_radius_norm_prod_normalizedBlaschkeFactor_ge s
          (fun k _ ↦ hz.1 k) (norm_nonneg w) (mem_ball_zero_iff.mp hw) hδ_pos
        have hr₁_pos : 0 < r₁ := (norm_nonneg w).trans_lt hr₁.1
        have h1δ_pos : 0 < 1 - δ := by
          dsimp only [δ]; linarith [min_le_left (1 / 2 : ℝ) (ε / 4)]
        have hsub : Metric.closedBall (0 : ℂ) r₁ ⊆ Metric.ball (0 : ℂ) 1 :=
          closedBall_subset_ball hr₁.2
        have hdiff : DiffContOnCl ℂ Hs (Metric.ball (0 : ℂ) r₁) :=
          ⟨hHs_hol.mono (ball_subset_ball hr₁.2.le),
            hHs_hol.continuousOn.mono (by rw [closure_ball _ hr₁_pos.ne']; exact hsub)⟩
        have hfront : ∀ v ∈ frontier (Metric.ball (0 : ℂ) r₁), ‖Hs v‖ ≤ 1 / (1 - δ) := by
          intro v hv
          rw [frontier_ball (0 : ℂ) hr₁_pos.ne', mem_sphere_zero_iff_norm] at hv
          have hv1 : v ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hv]; exact hr₁.2
          have hlb : 1 - δ ≤ ‖∏ k ∈ s, Complex.normalizedBlaschkeFactor (z k) v‖ := hr₁_lb v hv
          have heq := congrArg norm (hHs_eq v hv1)
          rw [norm_mul] at heq
          rw [le_div_iff₀ h1δ_pos]
          calc ‖Hs v‖ * (1 - δ)
              ≤ ‖Hs v‖ * ‖∏ k ∈ s, Complex.normalizedBlaschkeFactor (z k) v‖ :=
                mul_le_mul_of_nonneg_left hlb (norm_nonneg _)
            _ = ‖F v‖ := by rw [mul_comm, ← heq]
            _ ≤ 1 := hF_le v hv1
        have hw_cl : w ∈ closure (Metric.ball (0 : ℂ) r₁) := by
          rw [closure_ball _ hr₁_pos.ne', mem_closedBall_zero_iff]; exact hr₁.1.le
        have hle_div := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff
          hfront hw_cl
        have hdiv_le : 1 / (1 - δ) ≤ 1 + ε := by
          rw [div_le_iff₀ h1δ_pos]
          nlinarith [min_le_left (1 / 2 : ℝ) (ε / 4), min_le_right (1 / 2 : ℝ) (ε / 4)]
        exact hle_div.trans hdiv_le
      have hBs_ne : (∏ k ∈ s, Complex.normalizedBlaschkeFactor (z k) w) ≠ 0 := fun h0 ↦
        hBne (by rw [hB_split s w hw, h0, mul_zero, zero_mul])
      rw [hHs_eq w hw, mul_div_cancel_left₀ _ hBs_ne]
      exact hHs_le
    have hm := Complex.multipliable_normalizedBlaschkeFactor hz hw
    have htprod_ne : (∏' k : ι, Complex.normalizedBlaschkeFactor (z k) w) ≠ 0 := fun h0 ↦
      hBne (by rw [Complex.blaschkeSeqMap_def, h0, mul_zero])
    have hlim : Tendsto
        (fun s : Finset ι ↦ ‖F w / ∏ k ∈ s, Complex.normalizedBlaschkeFactor (z k) w‖)
        atTop (𝓝 ‖F w / ∏' k : ι, Complex.normalizedBlaschkeFactor (z k) w‖) :=
      continuous_norm.continuousAt.tendsto.comp (tendsto_const_nhds.div hm.hasProd htprod_ne)
    have hquot_tprod : F w / (∏' k : ι, Complex.normalizedBlaschkeFactor (z k) w) =
        (u : ℂ) * G w := by
      have hmul : F w = ((u : ℂ) * G w) * ∏' k : ι, Complex.normalizedBlaschkeFactor (z k) w := by
        rw [hG_mul w hw, Complex.blaschkeSeqMap_def]
        ring
      rw [hmul, mul_div_cancel_right₀ _ htprod_ne]
    have hnorm_eq : ‖F w / ∏' k : ι, Complex.normalizedBlaschkeFactor (z k) w‖ = ‖G w‖ := by
      rw [hquot_tprod, norm_mul, Circle.norm_coe, one_mul]
    rw [← hnorm_eq]
    exact le_of_tendsto hlim (Eventually.of_forall hsub_le)
  intro w hw
  by_cases hBne : Complex.blaschkeSeqMap u z w ≠ 0
  · exact hG_le_of_Bne w hw hBne
  · have hB_an : AnalyticOnNhd ℂ (Complex.blaschkeSeqMap u z) (Metric.ball (0 : ℂ) 1) :=
      (Complex.isBoundedHolomorphicOn_blaschkeSeqMap u hz).1.analyticOnNhd isOpen_ball
    have hnot_ev : ¬ ∀ᶠ v in 𝓝 w, Complex.blaschkeSeqMap u z v = 0 := fun hev ↦ by
      obtain ⟨w₀, hw₀, hBw₀⟩ := hB_ne
      exact hBw₀ (hB_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℂ) 1).isPreconnected hw hev hw₀)
    have hB_ev_ne : ∀ᶠ v in 𝓝[≠] w, Complex.blaschkeSeqMap u z v ≠ 0 :=
      ((hB_an w hw).eventually_eq_zero_or_eventually_ne_zero).resolve_left hnot_ev
    have hG_cont : ContinuousAt (fun v ↦ ‖G v‖) w :=
      continuous_norm.continuousAt.comp
        (hG_hol.continuousOn.continuousAt (isOpen_ball.mem_nhds hw))
    have hlim : Tendsto (fun v ↦ ‖G v‖) (𝓝[≠] w) (𝓝 ‖G w‖) :=
      hG_cont.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hw), hB_ev_ne] with v hv hBv
    exact hG_le_of_Bne v hv hBv

/-- Let $B$ be any (finite or countable infinite) Blaschke multiplier and $\varphi$ be a
holomorphic self-map of $B(0, 1)$. Then $B H^2(\mathbb{D}) \in \mathrm{Lat}\, C_\varphi$ if and
only if at every zero $w \in B(0, 1)$ of $B$, the analytic vanishing order of $B$ at $w$ does not
exceed the analytic vanishing order of $B \circ \varphi$ at $w$. -/
theorem blaschke_beurlingSubspace_mem_operatorLat_compositionOp_iff
    {B : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hB : TauCeti.IsBlaschkeMultiplier B)
    {φ : ℂ → ℂ} (hφdiff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hφmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    beurlingSubspace B ∈ operatorLat (TauCeti.HardySpace.compositionOp φ hφdiff hφmaps) ↔
      ∀ w ∈ Metric.ball (0 : ℂ) 1, innerDiskFunction B w = 0 →
        analyticOrderAt (innerDiskFunction B) w ≤ analyticOrderAt (innerDiskFunction B ∘ φ) w := by
  rcases TauCeti.isBlaschkeMultiplier_iff.mp hB with ⟨hB_in, ι, _, u, z, hz, hB_map⟩
  have hB_eq (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
      innerDiskFunction B w = Complex.blaschkeSeqMap u z w := by
    rw [innerDiskFunction_def, hB_map w hw]
  rw [beurlingSubspace_mem_operatorLat_iff_schur hB_in hφdiff hφmaps, hasHolomorphicQuotientIn_iff]
  constructor
  · rintro ⟨ψ, hψ, hquot⟩ w hw _
    have hψ_an : AnalyticAt ℂ ψ w := ((isSchurOnDisk_iff.mp hψ).1.analyticOnNhd isOpen_ball) w hw
    have hB_an : AnalyticAt ℂ (innerDiskFunction B) w := analyticOnNhd_innerDiskFunction B w hw
    have hev : innerDiskFunction B ∘ φ =ᶠ[𝓝 w] innerDiskFunction B * ψ :=
      eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball (0 : ℂ) 1, isOpen_ball.mem_nhds hw, hquot⟩
    rw [analyticOrderAt_congr hev, analyticOrderAt_mul hB_an hψ_an]
    exact le_self_add
  · intro hord
    let F : ℂ → ℂ := innerDiskFunction B ∘ φ
    by_cases hF_zero : ∀ w ∈ Metric.ball (0 : ℂ) 1, F w = 0
    · refine ⟨fun _ ↦ 0, isSchurOnDisk_iff.mpr ⟨differentiableOn_const 0, fun _ _ ↦ by simp⟩,
        fun w hw ↦ ?_⟩
      change F w = innerDiskFunction B w * 0
      rw [hF_zero w hw, mul_zero]
    · push Not at hF_zero
      have hB_an : AnalyticOnNhd ℂ (innerDiskFunction B) (Metric.ball (0 : ℂ) 1) :=
        analyticOnNhd_innerDiskFunction B
      have hφ_an : AnalyticOnNhd ℂ φ (Metric.ball (0 : ℂ) 1) :=
        hφdiff.analyticOnNhd isOpen_ball
      have hF_an : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) 1) :=
        fun w hw ↦ (hB_an (φ w) (hφmaps hw)).comp (hφ_an w hw)
      have hB_ne : ∃ w₀ ∈ Metric.ball (0 : ℂ) 1, innerDiskFunction B w₀ ≠ 0 :=
        exists_mem_ball_innerDiskFunction_ne_zero hB_in
      have hord_all : ∀ a ∈ Metric.ball (0 : ℂ) 1,
          analyticOrderAt (innerDiskFunction B) a ≤ analyticOrderAt F a := fun a ha ↦ by
        by_cases hBa : innerDiskFunction B a = 0
        · exact hord a ha hBa
        · rw [(hB_an a ha).analyticOrderAt_eq_zero.mpr hBa]
          exact _root_.zero_le
      obtain ⟨G, hG_hol, hG_mul⟩ :=
        exists_holomorphic_quotient_of_analyticOrderAt_le hF_an hB_an hF_zero hB_ne hord_all
      have hG_le := norm_le_one_of_blaschkeSeqMap_mul_le_one (F := F) u hz hG_hol
        (fun w hw ↦ by rw [hG_mul w hw, hB_eq w hw])
        (fun w hw ↦ norm_innerDiskFunction_le_one hB_in (hφmaps hw))
        (let ⟨w₀, hw₀, hne⟩ := hB_ne; ⟨w₀, hw₀, hB_eq w₀ hw₀ ▸ hne⟩)
      exact ⟨G, isSchurOnDisk_iff.mpr ⟨hG_hol, hG_le⟩, hG_mul⟩

end BlaschkeMultiplicity

end Papers.arxiv_2108_05729
