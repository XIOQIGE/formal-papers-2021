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

public import Papers.arxiv_2108_05729.BlaschkeMultiplicity
public import Papers.arxiv_2108_05729.FiniteDimensional
public import Papers.arxiv_2108_05729.LinearFractional

/-!
# Extremal Model-Space Invariance, Reducing Subspaces, and Joint Benchmarks

Completes Section 1 (forward-shift irreducibility) and Section 5 (model spaces invariant under all
composition operators, composition operators leaving all model spaces invariant, and single-pole
model spaces reducing composition operators), together with concrete intended-domain benchmarks
synthesizing Sections 2–5 of P. Muthukumar and Jaydeb Sarkar, *Model spaces invariant under
composition operators* (`arXiv:2108.05729v1`).

## Main declarations

- `Papers.arxiv_2108_05729.isReducingSubspace_hardyShift_iff`: the unilateral forward shift $M_z$
  on `TauCeti.HardySpace` is irreducible — its only reducing subspaces are $\bot$ and $\top$.
- `Papers.arxiv_2108_05729.forall_innerModelSpace_mem_operatorLat_iff_eqOn_id`: a holomorphic
  self-map $\varphi$ of $B(0, 1)$ leaves every model space $\mathcal{Q}_\theta$ invariant under
  $C_\varphi$ if and only if $\varphi(z) = z$ for all $z \in B(0, 1)$.
- `Papers.arxiv_2108_05729.forall_selfMap_innerModelSpace_mem_operatorLat_iff`,
  `Papers.arxiv_2108_05729.forall_selfMap_innerModelSpace_mem_operatorLat_iff_disk`: for an inner
  multiplier $\theta$, $\mathcal{Q}_\theta \in \mathrm{Lat}\, C_\varphi$ for every holomorphic
  self-map $\varphi$ of $B(0, 1)$ if and only if $\theta = \alpha e_1$ or $\theta = \alpha \cdot 1$
  for some unimodular constant $\alpha \in S^1$.
- `Papers.arxiv_2108_05729.isReducingSubspace_innerModelSpace_singlePole_zero_one_iff`,
  `Papers.arxiv_2108_05729.isReducingSubspace_innerModelSpace_singlePole_zero_ge_two_iff`,
  `Papers.arxiv_2108_05729.isReducingSubspace_innerModelSpace_singlePole_ne_zero_iff`,
  `Papers.arxiv_2108_05729.isReducingSubspace_innerModelSpace_singlePole_iff`,
  `Papers.arxiv_2108_05729.isReducingSubspace_innerModelSpace_singlePole_iff_exists`: complete
  characterization of holomorphic self-maps $\varphi$ of $B(0, 1)$ for which the $n$-dimensional
  single-pole model space $\mathcal{Q}_{b_\alpha^n}$ reduces $C_\varphi$.
- `Papers.arxiv_2108_05729.benchmark_originAndPoint_nonAffineMobius`,
  `Papers.arxiv_2108_05729.benchmark_singlePole_cubic_affine_vs_reducing`,
  `Papers.arxiv_2108_05729.benchmark_singularInner_parabolicLFT`: concrete non-degenerate
  witnesses across two-factor Möbius model spaces, cubic polynomial model spaces, and
  infinite-dimensional singular inner model spaces under parabolic linear fractional symbols.

## Source correspondence

- `main.tex` (`arXiv:2108.05729v1`):
  - Section 1 (`\label{Mjay2-sec2}`, line 215):
    `Papers.arxiv_2108_05729.isReducingSubspace_hardyShift_iff`.
  - Section 5 (`\label{thm: all quotient inv sub}`, lines 586–616):
    `Papers.arxiv_2108_05729.forall_innerModelSpace_mem_operatorLat_iff_eqOn_id`,
    `Papers.arxiv_2108_05729.forall_selfMap_innerModelSpace_mem_operatorLat_iff`,
    `Papers.arxiv_2108_05729.forall_selfMap_innerModelSpace_mem_operatorLat_iff_disk`.
  - Section 5 (`\label{thm: reducing}`, lines 626–648):
    `Papers.arxiv_2108_05729.isReducingSubspace_innerModelSpace_singlePole_zero_one_iff`,
    `Papers.arxiv_2108_05729.isReducingSubspace_innerModelSpace_singlePole_zero_ge_two_iff`,
    `Papers.arxiv_2108_05729.isReducingSubspace_innerModelSpace_singlePole_ne_zero_iff`,
    `Papers.arxiv_2108_05729.isReducingSubspace_innerModelSpace_singlePole_iff`,
    `Papers.arxiv_2108_05729.isReducingSubspace_innerModelSpace_singlePole_iff_exists`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2108_05729

/-! ### Private Helpers -/

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
private abbrev LinfT := Lp ℂ ∞ μT

private lemma toeplitz_mul_of_mem_apps {a b : LinfT}
    (ha : a ∈ TauCeti.hardyMultiplierAlgebra) (hb : b ∈ TauCeti.hardyMultiplierAlgebra) :
    TauCeti.toeplitz (a * b) = (TauCeti.toeplitz a).comp (TauCeti.toeplitz b) := by
  have hab : a * b = ((⟨a, ha⟩ * ⟨b, hb⟩ : TauCeti.hardyMultiplierAlgebra) : LinfT) := rfl
  rw [hab, ← TauCeti.hardyMultiplierHom_apply, map_mul, ContinuousLinearMap.mul_def,
    TauCeti.hardyMultiplierHom_apply, TauCeti.hardyMultiplierHom_apply]

private lemma beurlingSubspace_circle_smul (α : Circle) (a : LinfT) :
    beurlingSubspace ((α : ℂ) • a) = beurlingSubspace a := by
  ext f; simp only [mem_beurlingSubspace_iff, map_smul, smul_apply]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨(α : ℂ) • g, by rw [map_smul, hg]⟩, fun ⟨g, hg⟩ ↦ ⟨(α : ℂ)⁻¹ • g, by
    rw [map_smul, smul_smul, mul_inv_cancel₀ (Circle.coe_ne_zero α), one_smul, hg]⟩⟩

private lemma innerModelSpace_circle_smul (α : Circle) (a : LinfT) :
    innerModelSpace ((α : ℂ) • a) = innerModelSpace a := by
  rw [innerModelSpace_def, innerModelSpace_def, beurlingSubspace_circle_smul]

private lemma fourierLp_one_eq_singlePole_zero_one :
    fourierLp (T := 1) ∞ 1 =
      singlePoleBlaschkeMultiplier 0 (Metric.mem_ball_self zero_lt_one) 1 :=
  eq_of_eqOn_innerDiskFunction
    (TauCeti.isInnerMultiplier_fourierLp_natCast 1).mem_hardyMultiplierAlgebra
    (isInnerMultiplier_singlePoleBlaschkeMultiplier _ 1).mem_hardyMultiplierAlgebra fun z hz ↦ by
      rw [innerDiskFunction_fourierLp_one, innerDiskFunction_singlePoleBlaschkeMultiplier _ 1 hz]
      simp

private lemma compositionOp_eq_id_of_eqOn_id {φ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hφmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = z) :
    TauCeti.HardySpace.compositionOp φ hφdiff hφmaps =
      ContinuousLinearMap.id ℂ TauCeti.HardySpace := by
  rw [TauCeti.HardySpace.compositionOp_congr hφdiff hφmaps differentiableOn_id
    (mapsTo_id (Metric.ball (0 : ℂ) 1)) heq, TauCeti.HardySpace.compositionOp_id]

/-! ### Irreducibility of the Unilateral Forward Shift -/

section IrreducibleShift

/-- The unilateral forward shift $M_z$ (`TauCeti.hardyShift`) on $H^2(\mathbb{D})$ is irreducible:
a subspace $M \subseteq H^2(\mathbb{D})$ reduces $M_z$ if and only if $M = \bot$ or $M = \top$. -/
theorem isReducingSubspace_hardyShift_iff {M : Submodule ℂ TauCeti.HardySpace} :
    IsReducingSubspace TauCeti.hardyShift M ↔ M = ⊥ ∨ M = ⊤ := by
  rw [isReducingSubspace_iff]
  refine ⟨fun ⟨hM, hMo⟩ ↦ ?_, ?_⟩
  · have : CompleteSpace M := (mem_operatorLat_iff.mp hM).1.completeSpace_coe
    rcases mem_operatorLat_hardyShift_iff.mp hM with rfl | ⟨θ₁, h₁, hM_eq⟩
    · exact Or.inl rfl
    rcases mem_operatorLat_hardyShift_iff.mp hMo with hMo_bot | ⟨θ₂, h₂, hMo_eq⟩
    · exact Or.inr (by rw [← Submodule.orthogonal_orthogonal M, hMo_bot,
        Submodule.bot_orthogonal_eq_top])
    exfalso
    let w : TauCeti.HardySpace := TauCeti.toeplitz (θ₁ * θ₂) (TauCeti.hardyBasis 0)
    have hwM : w ∈ M := hM_eq ▸ mem_beurlingSubspace_iff.mpr
      ⟨TauCeti.toeplitz θ₂ (TauCeti.hardyBasis 0), by
        dsimp only [w]
        rw [toeplitz_mul_of_mem_apps h₁.mem_hardyMultiplierAlgebra h₂.mem_hardyMultiplierAlgebra,
          ContinuousLinearMap.comp_apply]⟩
    have hwMo : w ∈ Mᗮ := hMo_eq ▸ mem_beurlingSubspace_iff.mpr
      ⟨TauCeti.toeplitz θ₁ (TauCeti.hardyBasis 0), by
        dsimp only [w]
        rw [mul_comm θ₁ θ₂,
          toeplitz_mul_of_mem_apps h₂.mem_hardyMultiplierAlgebra h₁.mem_hardyMultiplierAlgebra,
          ContinuousLinearMap.comp_apply]⟩
    have hw0 : w = 0 := inner_self_eq_zero.mp ((Submodule.mem_orthogonal M w).mp hwMo w hwM)
    have hwnorm : ‖w‖ = 1 := by
      dsimp only [w]
      rw [TauCeti.norm_toeplitz_apply_eq_of_isInnerMultiplier (h₁.mul h₂),
        TauCeti.hardyBasis.orthonormal.1 0]
    rw [hw0, norm_zero] at hwnorm
    exact zero_ne_one hwnorm
  · rintro (rfl | rfl)
    · rw [Submodule.bot_orthogonal_eq_top]; exact ⟨bot_mem_operatorLat _, top_mem_operatorLat _⟩
    · rw [Submodule.top_orthogonal_eq_bot]; exact ⟨top_mem_operatorLat _, bot_mem_operatorLat _⟩

end IrreducibleShift

/-! ### Extremal Model-Space Invariance Under Composition Operators -/

section ExtremalModelSpaceInvariance

/-- A holomorphic self-map $\varphi$ of $B(0, 1)$ leaves every model space $\mathcal{Q}_\theta$
invariant under $C_\varphi$ if and only if $\varphi$ coincides with the identity map on
$B(0, 1)$. -/
theorem forall_innerModelSpace_mem_operatorLat_iff_eqOn_id
    {φ : ℂ → ℂ} (hφdiff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hφmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    (∀ θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
      TauCeti.IsInnerMultiplier θ →
        innerModelSpace θ ∈ operatorLat (TauCeti.HardySpace.compositionOp φ hφdiff hφmaps)) ↔
      ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = z := by
  constructor
  · intro hall
    have hα : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
    have hβ : (1 / 3 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
    obtain ⟨a, _, ha⟩ := (innerModelSpace_singlePole_ne_zero_mem_operatorLat_iff hα (by norm_num)
      le_rfl hφdiff hφmaps).mp (hall _ (isInnerMultiplier_singlePoleBlaschkeMultiplier hα 1))
    obtain ⟨b, _, hb⟩ := (innerModelSpace_singlePole_ne_zero_mem_operatorLat_iff hβ (by norm_num)
      le_rfl hφdiff hφmaps).mp (hall _ (isInnerMultiplier_singlePoleBlaschkeMultiplier hβ 1))
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have heq0 := (ha 0 h0).symm.trans (hb 0 h0)
    have heqα := (ha (1 / 2) hα).symm.trans (hb (1 / 2) hα)
    simp only [map_div₀, map_one, map_ofNat] at heq0 heqα
    have ha1 : a = 1 := by linear_combination 6 * heqα - 5 * heq0
    intro z hz; rw [ha z hz, ha1]; simp
  · intro heq θ _
    rw [compositionOp_eq_id_of_eqOn_id hφdiff hφmaps heq, operatorLat_id]
    exact isClosed_innerModelSpace θ

private lemma mobiusInvolution_mem_ball {γ w : ℂ}
    (hγ : γ ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    (γ - w) / (1 - starRingEnd ℂ γ * w) ∈ Metric.ball (0 : ℂ) 1 := by
  have hγ1 : ‖γ‖ < 1 := mem_ball_zero_iff.mp hγ
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hid : ‖1 - starRingEnd ℂ γ * w‖ ^ 2 - ‖γ - w‖ ^ 2 = (1 - ‖γ‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
      Complex.one_im]
    ring
  have hpos : 0 < (1 - ‖γ‖ ^ 2) * (1 - ‖w‖ ^ 2) :=
    mul_pos (by nlinarith [norm_nonneg γ]) (by nlinarith [norm_nonneg w])
  have hlt : ‖γ - w‖ < ‖1 - starRingEnd ℂ γ * w‖ := by
    nlinarith [norm_nonneg (γ - w), norm_nonneg (1 - starRingEnd ℂ γ * w)]
  rwa [mem_ball_zero_iff, norm_div, div_lt_one ((norm_nonneg _).trans_lt hlt)]

private lemma exists_lft_selfMap_sending_point_to_point {α β : ℂ}
    (hα : α ∈ Metric.ball (0 : ℂ) 1) (hβ : β ∈ Metric.ball (0 : ℂ) 1) :
    ∃ A B C D : ℂ, A * D - B * C ≠ 0 ∧
      Set.MapsTo (linearFractionalMap A B C D) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) ∧
      linearFractionalMap A B C D α = β := by
  let A : ℂ := 1 - β * starRingEnd ℂ α
  let B : ℂ := β - α
  let C : ℂ := starRingEnd ℂ β - starRingEnd ℂ α
  let D : ℂ := 1 - α * starRingEnd ℂ β
  have hdet : A * D - B * C ≠ 0 := by
    rw [show A * D - B * C = (1 - starRingEnd ℂ α * α) * (1 - starRingEnd ℂ β * β) by
      dsimp only [A, B, C, D]; ring]
    exact mul_ne_zero (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hα hα)
      (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hβ hβ)
  have hcomp (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
      linearFractionalMap A B C D z =
        (β - (α - z) / (1 - starRingEnd ℂ α * z)) /
          (1 - starRingEnd ℂ β * ((α - z) / (1 - starRingEnd ℂ α * z))) := by
    have hd₁ : 1 - starRingEnd ℂ α * z ≠ 0 := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz hα
    have hden_eq : C * z + D =
        (1 - starRingEnd ℂ α * z) *
          (1 - starRingEnd ℂ β * ((α - z) / (1 - starRingEnd ℂ α * z))) := by
      dsimp only [C, D]; field_simp [hd₁]; ring
    have hnum_eq : A * z + B =
        (1 - starRingEnd ℂ α * z) * (β - (α - z) / (1 - starRingEnd ℂ α * z)) := by
      dsimp only [A, B]; field_simp [hd₁]; ring
    rw [linearFractionalMap_apply, hnum_eq, hden_eq, mul_div_mul_left _ _ hd₁]
  refine ⟨A, B, C, D, hdet, fun z hz ↦ ?_, ?_⟩
  · rw [hcomp z hz]; exact mobiusInvolution_mem_ball hβ (mobiusInvolution_mem_ball hα hz)
  · rw [hcomp α hα, sub_self, zero_div, sub_zero, mul_zero, sub_zero, div_one]

private lemma beurlingSubspace_divShiftInner_mem_operatorLat_lft_of_forall
    {θ : LinfT} (hθ : TauCeti.IsInnerMultiplier θ) (hθ0 : innerDiskFunction θ 0 = 0)
    (hall : ∀ (φ : ℂ → ℂ) (hφdiff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
        (hφmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)),
      innerModelSpace θ ∈ operatorLat (TauCeti.HardySpace.compositionOp φ hφdiff hφmaps))
    {A B C D : ℂ} (hdet : A * D - B * C ≠ 0)
    (hσmaps : Set.MapsTo (linearFractionalMap A B C D)
      (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    beurlingSubspace (divShiftInner θ) ∈ operatorLat
      (TauCeti.HardySpace.compositionOp (linearFractionalMap A B C D)
        (differentiableOn_linearFractionalMap_of_mapsTo_ball hdet hσmaps) hσmaps) := by
  let a : ℂ := starRingEnd ℂ A
  let b : ℂ := -starRingEnd ℂ C
  let c : ℂ := -starRingEnd ℂ B
  let d : ℂ := starRingEnd ℂ D
  have ha_det : a * d - b * c ≠ 0 := by
    rw [show a * d - b * c = starRingEnd ℂ (A * D - B * C) by
      dsimp only [a, b, c, d]; rw [map_sub, map_mul, map_mul]; ring]
    exact (map_ne_zero (starRingEnd ℂ)).mpr hdet
  have hφmaps : Set.MapsTo (linearFractionalMap a b c d)
      (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
    rw [show linearFractionalMap a b c d = cowenDualMap A B C D from
      (cowenDualMap_def A B C D).symm]
    exact cowenDualMap_mapsTo_ball hdet hσmaps
  have hdual_eq (z : ℂ) : cowenDualMap a b c d z = linearFractionalMap A B C D z := by
    rw [cowenDualMap_apply, linearFractionalMap_apply]; dsimp only [a, b, c, d]
    simp only [map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring_nf
  have hbeurl := ((innerModelSpace_mem_operatorLat_linearFractionalMap_tfae_of_ne_zero
    hθ hθ0 ha_det hφmaps).out 1 4).mp
    (hall (linearFractionalMap a b c d)
      (differentiableOn_linearFractionalMap_of_mapsTo_ball ha_det hφmaps) hφmaps)
  rwa [TauCeti.HardySpace.compositionOp_congr
    (cowenDualMap_differentiableOn ha_det hφmaps) (cowenDualMap_mapsTo_ball ha_det hφmaps)
    (differentiableOn_linearFractionalMap_of_mapsTo_ball hdet hσmaps) hσmaps
    fun z _ ↦ hdual_eq z] at hbeurl

/-- For an inner multiplier $\theta$, the model space $\mathcal{Q}_\theta$ belongs to
$\mathrm{Lat}\, C_\varphi$ for every holomorphic self-map $\varphi$ of $B(0, 1)$ if and only if
$\theta = \alpha e_1$ or $\theta = \alpha \cdot 1$ for some unimodular constant $\alpha \in S^1$. -/
theorem forall_selfMap_innerModelSpace_mem_operatorLat_iff
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ) :
    (∀ (φ : ℂ → ℂ) (hφdiff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
        (hφmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)),
      innerModelSpace θ ∈ operatorLat (TauCeti.HardySpace.compositionOp φ hφdiff hφmaps)) ↔
      ∃ α : Circle, θ = (α : ℂ) • fourierLp (T := 1) ∞ 1 ∨ θ = (α : ℂ) • 1 := by
  constructor
  · intro hall
    by_cases hbot : innerModelSpace θ = ⊥
    · obtain ⟨α, hα⟩ := (innerModelSpace_eq_bot_iff hθ).mp hbot
      exact ⟨α, Or.inr hα⟩
    · have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
      have hθ0 : innerDiskFunction θ 0 = 0 :=
        (innerModelSpace_mem_operatorLat_compositionOp_const_iff_of_ne_bot hθ hbot h0_mem).mp
          (hall (fun _ ↦ 0) (differentiableOn_const 0) (fun _ _ ↦ h0_mem))
      let ω := divShiftInner θ
      have hω : TauCeti.IsInnerMultiplier ω := isInnerMultiplier_divShiftInner hθ hθ0
      have hω_nz : ∀ z ∈ Metric.ball (0 : ℂ) 1, innerDiskFunction ω z ≠ 0 := by
        intro α hα hωα
        obtain ⟨β, hβ, hωβ⟩ := exists_mem_ball_innerDiskFunction_ne_zero hω
        obtain ⟨A, B, C, D, hdet, hσmaps, hσα⟩ := exists_lft_selfMap_sending_point_to_point hα hβ
        have hlat_σ := beurlingSubspace_divShiftInner_mem_operatorLat_lft_of_forall
          hθ hθ0 hall hdet hσmaps
        obtain ⟨ψ, _, hquot⟩ := hasHolomorphicQuotientIn_iff.mp
          ((beurlingSubspace_mem_operatorLat_iff_schur hω
            (differentiableOn_linearFractionalMap_of_mapsTo_ball hdet hσmaps) hσmaps).mp hlat_σ)
        have hzero := hquot α hα
        rw [Function.comp_apply, hσα, hωα, zero_mul] at hzero
        exact hωβ hzero
      have hdet_half : (1 / 2 : ℂ) * 1 - 0 * 0 ≠ 0 := by norm_num
      have hmaps_half : Set.MapsTo (fun z : ℂ ↦ z / 2)
          (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
        rw [mem_ball_zero_iff] at hz ⊢; rw [norm_div, Complex.norm_ofNat]; linarith [norm_nonneg z]
      have hmaps_lft_half : Set.MapsTo (linearFractionalMap (1 / 2) 0 0 1)
          (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
        rw [show linearFractionalMap (1 / 2) 0 0 1 z = z / 2 by
          rw [linearFractionalMap_apply]; ring]
        exact hmaps_half hz
      have hlat_half := beurlingSubspace_divShiftInner_mem_operatorLat_lft_of_forall
        hθ hθ0 hall hdet_half hmaps_lft_half
      rw [TauCeti.HardySpace.compositionOp_congr
        (differentiableOn_linearFractionalMap_of_mapsTo_ball hdet_half hmaps_lft_half)
        hmaps_lft_half (differentiableOn_id.div_const 2) hmaps_half
        fun z _ ↦ by rw [linearFractionalMap_apply]; ring] at hlat_half
      obtain ⟨α, hω_eq⟩ := eq_circle_smul_one_of_beurlingSubspace_mem_operatorLat_half
        hω (hω_nz 0 h0_mem) hlat_half
      refine ⟨α, Or.inl ?_⟩
      calc θ = fourierLp (T := 1) ∞ 1 * ω := (fourierLp_one_mul_divShiftInner θ).symm
        _ = fourierLp (T := 1) ∞ 1 * ((α : ℂ) • 1) := by rw [hω_eq]
        _ = (α : ℂ) • fourierLp (T := 1) ∞ 1 := by rw [mul_smul_comm, mul_one]
  · rintro ⟨α, rfl | hconst⟩ φ hφdiff hφmaps
    · rw [innerModelSpace_circle_smul, fourierLp_one_eq_singlePole_zero_one]
      exact innerModelSpace_singlePole_zero_one_mem_operatorLat hφdiff hφmaps
    · rw [(innerModelSpace_eq_bot_iff hθ).mpr ⟨α, hconst⟩]; exact bot_mem_operatorLat _

/-- Disk-function formulation of `forall_selfMap_innerModelSpace_mem_operatorLat_iff`: an inner
multiplier $\theta$ leaves $\mathcal{Q}_\theta$ invariant under every composition operator on
$H^2(\mathbb{D})$ if and only if its disk function on $B(0, 1)$ is either $z \mapsto \alpha z$ or
the constant $\alpha$ for some $\alpha \in \mathbb{C}$ with $\|\alpha\| = 1$. -/
theorem forall_selfMap_innerModelSpace_mem_operatorLat_iff_disk
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ) :
    (∀ (φ : ℂ → ℂ) (hφdiff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
        (hφmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)),
      innerModelSpace θ ∈ operatorLat (TauCeti.HardySpace.compositionOp φ hφdiff hφmaps)) ↔
      ∃ α : ℂ, ‖α‖ = 1 ∧
        ((∀ z ∈ Metric.ball (0 : ℂ) 1, innerDiskFunction θ z = α * z) ∨
          (∀ z ∈ Metric.ball (0 : ℂ) 1, innerDiskFunction θ z = α)) := by
  rw [forall_selfMap_innerModelSpace_mem_operatorLat_iff hθ]
  constructor
  · rintro ⟨u, rfl | rfl⟩
    · refine ⟨(u : ℂ), Circle.norm_coe u, Or.inl fun z _ ↦ ?_⟩
      rw [innerDiskFunction_smul, innerDiskFunction_fourierLp_one]
    · exact ⟨(u : ℂ), Circle.norm_coe u, Or.inr fun z _ ↦ innerDiskFunction_circle_smul_one u z⟩
  · rintro ⟨α, hα_norm, hlin | hconst⟩
    · let u : Circle := ⟨α, mem_sphere_zero_iff_norm.mpr hα_norm⟩
      refine ⟨u, Or.inl (eq_of_eqOn_innerDiskFunction hθ.mem_hardyMultiplierAlgebra
        ((TauCeti.isInnerMultiplier_fourierLp_natCast 1).smul_circle u).mem_hardyMultiplierAlgebra
        fun z hz ↦ ?_)⟩
      rw [hlin z hz, innerDiskFunction_smul, innerDiskFunction_fourierLp_one]
    · let u : Circle := ⟨α, mem_sphere_zero_iff_norm.mpr hα_norm⟩
      refine ⟨u, Or.inr (eq_of_eqOn_innerDiskFunction hθ.mem_hardyMultiplierAlgebra
        (TauCeti.isInnerMultiplier_one.smul_circle u).mem_hardyMultiplierAlgebra fun z hz ↦ ?_)⟩
      rw [hconst z hz, innerDiskFunction_circle_smul_one]

end ExtremalModelSpaceInvariance

/-! ### Reducing Subspace Property of Single-Pole Model Spaces -/

section ReducingSinglePole

/-- The one-dimensional constant-function model space $\mathcal{Q}_z$ reduces $C_\varphi$ if and
only if $\varphi(z) = z \psi(z)$ on $B(0, 1)$ for some Schur-class function
$\psi \in \mathcal{S}(\mathbb{D})$. -/
theorem isReducingSubspace_innerModelSpace_singlePole_zero_one_iff
    {φ : ℂ → ℂ} (hφdiff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hφmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    IsReducingSubspace (TauCeti.HardySpace.compositionOp φ hφdiff hφmaps)
        (innerModelSpace (singlePoleBlaschkeMultiplier 0 (Metric.mem_ball_self zero_lt_one) 1)) ↔
      ∃ ψ : ℂ → ℂ, IsSchurOnDisk ψ ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = z * ψ z := by
  let θ := singlePoleBlaschkeMultiplier 0 (Metric.mem_ball_self zero_lt_one) 1
  have hθ : TauCeti.IsInnerMultiplier θ := isInnerMultiplier_singlePoleBlaschkeMultiplier _ 1
  rw [isReducingSubspace_innerModelSpace_iff hθ,
    and_iff_right (innerModelSpace_singlePole_zero_one_mem_operatorLat hφdiff hφmaps),
    beurlingSubspace_mem_operatorLat_iff_schur hθ hφdiff hφmaps, hasHolomorphicQuotientIn_iff]
  refine exists_congr fun ψ ↦ and_congr_right fun _ ↦ forall₂_congr fun z hz ↦ ?_
  rw [Function.comp_apply, innerDiskFunction_singlePoleBlaschkeMultiplier _ 1 (hφmaps hz),
    innerDiskFunction_singlePoleBlaschkeMultiplier _ 1 hz]
  simp

/-- For $n \ge 2$, the polynomial model space $\mathcal{Q}_{z^n}$ reduces $C_\varphi$ if and only
if $\varphi(z) = c z$ on $B(0, 1)$ for some scalar $c \in \mathbb{C}$ with $\|c\| \le 1$. -/
theorem isReducingSubspace_innerModelSpace_singlePole_zero_ge_two_iff
    {n : ℕ} (hn : 2 ≤ n)
    {φ : ℂ → ℂ} (hφdiff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hφmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    IsReducingSubspace (TauCeti.HardySpace.compositionOp φ hφdiff hφmaps)
        (innerModelSpace (singlePoleBlaschkeMultiplier 0 (Metric.mem_ball_self zero_lt_one) n)) ↔
      ∃ c : ℂ, ‖c‖ ≤ 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = c * z := by
  let θ := singlePoleBlaschkeMultiplier 0 (Metric.mem_ball_self zero_lt_one) n
  have hθ : TauCeti.IsInnerMultiplier θ := isInnerMultiplier_singlePoleBlaschkeMultiplier _ n
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hθ_eval (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1) : innerDiskFunction θ w = w ^ n := by
    rw [innerDiskFunction_singlePoleBlaschkeMultiplier _ n hw]; simp
  rw [isReducingSubspace_innerModelSpace_iff hθ]
  constructor
  · rintro ⟨hmodel, hbeurl⟩
    obtain ⟨a, b, hφ_eq⟩ :=
      (innerModelSpace_singlePole_zero_mem_operatorLat_iff (by omega) hφdiff hφmaps).mp hmodel
    obtain ⟨ψ, _, hquot⟩ := hasHolomorphicQuotientIn_iff.mp
      ((beurlingSubspace_mem_operatorLat_iff_schur hθ hφdiff hφmaps).mp hbeurl)
    have hφ0_pow : (φ 0) ^ n = 0 := by
      have hq0 := hquot 0 h0
      rwa [Function.comp_apply, hθ_eval (φ 0) (hφmaps h0), hθ_eval 0 h0,
        zero_pow (by omega), zero_mul] at hq0
    have ha0 : a = 0 := by
      have hφ0 : φ 0 = 0 := (pow_eq_zero_iff (by omega)).mp hφ0_pow
      simpa [hφ0] using (hφ_eq 0 h0).symm
    have hφ_lin (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) : φ z = b * z := by
      rw [hφ_eq z hz, ha0, zero_add]
    have hb_le : ‖b‖ ≤ 1 := by
      simpa using norm_add_norm_le_one_of_affine_mapsTo_ball hφmaps
        (a := 0) (b := b) fun z hz ↦ by rw [hφ_lin z hz, zero_add]
    exact ⟨b, hb_le, hφ_lin⟩
  · rintro ⟨c, hc_le, hφ_lin⟩
    refine ⟨(innerModelSpace_singlePole_zero_mem_operatorLat_iff (by omega) hφdiff hφmaps).mpr
      ⟨0, c, fun z hz ↦ by rw [hφ_lin z hz, zero_add]⟩, ?_⟩
    rw [beurlingSubspace_mem_operatorLat_iff_schur hθ hφdiff hφmaps, hasHolomorphicQuotientIn_iff]
    refine ⟨fun _ ↦ c ^ n, isSchurOnDisk_iff.mpr ⟨differentiableOn_const (c ^ n), fun _ _ ↦ by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg c) hc_le⟩, fun z hz ↦ ?_⟩
    rw [Function.comp_apply, hθ_eval (φ z) (hφmaps hz), hθ_eval z hz, hφ_lin z hz, mul_pow,
      mul_comm]

/-- For $\alpha \in B(0, 1)$ with $\alpha \ne 0$ and $n \ge 1$, the single-pole model space
$\mathcal{Q}_{b_\alpha^n}$ reduces $C_\varphi$ if and only if $\varphi$ is the identity map on
$B(0, 1)$. -/
theorem isReducingSubspace_innerModelSpace_singlePole_ne_zero_iff
    {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) (hα0 : α ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {φ : ℂ → ℂ} (hφdiff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hφmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    IsReducingSubspace (TauCeti.HardySpace.compositionOp φ hφdiff hφmaps)
        (innerModelSpace (singlePoleBlaschkeMultiplier α hα n)) ↔
      ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = z := by
  let θ := singlePoleBlaschkeMultiplier α hα n
  have hθ : TauCeti.IsInnerMultiplier θ := isInnerMultiplier_singlePoleBlaschkeMultiplier hα n
  constructor
  · intro hred
    obtain ⟨hmodel, hbeurl⟩ := (isReducingSubspace_innerModelSpace_iff hθ _).mp hred
    obtain ⟨c, _, hφ_eq⟩ :=
      (innerModelSpace_singlePole_ne_zero_mem_operatorLat_iff hα hα0 hn hφdiff hφmaps).mp hmodel
    have hθα : innerDiskFunction θ α = 0 := by
      rw [innerDiskFunction_singlePoleBlaschkeMultiplier hα n hα, sub_self, zero_div,
        zero_pow (by omega)]
    have hord := (blaschke_beurlingSubspace_mem_operatorLat_compositionOp_iff
      (isBlaschkeMultiplier_singlePoleBlaschkeMultiplier hα n) hφdiff hφmaps).mp hbeurl α hα hθα
    have hord_ne : analyticOrderAt (innerDiskFunction θ) α ≠ 0 :=
      (analyticOnNhd_innerDiskFunction θ α hα).analyticOrderAt_ne_zero.mpr hθα
    have hcomp_ord_ne : analyticOrderAt (innerDiskFunction θ ∘ φ) α ≠ 0 :=
      fun h0 ↦ hord_ne (le_antisymm (h0 ▸ hord) _root_.zero_le)
    have hθφα : innerDiskFunction θ (φ α) = 0 :=
      ((analyticOnNhd_innerDiskFunction θ (φ α) (hφmaps hα)).comp
        (hφdiff.analyticOnNhd isOpen_ball α hα)).analyticOrderAt_ne_zero.mp hcomp_ord_ne
    rw [innerDiskFunction_singlePoleBlaschkeMultiplier hα n (hφmaps hα),
      pow_eq_zero_iff (by omega), div_eq_zero_iff] at hθφα
    have hφα_eq : φ α = α := sub_eq_zero.mp
      (hθφα.resolve_right (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball (hφmaps hα) hα))
    have hβ0 : starRingEnd ℂ α ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hα0
    have hfix := (hφ_eq α hα).symm.trans hφα_eq
    have hprod : (1 - c) * (1 - starRingEnd ℂ α * α) = 0 := by
      have hmul := congrArg (fun w : ℂ ↦ starRingEnd ℂ α * w) hfix
      rw [mul_add, mul_div_cancel₀ _ hβ0] at hmul; linear_combination hmul
    have hc1 : c = 1 := (sub_eq_zero.mp
      ((mul_eq_zero.mp hprod).resolve_right
        (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hα hα))).symm
    intro z hz; rw [hφ_eq z hz, hc1, sub_self, zero_div, zero_add, one_mul]
  · intro heq
    rw [compositionOp_eq_id_of_eqOn_id hφdiff hφmaps heq, isReducingSubspace_id]
    exact isClosed_innerModelSpace θ

/-- Unified branch-by-branch characterization of when a single-pole model space
$\mathcal{Q}_{b_\alpha^n}$ ($\alpha \in B(0, 1)$, $n \ge 1$) reduces $C_\varphi$. -/
theorem isReducingSubspace_innerModelSpace_singlePole_iff
    {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) {n : ℕ} (hn : 1 ≤ n)
    {φ : ℂ → ℂ} (hφdiff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hφmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    IsReducingSubspace (TauCeti.HardySpace.compositionOp φ hφdiff hφmaps)
        (innerModelSpace (singlePoleBlaschkeMultiplier α hα n)) ↔
      if α = 0 then
        if n = 1 then ∃ ψ : ℂ → ℂ, IsSchurOnDisk ψ ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = z * ψ z
        else ∃ c : ℂ, ‖c‖ ≤ 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = c * z
      else ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = z := by
  by_cases hα0 : α = 0
  · subst hα0; simp only [↓reduceIte]
    by_cases hn1 : n = 1
    · subst hn1; simp only [↓reduceIte]
      exact isReducingSubspace_innerModelSpace_singlePole_zero_one_iff hφdiff hφmaps
    · simp only [hn1, ↓reduceIte]
      exact isReducingSubspace_innerModelSpace_singlePole_zero_ge_two_iff (by omega) hφdiff hφmaps
  · simp only [hα0, ↓reduceIte]
    exact isReducingSubspace_innerModelSpace_singlePole_ne_zero_iff hα hα0 hn hφdiff hφmaps

/-- Existential formulation of `isReducingSubspace_innerModelSpace_singlePole_iff`: for
$\alpha \in B(0, 1)$ and $n \ge 1$, $\mathcal{Q}_{b_\alpha^n}$ reduces $C_\varphi$ if and only if
there exist a scalar $c \in \mathbb{C}$ with $\|c\| \le 1$ and a Schur function
$\psi \in \mathcal{S}(\mathbb{D})$ representing $\varphi$ across the three cases $(\alpha = 0,
n = 1)$, $(\alpha = 0, n \ge 2)$, and $\alpha \ne 0$. -/
theorem isReducingSubspace_innerModelSpace_singlePole_iff_exists
    {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) {n : ℕ} (hn : 1 ≤ n)
    {φ : ℂ → ℂ} (hφdiff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hφmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    IsReducingSubspace (TauCeti.HardySpace.compositionOp φ hφdiff hφmaps)
        (innerModelSpace (singlePoleBlaschkeMultiplier α hα n)) ↔
      ∃ (c : ℂ) (ψ : ℂ → ℂ), ‖c‖ ≤ 1 ∧ IsSchurOnDisk ψ ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          φ z = if α = 0 then (if n = 1 then z * ψ z else c * z) else z := by
  rw [isReducingSubspace_innerModelSpace_singlePole_iff hα hn hφdiff hφmaps]
  have h0_schur : IsSchurOnDisk (fun _ : ℂ ↦ (0 : ℂ)) :=
    isSchurOnDisk_iff.mpr ⟨differentiableOn_const 0, fun _ _ ↦ by simp⟩
  by_cases hα0 : α = 0
  · subst hα0; simp only [↓reduceIte]
    by_cases hn1 : n = 1
    · subst hn1; simp only [↓reduceIte]
      exact ⟨fun ⟨ψ, hψ, heq⟩ ↦ ⟨0, ψ, by simp, hψ, heq⟩, fun ⟨_, ψ, _, hψ, heq⟩ ↦ ⟨ψ, hψ, heq⟩⟩
    · simp only [hn1, ↓reduceIte]
      exact ⟨fun ⟨c, hc, heq⟩ ↦ ⟨c, fun _ ↦ 0, hc, h0_schur, heq⟩,
        fun ⟨c, _, hc, _, heq⟩ ↦ ⟨c, hc, heq⟩⟩
  · simp only [hα0, ↓reduceIte]
    exact ⟨fun heq ↦ ⟨0, fun _ ↦ 0, by simp, h0_schur, heq⟩, fun ⟨_, _, _, _, heq⟩ ↦ heq⟩

end ReducingSinglePole

/-! ### Concrete Non-Degenerate Intended-Domain Benchmarks -/

section IntendedDomainBenchmarks

/-- Concrete two-factor Blaschke and non-affine Möbius benchmark: for $\alpha = 1/2$,
$\theta(z) = z \frac{z - 1/2}{1 - z/2}$, and $\varphi(z) = \frac{2 z}{4 - z}$, the two-dimensional
model space $\mathcal{Q}_\theta$ is $C_\varphi$-invariant, $\varphi$ is genuinely non-affine on
$B(0, 1)$, and $\mathcal{Q}_\theta$ does not reduce $C_\varphi$. -/
theorem benchmark_originAndPoint_nonAffineMobius :
    ∃ (hα : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1)
      (hφdiff : DifferentiableOn ℂ (fun z : ℂ ↦ (2 * z) / (4 - z)) (Metric.ball (0 : ℂ) 1))
      (hφmaps : Set.MapsTo (fun z : ℂ ↦ (2 * z) / (4 - z))
        (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)),
      Module.finrank ℂ (innerModelSpace (originAndPointBlaschkeMultiplier (1 / 2) hα)) = 2 ∧
        innerModelSpace (originAndPointBlaschkeMultiplier (1 / 2) hα) ∈
          operatorLat (TauCeti.HardySpace.compositionOp _ hφdiff hφmaps) ∧
        (¬ ∃ A B : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) 1, (2 * z) / (4 - z) = A + B * z) ∧
        ¬ IsReducingSubspace (TauCeti.HardySpace.compositionOp _ hφdiff hφmaps)
            (innerModelSpace (originAndPointBlaschkeMultiplier (1 / 2) hα)) := by
  have hα : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  let φ : ℂ → ℂ := fun z ↦ (2 * z) / (4 - z)
  have hdet : (2 : ℂ) * 4 - 0 * (-1) ≠ 0 := by norm_num
  have hlft_maps : Set.MapsTo (linearFractionalMap 2 0 (-1) 4)
      (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
    rw [mapsTo_linearFractionalMap_ball_iff hdet]
    simp only [map_ofNat, map_neg, map_one]; norm_num
  have hφ_eq_lft (z : ℂ) : φ z = linearFractionalMap 2 0 (-1) 4 z := by
    dsimp only [φ]; rw [linearFractionalMap_apply]; ring_nf
  have hφmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    fun z hz ↦ (hφ_eq_lft z).symm ▸ hlft_maps hz
  have hφdiff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) :=
    (differentiableOn_linearFractionalMap_of_mapsTo_ball hdet hlft_maps).congr fun z _ ↦ hφ_eq_lft z
  refine ⟨hα, hφdiff, hφmaps, finrank_innerModelSpace_originAndPointBlaschkeMultiplier hα,
    ?_, ?_, ?_⟩
  · refine (innerModelSpace_originAndPointBlaschkeMultiplier_mem_operatorLat_iff
      hα (by norm_num) hφdiff hφmaps).mpr ⟨1, -1 / 4, Or.inl one_ne_zero, fun z hz ↦ ?_⟩
    have hz4 : (4 : ℂ) - z ≠ 0 := sub_ne_zero.mpr fun heq ↦ by
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz; rw [← heq] at hz1; norm_num at hz1
    dsimp only [φ]; simp only [map_div₀, map_one, map_ofNat]
    have hden2 : (1 / 2 : ℂ) * (1 + -1 / 4 * z) ≠ 0 := by
      rw [show (1 / 2 : ℂ) * (1 + -1 / 4 * z) = (4 - z) / 8 by ring]
      exact div_ne_zero hz4 (by norm_num)
    rw [div_eq_div_iff hz4 hden2]; ring
  · rintro ⟨A, B, haff⟩
    have h0 := haff 0 (mem_ball_self zero_lt_one)
    have hpos := haff (1 / 2) hα
    have hneg := haff (-1 / 2) (by rw [mem_ball_zero_iff]; norm_num)
    have hcontra : (4 / 63 : ℂ) = 0 := by linear_combination hpos + hneg - 2 * h0
    norm_num at hcontra
  · intro hred
    have hθ_in := isInnerMultiplier_originAndPointBlaschkeMultiplier hα
    obtain ⟨_, hbeurl⟩ := (isReducingSubspace_innerModelSpace_iff hθ_in _).mp hred
    obtain ⟨ψ, _, hquot⟩ := hasHolomorphicQuotientIn_iff.mp
      ((beurlingSubspace_mem_operatorLat_iff_schur hθ_in hφdiff hφmaps).mp hbeurl)
    have hhalf := hquot (1 / 2) hα
    rw [Function.comp_apply,
      innerDiskFunction_originAndPointBlaschkeMultiplier hα (hφmaps hα),
      innerDiskFunction_originAndPointBlaschkeMultiplier hα hα] at hhalf
    dsimp only [φ] at hhalf; simp only [map_div₀, map_one, map_ofNat] at hhalf; norm_num at hhalf

/-- Concrete cubic single-pole polynomial model space benchmark separating $C_\varphi$-invariance
from reducibility: for $\theta(z) = z^3$, $\varphi_1(z) = \frac{1}{3} + \frac{1}{2} z$ leaves the
three-dimensional model space $\mathcal{Q}_{z^3}$ invariant without reducing $C_{\varphi_1}$,
whereas $\varphi_2(z) = \frac{1}{2} z$ makes $\mathcal{Q}_{z^3}$ reduce $C_{\varphi_2}$. -/
theorem benchmark_singlePole_cubic_affine_vs_reducing :
    ∃ (hφ₁diff : DifferentiableOn ℂ (fun z : ℂ ↦ 1 / 3 + (1 / 2) * z) (Metric.ball (0 : ℂ) 1))
      (hφ₁maps : Set.MapsTo (fun z : ℂ ↦ 1 / 3 + (1 / 2) * z)
        (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
      (hφ₂diff : DifferentiableOn ℂ (fun z : ℂ ↦ (1 / 2) * z) (Metric.ball (0 : ℂ) 1))
      (hφ₂maps : Set.MapsTo (fun z : ℂ ↦ (1 / 2) * z)
        (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)),
      Module.finrank ℂ
          (innerModelSpace (singlePoleBlaschkeMultiplier 0 (Metric.mem_ball_self zero_lt_one) 3)) =
          3 ∧
        innerModelSpace (singlePoleBlaschkeMultiplier 0 (Metric.mem_ball_self zero_lt_one) 3) ∈
          operatorLat (TauCeti.HardySpace.compositionOp _ hφ₁diff hφ₁maps) ∧
        ¬ IsReducingSubspace (TauCeti.HardySpace.compositionOp _ hφ₁diff hφ₁maps)
            (innerModelSpace
              (singlePoleBlaschkeMultiplier 0 (Metric.mem_ball_self zero_lt_one) 3)) ∧
        IsReducingSubspace (TauCeti.HardySpace.compositionOp _ hφ₂diff hφ₂maps)
          (innerModelSpace
            (singlePoleBlaschkeMultiplier 0 (Metric.mem_ball_self zero_lt_one) 3)) := by
  let φ₁ : ℂ → ℂ := fun z ↦ 1 / 3 + (1 / 2) * z
  let φ₂ : ℂ → ℂ := fun z ↦ (1 / 2) * z
  have hφ₁diff : DifferentiableOn ℂ φ₁ (Metric.ball (0 : ℂ) 1) :=
    (differentiableOn_const (1 / 3)).add ((differentiableOn_const (1 / 2)).mul differentiableOn_id)
  have hφ₁maps : Set.MapsTo φ₁ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz ⊢; dsimp only [φ₁]
    calc ‖(1 / 3 : ℂ) + (1 / 2) * z‖
        ≤ ‖(1 / 3 : ℂ)‖ + ‖(1 / 2 : ℂ) * z‖ := norm_add_le _ _
      _ = 1 / 3 + (1 / 2) * ‖z‖ := by rw [norm_mul]; norm_num
      _ < 1 := by linarith
  have hφ₂diff : DifferentiableOn ℂ φ₂ (Metric.ball (0 : ℂ) 1) :=
    (differentiableOn_const (1 / 2)).mul differentiableOn_id
  have hφ₂maps : Set.MapsTo φ₂ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz ⊢; dsimp only [φ₂]
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; linarith
  refine ⟨hφ₁diff, hφ₁maps, hφ₂diff, hφ₂maps,
    finrank_innerModelSpace_singlePoleBlaschkeMultiplier _ 3,
    (innerModelSpace_singlePole_zero_mem_operatorLat_iff (by norm_num) hφ₁diff hφ₁maps).mpr
      ⟨1 / 3, 1 / 2, fun _ _ ↦ rfl⟩, ?_,
    (isReducingSubspace_innerModelSpace_singlePole_zero_ge_two_iff (by norm_num)
      hφ₂diff hφ₂maps).mpr ⟨1 / 2, by norm_num, fun _ _ ↦ rfl⟩⟩
  rw [isReducingSubspace_innerModelSpace_singlePole_zero_ge_two_iff (by norm_num) hφ₁diff hφ₁maps]
  rintro ⟨c, _, hc⟩
  have h0 := hc 0 (mem_ball_self zero_lt_one); dsimp only [φ₁] at h0; norm_num at h0

private lemma innerDiskFunction_atomicSingularInner_one {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    innerDiskFunction (TauCeti.atomicSingularInner 1) w =
      Complex.exp (-(1 : ℂ) * (1 + w) / (1 - w)) := by
  rw [innerDiskFunction_def,
    TauCeti.diskFunction_toeplitz_atomicSingularInner 1 zero_le_one (TauCeti.hardyBasis 0)
      (mem_ball_zero_iff.mp hw),
    Complex.ofReal_one, TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero, mul_one]

private lemma not_isBlaschkeMultiplier_fourierLp_one_mul_atomicSingularInner_one :
    ¬ TauCeti.IsBlaschkeMultiplier (fourierLp (T := 1) ∞ 1 * TauCeti.atomicSingularInner 1) := by
  let θ : LinfT := fourierLp (T := 1) ∞ 1 * TauCeti.atomicSingularInner 1
  have h1 : TauCeti.IsInnerMultiplier (fourierLp (T := 1) ∞ 1) :=
    TauCeti.isInnerMultiplier_fourierLp_natCast 1
  have hS := TauCeti.isInnerMultiplier_atomicSingularInner 1 zero_le_one
  have hθ_eval (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
      innerDiskFunction θ w = w * Complex.exp (-(1 : ℂ) * (1 + w) / (1 - w)) := by
    dsimp only [θ]
    rw [innerDiskFunction_mul h1.mem_hardyMultiplierAlgebra hS.mem_hardyMultiplierAlgebra hw,
      innerDiskFunction_fourierLp_one, innerDiskFunction_atomicSingularInner_one hw]
  rintro hb
  rcases TauCeti.isBlaschkeMultiplier_iff.mp hb with ⟨_, ι, _, u, z, hz, hmap⟩
  have hzk_zero (k : ι) : z k = 0 := by
    have hB0 : Complex.blaschkeSeqMap u z (z k) = 0 := by
      simpa only [Complex.coe_blaschkeSeqHInfty_apply] using
        (Complex.coe_blaschkeSeqHInfty_eq_zero_iff u hz ⟨z k, hz.1 k⟩).mpr ⟨k, rfl⟩
    have hθzk : innerDiskFunction θ (z k) = 0 := by
      rw [innerDiskFunction_def, hmap (z k) (hz.1 k), hB0]
    rw [hθ_eval (z k) (hz.1 k), mul_eq_zero] at hθzk
    exact hθzk.resolve_right (Complex.exp_ne_zero _)
  have hsum1 : Summable (fun _ : ι ↦ (1 : ℝ)) :=
    hz.2.congr fun k ↦ by rw [hzk_zero k, norm_zero, sub_zero]
  have hfin_univ : (Set.univ : Set ι).Finite := by
    have h := hsum1.tendsto_cofinite_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    rw [Filter.eventually_cofinite] at h
    exact h.subset fun _ _ ↦ by norm_num
  have : Finite ι := Set.finite_univ_iff.mp hfin_univ
  cases nonempty_fintype ι
  let m : ℕ := Fintype.card ι
  have hpow (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
      w * Complex.exp (-(1 : ℂ) * (1 + w) / (1 - w)) = (u : ℂ) * w ^ m := by
    rw [← hθ_eval w hw, innerDiskFunction_def, hmap w hw, Complex.blaschkeSeqMap_def, tprod_fintype]
    congr 1
    calc ∏ k : ι, Complex.normalizedBlaschkeFactor (z k) w
        = ∏ _ : ι, w := Finset.prod_congr rfl fun k _ ↦ by
            rw [hzk_zero k, Complex.normalizedBlaschkeFactor_zero]
      _ = w ^ m := by rw [Finset.prod_const, Finset.card_univ]
  have hn1 := congrArg norm (hpow (1 / 2) (by rw [mem_ball_zero_iff]; norm_num))
  have hn2 := congrArg norm (hpow (-1 / 2) (by rw [mem_ball_zero_iff]; norm_num))
  rw [norm_mul, norm_mul, Circle.norm_coe, one_mul, norm_pow, Complex.norm_exp,
    show (-(1 : ℂ) * (1 + 1 / 2) / (1 - 1 / 2)).re = -3 by norm_num] at hn1
  rw [norm_mul, norm_mul, Circle.norm_coe, one_mul, norm_pow, Complex.norm_exp,
    show (-(1 : ℂ) * (1 + -1 / 2) / (1 - -1 / 2)).re = -1 / 3 by norm_num] at hn2
  rw [show ‖(-1 / 2 : ℂ)‖ = ‖(1 / 2 : ℂ)‖ by rw [← norm_neg]; norm_num, ← hn1] at hn2
  have hexp_eq : Real.exp (-3) = Real.exp (-1 / 3) :=
    mul_left_cancel₀ (by norm_num : (‖(1 / 2 : ℂ)‖ : ℝ) ≠ 0) hn2.symm
  have hlin := Real.exp_injective hexp_eq
  norm_num at hlin

/-- Concrete infinite-dimensional singular inner and parabolic linear fractional benchmark:
for $\theta(z) = z \exp\!\left(-\frac{1 + z}{1 - z}\right)$ and the normalized self-dual parabolic
linear fractional transformation $\varphi(z) = \frac{(1/2) z + 1/2}{(-1/2) z + 3/2} =
\frac{z + 1}{3 - z}$, $\theta$ is an origin-vanishing non-Blaschke inner multiplier, $\varphi$ is
a non-affine holomorphic self-map of $B(0, 1)$, $\mathcal{Q}_\theta \in \mathrm{Lat}\, C_\varphi$,
and $\mathcal{Q}_\theta$ does not reduce $C_\varphi$. -/
theorem benchmark_singularInner_parabolicLFT :
    ∃ (hdet : (1 / 2 : ℂ) * (3 / 2) - (1 / 2) * (-1 / 2) = 1)
      (hmaps : Set.MapsTo (linearFractionalMap (1 / 2) (1 / 2) (-1 / 2) (3 / 2))
        (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)),
      TauCeti.IsInnerMultiplier (fourierLp (T := 1) ∞ 1 * TauCeti.atomicSingularInner 1) ∧
        innerDiskFunction (fourierLp (T := 1) ∞ 1 * TauCeti.atomicSingularInner 1) 0 = 0 ∧
        ¬ TauCeti.IsBlaschkeMultiplier
            (fourierLp (T := 1) ∞ 1 * TauCeti.atomicSingularInner 1) ∧
        (¬ ∃ A B : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) 1,
            linearFractionalMap (1 / 2) (1 / 2) (-1 / 2) (3 / 2) z = A + B * z) ∧
        innerModelSpace (fourierLp (T := 1) ∞ 1 * TauCeti.atomicSingularInner 1) ∈ operatorLat
          (TauCeti.HardySpace.compositionOp
            (linearFractionalMap (1 / 2) (1 / 2) (-1 / 2) (3 / 2))
            (differentiableOn_linearFractionalMap_of_mapsTo_ball
              (by rw [hdet]; exact one_ne_zero) hmaps) hmaps) ∧
        ¬ IsReducingSubspace
            (TauCeti.HardySpace.compositionOp
              (linearFractionalMap (1 / 2) (1 / 2) (-1 / 2) (3 / 2))
              (differentiableOn_linearFractionalMap_of_mapsTo_ball
                (by rw [hdet]; exact one_ne_zero) hmaps) hmaps)
            (innerModelSpace (fourierLp (T := 1) ∞ 1 * TauCeti.atomicSingularInner 1)) := by
  let θ := fourierLp (T := 1) ∞ 1 * TauCeti.atomicSingularInner 1
  let φ := linearFractionalMap (1 / 2) (1 / 2) (-1 / 2) (3 / 2)
  have hdet : (1 / 2 : ℂ) * (3 / 2) - (1 / 2) * (-1 / 2) = 1 := by norm_num
  have hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
    dsimp only [φ]
    rw [mapsTo_linearFractionalMap_ball_iff (by rw [hdet]; exact one_ne_zero)]
    simp only [map_div₀, map_one, map_ofNat, map_neg]; norm_num
  have h1 : TauCeti.IsInnerMultiplier (fourierLp (T := 1) ∞ 1) :=
    TauCeti.isInnerMultiplier_fourierLp_natCast 1
  have hS := TauCeti.isInnerMultiplier_atomicSingularInner 1 zero_le_one
  have hθ : TauCeti.IsInnerMultiplier θ := h1.mul hS
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hθ0 : innerDiskFunction θ 0 = 0 := by
    dsimp only [θ]
    rw [innerDiskFunction_mul h1.mem_hardyMultiplierAlgebra hS.mem_hardyMultiplierAlgebra h0,
      innerDiskFunction_fourierLp_one, zero_mul]
  refine ⟨hdet, hmaps, hθ, hθ0,
    not_isBlaschkeMultiplier_fourierLp_one_mul_atomicSingularInner_one, ?_, ?_, ?_⟩
  · rintro ⟨A, B, haff⟩
    have hev0 := haff 0 h0
    have hev1 := haff (1 / 2) (by rw [mem_ball_zero_iff]; norm_num)
    have hev2 := haff (-1 / 2) (by rw [mem_ball_zero_iff]; norm_num)
    rw [linearFractionalMap_apply] at hev0 hev1 hev2
    have hcontra : (8 / 105 : ℂ) = 0 := by linear_combination hev1 + hev2 - 2 * hev0
    norm_num at hcontra
  · rw [innerModelSpace_mem_operatorLat_linearFractionalMap_iff_beurlingSubspace hθ hθ0 hdet hmaps]
    dsimp only [θ]
    rw [divShiftInner_fourierLp_one_mul,
      beurlingSubspace_mem_operatorLat_iff_schur hS
        (cowenDualMap_differentiableOn (by rw [hdet]; exact one_ne_zero) hmaps)
        (cowenDualMap_mapsTo_ball (by rw [hdet]; exact one_ne_zero) hmaps),
      hasHolomorphicQuotientIn_iff]
    refine ⟨fun _ ↦ Complex.exp (-1), isSchurOnDisk_iff.mpr ⟨differentiableOn_const _, fun _ _ ↦ by
      rw [Complex.norm_exp, Complex.neg_re, Complex.one_re, Real.exp_le_one_iff]
      norm_num⟩, fun z hz ↦ ?_⟩
    have hσz_mem := cowenDualMap_mapsTo_ball (by rw [hdet]; exact one_ne_zero) hmaps hz
    rw [Function.comp_apply, innerDiskFunction_atomicSingularInner_one hσz_mem,
      innerDiskFunction_atomicSingularInner_one hz, ← Complex.exp_add]
    congr 1
    have h1z : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr fun heq ↦ by
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz; rw [← heq, norm_one] at hz1
      exact lt_irrefl 1 hz1
    have h3z : (3 : ℂ) - z ≠ 0 := sub_ne_zero.mpr fun heq ↦ by
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz; rw [← heq] at hz1; norm_num at hz1
    have hσ_eq : cowenDualMap (1 / 2) (1 / 2) (-1 / 2) (3 / 2) z = (z + 1) / (3 - z) := by
      rw [cowenDualMap_apply]; simp only [map_div₀, map_one, map_ofNat, map_neg]
      have hden2 : -(1 / 2 : ℂ) * z + 3 / 2 ≠ 0 := by
        rw [show -(1 / 2 : ℂ) * z + 3 / 2 = (3 - z) / 2 by ring]; exact div_ne_zero h3z two_ne_zero
      rw [div_eq_div_iff hden2 h3z]; ring
    have h2_1z : (2 : ℂ) * (1 - z) ≠ 0 := mul_ne_zero two_ne_zero h1z
    rw [hσ_eq, show (1 : ℂ) + (z + 1) / (3 - z) = 4 / (3 - z) by rw [one_add_div h3z]; ring,
      show (1 : ℂ) - (z + 1) / (3 - z) = (2 * (1 - z)) / (3 - z) by rw [one_sub_div h3z]; ring]
    field_simp [h1z, h3z, h2_1z]; ring
  · intro hred
    obtain ⟨_, hbeurl⟩ := (isReducingSubspace_innerModelSpace_iff hθ _).mp hred
    obtain ⟨ψ, _, hquot⟩ := hasHolomorphicQuotientIn_iff.mp
      ((beurlingSubspace_mem_operatorLat_iff_schur hθ
        (differentiableOn_linearFractionalMap_of_mapsTo_ball
          (by rw [hdet]; exact one_ne_zero) hmaps) hmaps).mp hbeurl)
    have hq0 := hquot 0 h0
    rw [Function.comp_apply, hθ0, zero_mul] at hq0
    have hφ0_mem : φ 0 ∈ Metric.ball (0 : ℂ) 1 := hmaps h0
    dsimp only [θ] at hq0
    rw [innerDiskFunction_mul h1.mem_hardyMultiplierAlgebra hS.mem_hardyMultiplierAlgebra hφ0_mem,
      innerDiskFunction_fourierLp_one, innerDiskFunction_atomicSingularInner_one hφ0_mem,
      mul_eq_zero] at hq0
    have hφ0_zero : φ 0 = 0 := hq0.resolve_right (Complex.exp_ne_zero _)
    dsimp only [φ] at hφ0_zero; rw [linearFractionalMap_apply] at hφ0_zero; norm_num at hφ0_zero

end IntendedDomainBenchmarks

end Papers.arxiv_2108_05729
