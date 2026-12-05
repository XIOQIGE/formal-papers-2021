module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María Cueto-Avellaneda, Daisuke Hirota,
   Takeshi Miura, Antonio M. Peralta, "Exploring new solutions to Tingley's problem for function
   algebras", arXiv:2110.11120, https://arxiv.org/abs/2110.11120. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.MStructure
public import PaperLib.Topology.ContinuousMap.ExtremePoints
public import Papers.arxiv_2110_11120.AbelianJBTriplesStructure

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Olsen's Extreme-Point Characterization and `M`-Summands of `C₀ᵀ(X)` (`arXiv:2110.11120`)

Formalization of Olsen's characterization of real extreme points of the dual unit ball of
`C₀ᵀ(X)` (`[Ol74, Lemma 11]`, `\eqref{equ extreme point in the dual ball}`) and the
characterization of `M`-summands of `C₀ᵀ(X)` (`Lemma \ref{l Msummands in C0T spaces}`) from
Section 3 of Cueto-Avellaneda, Hirota, Miura, and Peralta (2021), *Exploring new solutions to
Tingley's problem for function algebras* (`arXiv:2110.11120`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2110_11120

open Filter Topology
open scoped ZeroAtInfty

private abbrev C0T (X : Type*) [TopologicalSpace X] [MulAction Circle X] :=
  circleZeroAtInftySubmodule X

private lemma norm_c0t_le {X : Type*} [TopologicalSpace X] [MulAction Circle X]
    {a : C0T X} {r : ℝ} (hr : 0 ≤ r) (h : ∀ t, ‖a.1 t‖ ≤ r) : ‖a‖ ≤ r :=
  (ZeroAtInftyContinuousMap.norm_le hr).mpr h

private lemma norm_apply_le {X : Type*} [TopologicalSpace X] [MulAction Circle X]
    (a : C0T X) (t : X) : ‖a.1 t‖ ≤ ‖a‖ :=
  ZeroAtInftyContinuousMap.norm_coe_le_norm a.1 t

private lemma c0t_smul_apply {X : Type*} [TopologicalSpace X] [MulAction Circle X]
    (a : C0T X) (lam : Circle) (t : X) : a.1 (lam • t) = (lam : ℂ) * a.1 t :=
  mem_circleZeroAtInftySubmodule_iff.mp a.2 lam t

/-! ### 1. Olsen's extreme-point characterization of `∂ₑ(B_{C₀ᵀ(X)*})` -/

section OlsenExtremePoints

/-- Point evaluation `δ_{t₀} : C₀ᵀ(X) →L[ℂ] ℂ` at `t₀ ∈ X`. -/
noncomputable def circleEvalCLM (X : Type*) [TopologicalSpace X] [MulAction Circle X] (t₀ : X) :
    StrongDual ℂ (circleZeroAtInftySubmodule X) :=
  (ZeroAtInftyContinuousMap.evalCLM (β := ℂ) ℂ t₀).comp (circleZeroAtInftySubmodule X).subtypeL

/-- Pointwise evaluation formula for `circleEvalCLM`. -/
@[simp]
theorem circleEvalCLM_apply {X : Type*} [TopologicalSpace X] [MulAction Circle X] (t₀ : X)
    (a : circleZeroAtInftySubmodule X) :
    circleEvalCLM X t₀ a = (a : C₀(X, ℂ)) t₀ := by
  simp [circleEvalCLM, ZeroAtInftyContinuousMap.evalCLM_apply]

/-- `circleEvalCLM X t₀` has operator norm at most `1`. -/
theorem norm_circleEvalCLM_le_one {X : Type*} [TopologicalSpace X] [MulAction Circle X] (t₀ : X) :
    ‖circleEvalCLM X t₀‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
    rw [circleEvalCLM_apply, one_mul]; exact norm_apply_le a t₀

private lemma complex_eq_one_of_norm_le_one_of_re_eq_one {z : ℂ} (hz : ‖z‖ ≤ 1) (hre : z.re = 1) :
    z = 1 := by
  have hsq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq
  exact Complex.ext hre (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _)))

private lemma complex_eq_zero_of_norm_one_add_sub_le_one {w : ℂ}
    (hadd : ‖(1 : ℂ) + w‖ ≤ 1) (hsub : ‖(1 : ℂ) - w‖ ≤ 1) : w = 0 := by
  have hpar := parallelogram_law_with_norm ℝ (1 : ℂ) w; rw [norm_one] at hpar
  have h1 : ‖(1 : ℂ) + w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ((1 : ℂ) + w)]
  have h2 : ‖(1 : ℂ) - w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ((1 : ℂ) - w)]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg ‖w‖)))

private lemma norm_eq_one_of_mem_extremePoints_circleDual
    {X : Type*} [TopologicalSpace X] [MulAction Circle X] [Nontrivial (C0T X)]
    {φ : StrongDual ℂ (C0T X)} (hφ : φ ∈ Set.extremePoints ℝ (Metric.closedBall 0 1)) :
    ‖φ‖ = 1 := by
  have hφ_le : ‖φ‖ ≤ 1 := mem_closedBall_zero_iff.mp hφ.1; by_contra hne
  have h1_pos : 0 < 1 - ‖φ‖ := sub_pos.mpr (lt_of_le_of_ne hφ_le hne)
  obtain ⟨ψ, hψ_norm, _⟩ := exists_dual_vector' ℂ (0 : C0T X)
  let δ : StrongDual ℂ (C0T X) := (1 - ‖φ‖) • ψ; have hδ_norm : ‖δ‖ = 1 - ‖φ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1_pos, hψ_norm, mul_one]
  have heq : φ - δ = φ := (mem_extremePoints_iff_left.mp hφ).2 (φ - δ)
    (mem_closedBall_zero_iff.mpr ((norm_sub_le φ δ).trans (by linarith)))
    (φ + δ) (mem_closedBall_zero_iff.mpr ((norm_add_le φ δ).trans (by linarith)))
    ⟨1 / 2, 1 / 2, by positivity, by positivity, by norm_num, by
      ext a; simp only [add_apply, smul_apply, ← smul_add, sub_add_add_cancel,
        ← two_smul ℝ (φ a), smul_smul]; norm_num⟩
  have hδ0 : δ = 0 := by
    ext a; have ha := DFunLike.congr_fun heq a; simp only [sub_apply, sub_eq_self] at ha; exact ha
  rw [hδ0, ContinuousLinearMap.opNorm_zero] at hδ_norm; linarith

private lemma apply_bump_eq_one_of_combo_circleEval {X : Type*} [TopologicalSpace X]
    [MulAction Circle X] {t₀ : X} {ψ₁ ψ₂ : StrongDual ℂ (C0T X)}
    (hψ₁ : ‖ψ₁‖ ≤ 1) (hψ₂ : ‖ψ₂‖ ≤ 1) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hcomb : a • ψ₁ + b • ψ₂ = circleEvalCLM X t₀)
    {h : C0T X} (hh_norm : ‖h‖ ≤ 1) (hht₀ : h.1 t₀ = 1) : ψ₁ h = 1 := by
  have h1_le : ‖ψ₁ h‖ ≤ 1 := (ψ₁.le_opNorm h).trans
    ((mul_le_mul_of_nonneg_right hψ₁ (norm_nonneg h)).trans (by simpa using hh_norm))
  have h2_le : ‖ψ₂ h‖ ≤ 1 := (ψ₂.le_opNorm h).trans
    ((mul_le_mul_of_nonneg_right hψ₂ (norm_nonneg h)).trans (by simpa using hh_norm))
  have hre1 := (Complex.re_le_norm (ψ₁ h)).trans h1_le
  have hre2 := (Complex.re_le_norm (ψ₂ h)).trans h2_le
  have hsum_re : a * (ψ₁ h).re + b * (ψ₂ h).re = 1 := by
    simpa [circleEvalCLM_apply, hht₀] using congrArg Complex.re (DFunLike.congr_fun hcomb h)
  exact complex_eq_one_of_norm_le_one_of_re_eq_one h1_le (by nlinarith)

private lemma apply_eq_zero_of_combo_circleEval_of_norm_le_one
    {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [MulAction Circle X] [ContinuousSMul Circle X] {t₀ : X}
    (hfree : ∀ lam : Circle, lam • t₀ = t₀ → lam = 1)
    {ψ₁ ψ₂ : StrongDual ℂ (C0T X)} (hψ₁ : ‖ψ₁‖ ≤ 1) (hψ₂ : ‖ψ₂‖ ≤ 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hcomb : a • ψ₁ + b • ψ₂ = circleEvalCLM X t₀)
    {k : C0T X} (hkt₀ : k.1 t₀ = 0) (hk_norm : ‖k‖ ≤ 1) : ψ₁ k = 0 := by
  refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_); rw [zero_add]
  obtain ⟨u, g, hu_norm, hut₀, hu_add, hu_sub, hkg_norm⟩ :=
    exists_circleZeroAtInfty_approx_zero_and_bump hfree hkt₀ hk_norm hε
  have hψ₁_u := apply_bump_eq_one_of_combo_circleEval hψ₁ hψ₂ ha hb hab hcomb hu_norm hut₀
  have h1g : ‖(1 : ℂ) + ψ₁ g‖ ≤ 1 := by
    rw [← hψ₁_u, ← map_add]
    exact (ψ₁.le_opNorm (u + g)).trans
      ((mul_le_mul_of_nonneg_right hψ₁ (norm_nonneg _)).trans (by simpa using hu_add))
  have h1mg : ‖(1 : ℂ) - ψ₁ g‖ ≤ 1 := by
    rw [← hψ₁_u, ← map_sub]
    exact (ψ₁.le_opNorm (u - g)).trans
      ((mul_le_mul_of_nonneg_right hψ₁ (norm_nonneg _)).trans (by simpa using hu_sub))
  have hw_zero : ψ₁ g = 0 := complex_eq_zero_of_norm_one_add_sub_le_one h1g h1mg
  have hψ₁_k : ψ₁ k = ψ₁ (k - g) := by
    conv_lhs => rw [(add_sub_cancel g k).symm]; rw [map_add, hw_zero, zero_add]
  rw [hψ₁_k]; exact (ψ₁.le_opNorm (k - g)).trans
    ((mul_le_mul_of_nonneg_right hψ₁ (norm_nonneg _)).trans (by simpa using hkg_norm))

/-- **Olsen's extreme-point characterization** (`\eqref{equ extreme point in the dual ball}`,
`[Ol74, Lemma 11]`): on a locally compact Hausdorff `𝕋`-space `X` with `C₀ᵀ(X) ≠ {0}`, a
functional `φ ∈ StrongDual ℂ C₀ᵀ(X)` is a real extreme point of the closed unit ball if and
only if `φ = δ_{t₀}` for some `t₀ ∈ X` with free `𝕋`-orbit. -/
theorem mem_extremePoints_dual_closedBall_circleZeroAtInfty_iff
    (X : Type*) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [MulAction Circle X] [ContinuousSMul Circle X]
    [Nontrivial (circleZeroAtInftySubmodule X)]
    {φ : StrongDual ℂ (circleZeroAtInftySubmodule X)} :
    φ ∈ Set.extremePoints ℝ
      (Metric.closedBall (0 : StrongDual ℂ (circleZeroAtInftySubmodule X)) 1) ↔
    ∃ t₀ : X, (∀ lam : Circle, lam • t₀ = t₀ → lam = 1) ∧ φ = circleEvalCLM X t₀ := by
  constructor
  · intro hφ; have hφ_norm : ‖φ‖ = 1 := norm_eq_one_of_mem_extremePoints_circleDual hφ
    obtain ⟨a₀, ha₀_ne⟩ := exists_ne (0 : C0T X); have hX_ne : Nonempty X := by
      by_contra hEmpty; rw [not_nonempty_iff] at hEmpty
      exact ha₀_ne (by ext x; exact False.elim (hEmpty.false x))
    let K : Set (StrongDual ℂ C₀(X, ℂ)) := {Ψ | ‖Ψ‖ ≤ 1 ∧ ∀ a : C0T X, Ψ a.1 = φ a}
    obtain ⟨Ψ_hb, hΨ_hb_ext, hΨ_hb_norm⟩ := exists_extension_norm_eq (C0T X) φ
    let Kw : Set (WeakDual ℂ C₀(X, ℂ)) := WeakDual.toStrongDual ⁻¹' K; have hKw_eq : Kw =
        (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ C₀(X, ℂ)) 1) ∩
          ⋂ a : C0T X, {Ψ : WeakDual ℂ C₀(X, ℂ) | WeakDual.toStrongDual Ψ a.1 = φ a} := by
      ext Ψ; simp only [Kw, K, Set.mem_preimage, Set.mem_ofPred_eq, Metric.mem_closedBall,
        dist_zero_right, Set.mem_inter_iff, Set.mem_iInter]
    have hKw_comp : IsCompact Kw := by
      rw [hKw_eq]; refine (WeakDual.isCompact_closedBall (0 : StrongDual ℂ C₀(X, ℂ)) 1).inter_right
        (isClosed_iInter fun a ↦ ?_)
      simpa only [WeakDual.toStrongDual_apply] using
        isClosed_eq (WeakDual.eval_continuous a.1) continuous_const
    have _ : LocallyConvexSpace ℝ (WeakDual ℂ C₀(X, ℂ)) := WeakBilin.locallyConvexSpace
    obtain ⟨Ψw, hΨw_ext⟩ := hKw_comp.extremePoints_nonempty
      ⟨StrongDual.toWeakDual Ψ_hb, by simpa [Kw, K, hΨ_hb_norm, hφ_norm] using hΨ_hb_ext⟩
    let Ψ₀ : StrongDual ℂ C₀(X, ℂ) := WeakDual.toStrongDual Ψw
    have hΨ₀_mem : Ψ₀ ∈ K := hΨw_ext.1; have hΨ₀_ext :
        Ψ₀ ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℂ C₀(X, ℂ)) 1) := by
      refine mem_extremePoints_iff_left.mpr ⟨mem_closedBall_zero_iff.mpr hΨ₀_mem.1, ?_⟩
      rintro Ψ₁ hΨ₁ Ψ₂ hΨ₂ ⟨a, b, ha, hb, hab, hcomb⟩; rw [mem_closedBall_zero_iff] at hΨ₁ hΨ₂
      let ψ₁ := Ψ₁.comp (C0T X).subtypeL; let ψ₂ := Ψ₂.comp (C0T X).subtypeL
      have hψ₁_le : ψ₁ ∈ Metric.closedBall (0 : StrongDual ℂ (C0T X)) 1 :=
        mem_closedBall_zero_iff.mpr ((Ψ₁.opNorm_comp_le _).trans
          ((mul_le_mul_of_nonneg_left (C0T X).norm_subtypeL_le (norm_nonneg _)).trans
            (by simpa using hΨ₁)))
      have hψ₂_le : ψ₂ ∈ Metric.closedBall (0 : StrongDual ℂ (C0T X)) 1 :=
        mem_closedBall_zero_iff.mpr ((Ψ₂.opNorm_comp_le _).trans
          ((mul_le_mul_of_nonneg_left (C0T X).norm_subtypeL_le (norm_nonneg _)).trans
            (by simpa using hΨ₂)))
      have hφ_comb : φ ∈ openSegment ℝ ψ₁ ψ₂ := ⟨a, b, ha, hb, hab, by
        ext x; simpa [ψ₁, ψ₂, Ψ₀, hΨ₀_mem.2 x] using DFunLike.congr_fun hcomb x.1⟩
      have hψ₁_eq := (mem_extremePoints_iff_left.mp hφ).2 ψ₁ hψ₁_le ψ₂ hψ₂_le hφ_comb
      obtain ⟨a', b', ha', hb', hab', hcomb'⟩ := hφ_comb
      have hψ₂_eq := (mem_extremePoints_iff_left.mp hφ).2 ψ₂ hψ₂_le ψ₁ hψ₁_le
        ⟨b', a', hb', ha', by linarith, by rw [add_comm]; exact hcomb'⟩
      have hw1 : StrongDual.toWeakDual Ψ₁ = Ψw := (mem_extremePoints_iff_left.mp hΨw_ext).2
        _ ⟨hΨ₁, fun x ↦ DFunLike.congr_fun hψ₁_eq x⟩ _ ⟨hΨ₂, fun x ↦ DFunLike.congr_fun hψ₂_eq x⟩
        ⟨a, b, ha, hb, hab, congrArg StrongDual.toWeakDual hcomb⟩
      simpa [Ψ₀] using congrArg WeakDual.toStrongDual hw1
    obtain ⟨t₀, ζ, hζ, hΨ₀_eval⟩ :=
      ZeroAtInftyContinuousMap.mem_extremePoints_dual_closedBall_one_iff.mp hΨ₀_ext
    let lam₀ : Circle := ⟨ζ, mem_sphere_zero_iff_norm.mpr hζ⟩; let t₁ : X := lam₀ • t₀
    have hφ_eq : φ = circleEvalCLM X t₁ := by
      ext a; rw [circleEvalCLM_apply, ← hΨ₀_mem.2 a]; change Ψ₀ a.1 = a.1 (lam₀ • t₀)
      rw [hΨ₀_eval, smul_apply, ZeroAtInftyContinuousMap.evalCLM_apply,
        smul_eq_mul, c0t_smul_apply]
    refine ⟨t₁, fun lam hlam ↦ ?_, hφ_eq⟩; have hφ_ne : φ ≠ 0 := fun h0 ↦ by
      rw [h0, ContinuousLinearMap.opNorm_zero] at hφ_norm; exact zero_ne_one hφ_norm
    obtain ⟨a, ha_ne⟩ : ∃ a : C0T X, φ a ≠ 0 := by
      by_contra hall; push Not at hall; exact hφ_ne (ContinuousLinearMap.ext hall)
    have hmul : (lam : ℂ) * φ a = 1 * φ a := by
      calc (lam : ℂ) * φ a = (lam : ℂ) * a.1 t₁ := by rw [hφ_eq, circleEvalCLM_apply]
        _ = a.1 (lam • t₁) := (c0t_smul_apply a lam t₁).symm
        _ = 1 * φ a := by rw [hlam, one_mul, hφ_eq, circleEvalCLM_apply]
    exact Subtype.ext (mul_right_cancel₀ ha_ne hmul)
  · rintro ⟨t₀, hfree, rfl⟩
    refine mem_extremePoints_iff_left.mpr
      ⟨mem_closedBall_zero_iff.mpr (norm_circleEvalCLM_le_one t₀), ?_⟩
    rintro ψ₁ hψ₁ ψ₂ hψ₂ ⟨a, b, ha, hb, hab, hcomb⟩; rw [mem_closedBall_zero_iff] at hψ₁ hψ₂
    obtain ⟨h, hh_norm, hht₀⟩ := ballFace_one_val hfree
    have hψ₁_h := apply_bump_eq_one_of_combo_circleEval hψ₁ hψ₂ ha hb hab hcomb hh_norm hht₀
    have hker : ∀ k : C0T X, k.1 t₀ = 0 → ψ₁ k = 0 := by
      intro k hkt₀; by_cases hk0 : ‖k‖ = 0
      · rw [norm_eq_zero.mp hk0, map_zero]
      · let k' : C0T X := (‖k‖⁻¹ : ℝ) • k
        have hψ₁k' := apply_eq_zero_of_combo_circleEval_of_norm_le_one
          hfree hψ₁ hψ₂ ha hb hab hcomb (by simp [hkt₀]) (norm_inv_smul_le_one k hk0)
        rw [show k = ‖k‖ • k' by rw [smul_smul, mul_inv_cancel₀ hk0, one_smul],
          ψ₁.map_smul_of_tower, hψ₁k', smul_zero]
    ext f; have hzero := hker (f - (f.1 t₀) • h) (by simp [hht₀])
    rw [map_sub, map_smul, hψ₁_h, smul_eq_mul, mul_one, sub_eq_zero] at hzero
    simpa [circleEvalCLM_apply] using hzero

end OlsenExtremePoints

/-! ### 2. `M`-summands of `C₀ᵀ(X)` -/

section MSummands

private lemma continuous_indicator_of_isClopen {X E : Type*} [TopologicalSpace X]
    [TopologicalSpace E] [Zero E] {S : Set X} (hS : IsClopen S) {f : X → E} (hf : Continuous f) :
    Continuous (S.indicator f) := by
  rw [continuous_iff_continuousAt]; intro x; by_cases hx : x ∈ S
  · have h1 := hf.continuousAt.congr'
      (Filter.eventuallyEq_of_mem (hS.isOpen.mem_nhds hx) fun _ hy ↦
        (Set.indicator_of_mem hy f).symm)
    rwa [ContinuousAt, Set.indicator_of_mem hx f]
  · have h1 := continuousAt_const.congr' (Filter.eventuallyEq_of_mem
      (hS.compl.isOpen.mem_nhds hx) fun _ hy ↦ (Set.indicator_of_notMem hy f).symm)
    rwa [ContinuousAt, Set.indicator_of_notMem hx f]

private noncomputable def indicatorZeroAtInfty {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsClopen S) (f : C₀(X, ℂ)) : C₀(X, ℂ) where
  toFun := S.indicator f
  continuous_toFun := continuous_indicator_of_isClopen hS (map_continuous f)
  zero_at_infty' := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp
      (ZeroAtInftyContinuousMapClass.zero_at_infty f) ε hε] with t ht
    rw [dist_zero_right] at ht ⊢; exact (norm_indicator_le_norm_self (fun x ↦ f x) t).trans_lt ht

private noncomputable def circleIndicatorCLM {X : Type*} [TopologicalSpace X] [MulAction Circle X]
    {S : Set X} (hS_clopen : IsClopen S)
    (hS_inv : ∀ (lam : Circle) {t : X}, t ∈ S → lam • t ∈ S) : C0T X →L[ℂ] C0T X :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ ⟨indicatorZeroAtInfty hS_clopen a.1,
        mem_circleZeroAtInftySubmodule_iff.mpr fun lam t ↦ by
          change S.indicator a.1 (lam • t) = (lam : ℂ) * S.indicator a.1 t; by_cases htS : t ∈ S
          · simp [Set.indicator_of_mem htS, Set.indicator_of_mem (hS_inv lam htS),
              c0t_smul_apply a]
          · have hltS : lam • t ∉ S := fun hmem ↦
              htS (by simpa [inv_smul_smul] using hS_inv lam⁻¹ hmem)
            simp [Set.indicator_of_notMem htS, Set.indicator_of_notMem hltS]⟩
      map_add' := fun a b ↦ by
        ext t; change S.indicator (a + b).1 t = S.indicator a.1 t + S.indicator b.1 t
        by_cases htS : t ∈ S <;> simp [htS]
      map_smul' := fun c a ↦ by
        ext t; change S.indicator (c • a).1 t = c * S.indicator a.1 t
        by_cases htS : t ∈ S <;> simp [htS] }
    1 (fun a ↦ by
      rw [one_mul]; refine norm_c0t_le (norm_nonneg a) fun t ↦ ?_
      change ‖S.indicator a.1 t‖ ≤ ‖a‖
      exact (norm_indicator_le_norm_self _ t).trans (norm_apply_le a t))

private lemma circleIndicatorCLM_apply {X : Type*} [TopologicalSpace X] [MulAction Circle X]
    {S : Set X} (hS_clopen : IsClopen S)
    (hS_inv : ∀ (lam : Circle) {t : X}, t ∈ S → lam • t ∈ S) (a : C0T X) (t : X) :
    (circleIndicatorCLM hS_clopen hS_inv a).1 t = S.indicator a.1 t := rfl

/-- **Characterization of `M`-summands of `C₀ᵀ(X)`** (`Lemma \ref{l Msummands in C0T spaces}`):
for a principal `𝕋`-bundle `X`, a `ℂ`-submodule `I` of `C₀ᵀ(X)` is an `M`-summand if and only if
`I = {a ∈ C₀ᵀ(X) : ∀ t ∈ D, a(t) = 0}` for some `𝕋`-invariant clopen subset `D ⊆ X`. -/
theorem isMSummand_circleZeroAtInfty_iff
    {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [T2Space E]
    [ContinuousSMul ℂ E] {X : Set E} (hX : IsPrincipalCircleBundle X)
    (I : Submodule ℂ (let _ := hX.mulActionCircle; circleZeroAtInftySubmodule X)) :
    let _ := hX.mulActionCircle
    I.IsMSummand ↔ ∃ D : Set X, IsClopen D ∧ (∀ (lam : Circle) {t : X}, t ∈ D → lam • t ∈ D) ∧
        (I : Set (circleZeroAtInftySubmodule X)) =
          {a : circleZeroAtInftySubmodule X | ∀ t ∈ D, (a : C₀(X, ℂ)) t = 0} := by
  let _ := hX.mulActionCircle
  have _ := hX.t2Space; have _ := hX.locallyCompactSpace; have _ := hX.continuousSMulCircle
  have hfree_all (t : X) (lam : Circle) (hlam : lam • t = t) : lam = 1 :=
    (hX.subtype_smul_eq_iff t).mp (by simpa using hlam)
  constructor
  · intro hI; obtain ⟨P, hP, hPrange⟩ := Submodule.isMSummand_iff.mp hI
    let Q := 1 - P; have hQ : NormedSpace.IsMProjection (C0T X) Q := hP.one_sub
    let D : Set X := {t : X | ∀ a : C0T X, (P a).1 t = 0}
    let Dhat : Set X := {t : X | ∀ a : C0T X, (Q a).1 t = 0}
    have hD_closed : IsClosed D := by
      rw [show D = ⋂ a : C0T X, {t : X | (P a).1 t = 0} by ext t; simp [D]]
      exact isClosed_iInter fun a ↦
        isClosed_eq (map_continuous (P a).1) (continuous_const (y := (0 : ℂ)))
    have hDhat_closed : IsClosed Dhat := by
      rw [show Dhat = ⋂ a : C0T X, {t : X | (Q a).1 t = 0} by ext t; simp [Dhat]]
      exact isClosed_iInter fun a ↦
        isClosed_eq (map_continuous (Q a).1) (continuous_const (y := (0 : ℂ)))
    have hdisj : Disjoint D Dhat := by
      rw [Set.disjoint_left]; intro t htD htDhat
      obtain ⟨h, _, hht⟩ := ballFace_one_val (hfree_all t)
      have hsum : h.1 t = (P h).1 t + (Q h).1 t :=
        congrArg (fun x : C0T X ↦ x.1 t) (add_sub_cancel (P h) h).symm
      rw [htD h, htDhat h, add_zero, hht] at hsum; exact one_ne_zero hsum
    have hcover : D ∪ Dhat = Set.univ := by
      ext t; simp only [Set.mem_union, Set.mem_univ, iff_true]; let δ := circleEvalCLM X t
      have _ : Nontrivial (C0T X) := nontrivial_circleZeroAtInfty_of_free (hfree_all t)
      have hδ_ext : δ ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℂ (C0T X)) 1) :=
        (mem_extremePoints_dual_closedBall_circleZeroAtInfty_iff X).mpr ⟨t, hfree_all t, rfl⟩
      let Pstar : StrongDual ℂ (C0T X) →L[ℂ] StrongDual ℂ (C0T X) :=
        ContinuousLinearMap.precomp ℂ P
      let Qstar : StrongDual ℂ (C0T X) →L[ℂ] StrongDual ℂ (C0T X) :=
        ContinuousLinearMap.precomp ℂ Q
      have hsum_star : Pstar δ + Qstar δ = δ := by
        ext a; change δ (P a) + δ (a - P a) = δ a; rw [map_sub, add_sub_cancel]
      have hnorm_sum : ‖δ‖ = ‖Pstar δ‖ + ‖Qstar δ‖ := by
        have h1 : (1 - (ContinuousLinearMap.precomp ℂ P :
            StrongDual ℂ (C0T X) →L[ℂ] StrongDual ℂ (C0T X))) • δ = Qstar δ := by
          ext a; change δ a - δ (P a) = δ (a - P a); rw [map_sub]
        have h2 : (ContinuousLinearMap.precomp ℂ P :
            StrongDual ℂ (C0T X) →L[ℂ] StrongDual ℂ (C0T X)) • δ = Pstar δ := rfl
        have h3 := hP.precomp.norm_eq δ; rw [h1, h2] at h3; exact h3
      have hδ_norm : ‖δ‖ = 1 := norm_eq_one_of_mem_extremePoints_circleDual hδ_ext
      by_cases hP0 : ‖Pstar δ‖ = 0
      · left; intro a; simpa [Pstar, δ] using DFunLike.congr_fun (norm_eq_zero.mp hP0) a
      · by_cases hQ0 : ‖Qstar δ‖ = 0
        · right; intro a; simpa [Qstar, δ] using DFunLike.congr_fun (norm_eq_zero.mp hQ0) a
        · exfalso
          have hr1 : 0 < ‖Pstar δ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hP0)
          have hr2 : 0 < ‖Qstar δ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hQ0)
          have hr12 : ‖Pstar δ‖ + ‖Qstar δ‖ = 1 := by linarith
          let η₁ := ‖Pstar δ‖⁻¹ • Pstar δ; let η₂ := ‖Qstar δ‖⁻¹ • Qstar δ
          have hη₁ : η₁ ∈ Metric.closedBall (0 : StrongDual ℂ (C0T X)) 1 :=
            mem_closedBall_zero_iff.mpr (norm_inv_smul_le_one (Pstar δ) hP0)
          have hη₂ : η₂ ∈ Metric.closedBall (0 : StrongDual ℂ (C0T X)) 1 :=
            mem_closedBall_zero_iff.mpr (norm_inv_smul_le_one (Qstar δ) hQ0)
          have hη₁_eq := (mem_extremePoints_iff_left.mp hδ_ext).2 η₁ hη₁ η₂ hη₂
            ⟨‖Pstar δ‖, ‖Qstar δ‖, hr1, hr2, hr12, by
              simp only [η₁, η₂, smul_smul, mul_inv_cancel₀ hP0, mul_inv_cancel₀ hQ0,
                one_smul, hsum_star]⟩
          have hη₂_eq := (mem_extremePoints_iff_left.mp hδ_ext).2 η₂ hη₂ η₁ hη₁
            ⟨‖Qstar δ‖, ‖Pstar δ‖, hr2, hr1, by linarith, by
              simp only [η₁, η₂, smul_smul, mul_inv_cancel₀ hP0, mul_inv_cancel₀ hQ0,
                one_smul, add_comm (Qstar δ), hsum_star]⟩
          have hP_smul : Pstar δ = ‖Pstar δ‖ • δ := by
            simpa [η₁, smul_smul, mul_inv_cancel₀ hP0] using
              congrArg (fun x ↦ ‖Pstar δ‖ • x) hη₁_eq
          have hQ_smul : Qstar δ = ‖Qstar δ‖ • δ := by
            simpa [η₂, smul_smul, mul_inv_cancel₀ hQ0] using
              congrArg (fun x ↦ ‖Qstar δ‖ • x) hη₂_eq
          have hPQ0 : Pstar (Qstar δ) = 0 := by
            ext a; change δ (((1 - P) * P) a) = 0
            rw [DFunLike.congr_fun hP.isIdempotentElem.one_sub_mul_self a, zero_apply, map_zero]
          rw [hQ_smul, Pstar.map_smul_of_tower, hP_smul, smul_smul] at hPQ0
          have hδ_ne : δ ≠ 0 := fun h0 ↦ by
            rw [h0, ContinuousLinearMap.opNorm_zero] at hδ_norm; exact zero_ne_one hδ_norm
          obtain ⟨a, ha_ne⟩ : ∃ a : C0T X, δ a ≠ 0 := by
            by_contra hall; push Not at hall; exact hδ_ne (ContinuousLinearMap.ext hall)
          have heq0 := DFunLike.congr_fun hPQ0 a
          rw [smul_apply, Complex.real_smul, zero_apply, mul_eq_zero] at heq0
          rcases heq0 with hsc | hda
          · have hmul_r : ‖Qstar δ‖ * ‖Pstar δ‖ = 0 := by exact_mod_cast hsc
            linarith [mul_pos hr1 hr2]
          · exact ha_ne hda
    have hD_compl : Dᶜ = Dhat := by
      ext t; refine ⟨fun htD ↦ ((Set.ext_iff.mp hcover t).mpr (Set.mem_univ t)).resolve_left htD,
        fun htDhat htD ↦ Set.disjoint_left.mp hdisj htD htDhat⟩
    have hD_clopen : IsClopen D :=
      ⟨hD_closed, by rw [← compl_compl D, hD_compl]; exact hDhat_closed.isOpen_compl⟩
    refine ⟨D, hD_clopen, fun lam t ht a ↦ by rw [c0t_smul_apply (P a), ht a, mul_zero], ?_⟩
    ext a; rw [SetLike.mem_coe, ← hPrange, LinearMap.mem_range, Set.mem_ofPred_eq]
    refine ⟨by rintro ⟨b, rfl⟩ t ht; exact ht b, fun haD ↦ ⟨a, ?_⟩⟩
    suffices hQa : Q a = 0 from sub_eq_zero.mp (by rw [← neg_sub]; exact neg_eq_zero.mpr hQa)
    ext t; by_cases htD : t ∈ D
    · change a.1 t - (P a).1 t = 0; rw [haD t htD, htD a, sub_zero]
    · exact (hD_compl ▸ (Set.mem_compl_iff D t).mpr htD : t ∈ Dhat) a
  · rintro ⟨D, hD_clopen, hD_inv, hI_eq⟩
    have hDc_inv : ∀ (lam : Circle) {t : X}, t ∈ Dᶜ → lam • t ∈ Dᶜ := fun lam t ht hmem ↦
      ht (by simpa [inv_smul_smul] using hD_inv lam⁻¹ hmem)
    let P := circleIndicatorCLM hD_clopen.compl hDc_inv
    refine Submodule.isMSummand_iff.mpr ⟨P, NormedSpace.isMProjection_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · ext a t; change (P (P a)).1 t = (P a).1 t
      by_cases ht : t ∈ Dᶜ <;> simp [P, circleIndicatorCLM_apply, ht]
    · intro a; refine le_antisymm ?_ (max_le ?_ ?_)
      · refine norm_c0t_le (le_max_of_le_left (norm_nonneg (P • a))) fun t ↦ ?_
        by_cases htD : t ∈ D
        · have h1Pa : ((1 - P) • a).1 t = a.1 t := by
            change a.1 t - (P a).1 t = _; simp [P, circleIndicatorCLM_apply, htD]
          calc ‖a.1 t‖ = ‖((1 - P) • a).1 t‖ := by rw [h1Pa]
            _ ≤ ‖(1 - P) • a‖ := norm_apply_le _ t
            _ ≤ max ‖P • a‖ ‖(1 - P) • a‖ := le_max_right _ _
        · have hPa : (P • a).1 t = a.1 t := by
            change (P a).1 t = _; simp [P, circleIndicatorCLM_apply, htD]
          calc ‖a.1 t‖ = ‖(P • a).1 t‖ := by rw [hPa]
            _ ≤ ‖P • a‖ := norm_apply_le _ t
            _ ≤ max ‖P • a‖ ‖(1 - P) • a‖ := le_max_left _ _
      · refine norm_c0t_le (norm_nonneg a) fun t ↦ ?_
        change ‖(P a).1 t‖ ≤ ‖a‖; rw [circleIndicatorCLM_apply]
        exact (norm_indicator_le_norm_self _ t).trans (norm_apply_le a t)
      · refine norm_c0t_le (norm_nonneg a) fun t ↦ ?_
        change ‖a.1 t - (P a).1 t‖ ≤ ‖a‖; rw [circleIndicatorCLM_apply]; by_cases htD : t ∈ D
        · simp only [Set.mem_compl_iff, htD, not_true_eq_false, not_false_eq_true,
            Set.indicator_of_notMem, sub_zero]; exact norm_apply_le a t
        · simp only [Set.mem_compl_iff, htD, not_false_eq_true, Set.indicator_of_mem,
            sub_self, norm_zero]; exact norm_nonneg a
    · ext a; rw [LinearMap.mem_range, ← SetLike.mem_coe, hI_eq, Set.mem_ofPred_eq]
      refine ⟨?_, fun haD ↦ ⟨a, ?_⟩⟩
      · rintro ⟨b, rfl⟩ t htD; change (P b).1 t = 0; simp [P, circleIndicatorCLM_apply, htD]
      ext t; change (P a).1 t = a.1 t
      simp only [P, circleIndicatorCLM_apply]; by_cases htD : t ∈ D <;> simp [htD, haD]

end MSummands

end Papers.arxiv_2110_11120
