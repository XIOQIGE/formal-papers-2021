module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Bakharev, A. Enin, Yu. Petrova, N.
   Rastegaev, "Impact of dissipation ratio on vanishing viscosity solutions of the Riemann
   problem for chemical flooding model", arXiv:2111.15001, https://arxiv.org/abs/2111.15001,
   DOI: https://doi.org/10.1142/S0219891623500121. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_15001.GlobalFlow

import PaperLib.Analysis.ODE.BoundedLipschitzFlow
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Compactness.Compact

/-!
# Global 2D Trajectory Flow and Joint Parameter Continuity

Constructs the global planar flow `traj` extending `\eqref{eq:dyn_sys_cap_non-eq}` and
`\eqref{eq:dyn_sys_cap_diff}` from `[0, 1]²` to `ℝ²` via `ODE.boundedLipschitzFlow`, proves
decoupling into `cFlow`, uniqueness for integral curves remaining in `[0, 1]²`, and joint
continuity in `(κ, v, p₀, ξ)`.

## Main declarations

* `Papers.arxiv_2111_15001.traj`: global flow on `ℝ²` agreeing with `systemField` on `[0, 1]²`.
* `Papers.arxiv_2111_15001.traj_zero`, `hasDerivAt_traj`, `traj_add`, `traj_snd_eq_cFlow`:
  semigroup flow laws and decoupling of the concentration coordinate.
* `Papers.arxiv_2111_15001.eq_traj_of_mem_Icc`: Picard--Lindelof uniqueness for any curve
  solving `systemField` inside `[0, 1]²`.
* `Papers.arxiv_2111_15001.continuousOn_traj`: joint continuity in `(κ, v, p₀, ξ)` on
  `(0, ∞) × (0, ∞) × ℝ² × ℝ`.

## Source correspondence

* `04-Dyn-system.tex` §4.3 (`\label{prop1}` parts A–B) and `06-Appendix.tex`.

## Formalization Notes

None in the global flow and parameter-continuity construction.
-/

open Filter Metric Set Topology
open scoped ContDiff NNReal

noncomputable section

namespace Papers.arxiv_2111_15001

section Helpers

private lemma locallyLipschitz_of_contDiff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {V : E → F} (hV : ContDiff ℝ 1 V) (x : E) :
    ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L V (Metric.ball x r) := by
  have hx := hV.contDiffAt (x := x)
  have hdf := (hV.differentiable one_ne_zero x).hasFDerivAt
  obtain ⟨s, hs, hL⟩ := (hx.hasStrictFDerivAt hdf one_ne_zero).exists_lipschitzOnWith_of_nnNorm_lt
    (‖fderiv ℝ V x‖₊ + 1) (lt_add_one _)
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
  exact ⟨r, hr, ‖fderiv ℝ V x‖₊ + 1, hL.mono hrs⟩

private lemma bounded_of_contDiff_support_Icc {F : Type*} [NormedAddCommGroup F]
    {g : ℝ → F} (hg : Continuous g) (hsupp : ∀ x ∉ Icc (-1 / 4 : ℝ) (5 / 4), g x = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ‖g x‖ ≤ M := by
  have hne : (Icc (-1 / 4 : ℝ) (5 / 4)).Nonempty := ⟨0, by norm_num, by norm_num⟩
  obtain ⟨xmax, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hg.norm.continuousOn
  refine ⟨max 0 ‖g xmax‖, le_max_left _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ Icc (-1 / 4 : ℝ) (5 / 4)
  · exact (hmax hx).trans (le_max_right _ _)
  · rw [hsupp x hx, norm_zero]
    exact le_max_left _ _

private lemma bounded_of_cont_support_box {F : Type*} [NormedAddCommGroup F]
    {g : ℝ × ℝ → F} (hg : Continuous g)
    (hsupp : ∀ p ∉ Icc (-1 / 4 : ℝ) (5 / 4) ×ˢ Icc (-1 / 4 : ℝ) (5 / 4), g p = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p : ℝ × ℝ, ‖g p‖ ≤ M := by
  have hcomp : IsCompact (Icc (-1 / 4 : ℝ) (5 / 4) ×ˢ Icc (-1 / 4 : ℝ) (5 / 4)) :=
    isCompact_Icc.prod isCompact_Icc
  have hne : (Icc (-1 / 4 : ℝ) (5 / 4) ×ˢ Icc (-1 / 4 : ℝ) (5 / 4)).Nonempty :=
    ⟨(0, 0), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨pmax, _, hmax⟩ := hcomp.exists_isMaxOn hne hg.norm.continuousOn
  refine ⟨max 0 ‖g pmax‖, le_max_left _ _, fun p ↦ ?_⟩
  by_cases hp : p ∈ Icc (-1 / 4 : ℝ) (5 / 4) ×ˢ Icc (-1 / 4 : ℝ) (5 / 4)
  · exact (hmax hp).trans (le_max_right _ _)
  · rw [hsupp p hp, norm_zero]
    exact le_max_left _ _

private lemma extVectorField_lip (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) (cMinus cPlus κ v : ℝ) :
    ∀ p : ℝ × ℝ, ∃ r > 0, ∃ L : ℝ≥0,
      LipschitzOnWith L (extVectorField sys f a A hA cMinus cPlus κ v) (Metric.ball p r) :=
  locallyLipschitz_of_contDiff (contDiff_extVectorField sys hf ha hA cMinus cPlus κ v)

private lemma extVectorField_bdd (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) (cMinus cPlus κ v : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p : ℝ × ℝ, ‖extVectorField sys f a A hA cMinus cPlus κ v p‖ ≤ M := by
  let g₁ : ℝ × ℝ → ℝ := fun p ↦ unitBump p.1 * unitBump p.2 *
    ((extendFlux f p - v * (p.1 + adsorptionChordSlope a cMinus cPlus)) / extCapillaryFn A hA p)
  let g₂ : ℝ → ℝ := fun c ↦
    κ⁻¹ * cFactor sys (adsorptionChordSlope a cMinus cPlus) v * extCField a cMinus cPlus c
  have hg₁_cont : Continuous g₁ :=
    (contDiff_extVectorField sys hf ha hA cMinus cPlus κ v).continuous.fst
  have hg₂_cont : Continuous g₂ :=
    continuous_const.mul (contDiff_extCField ha cMinus cPlus).continuous
  obtain ⟨M₁, hM₁, hbd₁⟩ := bounded_of_cont_support_box hg₁_cont fun p hp ↦ by
    simp only [mem_prod, not_and_or] at hp
    rcases hp with h | h
    · simp [g₁, unitBump_eq_zero_notIcc h]
    · simp [g₁, unitBump_eq_zero_notIcc h]
  obtain ⟨M₂, hM₂, hbd₂⟩ := bounded_of_contDiff_support_Icc hg₂_cont fun c hc ↦ by
    simp [g₂, extCField_support hc]
  refine ⟨max M₁ M₂, le_max_of_le_left hM₁, fun p ↦ ?_⟩
  change max ‖g₁ p‖ ‖g₂ p.2‖ ≤ max M₁ M₂
  exact max_le ((hbd₁ p).trans (le_max_left _ _)) ((hbd₂ p.2).trans (le_max_right _ _))

end Helpers

section GlobalTraj

public section

/-- Canonical global 2D trajectory `ξ ↦ traj sys hf ha hA cMinus cPlus κ v p₀ ξ` through `p₀` at
`ξ = 0`, solving `\eqref{eq:dyn_sys_cap_non-eq}` / `\eqref{eq:dyn_sys_cap_diff}` everywhere inside
`[0, 1]²`. -/
def traj (sys : SystemKind) {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A)
    (cMinus cPlus κ v : ℝ) (p₀ : ℝ × ℝ) (ξ : ℝ) : ℝ × ℝ :=
  ODE.boundedLipschitzFlow (extVectorField sys f a A hA cMinus cPlus κ v)
    (extVectorField_lip sys hf ha hA cMinus cPlus κ v)
    (extVectorField_bdd sys hf ha hA cMinus cPlus κ v) p₀ ξ

@[simp]
theorem traj_zero (sys : SystemKind) {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A)
    (cMinus cPlus κ v : ℝ) (p₀ : ℝ × ℝ) :
    traj sys hf ha hA cMinus cPlus κ v p₀ 0 = p₀ :=
  ODE.boundedLipschitzFlow_zero _ _ _ p₀

theorem hasDerivAt_traj (sys : SystemKind) {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A)
    (cMinus cPlus κ v : ℝ) (p₀ : ℝ × ℝ) (ξ : ℝ) :
    HasDerivAt (traj sys hf ha hA cMinus cPlus κ v p₀)
      (extVectorField sys f a A hA cMinus cPlus κ v
        (traj sys hf ha hA cMinus cPlus κ v p₀ ξ)) ξ :=
  ODE.hasDerivAt_boundedLipschitzFlow _ _ _ p₀ ξ

theorem traj_add (sys : SystemKind) {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A)
    (cMinus cPlus κ v : ℝ) (p₀ : ℝ × ℝ) (ξ₁ ξ₂ : ℝ) :
    traj sys hf ha hA cMinus cPlus κ v p₀ (ξ₁ + ξ₂) =
      traj sys hf ha hA cMinus cPlus κ v (traj sys hf ha hA cMinus cPlus κ v p₀ ξ₁) ξ₂ :=
  ODE.boundedLipschitzFlow_add _ _ _ p₀ ξ₁ ξ₂

theorem continuous_traj_arg (sys : SystemKind) {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A)
    (cMinus cPlus κ v : ℝ) :
    Continuous (fun q : (ℝ × ℝ) × ℝ ↦ traj sys hf ha hA cMinus cPlus κ v q.1 q.2) :=
  ODE.continuous_boundedLipschitzFlow _ _ _

theorem traj_snd_eq_cFlow (sys : SystemKind) {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A)
    (cMinus cPlus κ v : ℝ) (p₀ : ℝ × ℝ) (ξ : ℝ) :
    (traj sys hf ha hA cMinus cPlus κ v p₀ ξ).2 =
      cFlow a ha cMinus cPlus p₀.2
        (κ⁻¹ * cFactor sys (adsorptionChordSlope a cMinus cPlus) v * ξ) := by
  let d₁ := adsorptionChordSlope a cMinus cPlus
  let α := κ⁻¹ * cFactor sys d₁ v
  let g₁ : ℝ → ℝ := fun t ↦ (traj sys hf ha hA cMinus cPlus κ v p₀ t).2
  let g₂ : ℝ → ℝ := fun t ↦ cFlow a ha cMinus cPlus p₀.2 (α * t)
  have hg₁ : ∀ t : ℝ, HasDerivAt g₁ (α * extCField a cMinus cPlus (g₁ t)) t := fun t ↦ by
    have hcomp := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_traj sys hf ha hA cMinus cPlus κ v p₀ t)
    convert hcomp <;> rfl
  have hg₂ : ∀ t : ℝ, HasDerivAt g₂ (α * extCField a cMinus cPlus (g₂ t)) t := fun t ↦ by
    have hcomp := (hasDerivAt_cFlow a ha cMinus cPlus p₀.2 (α * t)).scomp t
      ((hasDerivAt_id t).const_mul α)
    simpa [g₂, Function.comp_def, smul_eq_mul, mul_comm] using hcomp
  have hcomp_V : ContDiff ℝ 1 (fun c : ℝ ↦ α * extCField a cMinus cPlus c) :=
    contDiff_const.mul (contDiff_extCField ha cMinus cPlus)
  obtain ⟨cmax, _, hcmax⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, by norm_num, by norm_num⟩ : (Icc (-1 / 4 : ℝ) (5 / 4)).Nonempty)
    ((hcomp_V.continuous_fderiv one_ne_zero).norm.continuousOn)
  let K : ℝ≥0 := ‖fderiv ℝ (fun y ↦ α * extCField a cMinus cPlus y) cmax‖₊
  have hLip : LipschitzWith K (fun y : ℝ ↦ α * extCField a cMinus cPlus y) := by
    refine lipschitzWith_of_nnNorm_fderiv_le (hcomp_V.differentiable one_ne_zero) fun x ↦ ?_
    by_cases hx : x ∈ Icc (-1 / 4 : ℝ) (5 / 4)
    · exact hcmax hx
    · have hev : (fun y : ℝ ↦ α * extCField a cMinus cPlus y) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
        simp [extCField_support hy]
      rw [hev.fderiv_eq, fderiv_const_apply]
      simp
  have heq := ODE_solution_unique_univ
    (v := fun _ y ↦ α * extCField a cMinus cPlus y) (s := fun _ ↦ univ) (K := K) (t₀ := 0)
    (fun _ ↦ hLip.lipschitzOnWith) (fun t ↦ ⟨hg₁ t, trivial⟩) (fun t ↦ ⟨hg₂ t, trivial⟩)
    (by simp [g₁, g₂])
  exact congrFun heq ξ

theorem eq_traj_of_mem_Icc (sys : SystemKind) {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A)
    {cMinus cPlus κ v : ℝ} {γ : ℝ → ℝ × ℝ} {t₀ a₀ b₀ : ℝ} (ht₀ : t₀ ∈ Icc a₀ b₀)
    (hγ_mem : ∀ t ∈ Icc a₀ b₀, γ t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (hγ_deriv : ∀ t ∈ Icc a₀ b₀,
      HasDerivWithinAt γ (systemField sys f a A cMinus cPlus κ v (γ t)) (Icc a₀ b₀) t)
    {t : ℝ} (ht : t ∈ Icc a₀ b₀) :
    γ t = traj sys hf ha hA cMinus cPlus κ v (γ t₀) (t - t₀) := by
  let V := extVectorField sys f a A hA cMinus cPlus κ v
  have hV_cd : ContDiff ℝ 1 V := contDiff_extVectorField sys hf ha hA cMinus cPlus κ v
  let φ : ℝ → ℝ × ℝ := fun s ↦ traj sys hf ha hA cMinus cPlus κ v (γ t₀) (s - t₀)
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (V (φ s)) s := fun s ↦ by
    simpa [φ, V, Function.comp_def, one_smul] using
      (hasDerivAt_traj sys hf ha hA cMinus cPlus κ v (γ t₀) (s - t₀)).scomp s
        ((hasDerivAt_id s).sub_const t₀)
  have hγ_cont : ContinuousOn γ (Icc a₀ b₀) := fun s hs ↦ (hγ_deriv s hs).continuousWithinAt
  have hφ_cont : ContinuousOn φ (Icc a₀ b₀) :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hφ_deriv s).continuousAt).continuousOn
  have hK_ne : (γ '' Icc a₀ b₀ ∪ φ '' Icc a₀ b₀).Nonempty :=
    ⟨γ t₀, Or.inl (mem_image_of_mem _ ht₀)⟩
  have hK_comp : IsCompact (γ '' Icc a₀ b₀ ∪ φ '' Icc a₀ b₀) :=
    (isCompact_Icc.image_of_continuousOn hγ_cont).union
      (isCompact_Icc.image_of_continuousOn hφ_cont)
  obtain ⟨r, hr_pos, hK_sub⟩ : ∃ r > 0, (γ '' Icc a₀ b₀ ∪ φ '' Icc a₀ b₀) ⊆ closedBall 0 r := by
    obtain ⟨pmax, _, hpmax⟩ := hK_comp.exists_isMaxOn hK_ne continuous_norm.continuousOn
    refine ⟨‖pmax‖ + 1, by positivity, fun p hp ↦ mem_closedBall_zero_iff.mpr ?_⟩
    exact (hpmax hp).trans (le_add_of_nonneg_right zero_le_one)
  have hr_ne : (closedBall (0 : ℝ × ℝ) r).Nonempty :=
    ⟨0, mem_closedBall_zero_iff.mpr (by simpa using hr_pos.le)⟩
  obtain ⟨qmax, _, hqmax⟩ := (isCompact_closedBall (0 : ℝ × ℝ) r).exists_isMaxOn hr_ne
    (hV_cd.continuous_fderiv one_ne_zero).norm.continuousOn
  let K : ℝ≥0 := ‖fderiv ℝ V qmax‖₊
  have hV_lip : LipschitzOnWith K V (closedBall 0 r) :=
    (convex_closedBall 0 r).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ ↦ hV_cd.differentiable one_ne_zero x) (fun x hx ↦ hqmax hx)
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · have hsub : Icc t t₀ ⊆ Icc a₀ b₀ := Icc_subset_Icc ht.1 ht₀.2
    refine ODE_solution_unique_of_mem_Icc_left (v := fun _ p ↦ V p) (s := fun _ ↦ closedBall 0 r)
      (fun _ _ ↦ hV_lip) (hγ_cont.mono hsub) (fun s hs ↦ ?_)
      (fun s hs ↦ hK_sub (Or.inl (mem_image_of_mem _ (hsub (Ioc_subset_Icc_self hs)))))
      (hφ_cont.mono hsub) (fun s _ ↦ (hφ_deriv s).hasDerivWithinAt)
      (fun s hs ↦ hK_sub (Or.inr (mem_image_of_mem _ (hsub (Ioc_subset_Icc_self hs)))))
      (by simp [φ]) (left_mem_Icc.mpr hlt.le)
    have hs_mem : s ∈ Icc a₀ b₀ := hsub (Ioc_subset_Icc_self hs)
    have hnhds : Icc a₀ b₀ ∈ 𝓝[Iic s] s :=
      mem_of_superset (inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Ioi_mem_nhds (ht.1.trans_lt hs.1))))
        fun x hx ↦ ⟨hx.2.le, hx.1.trans (hs.2.trans ht₀.2)⟩
    have hsys := extVectorField_eq_systemField_of_mem sys f a hA cMinus cPlus κ v (hγ_mem s hs_mem)
    exact ((hγ_deriv s hs_mem).congr_deriv hsys.symm).mono_of_mem_nhdsWithin hnhds
  · simp
  · have hsub : Icc t₀ t ⊆ Icc a₀ b₀ := Icc_subset_Icc ht₀.1 ht.2
    refine ODE_solution_unique_of_mem_Icc_right (v := fun _ p ↦ V p) (s := fun _ ↦ closedBall 0 r)
      (fun _ _ ↦ hV_lip) (hγ_cont.mono hsub) (fun s hs ↦ ?_)
      (fun s hs ↦ hK_sub (Or.inl (mem_image_of_mem _ (hsub (Ico_subset_Icc_self hs)))))
      (hφ_cont.mono hsub) (fun s _ ↦ (hφ_deriv s).hasDerivWithinAt)
      (fun s hs ↦ hK_sub (Or.inr (mem_image_of_mem _ (hsub (Ico_subset_Icc_self hs)))))
      (by simp [φ]) (right_mem_Icc.mpr hgt.le)
    have hs_mem : s ∈ Icc a₀ b₀ := hsub (Ico_subset_Icc_self hs)
    have hnhds : Icc a₀ b₀ ∈ 𝓝[Ici s] s :=
      mem_of_superset (inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Iio_mem_nhds (hs.2.trans_le ht.2))))
        fun x hx ↦ ⟨(ht₀.1.trans hs.1).trans hx.1, hx.2.le⟩
    have hsys := extVectorField_eq_systemField_of_mem sys f a hA cMinus cPlus κ v (hγ_mem s hs_mem)
    exact ((hγ_deriv s hs_mem).congr_deriv hsys.symm).mono_of_mem_nhdsWithin hnhds

end

end GlobalTraj

section ParameterContinuity

private lemma contDiff_invCutoff (lo hi : ℝ) (hlo : 0 < lo) (hlohi : lo ≤ hi) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ 1 χ ∧ (∀ x ∈ Icc lo hi, χ x = x⁻¹) ∧
      (∀ x ∉ Icc (lo / 2) (hi + lo / 2), χ x = 0) := by
  let b : ContDiffBump ((lo + hi) / 2) :=
    { rIn := (hi - lo) / 2 + lo / 8
      rOut := (hi - lo) / 2 + lo / 2
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  let χ : ℝ → ℝ := fun x ↦ if x ≤ lo / 4 then 0 else b x / x
  have hb1 : ∀ x ∈ Icc lo hi, b x = 1 := fun x hx ↦ by
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_le_iff]
    change x - (lo + hi) / 2 ≤ (hi - lo) / 2 + lo / 8 ∧
      (lo + hi) / 2 - x ≤ (hi - lo) / 2 + lo / 8
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hb0 : ∀ x ∉ Icc (lo / 2) (hi + lo / 2), b x = 0 := fun x hx ↦ by
    apply b.zero_of_le_dist
    change (hi - lo) / 2 + lo / 2 ≤ dist x ((lo + hi) / 2)
    rw [Real.dist_eq]
    simp only [mem_Icc, not_and_or, not_le] at hx
    rcases hx with h | h
    · exact le_trans (by linarith) (neg_le_abs _)
    · exact le_trans (by linarith) (le_abs_self _)
  refine ⟨χ, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    rcases lt_or_ge x (lo / 2) with hlt | hge
    · have hev : χ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hlt] with y hy
        have hy_out : y ∉ Icc (lo / 2) (hi + lo / 2) := fun h ↦ hy.not_ge h.1
        by_cases hy4 : y ≤ lo / 4
        · simp [χ, hy4]
        · simp [χ, hy4, hb0 y hy_out]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hev : χ =ᶠ[𝓝 x] fun y ↦ b y / y := by
        filter_upwards [Ioi_mem_nhds (by linarith : lo / 4 < x)] with y hy
        simp [χ, not_le.mpr hy]
      have hdiv : ContDiffAt ℝ 1 (fun y ↦ b y / y) x :=
        (b.contDiff (n := (1 : ℕ∞))).contDiffAt.div contDiffAt_id (by linarith)
      exact hdiv.congr_of_eventuallyEq hev
  · dsimp only [χ]
    split_ifs with h
    · exact absurd h (not_le.mpr (by linarith [hx.1]))
    · rw [hb1 x hx, inv_eq_one_div]
  · by_cases hx4 : x ≤ lo / 4
    · simp [χ, hx4]
    · simp [χ, hx4, hb0 x hx]

private lemma contDiff_boxBump (lo hi : ℝ) (hlo : 0 < lo) (hlohi : lo ≤ hi) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ ∧ (∀ x ∈ Icc lo hi, ψ x = 1) ∧
      (∀ x ∉ Icc (lo / 2) (hi + lo / 2), ψ x = 0) := by
  let b : ContDiffBump ((lo + hi) / 2) :=
    { rIn := (hi - lo) / 2 + lo / 8
      rOut := (hi - lo) / 2 + lo / 2
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  refine ⟨b, b.contDiff (n := (1 : ℕ∞)), fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_le_iff]
    change x - (lo + hi) / 2 ≤ (hi - lo) / 2 + lo / 8 ∧
      (lo + hi) / 2 - x ≤ (hi - lo) / 2 + lo / 8
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · apply b.zero_of_le_dist
    change (hi - lo) / 2 + lo / 2 ≤ dist x ((lo + hi) / 2)
    rw [Real.dist_eq]
    simp only [mem_Icc, not_and_or, not_le] at hx
    rcases hx with h | h
    · exact le_trans (by linarith) (neg_le_abs _)
    · exact le_trans (by linarith) (le_abs_self _)

public section

/-- Joint continuity of `(κ, v, p₀, ξ) ↦ traj sys hf ha hA cMinus cPlus κ v p₀ ξ`
for `(κ, v) ∈ (0, ∞) × (0, ∞)` and `(p₀, ξ) ∈ ℝ² × ℝ`. -/
theorem continuousOn_traj (sys : SystemKind) {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A)
    (cMinus cPlus : ℝ) :
    ContinuousOn
      (fun q : (ℝ × ℝ) × (ℝ × ℝ) × ℝ ↦
        traj sys hf ha hA cMinus cPlus q.1.1 q.1.2 q.2.1 q.2.2)
      ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ (univ ×ˢ univ)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun q₀ ↦ ?_
  rcases q₀ with ⟨⟨⟨κ₀, v₀⟩, p₀, ξ₀⟩, ⟨⟨hκ₀, hv₀⟩, _, _⟩⟩
  change 0 < κ₀ at hκ₀
  change 0 < v₀ at hv₀
  set κLo := κ₀ / 2; set κHi := 3 * κ₀ / 2
  set vLo := v₀ / 2; set vHi := 3 * v₀ / 2
  have hκLo_pos : 0 < κLo := by dsimp only [κLo]; positivity
  have hvLo_pos : 0 < vLo := by dsimp only [vLo]; positivity
  have hκ_le : κLo ≤ κHi := by dsimp only [κLo, κHi]; linarith
  have hv_le : vLo ≤ vHi := by dsimp only [vLo, vHi]; linarith
  obtain ⟨χκ, hχκ_cd, hχκ_one, hχκ_zero⟩ := contDiff_invCutoff κLo κHi hκLo_pos hκ_le
  obtain ⟨χv, hχv_cd, hχv_one, hχv_zero⟩ := contDiff_invCutoff vLo vHi hvLo_pos hv_le
  obtain ⟨ψκ, hψκ_cd, hψκ_one, hψκ_zero⟩ := contDiff_boxBump κLo κHi hκLo_pos hκ_le
  obtain ⟨ψv, hψv_cd, hψv_one, hψv_zero⟩ := contDiff_boxBump vLo vHi hvLo_pos hv_le
  let d₁ := adsorptionChordSlope a cMinus cPlus
  let idv : ℝ → ℝ := fun v ↦ ψv v * v
  let cfCut : ℝ → ℝ := fun v ↦ match sys with | .nonEq => χv v * d₁⁻¹ | .diff => idv v
  let augField : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ := fun q ↦
    (0, 0,
      ψκ q.1 * ψv q.2.1 * (unitBump q.2.2.1 * unitBump q.2.2.2 *
        ((extendFlux f q.2.2 - idv q.2.1 * (q.2.2.1 + d₁)) / extCapillaryFn A hA q.2.2)),
      χκ q.1 * cfCut q.2.1 * extCField a cMinus cPlus q.2.2.2)
  have hcfCut_cd : ContDiff ℝ 1 cfCut := by
    cases sys
    · exact hχv_cd.mul contDiff_const
    · exact hψv_cd.mul contDiff_id
  have haug_cd : ContDiff ℝ 1 augField := by
    have hq1 : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.1) := contDiff_fst
    have hq21 : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.1) := contDiff_fst.comp contDiff_snd
    have hq22 : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.2) := contDiff_snd.comp contDiff_snd
    have hq221 : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.2.1) := contDiff_fst.comp hq22
    have hq222 : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.2.2) := contDiff_snd.comp hq22
    have hidv : ContDiff ℝ 1 idv := hψv_cd.mul contDiff_id
    have hb : ContDiff ℝ 1 unitBump := unitBump.contDiff (n := (1 : ℕ∞))
    have hflux : ContDiff ℝ 1 (extendFlux f) := (contDiff_extendFlux hf.1).of_le (by decide)
    have hs := ((hψκ_cd.comp hq1).mul (hψv_cd.comp hq21)).mul
      (((hb.comp hq221).mul (hb.comp hq222)).mul
        (((hflux.comp hq22).sub ((hidv.comp hq21).mul (hq221.add (contDiff_const (c := d₁))))).div
          ((contDiff_extCapillaryFn hA).comp hq22)
          fun q ↦ (extCapillaryFn_pos hA q.2.2).ne'))
    have hc := ((hχκ_cd.comp hq1).mul (hcfCut_cd.comp hq21)).mul
      ((contDiff_extCField ha cMinus cPlus).comp hq222)
    exact contDiff_const.prodMk (contDiff_const.prodMk (hs.prodMk hc))
  have haug_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ q : ℝ × ℝ × ℝ × ℝ, ‖augField q‖ ≤ M := by
    let K : Set (ℝ × ℝ × ℝ × ℝ) :=
      Icc (κLo / 2) (κHi + κLo / 2) ×ˢ
        (Icc (vLo / 2) (vHi + vLo / 2) ×ˢ
          (Icc (-1 / 4 : ℝ) (5 / 4) ×ˢ Icc (-1 / 4 : ℝ) (5 / 4)))
    have hK_comp : IsCompact K :=
      isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    have hK_ne : K.Nonempty := ⟨(κ₀, v₀, 0, 0), by
      dsimp only [K, mem_prod, mem_Icc, κLo, κHi, vLo, vHi]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
        ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩
    obtain ⟨qmax, _, hqmax⟩ := hK_comp.exists_isMaxOn hK_ne haug_cd.continuous.norm.continuousOn
    let KC : Set (ℝ × ℝ × ℝ) :=
      Icc (κLo / 2) (κHi + κLo / 2) ×ˢ (Icc (vLo / 2) (vHi + vLo / 2) ×ˢ Icc (-1 / 4 : ℝ) (5 / 4))
    have hKC_comp : IsCompact KC := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hKC_ne : KC.Nonempty := ⟨(κ₀, v₀, 0), by
      dsimp only [KC, mem_prod, mem_Icc, κLo, κHi, vLo, vHi]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩⟩⟩
    let gC : ℝ × ℝ × ℝ → ℝ := fun r ↦ χκ r.1 * cfCut r.2.1 * extCField a cMinus cPlus r.2.2
    have hgC_cont : Continuous gC :=
      ((hχκ_cd.continuous.comp continuous_fst).mul
        (hcfCut_cd.continuous.comp (continuous_fst.comp continuous_snd))).mul
        ((contDiff_extCField ha cMinus cPlus).continuous.comp (continuous_snd.comp continuous_snd))
    obtain ⟨rmax, _, hrmax⟩ := hKC_comp.exists_isMaxOn hKC_ne hgC_cont.norm.continuousOn
    refine ⟨max 0 (max ‖augField qmax‖ ‖gC rmax‖), le_max_left _ _, fun q ↦ ?_⟩
    by_cases hq : q ∈ K
    · exact (hqmax hq).trans (le_max_of_le_right (le_max_left _ _))
    · have hs0 : (augField q).2.2.1 = 0 := by
        by_cases hκ : q.1 ∈ Icc (κLo / 2) (κHi + κLo / 2)
        · by_cases hv : q.2.1 ∈ Icc (vLo / 2) (vHi + vLo / 2)
          · by_cases hs : q.2.2.1 ∈ Icc (-1 / 4 : ℝ) (5 / 4)
            · have hc : q.2.2.2 ∉ Icc (-1 / 4 : ℝ) (5 / 4) := fun hc ↦ hq ⟨hκ, hv, hs, hc⟩
              simp [augField, unitBump_eq_zero_notIcc hc]
            · simp [augField, unitBump_eq_zero_notIcc hs]
          · simp [augField, hψv_zero _ hv]
        · simp [augField, hψκ_zero _ hκ]
      have hc_le : ‖(augField q).2.2.2‖ ≤ max 0 (max ‖augField qmax‖ ‖gC rmax‖) := by
        by_cases hr : (q.1, q.2.1, q.2.2.2) ∈ KC
        · exact (hrmax hr).trans (le_max_of_le_right (le_max_right _ _))
        · simp only [KC, mem_prod, not_and_or] at hr
          have hz : (augField q).2.2.2 = 0 := by
            rcases hr with hκ | (hv | hc)
            · simp [augField, hχκ_zero _ hκ]
            · have hcf0 : cfCut q.2.1 = 0 := by
                cases sys with
                | nonEq =>
                    dsimp only [cfCut]
                    rw [hχv_zero _ hv, zero_mul]
                | diff =>
                    dsimp only [cfCut, idv]
                    rw [hψv_zero _ hv, zero_mul]
              simp [augField, hcf0]
            · simp [augField, extCField_support hc]
          rw [hz, norm_zero]
          exact le_max_left _ _
      change max ‖(0 : ℝ)‖ (max ‖(0 : ℝ)‖ (max ‖(augField q).2.2.1‖ ‖(augField q).2.2.2‖)) ≤ _
      rw [hs0, norm_zero]
      simpa using hc_le
  have haug_lip := fun q ↦ locallyLipschitz_of_contDiff haug_cd q
  let Φ := ODE.boundedLipschitzFlow augField haug_lip haug_bdd
  have hΦ_cont : Continuous (fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ ↦ Φ p.1 p.2) :=
    ODE.continuous_boundedLipschitzFlow augField haug_lip haug_bdd
  let embed : {q : (ℝ × ℝ) × (ℝ × ℝ) × ℝ //
      q ∈ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ (univ ×ˢ univ)} → (ℝ × ℝ × ℝ × ℝ) × ℝ :=
    fun q ↦ ((q.1.1.1, q.1.1.2, q.1.2.1), q.1.2.2)
  have hembed_cont : Continuous embed :=
    ((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  have hcomp_cont : ContinuousAt
      (fun q : {q : (ℝ × ℝ) × (ℝ × ℝ) × ℝ //
          q ∈ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ (univ ×ˢ univ)} ↦ (Φ (embed q).1 (embed q).2).2.2)
      ⟨((κ₀, v₀), p₀, ξ₀), ⟨⟨hκ₀, hv₀⟩, trivial, trivial⟩⟩ :=
    (continuous_snd.comp continuous_snd).continuousAt.comp
      ((hΦ_cont.continuousAt).comp hembed_cont.continuousAt)
  let U : Set {q : (ℝ × ℝ) × (ℝ × ℝ) × ℝ //
      q ∈ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ (univ ×ˢ univ)} :=
    {q | q.1.1.1 ∈ Ioo κLo κHi ∧ q.1.1.2 ∈ Ioo vLo vHi}
  have hU_open : IsOpen U :=
    (isOpen_Ioo.preimage (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))).inter
      (isOpen_Ioo.preimage (continuous_snd.comp (continuous_fst.comp continuous_subtype_val)))
  have hU_mem : (⟨((κ₀, v₀), p₀, ξ₀), ⟨⟨hκ₀, hv₀⟩, trivial, trivial⟩⟩ :
      {q // q ∈ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ (univ ×ˢ univ)}) ∈ U := by
    dsimp only [U, mem_ofPred_eq, mem_Ioo, κLo, κHi, vLo, vHi]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  refine hcomp_cont.congr ?_
  filter_upwards [hU_open.mem_nhds hU_mem] with q hq
  have hκ_mem : q.1.1.1 ∈ Icc κLo κHi := Ioo_subset_Icc_self hq.1
  have hv_mem : q.1.1.2 ∈ Icc vLo vHi := Ioo_subset_Icc_self hq.2
  let γ : ℝ → ℝ × ℝ × ℝ × ℝ := fun ξ ↦
    (q.1.1.1, q.1.1.2, traj sys hf ha hA cMinus cPlus q.1.1.1 q.1.1.2 q.1.2.1 ξ)
  have hγ_deriv : ∀ ξ : ℝ, HasDerivAt γ (augField (γ ξ)) ξ := fun ξ ↦ by
    have ht := hasDerivAt_traj sys hf ha hA cMinus cPlus q.1.1.1 q.1.1.2 q.1.2.1 ξ
    have heq_f : augField (γ ξ) =
        (0, 0, extVectorField sys f a A hA cMinus cPlus q.1.1.1 q.1.1.2
          (traj sys hf ha hA cMinus cPlus q.1.1.1 q.1.1.2 q.1.2.1 ξ)) := by
      have hcf : cfCut q.1.1.2 = cFactor sys d₁ q.1.1.2 := by
        cases sys with
        | nonEq =>
            simp only [cfCut, hχv_one _ hv_mem, cFactor_nonEq]
            rw [mul_inv, mul_comm]
        | diff => simp [cfCut, idv, hψv_one _ hv_mem]
      simp [augField, γ, extVectorField_def, hψκ_one _ hκ_mem, hψv_one _ hv_mem,
        hχκ_one _ hκ_mem, idv, hcf, d₁]
    have hconst1 : HasDerivAt (fun _ : ℝ ↦ q.1.1.1) 0 ξ := hasDerivAt_const ξ q.1.1.1
    have hconst2 : HasDerivAt (fun _ : ℝ ↦ q.1.1.2) 0 ξ := hasDerivAt_const ξ q.1.1.2
    have hγd : HasDerivAt γ
        (0, 0, extVectorField sys f a A hA cMinus cPlus q.1.1.1 q.1.1.2
          (traj sys hf ha hA cMinus cPlus q.1.1.1 q.1.1.2 q.1.2.1 ξ)) ξ :=
      hconst1.prodMk (hconst2.prodMk ht)
    rwa [heq_f]
  have hΦ_eq := ODE.eq_boundedLipschitzFlow augField haug_lip haug_bdd hγ_deriv
  have hev_eq := congrFun hΦ_eq q.1.2.2
  simp only [γ, traj_zero, embed, Φ] at hev_eq ⊢
  exact congrArg (fun x : ℝ × ℝ × ℝ × ℝ ↦ x.2.2) hev_eq.symm

end

end ParameterContinuity

end Papers.arxiv_2111_15001

end
