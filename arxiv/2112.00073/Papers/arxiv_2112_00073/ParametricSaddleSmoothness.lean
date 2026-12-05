module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael K.-H. Kiessling, Eric Ling, A.
   Shadi Tahvildar-Zadeh, "On the discrete Dirac spectrum of a point electron in the
   zero-gravity Kerr–Newman spacetime", arXiv:2112.00073, https://arxiv.org/abs/2112.00073, DOI:
   https://doi.org/10.1063/5.0084471. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Compact
import Papers.arxiv_2112_00073.ParametricSaddleTail
import TauCeti.Analysis.Calculus.ContinuousMap.Basic

/-!
# `C¹` Parametric Dependence and Variational Formula for 1D Saddle Manifolds

This module proves parametric `C¹` regularity and the variation-of-constants integral formula for
1D unstable (`τ → -∞`) and stable (`τ → +∞`) saddle manifolds of nonautonomous scalar ODEs
`y'(τ) = g p (xFlow τ) (y τ)` with parameters `p ∈ U ⊆ ℝ × ℝ`.

## Main declarations

* `unstable_manifold_c1_variational`: `C¹` dependence of `p ↦ y p 0` and variation-of-constants
  integral formula on `Set.Iic 0` for parametric unstable saddle manifolds.
* `stable_manifold_c1_variational`: `C¹` dependence of `p ↦ y p 0` and variation-of-constants
  integral formula on `Set.Ici 0` (via time reversal) for parametric stable saddle manifolds.

## Source correspondence

* `Draft3.tex` (`arXiv:2112.00073`), Section 3.6:
  smooth dependence on parameters and variation-of-constants identities used in Propositions
  `\label{lambda c1 prop}` (Prop. 3.26) and `\label{E c1 prop}` (Prop. 3.27).
-/

public section

open Filter MeasureTheory Real Set Topology

namespace Papers.arxiv_2112_00073

noncomputable section

/-! ### 1. Smooth Box Cutoff Using `Real.smoothTransition` -/

private def coordCutoff (c r x : ℝ) : ℝ :=
  Real.smoothTransition (((2 * r) ^ 2 - (x - c) ^ 2) / (3 * r ^ 2))

private lemma contDiff_coordCutoff (c r : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (coordCutoff c r) := by
  unfold coordCutoff
  refine Real.smoothTransition.contDiff.comp ?_
  exact (contDiff_const.sub ((contDiff_id.sub contDiff_const).pow 2)).div_const _

private lemma coordCutoff_eq_one {c r x : ℝ} (hr : 0 < r) (hx : |x - c| ≤ r) :
    coordCutoff c r x = 1 := by
  unfold coordCutoff
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (by positivity)]
  have hsq : (x - c) ^ 2 ≤ r ^ 2 := by nlinarith [sq_abs (x - c), abs_nonneg (x - c)]
  linarith

private lemma coordCutoff_eq_zero {c r x : ℝ} (hr : 0 < r) (hx : 2 * r ≤ |x - c|) :
    coordCutoff c r x = 0 := by
  unfold coordCutoff
  refine Real.smoothTransition.zero_of_nonpos ?_
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  have hsq : (2 * r) ^ 2 ≤ (x - c) ^ 2 := by nlinarith [sq_abs (x - c)]
  linarith

private def boxCutoff (p₀ : ℝ × ℝ) (r R : ℝ) (q : (ℝ × ℝ) × ℝ) : ℝ :=
  coordCutoff p₀.1 r q.1.1 * coordCutoff p₀.2 r q.1.2 * coordCutoff 0 R q.2

private lemma contDiff_boxCutoff (p₀ : ℝ × ℝ) (r R : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (boxCutoff p₀ r R) := by
  unfold boxCutoff
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦ coordCutoff p₀.1 r q.1.1) :=
    (contDiff_coordCutoff p₀.1 r).comp (contDiff_fst.comp contDiff_fst)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦ coordCutoff p₀.2 r q.1.2) :=
    (contDiff_coordCutoff p₀.2 r).comp (contDiff_snd.comp contDiff_fst)
  have h3 : ContDiff ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦ coordCutoff 0 R q.2) :=
    (contDiff_coordCutoff 0 R).comp contDiff_snd
  exact (h1.mul h2).mul h3

private lemma boxCutoff_eq_one {p₀ : ℝ × ℝ} {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    {q : (ℝ × ℝ) × ℝ} (hp : q.1 ∈ Metric.closedBall p₀ r) (hz : |q.2| ≤ R) :
    boxCutoff p₀ r R q = 1 := by
  have hp_dist : max |q.1.1 - p₀.1| |q.1.2 - p₀.2| ≤ r := by
    simpa [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq] using hp
  have h1 := coordCutoff_eq_one hr ((le_max_left _ _).trans hp_dist)
  have h2 := coordCutoff_eq_one hr ((le_max_right _ _).trans hp_dist)
  have h3 := coordCutoff_eq_one hR (by rwa [sub_zero])
  rw [boxCutoff, h1, h2, h3, one_mul, one_mul]

private lemma boxCutoff_eventually_zero_outside {p₀ : ℝ × ℝ} {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    {q : (ℝ × ℝ) × ℝ} (hq : q ∉ Metric.closedBall p₀ (2 * r) ×ˢ Set.Icc (-2 * R) (2 * R)) :
    boxCutoff p₀ r R =ᶠ[𝓝 q] 0 := by
  have hcases : 2 * r < |q.1.1 - p₀.1| ∨ 2 * r < |q.1.2 - p₀.2| ∨ 2 * R < |q.2| := by
    by_contra hnot
    push Not at hnot
    apply hq
    have hq2 : -2 * R ≤ q.2 ∧ q.2 ≤ 2 * R := by
      have h := abs_le.mp hnot.2.2
      exact ⟨by linarith, h.2⟩
    refine ⟨?_, hq2⟩
    simpa [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq] using max_le hnot.1 hnot.2.1
  rcases hcases with h1 | h2 | h3
  · have hopen : IsOpen {w : (ℝ × ℝ) × ℝ | 2 * r < |w.1.1 - p₀.1|} :=
      isOpen_lt continuous_const
        (((continuous_fst.comp continuous_fst).sub continuous_const).abs)
    refine Filter.eventually_of_mem (hopen.mem_nhds h1) fun w hw ↦ ?_
    rw [Pi.zero_apply, boxCutoff, coordCutoff_eq_zero hr (le_of_lt hw), zero_mul, zero_mul]
  · have hopen : IsOpen {w : (ℝ × ℝ) × ℝ | 2 * r < |w.1.2 - p₀.2|} :=
      isOpen_lt continuous_const
        (((continuous_snd.comp continuous_fst).sub continuous_const).abs)
    refine Filter.eventually_of_mem (hopen.mem_nhds h2) fun w hw ↦ ?_
    rw [Pi.zero_apply, boxCutoff, coordCutoff_eq_zero hr (le_of_lt hw), mul_zero, zero_mul]
  · have hopen : IsOpen {w : (ℝ × ℝ) × ℝ | 2 * R < |w.2|} :=
      isOpen_lt continuous_const continuous_snd.abs
    refine Filter.eventually_of_mem (hopen.mem_nhds h3) fun w hw ↦ ?_
    have hw' : 2 * R ≤ |w.2 - 0| := by rw [sub_zero]; exact le_of_lt hw
    rw [Pi.zero_apply, boxCutoff, coordCutoff_eq_zero hR hw', mul_zero]

/-! ### 2. Variational ODE Along Any `C¹` Path of Solutions -/

private lemma hasDerivAt_fderiv_on_Ioo_of_c1_path
    {a b : ℝ} (hab : a < b)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ U)
    {g : (ℝ × ℝ) → ℝ → ℝ → ℝ}
    (hg_smooth : ContDiff ℝ 2 (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ g q.1 q.2.1 q.2.2))
    {xFlow : ℝ → ℝ} (hx_cont : Continuous xFlow)
    {y : (ℝ × ℝ) → ℝ → ℝ}
    (Φ : (ℝ × ℝ) → C(Set.Icc a b, ℝ))
    (hΦ_cd : ContDiffOn ℝ 1 Φ U)
    (hy_eq : ∀ p ∈ U, ∀ t : Set.Icc a b, y p (t : ℝ) = Φ p t)
    (hy_deriv : ∀ p ∈ U, ∀ τ ∈ Set.Ioo a b, HasDerivAt (y p) (g p (xFlow τ) (y p τ)) τ)
    (dp : ℝ × ℝ) :
    ContinuousOn (fun t ↦ fderiv ℝ (fun p ↦ y p t) p₀ dp) (Set.Icc a b) ∧
      ∀ τ ∈ Set.Ioo a b,
        HasDerivAt (fun t ↦ fderiv ℝ (fun p ↦ y p t) p₀ dp)
          (deriv (g p₀ (xFlow τ)) (y p₀ τ) * fderiv ℝ (fun p ↦ y p τ) p₀ dp +
            fderiv ℝ (fun p ↦ g p (xFlow τ) (y p₀ τ)) p₀ dp) τ := by
  let G_all : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q ↦ g q.1 q.2.1 q.2.2
  let DF := fderiv ℝ G_all
  have hDF_cont : Continuous DF := hg_smooth.continuous_fderiv (by decide)
  let dg_p : (ℝ × ℝ) → ℝ → ℝ → ((ℝ × ℝ) →L[ℝ] ℝ) := fun p x z ↦
    (DF (p, (x, z))).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ))
  let dg_y : (ℝ × ℝ) → ℝ → ℝ → ℝ := fun p x z ↦
    DF (p, (x, z)) ((0, 0), ((0 : ℝ), (1 : ℝ)))
  have hdg_p_cont : Continuous (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ dg_p q.1 q.2.1 q.2.2) :=
    ((ContinuousLinearMap.compL ℝ (ℝ × ℝ) ((ℝ × ℝ) × ℝ × ℝ) ℝ).flip
      (ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ))).continuous.comp hDF_cont
  have hdg_y_cont : Continuous (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ dg_y q.1 q.2.1 q.2.2) :=
    hDF_cont.clm_apply continuous_const
  have hdg_y_eq : ∀ q : ℝ × ℝ, ∀ x z : ℝ, dg_y q x z = deriv (g q x) z := fun q x z ↦ by
    have hline : HasDerivAt (fun z' : ℝ ↦ (q, (x, z'))) ((0, 0), ((0 : ℝ), (1 : ℝ))) z :=
      (hasDerivAt_const z q).prodMk ((hasDerivAt_const z x).prodMk (hasDerivAt_id z))
    exact ((hg_smooth.differentiable (by decide) (q, (x, z))).hasFDerivAt.comp_hasDerivAt
      z hline).deriv.symm
  have hdg_p_eq : ∀ q : ℝ × ℝ, ∀ x z : ℝ,
      HasFDerivAt (fun p ↦ g p x z) (dg_p q x z) q := fun q x z ↦ by
    have hd : HasFDerivAt G_all (DF (q, (x, z))) (q, (x, z)) :=
      (hg_smooth.differentiable (by decide) (q, (x, z))).hasFDerivAt
    have hleft : HasFDerivAt (fun p : ℝ × ℝ ↦ (p, (x, z)))
        (ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ)) q :=
      hasFDerivAt_prodMk_left q (x, z)
    exact hd.comp q hleft
  have hΦ_cd' : DifferentiableOn ℝ Φ U ∧ ContDiffOn ℝ 0 (fderiv ℝ Φ) U := by
    have h := (contDiffOn_succ_iff_fderiv_of_isOpen hU).mp
      (show ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) Φ U from hΦ_cd)
    exact ⟨h.1, h.2.2⟩
  have hdΦ_cont : ContinuousOn (fderiv ℝ Φ) U := contDiffOn_zero.mp hΦ_cd'.2
  have hΦ_cont : ContinuousOn Φ U := hΦ_cd'.1.continuousOn
  have hΦ_hasFDeriv : ∀ p ∈ U, HasFDerivAt Φ (fderiv ℝ Φ p) p := fun p hp ↦
    (hΦ_cd'.1 p hp).differentiableAt (hU.mem_nhds hp) |>.hasFDerivAt
  have hy_eval_deriv : ∀ p ∈ U, ∀ t : Set.Icc a b,
      HasFDerivAt (fun p' ↦ y p' (t : ℝ))
        ((ContinuousMap.evalCLM ℝ t).comp (fderiv ℝ Φ p)) p := by
    intro p hp t
    have heq : (fun p' ↦ y p' (t : ℝ)) =ᶠ[𝓝 p] fun p' ↦ ContinuousMap.evalCLM ℝ t (Φ p') :=
      Filter.eventually_of_mem (hU.mem_nhds hp) fun p' hp' ↦ hy_eq p' hp' t
    exact (((ContinuousMap.evalCLM ℝ t).hasFDerivAt).comp p
      (hΦ_hasFDeriv p hp)).congr_of_eventuallyEq heq
  have hu_eq : ∀ t : Set.Icc a b,
      fderiv ℝ (fun p ↦ y p (t : ℝ)) p₀ dp = (fderiv ℝ Φ p₀ dp) t := fun t ↦ by
    rw [(hy_eval_deriv p₀ hp₀ t).fderiv]
    rfl
  have hu_cont : ContinuousOn (fun τ ↦ fderiv ℝ (fun p ↦ y p τ) p₀ dp) (Set.Icc a b) := by
    refine ((fderiv ℝ Φ p₀ dp).continuous.comp
      (continuous_projIcc (a := a) (b := b) (h := hab.le))).continuousOn.congr ?_
    intro τ hτ
    dsimp only [Function.comp_apply]
    rw [Set.projIcc_of_mem hab.le hτ]
    exact hu_eq ⟨τ, hτ⟩
  let Ψ : (ℝ × ℝ) → C(Set.Icc a b, ℝ) := fun p ↦
    ⟨fun t ↦ g p (xFlow (t : ℝ)) (Φ p t), by
      have hp_c : Continuous (fun _ : Set.Icc a b ↦ p) := continuous_const
      have hx_c : Continuous (fun t : Set.Icc a b ↦ xFlow (t : ℝ)) :=
        hx_cont.comp continuous_subtype_val
      have harg := hp_c.prodMk (hx_c.prodMk (Φ p).continuous)
      exact hg_smooth.continuous.comp harg⟩
  let DΨ_map : (ℝ × ℝ) → C(Set.Icc a b, (ℝ × ℝ) →L[ℝ] ℝ) := fun p ↦
    ⟨fun t ↦ dg_p p (xFlow (t : ℝ)) (Φ p t) +
        dg_y p (xFlow (t : ℝ)) (Φ p t) • ((ContinuousMap.evalCLM ℝ t).comp (fderiv ℝ Φ p)), by
      have hp_c : Continuous (fun _ : Set.Icc a b ↦ p) := continuous_const
      have hx_c : Continuous (fun t : Set.Icc a b ↦ xFlow (t : ℝ)) :=
        hx_cont.comp continuous_subtype_val
      have harg := hp_c.prodMk (hx_c.prodMk (Φ p).continuous)
      have h1 : Continuous (fun t : Set.Icc a b ↦ dg_p p (xFlow (t : ℝ)) (Φ p t)) :=
        hdg_p_cont.comp harg
      have h2 : Continuous (fun t : Set.Icc a b ↦ dg_y p (xFlow (t : ℝ)) (Φ p t)) :=
        hdg_y_cont.comp harg
      have h3 : Continuous (fun t : Set.Icc a b ↦
          (ContinuousMap.evalCLM ℝ t : C(Set.Icc a b, ℝ) →L[ℝ] ℝ).comp (fderiv ℝ Φ p)) := by
        rw [Metric.continuous_iff]
        intro t₀ ε hε
        let g₁ : C(Set.Icc a b, ℝ) := fderiv ℝ Φ p (1, 0)
        let g₂ : C(Set.Icc a b, ℝ) := fderiv ℝ Φ p (0, 1)
        obtain ⟨δ₁, hδ₁, hd₁⟩ := Metric.continuous_iff.mp g₁.continuous t₀ (ε / 4) (by positivity)
        obtain ⟨δ₂, hδ₂, hd₂⟩ := Metric.continuous_iff.mp g₂.continuous t₀ (ε / 4) (by positivity)
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht ↦ ?_⟩
        have h1' : |g₁ t - g₁ t₀| ≤ ε / 4 := by
          have := hd₁ t (ht.trans_le (min_le_left _ _))
          rw [Real.dist_eq] at this
          exact this.le
        have h2' : |g₂ t - g₂ t₀| ≤ ε / 4 := by
          have := hd₂ t (ht.trans_le (min_le_right _ _))
          rw [Real.dist_eq] at this
          exact this.le
        rw [dist_eq_norm]
        refine lt_of_le_of_lt
          (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun dq ↦ ?_) (half_lt_self hε)
        have hdq_eq : dq = dq.1 • ((1 : ℝ), (0 : ℝ)) + dq.2 • ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp
        have hmap : fderiv ℝ Φ p dq = dq.1 • g₁ + dq.2 • g₂ := by
          conv_lhs => rw [hdq_eq]
          rw [map_add, map_smul, map_smul]
        have hval : (((ContinuousMap.evalCLM ℝ t).comp (fderiv ℝ Φ p) -
            (ContinuousMap.evalCLM ℝ t₀).comp (fderiv ℝ Φ p)) dq) =
            dq.1 * (g₁ t - g₁ t₀) + dq.2 * (g₂ t - g₂ t₀) := by
          simp only [sub_apply, ContinuousLinearMap.comp_apply,
            ContinuousMap.evalCLM_apply, hmap, ContinuousMap.add_apply, ContinuousMap.smul_apply,
            smul_eq_mul]
          ring
        have hbd1 : |dq.1| ≤ ‖dq‖ := by
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
          exact le_max_left _ _
        have hbd2 : |dq.2| ≤ ‖dq‖ := by
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
          exact le_max_right _ _
        rw [Real.norm_eq_abs, hval]
        calc
          |dq.1 * (g₁ t - g₁ t₀) + dq.2 * (g₂ t - g₂ t₀)|
              ≤ |dq.1 * (g₁ t - g₁ t₀)| + |dq.2 * (g₂ t - g₂ t₀)| := abs_add_le _ _
          _ = |dq.1| * |g₁ t - g₁ t₀| + |dq.2| * |g₂ t - g₂ t₀| := by rw [abs_mul, abs_mul]
          _ ≤ ‖dq‖ * (ε / 4) + ‖dq‖ * (ε / 4) :=
            add_le_add (mul_le_mul hbd1 h1' (abs_nonneg _) (norm_nonneg _))
              (mul_le_mul hbd2 h2' (abs_nonneg _) (norm_nonneg _))
          _ = (ε / 2) * ‖dq‖ := by ring
      exact h1.add (h2.smul h3)⟩
  obtain ⟨r₀, hr₀, hball_U⟩ := Metric.isOpen_iff.mp hU p₀ hp₀
  have hclosed_U : Metric.closedBall p₀ (r₀ / 2) ⊆ U := fun p hp ↦
    hball_U ((Metric.mem_closedBall.mp hp).trans_lt (by linarith))
  have hDΨ_contAt : ContinuousAt DΨ_map p₀ := by
    refine (Metric.continuousAt_iff (α := ℝ × ℝ)
      (β := C(Set.Icc a b, (ℝ × ℝ) →L[ℝ] ℝ))).mpr fun ε hε ↦ ?_
    let K_c : Set ((ℝ × ℝ) × Set.Icc a b) := Metric.closedBall p₀ (r₀ / 2) ×ˢ Set.univ
    have hK_c : IsCompact K_c := (isCompact_closedBall p₀ (r₀ / 2)).prod isCompact_univ
    let G_u : ((ℝ × ℝ) × Set.Icc a b) → ((ℝ × ℝ) →L[ℝ] ℝ) := fun pt ↦ DΨ_map pt.1 pt.2
    have hGu_cont : ContinuousOn G_u K_c := by
      have hΦ_eval : ContinuousOn (fun pt : (ℝ × ℝ) × Set.Icc a b ↦ Φ pt.1 pt.2) K_c := by
        rw [Metric.continuousOn_iff]
        intro pt₀ hpt₀ η hη
        obtain ⟨δ₁, hδ₁, hd₁⟩ := Metric.continuousOn_iff.mp (hΦ_cont.mono hclosed_U)
          pt₀.1 hpt₀.1 (η / 2) (half_pos hη)
        obtain ⟨δ₂, hδ₂, hd₂⟩ := Metric.continuous_iff.mp (Φ pt₀.1).continuous
          pt₀.2 (η / 2) (half_pos hη)
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun pt hpt hdist ↦ ?_⟩
        have hdist' : max (dist pt.1 pt₀.1) (dist pt.2 pt₀.2) < min δ₁ δ₂ := by
          simpa only [Prod.dist_eq] using hdist
        have hdist1 : dist pt.1 pt₀.1 < δ₁ :=
          (le_max_left _ _).trans_lt (hdist'.trans_le (min_le_left _ _))
        have hdist2 : dist pt.2 pt₀.2 < δ₂ :=
          (le_max_right _ _).trans_lt (hdist'.trans_le (min_le_right _ _))
        have hA : dist (Φ pt.1 pt.2) (Φ pt₀.1 pt.2) < η / 2 :=
          (ContinuousMap.dist_apply_le_dist pt.2).trans_lt (hd₁ pt.1 hpt.1 hdist1)
        have hB : dist (Φ pt₀.1 pt.2) (Φ pt₀.1 pt₀.2) < η / 2 := hd₂ pt.2 hdist2
        exact (dist_triangle _ (Φ pt₀.1 pt.2) _).trans_lt
          ((add_lt_add hA hB).trans_eq (add_halves η))
      have harg : ContinuousOn
          (fun pt : (ℝ × ℝ) × Set.Icc a b ↦ (pt.1, (xFlow (pt.2 : ℝ), Φ pt.1 pt.2))) K_c :=
        continuousOn_fst.prodMk
          ((hx_cont.comp continuous_subtype_val).continuousOn.comp continuousOn_snd
            (fun _ _ ↦ mem_univ _) |>.prodMk hΦ_eval)
      have hp1 := hdg_p_cont.continuousOn.comp harg (fun _ _ ↦ mem_univ _)
      have hy1 := hdg_y_cont.continuousOn.comp harg (fun _ _ ↦ mem_univ _)
      have hev_u : ContinuousOn
          (fun pt : (ℝ × ℝ) × Set.Icc a b ↦
            (ContinuousMap.evalCLM ℝ pt.2 : C(Set.Icc a b, ℝ) →L[ℝ] ℝ).comp (fderiv ℝ Φ pt.1))
          K_c := by
        have hd₁_10 : ContinuousOn (fun p ↦ fderiv ℝ Φ p (1, 0))
            (Metric.closedBall p₀ (r₀ / 2)) :=
          (hdΦ_cont.mono hclosed_U).clm_apply continuousOn_const
        have hd₁_01 : ContinuousOn (fun p ↦ fderiv ℝ Φ p (0, 1))
            (Metric.closedBall p₀ (r₀ / 2)) :=
          (hdΦ_cont.mono hclosed_U).clm_apply continuousOn_const
        rw [Metric.continuousOn_iff]
        intro pt₀ hpt₀ η hη
        obtain ⟨δ₁, hδ₁, hd₁⟩ := Metric.continuousOn_iff.mp hd₁_10 pt₀.1 hpt₀.1 (η / 8)
          (by positivity)
        obtain ⟨δ₂, hδ₂, hd₂⟩ := Metric.continuousOn_iff.mp hd₁_01 pt₀.1 hpt₀.1 (η / 8)
          (by positivity)
        obtain ⟨δ₃, hδ₃, hd₃⟩ := Metric.continuous_iff.mp (fderiv ℝ Φ pt₀.1 (1, 0)).continuous
          pt₀.2 (η / 8) (by positivity)
        obtain ⟨δ₄, hδ₄, hd₄⟩ := Metric.continuous_iff.mp (fderiv ℝ Φ pt₀.1 (0, 1)).continuous
          pt₀.2 (η / 8) (by positivity)
        refine ⟨min δ₁ (min δ₂ (min δ₃ δ₄)), lt_min hδ₁ (lt_min hδ₂ (lt_min hδ₃ hδ₄)),
          fun pt hpt hdist ↦ ?_⟩
        have hdist' : max (dist pt.1 pt₀.1) (dist pt.2 pt₀.2) < min δ₁ (min δ₂ (min δ₃ δ₄)) := by
          simpa only [Prod.dist_eq] using hdist
        have hdist1 : dist pt.1 pt₀.1 < δ₁ :=
          (le_max_left _ _).trans_lt (hdist'.trans_le (min_le_left _ _))
        have hdist2 : dist pt.1 pt₀.1 < δ₂ :=
          (le_max_left _ _).trans_lt
            (hdist'.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
        have hdist3 : dist pt.2 pt₀.2 < δ₃ :=
          (le_max_right _ _).trans_lt
            (hdist'.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
              (min_le_left _ _))))
        have hdist4 : dist pt.2 pt₀.2 < δ₄ :=
          (le_max_right _ _).trans_lt
            (hdist'.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
              (min_le_right _ _))))
        have h1A : |(fderiv ℝ Φ pt.1 (1, 0)) pt.2 - (fderiv ℝ Φ pt₀.1 (1, 0)) pt.2| ≤ η / 8 := by
          simpa only [Real.dist_eq] using
            ((ContinuousMap.dist_apply_le_dist pt.2).trans_lt (hd₁ pt.1 hpt.1 hdist1)).le
        have h2A : |(fderiv ℝ Φ pt.1 (0, 1)) pt.2 - (fderiv ℝ Φ pt₀.1 (0, 1)) pt.2| ≤ η / 8 := by
          simpa only [Real.dist_eq] using
            ((ContinuousMap.dist_apply_le_dist pt.2).trans_lt (hd₂ pt.1 hpt.1 hdist2)).le
        have h1B : |(fderiv ℝ Φ pt₀.1 (1, 0)) pt.2 - (fderiv ℝ Φ pt₀.1 (1, 0)) pt₀.2| ≤ η / 8 := by
          have := hd₃ pt.2 hdist3
          rw [Real.dist_eq] at this
          exact this.le
        have h2B : |(fderiv ℝ Φ pt₀.1 (0, 1)) pt.2 - (fderiv ℝ Φ pt₀.1 (0, 1)) pt₀.2| ≤ η / 8 := by
          have := hd₄ pt.2 hdist4
          rw [Real.dist_eq] at this
          exact this.le
        have h1_tot :
            |(fderiv ℝ Φ pt.1 (1, 0)) pt.2 - (fderiv ℝ Φ pt₀.1 (1, 0)) pt₀.2| ≤ η / 4 := by
          calc
            |(fderiv ℝ Φ pt.1 (1, 0)) pt.2 - (fderiv ℝ Φ pt₀.1 (1, 0)) pt₀.2|
                ≤ |(fderiv ℝ Φ pt.1 (1, 0)) pt.2 - (fderiv ℝ Φ pt₀.1 (1, 0)) pt.2| +
                  |(fderiv ℝ Φ pt₀.1 (1, 0)) pt.2 - (fderiv ℝ Φ pt₀.1 (1, 0)) pt₀.2| :=
                    abs_sub_le _ _ _
            _ ≤ η / 8 + η / 8 := add_le_add h1A h1B
            _ = η / 4 := by ring
        have h2_tot :
            |(fderiv ℝ Φ pt.1 (0, 1)) pt.2 - (fderiv ℝ Φ pt₀.1 (0, 1)) pt₀.2| ≤ η / 4 := by
          calc
            |(fderiv ℝ Φ pt.1 (0, 1)) pt.2 - (fderiv ℝ Φ pt₀.1 (0, 1)) pt₀.2|
                ≤ |(fderiv ℝ Φ pt.1 (0, 1)) pt.2 - (fderiv ℝ Φ pt₀.1 (0, 1)) pt.2| +
                  |(fderiv ℝ Φ pt₀.1 (0, 1)) pt.2 - (fderiv ℝ Φ pt₀.1 (0, 1)) pt₀.2| :=
                    abs_sub_le _ _ _
            _ ≤ η / 8 + η / 8 := add_le_add h2A h2B
            _ = η / 4 := by ring
        rw [dist_eq_norm]
        refine lt_of_le_of_lt
          (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun dq ↦ ?_) (half_lt_self hη)
        have hdq_eq : dq = dq.1 • ((1 : ℝ), (0 : ℝ)) + dq.2 • ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp
        have hmap1 : fderiv ℝ Φ pt.1 dq =
            dq.1 • fderiv ℝ Φ pt.1 (1, 0) + dq.2 • fderiv ℝ Φ pt.1 (0, 1) := by
          conv_lhs => rw [hdq_eq]
          rw [map_add, map_smul, map_smul]
        have hmap0 : fderiv ℝ Φ pt₀.1 dq =
            dq.1 • fderiv ℝ Φ pt₀.1 (1, 0) + dq.2 • fderiv ℝ Φ pt₀.1 (0, 1) := by
          conv_lhs => rw [hdq_eq]
          rw [map_add, map_smul, map_smul]
        have hval : (((ContinuousMap.evalCLM ℝ pt.2).comp (fderiv ℝ Φ pt.1) -
            (ContinuousMap.evalCLM ℝ pt₀.2).comp (fderiv ℝ Φ pt₀.1)) dq) =
            dq.1 * ((fderiv ℝ Φ pt.1 (1, 0)) pt.2 - (fderiv ℝ Φ pt₀.1 (1, 0)) pt₀.2) +
            dq.2 * ((fderiv ℝ Φ pt.1 (0, 1)) pt.2 - (fderiv ℝ Φ pt₀.1 (0, 1)) pt₀.2) := by
          simp only [sub_apply, ContinuousLinearMap.comp_apply,
            ContinuousMap.evalCLM_apply, hmap1, hmap0, ContinuousMap.add_apply,
            ContinuousMap.smul_apply, smul_eq_mul]
          ring
        have hbd1 : |dq.1| ≤ ‖dq‖ := by
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
          exact le_max_left _ _
        have hbd2 : |dq.2| ≤ ‖dq‖ := by
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
          exact le_max_right _ _
        rw [Real.norm_eq_abs, hval]
        calc
          |dq.1 * ((fderiv ℝ Φ pt.1 (1, 0)) pt.2 - (fderiv ℝ Φ pt₀.1 (1, 0)) pt₀.2) +
              dq.2 * ((fderiv ℝ Φ pt.1 (0, 1)) pt.2 - (fderiv ℝ Φ pt₀.1 (0, 1)) pt₀.2)|
              ≤ |dq.1 * ((fderiv ℝ Φ pt.1 (1, 0)) pt.2 -
                    (fderiv ℝ Φ pt₀.1 (1, 0)) pt₀.2)| +
                  |dq.2 * ((fderiv ℝ Φ pt.1 (0, 1)) pt.2 -
                    (fderiv ℝ Φ pt₀.1 (0, 1)) pt₀.2)| := abs_add_le _ _
          _ = |dq.1| * |(fderiv ℝ Φ pt.1 (1, 0)) pt.2 - (fderiv ℝ Φ pt₀.1 (1, 0)) pt₀.2| +
                |dq.2| * |(fderiv ℝ Φ pt.1 (0, 1)) pt.2 - (fderiv ℝ Φ pt₀.1 (0, 1)) pt₀.2| := by
                  rw [abs_mul, abs_mul]
          _ ≤ ‖dq‖ * (η / 4) + ‖dq‖ * (η / 4) :=
            add_le_add (mul_le_mul hbd1 h1_tot (abs_nonneg _) (norm_nonneg _))
              (mul_le_mul hbd2 h2_tot (abs_nonneg _) (norm_nonneg _))
          _ = (η / 2) * ‖dq‖ := by ring
      exact hp1.add (hy1.smul hev_u)
    obtain ⟨δ, hδ, hdu⟩ := Metric.uniformContinuousOn_iff.mp
      (hK_c.uniformContinuousOn_of_continuous hGu_cont) (ε / 2) (half_pos hε)
    refine ⟨min δ (r₀ / 2), lt_min hδ (half_pos hr₀), fun {p} hp ↦ ?_⟩
    refine (ContinuousMap.dist_lt_iff hε).2 fun t ↦ ?_
    have hmem1 : (p, t) ∈ K_c :=
      ⟨Metric.mem_closedBall.mpr (hp.trans_le (min_le_right _ _)).le, mem_univ _⟩
    have hmem0 : (p₀, t) ∈ K_c := ⟨Metric.mem_closedBall_self (half_pos hr₀).le, mem_univ _⟩
    have hdist' : dist (p, t) (p₀, t) < δ := by
      rw [Prod.dist_eq, dist_self]
      exact max_lt (hp.trans_le (min_le_left _ _)) hδ
    exact (hdu _ hmem1 _ hmem0 hdist').trans (half_lt_self hε)
  have hΨ_pt_deriv : ∀ᶠ p in 𝓝 p₀, ∀ t : Set.Icc a b,
      HasFDerivAt (fun p' ↦ Ψ p' t) (DΨ_map p t) p := by
    refine Filter.eventually_of_mem (hU.mem_nhds hp₀) fun p hp t ↦ ?_
    have h2 : HasFDerivAt (fun p' ↦ Φ p' t)
        ((ContinuousMap.evalCLM ℝ t).comp (fderiv ℝ Φ p)) p := by
      simpa only [Function.comp_def, ContinuousMap.evalCLM_apply] using
        (ContinuousMap.evalCLM ℝ t).hasFDerivAt.comp p (hΦ_hasFDeriv p hp)
    have hmap : HasFDerivAt (fun p' ↦ (p', (xFlow (t : ℝ), Φ p' t)))
        ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod
          ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod ((ContinuousMap.evalCLM ℝ t).comp (fderiv ℝ Φ p)))) p :=
      (hasFDerivAt_id p).prodMk ((hasFDerivAt_const (xFlow (t : ℝ)) p).prodMk h2)
    have hg1 : HasFDerivAt G_all (DF (p, (xFlow (t : ℝ), Φ p t)))
        (p, (xFlow (t : ℝ), Φ p t)) :=
      (hg_smooth.differentiable (by decide) _).hasFDerivAt
    have hcomp := hg1.comp p hmap
    refine hcomp.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun dq ↦ ?_
    have hdecomp : (dq, ((0 : ℝ), (fderiv ℝ Φ p dq) t)) =
        (dq, (0, 0)) + ((fderiv ℝ Φ p dq) t) • ((0, 0), ((0 : ℝ), (1 : ℝ))) := by
      ext <;> simp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply, ContinuousMap.evalCLM_apply,
      DΨ_map, ContinuousMap.coe_mk, add_apply, smul_apply, smul_eq_mul, dg_p, dg_y,
      ContinuousLinearMap.inl_apply]
    rw [hdecomp, map_add, map_smul, smul_eq_mul]
    change (DF (p, (xFlow (t : ℝ), Φ p t))) (dq, ((0 : ℝ), (0 : ℝ))) +
        ((fderiv ℝ Φ p dq) t) * (DF (p, (xFlow (t : ℝ), Φ p t))) ((0, 0), ((0 : ℝ), (1 : ℝ))) =
      (DF (p, (xFlow (t : ℝ), Φ p t))) (dq, ((0 : ℝ), (0 : ℝ))) +
        (DF (p, (xFlow (t : ℝ), Φ p t))) ((0, 0), ((0 : ℝ), (1 : ℝ))) * ((fderiv ℝ Φ p dq) t)
    ring
  have hΨ_deriv := ContinuousMap.hasFDerivAt_of_apply hΨ_pt_deriv hDΨ_contAt
  have hΦ_int : ∀ p ∈ U,
      Φ p = ContinuousLinearMap.const ℝ (Set.Icc a b) (y p a) +
        ContinuousMap.intervalIntegralOperator a b hab.le (Ψ p) := by
    intro p hp
    ext t
    have hpc : ContinuousOn (fun s ↦ y p s) (Set.Icc a b) := by
      refine ((Φ p).continuous.comp
        (continuous_projIcc (a := a) (b := b) (h := hab.le))).continuousOn.congr ?_
      intro s hs
      dsimp only [Function.comp_apply]
      rw [Set.projIcc_of_mem hab.le hs, hy_eq p hp ⟨s, hs⟩]
    have hsub : y p (t : ℝ) - y p a = ∫ s in a..(t : ℝ), g p (xFlow s) (y p s) := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.2.1
        (hpc.mono (Icc_subset_Icc_right t.2.2))
        (fun s hs ↦ hy_deriv p hp s ⟨hs.1, hs.2.trans_le t.2.2⟩) ?_).symm
      have hc : ContinuousOn (fun s ↦ g p (xFlow s) (y p s)) (Set.Icc a b) :=
        hg_smooth.continuous.comp_continuousOn
          (continuousOn_const.prodMk (hx_cont.continuousOn.prodMk hpc))
      exact (hc.mono (Icc_subset_Icc_right t.2.2)).intervalIntegrable_of_Icc t.2.1
    have hcongr : ∫ s in a..(t : ℝ), Ψ p (Set.projIcc a b hab.le s) =
        ∫ s in a..(t : ℝ), g p (xFlow s) (y p s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs_mem : s ∈ Set.Icc a b := uIcc_subset_Icc ⟨le_rfl, hab.le⟩ t.2 hs
      dsimp only [Ψ, ContinuousMap.coe_mk]
      rw [Set.projIcc_of_mem hab.le hs_mem, hy_eq p hp ⟨s, hs_mem⟩]
    simp only [ContinuousMap.add_apply, ContinuousLinearMap.const_apply_apply,
      ContinuousMap.intervalIntegralOperator_apply, hcongr, ← hsub, hy_eq p hp t]
    ring
  have hy_a_deriv : HasFDerivAt (fun p ↦ y p a)
      ((ContinuousMap.evalCLM ℝ ⟨a, le_rfl, hab.le⟩).comp (fderiv ℝ Φ p₀)) p₀ :=
    hy_eval_deriv p₀ hp₀ ⟨a, le_rfl, hab.le⟩
  have hRHS_deriv :=
    ((ContinuousLinearMap.const ℝ (Set.Icc a b)).hasFDerivAt.comp p₀ hy_a_deriv).add
      ((ContinuousMap.intervalIntegralOperator a b hab.le).hasFDerivAt.comp p₀ hΨ_deriv)
  have hΦ_eq_at : Φ =ᶠ[𝓝 p₀] fun p ↦ ContinuousLinearMap.const ℝ (Set.Icc a b) (y p a) +
      ContinuousMap.intervalIntegralOperator a b hab.le (Ψ p) :=
    Filter.eventually_of_mem (hU.mem_nhds hp₀) hΦ_int
  have hDf_eq := (hΦ_hasFDeriv p₀ hp₀).unique (hRHS_deriv.congr_of_eventuallyEq hΦ_eq_at)
  have hu_int : ∀ τ ∈ Set.Icc a b,
      fderiv ℝ (fun p ↦ y p τ) p₀ dp = fderiv ℝ (fun p ↦ y p a) p₀ dp +
        ∫ s in a..τ,
          (deriv (g p₀ (xFlow s)) (y p₀ s) * fderiv ℝ (fun p ↦ y p s) p₀ dp +
            fderiv ℝ (fun p ↦ g p (xFlow s) (y p₀ s)) p₀ dp) := by
    intro τ hτ
    have hpt := congrArg (fun L : (ℝ × ℝ) →L[ℝ] C(Set.Icc a b, ℝ) ↦ L dp ⟨τ, hτ⟩) hDf_eq
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousMap.add_apply,
      ContinuousLinearMap.const_apply_apply, ContinuousMap.intervalIntegralOperator_apply,
      ContinuousMap.applyContinuousLinearMap_apply, ContinuousMap.evalCLM_apply] at hpt
    rw [← hu_eq ⟨τ, hτ⟩] at hpt
    rw [hpt]
    congr 1
    · exact (hu_eq ⟨a, le_rfl, hab.le⟩).symm
    · refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs_mem : s ∈ Set.Icc a b := uIcc_subset_Icc ⟨le_rfl, hab.le⟩ hτ hs
      rw [Set.projIcc_of_mem hab.le hs_mem]
      dsimp only [DΨ_map, ContinuousMap.coe_mk]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousMap.evalCLM_apply, smul_eq_mul]
      rw [hdg_y_eq, ← hu_eq ⟨s, hs_mem⟩, (hdg_p_eq p₀ (xFlow s) (y p₀ s)).fderiv,
        hy_eq p₀ hp₀ ⟨s, hs_mem⟩]
      ring
  refine ⟨hu_cont, fun τ hτ ↦ ?_⟩
  let P_fun : ℝ → ℝ := fun s ↦ deriv (g p₀ (xFlow s)) (y p₀ s)
  let Q_fun : ℝ → ℝ := fun s ↦ fderiv ℝ (fun p ↦ g p (xFlow s) (y p₀ s)) p₀ dp
  let F_int : ℝ → ℝ := fun s ↦ P_fun s * fderiv ℝ (fun p ↦ y p s) p₀ dp + Q_fun s
  have hy0_cont_icc : ContinuousOn (y p₀) (Set.Icc a b) := by
    refine ((Φ p₀).continuous.comp
      (continuous_projIcc (a := a) (b := b) (h := hab.le))).continuousOn.congr ?_
    intro s hs
    dsimp only [Function.comp_apply]
    rw [Set.projIcc_of_mem hab.le hs, hy_eq p₀ hp₀ ⟨s, hs⟩]
  have hP_cont : ContinuousOn P_fun (Set.Icc a b) := by
    have heq : P_fun = fun s ↦ dg_y p₀ (xFlow s) (y p₀ s) := funext fun s ↦ (hdg_y_eq _ _ _).symm
    rw [heq]
    exact hdg_y_cont.comp_continuousOn
      (continuousOn_const.prodMk (hx_cont.continuousOn.prodMk hy0_cont_icc))
  have hQ_cont : ContinuousOn Q_fun (Set.Icc a b) := by
    have heq : Q_fun = fun s ↦ dg_p p₀ (xFlow s) (y p₀ s) dp :=
      funext fun s ↦ congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L dp)
        (hdg_p_eq p₀ (xFlow s) (y p₀ s)).fderiv
    rw [heq]
    exact (hdg_p_cont.comp_continuousOn
      (continuousOn_const.prodMk (hx_cont.continuousOn.prodMk hy0_cont_icc))).clm_apply
      continuousOn_const
  have hF_cont : ContinuousOn F_int (Set.Icc a b) := (hP_cont.mul hu_cont).add hQ_cont
  have hprim : HasDerivAt
      (fun t ↦ fderiv ℝ (fun p ↦ y p a) p₀ dp + ∫ s in a..t, F_int (Set.projIcc a b hab.le s))
      (F_int τ) τ := by
    have hc_proj : Continuous (fun s ↦ F_int (Set.projIcc a b hab.le s)) :=
      hF_cont.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hab.le)))
        fun s ↦ (Set.projIcc a b hab.le s).2
    have hd := (hc_proj.integral_hasStrictDerivAt a τ).hasDerivAt.const_add
      (fderiv ℝ (fun p ↦ y p a) p₀ dp)
    simpa only [Set.projIcc_of_mem hab.le (Ioo_subset_Icc_self hτ)] using hd
  refine hprim.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Icc_mem_nhds hτ.1 hτ.2) fun t ht ↦ ?_)
  dsimp only
  rw [hu_int t ht]
  congr 1
  exact intervalIntegral.integral_congr fun s hs ↦ by
    rw [Set.projIcc_of_mem hab.le (uIcc_subset_Icc ⟨le_rfl, hab.le⟩ ht hs)]

/-! ### 3. Extension of Tail `C¹` Regularity Across `[T₁ - 1, 1]` -/

private lemma c1_path_on_Icc_via_nonautFlow
    {W : Set (ℝ × ℝ)} (hW : IsOpen W) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ W)
    {g : (ℝ × ℝ) → ℝ → ℝ → ℝ}
    (hg_smooth : ContDiff ℝ 2 (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ g q.1 q.2.1 q.2.2))
    {xFlow : ℝ → ℝ} (hx_cont : Continuous xFlow)
    {y : (ℝ × ℝ) → ℝ → ℝ}
    (hy_deriv : ∀ p ∈ W, ∀ τ : ℝ, HasDerivAt (y p) (g p (xFlow τ) (y p τ)) τ)
    {T₁ : ℝ} (hT₁ : T₁ < 0)
    (hy_T1_cd : ContDiffOn ℝ 1 (fun p ↦ y p T₁) W) :
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧ p₀ ∈ V ∧ V ⊆ W ∧
      ∃ Φ : (ℝ × ℝ) → C(Set.Icc (T₁ - 1) 1, ℝ),
        ContDiffOn ℝ 1 Φ V ∧
        ∀ p ∈ V, ∀ t : Set.Icc (T₁ - 1) 1, y p (t : ℝ) = Φ p t := by
  have hy0_cont : Continuous (y p₀) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hy_deriv p₀ hp₀ τ).continuousAt
  have hT1_lt : T₁ - 1 < 1 := by linarith
  have hT1_mem : T₁ ∈ Set.Icc (T₁ - 1) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨τ_max, _, hτ_max⟩ := isCompact_Icc.exists_isMaxOn
    (⟨T₁, hT1_mem⟩ : (Set.Icc (T₁ - 1) 1).Nonempty) hy0_cont.abs.continuousOn
  set R_y : ℝ := |y p₀ τ_max| + 2
  have hR_y : 0 < R_y := by dsimp [R_y]; positivity
  have hy0_bd : ∀ τ ∈ Set.Icc (T₁ - 1) 1, |y p₀ τ| ≤ R_y - 2 := fun τ hτ ↦ by
    have hmax := hτ_max hτ
    change |y p₀ τ| ≤ |y p₀ τ_max| at hmax
    linarith [hmax]
  obtain ⟨r_w, hr_w, hball_W⟩ := Metric.isOpen_iff.mp hW p₀ hp₀
  set r₁ : ℝ := r_w / 4
  have hr₁ : 0 < r₁ := by positivity
  have hball_r1_W : Metric.closedBall p₀ (2 * r₁) ⊆ W := fun p hp ↦
    hball_W ((Metric.mem_closedBall.mp hp).trans_lt (by dsimp [r₁]; linarith))
  let χ := boxCutoff p₀ r₁ R_y
  have hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ := contDiff_boxCutoff p₀ r₁ R_y
  have hχ_smooth1 : ContDiff ℝ 1 χ :=
    hχ_smooth.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  let F_cut : ℝ → ((ℝ × ℝ) × ℝ) → ((ℝ × ℝ) × ℝ) := fun τ q ↦
    ((0 : ℝ × ℝ), χ q * g q.1 (xFlow τ) q.2)
  let G_all : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q ↦ g q.1 q.2.1 q.2.2
  have hF_smooth : ∀ τ ∈ Set.Icc (T₁ - 1) 1, ContDiff ℝ 1 (F_cut τ) := by
    intro τ _
    have hg_τ : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ g q.1 (xFlow τ) q.2) :=
      (hg_smooth.of_le (by decide)).comp
        (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
    exact contDiff_const.prodMk (hχ_smooth1.mul hg_τ)
  have hF_cont : ContinuousOn (Function.uncurry F_cut) (Set.Icc (T₁ - 1) 1 ×ˢ Set.univ) := by
    refine Continuous.continuousOn ?_
    refine continuous_const.prodMk ?_
    have h1 : Continuous (fun p : ℝ × ((ℝ × ℝ) × ℝ) ↦ χ p.2) :=
      hχ_smooth.continuous.comp continuous_snd
    have h2 : Continuous (fun p : ℝ × ((ℝ × ℝ) × ℝ) ↦ G_all (p.2.1, (xFlow p.1, p.2.2))) :=
      hg_smooth.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
        ((hx_cont.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))
    exact h1.mul h2
  have hDF_all_cont : Continuous (fderiv ℝ G_all) := hg_smooth.continuous_fderiv (by decide)
  have hDχ_cont : Continuous (fderiv ℝ χ) := hχ_smooth1.continuous_fderiv (by decide)
  have hF_fderiv_formula : ∀ τ : ℝ, ∀ q : (ℝ × ℝ) × ℝ,
      fderiv ℝ (F_cut τ) q =
        (ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).comp
          (χ q • ((fderiv ℝ G_all (q.1, (xFlow τ, q.2))).comp
            ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).prod
              ((0 : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)))) +
          (g q.1 (xFlow τ) q.2) • fderiv ℝ χ q) := by
    intro τ q
    have hχ_d : HasFDerivAt χ (fderiv ℝ χ q) q :=
      (hχ_smooth1.differentiable (by decide) q).hasFDerivAt
    have hg_d1 : HasFDerivAt G_all (fderiv ℝ G_all (q.1, (xFlow τ, q.2)))
        (q.1, (xFlow τ, q.2)) :=
      (hg_smooth.differentiable (by decide) _).hasFDerivAt
    have hg_d2 : HasFDerivAt (fun q' : (ℝ × ℝ) × ℝ ↦ (q'.1, (xFlow τ, q'.2)))
        ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).prod
          ((0 : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ))) q :=
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt.prodMk
        ((hasFDerivAt_const (xFlow τ) q).prodMk
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt)
    have hg_d := hg_d1.comp q hg_d2
    have hprod := hχ_d.mul hg_d
    exact ((hasFDerivAt_const (0 : ℝ × ℝ) q).prodMk hprod).congr_fderiv (by
      refine ContinuousLinearMap.ext fun dq ↦ ?_
      dsimp only [Function.comp_def, G_all]
      ext <;> simp [ContinuousLinearMap.inr_apply]) |>.fderiv
  have hF_fderiv_cont : Continuous (fun p : ℝ × ((ℝ × ℝ) × ℝ) ↦ fderiv ℝ (F_cut p.1) p.2) := by
    have heq : (fun p : ℝ × ((ℝ × ℝ) × ℝ) ↦ fderiv ℝ (F_cut p.1) p.2) =
        fun p ↦ (ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).comp
          (χ p.2 • ((fderiv ℝ G_all (p.2.1, (xFlow p.1, p.2.2))).comp
            ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).prod
              ((0 : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)))) +
          (g p.2.1 (xFlow p.1) p.2.2) • fderiv ℝ χ p.2) :=
      funext fun p ↦ hF_fderiv_formula p.1 p.2
    rw [heq]
    let comp_inr : (((ℝ × ℝ) × ℝ) →L[ℝ] ℝ) →L[ℝ] (((ℝ × ℝ) × ℝ) →L[ℝ] (ℝ × ℝ) × ℝ) :=
      ContinuousLinearMap.compL ℝ ((ℝ × ℝ) × ℝ) ℝ ((ℝ × ℝ) × ℝ)
        (ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ)
    refine comp_inr.continuous.comp ?_
    have h1 : Continuous (fun p : ℝ × ((ℝ × ℝ) × ℝ) ↦ χ p.2) :=
      hχ_smooth.continuous.comp continuous_snd
    have h2 : Continuous (fun p : ℝ × ((ℝ × ℝ) × ℝ) ↦
        (fderiv ℝ G_all (p.2.1, (xFlow p.1, p.2.2))).comp
          ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).prod
            ((0 : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)))) :=
      ((ContinuousLinearMap.compL ℝ ((ℝ × ℝ) × ℝ) ((ℝ × ℝ) × ℝ × ℝ) ℝ).flip _).continuous.comp
        (hDF_all_cont.comp ((continuous_fst.comp continuous_snd).prodMk
          ((hx_cont.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))))
    have h3 : Continuous (fun p : ℝ × ((ℝ × ℝ) × ℝ) ↦ g p.2.1 (xFlow p.1) p.2.2) :=
      hg_smooth.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
        ((hx_cont.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))
    have h4 : Continuous (fun p : ℝ × ((ℝ × ℝ) × ℝ) ↦ fderiv ℝ χ p.2) :=
      hDχ_cont.comp continuous_snd
    exact (h1.smul h2).add (h3.smul h4)
  have hF_iter : ∀ k : ℕ, (k : ℕ∞) ≤ (0 : ℕ∞) + 1 →
      ContinuousOn (fun p : ℝ × ((ℝ × ℝ) × ℝ) ↦ iteratedFDeriv ℝ k (F_cut p.1) p.2)
        (Set.Icc (T₁ - 1) 1 ×ˢ Set.univ) := by
    intro k hk
    have hk1 : k ≤ 1 := by exact_mod_cast hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl
    · have heq : (fun p : ℝ × ((ℝ × ℝ) × ℝ) ↦ iteratedFDeriv ℝ 0 (F_cut p.1) p.2) =
          fun p ↦ (continuousMultilinearCurryFin0 ℝ ((ℝ × ℝ) × ℝ) ((ℝ × ℝ) × ℝ)).symm
            (F_cut p.1 p.2) := by
        funext p
        refine ContinuousMultilinearMap.ext fun m ↦ ?_
        rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
      rw [heq]
      exact (continuousMultilinearCurryFin0 ℝ ((ℝ × ℝ) × ℝ)
        ((ℝ × ℝ) × ℝ)).symm.continuous.comp_continuousOn hF_cont
    · have heq : (fun p : ℝ × ((ℝ × ℝ) × ℝ) ↦ iteratedFDeriv ℝ 1 (F_cut p.1) p.2) =
          fun p ↦ (continuousMultilinearCurryFin1 ℝ ((ℝ × ℝ) × ℝ) ((ℝ × ℝ) × ℝ)).symm
            (fderiv ℝ (F_cut p.1) p.2) := by
        funext p
        refine ContinuousMultilinearMap.ext fun m ↦ ?_
        rw [iteratedFDeriv_one_apply]
        simp
      rw [heq]
      exact ((continuousMultilinearCurryFin1 ℝ ((ℝ × ℝ) × ℝ) ((ℝ × ℝ) × ℝ)).symm.continuous.comp
        hF_fderiv_cont).continuousOn
  let K_box : Set ((ℝ × ℝ) × ℝ) := Metric.closedBall p₀ (2 * r₁) ×ˢ Set.Icc (-2 * R_y) (2 * R_y)
  have hK_prod : IsCompact (Set.Icc (T₁ - 1) 1 ×ˢ K_box) :=
    isCompact_Icc.prod ((isCompact_closedBall p₀ (2 * r₁)).prod isCompact_Icc)
  have hK_ne : (Set.Icc (T₁ - 1) 1 ×ˢ K_box).Nonempty :=
    ⟨(T₁, (p₀, 0)), hT1_mem, Metric.mem_closedBall_self (by positivity),
      ⟨by linarith, by linarith⟩⟩
  obtain ⟨pq_max, _, hpq_max⟩ := hK_prod.exists_isMaxOn hK_ne hF_fderiv_cont.norm.continuousOn
  set K_cut : ℝ := ‖fderiv ℝ (F_cut pq_max.1) pq_max.2‖
  have hF_deriv_le : ∀ τ ∈ Set.Icc (T₁ - 1) 1, ∀ q : (ℝ × ℝ) × ℝ,
      ‖fderiv ℝ (F_cut τ) q‖ ≤ K_cut := by
    intro τ hτ q
    by_cases hq : q ∈ K_box
    · exact hpq_max (a := (τ, q)) ⟨hτ, hq⟩
    · have hzero : F_cut τ =ᶠ[𝓝 q] fun _ ↦ ((0 : ℝ × ℝ), (0 : ℝ)) := by
        refine (boxCutoff_eventually_zero_outside hr₁ hR_y hq).mono fun w hw ↦ ?_
        have hw' : χ w = 0 := hw
        dsimp only [F_cut]
        rw [hw', zero_mul]
      have hd0 : fderiv ℝ (F_cut τ) q = 0 := by
        rw [Filter.EventuallyEq.fderiv_eq hzero]
        exact fderiv_const_apply _
      rw [hd0, norm_zero]
      exact norm_nonneg _
  have hF_lip : ∀ τ ∈ Set.Icc (T₁ - 1) 1, ∀ q₁ q₂ : (ℝ × ℝ) × ℝ,
      ‖F_cut τ q₁ - F_cut τ q₂‖ ≤ K_cut * ‖q₁ - q₂‖ := fun τ hτ q₁ q₂ ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hF_smooth τ hτ).differentiable (by decide) z)
      (fun z _ ↦ hF_deriv_le τ hτ z) (mem_univ q₂) (mem_univ q₁)
  have hflow_path := ODE.contDiff_nonautFlow_path (n := (0 : ℕ∞)) hT1_mem hF_cont
    (fun τ hτ ↦ by simpa using hF_smooth τ hτ) hF_iter hF_lip
  have hflow_path1 : ContDiff ℝ 1 (fun x : (ℝ × ℝ) × ℝ ↦
      (⟨fun t : Set.Icc (T₁ - 1) 1 ↦ ODE.nonautFlow F_cut (T₁ - 1) 1 T₁ x t,
        (ODE.continuousOn_nonautFlow hT1_mem hF_cont hF_lip x).comp_continuous
          continuous_subtype_val fun t ↦ t.2⟩ : C(Set.Icc (T₁ - 1) 1, (ℝ × ℝ) × ℝ))) :=
    hflow_path.of_le (by norm_num)
  let initMap : (ℝ × ℝ) → (ℝ × ℝ) × ℝ := fun p ↦ (p, y p T₁)
  have hinit_cd : ContDiffOn ℝ 1 initMap W := contDiffOn_id.prodMk hy_T1_cd
  let evalSndCLM : C(Set.Icc (T₁ - 1) 1, (ℝ × ℝ) × ℝ) →L[ℝ] C(Set.Icc (T₁ - 1) 1, ℝ) :=
    { toFun := fun f ↦ ContinuousMap.snd.comp f
      map_add' := fun f g ↦ by ext t; simp
      map_smul' := fun c f ↦ by ext t; simp
      cont := ContinuousMap.continuous_postcomp _ }
  let Φ : (ℝ × ℝ) → C(Set.Icc (T₁ - 1) 1, ℝ) := fun p ↦
    evalSndCLM ⟨fun t : Set.Icc (T₁ - 1) 1 ↦
      ODE.nonautFlow F_cut (T₁ - 1) 1 T₁ (initMap p) t,
      (ODE.continuousOn_nonautFlow hT1_mem hF_cont hF_lip (initMap p)).comp_continuous
        continuous_subtype_val fun t ↦ t.2⟩
  have hΦ_cd : ContDiffOn ℝ 1 Φ W :=
    ((evalSndCLM.contDiff (n := 1)).comp hflow_path1).comp_contDiffOn hinit_cd
  have hΦ_contAt : ContinuousAt Φ p₀ :=
    (hΦ_cd.continuousOn).continuousAt (hW.mem_nhds hp₀)
  have hy0_eq_cut : ∀ t : Set.Icc (T₁ - 1) 1, y p₀ (t : ℝ) = Φ p₀ t := by
    intro t
    have hsol := ODE.eq_nonautFlow_of_hasDerivAt hT1_mem hF_cont hF_lip
      (γ := fun τ ↦ (p₀, y p₀ τ))
      ((continuous_const.prodMk hy0_cont).continuousOn)
      rfl
      (fun τ hτ ↦ by
        have hχ1 : χ (p₀, y p₀ τ) = 1 :=
          boxCutoff_eq_one hr₁ hR_y (Metric.mem_closedBall_self hr₁.le)
            ((hy0_bd τ (Ioo_subset_Icc_self hτ)).trans (by linarith))
        have hderiv : HasDerivAt (fun s ↦ (p₀, y p₀ s)) ((0 : ℝ × ℝ), g p₀ (xFlow τ) (y p₀ τ)) τ :=
          (hasDerivAt_const τ p₀).prodMk (hy_deriv p₀ hp₀ τ)
        refine hderiv.congr_deriv ?_
        dsimp only [F_cut, χ] at hχ1 ⊢
        rw [hχ1, one_mul])
    have hpt := congrArg Prod.snd (hsol t.2)
    exact hpt
  obtain ⟨r_c, hr_c, hball_c⟩ := Metric.continuousAt_iff.mp hΦ_contAt 1 zero_lt_one
  set r₂ : ℝ := min r₁ r_c
  have hr₂ : 0 < r₂ := lt_min hr₁ hr_c
  have hV_sub : Metric.ball p₀ r₂ ⊆ W := fun p hp ↦
    hball_r1_W (Metric.ball_subset_closedBall
      ((Metric.mem_ball.mp hp).trans_le ((min_le_left _ _).trans (by linarith [hr₁]))))
  refine ⟨Metric.ball p₀ r₂, Metric.isOpen_ball, Metric.mem_ball_self hr₂, hV_sub,
    Φ, hΦ_cd.mono hV_sub, fun p hp t ↦ ?_⟩
  have hpW : p ∈ W := hV_sub hp
  have hp_r1 : p ∈ Metric.closedBall p₀ r₁ := Metric.ball_subset_closedBall
    ((Metric.mem_ball.mp hp).trans_le (min_le_left _ _))
  have hp_rc : dist p p₀ < r_c := (Metric.mem_ball.mp hp).trans_le (min_le_right _ _)
  have hΦ_dist : dist (Φ p) (Φ p₀) < 1 := hball_c hp_rc
  have hflow_fst : ∀ τ ∈ Set.Icc (T₁ - 1) 1,
      (ODE.nonautFlow F_cut (T₁ - 1) 1 T₁ (initMap p) τ).1 = p := by
    intro τ hτ
    let x₁ : ℝ → ℝ := fun s ↦ (ODE.nonautFlow F_cut (T₁ - 1) 1 T₁ (initMap p) s).1.1
    let x₂ : ℝ → ℝ := fun s ↦ (ODE.nonautFlow F_cut (T₁ - 1) 1 T₁ (initMap p) s).1.2
    have hflow_c := ODE.continuousOn_nonautFlow hT1_mem hF_cont hF_lip (initMap p)
    have hflow_d : ∀ s ∈ Set.Ioo (T₁ - 1) 1,
        HasDerivAt (fun s' ↦ ODE.nonautFlow F_cut (T₁ - 1) 1 T₁ (initMap p) s')
          (F_cut s (ODE.nonautFlow F_cut (T₁ - 1) 1 T₁ (initMap p) s)) s :=
      fun s hs ↦ ODE.hasDerivAt_nonautFlow hT1_mem hF_cont hF_lip (initMap p) hs
    have hx₁_eq : x₁ τ = p.1 := eqOn_Icc_of_local_lip (F := fun _ _ ↦ (0 : ℝ)) (K := 0)
      hT1_mem ((continuous_fst.comp continuous_fst).comp_continuousOn hflow_c)
      continuousOn_const
      (fun s hs ↦ ((hflow_d s hs).fst).fst)
      (fun s _ ↦ hasDerivAt_const s p.1)
      (by simp [ODE.nonautFlow_init F_cut hT1_mem (initMap p), initMap])
      (fun _ _ ↦ by simp) τ hτ
    have hx₂_eq : x₂ τ = p.2 := eqOn_Icc_of_local_lip (F := fun _ _ ↦ (0 : ℝ)) (K := 0)
      hT1_mem ((continuous_snd.comp continuous_fst).comp_continuousOn hflow_c)
      continuousOn_const
      (fun s hs ↦ ((hflow_d s hs).fst).snd)
      (fun s _ ↦ hasDerivAt_const s p.2)
      (by simp [ODE.nonautFlow_init F_cut hT1_mem (initMap p), initMap])
      (fun _ _ ↦ by simp) τ hτ
    exact Prod.ext hx₁_eq hx₂_eq
  let z_p : ℝ → ℝ := fun τ ↦ (ODE.nonautFlow F_cut (T₁ - 1) 1 T₁ (initMap p) τ).2
  have hz_cont : ContinuousOn z_p (Set.Icc (T₁ - 1) 1) :=
    continuous_snd.comp_continuousOn
      (ODE.continuousOn_nonautFlow hT1_mem hF_cont hF_lip (initMap p))
  have hz_bd : ∀ τ ∈ Set.Icc (T₁ - 1) 1, |z_p τ| ≤ R_y := fun τ hτ ↦ by
    have hdiff : |z_p τ - y p₀ τ| < 1 := by
      have heq1 : z_p τ = Φ p ⟨τ, hτ⟩ := rfl
      have heq0 : y p₀ τ = Φ p₀ ⟨τ, hτ⟩ := hy0_eq_cut ⟨τ, hτ⟩
      rw [heq1, heq0, ← Real.dist_eq]
      exact (ContinuousMap.dist_apply_le_dist ⟨τ, hτ⟩).trans_lt hΦ_dist
    have h0 := hy0_bd τ hτ
    calc
      |z_p τ| = |(z_p τ - y p₀ τ) + y p₀ τ| := by ring_nf
      _ ≤ |z_p τ - y p₀ τ| + |y p₀ τ| := abs_add_le _ _
      _ ≤ 1 + (R_y - 2) := add_le_add hdiff.le h0
      _ ≤ R_y := by linarith
  have hz_deriv : ∀ τ ∈ Set.Ioo (T₁ - 1) 1, HasDerivAt z_p (g p (xFlow τ) (z_p τ)) τ := by
    intro τ hτ
    have hd : HasDerivAt z_p
        (F_cut τ (ODE.nonautFlow F_cut (T₁ - 1) 1 T₁ (initMap p) τ)).2 τ :=
      (ODE.hasDerivAt_nonautFlow hT1_mem hF_cont hF_lip (initMap p) hτ).snd
    have hτ_icc : τ ∈ Set.Icc (T₁ - 1) 1 := Ioo_subset_Icc_self hτ
    have hfst : (ODE.nonautFlow F_cut (T₁ - 1) 1 T₁ (initMap p) τ).1 = p := hflow_fst τ hτ_icc
    have hχ1 : χ (ODE.nonautFlow F_cut (T₁ - 1) 1 T₁ (initMap p) τ) = 1 := by
      refine boxCutoff_eq_one hr₁ hR_y ?_ (hz_bd τ hτ_icc)
      rwa [hfst]
    refine hd.congr_deriv ?_
    dsimp only [F_cut] at hχ1 ⊢
    rw [hχ1, one_mul, hfst]
  have hy_cont : Continuous (y p) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hy_deriv p hpW τ).continuousAt
  let img := y p '' Set.Icc (T₁ - 1) 1 ∪ z_p '' Set.Icc (T₁ - 1) 1
  have himg_comp : IsCompact img :=
    (isCompact_Icc.image hy_cont).union (isCompact_Icc.image_of_continuousOn hz_cont)
  obtain ⟨M_lo, hM_lo⟩ := himg_comp.bddBelow
  obtain ⟨M_hi, hM_hi⟩ := himg_comp.bddAbove
  have hK_box2 : IsCompact ((xFlow '' Set.Icc (T₁ - 1) 1) ×ˢ Set.Icc M_lo M_hi) :=
    (isCompact_Icc.image hx_cont).prod isCompact_Icc
  have hK_box2_ne : ((xFlow '' Set.Icc (T₁ - 1) 1) ×ˢ Set.Icc M_lo M_hi).Nonempty :=
    ⟨(xFlow T₁, y p T₁), ⟨T₁, hT1_mem, rfl⟩,
      hM_lo (Or.inl ⟨T₁, hT1_mem, rfl⟩), hM_hi (Or.inl ⟨T₁, hT1_mem, rfl⟩)⟩
  have hdg_y_cont : Continuous (fun q : (ℝ × ℝ) × ℝ × ℝ ↦
      fderiv ℝ G_all q ((0, 0), ((0 : ℝ), (1 : ℝ)))) :=
    hDF_all_cont.clm_apply continuous_const
  have hdg_box_cont : ContinuousOn (fun xy : ℝ × ℝ ↦
      fderiv ℝ G_all (p, (xy.1, xy.2)) ((0, 0), ((0 : ℝ), (1 : ℝ))))
      ((xFlow '' Set.Icc (T₁ - 1) 1) ×ˢ Set.Icc M_lo M_hi) :=
    (hdg_y_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
  obtain ⟨xy_max, _, hxy_max⟩ := hK_box2.exists_isMaxOn hK_box2_ne hdg_box_cont.norm
  set K_p : ℝ := ‖fderiv ℝ G_all (p, (xy_max.1, xy_max.2)) ((0, 0), ((0 : ℝ), (1 : ℝ)))‖
  have heq_t : y p (t : ℝ) = z_p (t : ℝ) := by
    refine eqOn_Icc_of_local_lip (F := fun τ z ↦ g p (xFlow τ) z) (K := K_p) hT1_mem
      hy_cont.continuousOn hz_cont (fun τ _ ↦ hy_deriv p hpW τ) hz_deriv
      (by simp [z_p, ODE.nonautFlow_init F_cut hT1_mem (initMap p), initMap])
      (fun τ hτ ↦ ?_) (t : ℝ) t.2
    have hx_mem : xFlow τ ∈ xFlow '' Set.Icc (T₁ - 1) 1 := ⟨τ, hτ, rfl⟩
    have h1_mem : y p τ ∈ Set.Icc M_lo M_hi :=
      ⟨hM_lo (Or.inl ⟨τ, hτ, rfl⟩), hM_hi (Or.inl ⟨τ, hτ, rfl⟩)⟩
    have h2_mem : z_p τ ∈ Set.Icc M_lo M_hi :=
      ⟨hM_lo (Or.inr ⟨τ, hτ, rfl⟩), hM_hi (Or.inr ⟨τ, hτ, rfl⟩)⟩
    have hdiff : ∀ z ∈ Set.Icc M_lo M_hi, DifferentiableAt ℝ (g p (xFlow τ)) z := fun z _ ↦ by
      have hd1 : DifferentiableAt ℝ G_all (p, (xFlow τ, z)) :=
        hg_smooth.differentiable (by decide) (p, (xFlow τ, z))
      have hd2 : DifferentiableAt ℝ (fun w : ℝ ↦ (p, (xFlow τ, w))) z :=
        (differentiableAt_const p).prodMk
          ((differentiableAt_const (xFlow τ)).prodMk differentiableAt_id)
      simpa only [Function.comp_def] using hd1.comp z hd2
    have hnorm : ∀ z ∈ Set.Icc M_lo M_hi, ‖deriv (g p (xFlow τ)) z‖ ≤ K_p := fun z hz ↦ by
      have hline : HasDerivAt (fun w : ℝ ↦ (p, (xFlow τ, w)))
          ((0, 0), ((0 : ℝ), (1 : ℝ))) z :=
        (hasDerivAt_const z p).prodMk ((hasDerivAt_const z (xFlow τ)).prodMk (hasDerivAt_id z))
      have hd :=
        ((hg_smooth.differentiable (by decide) (p, (xFlow τ, z))).hasFDerivAt.comp_hasDerivAt
          z hline).deriv
      change deriv (g p (xFlow τ)) z = _ at hd
      rw [hd]
      exact hxy_max (a := (xFlow τ, z)) ⟨hx_mem, hz⟩
    simpa only [Real.norm_eq_abs] using
      (convex_Icc M_lo M_hi).norm_image_sub_le_of_norm_deriv_le hdiff hnorm h2_mem h1_mem
  exact heq_t

/-! ### 4. Parametric `C¹` Regularity and Variation of Constants (`unstable` and `stable`) -/

/-- Parametric `C¹` regularity at `p₀` and variation-of-constants integral formula on `(-∞, 0]` for
a 1D unstable saddle manifold `y p` solving `y'(τ) = g p (xFlow τ) (y τ)` with
`y p τ → s₀ p` as `τ → -∞`. -/
theorem unstable_manifold_c1_variational
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ U)
    {g : (ℝ × ℝ) → ℝ → ℝ → ℝ}
    (hg_smooth : ContDiff ℝ 2 (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ g q.1 q.2.1 q.2.2))
    {xFlow : ℝ → ℝ} {x₀ : ℝ}
    (hx_cont : Continuous xFlow) (hx_bot : Tendsto xFlow atBot (𝓝 x₀))
    {s₀ : ℝ × ℝ → ℝ} (hs₀_smooth : ContDiffOn ℝ 1 s₀ U)
    (hg_zero : ∀ p ∈ U, g p x₀ (s₀ p) = 0)
    (hg_neg : deriv (g p₀ x₀) (s₀ p₀) < 0)
    {y : (ℝ × ℝ) → ℝ → ℝ}
    (hy_deriv : ∀ p ∈ U, ∀ τ : ℝ, HasDerivAt (y p) (g p (xFlow τ) (y p τ)) τ)
    (hy_bot : ∀ p ∈ U, Tendsto (y p) atBot (𝓝 (s₀ p))) :
    ContDiffAt ℝ 1 (fun p ↦ y p 0) p₀ ∧
      ∀ dp : ℝ × ℝ,
        let P := fun r ↦ deriv (g p₀ (xFlow r)) (y p₀ r)
        let Q := fun s ↦ fderiv ℝ (fun p ↦ g p (xFlow s) (y p₀ s)) p₀ dp
        IntegrableOn (fun s ↦ Real.exp (∫ r in s..0, P r) * Q s) (Set.Iic 0) ∧
          fderiv ℝ (fun p ↦ y p 0) p₀ dp =
            ∫ s in Set.Iic 0, Real.exp (∫ r in s..0, P r) * Q s := by
  obtain ⟨T₁, hT₁, W, hW, hp₀W, hWU, φ, hφ_cd, hy_tail_eq⟩ :=
    contDiffAt_tail_unstable hU hp₀ hg_smooth hx_cont hx_bot hs₀_smooth hg_zero hg_neg
      hy_deriv hy_bot
  have hs₀_cdW : ContDiffOn ℝ 1 s₀ W := hs₀_smooth.mono hWU
  have hy_T1_cd : ContDiffOn ℝ 1 (fun p ↦ y p T₁) W := by
    let tT₁ : Set.Iic T₁ := ⟨T₁, Set.mem_Iic.mpr le_rfl⟩
    have hev_cd : ContDiffOn ℝ 1
        (fun p ↦ (BoundedContinuousFunction.evalCLM ℝ tT₁) (φ p)) W := by
      simpa only [Function.comp_def] using
        ((BoundedContinuousFunction.evalCLM ℝ tT₁).contDiff (n := 1)).comp_contDiffOn hφ_cd
    have hsum_cd : ContDiffOn ℝ 1
        (fun p ↦ s₀ p + (BoundedContinuousFunction.evalCLM ℝ tT₁) (φ p)) W :=
      hs₀_cdW.add hev_cd
    exact hsum_cd.congr fun p hp ↦ hy_tail_eq p hp tT₁
  obtain ⟨V, hV, hp₀V, hVW, Φ_mid, hΦ_mid_cd, hy_mid_eq⟩ :=
    c1_path_on_Icc_via_nonautFlow hW hp₀W hg_smooth hx_cont
      (fun p hp τ ↦ hy_deriv p (hWU hp) τ) hT₁ hy_T1_cd
  have h0_mem : (0 : ℝ) ∈ Set.Icc (T₁ - 1) 1 := ⟨by linarith, zero_le_one⟩
  have hy0_cd : ContDiffAt ℝ 1 (fun p ↦ y p 0) p₀ := by
    have heq : (fun p ↦ ContinuousMap.evalCLM ℝ ⟨0, h0_mem⟩ (Φ_mid p)) =ᶠ[𝓝 p₀] fun p ↦ y p 0 :=
      Filter.eventually_of_mem (hV.mem_nhds hp₀V) fun p hp ↦
        (hy_mid_eq p hp ⟨0, h0_mem⟩).symm
    have hcd_on : ContDiffOn ℝ 1
        (fun p ↦ ContinuousMap.evalCLM ℝ (⟨0, h0_mem⟩ : Set.Icc (T₁ - 1) 1) (Φ_mid p)) V := by
      simpa only [Function.comp_def] using
        ((ContinuousMap.evalCLM ℝ (⟨0, h0_mem⟩ : Set.Icc (T₁ - 1) 1)).contDiff
          (n := 1)).comp_contDiffOn hΦ_mid_cd
    exact (hcd_on.contDiffAt (hV.mem_nhds hp₀V)).congr_of_eventuallyEq heq.symm
  refine ⟨hy0_cd, fun dp ↦ ?_⟩
  let P : ℝ → ℝ := fun r ↦ deriv (g p₀ (xFlow r)) (y p₀ r)
  let Q : ℝ → ℝ := fun s ↦ fderiv ℝ (fun p ↦ g p (xFlow s) (y p₀ s)) p₀ dp
  let u : ℝ → ℝ := fun τ ↦ fderiv ℝ (fun p ↦ y p τ) p₀ dp
  have hmid_var := hasDerivAt_fderiv_on_Ioo_of_c1_path (a := T₁ - 1) (b := 1) (by linarith)
    hV hp₀V hg_smooth hx_cont Φ_mid hΦ_mid_cd hy_mid_eq
    (fun p hp τ _ ↦ hy_deriv p (hWU (hVW hp)) τ) dp
  have htail_var : ∀ a < T₁,
      ContinuousOn u (Set.Icc a T₁) ∧
        ∀ τ ∈ Set.Ioo a T₁, HasDerivAt u (P τ * u τ + Q τ) τ := by
    intro a ha
    let resLin : BoundedContinuousFunction (Set.Iic T₁) ℝ →ₗ[ℝ] C(Set.Icc a T₁, ℝ) :=
      { toFun := fun ψ ↦ ⟨fun t ↦ ψ ⟨t.1, t.2.2⟩,
          ψ.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)⟩
        map_add' := fun ψ₁ ψ₂ ↦ by ext t; simp
        map_smul' := fun c ψ ↦ by ext t; simp }
    let resCLM : BoundedContinuousFunction (Set.Iic T₁) ℝ →L[ℝ] C(Set.Icc a T₁, ℝ) :=
      resLin.mkContinuous 1 fun ψ ↦ (ContinuousMap.norm_le _ (by positivity)).2 fun t ↦ by
        dsimp only [resLin, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk]
        rw [one_mul]
        exact ψ.norm_coe_le_norm ⟨t.1, t.2.2⟩
    let Φ_a : (ℝ × ℝ) → C(Set.Icc a T₁, ℝ) := fun p ↦
      ContinuousLinearMap.const ℝ (Set.Icc a T₁) (s₀ p) + resCLM (φ p)
    have hΦ_a_cd : ContDiffOn ℝ 1 Φ_a W :=
      ((ContinuousLinearMap.const ℝ (Set.Icc a T₁) :
        ℝ →L[ℝ] C(Set.Icc a T₁, ℝ)).contDiff.comp_contDiffOn hs₀_cdW).add
        (resCLM.contDiff.comp_contDiffOn hφ_cd)
    refine hasDerivAt_fderiv_on_Ioo_of_c1_path ha hW hp₀W hg_smooth hx_cont Φ_a hΦ_a_cd ?_
      (fun p hp τ _ ↦ hy_deriv p (hWU hp) τ) dp
    intro p hp t
    exact hy_tail_eq p hp ⟨t.1, t.2.2⟩
  have hu_cont : ContinuousOn u (Set.Iic 0) := by
    intro τ hτ
    rcases lt_or_ge τ T₁ with hlt | hge
    · have h1 := (htail_var (τ - 1) (by linarith)).1
      exact (h1.continuousAt (Icc_mem_nhds (by linarith) hlt)).continuousWithinAt
    · exact (hmid_var.1.continuousAt
        (Icc_mem_nhds (by linarith) (hτ.trans_lt zero_lt_one))).continuousWithinAt
  have hu_deriv : ∀ τ ≤ 0, HasDerivAt u (P τ * u τ + Q τ) τ := by
    intro τ hτ
    rcases lt_or_ge τ T₁ with hlt | hge
    · exact (htail_var (τ - 1) (by linarith)).2 τ ⟨by linarith, hlt⟩
    · exact hmid_var.2 τ ⟨by linarith, hτ.trans_lt zero_lt_one⟩
  have hφ_at : HasFDerivAt φ (fderiv ℝ φ p₀) p₀ :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen hW).mp
      (show ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) φ W from hφ_cd)).1 p₀ hp₀W
      |>.differentiableAt (hW.mem_nhds hp₀W) |>.hasFDerivAt
  have hs₀_at : HasFDerivAt s₀ (fderiv ℝ s₀ p₀) p₀ :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen hW).mp
      (show ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) s₀ W from hs₀_cdW)).1 p₀ hp₀W
      |>.differentiableAt (hW.mem_nhds hp₀W) |>.hasFDerivAt
  set C_w : ℝ := (‖fderiv ℝ s₀ p₀‖ + ‖fderiv ℝ φ p₀‖) * ‖dp‖
  have hu_tail_bd : ∀ τ ≤ T₁, |u τ| ≤ C_w := by
    intro τ hτ
    let t : Set.Iic T₁ := ⟨τ, hτ⟩
    have heq : (fun p ↦ y p τ) =ᶠ[𝓝 p₀]
        fun p ↦ s₀ p + BoundedContinuousFunction.evalCLM ℝ t (φ p) :=
      Filter.eventually_of_mem (hW.mem_nhds hp₀W) fun p hp ↦ hy_tail_eq p hp t
    have hφ_ev : HasFDerivAt (fun p ↦ BoundedContinuousFunction.evalCLM ℝ t (φ p))
        ((BoundedContinuousFunction.evalCLM ℝ t).comp (fderiv ℝ φ p₀)) p₀ := by
      simpa only [Function.comp_def] using
        (BoundedContinuousFunction.evalCLM ℝ t).hasFDerivAt.comp p₀ hφ_at
    have hs_eval : HasFDerivAt (fun p ↦ s₀ p + BoundedContinuousFunction.evalCLM ℝ t (φ p))
        (fderiv ℝ s₀ p₀ + (BoundedContinuousFunction.evalCLM ℝ t).comp (fderiv ℝ φ p₀)) p₀ :=
      hs₀_at.add hφ_ev
    have hd := hs_eval.congr_of_eventuallyEq heq
    have heval :
        (fderiv ℝ s₀ p₀ + (BoundedContinuousFunction.evalCLM ℝ t).comp (fderiv ℝ φ p₀)) dp =
        fderiv ℝ s₀ p₀ dp + (fderiv ℝ φ p₀ dp) t := rfl
    change |fderiv ℝ (fun p ↦ y p τ) p₀ dp| ≤ C_w
    rw [hd.fderiv, heval]
    have h1 : |fderiv ℝ s₀ p₀ dp| ≤ ‖fderiv ℝ s₀ p₀‖ * ‖dp‖ :=
      (fderiv ℝ s₀ p₀).le_opNorm dp
    have h2 : |(fderiv ℝ φ p₀ dp) t| ≤ ‖fderiv ℝ φ p₀‖ * ‖dp‖ :=
      ((fderiv ℝ φ p₀ dp).norm_coe_le_norm t).trans ((fderiv ℝ φ p₀).le_opNorm dp)
    calc
      |fderiv ℝ s₀ p₀ dp + (fderiv ℝ φ p₀ dp) t| ≤ |fderiv ℝ s₀ p₀ dp| + |(fderiv ℝ φ p₀ dp) t| :=
        abs_add_le _ _
      _ ≤ ‖fderiv ℝ s₀ p₀‖ * ‖dp‖ + ‖fderiv ℝ φ p₀‖ * ‖dp‖ := add_le_add h1 h2
      _ = C_w := by dsimp [C_w]; ring
  let G_all : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q ↦ g q.1 q.2.1 q.2.2
  have hDF_cont : Continuous (fderiv ℝ G_all) := hg_smooth.continuous_fderiv (by decide)
  have hy0_cont : Continuous (y p₀) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hy_deriv p₀ hp₀ τ).continuousAt
  have hP_cont : Continuous P := by
    have heq : P = fun r ↦
        fderiv ℝ G_all (p₀, (xFlow r, y p₀ r)) ((0, 0), ((0 : ℝ), (1 : ℝ))) := by
      ext r
      have hline : HasDerivAt (fun z : ℝ ↦ (p₀, (xFlow r, z)))
          ((0, 0), ((0 : ℝ), (1 : ℝ))) (y p₀ r) :=
        (hasDerivAt_const (y p₀ r) p₀).prodMk
          ((hasDerivAt_const (y p₀ r) (xFlow r)).prodMk (hasDerivAt_id (y p₀ r)))
      exact ((hg_smooth.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt
        (y p₀ r) hline).deriv
    rw [heq]
    exact (hDF_cont.comp (continuous_const.prodMk (hx_cont.prodMk hy0_cont))).clm_apply
      continuous_const
  have hQ_cont : Continuous Q := by
    have heq : Q = fun s ↦ fderiv ℝ G_all (p₀, (xFlow s, y p₀ s)) (dp, (0, 0)) := by
      ext s
      have hd1 : HasFDerivAt G_all (fderiv ℝ G_all (p₀, (xFlow s, y p₀ s)))
          (p₀, (xFlow s, y p₀ s)) :=
        (hg_smooth.differentiable (by decide) _).hasFDerivAt
      have hleft : HasFDerivAt (fun p : ℝ × ℝ ↦ (p, (xFlow s, y p₀ s)))
          (ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ)) p₀ :=
        hasFDerivAt_prodMk_left p₀ (xFlow s, y p₀ s)
      have hd : HasFDerivAt (fun p ↦ g p (xFlow s) (y p₀ s))
          ((fderiv ℝ G_all (p₀, (xFlow s, y p₀ s))).comp
            (ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ))) p₀ := by
        simpa only [Function.comp_def] using hd1.comp p₀ hleft
      dsimp only [Q]
      rw [hd.fderiv]
      rfl
    rw [heq]
    exact (hDF_cont.comp (continuous_const.prodMk (hx_cont.prodMk hy0_cont))).clm_apply
      continuous_const
  set lam : ℝ := -deriv (g p₀ x₀) (s₀ p₀)
  have hlam : 0 < lam := neg_pos.mpr hg_neg
  have hP_bot : Tendsto P atBot (𝓝 (-lam)) := by
    have heq : P = fun r ↦
        fderiv ℝ G_all (p₀, (xFlow r, y p₀ r)) ((0, 0), ((0 : ℝ), (1 : ℝ))) := by
      ext r
      have hline : HasDerivAt (fun z : ℝ ↦ (p₀, (xFlow r, z)))
          ((0, 0), ((0 : ℝ), (1 : ℝ))) (y p₀ r) :=
        (hasDerivAt_const (y p₀ r) p₀).prodMk
          ((hasDerivAt_const (y p₀ r) (xFlow r)).prodMk (hasDerivAt_id (y p₀ r)))
      exact ((hg_smooth.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt
        (y p₀ r) hline).deriv
    have hlim : Tendsto (fun r ↦ (p₀, (xFlow r, y p₀ r))) atBot (𝓝 (p₀, (x₀, s₀ p₀))) :=
      (tendsto_const_nhds (x := p₀)).prodMk_nhds (hx_bot.prodMk_nhds (hy_bot p₀ hp₀))
    have hline0 : HasDerivAt (fun z : ℝ ↦ (p₀, (x₀, z)))
        ((0, 0), ((0 : ℝ), (1 : ℝ))) (s₀ p₀) :=
      (hasDerivAt_const (s₀ p₀) p₀).prodMk
        ((hasDerivAt_const (s₀ p₀) x₀).prodMk (hasDerivAt_id (s₀ p₀)))
    have hd0 : deriv (g p₀ x₀) (s₀ p₀) =
        fderiv ℝ G_all (p₀, (x₀, s₀ p₀)) ((0, 0), ((0 : ℝ), (1 : ℝ))) :=
      ((hg_smooth.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt
        (s₀ p₀) hline0).deriv
    have hneg_lam : -lam = fderiv ℝ G_all (p₀, (x₀, s₀ p₀)) ((0, 0), ((0 : ℝ), (1 : ℝ))) := by
      dsimp only [lam]
      rw [neg_neg, hd0]
    rw [heq, hneg_lam]
    exact (hDF_cont.clm_apply continuous_const).continuousAt.tendsto.comp hlim
  have hQ_bot : Tendsto Q atBot
      (𝓝 (fderiv ℝ G_all (p₀, (x₀, s₀ p₀)) (dp, (0, 0)))) := by
    have heq : Q = fun s ↦ fderiv ℝ G_all (p₀, (xFlow s, y p₀ s)) (dp, (0, 0)) := by
      ext s
      have hd1 : HasFDerivAt G_all (fderiv ℝ G_all (p₀, (xFlow s, y p₀ s)))
          (p₀, (xFlow s, y p₀ s)) :=
        (hg_smooth.differentiable (by decide) _).hasFDerivAt
      have hleft : HasFDerivAt (fun p : ℝ × ℝ ↦ (p, (xFlow s, y p₀ s)))
          (ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ)) p₀ :=
        hasFDerivAt_prodMk_left p₀ (xFlow s, y p₀ s)
      have hd : HasFDerivAt (fun p ↦ g p (xFlow s) (y p₀ s))
          ((fderiv ℝ G_all (p₀, (xFlow s, y p₀ s))).comp
            (ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ))) p₀ := by
        simpa only [Function.comp_def] using hd1.comp p₀ hleft
      dsimp only [Q]
      rw [hd.fderiv]
      rfl
    rw [heq]
    exact (hDF_cont.clm_apply continuous_const).continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := p₀)).prodMk_nhds (hx_bot.prodMk_nhds (hy_bot p₀ hp₀)))
  obtain ⟨TP_raw, hTP_raw⟩ := eventually_atBot.mp
    (hP_bot.eventually (Iic_mem_nhds (by linarith : -lam < -(lam / 2))))
  set TP : ℝ := min T₁ TP_raw
  have hTP_le0 : TP ≤ 0 := (min_le_left _ _).trans hT₁.le
  obtain ⟨TQ_raw, hTQ_raw⟩ := eventually_atBot.mp
    (hQ_bot.eventually (Metric.ball_mem_nhds _ one_pos))
  set TQ : ℝ := min TP TQ_raw
  have hTQ_le0 : TQ ≤ 0 := (min_le_left _ _).trans hTP_le0
  obtain ⟨s_q, _, hs_q⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, hTQ_le0, le_rfl⟩ : (Set.Icc TQ 0).Nonempty) hQ_cont.abs.continuousOn
  set C_Q : ℝ := max (|fderiv ℝ G_all (p₀, (x₀, s₀ p₀)) (dp, (0, 0))| + 1) (|Q s_q|)
  have hC_Q_nn : 0 ≤ C_Q := by positivity
  have hQ_bd : ∀ s ≤ 0, |Q s| ≤ C_Q := fun s hs ↦ by
    by_cases hsTQ : s ≤ TQ
    · have hbd := hTQ_raw s (hsTQ.trans (min_le_right _ _))
      rw [Real.dist_eq] at hbd
      calc
        |Q s| = |(Q s - fderiv ℝ G_all (p₀, (x₀, s₀ p₀)) (dp, (0, 0))) +
            fderiv ℝ G_all (p₀, (x₀, s₀ p₀)) (dp, (0, 0))| := by ring_nf
        _ ≤ |Q s - fderiv ℝ G_all (p₀, (x₀, s₀ p₀)) (dp, (0, 0))| +
            |fderiv ℝ G_all (p₀, (x₀, s₀ p₀)) (dp, (0, 0))| := abs_add_le _ _
        _ ≤ 1 + |fderiv ℝ G_all (p₀, (x₀, s₀ p₀)) (dp, (0, 0))| := by linarith
        _ ≤ C_Q := by rw [add_comm]; exact le_max_left _ _
    · exact (hs_q ⟨(not_le.mp hsTQ).le, hs⟩).trans (le_max_right _ _)
  let U₀ : ℝ → ℝ := fun s ↦ Real.exp (∫ r in s..0, P r)
  set C_U : ℝ := Real.exp ((∫ r in TP..0, P r) - (lam / 2) * TP)
  have hC_U_pos : 0 < C_U := Real.exp_pos _
  have hU₀_bd : ∀ s ≤ TP, U₀ s ≤ C_U * Real.exp ((lam / 2) * s) := by
    intro s hs
    have hsplit : ∫ r in s..0, P r = (∫ r in s..TP, P r) + ∫ r in TP..0, P r :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hP_cont.intervalIntegrable s TP) (hP_cont.intervalIntegrable TP 0)).symm
    have hmono : ∫ r in s..TP, P r ≤ ∫ _ in s..TP, (-(lam / 2)) :=
      intervalIntegral.integral_mono_on hs (hP_cont.intervalIntegrable s TP)
        ((continuous_const : Continuous fun _ : ℝ ↦ -(lam / 2)).intervalIntegrable s TP)
        fun r hr ↦ hTP_raw r (hr.2.trans (min_le_right _ _))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hle : ∫ r in s..0, P r ≤ ((∫ r in TP..0, P r) - (lam / 2) * TP) + (lam / 2) * s := by
      linarith
    dsimp only [U₀, C_U]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hle
  have hU₀_deriv : ∀ τ : ℝ, HasDerivAt U₀ (-P τ * U₀ τ) τ := fun τ ↦ by
    have hint_eq : (fun t ↦ ∫ r in t..0, P r) = fun t ↦ -∫ r in (0 : ℝ)..t, P r :=
      funext fun t ↦ intervalIntegral.integral_symm 0 t
    have hd_int : HasDerivAt (fun t ↦ ∫ r in t..0, P r) (-P τ) τ := by
      rw [hint_eq]
      exact (hP_cont.integral_hasStrictDerivAt 0 τ).hasDerivAt.neg
    simpa [U₀, mul_comm] using hd_int.exp
  have hprod_deriv : ∀ τ ≤ 0, HasDerivAt (fun t ↦ U₀ t * u t) (U₀ τ * Q τ) τ := fun τ hτ ↦ by
    have hd := (hU₀_deriv τ).mul (hu_deriv τ hτ)
    refine hd.congr_deriv ?_
    ring
  have hcont_all : Continuous (fun s ↦ U₀ s * Q s) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hU₀_deriv t).continuousAt).mul hQ_cont
  have hU₀_Q_int : IntegrableOn (fun s ↦ U₀ s * Q s) (Set.Iic 0) := by
    have h_iic_TP : IntegrableOn (fun s ↦ U₀ s * Q s) (Set.Iic TP) := by
      refine ((integrableOn_exp_mul_Iic (half_pos hlam) TP).const_mul (C_U * C_Q)).mono'
        hcont_all.aestronglyMeasurable ?_
      rw [ae_restrict_iff' measurableSet_Iic]
      refine Eventually.of_forall fun s hs ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 := hU₀_bd s hs
      have h2 := hQ_bd s (hs.trans hTP_le0)
      calc
        U₀ s * |Q s| ≤ (C_U * Real.exp ((lam / 2) * s)) * C_Q :=
          mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hC_U_pos.le (Real.exp_pos _).le)
        _ = C_U * C_Q * Real.exp (lam / 2 * s) := by ring
    have h_ioc : IntegrableOn (fun s ↦ U₀ s * Q s) (Set.Ioc TP 0) :=
      hcont_all.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hunion : Set.Iic TP ∪ Set.Ioc TP 0 = Set.Iic 0 := Iic_union_Ioc_eq_Iic hTP_le0
    rw [← hunion]
    exact h_iic_TP.union h_ioc
  have hftc : ∀ A ≤ 0, u 0 - U₀ A * u A = ∫ s in A..0, U₀ s * Q s := by
    intro A hA
    have heval : ∫ s in A..0, U₀ s * Q s = U₀ 0 * u 0 - U₀ A * u A := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun t ↦ U₀ t * u t)
        (f' := fun s ↦ U₀ s * Q s) hA ?_ ?_ (hcont_all.intervalIntegrable A 0)
      · exact (continuous_iff_continuousAt.mpr fun t ↦
          (hU₀_deriv t).continuousAt).continuousOn.mul (hu_cont.mono (Set.Icc_subset_Iic_self))
      · exact fun τ hτ ↦ hprod_deriv τ hτ.2.le
    have hU0 : U₀ 0 = 1 := by simp [U₀]
    rw [heval, hU0, one_mul]
  have htail_zero : Tendsto (fun A ↦ U₀ A * u A) atBot (𝓝 0) := by
    have h_exp_zero : Tendsto (fun A : ℝ ↦ (C_U * C_w) * Real.exp ((lam / 2) * A)) atBot (𝓝 0) :=
      by
        have hlin : Tendsto (fun A : ℝ ↦ (lam / 2) * A) atBot atBot :=
          Tendsto.const_mul_atBot (half_pos hlam) tendsto_id
        simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (C_U * C_w)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ))) h_exp_zero
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ |> fun h ↦
        (tendsto_zero_iff_norm_tendsto_zero.mpr h)
    refine eventually_atBot.mpr ⟨TP, fun A hA ↦ ?_⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hU₀_bd A hA) (hu_tail_bd A (hA.trans (min_le_left _ _)))
      (abs_nonneg _) (mul_nonneg hC_U_pos.le (Real.exp_pos _).le) |>.trans_eq (by ring)
  have hlhs_lim : Tendsto (fun A ↦ u 0 - U₀ A * u A) atBot (𝓝 (u 0)) := by
    simpa using tendsto_const_nhds.sub htail_zero
  have hrhs_lim :
      Tendsto (fun A ↦ ∫ s in A..0, U₀ s * Q s) atBot (𝓝 (∫ s in Set.Iic 0, U₀ s * Q s)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Iic 0 hU₀_Q_int tendsto_id
  have hlhs_lim' : Tendsto (fun A ↦ ∫ s in A..0, U₀ s * Q s) atBot (𝓝 (u 0)) :=
    hlhs_lim.congr' (eventually_atBot.mpr ⟨0, fun A hA ↦ hftc A hA⟩)
  exact ⟨hU₀_Q_int, tendsto_nhds_unique hlhs_lim' hrhs_lim⟩

/-- Parametric `C¹` regularity at `p₀` and variation-of-constants integral formula on `[0, +∞)` for
a 1D stable saddle manifold `y p` solving `y'(τ) = g p (xFlow τ) (y τ)` with
`y p τ → s₀ p` as `τ → +∞`. -/
theorem stable_manifold_c1_variational
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ U)
    {g : (ℝ × ℝ) → ℝ → ℝ → ℝ}
    (hg_smooth : ContDiff ℝ 2 (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ g q.1 q.2.1 q.2.2))
    {xFlow : ℝ → ℝ} {x₀ : ℝ}
    (hx_cont : Continuous xFlow) (hx_top : Tendsto xFlow atTop (𝓝 x₀))
    {s₀ : ℝ × ℝ → ℝ} (hs₀_smooth : ContDiffOn ℝ 1 s₀ U)
    (hg_zero : ∀ p ∈ U, g p x₀ (s₀ p) = 0)
    (hg_pos : 0 < deriv (g p₀ x₀) (s₀ p₀))
    {y : (ℝ × ℝ) → ℝ → ℝ}
    (hy_deriv : ∀ p ∈ U, ∀ τ : ℝ, HasDerivAt (y p) (g p (xFlow τ) (y p τ)) τ)
    (hy_top : ∀ p ∈ U, Tendsto (y p) atTop (𝓝 (s₀ p))) :
    ContDiffAt ℝ 1 (fun p ↦ y p 0) p₀ ∧
      ∀ dp : ℝ × ℝ,
        let P := fun r ↦ deriv (g p₀ (xFlow r)) (y p₀ r)
        let Q := fun s ↦ fderiv ℝ (fun p ↦ g p (xFlow s) (y p₀ s)) p₀ dp
        IntegrableOn (fun s ↦ Real.exp (∫ r in s..0, P r) * Q s) (Set.Ici 0) ∧
          fderiv ℝ (fun p ↦ y p 0) p₀ dp =
            -∫ s in Set.Ici 0, Real.exp (∫ r in s..0, P r) * Q s := by
  let g_rev : (ℝ × ℝ) → ℝ → ℝ → ℝ := fun p x z ↦ -g p x z
  let x_rev : ℝ → ℝ := xFlow ∘ Neg.neg
  let y_rev : (ℝ × ℝ) → ℝ → ℝ := fun p τ ↦ y p (-τ)
  have hg_rev_smooth : ContDiff ℝ 2 (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ g_rev q.1 q.2.1 q.2.2) :=
    hg_smooth.neg
  have hg_rev_neg : deriv (g_rev p₀ x₀) (s₀ p₀) < 0 := by
    have hline0 : HasDerivAt (fun z : ℝ ↦ (p₀, (x₀, z)))
        ((0, 0), ((0 : ℝ), (1 : ℝ))) (s₀ p₀) :=
      (hasDerivAt_const (s₀ p₀) p₀).prodMk
        ((hasDerivAt_const (s₀ p₀) x₀).prodMk (hasDerivAt_id (s₀ p₀)))
    have hd_pt :=
      ((hg_smooth.differentiable (by decide) (p₀, (x₀, s₀ p₀))).hasFDerivAt).comp_hasDerivAt
        (s₀ p₀) hline0
    have hpos_d : HasDerivAt (fun z ↦ g p₀ x₀ z) (deriv (g p₀ x₀) (s₀ p₀)) (s₀ p₀) :=
      hd_pt.congr_deriv hd_pt.deriv.symm
    have hneg_d : HasDerivAt (fun z ↦ g_rev p₀ x₀ z) (-deriv (g p₀ x₀) (s₀ p₀)) (s₀ p₀) :=
      hpos_d.neg
    rw [hneg_d.deriv]
    linarith
  have hy_rev_deriv : ∀ p ∈ U, ∀ τ : ℝ, HasDerivAt (y_rev p) (g_rev p (x_rev τ) (y_rev p τ)) τ :=
    fun p hp τ ↦ ((hy_deriv p hp (-τ)).comp τ (hasDerivAt_neg τ)).congr_deriv (by
      dsimp only [g_rev, x_rev, y_rev, Function.comp_apply]; ring)
  obtain ⟨hcd, hvar⟩ := unstable_manifold_c1_variational hU hp₀ hg_rev_smooth
    (hx_cont.comp continuous_neg) (hx_top.comp tendsto_neg_atBot_atTop) hs₀_smooth
    (fun p hp ↦ by dsimp [g_rev]; rw [hg_zero p hp, neg_zero]) hg_rev_neg
    hy_rev_deriv (fun p hp ↦ (hy_top p hp).comp tendsto_neg_atBot_atTop)
  have hy_rev0 : (fun p ↦ y_rev p 0) = fun p ↦ y p 0 := funext fun p ↦ by simp [y_rev]
  change ContDiffAt ℝ 1 (fun p ↦ y_rev p 0) p₀ at hcd
  rw [hy_rev0] at hcd
  refine ⟨hcd, fun dp ↦ ?_⟩
  obtain ⟨hint_rev, hderiv_rev⟩ := hvar dp
  change fderiv ℝ (fun p ↦ y_rev p 0) p₀ dp = _ at hderiv_rev
  rw [hy_rev0] at hderiv_rev
  let P := fun r ↦ deriv (g p₀ (xFlow r)) (y p₀ r)
  let Q := fun s ↦ fderiv ℝ (fun p ↦ g p (xFlow s) (y p₀ s)) p₀ dp
  have hP_rev : ∀ r : ℝ, deriv (g_rev p₀ (x_rev r)) (y_rev p₀ r) = -P (-r) := fun r ↦ by
    have hline : HasDerivAt (fun z : ℝ ↦ (p₀, (xFlow (-r), z)))
        ((0, 0), ((0 : ℝ), (1 : ℝ))) (y p₀ (-r)) :=
      (hasDerivAt_const (y p₀ (-r)) p₀).prodMk
        ((hasDerivAt_const (y p₀ (-r)) (xFlow (-r))).prodMk (hasDerivAt_id (y p₀ (-r))))
    have hd_pt := (hg_smooth.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt
      (y p₀ (-r)) hline
    have hpos_d : HasDerivAt (fun z ↦ g p₀ (xFlow (-r)) z) (P (-r)) (y p₀ (-r)) :=
      hd_pt.congr_deriv hd_pt.deriv.symm
    exact hpos_d.neg.deriv
  have hQ_rev : ∀ s : ℝ, fderiv ℝ (fun p ↦ g_rev p (x_rev s) (y_rev p₀ s)) p₀ dp = -Q (-s) := by
    intro s
    have hd1 : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ g q.1 q.2.1 q.2.2)
        (fderiv ℝ (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ g q.1 q.2.1 q.2.2)
          (p₀, (xFlow (-s), y p₀ (-s)))) (p₀, (xFlow (-s), y p₀ (-s))) :=
      (hg_smooth.differentiable (by decide) _).hasFDerivAt
    have hleft : HasFDerivAt (fun p : ℝ × ℝ ↦ (p, (xFlow (-s), y p₀ (-s))))
        (ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ)) p₀ :=
      hasFDerivAt_prodMk_left p₀ (xFlow (-s), y p₀ (-s))
    have hd : HasFDerivAt (fun p ↦ g p (xFlow (-s)) (y p₀ (-s)))
        ((fderiv ℝ (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ g q.1 q.2.1 q.2.2)
          (p₀, (xFlow (-s), y p₀ (-s)))).comp
            (ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ))) p₀ := by
      simpa only [Function.comp_def] using hd1.comp p₀ hleft
    have hneg_d : HasFDerivAt (fun p ↦ g_rev p (x_rev s) (y_rev p₀ s))
        (-(fderiv ℝ (fun p ↦ g p (xFlow (-s)) (y p₀ (-s))) p₀)) p₀ :=
      (hd.fderiv ▸ hd).neg
    rw [hneg_d.fderiv]
    rfl
  have hint_eq : ∀ s : ℝ,
      (∫ r in s..0, deriv (g_rev p₀ (x_rev r)) (y_rev p₀ r)) =
        ∫ r in (-s)..0, P r := fun s ↦ by
    have heq : (fun r ↦ deriv (g_rev p₀ (x_rev r)) (y_rev p₀ r)) = fun r ↦ -P (-r) :=
      funext hP_rev
    rw [heq, intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg P, neg_zero,
      intervalIntegral.integral_symm, neg_neg]
  have hfun_eq : (fun s ↦ Real.exp (∫ r in s..0, deriv (g_rev p₀ (x_rev r)) (y_rev p₀ r)) *
        fderiv ℝ (fun p ↦ g_rev p (x_rev s) (y_rev p₀ s)) p₀ dp) =
      fun s ↦ -(Real.exp (∫ r in (-s)..0, P r) * Q (-s)) := by
    ext s
    rw [hint_eq s, hQ_rev s]
    ring
  rw [hfun_eq] at hint_rev hderiv_rev
  have hmp : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
    Measure.measurePreserving_neg volume
  have hemb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (MeasurableEquiv.neg ℝ).measurableEmbedding
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ici 0 = Set.Iic 0 := by ext s; simp
  have hint_pos := ((hmp.integrableOn_comp_preimage hemb
    (f := fun t ↦ Real.exp (∫ r in t..0, P r) * Q t) (s := Set.Ici 0)).mp
      (by simpa [Function.comp_def, hpre] using hint_rev.neg))
  have hint_val : ∫ s in Set.Iic 0, -(Real.exp (∫ r in (-s)..0, P r) * Q (-s)) =
      -∫ t in Set.Ici 0, Real.exp (∫ r in t..0, P r) * Q t := by
    rw [integral_neg, ← hpre]
    exact congrArg Neg.neg (hmp.setIntegral_preimage_emb hemb
      (fun t ↦ Real.exp (∫ r in t..0, P r) * Q t) (Set.Ici 0))
  exact ⟨hint_pos, hderiv_rev.trans hint_val⟩

end

end Papers.arxiv_2112_00073
