module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Nunes da Silva, Keti Tenenblat,
   "Soliton Solutions to the Curve Shortening Flow on the 2-dimensional hyperbolic plane",
   arXiv:2101.07916, https://arxiv.org/abs/2101.07916. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07916.ReductionODE
public import Papers.arxiv_2101_07916.HyperbolicHorocycles
public import Papers.arxiv_2101_07916.SaddleAndSpacelike
public import Papers.arxiv_2101_07916.GaussBonnetEmbedded
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-!
# Asymptotic Curvature Convergence, Injectivity, and Closed Embeddedness

This module proves Lemma `coro1` (`soliton_v2.tex`, L831–L842) for maximal soliton ODE
solutions (`lemma_coro1_ode`) and global CSF soliton curves on `Hyp2` (`lemma_coro1_soliton`,
`lemma_coro1_soliton_hypSpace`), rules out anti-parallel self-intersection corners via time
reversal and Frenet congruence, derives global injectivity from the hyperbolic Gauss–Bonnet
theorem (`GaussBonnetEmbedded`), establishes properness (`(Y s).1 → +∞` at both ends) across all
causal types, and concludes closed topological embeddedness in both `Hyp2` and
`TauCeti.Mostow.HypSpace 1` (`closedEmbedding_of_global_soliton`).

## Main declarations

- `Papers.«arxiv-2101.07916».lemma_coro1_ode`,
  `Papers.«arxiv-2101.07916».lemma_coro1_soliton`,
  `Papers.«arxiv-2101.07916».lemma_coro1_soliton_hypSpace`: global domain `I = univ` and
  asymptotic geodesic curvature convergence to `{-1, 0, 1}` at `atBot` and `atTop`.
- `Papers.«arxiv-2101.07916».closedEmbedding_of_global_soliton`: every global regular
  arc-length CSF soliton on `ℝ` is a closed topological embedding into both `Hyp2` and
  `TauCeti.Mostow.HypSpace 1`.

## Source correspondence

- `soliton_v2.tex` (`arXiv:2101.07916v2`), Section 3 (Lemma 3.20 at L831–L842, injectivity and
  properness arguments of Theorem 2.3 at L875–L887).
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff InnerProductSpace Manifold

namespace Papers.arxiv_2101_07916

open TauCeti

public noncomputable section

/-! ### 1. Asymptotic Curvature Convergence (Lemma `coro1`) -/

private lemma max_sol {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I) : IsSolitonODESol a ψ I :=
  ((isMaximalSolitonODESol_def a ψ I).mp hψ).1

private lemma lorentzDet_sq_cases (A : TauCeti.Mostow.LorentzGroup 1) :
    lorentzDet A.toLinearEquiv.toLinearMap = 1 ∨
      lorentzDet A.toLinearEquiv.toLinearMap = -1 :=
  sq_eq_one_iff.mp (lorentzDet_sq_eq_one A.map_lorentzForm)

private lemma mem_union_three_timeRev {ψ : ℝ → ℝ × ℝ × ℝ}
    (h0 : ψ 0 ∈ invariantH ∪ invariantC ∪ invariantS) :
    solitonTimeRev ψ 0 ∈ invariantH ∪ invariantC ∪ invariantS := by
  rcases h0 with (hH | hC) | hS
  · left; left
    rw [mem_invariantH_iff] at hH ⊢
    simpa [solitonTimeRev_apply] using hH
  · left; right
    rw [mem_invariantC_iff] at hC ⊢
    refine ⟨fun hz ↦ ?_, by simpa [solitonTimeRev_apply] using hC.2.1,
      by simpa [solitonTimeRev_apply] using hC.2.2⟩
    have h1 := congrArg Prod.fst hz
    simp only [solitonTimeRev_apply, neg_zero, Prod.fst_zero] at h1
    linarith [hC.2.2]
  · right
    rw [mem_invariantS_iff] at hS ⊢
    simpa [solitonTimeRev_apply] using hS

private lemma isMaximalSolitonODESol_of_univ {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ}
    (hψ : IsSolitonODESol a ψ univ) : IsMaximalSolitonODESol a ψ univ :=
  (isMaximalSolitonODESol_def a ψ univ).mpr ⟨hψ, fun J _φ hφ hφ0 ↦ ⟨subset_univ J,
    ((isSolitonODESol_def a ψ J).mpr ⟨hφ.isOpen, hφ.convex, hφ.zero_mem,
      fun s _ ↦ hψ.hasDerivAt (mem_univ s)⟩).eqOn_of_eq_zero hφ hφ0⟩⟩

private lemma exists_tendsto_atTop_of_monotone_bdd {f : ℝ → ℝ} {T M : ℝ}
    (hm : MonotoneOn f (Ici T)) (hb : ∀ s ≥ T, f s ≤ M) :
    ∃ L : ℝ, Tendsto f atTop (𝓝 L) := by
  let g : ℝ → ℝ := fun t ↦ f (max T t)
  have hg_mono : Monotone g := fun x y hxy ↦
    hm (le_max_left T x) (le_max_left T y) (max_le_max le_rfl hxy)
  have hg_bdd : BddAbove (range g) := ⟨M, by rintro _ ⟨t, rfl⟩; exact hb _ (le_max_left T t)⟩
  refine ⟨⨆ t, g t, (tendsto_atTop_ciSup hg_mono hg_bdd).congr' ?_⟩
  filter_upwards [Ici_mem_atTop T] with t ht
  dsimp [g]; rw [max_eq_right ht]

private lemma exists_tendsto_atTop_of_antitone_bdd {f : ℝ → ℝ} {T M : ℝ}
    (ha : AntitoneOn f (Ici T)) (hb : ∀ s ≥ T, M ≤ f s) :
    ∃ L : ℝ, Tendsto f atTop (𝓝 L) := by
  obtain ⟨L, hL⟩ := exists_tendsto_atTop_of_monotone_bdd (f := fun s ↦ -f s) (T := T) (M := -M)
    (fun x hx y hy hxy ↦ neg_le_neg (ha hx hy hxy)) (fun s hs ↦ neg_le_neg (hb s hs))
  exact ⟨-L, by simpa using hL.neg⟩

private lemma coro1_atTop_aux {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ}
    (hψ : IsMaximalSolitonODESol a ψ univ) (h0 : ψ 0 ∈ invariantH ∪ invariantC ∪ invariantS) :
    ∃ c_pos ∈ ({-1, 0, 1} : Set ℝ), Tendsto (fun s ↦ a * (ψ s).2.1) atTop (𝓝 c_pos) := by
  let hsol := max_sol hψ
  by_cases htriv : IsTrivialSolitonODESol ψ univ
  · obtain ⟨b, hb⟩ := (isTrivialSolitonODESol_def ψ univ).mp htriv
    rcases (lemma_l1_trivial_iff ha hψ h0).mp hb with
      ⟨_, _, ⟨rfl, _⟩ | ⟨hb_pm, rfl, _⟩⟩
    · refine ⟨0, by simp, tendsto_const_nhds.congr fun s ↦ by
        rw [hb s (mem_univ s), mul_zero]⟩
    · refine ⟨b, ?_, tendsto_const_nhds.congr fun s ↦ by
        rw [hb s (mem_univ s), one_mul]⟩
      rcases hb_pm with rfl | rfl <;> simp
  · have hτ_bdd : ∃ M : ℝ, ∀ s : ℝ, |(ψ s).2.1| ≤ M := by
      rcases h0 with hHC | hS
      · exact tau_bounded_of_mem_HC ha hψ hHC
      · obtain ⟨M, hM⟩ := lemma_ld6_tau_bounded ha hψ hS htriv
        exact ⟨M, fun s ↦ hM s (mem_univ s)⟩
    have hcrit_fin : {s : ℝ | deriv (fun r ↦ (ψ r).2.1) s = 0}.Finite := by
      rcases h0 with hHC | hS
      · exact tau_crit_finite_of_mem_HC ha hψ hHC
      · have h := lemma_ld2a_crit_finite ha hψ hS htriv
        rwa [show {s ∈ (univ : Set ℝ) | deriv (fun r ↦ (ψ r).2.1) s = 0} =
            {s : ℝ | deriv (fun r ↦ (ψ r).2.1) s = 0} by ext; simp] at h
    obtain ⟨M, hM⟩ := hτ_bdd
    obtain ⟨B, hB⟩ := hcrit_fin.bddAbove
    let T₀ : ℝ := B + 1
    have hnz : ∀ s ∈ Ici T₀, deriv (fun r ↦ (ψ r).2.1) s ≠ 0 := fun s hs hds ↦ by
      have hsB : s ≤ B := hB hds
      linarith [mem_Ici.mp hs]
    have hτ'_cont : ContinuousOn (fun s ↦ deriv (fun r ↦ (ψ r).2.1) s) (Ici T₀) := by
      have heq : deriv (fun r ↦ (ψ r).2.1) = fun r ↦ a * (ψ r).2.1 * (ψ r).2.2 + (ψ r).1 :=
        funext fun r ↦ (hsol.hasDerivAt_tau (mem_univ r)).deriv
      rw [heq]
      have hc : Continuous ψ := continuousOn_univ.mp hsol.continuousOn
      exact ((((continuous_const.mul ((continuous_fst.comp continuous_snd).comp hc)).mul
        ((continuous_snd.comp continuous_snd).comp hc)).add
        (continuous_fst.comp hc))).continuousOn
    have hsign : (∀ s ∈ Ici T₀, 0 < deriv (fun r ↦ (ψ r).2.1) s) ∨
        (∀ s ∈ Ici T₀, deriv (fun r ↦ (ψ r).2.1) s < 0) := by
      by_contra hnot
      push Not at hnot
      obtain ⟨⟨s₁, hs₁, h1⟩, ⟨s₂, hs₂, h2⟩⟩ := hnot
      have h1' : deriv (fun r ↦ (ψ r).2.1) s₁ < 0 :=
        lt_of_le_of_ne h1 (hnz s₁ hs₁)
      have h2' : 0 < deriv (fun r ↦ (ψ r).2.1) s₂ :=
        lt_of_le_of_ne h2 (hnz s₂ hs₂).symm
      obtain ⟨c, hc, hcz⟩ := (convex_Ici T₀).isPreconnected.intermediate_value hs₁ hs₂
        hτ'_cont ⟨h1'.le, h2'.le⟩
      exact hnz c hc hcz
    obtain ⟨τ_lim, hτ_lim⟩ : ∃ τ_lim : ℝ, Tendsto (fun s ↦ (ψ s).2.1) atTop (𝓝 τ_lim) := by
      have hτ_cont : ContinuousOn (fun s ↦ (ψ s).2.1) (Ici T₀) :=
        ((continuous_fst.comp continuous_snd).comp_continuousOn
          hsol.continuousOn).mono (subset_univ _)
      rcases hsign with hp | hn
      · refine exists_tendsto_atTop_of_monotone_bdd
          (monotoneOn_of_deriv_nonneg (convex_Ici T₀) hτ_cont
            (fun s _ ↦ (hsol.hasDerivAt_tau (mem_univ s)).differentiableAt.differentiableWithinAt)
            fun s hs ↦ (hp s (interior_subset hs)).le)
          fun s _ ↦ (abs_le.mp (hM s)).2
      · refine exists_tendsto_atTop_of_antitone_bdd (M := -M)
          (antitoneOn_of_deriv_nonpos (convex_Ici T₀) hτ_cont
            (fun s _ ↦ (hsol.hasDerivAt_tau (mem_univ s)).differentiableAt.differentiableWithinAt)
            fun s hs ↦ (hn s (interior_subset hs)).le)
          fun s _ ↦ (abs_le.mp (hM s)).1
    let c_pos : ℝ := a * τ_lim
    have hc_tend : Tendsto (fun s ↦ a * (ψ s).2.1) atTop (𝓝 c_pos) :=
      tendsto_const_nhds.mul hτ_lim
    by_cases hc0 : c_pos = 0
    · exact ⟨c_pos, by simp [hc0], hc_tend⟩
    · have hτ0 : τ_lim ≠ 0 := fun hz ↦ hc0 (by simp [c_pos, hz])
      have hhalf_pos : 0 < |τ_lim| / 2 := half_pos (abs_pos.mpr hτ0)
      obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hτ_lim (|τ_lim| / 2) hhalf_pos
      let σ : ℝ := if 0 < τ_lim then 1 else -1
      have hσ_sq : σ * σ = 1 := by by_cases h : 0 < τ_lim <;> simp [σ, h]
      have hστ_pos : ∀ s ≥ T₁, |τ_lim| / 2 < σ * (ψ s).2.1 := fun s hs ↦ by
        have hd := hT₁ s hs
        rw [Real.dist_eq, abs_lt] at hd
        by_cases h : 0 < τ_lim
        · rw [abs_of_pos h] at hd ⊢; simp only [σ, h, ↓reduceIte, one_mul]; linarith [hd.1]
        · have hneg : τ_lim < 0 := lt_of_le_of_ne (not_lt.mp h) hτ0
          rw [abs_of_neg hneg] at hd ⊢; simp only [σ, h, ↓reduceIte, neg_one_mul]; linarith [hd.2]
      have hα_div : Tendsto (fun s ↦ |(ψ s).1|) atTop atTop := by
        let F : ℝ → ℝ := fun r ↦ σ * (ψ r).1 - (|τ_lim| / 2) * r
        have hFd : ∀ r, HasDerivAt F (σ * (ψ r).2.1 - |τ_lim| / 2) r := fun r ↦
          (((hsol.hasDerivAt_alpha (mem_univ r)).const_mul σ).sub
            ((hasDerivAt_id' r).const_mul (|τ_lim| / 2))).congr_deriv (by ring)
        have hmono : MonotoneOn F (Ici T₁) :=
          monotoneOn_of_deriv_nonneg (convex_Ici T₁)
            (fun r _ ↦ (hFd r).continuousAt.continuousWithinAt)
            (fun r _ ↦ (hFd r).differentiableAt.differentiableWithinAt)
            fun r hr ↦ by rw [(hFd r).deriv]; linarith [hστ_pos r (interior_subset hr)]
        have hbound : ∀ s ≥ T₁, (|τ_lim| / 2) * s + F T₁ ≤ |(ψ s).1| := fun s hs ↦ by
          have hle := hmono le_rfl hs hs
          have hσα : σ * (ψ s).1 ≤ |(ψ s).1| := by
            by_cases h : 0 < τ_lim
            · simp only [σ, h, ↓reduceIte, one_mul]; exact le_abs_self _
            · simp only [σ, h, ↓reduceIte, neg_one_mul]; exact neg_le_abs _
          dsimp [F] at hle ⊢; linarith
        exact tendsto_atTop_mono' atTop (eventually_ge_atTop T₁ |>.mono hbound)
          (tendsto_atTop_add_const_right atTop (F T₁) (tendsto_id.const_mul_atTop hhalf_pos))
      have hratio : Tendsto (fun s ↦ (ψ s).2.2 / (ψ s).1) atTop (𝓝 (-c_pos)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        let F : ℝ → ℝ := fun r ↦ (ψ r).2.2 + c_pos * (ψ r).1
        have hFd : ∀ r, HasDerivAt F ((c_pos - a * (ψ r).2.1) * (ψ r).2.1) r := fun r ↦
          ((hsol.hasDerivAt_eta (mem_univ r)).add
            ((hsol.hasDerivAt_alpha (mem_univ r)).const_mul c_pos)).congr_deriv (by ring)
        obtain ⟨T₂', hT₂'⟩ := Metric.tendsto_atTop.mp hc_tend (ε / 4) (by positivity)
        let T₂ : ℝ := max T₁ T₂'
        have hF_bd : ∀ s ≥ T₂, |F s - F T₂| ≤ (ε / 4) * (|(ψ s).1| + |(ψ T₂).1|) := by
          intro s hs
          have h_err : ∀ r ∈ Icc T₂ s, |c_pos - a * (ψ r).2.1| ≤ ε / 4 := fun r hr ↦ by
            have hd := hT₂' r ((le_max_right T₁ T₂').trans hr.1)
            rw [Real.dist_eq, abs_sub_comm] at hd; exact hd.le
          let G₁ : ℝ → ℝ := fun r ↦ F r - (ε / 4) * (σ * (ψ r).1)
          let G₂ : ℝ → ℝ := fun r ↦ F r + (ε / 4) * (σ * (ψ r).1)
          have hG₁d : ∀ r, HasDerivAt G₁
              (((c_pos - a * (ψ r).2.1) * σ - ε / 4) * (σ * (ψ r).2.1)) r := fun r ↦ by
            have hd := (hFd r).sub
              (((hsol.hasDerivAt_alpha (mem_univ r)).const_mul σ).const_mul (ε / 4))
            refine hd.congr_deriv ?_
            calc (c_pos - a * (ψ r).2.1) * (ψ r).2.1 - ε / 4 * (σ * (ψ r).2.1)
                = (c_pos - a * (ψ r).2.1) * ((σ * σ) * (ψ r).2.1) -
                    ε / 4 * (σ * (ψ r).2.1) := by rw [hσ_sq, one_mul]
              _ = ((c_pos - a * (ψ r).2.1) * σ - ε / 4) * (σ * (ψ r).2.1) := by ring
          have hG₂d : ∀ r, HasDerivAt G₂
              (((c_pos - a * (ψ r).2.1) * σ + ε / 4) * (σ * (ψ r).2.1)) r := fun r ↦ by
            have hd := (hFd r).add
              (((hsol.hasDerivAt_alpha (mem_univ r)).const_mul σ).const_mul (ε / 4))
            refine hd.congr_deriv ?_
            calc (c_pos - a * (ψ r).2.1) * (ψ r).2.1 + ε / 4 * (σ * (ψ r).2.1)
                = (c_pos - a * (ψ r).2.1) * ((σ * σ) * (ψ r).2.1) +
                    ε / 4 * (σ * (ψ r).2.1) := by rw [hσ_sq, one_mul]
              _ = ((c_pos - a * (ψ r).2.1) * σ + ε / 4) * (σ * (ψ r).2.1) := by ring
          have hbd_prod : ∀ r ∈ Icc T₂ s, |(c_pos - a * (ψ r).2.1) * σ| ≤ ε / 4 := fun r hr ↦ by
            have hσ_abs : |σ| = 1 := by by_cases h : 0 < τ_lim <;> simp [σ, h]
            rw [abs_mul, hσ_abs, mul_one]; exact h_err r hr
          have hG₁ : AntitoneOn G₁ (Icc T₂ s) := antitoneOn_of_deriv_nonpos (convex_Icc T₂ s)
            (fun r _ ↦ (hG₁d r).continuousAt.continuousWithinAt)
            (fun r _ ↦ (hG₁d r).differentiableAt.differentiableWithinAt) fun r hr ↦ by
              have hrI := interior_subset hr
              rw [(hG₁d r).deriv]
              have hτp : 0 ≤ σ * (ψ r).2.1 :=
                (hστ_pos r ((le_max_left T₁ T₂').trans hrI.1)).le.trans' hhalf_pos.le
              exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(abs_le.mp (hbd_prod r hrI)).2])
                hτp
          have hG₂ : MonotoneOn G₂ (Icc T₂ s) := monotoneOn_of_deriv_nonneg (convex_Icc T₂ s)
            (fun r _ ↦ (hG₂d r).continuousAt.continuousWithinAt)
            (fun r _ ↦ (hG₂d r).differentiableAt.differentiableWithinAt) fun r hr ↦ by
              have hrI := interior_subset hr
              rw [(hG₂d r).deriv]
              have hτp : 0 ≤ σ * (ψ r).2.1 :=
                (hστ_pos r ((le_max_left T₁ T₂').trans hrI.1)).le.trans' hhalf_pos.le
              exact mul_nonneg (by linarith [(abs_le.mp (hbd_prod r hrI)).1]) hτp
          have h1 := hG₁ ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
          have h2 := hG₂ ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
          dsimp [G₁, G₂] at h1 h2
          have hσα_abs : |σ * (ψ s).1 - σ * (ψ T₂).1| ≤ |(ψ s).1| + |(ψ T₂).1| := by
            rw [← mul_sub, abs_mul, show |σ| = 1 by by_cases h : 0 < τ_lim <;> simp [σ, h], one_mul]
            exact abs_sub _ _
          have hle_diff : σ * (ψ s).1 - σ * (ψ T₂).1 ≤ |(ψ s).1| + |(ψ T₂).1| :=
            (abs_le.mp hσα_abs).2
          have hge_diff : -(|(ψ s).1| + |(ψ T₂).1|) ≤ σ * (ψ s).1 - σ * (ψ T₂).1 :=
            (abs_le.mp hσα_abs).1
          have hmul1 : (ε / 4) * (σ * (ψ s).1 - σ * (ψ T₂).1) ≤
              (ε / 4) * (|(ψ s).1| + |(ψ T₂).1|) :=
            mul_le_mul_of_nonneg_left hle_diff (by positivity)
          have hmul2 : (ε / 4) * (-(|(ψ s).1| + |(ψ T₂).1|)) ≤
              (ε / 4) * (σ * (ψ s).1 - σ * (ψ T₂).1) :=
            mul_le_mul_of_nonneg_left hge_diff (by positivity)
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        let M_α : ℝ := max (2 * |(ψ T₂).1| + 1) (4 * |F T₂| / ε + 1)
        obtain ⟨T₃, hT₃⟩ := eventually_atTop.mp (tendsto_atTop.mp hα_div M_α)
        refine ⟨max T₂ T₃, fun s hs ↦ ?_⟩
        have hs₂ : T₂ ≤ s := (le_max_left T₂ T₃).trans hs
        have hs₃ : T₃ ≤ s := (le_max_right T₂ T₃).trans hs
        have hbig : M_α ≤ |(ψ s).1| := hT₃ s hs₃
        have hpos_α : 0 < |(ψ s).1| := by
          have : 1 ≤ M_α := le_trans (by linarith [abs_nonneg (ψ T₂).1] : 1 ≤ 2 * |(ψ T₂).1| + 1)
            (le_max_left _ _)
          linarith
        have hα_ne : (ψ s).1 ≠ 0 := abs_pos.mp hpos_α
        rw [Real.dist_eq, sub_neg_eq_add,
          show (ψ s).2.2 / (ψ s).1 + c_pos = (F s - F T₂) / (ψ s).1 + F T₂ / (ψ s).1 by
            dsimp [F]; field_simp [hα_ne]; ring]
        refine (abs_add_le _ _).trans_lt ?_
        rw [abs_div, abs_div]
        have hterm1 : |F s - F T₂| / |(ψ s).1| ≤ 3 * ε / 8 := by
          have h1 := div_le_div_of_nonneg_right (hF_bd s hs₂) hpos_α.le
          have h2 : |(ψ T₂).1| / |(ψ s).1| ≤ 1 / 2 := by
            rw [div_le_iff₀ hpos_α]
            have := (le_max_left (2 * |(ψ T₂).1| + 1) (4 * |F T₂| / ε + 1)).trans hbig
            linarith
          calc |F s - F T₂| / |(ψ s).1|
              ≤ (ε / 4) * (|(ψ s).1| + |(ψ T₂).1|) / |(ψ s).1| := h1
            _ = (ε / 4) * (1 + |(ψ T₂).1| / |(ψ s).1|) := by field_simp [hpos_α.ne']
            _ ≤ (ε / 4) * (1 + 1 / 2) := by gcongr
            _ = 3 * ε / 8 := by ring
        have hterm2 : |F T₂| / |(ψ s).1| < ε / 4 := by
          rw [div_lt_iff₀ hpos_α]
          have h1 : 4 * |F T₂| / ε < |(ψ s).1| := by
            have := (le_max_right (2 * |(ψ T₂).1| + 1) (4 * |F T₂| / ε + 1)).trans hbig
            linarith
          have h2 := mul_lt_mul_of_pos_left h1 (by positivity : 0 < ε / 4)
          have h3 : ε / 4 * (4 * |F T₂| / ε) = |F T₂| := by field_simp [hε.ne']
          linarith
        linarith
      let δ : ℝ := -(ψ 0).1 ^ 2 + (ψ 0).2.1 ^ 2 + (ψ 0).2.2 ^ 2
      have hsq_tend1 : Tendsto (fun s ↦ ((ψ s).2.2 / (ψ s).1) ^ 2) atTop (𝓝 (c_pos ^ 2)) := by
        simpa using hratio.pow 2
      have hsq_tend2 : Tendsto (fun s ↦ ((ψ s).2.2 / (ψ s).1) ^ 2) atTop (𝓝 1) := by
        have hnum : Tendsto (fun s ↦ δ - (ψ s).2.1 ^ 2) atTop (𝓝 (δ - τ_lim ^ 2)) :=
          tendsto_const_nhds.sub (hτ_lim.pow 2)
        have hden : Tendsto (fun s ↦ (ψ s).1 ^ 2) atTop atTop := by
          have h := (tendsto_pow_atTop (two_ne_zero : 2 ≠ 0)).comp hα_div
          simpa [Function.comp_def, sq_abs] using h
        have hdiv : Tendsto (fun s ↦ 1 + (δ - (ψ s).2.1 ^ 2) / (ψ s).1 ^ 2) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (hnum.div_atTop hden)
        rw [add_zero] at hdiv
        refine hdiv.congr' ?_
        filter_upwards [tendsto_atTop.mp hα_div 1] with s hs
        have hα_ne : (ψ s).1 ≠ 0 := by intro h0'; rw [h0', abs_zero] at hs; linarith
        have hq := hsol.quad_invariant (mem_univ s)
        dsimp [δ]
        rw [div_pow]
        field_simp [hα_ne]
        linarith
      have hcsq : c_pos ^ 2 = 1 := tendsto_nhds_unique hsq_tend1 hsq_tend2
      rcases sq_eq_one_iff.mp hcsq with h1 | hm1
      · exact ⟨1, by simp, h1 ▸ hc_tend⟩
      · exact ⟨-1, by simp, hm1 ▸ hc_tend⟩

/-- **Lemma `coro1` (ODE version, `soliton_v2.tex`, L831–L842)**:
every maximal solution `ψ(s) = (α(s), τ(s), η(s))` of `\eqref{s1}` (`a > 0`) starting in
`H ∪ C ∪ S` is globally defined on `ℝ` (`I = univ`), and `k(s) = a τ(s)` converges to an element of
`{-1, 0, 1}` as `s → -∞` and as `s → +∞`. -/
theorem lemma_coro1_ode {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantH ∪ invariantC ∪ invariantS) :
    I = univ ∧
      (∃ c_neg ∈ ({-1, 0, 1} : Set ℝ), Tendsto (fun s ↦ a * (ψ s).2.1) atBot (𝓝 c_neg)) ∧
      (∃ c_pos ∈ ({-1, 0, 1} : Set ℝ), Tendsto (fun s ↦ a * (ψ s).2.1) atTop (𝓝 c_pos)) := by
  have hI : I = univ := by
    rcases h0 with hHC | hS
    · exact lemma_lb8_global ha hψ hHC
    · exact lemma_ld7_global ha hψ hS
  subst hI
  obtain ⟨c_pos, hc_pos, ht_pos⟩ := coro1_atTop_aux ha hψ h0
  have hrev_max : IsMaximalSolitonODESol a (solitonTimeRev ψ) univ := by
    simpa using hψ.timeRev
  obtain ⟨c_rev, hc_rev, ht_rev⟩ := coro1_atTop_aux ha hrev_max (mem_union_three_timeRev h0)
  have ht_neg : Tendsto (fun s ↦ a * (ψ s).2.1) atBot (𝓝 (-c_rev)) := by
    have h1 := (ht_rev.neg).comp tendsto_neg_atBot_atTop
    refine h1.congr fun s ↦ ?_
    simp [solitonTimeRev_apply]
  have hc_neg : -c_rev ∈ ({-1, 0, 1} : Set ℝ) := by
    rcases hc_rev with h1 | h2 | h3
    · rw [h1]; simp
    · rw [h2]; simp
    · simp only [Set.mem_singleton_iff] at h3
      rw [h3]; simp
  exact ⟨rfl, ⟨-c_rev, hc_neg, ht_neg⟩, ⟨c_pos, hc_pos, ht_pos⟩⟩

/-- **Lemma `coro1` (soliton curve version, `soliton_v2.tex`, L831–L842)**:
for any global regular arc-length CSF soliton `X : ℝ → Hyp2`, its geodesic curvature
`geodesicCurv X` converges to constants in `{-1, 0, 1}` as `s → -∞` and as `s → +∞`. -/
theorem lemma_coro1_soliton {X : ℝ → Hyp2} (hX : IsArcLengthCurve X univ)
    (hsol : IsCSFSoliton X univ) :
    (∃ c_neg ∈ ({-1, 0, 1} : Set ℝ), Tendsto (geodesicCurv X) atBot (𝓝 c_neg)) ∧
      (∃ c_pos ∈ ({-1, 0, 1} : Set ℝ), Tendsto (geodesicCurv X) atTop (𝓝 c_pos)) := by
  obtain ⟨v, hv_ne, hv⟩ := (soliton_iff_exists_vec hX).mp hsol
  obtain ⟨A, a, i, ha, hAv⟩ := exists_lorentzGroup_canonVec_of_ne_zero hv_ne
  let d := lorentzDet A.toLinearEquiv.toLinearMap
  have hd_sq : d = 1 ∨ d = -1 := lorentzDet_sq_cases A
  obtain ⟨hY_arc, hTY, _, hkY⟩ := hX.comp_lorentzGroup_gen A
  let Y : ℝ → Hyp2 := fun s ↦ hyperboloidMapLorentz A (X s)
  let ψ : ℝ → ℝ × ℝ × ℝ := frameProjCurve Y (canonVec i)
  have hk_Y_eq : ∀ s : ℝ, geodesicCurv Y s = a * (ψ s).2.1 := fun s ↦ by
    dsimp [ψ]
    rw [frameProjCurve_snd_fst, ← smul_eq_mul, ← map_smul, ← hAv, hTY s (mem_univ s),
      map_smul, smul_eq_mul, A.map_lorentzForm, hv s (mem_univ s), hkY s (mem_univ s)]
  have hψ_sol : IsSolitonODESol a ψ univ :=
    ((prop_p1_iff hY_arc (mem_univ 0) a i).mp fun s _ ↦ hk_Y_eq s).1
  have hψ_0 : ψ 0 ∈ invariantH ∪ invariantC ∪ invariantS := by
    have hs := frameProjCurve_canonVec_mem_invariantSet hY_arc (mem_univ 0) i
    fin_cases i
    · exact Or.inl (Or.inl (invariantSet_zero ▸ hs))
    · exact Or.inl (Or.inr (invariantSet_one ▸ hs))
    · exact Or.inr (invariantSet_two ▸ hs)
  obtain ⟨_, ⟨c_neg, hc_neg, ht_neg⟩, ⟨c_pos, hc_pos, ht_pos⟩⟩ :=
    lemma_coro1_ode ha (isMaximalSolitonODESol_of_univ hψ_sol) hψ_0
  have hk_X_eq : ∀ s : ℝ, geodesicCurv X s = d * (a * (ψ s).2.1) := fun s ↦ by
    rw [← hk_Y_eq s, hkY s (mem_univ s), ← mul_assoc]
    rcases hd_sq with h | h <;> simp [d, h]
  have hmem_mul : ∀ c ∈ ({-1, 0, 1} : Set ℝ), d * c ∈ ({-1, 0, 1} : Set ℝ) := by
    intro c hc
    rcases hd_sq with hd | hd <;> rcases hc with rfl | rfl | rfl <;> simp [hd]
  refine ⟨⟨d * c_neg, hmem_mul c_neg hc_neg, (ht_neg.const_mul d).congr fun s ↦ (hk_X_eq s).symm⟩,
    ⟨d * c_pos, hmem_mul c_pos hc_pos, (ht_pos.const_mul d).congr fun s ↦ (hk_X_eq s).symm⟩⟩

/-- Intrinsic Riemannian manifold counterpart of `lemma_coro1_soliton` using
`TauCeti.Manifold.geodesicCurvature` on `TauCeti.Mostow.HypSpace 1`. -/
theorem lemma_coro1_soliton_hypSpace {X : ℝ → Hyp2} (hX : IsArcLengthCurve X univ)
    (hsol : IsCSFSoliton X univ) :
    (∃ c_neg ∈ ({-1, 0, 1} : Set ℝ),
      Tendsto (fun s ↦ TauCeti.Manifold.geodesicCurvature (I := 𝓡 2)
        (fun r ↦ hyp2EquivHypSpace (X r)) (hypSpaceNormal X) s) atBot (𝓝 c_neg)) ∧
    (∃ c_pos ∈ ({-1, 0, 1} : Set ℝ),
      Tendsto (fun s ↦ TauCeti.Manifold.geodesicCurvature (I := 𝓡 2)
        (fun r ↦ hyp2EquivHypSpace (X r)) (hypSpaceNormal X) s) atTop (𝓝 c_pos)) := by
  obtain ⟨⟨c_neg, hc_neg, ht_neg⟩, ⟨c_pos, hc_pos, ht_pos⟩⟩ := lemma_coro1_soliton hX hsol
  have heq : ∀ s, geodesicCurv X s =
      TauCeti.Manifold.geodesicCurvature (I := 𝓡 2)
        (fun r ↦ hyp2EquivHypSpace (X r)) (hypSpaceNormal X) s :=
    fun s ↦ geodesicCurv_eq_manifold_geodesicCurvature hX (mem_univ s)
  exact ⟨⟨c_neg, hc_neg, ht_neg.congr heq⟩, ⟨c_pos, hc_pos, ht_pos.congr heq⟩⟩

/-! ### 2. Curve Time-Reversal, Geodesics, and Global Injectivity -/

private lemma isArcLengthCurve_reflect_time {X : ℝ → Hyp2} (hX : IsArcLengthCurve X univ) (M : ℝ) :
    let Z := fun s ↦ X (M - s)
    IsArcLengthCurve Z univ ∧
      (∀ s : ℝ, tangentVec Z s = -tangentVec X (M - s)) ∧
      (∀ s : ℝ, normalVec Z s = -normalVec X (M - s)) ∧
      (∀ s : ℝ, geodesicCurv Z s = -geodesicCurv X (M - s)) := by
  intro Z
  have hZc2 : ContDiffOn ℝ 2 (fun s ↦ (Z s : Minkowski3)) univ :=
    hX.contDiffOn.comp (contDiff_const.sub contDiff_id).contDiffOn fun _ h ↦ h
  have hT : ∀ s : ℝ, tangentVec Z s = -tangentVec X (M - s) := fun s ↦ by
    rw [tangentVec_def]
    have hd := (hX.hasDerivAt_val (mem_univ (M - s))).scomp s ((hasDerivAt_id' s).const_sub M)
    rw [neg_one_smul] at hd
    exact hd.deriv
  have hZarc : IsArcLengthCurve Z univ := by
    rw [isArcLengthCurve_def]
    exact ⟨isOpen_univ, convex_univ, ⟨0, mem_univ 0⟩, hZc2, fun s _ ↦ by
      rw [← tangentVec_def, hT s, map_neg, map_neg, neg_apply, neg_neg]
      exact hX.lorentzForm_tangentVec_self (mem_univ _)⟩
  have hN : ∀ s : ℝ, normalVec Z s = -normalVec X (M - s) := fun s ↦ by
    rw [normalVec_def, normalVec_def, hT s,
      ← neg_one_smul ℝ (tangentVec X (M - s)),
      TauCeti.Hyperboloid.lorentzCross_smul_right, neg_one_smul]
  have hk : ∀ s : ℝ, geodesicCurv Z s = -geodesicCurv X (M - s) := fun s ↦ by
    have heq : tangentVec Z = fun r ↦ -tangentVec X (M - r) := funext hT
    have hdT : HasDerivAt (tangentVec Z) (deriv (tangentVec X) (M - s)) s := by
      rw [heq]
      have hd := ((hX.hasDerivAt_tangentVec (mem_univ (M - s))).scomp s
        ((hasDerivAt_id' s).const_sub M)).neg
      rw [neg_one_smul, neg_neg] at hd
      exact hd
    rw [geodesicCurv_def, hdT.deriv, hN s, map_neg, geodesicCurv_def]
  exact ⟨hZarc, hT, hN, hk⟩

private lemma lorentzGroup_eq_one_of_fix_frame {B : TauCeti.Mostow.LorentzGroup 1}
    (hdet : lorentzDet B.toLinearEquiv.toLinearMap = 1) {p : Hyp2} {t : Minkowski3}
    (htt : TauCeti.lorentzForm t t = 1) (hpt : TauCeti.lorentzForm (p : Minkowski3) t = 0)
    (hBp : B (p : Minkowski3) = (p : Minkowski3)) (hBt : B t = t) (z : Minkowski3) :
    B z = z := by
  let n := TauCeti.Hyperboloid.lorentzCross (p : Minkowski3) t
  have hBn : B n = n := by
    have hc := lorentzCross_map_of_preserves_lorentzForm B.map_lorentzForm (p : Minkowski3) t
    rw [hBp, hBt, hdet, one_smul] at hc
    exact hc.symm
  have hdec := decompose_lorentz_frame
    (TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one p) htt hpt z
  conv_lhs => rw [hdec]
  change B ((_ • (p : Minkowski3)) + (_ • t) + (_ • n)) = _
  simp only [map_add, map_smul, hBp, hBt, hBn]
  exact hdec.symm

private lemma ode_second_order_exp {x y : ℝ → ℝ}
    (hx : ∀ s, HasDerivAt x (y s) s) (hy : ∀ s, HasDerivAt y (x s) s) (s : ℝ) :
    x s + y s = (x 0 + y 0) * Real.exp s ∧ x s - y s = (x 0 - y 0) * Real.exp (-s) := by
  let g₁ : ℝ → ℝ := fun r ↦ (x r + y r) * Real.exp (-r)
  have hg₁ : ∀ r, HasDerivAt g₁ 0 r := fun r ↦
    (((hx r).add (hy r)).mul ((hasDerivAt_id' r).neg.exp)).congr_deriv (by simp; ring)
  have hc₁ : g₁ s = g₁ 0 :=
    is_const_of_deriv_eq_zero (fun r ↦ (hg₁ r).differentiableAt) (fun r ↦ (hg₁ r).deriv) s 0
  have h₁ : x s + y s = (x 0 + y 0) * Real.exp s := by
    have hmul := congrArg (· * Real.exp s) hc₁
    dsimp [g₁] at hmul
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one,
      neg_zero, Real.exp_zero, mul_one] at hmul
    exact hmul
  let g₂ : ℝ → ℝ := fun r ↦ (x r - y r) * Real.exp r
  have hg₂ : ∀ r, HasDerivAt g₂ 0 r := fun r ↦
    (((hx r).sub (hy r)).mul (Real.hasDerivAt_exp r)).congr_deriv (by simp; ring)
  have hc₂ : g₂ s = g₂ 0 :=
    is_const_of_deriv_eq_zero (fun r ↦ (hg₂ r).differentiableAt) (fun r ↦ (hg₂ r).deriv) s 0
  have h₂ : x s - y s = (x 0 - y 0) * Real.exp (-s) := by
    have hmul := congrArg (· * Real.exp (-s)) hc₂
    dsimp [g₂] at hmul
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel] at hmul
    simp only [Real.exp_zero, mul_one] at hmul
    exact hmul
  exact ⟨h₁, h₂⟩

private lemma geodesic_injective_and_proper {Y : ℝ → Hyp2} (hY : IsArcLengthCurve Y univ)
    (hk0 : ∀ s : ℝ, geodesicCurv Y s = 0) :
    Function.Injective Y ∧
      Tendsto (fun s ↦ (Y s : Minkowski3).1) atTop atTop ∧
      Tendsto (fun s ↦ (Y s : Minkowski3).1) atBot atTop := by
  have hT_d : ∀ s : ℝ, HasDerivAt (tangentVec Y) (Y s : Minkowski3) s := fun s ↦ by
    have hd := hY.hasDerivAt_tangentVec (mem_univ s)
    rw [frenet_tangent_deriv hY (mem_univ s), hk0 s, zero_smul, zero_add] at hd
    exact hd
  let u : ℝ → ℝ := fun s ↦ TauCeti.lorentzForm (Y s : Minkowski3) (tangentVec Y 0)
  let u₁ : ℝ → ℝ := fun s ↦ TauCeti.lorentzForm (tangentVec Y s) (tangentVec Y 0)
  have hu_d : ∀ s : ℝ, HasDerivAt u (u₁ s) s := fun s ↦ by
    simpa [u, u₁] using hasDerivAt_lorentzForm (hY.hasDerivAt_val (mem_univ s))
      (hasDerivAt_const s (tangentVec Y 0))
  have hu₁_d : ∀ s : ℝ, HasDerivAt u₁ (u s) s := fun s ↦ by
    simpa [u, u₁] using hasDerivAt_lorentzForm (hT_d s) (hasDerivAt_const s (tangentVec Y 0))
  have hu0 : u 0 = 0 := hY.lorentzForm_self_tangentVec (mem_univ 0)
  have hu₁0 : u₁ 0 = 1 := hY.lorentzForm_tangentVec_self (mem_univ 0)
  have hu_eq : ∀ s : ℝ, u s = (Real.exp s - Real.exp (-s)) / 2 := fun s ↦ by
    obtain ⟨h1, h2⟩ := ode_second_order_exp hu_d hu₁_d s
    rw [hu0, hu₁0] at h1 h2; linarith
  have hu_strict : StrictMono u := fun x y hxy ↦ by
    rw [hu_eq x, hu_eq y]
    linarith [Real.exp_strictMono hxy, Real.exp_strictMono (neg_lt_neg hxy)]
  have hinj : Function.Injective Y := fun s₁ s₂ hs ↦
    hu_strict.injective (by dsimp [u]; rw [hs])
  let v : ℝ → ℝ := fun s ↦ -TauCeti.lorentzForm (Y s : Minkowski3) (Y 0 : Minkowski3)
  let v₁ : ℝ → ℝ := fun s ↦ -TauCeti.lorentzForm (tangentVec Y s) (Y 0 : Minkowski3)
  have hv_d : ∀ s : ℝ, HasDerivAt v (v₁ s) s := fun s ↦ by
    have hd := (hasDerivAt_lorentzForm (hY.hasDerivAt_val (mem_univ s))
      (hasDerivAt_const s (Y 0 : Minkowski3))).const_mul (-1)
    exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by
      dsimp [v]; ring)).congr_deriv (by simp [v₁])
  have hv₁_d : ∀ s : ℝ, HasDerivAt v₁ (v s) s := fun s ↦ by
    have hd := (hasDerivAt_lorentzForm (hT_d s)
      (hasDerivAt_const s (Y 0 : Minkowski3))).const_mul (-1)
    exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by
      dsimp [v₁]; ring)).congr_deriv (by simp [v])
  have hv0 : v 0 = 1 := by
    dsimp [v]; rw [TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one (Y 0), neg_neg]
  have hv₁0 : v₁ 0 = 0 := by
    dsimp [v₁]; rw [TauCeti.lorentzForm_comm, hY.lorentzForm_self_tangentVec (mem_univ 0), neg_zero]
  have hv_eq : ∀ s : ℝ, v s = (Real.exp s + Real.exp (-s)) / 2 := fun s ↦ by
    obtain ⟨h1, h2⟩ := ode_second_order_exp hv_d hv₁_d s
    rw [hv0, hv₁0] at h1 h2; linarith
  let C₀ : ℝ := (Y 0 : Minkowski3).1 + ‖(Y 0 : Minkowski3).2‖
  have hC₀_pos : 0 < C₀ := by
    have h1 := hyp2_fst_ge_one (Y 0)
    have h2 : 0 ≤ ‖(Y 0 : Minkowski3).2‖ := norm_nonneg _
    linarith
  have hv_le : ∀ s : ℝ, (Real.exp s + Real.exp (-s)) / 2 ≤ C₀ * (Y s : Minkowski3).1 := fun s ↦ by
    rw [← hv_eq s]
    dsimp [v]; rw [TauCeti.lorentzForm_apply]
    have hcs : -⟪(Y s : Minkowski3).2, (Y 0 : Minkowski3).2⟫_ℝ ≤
        ‖(Y s : Minkowski3).2‖ * ‖(Y 0 : Minkowski3).2‖ := by
      linarith [neg_abs_le ⟪(Y s : Minkowski3).2, (Y 0 : Minkowski3).2⟫_ℝ,
        abs_real_inner_le_norm (Y s : Minkowski3).2 (Y 0 : Minkowski3).2]
    have hnorm_le : ‖(Y s : Minkowski3).2‖ ≤ (Y s : Minkowski3).1 := by
      have hself := TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one (Y s)
      rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq] at hself
      have hpos := (TauCeti.mem_hyperboloid.mp (Y s).2).1
      nlinarith [norm_nonneg (Y s : Minkowski3).2]
    have hmul := mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg (Y 0 : Minkowski3).2)
    dsimp [C₀]; linarith
  have hdiv_bound : ∀ s : ℝ,
      ((Real.exp s + Real.exp (-s)) / 2) / C₀ ≤ (Y s : Minkowski3).1 := fun s ↦
    (div_le_iff₀ hC₀_pos).mpr (by linarith [hv_le s])
  have htop : Tendsto (fun s ↦ (Y s : Minkowski3).1) atTop atTop := by
    refine tendsto_atTop_mono hdiv_bound (tendsto_atTop.mpr fun b ↦ ?_)
    obtain ⟨R, hR⟩ := eventually_atTop.mp (tendsto_atTop.mp Real.tendsto_exp_atTop (2 * C₀ * b))
    refine eventually_atTop.mpr ⟨R, fun s hs ↦ ?_⟩
    have hpos_e := Real.exp_pos (-s)
    rw [le_div_iff₀ hC₀_pos, le_div_iff₀ two_pos]
    linarith [hR s hs]
  have hbot : Tendsto (fun s ↦ (Y s : Minkowski3).1) atBot atTop := by
    refine tendsto_atTop_mono hdiv_bound (tendsto_atTop.mpr fun b ↦ ?_)
    obtain ⟨R, hR⟩ := eventually_atBot.mp
      (tendsto_atTop.mp (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop) (2 * C₀ * b))
    refine eventually_atBot.mpr ⟨R, fun s hs ↦ ?_⟩
    have hpos_e := Real.exp_pos s
    rw [le_div_iff₀ hC₀_pos, le_div_iff₀ two_pos]
    dsimp only [Function.comp_def] at hR
    linarith [hR s hs]
  exact ⟨hinj, htop, hbot⟩

private lemma exists_local_injOn_of_arcLength {Y : ℝ → Hyp2}
    (hY : IsArcLengthCurve Y univ) (s₀ : ℝ) :
    ∃ δ > 0, InjOn Y (Ioo (s₀ - δ) (s₀ + δ)) := by
  have hT_unit := hY.lorentzForm_tangentVec_self (mem_univ s₀)
  rw [lorentzForm_minkowski3] at hT_unit
  have hT_cont : Continuous (tangentVec Y) :=
    continuousOn_univ.mp hY.contDiffOn_tangentVec.continuousOn
  have hcoord : ∀ k : Fin 2, (tangentVec Y s₀).2 k ≠ 0 →
      ∃ δ > 0, InjOn Y (Ioo (s₀ - δ) (s₀ + δ)) := by
    intro k hk
    let f : ℝ → ℝ := fun r ↦ (Y r : Minkowski3).2 k
    let f' : ℝ → ℝ := fun r ↦ (tangentVec Y r).2 k
    have hf_d : ∀ r, HasDerivAt f (f' r) r := fun r ↦ by
      have h := hasDerivAt_minkowski3_iff.mp (hY.hasDerivAt_val (mem_univ r))
      fin_cases k
      · exact h.2.1
      · exact h.2.2
    have hf'_cont : Continuous f' :=
      ((EuclideanSpace.proj k).continuous.comp continuous_snd).comp hT_cont
    rcases lt_or_gt_of_ne hk with hneg | hpos
    · obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hf'_cont.continuousAt
        (-f' s₀ / 2) (by linarith)
      refine ⟨δ, hδ, fun u hu v hv huv ↦ ?_⟩
      have hanti : StrictAntiOn f (Ioo (s₀ - δ) (s₀ + δ)) :=
        strictAntiOn_of_deriv_neg (convex_Ioo _ _)
          (fun r _ ↦ (hf_d r).continuousAt.continuousWithinAt) fun r hr ↦ by
            have hrio := interior_subset hr
            rw [(hf_d r).deriv]
            have hdist : dist r s₀ < δ := by
              rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hrio.1], by linarith [hrio.2]⟩
            have hd := Real.dist_eq (f' r) (f' s₀) ▸ hball hdist
            linarith [(abs_lt.mp hd).2]
      exact hanti.injOn hu hv (by dsimp [f]; rw [huv])
    · obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hf'_cont.continuousAt
        (f' s₀ / 2) (by linarith)
      refine ⟨δ, hδ, fun u hu v hv huv ↦ ?_⟩
      have hmono : StrictMonoOn f (Ioo (s₀ - δ) (s₀ + δ)) :=
        strictMonoOn_of_deriv_pos (convex_Ioo _ _)
          (fun r _ ↦ (hf_d r).continuousAt.continuousWithinAt) fun r hr ↦ by
            have hrio := interior_subset hr
            rw [(hf_d r).deriv]
            have hdist : dist r s₀ < δ := by
              rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hrio.1], by linarith [hrio.2]⟩
            have hd := Real.dist_eq (f' r) (f' s₀) ▸ hball hdist
            linarith [(abs_lt.mp hd).1]
      exact hmono.injOn hu hv (by dsimp [f]; rw [huv])
  by_cases h0 : (tangentVec Y s₀).2 0 = 0
  · refine hcoord 1 fun h1 ↦ ?_
    rw [h0, h1] at hT_unit
    nlinarith [sq_nonneg (tangentVec Y s₀).1]
  · exact hcoord 0 h0

private lemma tangent_nonantiparallel_at_self_intersection {Y : ℝ → Hyp2}
    (hY : IsArcLengthCurve Y univ) (a : ℝ) (i : Fin 3)
    (hk : ∀ s : ℝ, geodesicCurv Y s = a * (frameProjCurve Y (canonVec i) s).2.1)
    {s₁ s₂ : ℝ} (hclosed : Y s₁ = Y s₂) :
    ∀ c : ℝ, c ≤ 0 → tangentVec Y s₂ ≠ c • tangentVec Y s₁ := by
  intro c hc heq
  have hsq : c ^ 2 = 1 := by
    have h1 := hY.lorentzForm_tangentVec_self (mem_univ s₂)
    rw [heq, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
      hY.lorentzForm_tangentVec_self (mem_univ s₁)] at h1
    linarith
  have hcm1 : c = -1 := (sq_eq_one_iff.mp hsq).resolve_left (by linarith)
  subst hcm1
  rw [neg_one_smul] at heq
  let M : ℝ := s₁ + s₂
  let Z : ℝ → Hyp2 := fun s ↦ Y (M - s)
  obtain ⟨hZ_arc, hTZ, hNZ, hkZ⟩ := isArcLengthCurve_reflect_time hY M
  have hk_Z : ∀ s : ℝ, geodesicCurv Z s = a * (frameProjCurve Z (canonVec i) s).2.1 := fun s ↦ by
    rw [hkZ s, hk (M - s), frameProjCurve_snd_fst, frameProjCurve_snd_fst, hTZ s,
      map_neg, neg_apply, mul_neg]
  let ψY := frameProjCurve Y (canonVec i)
  let ψZ := frameProjCurve Z (canonVec i)
  have hψY_sol : IsSolitonODESol a ψY univ :=
    ((prop_p1_iff hY (mem_univ 0) a i).mp fun s _ ↦ hk s).1
  have hψZ_sol : IsSolitonODESol a ψZ univ :=
    ((prop_p1_iff hZ_arc (mem_univ 0) a i).mp fun s _ ↦ hk_Z s).1
  have hZs₁ : Z s₁ = Y s₁ := by dsimp [Z, M]; rw [add_sub_cancel_left, hclosed.symm]
  have hTZs₁ : tangentVec Z s₁ = tangentVec Y s₁ := by
    rw [hTZ s₁]; dsimp [M]; rw [add_sub_cancel_left, heq, neg_neg]
  have hNZs₁ : normalVec Z s₁ = normalVec Y s₁ := by
    rw [normalVec_def, normalVec_def, hZs₁, hTZs₁]
  have hψ_match : ψZ s₁ = ψY s₁ := by
    dsimp [ψZ, ψY]
    rw [frameProjCurve_def, frameProjCurve_def, hZs₁, hTZs₁, hNZs₁]
  have hψY_sh : IsSolitonODESol a (fun r ↦ ψY (r + s₁)) univ := by
    simpa using hψY_sol.shift (mem_univ s₁)
  have hψZ_sh : IsSolitonODESol a (fun r ↦ ψZ (r + s₁)) univ := by
    simpa using hψZ_sol.shift (mem_univ s₁)
  have hψ_eq : ∀ s : ℝ, ψZ s = ψY s := fun s ↦ by
    have heq' := hψY_sh.eqOn_of_eq_zero hψZ_sh (by simpa using hψ_match) (mem_univ (s - s₁))
    simpa [sub_add_cancel] using heq'
  have hk_eq : ∀ s : ℝ, geodesicCurv Z s = geodesicCurv Y s := fun s ↦ by
    rw [hk_Z s, hk s]
    exact congrArg (fun q : ℝ × ℝ × ℝ ↦ a * q.2.1) (hψ_eq s)
  obtain ⟨B, hdetB, hB⟩ :=
    exists_lorentzGroup_det_one_of_geodesicCurv_eq hY hZ_arc (mem_univ s₁) (fun s _ ↦ hk_eq s)
  have hBZ_T : ∀ s : ℝ, tangentVec Z s = B (tangentVec Y s) := fun s ↦ by
    have hcomp := (hY.comp_lorentzGroup B hdetB).2.1 s (mem_univ s)
    have hZ_eq_fun : (fun r ↦ hyperboloidMapLorentz B (Y r)) = Z :=
      funext fun r ↦ (hB r (mem_univ r)).symm
    rwa [hZ_eq_fun] at hcomp
  have hBp : B (Y s₁ : Minkowski3) = (Y s₁ : Minkowski3) := by
    have h := congrArg Subtype.val (hB s₁ (mem_univ s₁))
    rw [coe_hyperboloidMapLorentz] at h
    exact h.symm.trans (congrArg Subtype.val hZs₁)
  have hBt : B (tangentVec Y s₁) = tangentVec Y s₁ := by
    rw [← hBZ_T s₁, hTZs₁]
  have hB_id : ∀ z : Minkowski3, B z = z :=
    lorentzGroup_eq_one_of_fix_frame hdetB
      (hY.lorentzForm_tangentVec_self (mem_univ s₁))
      (hY.lorentzForm_self_tangentVec (mem_univ s₁)) hBp hBt
  let m : ℝ := (s₁ + s₂) / 2
  have hZm : tangentVec Z m = tangentVec Y m := by
    rw [hBZ_T m, hB_id]
  have hm_eq : M - m = m := by dsimp [M, m]; ring
  rw [hTZ m, hm_eq] at hZm
  have hT_zero : tangentVec Y m = 0 := by
    have h2 : (2 : ℝ) • tangentVec Y m = 0 := by
      rw [two_smul]
      conv_lhs => rhs; rw [← hZm]
      exact add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hunit := hY.lorentzForm_tangentVec_self (mem_univ m)
  simp [hT_zero] at hunit

private lemma injective_of_canonical_soliton {Y : ℝ → Hyp2}
    (hY : IsArcLengthCurve Y univ) {a : ℝ} (ha : 0 < a) (i : Fin 3)
    (hk : ∀ s : ℝ, geodesicCurv Y s = a * (frameProjCurve Y (canonVec i) s).2.1) :
    Function.Injective Y := by
  let ψ := frameProjCurve Y (canonVec i)
  have hψ_sol : IsSolitonODESol a ψ univ :=
    ((prop_p1_iff hY (mem_univ 0) a i).mp fun s _ ↦ hk s).1
  have hψ_max : IsMaximalSolitonODESol a ψ univ := isMaximalSolitonODESol_of_univ hψ_sol
  have h0_set : ψ 0 ∈ invariantSet i := frameProjCurve_canonVec_mem_invariantSet hY (mem_univ 0) i
  have h0_union : ψ 0 ∈ invariantH ∪ invariantC ∪ invariantS := by
    fin_cases i
    · exact Or.inl (Or.inl (invariantSet_zero ▸ h0_set))
    · exact Or.inl (Or.inr (invariantSet_one ▸ h0_set))
    · exact Or.inr (invariantSet_two ▸ h0_set)
  by_cases htriv : IsTrivialSolitonODESol ψ univ
  · obtain ⟨b, hb⟩ := (isTrivialSolitonODESol_def ψ univ).mp htriv
    rcases (lemma_l1_trivial_iff ha hψ_max h0_union).mp hb with
      ⟨_, _, ⟨rfl, _⟩ | ⟨hb_pm, rfl, hlin⟩⟩
    · exact (geodesic_injective_and_proper hY fun s ↦ by
        rw [hk s, hb s (mem_univ s), mul_zero]).1
    · intro s₁ s₂ hs
      have hα := congrArg (fun p : Hyp2 ↦ TauCeti.lorentzForm (p : Minkowski3) (canonVec i)) hs
      rw [← frameProjCurve_fst Y (canonVec i) s₁, ← frameProjCurve_fst Y (canonVec i) s₂] at hα
      have h1 := congrArg Prod.fst (hlin s₁)
      have h2 := congrArg Prod.fst (hlin s₂)
      rw [h1, h2] at hα
      rcases hb_pm with rfl | rfl <;> linarith
  · have hsplit : ∃ sBar : ℝ,
        InjOn Y (Iic sBar) ∧ InjOn Y (Ici sBar) := by
      have hinj_α : ∀ {K : Set ℝ},
          (StrictAntiOn (fun s ↦ (ψ s).1) K ∨ StrictMonoOn (fun s ↦ (ψ s).1) K) →
          InjOn Y K := fun hstr x hx y hy hxy ↦
        (hstr.elim (fun ha_ ↦ ha_.injOn) (fun hm_ ↦ hm_.injOn)) hx hy (by
          dsimp [ψ]; rw [frameProjCurve_fst, frameProjCurve_fst, hxy])
      rcases h0_union with hHC | _
      · obtain ⟨sBar, _, hL, hR⟩ := lemma_l2_alpha_monotone_intervals hψ_max hHC
        simp only [univ_inter] at hL hR
        exact ⟨sBar, hinj_α hL, hinj_α hR⟩
      · obtain ⟨sBar, _, hL, hR⟩ := lemma_ld2_monotone_split hψ_max htriv
        simp only [univ_inter] at hL hR
        exact ⟨sBar, hinj_α (hL.elim (fun h ↦ Or.inr h.2) (fun h ↦ Or.inl h.2)),
          hinj_α (hR.elim (fun h ↦ Or.inr h.2) (fun h ↦ Or.inl h.2))⟩
    obtain ⟨sBar, hinjL, hinjR⟩ := hsplit
    obtain ⟨δ, hδ, hloc⟩ := exists_local_injOn_of_arcLength hY sBar
    by_contra hnot_inj
    rw [Function.Injective] at hnot_inj
    push Not at hnot_inj
    obtain ⟨a₀', b₀', heq0, hne0⟩ := hnot_inj
    obtain ⟨a₀, b₀, hab₀, hYab₀⟩ : ∃ u v : ℝ, u < v ∧ Y u = Y v := by
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · exact ⟨a₀', b₀', hlt, heq0⟩
      · exact ⟨b₀', a₀', hgt, heq0.symm⟩
    have ha₀_lt : a₀ < sBar := by
      by_contra hle
      exact hab₀.ne (hinjR (not_lt.mp hle) (hab₀.le.trans' (not_lt.mp hle)) hYab₀)
    have hb₀_gt : sBar < b₀ := by
      by_contra hle
      exact hab₀.ne (hinjL (hab₀.le.trans (not_lt.mp hle)) (not_lt.mp hle) hYab₀)
    let K : Set (ℝ × ℝ) :=
      {p : ℝ × ℝ | p.1 ∈ Icc a₀ sBar} ∩ {p : ℝ × ℝ | p.2 ∈ Icc sBar b₀} ∩
        {p : ℝ × ℝ | δ ≤ p.2 - p.1} ∩ {p : ℝ × ℝ | Y p.1 = Y p.2}
    have hY_cont : Continuous Y := Continuous.subtype_mk
      (continuous_iff_continuousAt.mpr fun s ↦ (hY.hasDerivAt_val (mem_univ s)).continuousAt) _
    have hK_closed : IsClosed K := by
      have h1 : IsClosed {p : ℝ × ℝ | p.1 ∈ Icc a₀ sBar} := isClosed_Icc.preimage continuous_fst
      have h2 : IsClosed {p : ℝ × ℝ | p.2 ∈ Icc sBar b₀} := isClosed_Icc.preimage continuous_snd
      have h3 : IsClosed {p : ℝ × ℝ | δ ≤ p.2 - p.1} :=
        isClosed_Ici.preimage (continuous_snd.sub continuous_fst)
      have h4 : IsClosed {p : ℝ × ℝ | Y p.1 = Y p.2} :=
        isClosed_eq (hY_cont.comp continuous_fst) (hY_cont.comp continuous_snd)
      exact ((h1.inter h2).inter h3).inter h4
    have hK_comp : IsCompact K :=
      (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hK_closed
        fun _ hp ↦ ⟨hp.1.1.1, hp.1.1.2⟩
    have hmem_K : ∀ u v : ℝ, u ∈ Icc a₀ sBar → v ∈ Icc sBar b₀ → u < v → Y u = Y v →
        (u, v) ∈ K := fun u v hu hv huv hYuv ↦ by
      refine ⟨⟨⟨hu, hv⟩, ?_⟩, hYuv⟩
      by_contra hlt_δ
      change ¬ δ ≤ v - u at hlt_δ
      rw [not_le] at hlt_δ
      have hu_oo : u ∈ Ioo (sBar - δ) (sBar + δ) :=
        ⟨by linarith [hv.1], by linarith [hu.2]⟩
      have hv_oo : v ∈ Ioo (sBar - δ) (sBar + δ) :=
        ⟨by linarith [hv.1], by linarith [hu.2]⟩
      exact huv.ne (hloc hu_oo hv_oo hYuv)
    have hK_ne : K.Nonempty := ⟨(a₀, b₀),
      hmem_K a₀ b₀ ⟨le_rfl, ha₀_lt.le⟩ ⟨hb₀_gt.le, le_rfl⟩ hab₀ hYab₀⟩
    obtain ⟨⟨s₁, s₂⟩, hs₁₂_mem, hs₁₂_min⟩ := hK_comp.exists_isMinOn hK_ne
      (continuous_snd.sub continuous_fst).continuousOn
    have hs₁₂_lt : s₁ < s₂ := by
      have hle_δ : δ ≤ s₂ - s₁ := hs₁₂_mem.1.2
      linarith
    have hIco_inj : InjOn Y (Ico s₁ s₂) := by
      intro u hu v hv huv
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hu_lt : u < sBar := by
          by_contra hge
          exact hlt.ne (hinjR (not_lt.mp hge) (hlt.le.trans' (not_lt.mp hge)) huv)
        have hv_gt : sBar < v := by
          by_contra hle
          exact hlt.ne (hinjL (hlt.le.trans (not_lt.mp hle)) (not_lt.mp hle) huv)
        have huv_mem : (u, v) ∈ K := hmem_K u v
          ⟨hs₁₂_mem.1.1.1.1.trans hu.1, hu_lt.le⟩
          ⟨hv_gt.le, hv.2.le.trans hs₁₂_mem.1.1.2.2⟩ hlt huv
        have hmin := hs₁₂_min huv_mem
        dsimp at hmin
        linarith [hu.1, hv.2]
      · have hv_lt : v < sBar := by
          by_contra hge
          exact hgt.ne (hinjR (not_lt.mp hge) (hgt.le.trans' (not_lt.mp hge)) huv.symm)
        have hu_gt : sBar < u := by
          by_contra hle
          exact hgt.ne (hinjL (hgt.le.trans (not_lt.mp hle)) (not_lt.mp hle) huv.symm)
        have hvu_mem : (v, u) ∈ K := hmem_K v u
          ⟨hs₁₂_mem.1.1.1.1.trans hv.1, hv_lt.le⟩
          ⟨hu_gt.le, hu.2.le.trans hs₁₂_mem.1.1.2.2⟩ hgt huv.symm
        have hmin := hs₁₂_min hvu_mem
        dsimp at hmin
        linarith [hv.1, hu.2]
    have hcorner := tangent_nonantiparallel_at_self_intersection hY a i hk hs₁₂_mem.2
    have hne_int := (integral_geodesicCurv_ne_zero_of_simple_corner_loop hY (mem_univ s₁)
      (mem_univ s₂) hs₁₂_lt hs₁₂_mem.2 hIco_inj hcorner).2
    have hint_zero : ∫ s in s₁..s₂, geodesicCurv Y s = 0 := by
      have heq : (∫ s in s₁..s₂, geodesicCurv Y s) =
          ∫ s in s₁..s₂, a * (ψ s).2.1 :=
        intervalIntegral.integral_congr fun s _ ↦ hk s
      rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ a * (ψ s).1)
        (fun s _ ↦ (hψ_sol.hasDerivAt_alpha (mem_univ s)).const_mul a)
        ((continuous_const.mul ((continuous_fst.comp continuous_snd).comp
          (continuousOn_univ.mp hψ_sol.continuousOn))).intervalIntegrable s₁ s₂)]
      have hα_eq : (ψ s₂).1 = (ψ s₁).1 := by
        dsimp [ψ]; rw [frameProjCurve_fst, frameProjCurve_fst, hs₁₂_mem.2]
      rw [hα_eq, sub_self]
    exact hne_int hint_zero

/-! ### 3. Properness and Closed Embeddedness of Global Solitons -/

private lemma abs_normalVec_fst_le {Y : ℝ → Hyp2} (hY : IsArcLengthCurve Y univ) (s : ℝ) :
    |(normalVec Y s).1| ≤ (Y s : Minkowski3).1 := by
  let p := (Y s : Minkowski3)
  let n := normalVec Y s
  have hpp := TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one (Y s)
  have hnn := hY.lorentzForm_normalVec_self (mem_univ s)
  have hpn := lorentzForm_self_normalVec Y s
  rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq] at hpp hnn
  rw [TauCeti.lorentzForm_apply] at hpn
  have hcs : ⟪p.2, n.2⟫_ℝ ^ 2 ≤ ‖p.2‖ ^ 2 * ‖n.2‖ ^ 2 := by
    have h := abs_real_inner_le_norm p.2 n.2
    rw [← sq_abs ⟪p.2, n.2⟫_ℝ, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hsq : n.1 ^ 2 ≤ p.1 ^ 2 := by
    have hpn_eq : ⟪p.2, n.2⟫_ℝ = p.1 * n.1 := by linarith
    rw [hpn_eq] at hcs
    have hp2 : ‖p.2‖ ^ 2 = p.1 ^ 2 - 1 := by linarith
    have hn2 : ‖n.2‖ ^ 2 = n.1 ^ 2 + 1 := by linarith
    rw [hp2, hn2] at hcs
    nlinarith
  exact abs_le_of_sq_le_sq hsq (le_trans zero_le_one (hyp2_fst_ge_one (Y s)))

private lemma tendsto_fst_atTop_of_geodesicCurv_tendsto_zero_atTop {Y : ℝ → Hyp2}
    (hY : IsArcLengthCurve Y univ) (hk0 : Tendsto (geodesicCurv Y) atTop (𝓝 0)) :
    Tendsto (fun s ↦ (Y s : Minkowski3).1) atTop atTop := by
  let h : ℝ → ℝ := fun s ↦ (Y s : Minkowski3).1
  let h' : ℝ → ℝ := fun s ↦ (tangentVec Y s).1
  have hh : ∀ s, HasDerivAt h (h' s) s := fun s ↦
    (hasDerivAt_minkowski3_iff.mp (hY.hasDerivAt_val (mem_univ s))).1
  have hh' : ∀ s, HasDerivAt h' (geodesicCurv Y s * (normalVec Y s).1 + h s) s := fun s ↦ by
    have hd := (hasDerivAt_minkowski3_iff.mp (hY.hasDerivAt_tangentVec (mem_univ s))).1
    rw [frenet_tangent_deriv hY (mem_univ s)] at hd
    simpa [h, h'] using hd
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hk0 (1 / 2) (by norm_num)
  have hderiv2 : ∀ s ≥ T, 1 / 2 ≤ geodesicCurv Y s * (normalVec Y s).1 + h s := fun s hs ↦ by
    have h1 := hT s hs
    rw [Real.dist_eq, sub_zero, abs_lt] at h1
    have h2 := abs_le.mp (abs_normalVec_fst_le hY s)
    have h3 : 1 ≤ h s := hyp2_fst_ge_one (Y s)
    nlinarith
  let g₁ : ℝ → ℝ := fun s ↦ h' s - (1 / 2) * s
  have hg₁ : ∀ s, HasDerivAt g₁ (geodesicCurv Y s * (normalVec Y s).1 + h s - 1 / 2) s :=
    fun s ↦ ((hh' s).sub ((hasDerivAt_id' s).const_mul (1 / 2))).congr_deriv (by ring)
  have hmono_h' : MonotoneOn g₁ (Ici T) :=
    monotoneOn_of_deriv_nonneg (convex_Ici T)
      (fun s _ ↦ (hg₁ s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hg₁ s).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by rw [(hg₁ s).deriv]; linarith [hderiv2 s (interior_subset hs)]
  let T₁ : ℝ := max T (T + 2 * (1 - h' T))
  have hT₁_ge : T ≤ T₁ := le_max_left _ _
  have hh'_ge : ∀ s ≥ T₁, 1 ≤ h' s := fun s hs ↦ by
    have hle := hmono_h' le_rfl (hT₁_ge.trans hs) (hT₁_ge.trans hs)
    dsimp [g₁] at hle
    have : T + 2 * (1 - h' T) ≤ s := (le_max_right _ _).trans hs
    linarith
  let g₂ : ℝ → ℝ := fun s ↦ h s - s
  have hg₂ : ∀ s, HasDerivAt g₂ (h' s - 1) s := fun s ↦ (hh s).sub (hasDerivAt_id' s)
  have hmono_h : MonotoneOn g₂ (Ici T₁) :=
    monotoneOn_of_deriv_nonneg (convex_Ici T₁)
      (fun s _ ↦ (hg₂ s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hg₂ s).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by rw [(hg₂ s).deriv]; linarith [hh'_ge s (interior_subset hs)]
  refine tendsto_atTop_mono' atTop
    (eventually_ge_atTop T₁ |>.mono fun s hs ↦ by
      have hle := hmono_h le_rfl hs hs; dsimp [g₂] at hle
      exact show s + (h T₁ - T₁) ≤ h s by linarith)
    (tendsto_atTop_add_const_right atTop (h T₁ - T₁) tendsto_id)

private lemma tendsto_fst_atTop_of_canonical_soliton {Y : ℝ → Hyp2}
    (hY : IsArcLengthCurve Y univ) {a : ℝ} (ha : 0 < a) (i : Fin 3)
    (hk : ∀ s : ℝ, geodesicCurv Y s = a * (frameProjCurve Y (canonVec i) s).2.1) :
    Tendsto (fun s ↦ (Y s : Minkowski3).1) atTop atTop ∧
      Tendsto (fun s ↦ (Y s : Minkowski3).1) atBot atTop := by
  let ψ := frameProjCurve Y (canonVec i)
  have hψ_sol : IsSolitonODESol a ψ univ :=
    ((prop_p1_iff hY (mem_univ 0) a i).mp fun s _ ↦ hk s).1
  have hψ_max : IsMaximalSolitonODESol a ψ univ := isMaximalSolitonODESol_of_univ hψ_sol
  have h0_set : ψ 0 ∈ invariantSet i := frameProjCurve_canonVec_mem_invariantSet hY (mem_univ 0) i
  have h0_union : ψ 0 ∈ invariantH ∪ invariantC ∪ invariantS := by
    fin_cases i
    · exact Or.inl (Or.inl (invariantSet_zero ▸ h0_set))
    · exact Or.inl (Or.inr (invariantSet_one ▸ h0_set))
    · exact Or.inr (invariantSet_two ▸ h0_set)
  have hbot_of_top : ∀ {Z : ℝ → Hyp2}, IsArcLengthCurve Z univ →
      Tendsto (geodesicCurv Z) atBot (𝓝 0) →
      Tendsto (fun s ↦ (Z s : Minkowski3).1) atBot atTop := fun {Z} hZ hkZ ↦ by
    obtain ⟨hZr_arc, _, _, hkZr⟩ := isArcLengthCurve_reflect_time hZ 0
    have hk_top : Tendsto (geodesicCurv fun s ↦ Z (0 - s)) atTop (𝓝 0) := by
      have h1 := (hkZ.comp tendsto_neg_atTop_atBot).neg
      rw [neg_zero] at h1
      refine h1.congr fun s ↦ ?_
      dsimp only [Function.comp_def]; rw [hkZr s, zero_sub]
    have ht := tendsto_fst_atTop_of_geodesicCurv_tendsto_zero_atTop hZr_arc hk_top
    simpa [zero_sub, Function.comp_def] using ht.comp tendsto_neg_atBot_atTop
  by_cases htriv : IsTrivialSolitonODESol ψ univ
  · obtain ⟨b, hb⟩ := (isTrivialSolitonODESol_def ψ univ).mp htriv
    rcases (lemma_l1_trivial_iff ha hψ_max h0_union).mp hb with
      ⟨_, hS_all, ⟨rfl, _⟩ | ⟨hb_pm, rfl, hlin⟩⟩
    · have hgp := geodesic_injective_and_proper hY fun s ↦ by
        rw [hk s, hb s (mem_univ s), mul_zero]
      exact ⟨hgp.2.1, hgp.2.2⟩
    · have hi2 : i = 2 := by
        fin_cases i
        · exfalso
          exact Set.disjoint_left.mp disjoint_invariantH_invariantS
            (invariantSet_zero ▸ h0_set) (hS_all 0)
        · exfalso
          exact Set.disjoint_left.mp disjoint_invariantC_invariantS
            (invariantSet_one ▸ h0_set) (hS_all 0)
        · rfl
      subst hi2
      have hle_fst : ∀ s : ℝ, |(ψ s).1| ≤ (Y s : Minkowski3).1 := fun s ↦ by
        have hself := TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one (Y s)
        rw [lorentzForm_minkowski3] at hself
        have hα : (ψ s).1 = (Y s : Minkowski3).2 1 := by
          dsimp [ψ]; rw [frameProjCurve_fst, canonVec_two, lorentzForm_hyp2_canonVec3]
        rw [hα]
        exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ((Y s : Minkowski3).2 0)])
          (le_trans zero_le_one (hyp2_fst_ge_one (Y s)))
      have hdiv_abs : Tendsto (fun s ↦ |(ψ s).1|) atTop atTop ∧
          Tendsto (fun s ↦ |(ψ s).1|) atBot atTop := by
        have heq : ∀ s, (ψ s).1 = b * s + (ψ 0).1 := fun s ↦ congrArg Prod.fst (hlin s)
        rcases hb_pm with rfl | rfl
        · constructor
          · refine tendsto_atTop_mono (fun s ↦ le_abs_self _) ?_
            exact (tendsto_atTop_add_const_right atTop (ψ 0).1
              (tendsto_id.const_mul_atTop one_pos)).congr fun s ↦ by simp [heq s]
          · refine tendsto_atTop_mono (fun s ↦ neg_le_abs _) ?_
            exact (tendsto_atTop_add_const_right atBot (-(ψ 0).1)
              tendsto_neg_atBot_atTop).congr fun s ↦ by simp [heq s]; ring
        · constructor
          · refine tendsto_atTop_mono (fun s ↦ neg_le_abs _) ?_
            exact (tendsto_atTop_add_const_right atTop (-(ψ 0).1) tendsto_id).congr
              fun s ↦ by simp [heq s]; ring
          · refine tendsto_atTop_mono (fun s ↦ le_abs_self _) ?_
            exact (tendsto_atTop_add_const_right atBot (ψ 0).1
              tendsto_neg_atBot_atTop).congr fun s ↦ by simp [heq s]
      exact ⟨tendsto_atTop_mono hle_fst hdiv_abs.1, tendsto_atTop_mono hle_fst hdiv_abs.2⟩
  · fin_cases i
    · have h0H : ψ 0 ∈ invariantH := invariantSet_zero ▸ h0_set
      obtain ⟨s₀, ⟨hs₀, hτ0⟩, _⟩ := lemma_l4_unique_crit ha hψ_max h0H
      obtain ⟨hL, hR⟩ := lemma_l5_alpha_tendsto ha hψ_max (Or.inl h0H) ⟨s₀, hs₀, hτ0⟩
      rw [leftEndFilter_univ] at hL
      rw [rightEndFilter_univ] at hR
      have hα_eq : (fun s ↦ (ψ s).1) = fun s ↦ (Y s : Minkowski3).1 := funext fun s ↦ by
        dsimp [ψ]; rw [frameProjCurve_fst, canonVec_zero, (lorentzForm_hyp2_canonVec1 (Y s)).1]
      rw [hα_eq] at hL hR
      exact ⟨hR, hL⟩
    · have h0C : ψ 0 ∈ invariantC := invariantSet_one ▸ h0_set
      have hα_le : ∀ s : ℝ, (ψ s).1 / 2 ≤ (Y s : Minkowski3).1 := fun s ↦ by
        have hself := TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one (Y s)
        rw [lorentzForm_minkowski3] at hself
        have hpos := (TauCeti.mem_hyperboloid.mp (Y s).2).1
        have hα : (ψ s).1 = (Y s : Minkowski3).1 + (Y s : Minkowski3).2 0 := by
          dsimp [ψ]; rw [frameProjCurve_fst, canonVec_one, (lorentzForm_hyp2_canonVec2 (Y s)).1]
        nlinarith [sq_nonneg ((Y s : Minkowski3).2 1),
          show ((Y s : Minkowski3).2 0) ^ 2 ≤ (Y s : Minkowski3).1 ^ 2 by
            nlinarith [sq_nonneg ((Y s : Minkowski3).2 1)],
          show (Y s : Minkowski3).2 0 ≤ (Y s : Minkowski3).1 by
            nlinarith [sq_nonneg ((Y s : Minkowski3).2 1)]]
      have hinv_le : ∀ s : ℝ, 1 / (2 * (ψ s).1) ≤ (Y s : Minkowski3).1 := fun s ↦ by
        have hself := TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one (Y s)
        rw [lorentzForm_minkowski3] at hself
        have hα_pos : 0 < (ψ s).1 := by
          dsimp [ψ]; rw [frameProjCurve_fst, canonVec_one]
          exact (lorentzForm_hyp2_canonVec2 (Y s)).2
        have hpos := (TauCeti.mem_hyperboloid.mp (Y s).2).1
        have hα : (ψ s).1 = (Y s : Minkowski3).1 + (Y s : Minkowski3).2 0 := by
          dsimp [ψ]; rw [frameProjCurve_fst, canonVec_one, (lorentzForm_hyp2_canonVec2 (Y s)).1]
        have hprod : 1 ≤ (ψ s).1 * (2 * (Y s : Minkowski3).1) := by
          have h1 : 1 ≤ ((Y s : Minkowski3).1 + (Y s : Minkowski3).2 0) *
              ((Y s : Minkowski3).1 - (Y s : Minkowski3).2 0) := by
            nlinarith [sq_nonneg ((Y s : Minkowski3).2 1)]
          have h2 : (Y s : Minkowski3).1 - (Y s : Minkowski3).2 0 ≤ 2 * (Y s : Minkowski3).1 := by
            nlinarith [sq_nonneg ((Y s : Minkowski3).2 1)]
          rw [hα]
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (hα ▸ hα_pos.le))
        exact (div_le_iff₀ (by positivity)).mpr (by linarith)
      have ht_zero_fst : ∀ {F : Filter ℝ}, Tendsto ψ F (𝓝 (0, 0, 0)) →
          Tendsto (fun s ↦ (Y s : Minkowski3).1) F atTop := fun {F} ht ↦ by
        have hα0 : Tendsto (fun s ↦ (ψ s).1) F (𝓝 0) := (continuous_fst.tendsto _).comp ht
        have hnhds : Tendsto (fun s ↦ 2 * (ψ s).1) F (𝓝[>] 0) :=
          tendsto_nhdsWithin_iff.mpr ⟨by simpa using hα0.const_mul 2,
            Filter.Eventually.of_forall fun s ↦ by
              dsimp [ψ]; rw [frameProjCurve_fst, canonVec_one]
              exact mul_pos two_pos (lorentzForm_hyp2_canonVec2 (Y s)).2⟩
        exact tendsto_atTop_mono hinv_le (tendsto_inv_nhdsGT_zero.comp hnhds |>.congr fun s ↦ by
          simp [one_div])
      by_cases hcrit : ∃ s₀ : ℝ, (ψ s₀).2.1 = 0
      · obtain ⟨s₀, hs₀⟩ := hcrit
        obtain ⟨hL, hR⟩ := lemma_l5_alpha_tendsto ha hψ_max (Or.inr h0C) ⟨s₀, mem_univ s₀, hs₀⟩
        rw [leftEndFilter_univ] at hL
        rw [rightEndFilter_univ] at hR
        exact ⟨tendsto_atTop_mono hα_le
            ((hR.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr fun _ ↦ by ring),
          tendsto_atTop_mono hα_le
            ((hL.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr fun _ ↦ by ring)⟩
      · push Not at hcrit
        rcases lt_or_gt_of_ne (hcrit 0) with hneg0 | hpos0
        · have hneg : ∀ s ∈ (univ : Set ℝ), (ψ s).2.1 < 0 := fun s _ ↦ by
            by_contra hle; push Not at hle
            obtain ⟨c, _, hc⟩ := isPreconnected_univ.intermediate_value (mem_univ 0) (mem_univ s)
              (continuousOn_univ.mpr ((continuous_fst.comp continuous_snd).comp
                (continuousOn_univ.mp hψ_sol.continuousOn))) ⟨hneg0.le, hle⟩
            exact hcrit c hc
          obtain ⟨_, _, _, _, ht_bot, _, hα_left⟩ := lemma_l3_neg ha hψ_max h0C hneg
          rw [leftEndFilter_univ] at hα_left
          exact ⟨ht_zero_fst ht_bot, tendsto_atTop_mono hα_le
            ((hα_left.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr fun _ ↦ by ring)⟩
        · have hpos : ∀ s ∈ (univ : Set ℝ), 0 < (ψ s).2.1 := fun s _ ↦ by
            by_contra hle; push Not at hle
            obtain ⟨c, _, hc⟩ := isPreconnected_univ.intermediate_value (mem_univ s) (mem_univ 0)
              (continuousOn_univ.mpr ((continuous_fst.comp continuous_snd).comp
                (continuousOn_univ.mp hψ_sol.continuousOn))) ⟨hle, hpos0.le⟩
            exact hcrit c hc
          obtain ⟨_, _, _, _, ht_bot, _, hα_right⟩ := lemma_l3_pos ha hψ_max h0C hpos
          rw [rightEndFilter_univ] at hα_right
          exact ⟨tendsto_atTop_mono hα_le
              ((hα_right.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr fun _ ↦ by ring),
            ht_zero_fst ht_bot⟩
    · have h0S : ψ 0 ∈ invariantS := invariantSet_two ▸ h0_set
      have hle_fst : ∀ s : ℝ, |(ψ s).1| ≤ (Y s : Minkowski3).1 := fun s ↦ by
        have hself := TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one (Y s)
        rw [lorentzForm_minkowski3] at hself
        have hα : (ψ s).1 = (Y s : Minkowski3).2 1 := by
          dsimp [ψ]; rw [frameProjCurve_fst, canonVec_two, lorentzForm_hyp2_canonVec3]
        rw [hα]
        exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ((Y s : Minkowski3).2 0)])
          (le_trans zero_le_one (hyp2_fst_ge_one (Y s)))
      have htop : Tendsto (fun s ↦ (Y s : Minkowski3).1) atTop atTop := by
        by_cases hst : ψ 0 ∈ stableSet a saddlePos ∪ stableSet a saddleNeg
        · have hτ0 : Tendsto (fun s ↦ (ψ s).2.1) atTop (𝓝 0) := by
            rcases hst with hp | hn
            · exact (((continuous_fst.comp continuous_snd).tendsto _).comp
                ((hψ_max.mem_stableSet_iff h0S).mp hp).2).mono_right (by simp)
            · exact (((continuous_fst.comp continuous_snd).tendsto _).comp
                ((hψ_max.mem_stableSet_iff h0S).mp hn).2).mono_right (by simp)
          have hk_zero : Tendsto (geodesicCurv Y) atTop (𝓝 0) :=
            ((hτ0.const_mul a).mono_right (by rw [mul_zero])).congr fun s ↦ (hk s).symm
          exact tendsto_fst_atTop_of_geodesicCurv_tendsto_zero_atTop hY hk_zero
        · have hdiv := lemma_ld4_alpha_right ha hψ_max ⟨h0S, hst⟩ htriv
          rw [spacelikeRightFilter_univ] at hdiv
          exact tendsto_atTop_mono hle_fst hdiv
      have hbot : Tendsto (fun s ↦ (Y s : Minkowski3).1) atBot atTop := by
        by_cases hus : ψ 0 ∈ unstableSet a saddlePos ∪ unstableSet a saddleNeg
        · have hτ0 : Tendsto (fun s ↦ (ψ s).2.1) atBot (𝓝 0) := by
            rcases hus with hp | hn
            · exact (((continuous_fst.comp continuous_snd).tendsto _).comp
                ((hψ_max.mem_unstableSet_iff h0S).mp hp).2).mono_right (by simp)
            · exact (((continuous_fst.comp continuous_snd).tendsto _).comp
                ((hψ_max.mem_unstableSet_iff h0S).mp hn).2).mono_right (by simp)
          have hk_zero : Tendsto (geodesicCurv Y) atBot (𝓝 0) :=
            ((hτ0.const_mul a).mono_right (by rw [mul_zero])).congr fun s ↦ (hk s).symm
          exact hbot_of_top hY hk_zero
        · have hdiv := lemma_ld4_alpha_left ha hψ_max ⟨h0S, hus⟩ htriv
          rw [spacelikeLeftFilter_univ] at hdiv
          exact tendsto_atTop_mono hle_fst hdiv
      exact ⟨htop, hbot⟩

private lemma isClosedMap_of_tendsto_fst_atTop {Y : ℝ → Hyp2} (hcont : Continuous Y)
    (htop : Tendsto (fun s ↦ (Y s : Minkowski3).1) atTop atTop)
    (hbot : Tendsto (fun s ↦ (Y s : Minkowski3).1) atBot atTop) : IsClosedMap Y := by
  intro C hC
  rw [← closure_eq_iff_isClosed]
  refine subset_antisymm (fun p hp ↦ ?_) subset_closure
  obtain ⟨q, hq_mem, hq_tend⟩ := mem_closure_iff_seq_limit.mp hp
  choose s hsC hsq using hq_mem
  have hfst_tend : Tendsto (fun n ↦ (Y (s n) : Minkowski3).1) atTop (𝓝 (p : Minkowski3).1) :=
    (continuous_fst.comp continuous_subtype_val).continuousAt.tendsto.comp
      (hq_tend.congr fun n ↦ (hsq n).symm)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hfst_tend 1 one_pos
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (tendsto_atTop.mp htop ((p : Minkowski3).1 + 2))
  obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp (tendsto_atTop.mp hbot ((p : Minkowski3).1 + 2))
  let R : ℝ := max (max R₁ (-R₂)) 0
  have hfreq : ∃ᶠ n in atTop, s (n + N) ∈ Icc (-R) R := by
    refine Frequently.of_forall fun n ↦ ?_
    have hn := hN (n + N) (Nat.le_add_left N n)
    rw [Real.dist_eq] at hn
    have hlt : (Y (s (n + N)) : Minkowski3).1 < (p : Minkowski3).1 + 2 := by
      linarith [(abs_lt.mp hn).2]
    refine ⟨?_, ?_⟩
    · by_contra hlt_R
      have hs_le : s (n + N) ≤ R₂ := by
        linarith [not_le.mp hlt_R, le_max_right R₁ (-R₂), le_max_left (max R₁ (-R₂)) 0]
      linarith [hR₂ _ hs_le]
    · by_contra hgt_R
      have hs_ge : R₁ ≤ s (n + N) := by
        linarith [not_le.mp hgt_R, le_max_left R₁ (-R₂), le_max_left (max R₁ (-R₂)) 0]
      linarith [hR₁ _ hs_ge]
  obtain ⟨s_lim, -, φ, hφ_mono, hφ_tend⟩ := isCompact_Icc.tendsto_subseq' hfreq
  have hs_lim_C : s_lim ∈ C :=
    hC.mem_of_tendsto hφ_tend (Filter.Eventually.of_forall fun k ↦ hsC _)
  have hY_lim : Tendsto (fun k ↦ Y (s (φ k + N))) atTop (𝓝 (Y s_lim)) :=
    hcont.continuousAt.tendsto.comp hφ_tend
  have hq_sub : Tendsto (fun k ↦ q (φ k + N)) atTop (𝓝 p) :=
    hq_tend.comp (tendsto_atTop.mpr fun M ↦
      (tendsto_atTop.mp hφ_mono.tendsto_atTop M).mono fun k hk ↦ hk.trans (Nat.le_add_right _ _))
  have heq_p : Y s_lim = p :=
    tendsto_nhds_unique hY_lim (hq_sub.congr fun k ↦ (hsq (φ k + N)).symm)
  exact ⟨s_lim, hs_lim_C, heq_p⟩

/-- Every global regular arc-length CSF soliton `X : ℝ → Hyp2` is a closed topological embedding
into `Hyp2` and (via `hyp2EquivHypSpace`) into `TauCeti.Mostow.HypSpace 1`. -/
theorem closedEmbedding_of_global_soliton {X : ℝ → Hyp2} (hX : IsArcLengthCurve X univ)
    (hsol : IsCSFSoliton X univ) :
    Topology.IsClosedEmbedding X ∧
      Topology.IsClosedEmbedding (fun s ↦ hyp2EquivHypSpace (X s)) := by
  obtain ⟨v, hv_ne, hv⟩ := (soliton_iff_exists_vec hX).mp hsol
  obtain ⟨A, a, i, ha, hAv⟩ := exists_lorentzGroup_canonVec_of_ne_zero hv_ne
  obtain ⟨hY_arc, hTY, _, hkY⟩ := hX.comp_lorentzGroup_gen A
  let Y : ℝ → Hyp2 := fun s ↦ hyperboloidMapLorentz A (X s)
  have hk_Y : ∀ s : ℝ, geodesicCurv Y s = a * (frameProjCurve Y (canonVec i) s).2.1 := fun s ↦ by
    rw [frameProjCurve_snd_fst, ← smul_eq_mul, ← map_smul, ← hAv, hTY s (mem_univ s),
      map_smul, smul_eq_mul, A.map_lorentzForm, hv s (mem_univ s), hkY s (mem_univ s)]
  have hY_inj : Function.Injective Y := injective_of_canonical_soliton hY_arc ha i hk_Y
  obtain ⟨hY_top, hY_bot⟩ := tendsto_fst_atTop_of_canonical_soliton hY_arc ha i hk_Y
  have hY_cont : Continuous Y := Continuous.subtype_mk
    (continuous_iff_continuousAt.mpr fun s ↦ (hY_arc.hasDerivAt_val (mem_univ s)).continuousAt) _
  have hY_closed : Topology.IsClosedEmbedding Y :=
    Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hY_cont hY_inj
      (isClosedMap_of_tendsto_fst_atTop hY_cont hY_top hY_bot)
  have hX_eq : X = fun s ↦ hyperboloidHomeomorphLorentz A⁻¹ (Y s) := funext fun s ↦ by
    apply Subtype.ext
    rw [hyperboloidHomeomorphLorentz_apply, coe_hyperboloidMapLorentz]
    dsimp [Y]
    rw [coe_hyperboloidMapLorentz, TauCeti.Mostow.LorentzGroup.inv_apply_apply]
  have hX_closed : Topology.IsClosedEmbedding X := by
    rw [hX_eq]
    exact (hyperboloidHomeomorphLorentz A⁻¹).isClosedEmbedding.comp hY_closed
  exact ⟨hX_closed, hyp2EquivHypSpace.isClosedEmbedding.comp hX_closed⟩

end

end Papers.arxiv_2101_07916
