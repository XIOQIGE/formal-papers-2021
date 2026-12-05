/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Taghavi, "A Dynamical approach to
   Quasi-Analytic type Problems", arXiv:2103.16343v2, https://arxiv.org/abs/2103.16343v2. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16343.HyperbolicSink

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Lyapunov Asymptotic Stability and Global Forward Flows

Formalization of the strict Lyapunov asymptotic stability theorem (Hirsch–Smale Chapter 9,
`main.tex`, line 77) and the Lyapunov ball global forward flow (`main.tex`, lines 77 & 105) for
Ali Taghavi, *"A Dynamical Approach to Quasi-Analytic type Problems"* (`arXiv:2103.16343v2`):

1. **General strict Lyapunov asymptotic stability (`isLyapunovFunction_exists_asymp_stable_flow`)**:
   if `X` is a `C^1` vector field on an open set `U ⊆ EuclideanSpace ℝ (Fin n)` and
   `V : EuclideanSpace ℝ (Fin n) → ℝ` is a strict Lyapunov function for `X` around a singularity
   `a ∈ U` (`IsLyapunovFunction X V U a`), then there exists an open neighborhood `W ⊆ U` of `a`
   such that every `p ∈ W` admits a unique forward integral curve `φ` on `[0, ∞)` remaining in `U`
   with `V ∘ φ` antitone on `[0, ∞)` and `φ t → a` as `t → +∞`.
2. **Lyapunov ball global forward flow (`lyapunov_ball_exists_forward_flow`)**:
   if `Y` is a `C^1` vector field on `ball 0 R` (`R > 0`) in `EuclideanSpace ℝ (Fin n)` with
   `Y 0 = 0` and `⟪Y x, x⟫ < 0` for all `x ∈ ball 0 R \ {0}`, then every `p ∈ ball 0 R` admits a
   unique forward integral curve `φ` on `[0, ∞)` satisfying `‖φ t‖ ≤ ‖p‖` for all `t ≥ 0`,
   `t ↦ ‖φ t‖ ^ 2` antitone on `[0, ∞)`, and `φ t → 0` as `t → +∞`.

## Main declarations

* `Papers.arxiv_2103_16343.isLyapunovFunction_exists_asymp_stable_flow`: asymptotic stability of
  a singularity admitting a strict Lyapunov function (`main.tex`, line 77).
* `Papers.arxiv_2103_16343.lyapunov_ball_exists_forward_flow`: global forward flow and
  convergence to `0` on a Lyapunov ball `ball 0 R` (`main.tex`, lines 77 & 105).

## Source correspondence

* `main.tex` (`arXiv:2103.16343v2`):
  * Section "Backgrounds from Dynamics and Proofs of the main Theorems" (line 77, citing
    Hirsch–Smale Chapter 9): `isLyapunovFunction_exists_asymp_stable_flow`.
  * Proof of Theorem 2 (line 105): `lyapunov_ball_exists_forward_flow`.
-/

noncomputable section

public section

open Filter Metric Set Topology
open scoped ContDiff NNReal RealInnerProductSpace

namespace Papers.arxiv_2103_16343

section LyapunovStability

variable {n : ℕ}

/-- Step data on `[k * τ, (k + 1) * τ]` for recursive gluing of forward integral curves. -/
private structure LyapunovStep {n : ℕ}
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (a p : EuclideanSpace ℝ (Fin n)) (r₀ τ : ℝ) (k : ℕ) where
  x : EuclideanSpace ℝ (Fin n)
  γ : ℝ → EuclideanSpace ℝ (Fin n)
  hx_ball : x ∈ closedBall a r₀
  hx_V : V x ≤ V p
  hγ0 : γ ((k : ℝ) * τ) = x
  hγ_ic : IsIntegralCurveOn γ (fun _ ↦ X) (Icc ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ))
  hγ_mem : ∀ t ∈ Icc ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ), γ t ∈ closedBall a r₀
  hanti : AntitoneOn (V ∘ γ) (Icc ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ))

/-- Forward uniqueness on `[0, ∞)` for two integral curves of `X` with `ψ 0 = φ 0` when `φ`
remains in `closedBall a r₀` (`r₀ < r₁`) and `X` is `K`-Lipschitz on `closedBall a r₁`. -/
private lemma eqOn_Ici_of_isIntegralCurveOn_of_mem_closedBall
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {a : EuclideanSpace ℝ (Fin n)} {r₀ r₁ : ℝ} {K : ℝ≥0}
    (hr₀₁ : r₀ < r₁) (hX_lip : LipschitzOnWith K X (closedBall a r₁))
    {φ ψ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hφ_ic : IsIntegralCurveOn φ (fun _ ↦ X) (Ici 0))
    (hφ_mem : ∀ t ∈ Ici (0 : ℝ), φ t ∈ closedBall a r₀)
    (hψ_ic : IsIntegralCurveOn ψ (fun _ ↦ X) (Ici 0)) (h0 : ψ 0 = φ 0) :
    EqOn ψ φ (Ici 0) := by
  intro T hT
  by_contra hne
  have hT_pos : 0 < T := lt_of_le_of_ne hT fun h0T ↦ hne (by rw [← h0T, h0])
  let E : Set ℝ := {t ∈ Icc (0 : ℝ) T | ψ t ≠ φ t}
  have hE_ne : E.Nonempty := ⟨T, ⟨right_mem_Icc.mpr hT_pos.le, hne⟩⟩
  have hE_bdd : BddBelow E := ⟨0, fun t ht ↦ ht.1.1⟩
  let t₀ : ℝ := sInf E
  have ht₀_nonneg : 0 ≤ t₀ := le_csInf hE_ne fun t ht ↦ ht.1.1
  have ht₀_le_T : t₀ ≤ T := csInf_le hE_bdd ⟨right_mem_Icc.mpr hT_pos.le, hne⟩
  have heq_Ico : ∀ s ∈ Ico (0 : ℝ) t₀, ψ s = φ s := by
    intro s hs
    by_contra hs_ne
    exact not_le_of_gt hs.2 (csInf_le hE_bdd ⟨⟨hs.1, hs.2.le.trans ht₀_le_T⟩, hs_ne⟩)
  have hψ_cont : ContinuousOn ψ (Ici 0) := hψ_ic.continuousOn
  have hφ_cont : ContinuousOn φ (Ici 0) := hφ_ic.continuousOn
  have ht₀_eq : ψ t₀ = φ t₀ := by
    rcases eq_or_lt_of_le ht₀_nonneg with ht₀_zero | ht₀_pos
    · rw [← ht₀_zero, h0]
    · have : (𝓝[Ico (0 : ℝ) t₀] t₀).NeBot :=
        Filter.neBot_of_le (nhdsWithin_le_of_mem (Ico_mem_nhdsLT ht₀_pos))
      exact tendsto_nhds_unique
        (((hψ_cont t₀ ht₀_nonneg).mono_left (nhdsWithin_mono t₀ Ico_subset_Ici_self)).congr'
          (Filter.eventuallyEq_of_mem self_mem_nhdsWithin heq_Ico))
        ((hφ_cont t₀ ht₀_nonneg).mono_left (nhdsWithin_mono t₀ Ico_subset_Ici_self))
  have ht₀_lt_T : t₀ < T := lt_of_le_of_ne ht₀_le_T fun hTeq ↦ hne (by rw [← hTeq, ht₀_eq])
  have hψt₀_ball : ψ t₀ ∈ ball a r₁ := by
    rw [ht₀_eq]
    exact closedBall_subset_ball hr₀₁ (hφ_mem t₀ ht₀_nonneg)
  obtain ⟨r₂, hr₂, hr₂_ball⟩ := Metric.nhdsWithin_basis_ball.mem_iff.mp
    ((hψ_cont t₀ ht₀_nonneg).preimage_mem_nhdsWithin (isOpen_ball.mem_nhds hψt₀_ball))
  let δ₁ : ℝ := min ((T - t₀) / 2) (r₂ / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos (sub_pos.mpr ht₀_lt_T)) (half_pos hr₂)
  have hψ_closed : ∀ t ∈ Icc t₀ (t₀ + δ₁), ψ t ∈ closedBall a r₁ := by
    intro t ht
    have ht_dist : t ∈ ball t₀ r₂ := by
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2, min_le_right ((T - t₀) / 2) (r₂ / 2)]
    exact ball_subset_closedBall (hr₂_ball ⟨ht_dist, ht₀_nonneg.trans ht.1⟩)
  have hφ_closed : ∀ t ∈ Icc t₀ (t₀ + δ₁), φ t ∈ closedBall a r₁ := fun t ht ↦
    closedBall_subset_closedBall hr₀₁.le (hφ_mem t (ht₀_nonneg.trans ht.1))
  have hmono : ∀ f : ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn f (Ici 0) → ContinuousOn f (Icc t₀ (t₀ + δ₁)) :=
    fun _ hf ↦ hf.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₀_nonneg))
  have hderiv : ∀ f : ℝ → EuclideanSpace ℝ (Fin n),
      IsIntegralCurveOn f (fun _ ↦ X) (Ici 0) →
      ∀ t ∈ Ico t₀ (t₀ + δ₁), HasDerivWithinAt f (X (f t)) (Ici t) t :=
    fun _ hf t ht ↦ (hf t (ht₀_nonneg.trans ht.1)).mono (Ici_subset_Ici.mpr (ht₀_nonneg.trans ht.1))
  have heq_Icc := eqOn_of_isIntegralCurveOn_Icc hX_lip (hmono ψ hψ_cont) (hderiv ψ hψ_ic)
    (fun t ht ↦ hψ_closed t (Ico_subset_Icc_self ht)) (hmono φ hφ_cont) (hderiv φ hφ_ic)
    (fun t ht ↦ hφ_closed t (Ico_subset_Icc_self ht)) ht₀_eq
  have hlb : t₀ + δ₁ ≤ t₀ := by
    refine le_csInf hE_ne fun s hs ↦ ?_
    by_contra hs_lt
    push Not at hs_lt
    exact hs.2 (heq_Icc ⟨csInf_le hE_bdd hs, hs_lt.le⟩)
  linarith

/-- Convergence `φ t → a` as `t → +∞` for a forward integral curve `φ` trapped in a sublevel
compact set inside `closedBall a r₀` (`r₀ < r₁`) when `V` is a strict Lyapunov function on
`closedBall a r₁`. -/
private lemma tendsto_of_lyapunov_integralCurve
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {a : EuclideanSpace ℝ (Fin n)} {r₀ r₁ : ℝ}
    (hU : IsOpen U) (hr₀₁ : r₀ < r₁) (hball_sub : closedBall a r₁ ⊆ U)
    (hX : ContDiffOn ℝ 1 X U) (hV : ContDiffOn ℝ 1 V U)
    (hV_min : ∀ x ∈ closedBall a r₁, x ≠ a → V a < V x)
    (hV_neg : ∀ x ∈ closedBall a r₁, x ≠ a → derivationalOp X V x < 0)
    {φ : ℝ → EuclideanSpace ℝ (Fin n)} (hφ_cont : ContinuousOn φ (Ici 0))
    (hφ_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt φ (X (φ t)) t)
    (hφ_mem : ∀ t ∈ Ici (0 : ℝ), φ t ∈ closedBall a r₀)
    (hVφ_anti : AntitoneOn (V ∘ φ) (Ici 0)) :
    Tendsto φ atTop (𝓝 a) := by
  have hclosed₀₁ : closedBall a r₀ ⊆ closedBall a r₁ := closedBall_subset_closedBall hr₀₁.le
  have hVa_le : ∀ x ∈ closedBall a r₁, V a ≤ V x := by
    intro x hx
    rcases eq_or_ne x a with rfl | hne
    · exact le_rfl
    · exact (hV_min x hx hne).le
  let g : ℝ → ℝ := V ∘ φ
  let S_g : Set ℝ := g '' Ici 0
  have hSg_ne : S_g.Nonempty := ⟨g 0, 0, self_mem_Ici, rfl⟩
  have hSg_ge : ∀ y ∈ S_g, V a ≤ y := by
    rintro _ ⟨t, ht, rfl⟩
    exact hVa_le (φ t) (hclosed₀₁ (hφ_mem t ht))
  have hSg_bdd : BddBelow S_g := ⟨V a, hSg_ge⟩
  let L_inf : ℝ := sInf S_g
  have hL_eq : L_inf = V a := by
    by_contra hne
    have hVa_lt_L : V a < L_inf := lt_of_le_of_ne (le_csInf hSg_ne hSg_ge) (Ne.symm hne)
    let A : Set (EuclideanSpace ℝ (Fin n)) := closedBall a r₀ ∩ V ⁻¹' Ici L_inf
    have hA_closed : IsClosed A :=
      (hV.continuousOn.mono (hclosed₀₁.trans hball_sub)).preimage_isClosed_of_isClosed
        isClosed_closedBall isClosed_Ici
    have hA_comp : IsCompact A :=
      (isCompact_closedBall a r₀).of_isClosed_subset hA_closed inter_subset_left
    have hA_ne : A.Nonempty :=
      ⟨φ 0, hφ_mem 0 self_mem_Ici, csInf_le hSg_bdd ⟨0, self_mem_Ici, rfl⟩⟩
    have hA_sub : A ⊆ closedBall a r₁ \ {a} := by
      intro y hy
      refine ⟨hclosed₀₁ hy.1, ?_⟩
      rintro rfl
      exact absurd hy.2 (not_le_of_gt hVa_lt_L)
    have hU_deriv : ContinuousOn (derivationalOp X V) U :=
      ((hV.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply hX.continuousOn).congr
        (fun y _ ↦ derivationalOp_eq_fderiv X V y)
    obtain ⟨y_max, hy_max_mem, hy_max⟩ := hA_comp.exists_isMaxOn hA_ne
      (hU_deriv.mono fun y hy ↦ hball_sub (hA_sub hy).1)
    let η : ℝ := -derivationalOp X V y_max
    have hη_pos : 0 < η :=
      neg_pos.mpr (hV_neg y_max (hA_sub hy_max_mem).1 (hA_sub hy_max_mem).2)
    have hL_le_g0 : L_inf ≤ g 0 := csInf_le hSg_bdd ⟨0, self_mem_Ici, rfl⟩
    let T : ℝ := (g 0 - V a + 1) / η
    have hT_pos : 0 < T := div_pos (by linarith) hη_pos
    have hg_cont : ContinuousOn g (Icc 0 T) :=
      hV.continuousOn.comp (hφ_cont.mono Icc_subset_Ici_self)
        fun t ht ↦ hball_sub (hclosed₀₁ (hφ_mem t ht.1))
    have hg_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt g (derivationalOp X V (φ t)) t := by
      intro t ht
      have hφt_U : φ t ∈ U := hball_sub (hclosed₀₁ (hφ_mem t ht.1.le))
      have hV_diff : DifferentiableAt ℝ V (φ t) :=
        (hV.differentiableOn one_ne_zero (φ t) hφt_U).differentiableAt (hU.mem_nhds hφt_U)
      rw [derivationalOp_eq_fderiv]
      exact hV_diff.hasFDerivAt.comp_hasDerivAt t (hφ_deriv t ht.1)
    obtain ⟨ξ, hξ_ioo, hξ_eq⟩ := exists_hasDerivAt_eq_slope g
      (fun t ↦ derivationalOp X V (φ t)) hT_pos hg_cont hg_deriv
    have hφξ_mem : φ ξ ∈ A :=
      ⟨hφ_mem ξ hξ_ioo.1.le, csInf_le hSg_bdd ⟨ξ, hξ_ioo.1.le, rfl⟩⟩
    have hslope_le : derivationalOp X V (φ ξ) ≤ -η := by
      have h1 : derivationalOp X V (φ ξ) ≤ derivationalOp X V y_max := hy_max hφξ_mem
      dsimp only [η]
      linarith
    have hgT_sub : g T - g 0 = derivationalOp X V (φ ξ) * T := by
      rw [hξ_eq, sub_zero, div_mul_cancel₀ _ hT_pos.ne']
    have hηT : (-η) * T = -(g 0 - V a + 1) := by
      dsimp only [T]
      have hη_ne : η ≠ 0 := hη_pos.ne'
      field_simp [hη_ne]
    have hgT_lt : g T < V a := by
      have hmul_le := mul_le_mul_of_nonneg_right hslope_le hT_pos.le
      linarith
    exact absurd (hVa_le (φ T) (hclosed₀₁ (hφ_mem T hT_pos.le))) (not_le_of_gt hgT_lt)
  have htend_V : ∀ m : ℝ, V a < m → ∃ T₀ ≥ (0 : ℝ), ∀ t ≥ T₀, V (φ t) < m := by
    intro m hm
    obtain ⟨_, ⟨T₀, hT₀_nonneg, rfl⟩, hT₀_lt⟩ := exists_lt_of_csInf_lt hSg_ne (by linarith)
    exact ⟨T₀, hT₀_nonneg,
      fun t ht ↦ (hVφ_anti hT₀_nonneg (hT₀_nonneg.trans ht) ht).trans_lt hT₀_lt⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let B : Set (EuclideanSpace ℝ (Fin n)) := closedBall a r₀ \ ball a ε
  rcases B.eq_empty_or_nonempty with hB_empty | hB_ne
  · refine ⟨0, fun t ht ↦ ?_⟩
    by_contra hnot
    have hmem : φ t ∈ B := ⟨hφ_mem t ht, hnot⟩
    rw [hB_empty] at hmem
    exact hmem
  · have hB_closed : IsClosed B := isClosed_closedBall.inter isOpen_ball.isClosed_compl
    have hB_comp : IsCompact B :=
      (isCompact_closedBall a r₀).of_isClosed_subset hB_closed sdiff_subset
    have hB_sub : B ⊆ closedBall a r₁ \ {a} := by
      intro y hy
      refine ⟨hclosed₀₁ hy.1, ?_⟩
      rintro rfl
      exact hy.2 (mem_ball_self hε)
    obtain ⟨y_min, hy_min_mem, hy_min⟩ := hB_comp.exists_isMinOn hB_ne
      (hV.continuousOn.mono fun y hy ↦ hball_sub (hB_sub hy).1)
    obtain ⟨T₀, hT₀_nonneg, hT₀_lt⟩ := htend_V (V y_min)
      (hV_min y_min (hB_sub hy_min_mem).1 (hB_sub hy_min_mem).2)
    refine ⟨T₀, fun t ht ↦ ?_⟩
    by_contra hnot
    exact absurd (hT₀_lt t ht) (not_lt_of_ge (hy_min ⟨hφ_mem t (hT₀_nonneg.trans ht), hnot⟩))

/-- Shared Picard–Lindelöf gluing, uniqueness, and convergence lemma for forward trajectories in a
positively invariant Lyapunov sublevel set inside `closedBall a r₀` (`r₀ < r₁`). -/
private lemma exists_forward_flow_of_lyapunov_sublevel
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {a p : EuclideanSpace ℝ (Fin n)} {r₀ r₁ : ℝ}
    (hU : IsOpen U) (hr₀ : 0 ≤ r₀) (hr₀₁ : r₀ < r₁) (hball_sub : closedBall a r₁ ⊆ U)
    (hX : ContDiffOn ℝ 1 X U) (hXa : X a = 0) (hV : ContDiffOn ℝ 1 V U)
    (hV_min : ∀ x ∈ closedBall a r₁, x ≠ a → V a < V x)
    (hV_neg : ∀ x ∈ closedBall a r₁, x ≠ a → derivationalOp X V x < 0)
    (hp : p ∈ closedBall a r₀)
    (hsub : ∀ x ∈ closedBall a r₁, V x ≤ V p → x ∈ closedBall a r₀) :
    ∃ φ : ℝ → EuclideanSpace ℝ (Fin n),
      φ 0 = p ∧
      IsIntegralCurveOn φ (fun _ ↦ X) (Ici 0) ∧
      (∀ t ∈ Ici (0 : ℝ), φ t ∈ closedBall a r₀) ∧
      AntitoneOn (V ∘ φ) (Ici 0) ∧
      Tendsto φ atTop (𝓝 a) ∧
      (∀ ψ : ℝ → EuclideanSpace ℝ (Fin n),
        ψ 0 = p → IsIntegralCurveOn ψ (fun _ ↦ X) (Ici 0) → EqOn ψ φ (Ici 0)) := by
  have hcomp₁ : IsCompact (closedBall a r₁) := isCompact_closedBall a r₁
  obtain ⟨M_K, hM_K⟩ := hcomp₁.exists_bound_of_continuousOn
    ((hX.continuousOn_fderiv_of_isOpen hU le_rfl).mono hball_sub)
  obtain ⟨M_L, hM_L⟩ := hcomp₁.exists_bound_of_continuousOn (hX.continuousOn.mono hball_sub)
  let K : ℝ≥0 := ⟨max M_K 0, le_max_right _ _⟩
  let L : ℝ≥0 := ⟨max M_L 0, le_max_right _ _⟩
  let r₀_nn : ℝ≥0 := ⟨r₀, hr₀⟩
  let r₁_nn : ℝ≥0 := ⟨r₁, (hr₀.trans_lt hr₀₁).le⟩
  have hX_lip : LipschitzOnWith K X (closedBall a r₁_nn) := by
    refine Convex.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun y hy ↦ ((hX.differentiableOn one_ne_zero y (hball_sub hy)).differentiableAt
        (hU.mem_nhds (hball_sub hy))).hasFDerivAt.hasFDerivWithinAt)
      (fun y hy ↦ ?_) (convex_closedBall a r₁_nn)
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (hM_K y hy).trans (le_max_left _ _)
  have hX_norm : ∀ y ∈ closedBall a r₁_nn, ‖X y‖ ≤ L := fun y hy ↦
    (hM_L y hy).trans (le_max_left _ _)
  let τ : ℝ := (r₁ - r₀) / ((L : ℝ) + 1)
  have hτ_pos : 0 < τ := div_pos (sub_pos.mpr hr₀₁) (by positivity)
  have hmul : (L : ℝ) * τ ≤ (r₁_nn : ℝ) - (r₀_nn : ℝ) := by
    change (L : ℝ) * ((r₁ - r₀) / ((L : ℝ) + 1)) ≤ r₁ - r₀
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [sub_pos.mpr hr₀₁, L.coe_nonneg]
  let hstep : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin n)),
      x ∈ closedBall a r₀ → V x ≤ V p → LyapunovStep X V a p r₀ τ k := by
    intro k x hx_ball hx_V
    let γ := Classical.choose (exists_isIntegralCurveOn_Icc_of_lipschitzOn
      (t₀ := (k : ℝ) * τ) (τ := τ) hτ_pos.le hX_lip hX_norm hmul hx_ball)
    have hγ := Classical.choose_spec (exists_isIntegralCurveOn_Icc_of_lipschitzOn
      (t₀ := (k : ℝ) * τ) (τ := τ) hτ_pos.le hX_lip hX_norm hmul hx_ball)
    have hend : (k : ℝ) * τ + τ = ((k + 1 : ℕ) : ℝ) * τ := by push_cast; ring
    have hγ0 : γ ((k : ℝ) * τ) = x := hγ.1
    have hγ_ic : IsIntegralCurveOn γ (fun _ ↦ X)
        (Icc ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ)) := hend ▸ hγ.2.1
    have hγ_mem : ∀ t ∈ Icc ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ),
        γ t ∈ closedBall a r₁ := hend ▸ hγ.2.2
    let I : Set ℝ := Icc ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ)
    have hV_deriv_I : ∀ t ∈ interior I, HasDerivAt (V ∘ γ) (derivationalOp X V (γ t)) t := by
      intro t ht
      rw [interior_Icc] at ht
      have hγt_U : γ t ∈ U := hball_sub (hγ_mem t (Ioo_subset_Icc_self ht))
      have hV_diff : DifferentiableAt ℝ V (γ t) :=
        (hV.differentiableOn one_ne_zero (γ t) hγt_U).differentiableAt (hU.mem_nhds hγt_U)
      exact hasDerivAt_comp_integralCurve hγ_ic (Icc_mem_nhds ht.1 ht.2) hV_diff
    have hanti : AntitoneOn (V ∘ γ) I := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (hV.continuousOn.comp hγ_ic.continuousOn fun t ht ↦ hball_sub (hγ_mem t ht))
        (fun t ht ↦ (hV_deriv_I t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      rw [(hV_deriv_I t ht).deriv]
      rw [interior_Icc] at ht
      rcases eq_or_ne (γ t) a with heq | hne
      · rw [heq, derivationalOp_eq_fderiv, hXa, map_zero]
      · exact (hV_neg (γ t) (hγ_mem t (Ioo_subset_Icc_self ht)) hne).le
    refine ⟨x, γ, hx_ball, hx_V, hγ0, hγ_ic, fun t ht ↦ ?_, hanti⟩
    have hVt : V (γ t) ≤ V x := by
      have h1 := hanti (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
      simpa [hγ0] using h1
    exact hsub (γ t) (hγ_mem t ht) (hVt.trans hx_V)
  let seq : ∀ k : ℕ, LyapunovStep X V a p r₀ τ k := Nat.rec (hstep 0 p hp le_rfl) fun k prev ↦
    let xnext := prev.γ (((k + 1 : ℕ) : ℝ) * τ)
    have hk_mem : ((k + 1 : ℕ) : ℝ) * τ ∈ Icc ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ) := by
      refine right_mem_Icc.mpr ?_
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) k, hτ_pos]
    have hxnext_V : V xnext ≤ V p := by
      have h1 : V xnext ≤ V (prev.γ ((k : ℝ) * τ)) :=
        prev.hanti (left_mem_Icc.mpr hk_mem.1) hk_mem hk_mem.1
      rw [prev.hγ0] at h1
      exact h1.trans prev.hx_V
    hstep (k + 1) xnext (prev.hγ_mem _ hk_mem) hxnext_V
  have hseq_glue : ∀ k : ℕ,
      (seq k).γ (((k + 1 : ℕ) : ℝ) * τ) = (seq (k + 1)).γ (((k + 1 : ℕ) : ℝ) * τ) :=
    fun k ↦ (seq (k + 1)).hγ0.symm
  let φ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (seq ⌊t / τ⌋₊).γ t
  have hfloor_ico : ∀ (k : ℕ) {t : ℝ},
      t ∈ Ico ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ) → ⌊t / τ⌋₊ = k := by
    intro k t ht
    have ht_nonneg : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg k) hτ_pos.le).trans ht.1
    rw [Nat.floor_eq_iff (div_nonneg ht_nonneg hτ_pos.le)]
    refine ⟨(le_div_iff₀ hτ_pos).mpr ht.1, (div_lt_iff₀ hτ_pos).mpr ?_⟩
    simpa [Nat.cast_add, Nat.cast_one] using ht.2
  have hφ_eqOn : ∀ k : ℕ,
      EqOn φ (seq k).γ (Icc ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ)) := by
    intro k t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · have hfl : ⌊(((k + 1 : ℕ) : ℝ) * τ) / τ⌋₊ = k + 1 := by
        rw [mul_div_cancel_right₀ _ hτ_pos.ne', Nat.floor_natCast]
      dsimp only [φ]
      rw [hfl, ← hseq_glue k]
    · dsimp only [φ]
      rw [hfloor_ico k ⟨ht.1, hlt⟩]
  have hφ0 : φ 0 = p := by
    have h0_mem : (0 : ℝ) ∈ Icc ((0 : ℕ) * τ) (((0 + 1 : ℕ) : ℝ) * τ) := by simp [hτ_pos.le]
    have h0_eq : (seq 0).γ 0 = (seq 0).x := by simpa using (seq 0).hγ0
    rw [hφ_eqOn 0 h0_mem, h0_eq]
    rfl
  have hblock : ∀ t : ℝ, 0 ≤ t →
      (⌊t / τ⌋₊ : ℝ) * τ ≤ t ∧ t < ((⌊t / τ⌋₊ + 1 : ℕ) : ℝ) * τ := by
    intro t ht
    refine ⟨(le_div_iff₀ hτ_pos).mp (Nat.floor_le (div_nonneg ht hτ_pos.le)), ?_⟩
    have h1 : t / τ < (⌊t / τ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (t / τ)
    simpa [Nat.cast_add, Nat.cast_one] using (div_lt_iff₀ hτ_pos).mp h1
  have hφ_right : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt φ (X (φ t)) (Ici t) t := by
    intro t ht
    let k : ℕ := ⌊t / τ⌋₊
    obtain ⟨ht_ge, ht_lt⟩ := hblock t ht
    have hmem_icc : t ∈ Icc ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ) := ⟨ht_ge, ht_lt.le⟩
    have hd1 : HasDerivWithinAt (seq k).γ (X ((seq k).γ t))
        (Icc t (((k + 1 : ℕ) : ℝ) * τ)) t :=
      ((seq k).hγ_ic t hmem_icc).mono (Icc_subset_Icc_left ht_ge)
    have hd2 : HasDerivWithinAt φ (X (φ t)) (Icc t (((k + 1 : ℕ) : ℝ) * τ)) t :=
      (hd1.congr (fun s hs ↦ hφ_eqOn k ⟨ht_ge.trans hs.1, hs.2⟩) (hφ_eqOn k hmem_icc)).congr_deriv
        (by rw [hφ_eqOn k hmem_icc])
    exact hd2.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE ht_lt)
  have hφ_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt φ (X (φ t)) t := by
    intro t ht
    let k : ℕ := ⌊t / τ⌋₊
    obtain ⟨ht_ge, ht_lt⟩ := hblock t ht.le
    have hmem_icc : t ∈ Icc ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ) := ⟨ht_ge, ht_lt.le⟩
    rcases lt_or_eq_of_le ht_ge with hgt | heq
    · have hd1 : HasDerivWithinAt φ (X (φ t))
          (Icc ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ)) t :=
        (((seq k).hγ_ic t hmem_icc).congr (fun s hs ↦ hφ_eqOn k hs)
          (hφ_eqOn k hmem_icc)).congr_deriv (by rw [hφ_eqOn k hmem_icc])
      exact hd1.hasDerivAt (Icc_mem_nhds hgt ht_lt)
    · obtain ⟨m, hk_eq⟩ : ∃ m : ℕ, k = m + 1 :=
        Nat.exists_eq_succ_of_ne_zero fun hk0 ↦ by
          have h0 : (k : ℝ) * τ = 0 := by rw [hk0, Nat.cast_zero, zero_mul]
          linarith [show (0 : ℝ) < t from ht]
      have ht_eq : t = ((m + 1 : ℕ) : ℝ) * τ := by rw [← hk_eq]; exact heq.symm
      have hm_lt : (m : ℝ) * τ < t := by rw [ht_eq]; push_cast; linarith
      have hmem_m : t ∈ Icc ((m : ℝ) * τ) (((m + 1 : ℕ) : ℝ) * τ) := ⟨hm_lt.le, ht_eq.le⟩
      have hd_left1 : HasDerivWithinAt φ (X (φ t))
          (Icc ((m : ℝ) * τ) (((m + 1 : ℕ) : ℝ) * τ)) t :=
        (((seq m).hγ_ic t hmem_m).congr (fun s hs ↦ hφ_eqOn m hs)
          (hφ_eqOn m hmem_m)).congr_deriv (by rw [hφ_eqOn m hmem_m])
      have hd_left2 : HasDerivWithinAt φ (X (φ t)) (Iic t) t :=
        hd_left1.mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (Icc_mem_nhdsLE hm_lt) (Icc_subset_Icc_right ht_eq.le))
      have hd_union := hd_left2.union (hφ_right t ht.le)
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hd_union
  have hφ_ic : IsIntegralCurveOn φ (fun _ ↦ X) (Ici 0) := by
    intro t ht
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t from ht) with rfl | ht_pos
    · exact hφ_right 0 le_rfl
    · exact (hφ_deriv t ht_pos).hasDerivWithinAt
  have hφ_mem : ∀ t ∈ Ici (0 : ℝ), φ t ∈ closedBall a r₀ := by
    intro t ht
    obtain ⟨ht_ge, ht_lt⟩ := hblock t ht
    have hmem_icc : t ∈ Icc ((⌊t / τ⌋₊ : ℝ) * τ) (((⌊t / τ⌋₊ + 1 : ℕ) : ℝ) * τ) :=
      ⟨ht_ge, ht_lt.le⟩
    rw [hφ_eqOn ⌊t / τ⌋₊ hmem_icc]
    exact (seq ⌊t / τ⌋₊).hγ_mem t hmem_icc
  have hblock_anti : ∀ (k : ℕ) {t₁ t₂ : ℝ},
      (k : ℝ) * τ ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ ((k + 1 : ℕ) : ℝ) * τ → V (φ t₂) ≤ V (φ t₁) := by
    intro k t₁ t₂ h1 h12 h2
    have hm₁ : t₁ ∈ Icc ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ) := ⟨h1, h12.trans h2⟩
    have hm₂ : t₂ ∈ Icc ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ) := ⟨h1.trans h12, h2⟩
    rw [hφ_eqOn k hm₁, hφ_eqOn k hm₂]
    exact (seq k).hanti hm₁ hm₂ h12
  have hgrid_anti : ∀ (k d : ℕ),
      V (φ (((k + d : ℕ) : ℝ) * τ)) ≤ V (φ ((k : ℝ) * τ)) := by
    intro k d
    induction d with
    | zero => simp
    | succ d ih =>
      have hk_le : ((k + d : ℕ) : ℝ) * τ ≤ ((k + d + 1 : ℕ) : ℝ) * τ := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) d, hτ_pos]
      exact (hblock_anti (k + d) le_rfl hk_le le_rfl).trans ih
  have hVφ_anti : AntitoneOn (V ∘ φ) (Ici 0) := by
    intro t₁ ht₁ t₂ ht₂ ht₁₂
    simp only [Function.comp_apply]
    let k₁ : ℕ := ⌊t₁ / τ⌋₊
    let k₂ : ℕ := ⌊t₂ / τ⌋₊
    have hk₁₂ : k₁ ≤ k₂ := Nat.floor_mono (div_le_div_of_nonneg_right ht₁₂ hτ_pos.le)
    obtain ⟨ht₁_ge, ht₁_lt⟩ := hblock t₁ ht₁
    obtain ⟨ht₂_ge, ht₂_lt⟩ := hblock t₂ ht₂
    rcases eq_or_lt_of_le hk₁₂ with heq | hlt
    · exact hblock_anti k₁ ht₁_ge ht₁₂ (by rw [heq]; exact ht₂_lt.le)
    · obtain ⟨d, hd⟩ : ∃ d : ℕ, k₂ = (k₁ + 1) + d := ⟨k₂ - (k₁ + 1), by omega⟩
      have hpart1 := hblock_anti k₁ ht₁_ge ht₁_lt.le le_rfl
      have hpart2 : V (φ ((k₂ : ℝ) * τ)) ≤ V (φ (((k₁ + 1 : ℕ) : ℝ) * τ)) := by
        rw [hd]; exact hgrid_anti (k₁ + 1) d
      have hpart3 := hblock_anti k₂ le_rfl ht₂_ge ht₂_lt.le
      exact hpart3.trans (hpart2.trans hpart1)
  have hφ_tend : Tendsto φ atTop (𝓝 a) :=
    tendsto_of_lyapunov_integralCurve hU hr₀₁ hball_sub hX hV hV_min hV_neg
      hφ_ic.continuousOn hφ_deriv hφ_mem hVφ_anti
  refine ⟨φ, hφ0, hφ_ic, hφ_mem, hVφ_anti, hφ_tend, fun ψ hψ0 hψ_ic ↦ ?_⟩
  exact eqOn_Ici_of_isIntegralCurveOn_of_mem_closedBall hr₀₁ hX_lip hφ_ic hφ_mem hψ_ic
    (by rw [hψ0, hφ0])

/-- **General strict Lyapunov asymptotic stability theorem (Hirsch–Smale Chapter 9,
`arXiv:2103.16343v2`, line 77)**: if `X` is a `C^1` vector field on an open set
`U ⊆ EuclideanSpace ℝ (Fin n)` and `V : EuclideanSpace ℝ (Fin n) → ℝ` is a strict Lyapunov
function for `X` at `a ∈ U` (`IsLyapunovFunction X V U a`), then there exists an open
neighborhood `W ⊆ U` of `a` such that every `p ∈ W` admits a unique forward integral curve `φ`
on `[0, ∞)` remaining in `U`, with `V ∘ φ` antitone on `[0, ∞)` and `φ t → a` as `t → +∞`. -/
theorem isLyapunovFunction_exists_asymp_stable_flow
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {a : EuclideanSpace ℝ (Fin n)}
    (hX : ContDiffOn ℝ 1 X U)
    (hV : IsLyapunovFunction X V U a) :
    ∃ W : Set (EuclideanSpace ℝ (Fin n)), IsOpen W ∧ a ∈ W ∧ W ⊆ U ∧
      ∀ p ∈ W, ∃ φ : ℝ → EuclideanSpace ℝ (Fin n),
        φ 0 = p ∧
        IsIntegralCurveOn φ (fun _ ↦ X) (Ici 0) ∧
        (∀ t ∈ Ici (0 : ℝ), φ t ∈ U) ∧
        AntitoneOn (V ∘ φ) (Ici 0) ∧
        Tendsto φ atTop (𝓝 a) ∧
        (∀ ψ : ℝ → EuclideanSpace ℝ (Fin n),
          ψ 0 = p → IsIntegralCurveOn ψ (fun _ ↦ X) (Ici 0) → EqOn ψ φ (Ici 0)) := by
  rcases hV with ⟨hU, ha, hXa, hV_cd, hV_min, hV_neg⟩
  obtain ⟨ε, hε, hball_ε⟩ := Metric.isOpen_iff.mp hU a ha
  let r₁ : ℝ := ε / 2
  have hr₁_pos : 0 < r₁ := half_pos hε
  have hball_sub : closedBall a r₁ ⊆ U :=
    (closedBall_subset_ball (half_lt_self hε)).trans hball_ε
  rcases (sphere a r₁).eq_empty_or_nonempty with hsphere_empty | hsphere_ne
  · have h_all_eq : ∀ x : EuclideanSpace ℝ (Fin n), x = a := by
      intro x
      by_contra hne
      have hx_pos : 0 < ‖x - a‖ := norm_sub_pos_iff.mpr hne
      have hz_mem : a + (r₁ / ‖x - a‖) • (x - a) ∈ sphere a r₁ := by
        rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg hr₁_pos.le hx_pos.le), div_mul_cancel₀ _ hx_pos.ne']
      rw [hsphere_empty] at hz_mem
      exact hz_mem
    refine ⟨ball a r₁, isOpen_ball, mem_ball_self hr₁_pos,
      ball_subset_closedBall.trans hball_sub, fun p _ ↦ ?_⟩
    have hp0 : p ∈ closedBall a 0 := by rw [h_all_eq p]; simp
    obtain ⟨φ, hφ0, hφ_ic, hφ_mem, hVφ_anti, hφ_tend, huniq⟩ :=
      exists_forward_flow_of_lyapunov_sublevel hU le_rfl hr₁_pos hball_sub hX hXa hV_cd
        (fun x hx ↦ hV_min x (hball_sub hx)) (fun x hx ↦ hV_neg x (hball_sub hx))
        hp0 (fun x _ _ ↦ by rw [h_all_eq x]; simp)
    exact ⟨φ, hφ0, hφ_ic, fun t ht ↦ hball_sub (closedBall_subset_closedBall hr₁_pos.le
      (hφ_mem t ht)), hVφ_anti, hφ_tend, huniq⟩
  · obtain ⟨y_min, hy_min_mem, hy_min⟩ := (isCompact_sphere a r₁).exists_isMinOn hsphere_ne
      (hV_cd.continuousOn.mono (sphere_subset_closedBall.trans hball_sub))
    have hy_min_ne : y_min ≠ a := by
      intro heq
      have hdist : dist y_min a = r₁ := mem_sphere.mp hy_min_mem
      rw [heq, dist_self] at hdist
      linarith
    have hm_gt : V a < V y_min :=
      hV_min y_min (hball_sub (sphere_subset_closedBall hy_min_mem)) hy_min_ne
    let m : ℝ := V y_min
    let W : Set (EuclideanSpace ℝ (Fin n)) := ball a r₁ ∩ V ⁻¹' Iio m
    have hW_open : IsOpen W := by
      rw [isOpen_iff_mem_nhds]
      intro x hx
      have hV_at : ContinuousAt V x :=
        hV_cd.continuousOn.continuousAt (hU.mem_nhds (hball_sub (ball_subset_closedBall hx.1)))
      exact Filter.inter_mem (isOpen_ball.mem_nhds hx.1)
        (hV_at.preimage_mem_nhds (Iio_mem_nhds hx.2))
    refine ⟨W, hW_open, ⟨mem_ball_self hr₁_pos, hm_gt⟩,
      inter_subset_left.trans (ball_subset_closedBall.trans hball_sub), fun p hp ↦ ?_⟩
    let K_p : Set (EuclideanSpace ℝ (Fin n)) := closedBall a r₁ ∩ V ⁻¹' Iic (V p)
    have hKp_comp : IsCompact K_p := (isCompact_closedBall a r₁).of_isClosed_subset
      ((hV_cd.continuousOn.mono hball_sub).preimage_isClosed_of_isClosed
        isClosed_closedBall isClosed_Iic) inter_subset_left
    obtain ⟨x_max, hx_max_mem, hx_max⟩ := hKp_comp.exists_isMaxOn
      ⟨p, ball_subset_closedBall hp.1, le_rfl⟩ (continuous_id.dist continuous_const).continuousOn
    let r₀ : ℝ := dist x_max a
    have hr₀₁ : r₀ < r₁ := by
      refine lt_of_le_of_ne (mem_closedBall.mp hx_max_mem.1) fun heq ↦ ?_
      have hle_m : m ≤ V x_max := hy_min (mem_sphere.mpr heq)
      have hlt_m : V x_max < m := lt_of_le_of_lt hx_max_mem.2 hp.2
      linarith
    have hp_closed : p ∈ closedBall a r₀ :=
      mem_closedBall.mpr (hx_max ⟨ball_subset_closedBall hp.1, le_rfl⟩)
    obtain ⟨φ, hφ0, hφ_ic, hφ_mem, hVφ_anti, hφ_tend, huniq⟩ :=
      exists_forward_flow_of_lyapunov_sublevel hU dist_nonneg hr₀₁ hball_sub hX hXa hV_cd
        (fun x hx ↦ hV_min x (hball_sub hx)) (fun x hx ↦ hV_neg x (hball_sub hx))
        hp_closed (fun x hx hVx ↦ mem_closedBall.mpr (hx_max ⟨hx, hVx⟩))
    exact ⟨φ, hφ0, hφ_ic, fun t ht ↦ hball_sub (closedBall_subset_closedBall hr₀₁.le
      (hφ_mem t ht)), hVφ_anti, hφ_tend, huniq⟩

/-- **Lyapunov ball global forward flow (`arXiv:2103.16343v2`, lines 77 & 105)**: if `Y` is a `C^1`
vector field on `ball 0 R` (`R > 0`) in `EuclideanSpace ℝ (Fin n)` with `Y 0 = 0` and
`⟪Y x, x⟫ < 0` for all `x ∈ ball 0 R \ {0}`, then every initial point `p ∈ ball 0 R` admits a
unique forward integral curve `φ : ℝ → EuclideanSpace ℝ (Fin n)` on `[0, ∞)` such that `φ 0 = p`,
`‖φ t‖ ≤ ‖p‖` for all `t ≥ 0`, `t ↦ ‖φ t‖ ^ 2` is antitone on `[0, ∞)`, and `φ t → 0` as
`t → +∞`. -/
theorem lyapunov_ball_exists_forward_flow {R : ℝ}
    {Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hY : ContDiffOn ℝ 1 Y (ball 0 R)) (hY0 : Y 0 = 0)
    (hlyap : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R, x ≠ 0 → ⟪Y x, x⟫ < 0)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ ball 0 R) :
    ∃ φ : ℝ → EuclideanSpace ℝ (Fin n),
      φ 0 = p ∧
      IsIntegralCurveOn φ (fun _ ↦ Y) (Ici 0) ∧
      (∀ t ∈ Ici (0 : ℝ), ‖φ t‖ ≤ ‖p‖) ∧
      AntitoneOn (fun t : ℝ ↦ ‖φ t‖ ^ 2) (Ici 0) ∧
      Tendsto φ atTop (𝓝 0) ∧
      (∀ ψ : ℝ → EuclideanSpace ℝ (Fin n),
        ψ 0 = p → IsIntegralCurveOn ψ (fun _ ↦ Y) (Ici 0) → EqOn ψ φ (Ici 0)) := by
  have hp_norm : ‖p‖ < R := by simpa [mem_ball, dist_zero_right] using hp
  let r₀ : ℝ := ‖p‖
  let r₁ : ℝ := (r₀ + R) / 2
  have hr₀₁ : r₀ < r₁ := by dsimp only [r₀, r₁]; linarith
  have hr₁_lt_R : r₁ < R := by dsimp only [r₀, r₁]; linarith
  have hball_sub : closedBall (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ ball 0 R :=
    closedBall_subset_ball hr₁_lt_R
  let V : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖x‖ ^ 2
  have hV_cd : ContDiffOn ℝ 1 V (ball 0 R) := ((contDiff_norm_sq ℝ).of_le le_top).contDiffOn
  have hV_min : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r₁, x ≠ 0 → V 0 < V x := by
    intro x _ hx
    simp only [V, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hV_neg : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r₁, x ≠ 0 →
      derivationalOp Y V x < 0 := by
    intro x hx hne
    rw [derivationalOp_norm_sq Y x]
    linarith [hlyap x (hball_sub hx) hne]
  have hp_closed : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀ := by
    rw [mem_closedBall, dist_zero_right]
  have hsub : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r₁, V x ≤ V p →
      x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀ := by
    intro x _ hVx
    rw [mem_closedBall, dist_zero_right]
    dsimp only [V] at hVx
    nlinarith [norm_nonneg x, norm_nonneg p]
  obtain ⟨φ, hφ0, hφ_ic, hφ_mem, hVφ_anti, hφ_tend, huniq⟩ :=
    exists_forward_flow_of_lyapunov_sublevel isOpen_ball (norm_nonneg p) hr₀₁ hball_sub
      hY hY0 hV_cd hV_min hV_neg hp_closed hsub
  refine ⟨φ, hφ0, hφ_ic, fun t ht ↦ ?_, hVφ_anti, hφ_tend, huniq⟩
  simpa [mem_closedBall, dist_zero_right, r₀] using hφ_mem t ht

end LyapunovStability

end Papers.arxiv_2103_16343

end
