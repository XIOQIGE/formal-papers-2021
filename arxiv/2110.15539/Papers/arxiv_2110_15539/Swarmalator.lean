module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Hansol Park, Seoyeon Yang,
   "Relaxation dynamics of SIR-flocks with random epidemic states", arXiv:2110.15539 (v1),
   https://arxiv.org/abs/2110.15539. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2110_15539.SwarmalatorDiamBounds
public import «Papers».arxiv_2110_15539.SwarmalatorCounterexamples

import PaperLib.Analysis.GradientFlow.PerturbedAnalytic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.MeanValue
import «Papers».arxiv_2110_15539.SpatialPotential

/-!
# Section 2.2: Swarmalator Model (Main Theorems and Synchronization)

Exports Section 2.2 of Ha, Park, and Yang (`arXiv:2110.15539v1`, `SIR.tex` lines 246–358)
and proves phase synchronization (`phaseDiam_exp_decay_of_dist_bounds`) and Theorem 2.1
(`theorem_2_1`) for the Kuramoto-cosine swarmalator system `\eqref{B-8}`.
-/

public section

namespace Papers.arxiv_2110_15539

open Filter Set Topology
open scoped BigOperators NNReal RealInnerProductSpace

/-- Exponential decay of the Kuramoto phase diameter `phaseDiam (Θ t) ≤ phaseDiam Θ₀ * exp (-c_θ t)`
along any solution with uniform spatial distance bounds `0 < δ₁ ≤ minDist (X t)` and
`maxDist (X t) ≤ δ_inf`, `0 < S.κ`, `S.freqDiam = 0`, and `phaseDiam Θ₀ < π`. -/
lemma phaseDiam_exp_decay_of_dist_bounds {N d : ℕ} {S : SwarmalatorCoupling N d} (hκ : 0 < S.κ)
    (hfreq : S.freqDiam = 0) {X₀ : Fin N → EuclideanSpace ℝ (Fin d)} {Θ₀ : Fin N → ℝ}
    {X : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {Θ : ℝ → Fin N → ℝ}
    (hSol : IsSwarmalatorSolution S X₀ Θ₀ X Θ) (hΘ₀ : phaseDiam Θ₀ < Real.pi)
    {δ₁ δ_inf : ℝ} (hδ₁ : 0 < δ₁) (hmin : ∀ t ≥ 0, δ₁ ≤ minDist (X t))
    (hδ_inf : 0 < δ_inf) (hmax : ∀ t ≥ 0, maxDist (X t) ≤ δ_inf) :
    ∃ c_θ > 0, ∀ t ≥ 0, phaseDiam (Θ t) ≤ phaseDiam Θ₀ * Real.exp (-c_θ * t) := by
  have hν_eq : ∀ i j : Fin N, S.ν i = S.ν j :=
    (phaseDiam_eq_zero_iff S.ν).mp (S.freqDiam_def ▸ hfreq)
  have hN_pos := S.N_pos
  have hN1 : 1 ≤ N := by have := S.hN; omega
  let D₀ : ℝ := phaseDiam Θ₀
  have hD₀_nn : 0 ≤ D₀ := phaseDiam_nonneg Θ₀
  have hΘ_cont : ∀ p : Fin N × Fin N, ContinuousOn (fun s ↦ Θ s p.1 - Θ s p.2) (Ici 0) :=
    fun p ↦ ((continuous_apply p.1).comp_continuousOn hSol.continuousOn_Θ).sub
      ((continuous_apply p.2).comp_continuousOn hSol.continuousOn_Θ)
  have hS_ne : (Finset.univ : Finset (Fin N × Fin N)).Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  have hsup_eq_diam : ∀ s, (Finset.univ : Finset (Fin N × Fin N)).sup' hS_ne
      (fun p ↦ Θ s p.1 - Θ s p.2) = phaseDiam (Θ s) := fun s ↦ by
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]; intro p _; exact (le_abs_self _).trans (abs_sub_le_phaseDiam _ _ _)
    · obtain ⟨i, j, hij⟩ := exists_pair_eq_phaseDiam hN1 (Θ s)
      rw [← hij]; exact Finset.le_sup' (fun p : Fin N × Fin N ↦ Θ s p.1 - Θ s p.2)
        (Finset.mem_univ (i, j))
  have h_le_D₀ : ∀ t ≥ 0, phaseDiam (Θ t) ≤ D₀ := fun t₀ ht₀ ↦ by
    by_contra hgt
    have hD_gt : D₀ < phaseDiam (Θ t₀) := not_le.mp hgt
    let D_mid : ℝ := (D₀ + Real.pi) / 2
    have hD_mid_lt : D_mid < Real.pi := by dsimp [D_mid]; linarith
    have hD_gt_D0 : D₀ < D_mid := by dsimp [D_mid]; linarith
    let B_set : Set ℝ := {s ∈ Icc 0 t₀ | D_mid ≤ phaseDiam (Θ s)}
    have ht₁_ex : ∃ t₁ ∈ Icc 0 t₀, (∀ s ∈ Icc 0 t₁, phaseDiam (Θ s) ≤ D_mid) ∧
        D₀ < phaseDiam (Θ t₁) := by
      by_cases hne : B_set.Nonempty
      · have hcl : IsClosed B_set := ((continuous_phaseDiam.comp_continuousOn
          (hSol.continuousOn_Θ.mono Icc_subset_Ici_self)).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Ici)
        have hB_bdd : BddBelow B_set := ⟨0, fun x (hx : x ∈ B_set) ↦ hx.1.1⟩
        let t₁ := sInf B_set
        have ht₁_mem : t₁ ∈ B_set := hcl.csInf_mem hne hB_bdd
        have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun heq ↦ by
          have h0 : D_mid ≤ phaseDiam (Θ 0) := heq ▸ ht₁_mem.2
          rw [hSol.Θ_zero] at h0; exact hD_gt_D0.not_ge h0
        have h_lt_mid : ∀ s ∈ Ico 0 t₁, phaseDiam (Θ s) ≤ D_mid := fun s hs ↦ by
          by_contra hgt'
          have hs_mem : s ∈ B_set := ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, (not_le.mp hgt').le⟩
          exact hs.2.not_ge (csInf_le hB_bdd hs_mem)
        have ht₁_le_mid : phaseDiam (Θ t₁) ≤ D_mid := by
          have h_ici_mem : Ici (0 : ℝ) ∈ 𝓝[<] t₁ :=
            mem_of_superset (Ico_mem_nhdsLT ht₁_pos) fun u hu ↦ hu.1
          have hlim : Tendsto (fun u ↦ phaseDiam (Θ u)) (𝓝[<] t₁) (𝓝 (phaseDiam (Θ t₁))) :=
            (continuous_phaseDiam.comp_continuousOn hSol.continuousOn_Θ t₁
              ht₁_mem.1.1).tendsto.mono_left (nhdsWithin_le_of_mem h_ici_mem)
          have hev : ∀ᶠ u in 𝓝[<] t₁, phaseDiam (Θ u) ≤ D_mid := by
            filter_upwards [Ico_mem_nhdsLT ht₁_pos] with u hu
            exact h_lt_mid u hu
          exact isClosed_Iic.mem_of_tendsto hlim hev
        refine ⟨t₁, ht₁_mem.1, fun s hs ↦ ?_, hD_gt_D0.trans_le ht₁_mem.2⟩
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · exact ht₁_le_mid
        · exact h_lt_mid s ⟨hs.1, hlt⟩
      · exact ⟨t₀, ⟨ht₀, le_rfl⟩, fun s hs ↦ by_contra fun hge ↦ hne ⟨s, hs, (not_le.mp hge).le⟩,
          hD_gt⟩
    obtain ⟨t₁, ht₁_icc, h_le_mid, h_gt_D₀⟩ := ht₁_ex
    have hB0 : (Finset.univ : Finset (Fin N × Fin N)).sup' hS_ne
        (fun p ↦ Θ 0 p.1 - Θ 0 p.2) ≤ D₀ := by
      rw [hsup_eq_diam, hSol.Θ_zero]
    have hub := sup_le_of_deriv_nonpos_Icc hS_ne ht₁_icc.1 (fun p _ ↦
      (hΘ_cont p).mono (fun _ h ↦ h.1)) hB0 fun s hs p _ hsup hgt_ab ↦ by
      refine ⟨(hSol.hasDerivAt_Θ hs.1 p.1).fun_sub (hSol.hasDerivAt_Θ hs.1 p.2), ?_⟩
      rcases p with ⟨a, b⟩
      have hdiam_eq : Θ s a - Θ s b = phaseDiam (Θ s) := by rw [hsup, hsup_eq_diam]
      have hdiam_le : phaseDiam (Θ s) ≤ D_mid := h_le_mid s ⟨hs.1.le, hs.2⟩
      have hpos : 0 < Θ s a - Θ s b := hD₀_nn.trans_lt hgt_ab
      have hlt_pi : Θ s a - Θ s b < Real.pi := by linarith
      have hsin_nn : ∀ k : Fin N, 0 ≤ Real.sin (Θ s a - Θ s k) ∧ 0 ≤ Real.sin (Θ s k - Θ s b) :=
        fun k ↦ by
          have hak : Θ s a - Θ s k ≤ phaseDiam (Θ s) := (le_abs_self _).trans
            (abs_sub_le_phaseDiam _ _ _)
          have hkb : Θ s k - Θ s b ≤ phaseDiam (Θ s) := (le_abs_self _).trans
            (abs_sub_le_phaseDiam _ _ _)
          have hak0 : 0 ≤ Θ s a - Θ s k := by linarith
          have hkb0 : 0 ≤ Θ s k - Θ s b := by linarith
          exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi hak0 (by linarith),
            Real.sin_nonneg_of_nonneg_of_le_pi hkb0 (by linarith)⟩
      rw [swarmPhaseDeriv_def, swarmPhaseDeriv_def, hν_eq a b, add_sub_add_left_eq_sub, ← mul_sub]
      have h1 : ∑ k ∈ Finset.univ.erase a,
          Real.sin (Θ s k - Θ s a) * ‖X s k - X s a‖ ^ (-S.γ) ≤ 0 :=
        Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonpos_of_nonneg (by
          rw [show Θ s k - Θ s a = -(Θ s a - Θ s k) by ring, Real.sin_neg, neg_nonpos]
          exact (hsin_nn k).1) (Real.rpow_nonneg (norm_nonneg _) _)
      have h2 : 0 ≤ ∑ k ∈ Finset.univ.erase b,
          Real.sin (Θ s k - Θ s b) * ‖X s k - X s b‖ ^ (-S.γ) :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (hsin_nn k).2 (Real.rpow_nonneg (norm_nonneg _) _)
      have hcoef : 0 ≤ S.κ / (N : ℝ) := div_nonneg hκ.le hN_pos.le
      exact mul_nonpos_of_nonneg_of_nonpos hcoef (by linarith)
    have ht₁_le := hub t₁ ⟨ht₁_icc.1, le_rfl⟩
    rw [hsup_eq_diam] at ht₁_le; linarith
  let w_min : ℝ := min (δ₁ ^ (-S.γ)) (δ_inf ^ (-S.γ))
  have hw_min_pos : 0 < w_min := lt_min (Real.rpow_pos_of_pos hδ₁ _) (Real.rpow_pos_of_pos hδ_inf _)
  have hw_le : ∀ t ≥ 0, ∀ {i j : Fin N}, i ≠ j → w_min ≤ ‖X t j - X t i‖ ^ (-S.γ) :=
    fun t ht i j hij ↦ by
      rcases le_or_gt (-S.γ) 0 with hγ | hγ
      · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos
          (norm_pos_iff.mpr (sub_ne_zero.mpr (isNoncollisional_iff.mp
            (hSol.noncollisional ht) j i hij.symm))) ((norm_le_maxDist (X t) j i).trans
            (hmax t ht)) hγ)
      · exact (min_le_left _ _).trans (Real.rpow_le_rpow hδ₁.le
          ((hmin t ht).trans (minDist_le_norm (X t) hij.symm)) hγ.le)
  let c_sin : ℝ := min (2 / Real.pi) (2 * (Real.pi - D₀) / Real.pi ^ 2)
  have hc_sin_pos : 0 < c_sin := lt_min (div_pos two_pos Real.pi_pos)
    (div_pos (mul_pos two_pos (sub_pos.mpr hΘ₀)) (sq_pos_of_pos Real.pi_pos))
  have hsin_lb : ∀ x ∈ Icc (0 : ℝ) D₀, c_sin * x ≤ Real.sin x := fun x hx ↦ by
    rcases le_total x (Real.pi / 2) with hpi2 | hpi2
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hx.1).trans (Real.mul_le_sin hx.1 hpi2)
    · have h1 : 0 ≤ Real.pi - x := by linarith [hx.2, hΘ₀]
      have h2 : Real.pi - x ≤ Real.pi / 2 := by linarith
      rw [← Real.sin_pi_sub x]
      have h3 := Real.mul_le_sin h1 h2
      have h4 : 2 / Real.pi * (Real.pi - D₀) ≤ Real.sin (Real.pi - x) :=
        (mul_le_mul_of_nonneg_left (by linarith [hx.2]) (div_pos two_pos Real.pi_pos).le).trans h3
      have h5 : (2 * (Real.pi - D₀) / Real.pi ^ 2) * Real.pi = 2 / Real.pi * (Real.pi - D₀) := by
        field_simp [Real.pi_pos.ne']
      have h6 : c_sin * x ≤ (2 * (Real.pi - D₀) / Real.pi ^ 2) * Real.pi := by
        refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hx.1).trans ?_
        exact mul_le_mul_of_nonneg_left (hx.2.trans hΘ₀.le) (by positivity)
      linarith
  let c_θ : ℝ := (2 * S.κ * w_min / N) * c_sin
  have hc_θ_pos : 0 < c_θ := by positivity
  refine ⟨c_θ, hc_θ_pos, fun t ht ↦ ?_⟩
  let g : Fin N × Fin N → ℝ → ℝ := fun p s ↦ Real.exp (c_θ * s) * (Θ s p.1 - Θ s p.2)
  have hg_cont : ∀ p ∈ (Finset.univ : Finset (Fin N × Fin N)), ContinuousOn (g p) (Icc 0 t) :=
    fun p _ ↦ (Continuous.continuousOn (by fun_prop)).mul ((hΘ_cont p).mono fun _ h ↦ h.1)
  have hB0 : (Finset.univ : Finset (Fin N × Fin N)).sup' hS_ne (fun p ↦ g p 0) ≤ D₀ := by
    rw [Finset.sup'_le_iff]; intro p _
    simp only [g, mul_zero, Real.exp_zero, one_mul, hSol.Θ_zero]
    exact (le_abs_self _).trans (abs_sub_le_phaseDiam _ _ _)
  have hub := sup_le_of_deriv_nonpos_Icc hS_ne ht hg_cont hB0
    fun s hs p _ hsup hgt_ab ↦ by
      have hexp_pos : 0 < Real.exp (c_θ * s) := Real.exp_pos _
      have hexp_d : HasDerivAt (fun τ ↦ Real.exp (c_θ * τ)) (c_θ * Real.exp (c_θ * s)) s :=
        (((hasDerivAt_id' s).const_mul c_θ).exp).congr_deriv (by ring)
      have hdiff_d := (hSol.hasDerivAt_Θ hs.1 p.1).fun_sub (hSol.hasDerivAt_Θ hs.1 p.2)
      refine ⟨hexp_d.fun_mul hdiff_d, ?_⟩
      rcases p with ⟨a, b⟩
      have hsup_ab : Θ s a - Θ s b = phaseDiam (Θ s) := by
        rw [← hsup_eq_diam]; refine le_antisymm (Finset.le_sup' (fun p : Fin N × Fin N ↦
          Θ s p.1 - Θ s p.2) (Finset.mem_univ (a, b))) ?_
        rw [Finset.sup'_le_iff]; intro q _
        have hq := (Finset.le_sup' (fun p : Fin N × Fin N ↦ g p s) (Finset.mem_univ q)).trans_eq
          hsup.symm
        exact (mul_le_mul_iff_right₀ hexp_pos).mp hq
      have hpos_ab : 0 < Θ s a - Θ s b := by
        have h0 := hD₀_nn.trans_lt hgt_ab; dsimp [g] at h0
        exact (mul_pos_iff_of_pos_left hexp_pos).mp h0
      have hab : a ≠ b := fun heq ↦ by subst heq; linarith
      have h_le_D₀_s : Θ s a - Θ s b ≤ D₀ := hsup_ab ▸ h_le_D₀ s hs.1.le
      have hsin_nn : ∀ k : Fin N, 0 ≤ Real.sin (Θ s a - Θ s k) ∧ 0 ≤ Real.sin (Θ s k - Θ s b) :=
        fun k ↦ by
          have hak : Θ s a - Θ s k ≤ phaseDiam (Θ s) := (le_abs_self _).trans
            (abs_sub_le_phaseDiam _ _ _)
          have hkb : Θ s k - Θ s b ≤ phaseDiam (Θ s) := (le_abs_self _).trans
            (abs_sub_le_phaseDiam _ _ _)
          exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith),
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)⟩
      have ha_sum : ∑ k ∈ Finset.univ.erase a,
          Real.sin (Θ s k - Θ s a) * ‖X s k - X s a‖ ^ (-S.γ) ≤
          -(Real.sin (Θ s a - Θ s b) * w_min) := by
        rw [← Finset.add_sum_erase (Finset.univ.erase a) _ (Finset.mem_erase.mpr ⟨hab.symm,
          Finset.mem_univ b⟩)]
        have hrest : ∑ k ∈ (Finset.univ.erase a).erase b,
            Real.sin (Θ s k - Θ s a) * ‖X s k - X s a‖ ^ (-S.γ) ≤ 0 :=
          Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonpos_of_nonneg (by
            rw [show Θ s k - Θ s a = -(Θ s a - Θ s k) by ring, Real.sin_neg, neg_nonpos]
            exact (hsin_nn k).1) (Real.rpow_nonneg (norm_nonneg _) _)
        have hfirst : Real.sin (Θ s b - Θ s a) * ‖X s b - X s a‖ ^ (-S.γ) ≤
            -(Real.sin (Θ s a - Θ s b) * w_min) := by
          rw [show Θ s b - Θ s a = -(Θ s a - Θ s b) by ring, Real.sin_neg, neg_mul, neg_le_neg_iff]
          exact mul_le_mul_of_nonneg_left (hw_le s hs.1.le hab) (hsin_nn b).1
        linarith
      have hb_sum : Real.sin (Θ s a - Θ s b) * w_min ≤
          ∑ k ∈ Finset.univ.erase b, Real.sin (Θ s k - Θ s b) * ‖X s k - X s b‖ ^ (-S.γ) := by
        rw [← Finset.add_sum_erase (Finset.univ.erase b) _ (Finset.mem_erase.mpr ⟨hab,
          Finset.mem_univ a⟩)]
        have hrest : 0 ≤ ∑ k ∈ (Finset.univ.erase b).erase a,
            Real.sin (Θ s k - Θ s b) * ‖X s k - X s b‖ ^ (-S.γ) :=
          Finset.sum_nonneg fun k _ ↦ mul_nonneg (hsin_nn k).2
            (Real.rpow_nonneg (norm_nonneg _) _)
        have hfirst : Real.sin (Θ s a - Θ s b) * w_min ≤
            Real.sin (Θ s a - Θ s b) * ‖X s a - X s b‖ ^ (-S.γ) :=
          mul_le_mul_of_nonneg_left (hw_le s hs.1.le hab.symm) (hsin_nn a).2
        linarith
      have hderiv_le : swarmPhaseDeriv S (X s) (Θ s) a - swarmPhaseDeriv S (X s) (Θ s) b ≤
          -c_θ * (Θ s a - Θ s b) := by
        rw [swarmPhaseDeriv_def, swarmPhaseDeriv_def, hν_eq a b]
        have h1 : (S.κ / (N : ℝ)) * (∑ k ∈ Finset.univ.erase a,
            Real.sin (Θ s k - Θ s a) * ‖X s k - X s a‖ ^ (-S.γ) -
            ∑ k ∈ Finset.univ.erase b, Real.sin (Θ s k - Θ s b) * ‖X s k - X s b‖ ^ (-S.γ)) ≤
            -(2 * S.κ * w_min / N) * Real.sin (Θ s a - Θ s b) := by
          have hsub : ∑ k ∈ Finset.univ.erase a,
              Real.sin (Θ s k - Θ s a) * ‖X s k - X s a‖ ^ (-S.γ) -
              ∑ k ∈ Finset.univ.erase b, Real.sin (Θ s k - Θ s b) * ‖X s k - X s b‖ ^ (-S.γ) ≤
              -(2 * (Real.sin (Θ s a - Θ s b) * w_min)) := by linarith
          have hmul := mul_le_mul_of_nonneg_left hsub (div_pos hκ hN_pos).le
          linarith [show (S.κ / (N : ℝ)) * -(2 * (Real.sin (Θ s a - Θ s b) * w_min)) =
            -(2 * S.κ * w_min / N) * Real.sin (Θ s a - Θ s b) by ring]
        have h2 := mul_le_mul_of_nonneg_left (hsin_lb (Θ s a - Θ s b) ⟨hpos_ab.le, h_le_D₀_s⟩)
          (div_nonneg (mul_nonneg (mul_nonneg zero_le_two hκ.le) hw_min_pos.le) hN_pos.le)
        have h3 : (S.ν a + (S.κ / ↑N) * ∑ j ∈ Finset.univ.erase a,
              Real.sin (Θ s j - Θ s a) * ‖X s j - X s a‖ ^ (-S.γ)) -
            (S.ν a + (S.κ / ↑N) * ∑ j ∈ Finset.univ.erase b,
              Real.sin (Θ s j - Θ s b) * ‖X s j - X s b‖ ^ (-S.γ)) =
            (S.κ / ↑N) * (∑ j ∈ Finset.univ.erase a,
              Real.sin (Θ s j - Θ s a) * ‖X s j - X s a‖ ^ (-S.γ) -
              ∑ j ∈ Finset.univ.erase b, Real.sin (Θ s j - Θ s b) * ‖X s j - X s b‖ ^ (-S.γ)) := by
          ring
        dsimp [c_θ] at *; linarith
      have hsum_le : c_θ * (Θ s a - Θ s b) +
          (swarmPhaseDeriv S (X s) (Θ s) a - swarmPhaseDeriv S (X s) (Θ s) b) ≤ 0 := by linarith
      calc c_θ * Real.exp (c_θ * s) * (Θ s a - Θ s b) +
            Real.exp (c_θ * s) *
              (swarmPhaseDeriv S (X s) (Θ s) a - swarmPhaseDeriv S (X s) (Θ s) b)
          = Real.exp (c_θ * s) * (c_θ * (Θ s a - Θ s b) +
              (swarmPhaseDeriv S (X s) (Θ s) a - swarmPhaseDeriv S (X s) (Θ s) b)) := by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hexp_pos.le hsum_le
  have hsup_le := hub t ⟨ht, le_rfl⟩
  obtain ⟨i, j, hij⟩ := exists_pair_eq_phaseDiam hN1 (Θ t)
  have h1 := (Finset.le_sup' (fun p : Fin N × Fin N ↦ g p t) (Finset.mem_univ (i, j))).trans hsup_le
  dsimp [g] at h1; rw [hij] at h1
  have hexp_pos : 0 < Real.exp (c_θ * t) := Real.exp_pos _
  have h2 := (le_div_iff₀' hexp_pos).mpr h1
  rw [div_eq_mul_inv, ← Real.exp_neg, ← neg_mul] at h2; exact h2

private lemma analyticAt_norm_sq_particleSub_sw {N d : ℕ} (i j : Fin N)
    (X : EuclideanSpace ℝ (Fin N × Fin d)) :
    AnalyticAt ℝ (fun Y ↦ ‖particleProj j Y - particleProj i Y‖ ^ 2) X := by
  have hfn : (fun Y ↦ ‖particleProj j Y - particleProj i Y‖ ^ 2) =
      fun Y ↦ ∑ m : Fin d,
        ((EuclideanSpace.proj m).comp (particleProj j - particleProj i) Y) ^ 2 := by
    ext Y; simp [EuclideanSpace.real_norm_sq_eq]
  rw [hfn]
  exact Finset.univ.analyticAt_fun_sum fun m _ ↦
    (((EuclideanSpace.proj m).comp (particleProj j - particleProj i)).analyticAt X).pow 2

private lemma hasFDerivAt_half_sum_pairPotential_sw {N d : ℕ} (p : ℝ)
    {X : EuclideanSpace ℝ (Fin N × Fin d)} (hX : X ∈ noncollisionalSet N d) :
    HasFDerivAt
      (fun Y ↦ (1 / 2 : ℝ) * ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a,
        pairPotential p (‖particleProj b Y - particleProj a Y‖ ^ 2))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N × Fin d))
        (flockSpaceCLE N d fun i ↦
          -∑ j ∈ Finset.univ.erase i,
            (‖particleProj j X - particleProj i X‖ ^ (-p)) •
              (particleProj j X - particleProj i X))) X := by
  let x : Fin N → EuclideanSpace ℝ (Fin d) := fun k ↦ particleProj k X
  have hx_pos : ∀ a b : Fin N, b ≠ a → 0 < ‖x b - x a‖ := fun a b hba ↦
    mem_noncollisionalSet_iff.mp hX b a hba
  have hterm : ∀ a : Fin N, ∀ b ∈ Finset.univ.erase a,
      HasFDerivAt (fun Y ↦ pairPotential p (‖particleProj b Y - particleProj a Y‖ ^ 2))
        (((1 / 2 : ℝ) * (‖x b - x a‖ ^ 2) ^ (-p / 2)) •
          (2 • (innerSL ℝ (x b - x a)).comp (particleProj b - particleProj a))) X :=
    fun a b hb ↦ (hasDerivAt_pairPotential p
      (sq_pos_of_pos (hx_pos a b (Finset.ne_of_mem_erase hb)))).comp_hasFDerivAt X
        ((particleProj b - particleProj a).hasFDerivAt.norm_sq)
  refine (((HasFDerivAt.fun_sum fun a _ ↦ HasFDerivAt.fun_sum fun b hb ↦ hterm a b hb).const_mul
    (1 / 2 : ℝ))).congr_fderiv ?_
  ext H
  let h : Fin N → EuclideanSpace ℝ (Fin d) := fun k ↦ particleProj k H
  let w : Fin N → Fin N → EuclideanSpace ℝ (Fin d) := fun a b ↦
    if b = a then 0 else (‖x b - x a‖ ^ (-p)) • (x b - x a)
  have hw_skew : ∀ a b : Fin N, w b a = -w a b := fun a b ↦ by
    by_cases hba : b = a
    · subst hba; simp [w]
    · simp only [w, hba, Ne.symm hba, ↓reduceIte, norm_sub_rev (x a) (x b), ← smul_neg, neg_sub]
  have hlhs : ((1 / 2 : ℝ) • ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a,
      (((1 / 2 : ℝ) * (‖x b - x a‖ ^ 2) ^ (-p / 2)) •
        (2 • (innerSL ℝ (x b - x a)).comp (particleProj b - particleProj a)))) H =
      (1 / 2 : ℝ) * ∑ a : Fin N, ∑ b : Fin N, (⟪w a b, h b⟫ - ⟪w a b, h a⟫) := by
    simp only [_root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
      _root_.sub_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul]
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ (fun b ↦ ⟪w a b, h b⟫ - ⟪w a b, h a⟫)
      (Finset.mem_univ a)]
    simp only [w, ↓reduceIte, inner_zero_left, sub_self, zero_add]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hba : b ≠ a := Finset.ne_of_mem_erase hb
    have hpos := hx_pos a b hba
    have hrpow : (‖x b - x a‖ ^ 2) ^ (-p / 2) = ‖x b - x a‖ ^ (-p) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hpos.le, show 2 * (-p / 2) = -p by ring]
    simp only [hba, ↓reduceIte, x, h, hrpow, inner_sub_right, inner_smul_left,
      RCLike.conj_to_real]; ring
  have hsum_b : (∑ a : Fin N, ∑ b : Fin N, ⟪w a b, h b⟫) =
      -(∑ i : Fin N, ∑ j : Fin N, ⟪w i j, h i⟫) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hw_skew i j, inner_neg_left]
  have hrhs : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N × Fin d))
      (flockSpaceCLE N d fun i ↦
        -∑ j ∈ Finset.univ.erase i, (‖x j - x i‖ ^ (-p)) • (x j - x i))) H =
      -(∑ i : Fin N, ∑ j : Fin N, ⟪w i j, h i⟫) := by
    rw [InnerProductSpace.toDual_apply_apply, inner_flockSpace_eq_sum]
    simp only [particleProj_flockSpaceCLE, inner_neg_left, Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_inner, ← Finset.add_sum_erase Finset.univ (fun j ↦ ⟪w i j, h i⟫) (Finset.mem_univ i)]
    simp only [w, ↓reduceIte, inner_zero_left, zero_add]
    exact Finset.sum_congr rfl fun j hj ↦ by simp only [Finset.ne_of_mem_erase hj, ↓reduceIte, h]
  rw [hlhs, hrhs]; simp_rw [Finset.sum_sub_distrib, hsum_b]; ring

/-- **Theorem 2.1 (`\label{T2.1}`, `SIR.tex` lines 340–348)**: for the Kuramoto-cosine swarmalator
system `\eqref{B-8}` (`|J| < 1`), under zero mean natural velocity `∑ i, w i = 0`, `0 < κ`,
`freqDiam = 0`, `phaseDiam Θ₀ < π` (generalizing `0 < phaseDiam Θ₀ < π` to allow initially
synchronized phases), and either `(ℱ1)` or repaired `(ℱ2)`, every global solution `(X, Θ)`
converges as `t → +∞` to an equilibrium configuration `X_inf`. -/
theorem theorem_2_1 {N d : ℕ} (hN : 2 ≤ N)
    (α β γ κ J : ℝ) (hα : 1 ≤ α) (hαβ : α < β) (hJ : |J| < 1)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) (ν : Fin N → ℝ) (hw_sum : ∑ i : Fin N, w i = 0)
    (hκ : 0 < κ) {X₀ : Fin N → EuclideanSpace ℝ (Fin d)} {Θ₀ : Fin N → ℝ}
    {X : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {Θ : ℝ → Fin N → ℝ}
    (hSol : IsSwarmalatorSolution (kuramotoSwarmalatorCoupling hN α β γ κ J hα hαβ hJ w ν)
      X₀ Θ₀ X Θ)
    (hfreq : (kuramotoSwarmalatorCoupling hN α β γ κ J hα hαβ hJ w ν).freqDiam = 0)
    (hΘ₀_lt : phaseDiam Θ₀ < Real.pi)
    (hF : let S := kuramotoSwarmalatorCoupling hN α β γ κ J hα hαβ hJ w ν
      (S.α = 1 ∧ S.velDiam < S.gamma1) ∨
      (1 < S.α ∧ (N = 2 ∨ ∀ t ≥ 0, (S.Mr / S.ma) ^ (1 / (S.β - S.α)) ≤ minDist (X t)) ∧
        ∃ R > 0, maxDist X₀ ≤ R ∧ S.diamRate R ≤ 0)) :
    ∃ X_inf : Fin N → EuclideanSpace ℝ (Fin d), Tendsto X atTop (𝓝 X_inf) := by
  let S := kuramotoSwarmalatorCoupling hN α β γ κ J hα hαβ hJ w ν
  have hX₀ : 0 < minDist X₀ := (minDist_pos_iff S.hN).mpr (hSol.X_zero ▸ hSol.noncollisional le_rfl)
  let δ₁ := swarmMinDistLowerBound S X₀
  have hδ₁ : 0 < δ₁ := swarmMinDistLowerBound_pos S hX₀
  have hmin : ∀ t ≥ 0, δ₁ ≤ minDist (X t) := minDist_ge_of_isSwarmalatorSolution S hX₀ hSol
  obtain ⟨δ_inf, hδ_inf, hmax⟩ := proposition_2_3 hSol hF
  have hSκ : 0 < S.κ := by dsimp [S]; rw [kuramotoSwarmalatorCoupling_κ]; exact hκ
  obtain ⟨c_θ, hc_θ, hphase⟩ := phaseDiam_exp_decay_of_dist_bounds hSκ hfreq hSol hΘ₀_lt hδ₁ hmin
    hδ_inf hmax
  have hcm : ∀ t ≥ 0, ∑ i : Fin N, X t i = ∑ i : Fin N, X₀ i := fun t ht ↦ by
    have hd : ∀ s ∈ Icc 0 t, HasDerivWithinAt (fun τ ↦ ∑ i : Fin N, X τ i) 0 (Icc 0 t) s :=
      fun s hs ↦ by
        have h1 : HasDerivWithinAt (fun τ ↦ ∑ i : Fin N, X τ i)
            (∑ i : Fin N, swarmPosDeriv S (X s) (Θ s) i) (Icc 0 t) s :=
          HasDerivWithinAt.fun_sum fun i _ ↦
            (hSol.hasDerivWithinAt_X hs.1 i).mono Icc_subset_Ici_self
        rw [sum_swarmPosDeriv S (X s) (Θ s)] at h1
        dsimp only [S] at h1
        rwa [kuramotoSwarmalatorCoupling_w, hw_sum] at h1
    exact (isPreconnected_Icc.eq_of_hasDerivWithinAt_zero hd ⟨ht, le_rfl⟩
      ⟨le_rfl, ht⟩).trans (by rw [hSol.X_zero])
  let E := EuclideanSpace ℝ (Fin N × Fin d)
  let V : E → ℝ := fun Y ↦ ((1 + J) / (2 * N)) * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      pairPotential α (‖particleProj j Y - particleProj i Y‖ ^ 2)) -
    ((1 : ℝ) / (2 * N)) * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      pairPotential β (‖particleProj j Y - particleProj i Y‖ ^ 2)) -
    ⟪flockSpaceCLE N d w, Y⟫
  have hV_an : AnalyticOnNhd ℝ V (noncollisionalSet N d) := fun Y hY ↦ by
    have hsum : ∀ p : ℝ, AnalyticAt ℝ
        (fun Z ↦ ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          pairPotential p (‖particleProj j Z - particleProj i Z‖ ^ 2)) Y := fun p ↦
      Finset.univ.analyticAt_fun_sum fun i _ ↦ (Finset.univ.erase i).analyticAt_fun_sum fun j hj ↦
        AnalyticAt.comp (f := fun Z ↦ ‖particleProj j Z - particleProj i Z‖ ^ 2)
          (g := pairPotential p)
          (analyticAt_pairPotential p (sq_pos_of_pos (mem_noncollisionalSet_iff.mp hY j i
            (Finset.ne_of_mem_erase hj)))) (analyticAt_norm_sq_particleSub_sw i j Y)
    have hlin : AnalyticAt ℝ (fun Z ↦ ⟪flockSpaceCLE N d w, Z⟫) Y :=
      (innerSL ℝ (flockSpaceCLE N d w)).analyticAt Y
    exact (((hsum α).const_smul (c := (1 + J) / (2 * (N : ℝ)))).sub
      ((hsum β).const_smul (c := (1 : ℝ) / (2 * (N : ℝ))))).sub hlin
  let asymp : (Fin N → EuclideanSpace ℝ (Fin d)) → Fin N → EuclideanSpace ℝ (Fin d) :=
    fun x i ↦ w i + ((1 + J) / N) • ∑ j ∈ Finset.univ.erase i,
        (‖x j - x i‖ ^ (-α)) • (x j - x i) +
      ((1 : ℝ) / N) • ∑ j ∈ Finset.univ.erase i, (‖x i - x j‖ ^ (-β)) • (x i - x j)
  have hgrad_V : ∀ {x : Fin N → EuclideanSpace ℝ (Fin d)}, IsNoncollisional x →
      -gradient V (flockSpaceCLE N d x) = flockSpaceCLE N d (asymp x) := fun {x} hx ↦ by
    let Y := flockSpaceCLE N d x
    have hY : Y ∈ noncollisionalSet N d := mem_noncollisionalSet_iff.mpr fun i j hij ↦ by
      simp only [Y, particleProj_flockSpaceCLE, norm_pos_iff, sub_ne_zero]
      exact isNoncollisional_iff.mp hx i j hij
    have hfn : V = fun Z : E ↦
        ((1 + J) / N) * ((1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          pairPotential α (‖particleProj j Z - particleProj i Z‖ ^ 2)) -
        ((1 : ℝ) / N) * ((1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          pairPotential β (‖particleProj j Z - particleProj i Z‖ ^ 2)) -
        ⟪flockSpaceCLE N d w, Z⟫ := by ext Z; dsimp [V]; ring
    have hfd : HasFDerivAt V (InnerProductSpace.toDual ℝ E (-(flockSpaceCLE N d (asymp x)))) Y := by
      rw [hfn]
      have h1 := ((hasFDerivAt_half_sum_pairPotential_sw α hY).const_mul ((1 + J) / N)).sub
        ((hasFDerivAt_half_sum_pairPotential_sw β hY).const_mul ((1 : ℝ) / N))
      have hlin := (innerSL ℝ (flockSpaceCLE N d w)).hasFDerivAt (x := Y)
      refine (h1.sub hlin).congr_fderiv ?_
      let D := InnerProductSpace.toDual ℝ E
      have hlin_eq : innerSL ℝ (flockSpaceCLE N d w) = D (flockSpaceCLE N d w) := by
        ext H; dsimp [D]; rw [InnerProductSpace.toDual_apply_apply]
      rw [hlin_eq]
      change _ • D _ - _ • D _ - D _ = D _
      rw [← D.map_smul, ← D.map_smul, ← D.map_sub, ← D.map_sub]
      congr 1
      rw [← map_neg, ← (flockSpaceCLE N d).map_smul, ← (flockSpaceCLE N d).map_smul,
        ← (flockSpaceCLE N d).map_sub, ← (flockSpaceCLE N d).map_sub]
      congr 1; funext i
      dsimp only [Y, asymp]
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, particleProj_flockSpaceCLE, smul_neg]
      have hβ_eq : ∑ j ∈ Finset.univ.erase i, ‖x j - x i‖ ^ (-β) • (x j - x i) =
          -∑ j ∈ Finset.univ.erase i, ‖x i - x j‖ ^ (-β) • (x i - x j) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [norm_sub_rev (x j) (x i), ← smul_neg, neg_sub]
      rw [hβ_eq, smul_neg]; abel
    have hg := (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
    rw [hg, neg_neg]
  let R₀ : ℝ := ‖(1 / (N : ℝ)) • ∑ k : Fin N, X₀ k‖ + δ_inf
  have hR₀_pos : 0 < R₀ := add_pos_of_nonneg_of_pos (norm_nonneg _) hδ_inf
  let R_max : ℝ := Real.sqrt N * R₀
  let K : Set E := Metric.closedBall 0 R_max ∩ {Y | δ₁ ≤ minDist ((flockSpaceCLE N d).symm Y)}
  have hK_comp : IsCompact K := (isCompact_closedBall (0 : E) R_max).inter_right
    (isClosed_le continuous_const (continuous_minDist.comp (flockSpaceCLE N d).symm.continuous))
  have hK_sub : K ⊆ noncollisionalSet N d := fun Y hY ↦
    mem_noncollisionalSet_iff.mpr fun i j hij ↦ by
      simp only [particleProj_apply]
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (isNoncollisional_iff.mp
        ((minDist_pos_iff S.hN).mp (hδ₁.trans_le hY.2)) i j hij))
  let y : ℝ → E := fun t ↦ flockSpaceCLE N d (X t)
  have hy_cont : ContinuousOn y (Ici 0) :=
    (flockSpaceCLE N d).continuous.comp_continuousOn hSol.continuousOn_X
  have hy_mem : ∀ t ≥ (0 : ℝ), y t ∈ K := fun t ht ↦ by
    refine ⟨?_, by simpa [y] using hmin t ht⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖y t‖ ^ 2 ≤ R_max ^ 2 := by
      rw [norm_sq_flockSpaceCLE_eq_sum]
      have hterm : ∀ i : Fin N, ‖X t i‖ ^ 2 ≤ R₀ ^ 2 := fun i ↦ by
        refine (sq_le_sq₀ (norm_nonneg _) hR₀_pos.le).mpr ?_
        have hdecomp : X t i = (1 / (N : ℝ)) • (∑ k : Fin N, X₀ k) +
            (1 / (N : ℝ)) • ∑ k : Fin N, (X t i - X t k) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            ← Nat.cast_smul_eq_nsmul ℝ N (X t i), hcm t ht, smul_sub, smul_smul,
            one_div_mul_cancel S.N_pos.ne', one_smul, add_sub_cancel]
        rw [hdecomp]; refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr S.N_pos)]
        have hsum_le : ‖∑ k : Fin N, (X t i - X t k)‖ ≤ (N : ℝ) * δ_inf :=
          (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun k _ ↦
            (norm_le_maxDist (X t) i k).trans (hmax t ht)).trans_eq (by simp)
        exact (mul_le_mul_of_nonneg_left hsum_le (one_div_pos.mpr S.N_pos).le).trans_eq
          (by field_simp [S.N_pos.ne'])
      exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by simp [R_max, mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg N)])
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hR₀_pos.le)
  let B_vel : ℝ := (∑ i : Fin N, ‖w i‖) + S.Ma * δ₁ ^ (1 - α) + S.Mr * δ₁ ^ (1 - β)
  let M_vel : ℝ := Real.sqrt N * B_vel
  have hB_vel_nn : 0 ≤ B_vel := by
    have := S.Ma_pos; have := S.Mr_pos
    have hw_nn : 0 ≤ ∑ i : Fin N, ‖w i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    positivity
  have hM_vel_nn : 0 ≤ M_vel := mul_nonneg (Real.sqrt_nonneg _) hB_vel_nn
  let y' : ℝ → E := fun t ↦ flockSpaceCLE N d (swarmPosDeriv S (X t) (Θ t))
  have hy_d_within : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (y' t) (Ici 0) t := fun t ht ↦
    (flockSpaceCLE N d).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
      (hasDerivWithinAt_pi.mpr fun i ↦ hSol.hasDerivWithinAt_X ht i)
  have hy'_le : ∀ t ∈ Ici (0 : ℝ), ‖y' t‖ ≤ M_vel := fun t ht ↦ by
    have hpos_le : ∀ i : Fin N, ‖swarmPosDeriv S (X t) (Θ t) i‖ ≤ B_vel := fun i ↦ by
      have hterm : ∀ j ∈ Finset.univ.erase i,
          ‖(S.Ψa (Θ t j - Θ t i) * ‖X t j - X t i‖ ^ (-α) -
            S.Ψr (Θ t j - Θ t i) * ‖X t j - X t i‖ ^ (-β)) • (X t j - X t i)‖ ≤
          S.Ma * δ₁ ^ (1 - α) + S.Mr * δ₁ ^ (1 - β) := fun j hj ↦ by
        have hr_ge := (hmin t ht).trans (minDist_le_norm (X t) (Finset.ne_of_mem_erase hj))
        have hr_pos := hδ₁.trans_le hr_ge
        rw [norm_smul, Real.norm_eq_abs]
        have habs : |S.Ψa (Θ t j - Θ t i) * ‖X t j - X t i‖ ^ (-α) -
            S.Ψr (Θ t j - Θ t i) * ‖X t j - X t i‖ ^ (-β)| ≤
            S.Ma * ‖X t j - X t i‖ ^ (-α) + S.Mr * ‖X t j - X t i‖ ^ (-β) :=
          (abs_sub _ _).trans (add_le_add
            (by rw [abs_of_nonneg (mul_nonneg (S.hma.le.trans (S.hΨa_mem _).1)
                  (Real.rpow_pos_of_pos hr_pos (-α)).le)]
                exact mul_le_mul_of_nonneg_right (S.hΨa_mem _).2
                  (Real.rpow_pos_of_pos hr_pos (-α)).le)
            (by rw [abs_of_nonneg (mul_nonneg (S.hmr.le.trans (S.hΨr_mem _).1)
                  (Real.rpow_pos_of_pos hr_pos (-β)).le)]
                exact mul_le_mul_of_nonneg_right (S.hΨr_mem _).2
                  (Real.rpow_pos_of_pos hr_pos (-β)).le))
        refine (mul_le_mul_of_nonneg_right habs hr_pos.le).trans ?_
        rw [add_mul, mul_assoc, mul_assoc, ← Real.rpow_add_one hr_pos.ne',
          ← Real.rpow_add_one hr_pos.ne', show -α + 1 = 1 - α by ring,
          show -β + 1 = 1 - β by ring]
        exact add_le_add (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hδ₁ hr_ge (by linarith)) S.Ma_pos.le)
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hδ₁ hr_ge
            (by linarith)) S.Mr_pos.le)
      have hsum := ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
      have hle_N : ((Finset.univ.erase i).card : ℝ) ≤ N := by
        exact_mod_cast (Finset.card_erase_le.trans_eq (Fintype.card_fin N))
      rw [swarmPosDeriv_def, kuramotoSwarmalatorCoupling_w, kuramotoSwarmalatorCoupling_α,
        kuramotoSwarmalatorCoupling_β]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, one_div, abs_of_pos (inv_pos.mpr S.N_pos)]
      have h1 := (mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_right hle_N
        (by have := S.Ma_pos; have := S.Mr_pos; positivity))) (inv_pos.mpr S.N_pos).le)
      rw [inv_mul_cancel_left₀ S.N_pos.ne'] at h1
      dsimp [B_vel]; linarith [Finset.single_le_sum (f := fun k : Fin N ↦ ‖w k‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)]
    have hsq : ‖y' t‖ ^ 2 ≤ M_vel ^ 2 := by
      rw [norm_sq_flockSpaceCLE_eq_sum]
      exact (Finset.sum_le_sum fun i _ ↦ (sq_le_sq₀ (norm_nonneg _) hB_vel_nn).mpr
        (hpos_le i)).trans_eq (by simp [M_vel, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)])
    exact le_of_sq_le_sq hsq hM_vel_nn
  have hy_uc : UniformContinuousOn y (Ici 0) :=
    ((convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le (C := M_vel.toNNReal)
      hy_d_within fun t ht ↦ NNReal.coe_le_coe.mp
        (by rw [coe_nnNorm, Real.coe_toNNReal _ hM_vel_nn]; exact hy'_le t ht)).uniformContinuousOn
  have hgrad_cont : ContinuousOn (gradient V) K := by
    intro Y hY
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
      ((hV_an.mono hK_sub) Y hY).eventually_analyticAt
    have hfd_an : AnalyticAt ℝ (fderiv ℝ V) Y :=
      AnalyticOnNhd.fderiv_of_isOpen hball Metric.isOpen_ball Y (Metric.mem_ball_self hr)
    have hgrad_eq : gradient V = (InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ V :=
      funext fun _ ↦ rfl
    rw [hgrad_eq]
    exact ((InnerProductSpace.toDual ℝ E).symm.continuous.continuousAt.comp
      hfd_an.continuousAt).continuousWithinAt
  have hgrad_uc : UniformContinuousOn (fun t ↦ ‖gradient V (y t)‖ ^ 2) (Ici 0) :=
    (hK_comp.uniformContinuousOn_of_continuous ((continuous_norm.pow 2).comp_continuousOn
      hgrad_cont)).comp hy_uc fun t ht ↦ hy_mem t ht
  let f : ℝ → E := fun t ↦ flockSpaceCLE N d fun i ↦ ((J : ℝ) / N) •
    ∑ j ∈ Finset.univ.erase i, ((Real.cos (Θ t j - Θ t i) - 1) * ‖X t j - X t i‖ ^ (-α)) •
      (X t j - X t i)
  have hD₀_nn : 0 ≤ phaseDiam Θ₀ := phaseDiam_nonneg Θ₀
  let C_f : ℝ := Real.sqrt N * |J| * δ₁ ^ (1 - α) * phaseDiam Θ₀ + 1
  have hC_f : 0 < C_f := by positivity
  have hf_le : ∀ t > (0 : ℝ), ‖f t‖ ≤ C_f * Real.exp (-c_θ * t) := fun t ht ↦ by
    have hpt : ∀ i : Fin N, ‖((J : ℝ) / N) • ∑ j ∈ Finset.univ.erase i,
        ((Real.cos (Θ t j - Θ t i) - 1) * ‖X t j - X t i‖ ^ (-α)) • (X t j - X t i)‖ ≤
        |J| * δ₁ ^ (1 - α) * phaseDiam Θ₀ * Real.exp (-c_θ * t) := fun i ↦ by
      have hterm : ∀ j ∈ Finset.univ.erase i,
          ‖((Real.cos (Θ t j - Θ t i) - 1) * ‖X t j - X t i‖ ^ (-α)) • (X t j - X t i)‖ ≤
          δ₁ ^ (1 - α) * (phaseDiam Θ₀ * Real.exp (-c_θ * t)) := fun j hj ↦ by
        have hr_ge := (hmin t ht.le).trans (minDist_le_norm (X t) (Finset.ne_of_mem_erase hj))
        have hr_pos := hδ₁.trans_le hr_ge
        have hcos := Real.lipschitzWith_cos.dist_le_mul (Θ t j - Θ t i) 0
        simp only [NNReal.coe_one, one_mul, Real.dist_eq, Real.cos_zero, sub_zero] at hcos
        have hth := hcos.trans ((abs_sub_le_phaseDiam (Θ t) j i).trans (hphase t ht.le))
        rw [norm_smul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.rpow_pos_of_pos hr_pos (-α)).le,
          mul_assoc, ← Real.rpow_add_one hr_pos.ne', show -α + 1 = 1 - α by ring]
        have hpow : ‖X t j - X t i‖ ^ (1 - α) ≤ δ₁ ^ (1 - α) :=
          Real.rpow_le_rpow_of_nonpos hδ₁ hr_ge (by linarith)
        exact (mul_le_mul hth hpow (Real.rpow_pos_of_pos hr_pos (1 - α)).le
          (by positivity)).trans_eq (mul_comm _ _)
      have hsum := ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
      have hle_N : ((Finset.univ.erase i).card : ℝ) ≤ N := by
        exact_mod_cast (Finset.card_erase_le.trans_eq (Fintype.card_fin N))
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos S.N_pos]
      have h1 := mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_right hle_N
        (by positivity))) (div_nonneg (abs_nonneg J) S.N_pos.le)
      refine h1.trans_eq ?_; field_simp [S.N_pos.ne']
    have hsq : ‖f t‖ ^ 2 ≤ (C_f * Real.exp (-c_θ * t)) ^ 2 := by
      rw [norm_sq_flockSpaceCLE_eq_sum]
      have hterm : ∀ i : Fin N, ‖_‖ ^ 2 ≤
          (|J| * δ₁ ^ (1 - α) * phaseDiam Θ₀ * Real.exp (-c_θ * t)) ^ 2 := fun i ↦
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hpt i)
      refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [show (N : ℝ) * (|J| * δ₁ ^ (1 - α) * phaseDiam Θ₀ * Real.exp (-c_θ * t)) ^ 2 =
        (Real.sqrt N * |J| * δ₁ ^ (1 - α) * phaseDiam Θ₀ * Real.exp (-c_θ * t)) ^ 2 by
        simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]; ring]
      exact (sq_le_sq₀ (by positivity) (by positivity)).mpr (mul_le_mul_of_nonneg_right
        (by dsimp [C_f]; linarith) (Real.exp_pos _).le)
    exact le_of_sq_le_sq hsq (by positivity)
  have hy_ode : ∀ t > (0 : ℝ), HasDerivAt y (-gradient V (y t) + f t) t := fun t ht ↦ by
    have hd : HasDerivAt y (y' t) t :=
      (flockSpaceCLE N d).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_pi.mpr fun i ↦ hSol.hasDerivAt_X ht i)
    refine hd.congr_deriv ?_
    dsimp [y, y', f]; rw [hgrad_V (hSol.noncollisional ht.le), ← map_add]
    congr 1; funext i
    simp only [Pi.add_apply, asymp]
    rw [swarmPosDeriv_def]; dsimp only [S]
    simp_rw [kuramotoSwarmalatorCoupling_w, kuramotoSwarmalatorCoupling_α,
      kuramotoSwarmalatorCoupling_β, kuramotoSwarmalatorCoupling_Ψa, kuramotoSwarmalatorCoupling_Ψr]
    rw [add_assoc, add_assoc]
    congr 1
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_sub_rev (X t i) (X t j), show X t i - X t j = -(X t j - X t i) by abel,
      smul_neg, smul_neg, smul_smul, smul_smul, smul_smul, smul_smul, ← neg_smul, ← add_smul,
      ← add_smul]
    congr 1; ring
  obtain ⟨Y_inf, _, _, hY_lim⟩ := ODE.exists_tendsto_of_perturbed_gradient_analytic hC_f hc_θ hf_le
    hK_comp hy_mem (hV_an.mono hK_sub) hgrad_uc hy_cont hy_ode
  exact ⟨(flockSpaceCLE N d).symm Y_inf, (((flockSpaceCLE N d).symm.continuous.tendsto Y_inf).comp
    hY_lim).congr fun t ↦ by simp [y]⟩

end Papers.arxiv_2110_15539
