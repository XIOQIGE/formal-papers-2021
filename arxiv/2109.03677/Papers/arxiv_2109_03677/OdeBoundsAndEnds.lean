module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Nunes da Silva, Keti Tenenblat,
   "Self-Similar Solutions to the Curvature Flow and its Inverse on the 2-dimensional Light
   Cone", arXiv:2109.03677, https://arxiv.org/abs/2109.03677, DOI:
   https://doi.org/10.1007/s10231-022-01240-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03677.EndpointFilters

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt

/-!
# Tail Boundedness and Global Extension (`Lemma c41`)

Formalization of Lemma `c41` from Section 2 of `Self_similar_cone2021.tex` (`lines 678–723`):
boundedness of $\alpha$ (or $\eta$) on a tail $(\omega_-, \bar{s})$ or $(\bar{s}, \omega_+)$
forces boundedness of $\tau$ (and $\eta$ in item `i`) and global extension of the maximal
interval $I$ to $-\infty$ (resp. $+\infty$).

## Main declarations

- `lem_c41_i_left`, `lem_c41_i_right`: item (i) for left and right tails.
- `lem_c41_ii_left`, `lem_c41_ii_right`: item (ii) for left and right tails.
- `lem_c41`: combined Lemma `c41`.

## Source correspondence

- `Self_similar_cone2021.tex` Section 2 (`Lemma c41`, lines 678–723).
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2109_03677

private lemma linear_deriv_lower_contradiction {f f' : ℝ → ℝ} {I : Set ℝ}
    {u L Mf : ℝ} (hIcc : Icc (u - L) u ⊆ I) (hL : 0 < L)
    (hd : ∀ t ∈ I, HasDerivAt f (f' t) t) (hf : ∀ t ∈ Icc (u - L) u, |f t| ≤ Mf)
    (hf' : (∀ t ∈ Icc (u - L) u, 1 ≤ f' t) ∨ (∀ t ∈ Icc (u - L) u, f' t ≤ -1))
    (hL_gt : 2 * Mf < L) : False := by
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : u - L < u)
    (fun t ht ↦ (hd t (hIcc ht)).continuousAt.continuousWithinAt)
    (fun t ht ↦ hd t (hIcc (Ioo_subset_Icc_self ht)))
  have hdiff : f u - f (u - L) = f' ξ * L := by
    have hne : u - (u - L) ≠ 0 := by linarith
    rw [eq_div_iff hne] at hslope; linarith
  have hbd : |f u - f (u - L)| ≤ 2 * Mf := by
    have h1 := abs_le.mp (hf u ⟨by linarith, le_rfl⟩)
    have h2 := abs_le.mp (hf (u - L) ⟨le_rfl, by linarith⟩)
    rw [abs_le]; constructor <;> linarith
  have hξcc := Ioo_subset_Icc_self hξ
  rcases hf' with hpos | hneg
  · linarith [abs_le.mp hbd, mul_le_mul_of_nonneg_right (hpos ξ hξcc) hL.le]
  · linarith [abs_le.mp hbd, mul_le_mul_of_nonneg_right (hneg ξ hξcc) hL.le]

private lemma lem_c41_i_left_core {a c : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) (hγ : |ssInvariant (ψ 0)| ≤ 1) {sbar : ℝ} (hsbar : sbar ∈ I)
    (hmono : (¬ ∃ M : ℝ, ∀ s ∈ I ∩ Iio sbar, ‖ψ s‖ ≤ M) →
      ∃ s₁ ∈ I, s₁ ≤ sbar ∧ TailMono3 ψ (I ∩ Iio s₁))
    (hα_bdd : ∃ Mα : ℝ, ∀ s ∈ I ∩ Iio sbar, |(ψ s).1| ≤ Mα) :
    (∃ Mτ : ℝ, ∀ s ∈ I ∩ Iio sbar, |(ψ s).2.1| ≤ Mτ) ∧
    (∃ Mη : ℝ, ∀ s ∈ I ∩ Iio sbar, |(ψ s).2.2| ≤ Mη) ∧ Iic sbar ⊆ I := by
  have hsol := hmax.isSsSolOn
  obtain ⟨Mα0, hMα0⟩ := hα_bdd; let Mα := max Mα0 1
  have hMα : ∀ s ∈ I ∩ Iio sbar, |(ψ s).1| ≤ Mα := fun s hs ↦ (hMα0 s hs).trans (le_max_left _ _)
  have hMα_pos : 0 < Mα := by positivity
  have hγ_bd := abs_le.mp hγ
  have hcont_τ : ContinuousOn (fun s ↦ (ψ s).2.1) I :=
    (continuous_fst.comp continuous_snd).comp_continuousOn hsol.continuousOn
  have hcont_η : ContinuousOn (fun s ↦ (ψ s).2.2) I :=
    (continuous_snd.comp continuous_snd).comp_continuousOn hsol.continuousOn
  have hτ_bdd : ∃ Mτ : ℝ, ∀ s ∈ I ∩ Iio sbar, |(ψ s).2.1| ≤ Mτ := by
    by_contra hunbdd_τ
    have hunbdd_ψ : ¬ ∃ M : ℝ, ∀ s ∈ I ∩ Iio sbar, ‖ψ s‖ ≤ M := fun ⟨M, hM⟩ ↦
      hunbdd_τ ⟨M, fun s hs ↦ by
        have h := hM s hs
        rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
          Real.norm_eq_abs, max_le_iff, max_le_iff] at h
        exact h.2.1⟩
    obtain ⟨s₁, hs₁, hs₁_le, hm⟩ := hmono hunbdd_ψ
    have hunbdd_τ1 := tail_unbdd_of_left_unbdd hsol hs₁ hsbar hcont_τ hunbdd_τ
    rcases exists_forall_le_or_ge_of_mono_unbdd hsol.isOpen hsol.ordConnected hs₁ hcont_τ
        hm.2.1 hunbdd_τ1 with ⟨hmon, htoBot⟩ | ⟨hant, htoTop⟩
    · let R := max ((|c| + 2) / a) (2 * a * Mα ^ 2 + 2 * |c| * Mα ^ 2 + 4)
      obtain ⟨u, hu, hτu⟩ := htoBot (-R)
      obtain ⟨u₁, hu₁, hu₁_lt⟩ := exists_mem_I_inter_Iio hsol.isOpen hu.1
      have hu₁s₁ : u₁ ∈ I ∩ Iio s₁ := ⟨hu₁, hu₁_lt.trans hu.2⟩
      have hsub_u : ∀ s ∈ I ∩ Iic u₁, s ∈ I ∩ Iio u := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hu₁_lt⟩
      have hη_anti : AntitoneOn (fun s ↦ (ψ s).2.2) (I ∩ Iic u₁) :=
        antitoneOn_of_hasDerivWithinAt_nonpos
          (hsol.ordConnected.inter ordConnected_Iic).convex (hcont_η.mono inter_subset_left)
          (fun s hs ↦ (hasDerivAt_eta hsol (interior_subset hs).1).hasDerivWithinAt)
          fun s hs ↦ by
            have hs1 : s ∈ I ∩ Iio u := hsub_u s (interior_subset hs)
            have hτs : (ψ s).2.1 ≤ -R := hτu s hs1
            have haτ : |c| + 2 ≤ a * R := by
              rw [mul_comm]; exact (div_le_iff₀ ha).mp (le_max_left _ _)
            have hcab : c + a * (ψ s).2.1 < 0 := by nlinarith [le_abs_self c]
            have hR2_raw : 4 ≤ 2 * a * Mα ^ 2 + 2 * |c| * Mα ^ 2 + 4 := by
              linarith [sq_nonneg Mα, mul_nonneg ha.le (sq_nonneg Mα),
                mul_nonneg (abs_nonneg c) (sq_nonneg Mα)]
            have hR2 : 4 ≤ R := hR2_raw.trans (le_max_right _ _)
            nlinarith
      let R' := max R (2 * Mα * (|(ψ u₁).2.2| + 1) + 2)
      obtain ⟨u', hu', hτu'⟩ := htoBot (-R')
      obtain ⟨s₀, hs₀, hs₀_lt⟩ := exists_mem_I_inter_Iio hsol.isOpen
        (show min u₁ u' ∈ I by rcases le_total u₁ u' with h | h <;> simp [h, hu₁, hu'.1])
      have hs₀u₁ : s₀ ∈ I ∩ Iic u₁ := ⟨hs₀, (hs₀_lt.trans_le (min_le_left _ _)).le⟩
      have hs₀u' : s₀ ∈ I ∩ Iio u' := ⟨hs₀, hs₀_lt.trans_le (min_le_right _ _)⟩
      have hs₀s₁ : s₀ ∈ I ∩ Iio s₁ := ⟨hs₀, (hs₀_lt.trans_le (min_le_left _ _)).trans hu₁s₁.2⟩
      have hs₀bar : s₀ ∈ I ∩ Iio sbar := ⟨hs₀, hs₀s₁.2.trans_le hs₁_le⟩
      have hτs₀ : (ψ s₀).2.1 ≤ -R' := hτu' s₀ hs₀u'
      have hR4 : 4 ≤ R' := le_trans (by
        linarith [le_max_right ((|c| + 2) / a) (2 * a * Mα ^ 2 + 2 * |c| * Mα ^ 2 + 4),
          sq_nonneg Mα, mul_nonneg ha.le (sq_nonneg Mα),
          mul_nonneg (abs_nonneg c) (sq_nonneg Mα)]) (le_max_left _ _)
      have hsq_big : 2 * Mα * (|(ψ u₁).2.2| + 1) + 1 < (ψ s₀).2.1 ^ 2 := by
        have hR'2 : 2 * Mα * (|(ψ u₁).2.2| + 1) + 2 ≤ R' := le_max_right _ _
        nlinarith
      have hinv := ssInvariant_eq_of_isSsSolOn hsol hs₀; rw [ssInvariant_def] at hinv
      have hη_abs : (ψ s₀).2.1 ^ 2 - 1 ≤ 2 * Mα * |(ψ s₀).2.2| := by
        calc (ψ s₀).2.1 ^ 2 - 1 ≤ -(2 * (ψ s₀).1 * (ψ s₀).2.2) := by linarith [hγ_bd.2]
          _ ≤ |2 * (ψ s₀).1 * (ψ s₀).2.2| := neg_le_abs _
          _ = 2 * |(ψ s₀).1| * |(ψ s₀).2.2| := by rw [abs_mul, abs_mul, abs_of_pos two_pos]
          _ ≤ 2 * Mα * |(ψ s₀).2.2| := by gcongr; exact hMα s₀ hs₀bar
      have hη_big : |(ψ u₁).2.2| + 1 < |(ψ s₀).2.2| := by nlinarith
      have hη_mono : (ψ u₁).2.2 ≤ (ψ s₀).2.2 :=
        hη_anti hs₀u₁ ⟨hu₁, le_rfl⟩ (hs₀_lt.trans_le (min_le_left _ _)).le
      have hη_pos : 0 < (ψ s₀).2.2 := by
        by_contra hle; have hle' := not_lt.mp hle
        rw [abs_of_nonpos hle'] at hη_big
        linarith [neg_abs_le (ψ u₁).2.2]
      have hα_neg : (ψ s₀).1 < 0 := by nlinarith [show 0 < (ψ s₀).2.1 ^ 2 - 1 by nlinarith]
      have hτ'_nonneg : 0 ≤ (c + a * (ψ s₀).2.1) * (ψ s₀).1 - (ψ s₀).2.2 :=
        deriv_nonneg_of_monotoneOn hsol.isOpen hmon (fun s hs ↦ hasDerivAt_tau hsol hs.1) hs₀s₁
      have hnovo := (lem_novo_invariant hsol hs₀).1
      rw [deriv_tau_eq hsol hs₀] at hnovo
      have hατ' : (ψ s₀).1 * ((c + a * (ψ s₀).2.1) * (ψ s₀).1 - (ψ s₀).2.2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hα_neg.le hτ'_nonneg
      have hT_big : -(ψ s₀).2.1 ≥ 2 * a * Mα ^ 2 + 2 * |c| * Mα ^ 2 + 4 := by
        have := (le_max_right ((|c| + 2) / a) (2 * a * Mα ^ 2 + 2 * |c| * Mα ^ 2 + 4)).trans
          (le_max_left R (2 * Mα * (|(ψ u₁).2.2| + 1) + 2))
        linarith
      have hcab_neg : c + a * (ψ s₀).2.1 < 0 := by
        have haτ : |c| + 2 ≤ a * R := by
          rw [mul_comm]; exact (div_le_iff₀ ha).mp (le_max_left _ _)
        nlinarith [le_max_left R (2 * Mα * (|(ψ u₁).2.2| + 1) + 2), le_abs_self c]
      have hαsq : (ψ s₀).1 ^ 2 ≤ Mα ^ 2 := by
        rw [sq_le_sq, abs_of_nonneg hMα_pos.le]; exact hMα s₀ hs₀bar
      have hneg_cab : -(c + a * (ψ s₀).2.1) ≤ |c| + a * (-(ψ s₀).2.1) := by
        linarith [neg_abs_le c]
      have hquad : (ψ s₀).2.1 ^ 2 - 1 ≤ 2 * (-(c + a * (ψ s₀).2.1)) * (ψ s₀).1 ^ 2 := by
        linarith [hγ_bd.2]
      have hbound : 2 * (-(c + a * (ψ s₀).2.1)) * (ψ s₀).1 ^ 2 ≤
          2 * (|c| + a * (-(ψ s₀).2.1)) * Mα ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hneg_cab two_pos.le) hαsq (sq_nonneg _)
          (by linarith only [hcab_neg, hneg_cab])
      have hm1 : 0 ≤ a * Mα ^ 2 := mul_nonneg ha.le (sq_nonneg Mα)
      have hm2 : 0 ≤ |c| * Mα ^ 2 := mul_nonneg (abs_nonneg c) (sq_nonneg Mα)
      have hT4 : 4 ≤ -(ψ s₀).2.1 := by linarith only [hT_big, hm1, hm2]
      have hT_prod : (2 * a * Mα ^ 2 + 2 * |c| * Mα ^ 2 + 4) * (-(ψ s₀).2.1) ≤
          (ψ s₀).2.1 ^ 2 :=
        (mul_le_mul_of_nonneg_right hT_big (by linarith only [hT4])).trans_eq (by ring)
      have h_c_mul : 2 * |c| * Mα ^ 2 * 1 ≤ 2 * |c| * Mα ^ 2 * (-(ψ s₀).2.1) :=
        mul_le_mul_of_nonneg_left (by linarith only [hT4]) (by linarith only [hm2])
      have hT_dom : 2 * (|c| + a * (-(ψ s₀).2.1)) * Mα ^ 2 + 1 <
          (2 * a * Mα ^ 2 + 2 * |c| * Mα ^ 2 + 4) * (-(ψ s₀).2.1) := by
        linarith only [hT4, h_c_mul]
      linarith only [hquad, hbound, hT_prod, hT_dom]
    · let K := Mα + 1
      let R := max (max ((|c| + 2) / a) 2) (2 * Mα * (2 * Mα + 1) * (a + |c|) + 2)
      obtain ⟨u, hu, hτu⟩ := htoTop R
      obtain ⟨u₁, hu₁, hu₁_lt⟩ := exists_mem_I_inter_Iio hsol.isOpen hu.1
      have hu₁s₁ : u₁ ∈ I ∩ Iio s₁ := ⟨hu₁, hu₁_lt.trans hu.2⟩
      have hτ_ge_R : ∀ s ∈ I ∩ Iic u₁, R ≤ (ψ s).2.1 := fun s hs ↦
        hτu s ⟨hs.1, hs.2.trans_lt hu₁_lt⟩
      have hτ_pos_u₁ : ∀ s ∈ I ∩ Iic u₁, 2 ≤ (ψ s).2.1 := fun s hs ↦
        (le_trans (le_max_right _ _) (le_max_left _ _)).trans (hτ_ge_R s hs)
      have hη_anti : AntitoneOn (fun s ↦ (ψ s).2.2) (I ∩ Iic u₁) :=
        antitoneOn_of_hasDerivWithinAt_nonpos
          (hsol.ordConnected.inter ordConnected_Iic).convex (hcont_η.mono inter_subset_left)
          (fun s hs ↦ (hasDerivAt_eta hsol (interior_subset hs).1).hasDerivWithinAt)
          fun s hs ↦ by
            have hs1 := interior_subset hs
            have hτs := hτ_ge_R s hs1
            have haτ : |c| + 2 ≤ a * R := by
              rw [mul_comm]
              exact (div_le_iff₀ ha).mp ((le_max_left _ _).trans (le_max_left _ _))
            have hcab : 0 < c + a * (ψ s).2.1 := by nlinarith [neg_abs_le c]
            nlinarith [hτ_pos_u₁ s hs1]
      let R' := max R (Real.sqrt (2 * Mα * |(ψ u₁).2.2| + 2) + 1)
      obtain ⟨u', hu', hτu'⟩ := htoTop R'
      obtain ⟨s₀, hs₀, hs₀_lt⟩ := exists_mem_I_inter_Iio hsol.isOpen
        (show min u₁ u' ∈ I by rcases le_total u₁ u' with h | h <;> simp [h, hu₁, hu'.1])
      have hs₀u₁ : s₀ ∈ I ∩ Iic u₁ := ⟨hs₀, (hs₀_lt.trans_le (min_le_left _ _)).le⟩
      have hs₀u' : s₀ ∈ I ∩ Iio u' := ⟨hs₀, hs₀_lt.trans_le (min_le_right _ _)⟩
      have hs₀s₁ : s₀ ∈ I ∩ Iio s₁ := ⟨hs₀, (hs₀_lt.trans_le (min_le_left _ _)).trans hu₁s₁.2⟩
      have hs₀bar : s₀ ∈ I ∩ Iio sbar := ⟨hs₀, hs₀s₁.2.trans_le hs₁_le⟩
      have hτs₀ : R' ≤ (ψ s₀).2.1 := hτu' s₀ hs₀u'
      have hsq_η : 2 * Mα * |(ψ u₁).2.2| + 1 < (ψ s₀).2.1 ^ 2 := by
        have hsqrt : Real.sqrt (2 * Mα * |(ψ u₁).2.2| + 2) < (ψ s₀).2.1 := by
          linarith [le_max_right R (Real.sqrt (2 * Mα * |(ψ u₁).2.2| + 2) + 1)]
        have hpos : 0 ≤ Real.sqrt (2 * Mα * |(ψ u₁).2.2| + 2) := Real.sqrt_nonneg _
        nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2 * Mα * |(ψ u₁).2.2| + 2)]
      have hinv₀ := ssInvariant_eq_of_isSsSolOn hsol hs₀; rw [ssInvariant_def] at hinv₀
      have hη₀_abs : (ψ s₀).2.1 ^ 2 - 1 ≤ 2 * Mα * |(ψ s₀).2.2| := by
        calc (ψ s₀).2.1 ^ 2 - 1 ≤ -(2 * (ψ s₀).1 * (ψ s₀).2.2) := by linarith [hγ_bd.2]
          _ ≤ |2 * (ψ s₀).1 * (ψ s₀).2.2| := neg_le_abs _
          _ = 2 * |(ψ s₀).1| * |(ψ s₀).2.2| := by rw [abs_mul, abs_mul, abs_of_pos two_pos]
          _ ≤ 2 * Mα * |(ψ s₀).2.2| := by gcongr; exact hMα s₀ hs₀bar
      have hη_big : |(ψ u₁).2.2| < |(ψ s₀).2.2| := by nlinarith
      have hη_mono₀ : (ψ u₁).2.2 ≤ (ψ s₀).2.2 :=
        hη_anti hs₀u₁ ⟨hu₁, le_rfl⟩ (hs₀_lt.trans_le (min_le_left _ _)).le
      have hη_pos₀ : 0 < (ψ s₀).2.2 := by
        by_contra hle; have hle' := not_lt.mp hle
        rw [abs_of_nonpos hle'] at hη_big; linarith [neg_abs_le (ψ u₁).2.2]
      let h : ℝ → ℝ := fun s ↦ (ψ s).2.1 ^ 2 - 2 * K * (ψ s).2.2
      have hcont_h : ContinuousOn h I :=
        (hcont_τ.pow 2).sub (continuousOn_const.mul hcont_η)
      have hh_anti : AntitoneOn h (I ∩ Iic s₀) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (hsol.ordConnected.inter ordConnected_Iic).convex
          (f' := fun s ↦ 2 * (ψ s).2.1 * ((c + a * (ψ s).2.1) * (ψ s).1 - (ψ s).2.2) -
            2 * K * (-(c + a * (ψ s).2.1) * (ψ s).2.1))
          (hcont_h.mono inter_subset_left) (fun s hs ↦
            ((((hasDerivAt_tau hsol (interior_subset hs).1).pow 2).sub
              ((hasDerivAt_eta hsol (interior_subset hs).1).const_mul (2 * K))).congr_deriv
              (by simp)).hasDerivWithinAt)
          fun s hs ↦ by
            have hs_in := interior_subset hs
            have hsu₁ : s ∈ I ∩ Iic u₁ := ⟨hs_in.1, hs_in.2.trans hs₀u₁.2⟩
            have hsbar' : s ∈ I ∩ Iio sbar :=
              ⟨hs_in.1, hs_in.2.trans_lt (hs₀s₁.2.trans_le hs₁_le)⟩
            have hηs : 0 < (ψ s).2.2 := lt_of_lt_of_le hη_pos₀ (hη_anti hsu₁ hs₀u₁ hs_in.2)
            have hτs_ge : R ≤ (ψ s).2.1 := hτ_ge_R s hsu₁
            have hτs_2 : 2 ≤ (ψ s).2.1 := hτ_pos_u₁ s hsu₁
            have hinv := ssInvariant_eq_of_isSsSolOn hsol hs_in.1; rw [ssInvariant_def] at hinv
            have hη_lb : (ψ s).2.1 ^ 2 - 1 ≤ 2 * Mα * (ψ s).2.2 := by
              have h1 : (ψ s).2.1 ^ 2 - 1 ≤ -(2 * (ψ s).1 * (ψ s).2.2) := by
                linarith only [hinv, hγ_bd.2]
              have h2 : -(2 * (ψ s).1 * (ψ s).2.2) ≤ 2 * |(ψ s).1| * (ψ s).2.2 := by
                nlinarith only [neg_abs_le (ψ s).1, hηs]
              have h3 : 2 * |(ψ s).1| * (ψ s).2.2 ≤ 2 * Mα * (ψ s).2.2 :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hMα s hsbar') two_pos.le) hηs.le
              exact h1.trans (h2.trans h3)
            have hαK_ub : (ψ s).1 + K ≤ 2 * Mα + 1 := by
              have := (abs_le.mp (hMα s hsbar')).2; dsimp only [K]; linarith only [this]
            have hαK_lb : 0 ≤ (ψ s).1 + K := by
              have := (abs_le.mp (hMα s hsbar')).1; dsimp only [K]; linarith only [this]
            have hcab_ub : c + a * (ψ s).2.1 ≤ (a + |c|) * (ψ s).2.1 := by
              have hc_le : c ≤ |c| * (ψ s).2.1 :=
                (le_abs_self c).trans
                  (le_mul_of_one_le_right (abs_nonneg c) (by linarith only [hτs_2]))
              linarith only [hc_le]
            have hcab_lb : 0 ≤ c + a * (ψ s).2.1 := by
              have haτ : |c| + 2 ≤ a * R := by
                rw [mul_comm]
                exact (div_le_iff₀ ha).mp ((le_max_left _ _).trans (le_max_left _ _))
              nlinarith only [haτ, hτs_ge, neg_abs_le c, ha]
            have hprod_ub : 2 * Mα * ((c + a * (ψ s).2.1) * ((ψ s).1 + K)) ≤
                2 * Mα * (2 * Mα + 1) * (a + |c|) * (ψ s).2.1 := by
              have hmul : (c + a * (ψ s).2.1) * ((ψ s).1 + K) ≤
                  (a + |c|) * (ψ s).2.1 * (2 * Mα + 1) :=
                mul_le_mul hcab_ub hαK_ub hαK_lb (by positivity)
              have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2 * Mα)
              linarith only [hmul2]
            have hR3 : 2 * Mα * (2 * Mα + 1) * (a + |c|) + 2 ≤ R := le_max_right _ _
            have hlt_mul : 2 * Mα * ((c + a * (ψ s).2.1) * ((ψ s).1 + K)) < 2 * Mα * (ψ s).2.2 := by
              nlinarith only [hprod_ub, hR3, hτs_ge, hτs_2, hη_lb]
            have hlt : (c + a * (ψ s).2.1) * ((ψ s).1 + K) < (ψ s).2.2 := by
              nlinarith only [hlt_mul, hMα_pos]
            nlinarith only [hlt, hτs_2, hinv]
      let B₂ := Real.sqrt (Mα * (1 - h s₀) + 3) + 1
      obtain ⟨u'', hu'', hτu''⟩ := htoTop B₂
      obtain ⟨s₃, hs₃, hs₃_lt⟩ := exists_mem_I_inter_Iio hsol.isOpen
        (show min s₀ u'' ∈ I by rcases le_total s₀ u'' with h | h <;> simp [h, hs₀, hu''.1])
      have hs₃_le : s₃ ≤ s₀ := (hs₃_lt.trans_le (min_le_left _ _)).le
      have hs₃_u₁ : s₃ ∈ I ∩ Iic u₁ := ⟨hs₃, hs₃_le.trans hs₀u₁.2⟩
      have hs₃_bar : s₃ ∈ I ∩ Iio sbar :=
        ⟨hs₃, hs₃_le.trans_lt (hs₀s₁.2.trans_le hs₁_le)⟩
      have hτs₃ : B₂ ≤ (ψ s₃).2.1 := hτu'' s₃ ⟨hs₃, hs₃_lt.trans_le (min_le_right _ _)⟩
      have hη₃_pos : 0 < (ψ s₃).2.2 := lt_of_lt_of_le hη_pos₀ (hη_anti hs₃_u₁ hs₀u₁ hs₃_le)
      have hKα : 1 ≤ K + (ψ s₃).1 := by
        have := (abs_le.mp (hMα s₃ hs₃_bar)).1; dsimp only [K]; linarith only [this]
      have hinv₃ := ssInvariant_eq_of_isSsSolOn hsol hs₃; rw [ssInvariant_def] at hinv₃
      have hh_eq : h s₃ = ssInvariant (ψ 0) - 2 * (K + (ψ s₃).1) * (ψ s₃).2.2 := by
        dsimp only [h]; linarith only [hinv₃]
      have hh_ge : h s₀ ≤ h s₃ := hh_anti ⟨hs₃, hs₃_le⟩ ⟨hs₀, le_rfl⟩ hs₃_le
      have hη₃_mul : 2 * (ψ s₃).2.2 ≤ 2 * (K + (ψ s₃).1) * (ψ s₃).2.2 := by
        nlinarith only [hKα, hη₃_pos]
      have hη₃_ub : 2 * (ψ s₃).2.2 ≤ 1 - h s₀ := by
        linarith only [hη₃_mul, hh_eq, hh_ge, hγ_bd.2]
      have hη₃_lb : (ψ s₃).2.1 ^ 2 - 1 ≤ 2 * Mα * (ψ s₃).2.2 := by
        have h1 : (ψ s₃).2.1 ^ 2 - 1 ≤ -(2 * (ψ s₃).1 * (ψ s₃).2.2) := by
          linarith only [hinv₃, hγ_bd.2]
        have h2 : -(2 * (ψ s₃).1 * (ψ s₃).2.2) ≤ 2 * |(ψ s₃).1| * (ψ s₃).2.2 := by
          nlinarith only [neg_abs_le (ψ s₃).1, hη₃_pos]
        have h3 : 2 * |(ψ s₃).1| * (ψ s₃).2.2 ≤ 2 * Mα * (ψ s₃).2.2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hMα s₃ hs₃_bar) two_pos.le) hη₃_pos.le
        exact h1.trans (h2.trans h3)
      have hsq₃ : Mα * (1 - h s₀) + 2 < (ψ s₃).2.1 ^ 2 := by
        have hpos_rad : 0 ≤ Mα * (1 - h s₀) + 3 := by
          have : 0 ≤ 1 - h s₀ := by linarith only [hη₃_ub, hη₃_pos]
          positivity
        have hlt_sq : Real.sqrt (Mα * (1 - h s₀) + 3) < (ψ s₃).2.1 := by
          dsimp only [B₂] at hτs₃; linarith only [hτs₃]
        nlinarith only [Real.sqrt_nonneg (Mα * (1 - h s₀) + 3), Real.sq_sqrt hpos_rad, hlt_sq]
      have h_rhs : 2 * Mα * (ψ s₃).2.2 ≤ Mα * (1 - h s₀) := by
        have := mul_le_mul_of_nonneg_left hη₃_ub hMα_pos.le
        linarith only [this]
      linarith only [hη₃_lb, hsq₃, h_rhs]
  obtain ⟨Mτ0, hMτ0⟩ := hτ_bdd; let Mτ := max Mτ0 |(ψ sbar).2.1|
  have hMτ : ∀ s ∈ I ∩ Iio sbar, |(ψ s).2.1| ≤ Mτ :=
    fun s hs ↦ (hMτ0 s hs).trans (le_max_left _ _)
  have hMτ_ic : ∀ s ∈ I ∩ Iic sbar, |(ψ s).2.1| ≤ Mτ := fun s hs ↦
    (eq_or_lt_of_le hs.2).elim (fun heq ↦ heq ▸ le_max_right _ _) fun hlt ↦ hMτ s ⟨hs.1, hlt⟩
  have hMτ_nn : 0 ≤ Mτ := (abs_nonneg _).trans (le_max_right _ _)
  have hη_diff_bd : ∀ s ∈ I ∩ Iic sbar, |-(c + a * (ψ s).2.1) * (ψ s).2.1| ≤
      (|c| + a * Mτ) * Mτ := fun s hs ↦ by
    rw [neg_mul, abs_neg, abs_mul]
    refine mul_le_mul ?_ (hMτ_ic s hs) (abs_nonneg _) (by positivity)
    calc |c + a * (ψ s).2.1| ≤ |c| + |a * (ψ s).2.1| := abs_add_le _ _
      _ = |c| + a * |(ψ s).2.1| := by rw [abs_mul, abs_of_pos ha]
      _ ≤ |c| + a * Mτ := by gcongr; exact hMτ_ic s hs
  have hnot_low : ¬ BddBelow I := fun hlow ↦ by
    let Bη := |(ψ sbar).2.2| + (|c| + a * Mτ) * Mτ * (sbar - sInf I)
    have hη_bdd_low : ∀ s ∈ I ∩ Iio sbar, |(ψ s).2.2| ≤ Bη := fun s hs ↦ by
      have hsub := hsol.ordConnected.out hs.1 hsbar
      have hdiff := abs_sub_le_mul_of_hasDerivAt_le hs.2.le
        (fun t ht ↦ hasDerivAt_eta hsol (hsub ht)) fun t ht ↦ hη_diff_bd t ⟨hsub ht, ht.2⟩
      have hsInf_le : sInf I ≤ s := csInf_le hlow hs.1
      have hsub_le : sbar - s ≤ sbar - sInf I := by linarith
      have hmul_le : (|c| + a * Mτ) * Mτ * (sbar - s) ≤ (|c| + a * Mτ) * Mτ * (sbar - sInf I) :=
        mul_le_mul_of_nonneg_left hsub_le (by positivity)
      have htri := abs_sub_abs_le_abs_sub (ψ s).2.2 (ψ sbar).2.2
      rw [abs_sub_comm] at hdiff
      linarith
    exact not_bddBelow_of_isMaximalSsSol_bdd hmax hsbar
      (norm_bdd_of_coord_bdd hMα hMτ hη_bdd_low) hlow
  have hIic : Iic sbar ⊆ I := fun s hs ↦ by
    obtain ⟨t, ht, hts⟩ := not_bddBelow_iff.mp hnot_low s
    exact hsol.ordConnected.out ht hsbar ⟨hts.le, hs⟩
  have hη_bdd : ∃ Mη : ℝ, ∀ s ∈ I ∩ Iio sbar, |(ψ s).2.2| ≤ Mη := by
    by_contra hunbdd_η
    have hunbdd_ψ : ¬ ∃ M : ℝ, ∀ s ∈ I ∩ Iio sbar, ‖ψ s‖ ≤ M := fun ⟨M, hM⟩ ↦
      hunbdd_η ⟨M, fun s hs ↦ by
        have h := hM s hs
        rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
          Real.norm_eq_abs, max_le_iff, max_le_iff] at h
        exact h.2.2⟩
    obtain ⟨s₁, hs₁, hs₁_le, hm⟩ := hmono hunbdd_ψ
    have hunbdd_η1 := tail_unbdd_of_left_unbdd hsol hs₁ hsbar hcont_η hunbdd_η
    let B₁ := (|c| + a * Mτ) * Mα + 1
    have hcabα : ∀ s ∈ I ∩ Iio sbar, |(c + a * (ψ s).2.1) * (ψ s).1| ≤ (|c| + a * Mτ) * Mα :=
      fun s hs ↦ by
        rw [abs_mul]
        exact mul_le_mul ((abs_add_le _ _).trans (by
          rw [abs_mul, abs_of_pos ha]; gcongr; exact hMτ s hs)) (hMα s hs) (abs_nonneg _)
          (by positivity)
    rcases exists_forall_le_or_ge_of_mono_unbdd hsol.isOpen hsol.ordConnected hs₁ hcont_η
        hm.2.2 hunbdd_η1 with ⟨_, htoBot⟩ | ⟨_, htoTop⟩
    · obtain ⟨u, hu, hηu⟩ := htoBot (-B₁)
      obtain ⟨u₁, hu₁, hu₁_lt⟩ := exists_mem_I_inter_Iio hsol.isOpen hu.1
      let L := 2 * Mτ + 1
      have hIcc : Icc (u₁ - L) u₁ ⊆ I :=
        fun t ht ↦ hIic (ht.2.trans (hu₁_lt.le.trans (hu.2.le.trans hs₁_le)))
      have hIcc_bar : ∀ t ∈ Icc (u₁ - L) u₁, t ∈ I ∩ Iio sbar :=
        fun t ht ↦ ⟨hIcc ht, ((ht.2.trans_lt hu₁_lt).trans hu.2).trans_le hs₁_le⟩
      exact linear_deriv_lower_contradiction (f := fun t ↦ (ψ t).2.1)
        (f' := fun t ↦ (c + a * (ψ t).2.1) * (ψ t).1 - (ψ t).2.2)
        hIcc (by positivity) (fun t ht ↦ hasDerivAt_tau hsol ht)
        (fun t ht ↦ hMτ t (hIcc_bar t ht)) (Or.inl fun t ht ↦ by
          have h1 := hηu t ⟨hIcc ht, ht.2.trans_lt hu₁_lt⟩
          have h2 := (abs_le.mp (hcabα t (hIcc_bar t ht))).1
          dsimp only [B₁] at h1; linarith) (by dsimp [L]; linarith)
    · obtain ⟨u, hu, hηu⟩ := htoTop B₁
      obtain ⟨u₁, hu₁, hu₁_lt⟩ := exists_mem_I_inter_Iio hsol.isOpen hu.1
      let L := 2 * Mτ + 1
      have hIcc : Icc (u₁ - L) u₁ ⊆ I :=
        fun t ht ↦ hIic (ht.2.trans (hu₁_lt.le.trans (hu.2.le.trans hs₁_le)))
      have hIcc_bar : ∀ t ∈ Icc (u₁ - L) u₁, t ∈ I ∩ Iio sbar :=
        fun t ht ↦ ⟨hIcc ht, ((ht.2.trans_lt hu₁_lt).trans hu.2).trans_le hs₁_le⟩
      exact linear_deriv_lower_contradiction (f := fun t ↦ (ψ t).2.1)
        (f' := fun t ↦ (c + a * (ψ t).2.1) * (ψ t).1 - (ψ t).2.2)
        hIcc (by positivity) (fun t ht ↦ hasDerivAt_tau hsol ht)
        (fun t ht ↦ hMτ t (hIcc_bar t ht)) (Or.inr fun t ht ↦ by
          have h1 := hηu t ⟨hIcc ht, ht.2.trans_lt hu₁_lt⟩
          have h2 := (abs_le.mp (hcabα t (hIcc_bar t ht))).2
          dsimp only [B₁] at h1; linarith) (by dsimp [L]; linarith)
  exact ⟨⟨Mτ, hMτ⟩, hη_bdd, hIic⟩

private lemma lem_c41_ii_left_core {a c : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) (hγ : |ssInvariant (ψ 0)| ≤ 1) {sbar : ℝ} (hsbar : sbar ∈ I)
    (hmono : (¬ ∃ M : ℝ, ∀ s ∈ I ∩ Iio sbar, ‖ψ s‖ ≤ M) →
      ∃ s₁ ∈ I, s₁ ≤ sbar ∧ TailMono3 ψ (I ∩ Iio s₁))
    (hη_bdd : ∃ Mη : ℝ, ∀ s ∈ I ∩ Iio sbar, |(ψ s).2.2| ≤ Mη) :
    (∃ Mτ : ℝ, ∀ s ∈ I ∩ Iio sbar, |(ψ s).2.1| ≤ Mτ) ∧ Iic sbar ⊆ I := by
  have hsol := hmax.isSsSolOn
  obtain ⟨Mη0, hMη0⟩ := hη_bdd; let Mη := max Mη0 1
  have hMη : ∀ s ∈ I ∩ Iio sbar, |(ψ s).2.2| ≤ Mη :=
    fun s hs ↦ (hMη0 s hs).trans (le_max_left _ _)
  have hMη_pos : 0 < Mη := by positivity
  have hγ_bd := abs_le.mp hγ
  have hcont_α : ContinuousOn (fun s ↦ (ψ s).1) I :=
    continuous_fst.comp_continuousOn hsol.continuousOn
  have hcont_τ : ContinuousOn (fun s ↦ (ψ s).2.1) I :=
    (continuous_fst.comp continuous_snd).comp_continuousOn hsol.continuousOn
  have hτ_bdd : ∃ Mτ : ℝ, ∀ s ∈ I ∩ Iio sbar, |(ψ s).2.1| ≤ Mτ := by
    by_contra hunbdd_τ
    have hunbdd_ψ : ¬ ∃ M : ℝ, ∀ s ∈ I ∩ Iio sbar, ‖ψ s‖ ≤ M := fun ⟨M, hM⟩ ↦
      hunbdd_τ ⟨M, fun s hs ↦ by
        have h := hM s hs
        rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
          Real.norm_eq_abs, max_le_iff, max_le_iff] at h
        exact h.2.1⟩
    obtain ⟨s₁, hs₁, hs₁_le, hm⟩ := hmono hunbdd_ψ
    have hunbdd_τ1 := tail_unbdd_of_left_unbdd hsol hs₁ hsbar hcont_τ hunbdd_τ
    rcases exists_forall_le_or_ge_of_mono_unbdd hsol.isOpen hsol.ordConnected hs₁ hcont_τ
        hm.2.1 hunbdd_τ1 with ⟨hmon, htoBot⟩ | ⟨hant, htoTop⟩
    · let R := max ((|c| + 2) / a) (Real.sqrt (2 * Mη * (Mη + 2) + 2) + 1)
      obtain ⟨u, hu, hτu⟩ := htoBot (-R)
      obtain ⟨u₁, hu₁, hu₁_lt⟩ := exists_mem_I_inter_Iio hsol.isOpen hu.1
      have hτ_neg_u₁ : ∀ s ∈ I ∩ Iic u₁, (ψ s).2.1 ≤ -R :=
        fun s hs ↦ hτu s ⟨hs.1, hs.2.trans_lt hu₁_lt⟩
      have hα_anti : AntitoneOn (fun s ↦ (ψ s).1) (I ∩ Iic u₁) :=
        antitoneOn_of_hasDerivWithinAt_nonpos
          (hsol.ordConnected.inter ordConnected_Iic).convex (hcont_α.mono inter_subset_left)
          (fun s hs ↦ (hasDerivAt_alpha hsol (interior_subset hs).1).hasDerivWithinAt)
          fun s hs ↦ by
            have := hτ_neg_u₁ s (interior_subset hs)
            have hR1 : 0 < R := lt_of_lt_of_le (by positivity) (le_max_right _ _)
            linarith
      let R' := max R (Real.sqrt (2 * Mη * (|(ψ u₁).1| + Mη + 2) + 2) + 1)
      obtain ⟨u', hu', hτu'⟩ := htoBot (-R')
      obtain ⟨s₀, hs₀, hs₀_lt⟩ := exists_mem_I_inter_Iio hsol.isOpen
        (show min u₁ u' ∈ I by rcases le_total u₁ u' with h | h <;> simp [h, hu₁, hu'.1])
      have hs₀u₁ : s₀ ∈ I ∩ Iic u₁ := ⟨hs₀, (hs₀_lt.trans_le (min_le_left _ _)).le⟩
      have hs₀s₁ : s₀ ∈ I ∩ Iio s₁ :=
        ⟨hs₀, ((hs₀_lt.trans_le (min_le_left _ _)).trans hu₁_lt).trans hu.2⟩
      have hs₀bar : s₀ ∈ I ∩ Iio sbar := ⟨hs₀, hs₀s₁.2.trans_le hs₁_le⟩
      have hτs₀ : (ψ s₀).2.1 ≤ -R' := hτu' s₀ ⟨hs₀, hs₀_lt.trans_le (min_le_right _ _)⟩
      have hsq : 2 * Mη * (|(ψ u₁).1| + Mη + 2) + 1 < (ψ s₀).2.1 ^ 2 := by
        have hpos : 0 ≤ 2 * Mη * (|(ψ u₁).1| + Mη + 2) + 2 := by positivity
        have hrt : Real.sqrt (2 * Mη * (|(ψ u₁).1| + Mη + 2) + 2) < -(ψ s₀).2.1 := by
          linarith [le_max_right R (Real.sqrt (2 * Mη * (|(ψ u₁).1| + Mη + 2) + 2) + 1)]
        nlinarith [Real.sqrt_nonneg (2 * Mη * (|(ψ u₁).1| + Mη + 2) + 2), Real.sq_sqrt hpos]
      have hinv := ssInvariant_eq_of_isSsSolOn hsol hs₀; rw [ssInvariant_def] at hinv
      have hα_abs : (ψ s₀).2.1 ^ 2 - 1 ≤ 2 * Mη * |(ψ s₀).1| := by
        calc (ψ s₀).2.1 ^ 2 - 1 ≤ -(2 * (ψ s₀).1 * (ψ s₀).2.2) := by linarith [hγ_bd.2]
          _ ≤ |2 * (ψ s₀).1 * (ψ s₀).2.2| := neg_le_abs _
          _ = 2 * |(ψ s₀).2.2| * |(ψ s₀).1| := by
              rw [abs_mul, abs_mul, abs_of_pos two_pos]; ring
          _ ≤ 2 * Mη * |(ψ s₀).1| := by gcongr; exact hMη s₀ hs₀bar
      have hα_big : |(ψ u₁).1| + Mη + 2 < |(ψ s₀).1| := by nlinarith
      have hα_mono : (ψ u₁).1 ≤ (ψ s₀).1 :=
        hα_anti hs₀u₁ ⟨hu₁, le_rfl⟩ (hs₀_lt.trans_le (min_le_left _ _)).le
      have hα_pos : Mη + 2 < (ψ s₀).1 := by
        by_contra hle; have hle' := not_lt.mp hle
        rcases le_or_gt (ψ s₀).1 0 with hn | hp
        · rw [abs_of_nonpos hn] at hα_big; linarith [neg_abs_le (ψ u₁).1]
        · rw [abs_of_pos hp] at hα_big; linarith [abs_nonneg (ψ u₁).1]
      have hcab : c + a * (ψ s₀).2.1 ≤ -2 := by
        have haτ : |c| + 2 ≤ a * R := by
          rw [mul_comm]; exact (div_le_iff₀ ha).mp (le_max_left _ _)
        nlinarith [le_max_left R (Real.sqrt (2 * Mη * (|(ψ u₁).1| + Mη + 2) + 2) + 1),
          le_abs_self c]
      have hτ'_neg : (c + a * (ψ s₀).2.1) * (ψ s₀).1 - (ψ s₀).2.2 < 0 := by
        have := (abs_le.mp (hMη s₀ hs₀bar)).1; nlinarith
      have hτ'_nonneg : 0 ≤ (c + a * (ψ s₀).2.1) * (ψ s₀).1 - (ψ s₀).2.2 :=
        deriv_nonneg_of_monotoneOn hsol.isOpen hmon (fun s hs ↦ hasDerivAt_tau hsol hs.1) hs₀s₁
      linarith
    · let K := Mη + 1
      let R := max ((|c| + 2) / a) (Real.sqrt (2 * Mη * (2 * Mη + 2) + 2) + 1)
      obtain ⟨u, hu, hτu⟩ := htoTop R
      obtain ⟨u₁, hu₁, hu₁_lt⟩ := exists_mem_I_inter_Iio hsol.isOpen hu.1
      have hτ_ge_R : ∀ s ∈ I ∩ Iic u₁, R ≤ (ψ s).2.1 :=
        fun s hs ↦ hτu s ⟨hs.1, hs.2.trans_lt hu₁_lt⟩
      have hα_mono : MonotoneOn (fun s ↦ (ψ s).1) (I ∩ Iic u₁) :=
        monotoneOn_of_hasDerivWithinAt_nonneg
          (hsol.ordConnected.inter ordConnected_Iic).convex (hcont_α.mono inter_subset_left)
          (fun s hs ↦ (hasDerivAt_alpha hsol (interior_subset hs).1).hasDerivWithinAt)
          fun s hs ↦ by
            have := hτ_ge_R s (interior_subset hs)
            have hR1 : 0 < R := lt_of_lt_of_le (by positivity) (le_max_right _ _)
            linarith
      let R' := max R (Real.sqrt (2 * Mη * (|(ψ u₁).1| + 2 * Mη + 2) + 2) + 1)
      obtain ⟨u', hu', hτu'⟩ := htoTop R'
      obtain ⟨s₀, hs₀, hs₀_lt⟩ := exists_mem_I_inter_Iio hsol.isOpen
        (show min u₁ u' ∈ I by rcases le_total u₁ u' with h | h <;> simp [h, hu₁, hu'.1])
      have hs₀u₁ : s₀ ∈ I ∩ Iic u₁ := ⟨hs₀, (hs₀_lt.trans_le (min_le_left _ _)).le⟩
      have hs₀s₁ : s₀ ∈ I ∩ Iio s₁ :=
        ⟨hs₀, ((hs₀_lt.trans_le (min_le_left _ _)).trans hu₁_lt).trans hu.2⟩
      have hs₀bar : s₀ ∈ I ∩ Iio sbar := ⟨hs₀, hs₀s₁.2.trans_le hs₁_le⟩
      have hτs₀ : R' ≤ (ψ s₀).2.1 := hτu' s₀ ⟨hs₀, hs₀_lt.trans_le (min_le_right _ _)⟩
      have hsq : 2 * Mη * (|(ψ u₁).1| + 2 * Mη + 2) + 1 < (ψ s₀).2.1 ^ 2 := by
        have hpos : 0 ≤ 2 * Mη * (|(ψ u₁).1| + 2 * Mη + 2) + 2 := by positivity
        have hrt : Real.sqrt (2 * Mη * (|(ψ u₁).1| + 2 * Mη + 2) + 2) < (ψ s₀).2.1 := by
          linarith [le_max_right R (Real.sqrt (2 * Mη * (|(ψ u₁).1| + 2 * Mη + 2) + 2) + 1)]
        nlinarith [Real.sqrt_nonneg (2 * Mη * (|(ψ u₁).1| + 2 * Mη + 2) + 2), Real.sq_sqrt hpos]
      have hinv₀ := ssInvariant_eq_of_isSsSolOn hsol hs₀; rw [ssInvariant_def] at hinv₀
      have hα₀_abs : (ψ s₀).2.1 ^ 2 - 1 ≤ 2 * Mη * |(ψ s₀).1| := by
        calc (ψ s₀).2.1 ^ 2 - 1 ≤ -(2 * (ψ s₀).1 * (ψ s₀).2.2) := by linarith [hγ_bd.2]
          _ ≤ |2 * (ψ s₀).1 * (ψ s₀).2.2| := neg_le_abs _
          _ = 2 * |(ψ s₀).2.2| * |(ψ s₀).1| := by
              rw [abs_mul, abs_mul, abs_of_pos two_pos]; ring
          _ ≤ 2 * Mη * |(ψ s₀).1| := by gcongr; exact hMη s₀ hs₀bar
      have hα₀_big : |(ψ u₁).1| + 2 * Mη + 2 < |(ψ s₀).1| := by nlinarith
      have hα₀_le : (ψ s₀).1 ≤ (ψ u₁).1 :=
        hα_mono hs₀u₁ ⟨hu₁, le_rfl⟩ (hs₀_lt.trans_le (min_le_left _ _)).le
      have hα₀_neg : (ψ s₀).1 < -(2 * Mη + 2) := by
        by_contra hge; have hge' := not_lt.mp hge
        rcases le_or_gt (ψ s₀).1 0 with hn | hp
        · rw [abs_of_nonpos hn] at hα₀_big; linarith [abs_nonneg (ψ u₁).1]
        · rw [abs_of_pos hp] at hα₀_big; linarith [le_abs_self (ψ u₁).1]
      let h : ℝ → ℝ := fun s ↦ (ψ s).2.1 ^ 2 + 2 * K * (ψ s).1
      have hcont_h : ContinuousOn h I :=
        (hcont_τ.pow 2).add (continuousOn_const.mul hcont_α)
      have hh_anti : AntitoneOn h (I ∩ Iic s₀) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (hsol.ordConnected.inter ordConnected_Iic).convex
          (f' := fun s ↦ 2 * (ψ s).2.1 * ((c + a * (ψ s).2.1) * (ψ s).1 - (ψ s).2.2) +
            2 * K * (ψ s).2.1)
          (hcont_h.mono inter_subset_left) (fun s hs ↦
            ((((hasDerivAt_tau hsol (interior_subset hs).1).pow 2).add
              ((hasDerivAt_alpha hsol (interior_subset hs).1).const_mul (2 * K))).congr_deriv
              (by simp)).hasDerivWithinAt)
          fun s hs ↦ by
            have hs_in := interior_subset hs
            have hsu₁ : s ∈ I ∩ Iic u₁ := ⟨hs_in.1, hs_in.2.trans hs₀u₁.2⟩
            have hsbar' : s ∈ I ∩ Iio sbar :=
              ⟨hs_in.1, hs_in.2.trans_lt (hs₀s₁.2.trans_le hs₁_le)⟩
            have hτs := hτ_ge_R s hsu₁
            have hαs_neg : (ψ s).1 < -(2 * Mη + 2) :=
              (hα_mono ⟨hs_in.1, hs_in.2.trans hs₀u₁.2⟩ hs₀u₁ hs_in.2).trans_lt hα₀_neg
            have hcab : 2 ≤ c + a * (ψ s).2.1 := by
              have haτ : |c| + 2 ≤ a * R := by
                rw [mul_comm]; exact (div_le_iff₀ ha).mp (le_max_left _ _)
              nlinarith only [haτ, hτs, neg_abs_le c, ha]
            have hη_bd := (abs_le.mp (hMη s hsbar')).1
            have hτ'_lt : (c + a * (ψ s).2.1) * (ψ s).1 - (ψ s).2.2 + K < 0 := by
              dsimp only [K]; nlinarith only [hcab, hαs_neg, hη_bd, hMη_pos]
            have hτ_pos : 0 < (ψ s).2.1 :=
              lt_of_lt_of_le (by positivity : (0 : ℝ) < 1)
                ((le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans
                  ((le_max_right _ _).trans hτs))
            nlinarith only [hτ'_lt, hτ_pos]
      let B₂ := Real.sqrt (Mη * (1 - h s₀) + 2) + 1
      obtain ⟨u'', hu'', hτu''⟩ := htoTop B₂
      obtain ⟨s₃, hs₃, hs₃_lt⟩ := exists_mem_I_inter_Iio hsol.isOpen
        (show min s₀ u'' ∈ I by rcases le_total s₀ u'' with h | h <;> simp [h, hs₀, hu''.1])
      have hs₃_le : s₃ ≤ s₀ := (hs₃_lt.trans_le (min_le_left _ _)).le
      have hs₃_u₁ : s₃ ∈ I ∩ Iic u₁ := ⟨hs₃, hs₃_le.trans hs₀u₁.2⟩
      have hs₃_bar : s₃ ∈ I ∩ Iio sbar :=
        ⟨hs₃, hs₃_le.trans_lt (hs₀s₁.2.trans_le hs₁_le)⟩
      have hτs₃ : B₂ ≤ (ψ s₃).2.1 := hτu'' s₃ ⟨hs₃, hs₃_lt.trans_le (min_le_right _ _)⟩
      have hα₃_neg : (ψ s₃).1 < -(2 * Mη + 2) :=
        (hα_mono hs₃_u₁ hs₀u₁ hs₃_le).trans_lt hα₀_neg
      have hinv₃ := ssInvariant_eq_of_isSsSolOn hsol hs₃; rw [ssInvariant_def] at hinv₃
      have hh_eq : h s₃ = ssInvariant (ψ 0) - 2 * (K - (ψ s₃).2.2) * (-(ψ s₃).1) := by
        dsimp only [h]; linarith only [hinv₃]
      have hh_ge : h s₀ ≤ h s₃ := hh_anti ⟨hs₃, hs₃_le⟩ ⟨hs₀, le_rfl⟩ hs₃_le
      have hKη : 1 ≤ K - (ψ s₃).2.2 := by
        have := (abs_le.mp (hMη s₃ hs₃_bar)).2; dsimp only [K]; linarith only [this]
      have hα₃_ub : 2 * (-(ψ s₃).1) ≤ 1 - h s₀ := by
        nlinarith only [hKη, hα₃_neg, hMη_pos, hh_eq, hh_ge, hγ_bd.2]
      have hα₃_lb : (ψ s₃).2.1 ^ 2 - 1 ≤ 2 * Mη * (-(ψ s₃).1) := by
        have h1 : (ψ s₃).2.1 ^ 2 - 1 ≤ 2 * (-(ψ s₃).1) * (ψ s₃).2.2 := by
          linarith only [hinv₃, hγ_bd.2]
        have h2 : 2 * (-(ψ s₃).1) * (ψ s₃).2.2 ≤ 2 * Mη * (-(ψ s₃).1) := by
          nlinarith only [(abs_le.mp (hMη s₃ hs₃_bar)).2, hα₃_neg, hMη_pos]
        exact h1.trans h2
      have hsq₃ : Mη * (1 - h s₀) + 1 < (ψ s₃).2.1 ^ 2 := by
        have hpos_rad : 0 ≤ Mη * (1 - h s₀) + 2 := by
          have : 0 ≤ 1 - h s₀ := by nlinarith only [hα₃_ub, hα₃_neg, hMη_pos]
          positivity
        have hlt_sq : Real.sqrt (Mη * (1 - h s₀) + 2) < (ψ s₃).2.1 := by
          dsimp only [B₂] at hτs₃; linarith only [hτs₃]
        nlinarith only [Real.sqrt_nonneg (Mη * (1 - h s₀) + 2), Real.sq_sqrt hpos_rad, hlt_sq]
      have h_rhs : 2 * Mη * (-(ψ s₃).1) ≤ Mη * (1 - h s₀) := by
        have := mul_le_mul_of_nonneg_left hα₃_ub hMη_pos.le
        linarith only [this]
      linarith only [hα₃_lb, hsq₃, h_rhs]
  obtain ⟨Mτ0, hMτ0⟩ := hτ_bdd; let Mτ := max Mτ0 |(ψ sbar).2.1|
  have hMτ : ∀ s ∈ I ∩ Iio sbar, |(ψ s).2.1| ≤ Mτ :=
    fun s hs ↦ (hMτ0 s hs).trans (le_max_left _ _)
  have hMτ_ic : ∀ s ∈ I ∩ Iic sbar, |(ψ s).2.1| ≤ Mτ := fun s hs ↦
    (eq_or_lt_of_le hs.2).elim (fun heq ↦ heq ▸ le_max_right _ _) fun hlt ↦ hMτ s ⟨hs.1, hlt⟩
  have hMτ_nn : 0 ≤ Mτ := (abs_nonneg _).trans (le_max_right _ _)
  have hnot_low : ¬ BddBelow I := fun hlow ↦ by
    let Bα := |(ψ sbar).1| + Mτ * (sbar - sInf I)
    have hα_bdd_low : ∀ s ∈ I ∩ Iio sbar, |(ψ s).1| ≤ Bα := fun s hs ↦ by
      have hsub := hsol.ordConnected.out hs.1 hsbar
      have hdiff := abs_sub_le_mul_of_hasDerivAt_le hs.2.le
        (fun t ht ↦ hasDerivAt_alpha hsol (hsub ht)) fun t ht ↦ hMτ_ic t ⟨hsub ht, ht.2⟩
      have hsInf_le : sInf I ≤ s := csInf_le hlow hs.1
      have hmul_le : Mτ * (sbar - s) ≤ Mτ * (sbar - sInf I) :=
        mul_le_mul_of_nonneg_left (by linarith) hMτ_nn
      have htri := abs_sub_abs_le_abs_sub (ψ s).1 (ψ sbar).1
      rw [abs_sub_comm] at hdiff; linarith
    exact not_bddBelow_of_isMaximalSsSol_bdd hmax hsbar
      (norm_bdd_of_coord_bdd hα_bdd_low hMτ hMη) hlow
  refine ⟨⟨Mτ, hMτ⟩, fun s hs ↦ ?_⟩
  obtain ⟨t, ht, hts⟩ := not_bddBelow_iff.mp hnot_low s
  exact hsol.ordConnected.out ht hsbar ⟨hts.le, hs⟩

private lemma hγ_of_regions {ψ₀ : ℝ × ℝ × ℝ} (h0 : ψ₀ ∈ setH ∪ setC ∪ setS) :
    |ssInvariant ψ₀| ≤ 1 := by
  rcases h0 with (hH | hC) | hS
  · rw [(mem_setH_iff.mp hH).1]; norm_num
  · rw [(mem_setC_iff.mp hC).2.1]; norm_num
  · rw [mem_setS_iff.mp hS]; norm_num

/-- **Lemma `c41`, item (i) (left tail)**: boundedness of $\alpha$ on $(\omega_-, \bar{s})$
implies boundedness of $\tau, \eta$ on $(\omega_-, \bar{s})$ and $\omega_- = -\infty$. -/
theorem lem_c41_i_left {a c : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    (h0 : ψ 0 ∈ setH ∪ setC ∪ setS) {sbar : ℝ} (hsbar : sbar ∈ I)
    (hα_bdd : ∃ Mα : ℝ, ∀ s ∈ I ∩ Iio sbar, |(ψ s).1| ≤ Mα) :
    (∃ Mτ : ℝ, ∀ s ∈ I ∩ Iio sbar, |(ψ s).2.1| ≤ Mτ) ∧
    (∃ Mη : ℝ, ∀ s ∈ I ∩ Iio sbar, |(ψ s).2.2| ≤ Mη) ∧ Iic sbar ⊆ I ∧ ¬ BddBelow I := by
  obtain ⟨h1, h2, h3⟩ := lem_c41_i_left_core ha hmax (hγ_of_regions h0) hsbar
    (fun h ↦ tailMono3_of_unbdd_left ha hmax hnontriv h0 hsbar h) hα_bdd
  refine ⟨h1, h2, h3, fun ⟨B, hB⟩ ↦ ?_⟩
  have hmem := h3 (min_le_left sbar (B - 1))
  linarith [hB hmem, min_le_right sbar (B - 1)]

/-- **Lemma `c41`, item (i) (right tail)**: boundedness of $\alpha$ on $(\bar{s}, \omega_+)$
implies boundedness of $\tau, \eta$ on $(\bar{s}, \omega_+)$ and $\omega_+ = +\infty$. -/
theorem lem_c41_i_right {a c : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    (h0 : ψ 0 ∈ setH ∪ setC ∪ setS) {sbar : ℝ} (hsbar : sbar ∈ I)
    (hα_bdd : ∃ Mα : ℝ, ∀ s ∈ I ∩ Ioi sbar, |(ψ s).1| ≤ Mα) :
    (∃ Mτ : ℝ, ∀ s ∈ I ∩ Ioi sbar, |(ψ s).2.1| ≤ Mτ) ∧
    (∃ Mη : ℝ, ∀ s ∈ I ∩ Ioi sbar, |(ψ s).2.2| ≤ Mη) ∧ Ici sbar ⊆ I ∧ ¬ BddAbove I := by
  have hγ : |ssInvariant (revSsSol ψ 0)| ≤ 1 := by
    rw [ssInvariant_rev, neg_zero]; exact hγ_of_regions h0
  have hmono : (¬ ∃ M : ℝ, ∀ u ∈ Neg.neg ⁻¹' I ∩ Iio (-sbar), ‖revSsSol ψ u‖ ≤ M) →
      ∃ s₁ ∈ Neg.neg ⁻¹' I, s₁ ≤ -sbar ∧ TailMono3 (revSsSol ψ) (Neg.neg ⁻¹' I ∩ Iio s₁) := by
    intro hunbdd
    have hunbdd' : ¬ ∃ M : ℝ, ∀ s ∈ I ∩ Ioi sbar, ‖ψ s‖ ≤ M := fun ⟨M, hM⟩ ↦ hunbdd ⟨M,
      fun u hu ↦ by
        simpa only [revSsSol_fst, revSsSol_snd_fst, revSsSol_snd_snd, Prod.norm_def,
          Real.norm_eq_abs, abs_neg] using hM (-u) ⟨hu.1, lt_neg.mp hu.2⟩⟩
    obtain ⟨s₂, hs₂, hsbar_le, hm⟩ := tailMono3_of_unbdd_right ha hmax hnontriv h0 hsbar hunbdd'
    exact ⟨-s₂, by simpa using hs₂, neg_le_neg hsbar_le, tailMono3_rev hm⟩
  have hα' : ∃ Mα : ℝ, ∀ u ∈ Neg.neg ⁻¹' I ∩ Iio (-sbar), |(revSsSol ψ u).1| ≤ Mα := by
    obtain ⟨Mα, hMα⟩ := hα_bdd
    exact ⟨Mα, fun u hu ↦ by
      simpa only [revSsSol_fst, abs_neg] using hMα (-u) ⟨hu.1, lt_neg.mp hu.2⟩⟩
  obtain ⟨⟨Mτ, hMτ⟩, ⟨Mη, hMη⟩, hIic⟩ :=
    lem_c41_i_left_core ha (isMaximalSsSol_rev hmax) hγ (by simpa using hsbar) hmono hα'
  have hIci : Ici sbar ⊆ I := fun s hs ↦ by
    simpa using hIic (show -s ≤ -sbar from neg_le_neg hs)
  refine ⟨⟨Mτ, fun s hs ↦ by
    simpa only [revSsSol_snd_fst, neg_neg] using
      hMτ (-s) ⟨by simpa using hs.1, neg_lt_neg hs.2⟩⟩,
    ⟨Mη, fun s hs ↦ by
      simpa only [revSsSol_snd_snd, abs_neg, neg_neg] using
        hMη (-s) ⟨by simpa using hs.1, neg_lt_neg hs.2⟩⟩, hIci, fun ⟨B, hB⟩ ↦ ?_⟩
  have hmem := hIci (le_max_left sbar (B + 1))
  linarith [hB hmem, le_max_right sbar (B + 1)]

/-- **Lemma `c41`, item (ii) (left tail)**: boundedness of $\eta$ on $(\omega_-, \bar{s})$
implies boundedness of $\tau$ on $(\omega_-, \bar{s})$ and $\omega_- = -\infty$. -/
theorem lem_c41_ii_left {a c : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    (h0 : ψ 0 ∈ setH ∪ setC ∪ setS) {sbar : ℝ} (hsbar : sbar ∈ I)
    (hη_bdd : ∃ Mη : ℝ, ∀ s ∈ I ∩ Iio sbar, |(ψ s).2.2| ≤ Mη) :
    (∃ Mτ : ℝ, ∀ s ∈ I ∩ Iio sbar, |(ψ s).2.1| ≤ Mτ) ∧ Iic sbar ⊆ I ∧ ¬ BddBelow I := by
  obtain ⟨h1, h2⟩ := lem_c41_ii_left_core ha hmax (hγ_of_regions h0) hsbar
    (fun h ↦ tailMono3_of_unbdd_left ha hmax hnontriv h0 hsbar h) hη_bdd
  refine ⟨h1, h2, fun ⟨B, hB⟩ ↦ ?_⟩
  have hmem := h2 (min_le_left sbar (B - 1))
  linarith [hB hmem, min_le_right sbar (B - 1)]

/-- **Lemma `c41`, item (ii) (right tail)**: boundedness of $\eta$ on $(\bar{s}, \omega_+)$
implies boundedness of $\tau$ on $(\bar{s}, \omega_+)$ and $\omega_+ = +\infty$. -/
theorem lem_c41_ii_right {a c : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    (h0 : ψ 0 ∈ setH ∪ setC ∪ setS) {sbar : ℝ} (hsbar : sbar ∈ I)
    (hη_bdd : ∃ Mη : ℝ, ∀ s ∈ I ∩ Ioi sbar, |(ψ s).2.2| ≤ Mη) :
    (∃ Mτ : ℝ, ∀ s ∈ I ∩ Ioi sbar, |(ψ s).2.1| ≤ Mτ) ∧ Ici sbar ⊆ I ∧ ¬ BddAbove I := by
  have hγ : |ssInvariant (revSsSol ψ 0)| ≤ 1 := by
    rw [ssInvariant_rev, neg_zero]; exact hγ_of_regions h0
  have hmono : (¬ ∃ M : ℝ, ∀ u ∈ Neg.neg ⁻¹' I ∩ Iio (-sbar), ‖revSsSol ψ u‖ ≤ M) →
      ∃ s₁ ∈ Neg.neg ⁻¹' I, s₁ ≤ -sbar ∧ TailMono3 (revSsSol ψ) (Neg.neg ⁻¹' I ∩ Iio s₁) := by
    intro hunbdd
    have hunbdd' : ¬ ∃ M : ℝ, ∀ s ∈ I ∩ Ioi sbar, ‖ψ s‖ ≤ M := fun ⟨M, hM⟩ ↦ hunbdd ⟨M,
      fun u hu ↦ by
        simpa only [revSsSol_fst, revSsSol_snd_fst, revSsSol_snd_snd, Prod.norm_def,
          Real.norm_eq_abs, abs_neg] using hM (-u) ⟨hu.1, lt_neg.mp hu.2⟩⟩
    obtain ⟨s₂, hs₂, hsbar_le, hm⟩ := tailMono3_of_unbdd_right ha hmax hnontriv h0 hsbar hunbdd'
    exact ⟨-s₂, by simpa using hs₂, neg_le_neg hsbar_le, tailMono3_rev hm⟩
  have hη' : ∃ Mη : ℝ, ∀ u ∈ Neg.neg ⁻¹' I ∩ Iio (-sbar), |(revSsSol ψ u).2.2| ≤ Mη := by
    obtain ⟨Mη, hMη⟩ := hη_bdd
    exact ⟨Mη, fun u hu ↦ by
      simpa only [revSsSol_snd_snd, abs_neg] using hMη (-u) ⟨hu.1, lt_neg.mp hu.2⟩⟩
  obtain ⟨⟨Mτ, hMτ⟩, hIic⟩ :=
    lem_c41_ii_left_core ha (isMaximalSsSol_rev hmax) hγ (by simpa using hsbar) hmono hη'
  have hIci : Ici sbar ⊆ I := fun s hs ↦ by
    simpa using hIic (show -s ≤ -sbar from neg_le_neg hs)
  refine ⟨⟨Mτ, fun s hs ↦ by
    simpa only [revSsSol_snd_fst, neg_neg] using
      hMτ (-s) ⟨by simpa using hs.1, neg_lt_neg hs.2⟩⟩, hIci, fun ⟨B, hB⟩ ↦ ?_⟩
  have hmem := hIci (le_max_left sbar (B + 1))
  linarith [hB hmem, le_max_right sbar (B + 1)]

/-- **Lemma `c41`** (`\label{c41}`): boundedness of $\alpha$ (item `i`) or $\eta$ (item `ii`) on
either tail $(\omega_-, \bar{s})$ or $(\bar{s}, \omega_+)$ forces boundedness of $\tau$ (and
$\eta$ in item `i`) and global extendability $\omega_- = -\infty$ or $\omega_+ = +\infty$. -/
theorem lem_c41 {a c : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    (h0 : ψ 0 ∈ setH ∪ setC ∪ setS) {sbar : ℝ} (hsbar : sbar ∈ I) :
    ((∃ Mα : ℝ, ∀ s ∈ I ∩ Iio sbar, |(ψ s).1| ≤ Mα) →
      (∃ Mτ : ℝ, ∀ s ∈ I ∩ Iio sbar, |(ψ s).2.1| ≤ Mτ) ∧
      (∃ Mη : ℝ, ∀ s ∈ I ∩ Iio sbar, |(ψ s).2.2| ≤ Mη) ∧ Iic sbar ⊆ I ∧ ¬ BddBelow I) ∧
    ((∃ Mα : ℝ, ∀ s ∈ I ∩ Ioi sbar, |(ψ s).1| ≤ Mα) →
      (∃ Mτ : ℝ, ∀ s ∈ I ∩ Ioi sbar, |(ψ s).2.1| ≤ Mτ) ∧
      (∃ Mη : ℝ, ∀ s ∈ I ∩ Ioi sbar, |(ψ s).2.2| ≤ Mη) ∧ Ici sbar ⊆ I ∧ ¬ BddAbove I) ∧
    ((∃ Mη : ℝ, ∀ s ∈ I ∩ Iio sbar, |(ψ s).2.2| ≤ Mη) →
      (∃ Mτ : ℝ, ∀ s ∈ I ∩ Iio sbar, |(ψ s).2.1| ≤ Mτ) ∧ Iic sbar ⊆ I ∧ ¬ BddBelow I) ∧
    ((∃ Mη : ℝ, ∀ s ∈ I ∩ Ioi sbar, |(ψ s).2.2| ≤ Mη) →
      (∃ Mτ : ℝ, ∀ s ∈ I ∩ Ioi sbar, |(ψ s).2.1| ≤ Mτ) ∧ Ici sbar ⊆ I ∧ ¬ BddAbove I) :=
  ⟨lem_c41_i_left ha hmax hnontriv h0 hsbar, lem_c41_i_right ha hmax hnontriv h0 hsbar,
   lem_c41_ii_left ha hmax hnontriv h0 hsbar, lem_c41_ii_right ha hmax hnontriv h0 hsbar⟩

end Papers.arxiv_2109_03677
