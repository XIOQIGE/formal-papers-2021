module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faouzi Haddouchi, "Existence results for a
   generalized fractional boundary value problem in $b$-metric space", arXiv:2106.00045 (v1),
   https://arxiv.org/abs/2106.00045. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00045.BvpForward

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Linear Boundary Value Problem Equivalence

Formalizes Lemma 2.9 (``) from Section 2.3 of Faouzi Haddouchi, *Existence results
for a generalized fractional boundary value problem in $b$-metric space* (`arXiv:2106.00045v1`),
establishing the equivalence between classical solutions of the linear $\varphi$-Riemann–Liouville
boundary value problem
$D_{0^+}^{\alpha, \varphi} u + h = 0$ on $(0, 1)$, $u(0) = u'(0) = 0$, $u'(1) = \beta u(\eta)$
and the Fredholm integral equation
$u(t) = \int_0^1 \mathcal{G}(t, s) \varphi'(s) h(s)\,ds$.

## Main declarations

- `Papers.arxiv_2106_00045.lem1_3_iff`.

## Source correspondence

- `main.tex`, Section 2 (`arXiv:2106.00045v1`):
  - ``: `Papers.arxiv_2106_00045.lem1_3_iff`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory PaperLib.MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2106_00045

section BvpEquivalence

/-- Equivalence between classical boundary value solutions and the Fredholm integral equation: for
$\mu \neq 0$, $2 < \alpha \le 3$, $\eta \in (0, 1]$, `IsPsiScale φ 0 1` with
$\varphi \in C^{\lfloor \alpha \rfloor + 1}([0, 1])$, and $h \in C([0, 1])$, a function
$u : \mathbb{R} \to \mathbb{R}$ satisfies `IsBvpSolution φ α β η h u` if and only if for all
$t \in [0, 1]$, $u(t) = \int_0^1 \mathcal{G}(t, s) \varphi'(s) h(s)\,ds$. -/
theorem lem1_3_iff {φ : ℝ → ℝ} {α β η : ℝ} {h u : ℝ → ℝ}
    (hφ : IsPsiScale φ 0 1) (hφcd : ContDiffOn ℝ (Nat.floor α + 1) φ (Icc 0 1))
    (hα_lo : 2 < α) (hα_hi : α ≤ 3) (hη : η ∈ Ioc 0 1)
    (hμ : muConst φ α β η ≠ 0) (hh : ContinuousOn h (Icc 0 1)) :
    IsBvpSolution φ α β η h u ↔
      ∀ t ∈ Icc (0 : ℝ) 1,
        u t = ∫ s in (0 : ℝ)..1, greensFun φ α β η t s * deriv φ s * h s := by
  constructor
  · intro hu
    have h0_cc : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1_cc : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hη_cc : η ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hη
    have hnebot : (𝓝[Ioc (0 : ℝ) 1] 0).NeBot := left_nhdsWithin_Ioc_neBot zero_lt_one
    have hu_mem : MemPsiWeightedContinuousOn φ ((3 : ℕ) - α) 0 1 u :=
      MemPsiWeightedContinuousOn.of_continuousOn
        (sub_nonneg.mpr hα_hi) hφ.continuousOn hu.continuousOn
    have heq_ode3 : ∀ t ∈ Ioo 0 1, psiRiemannLiouvilleDerivOrder φ 3 α 0 u t + h t = 0 := by
      intro t ht
      rw [← psiRiemannLiouvilleDeriv_eq_order_three hφ hφcd hα_lo hα_hi hu.contDiffOn_pred
        hu.contDiffOn_top t ht]
      exact hu.eq_ode t ht
    obtain ⟨c, hc⟩ := eq_neg_integral_add_sum_of_psiRiemannLiouvilleDerivOrder_eq
      (n := 3) (by norm_num) (by norm_num; exact hα_lo) (by norm_num; exact hα_hi)
      hφ (hφcd.of_le (by
        have h3 : 3 ≤ Nat.floor α + 1 := by
          have hfl2 : 2 ≤ Nat.floor α := Nat.le_floor (by exact_mod_cast hα_lo.le)
          omega
        exact_mod_cast h3))
      hu_mem hu.contDiffOn_pred hu.contDiffOn_top hh heq_ode3
    have hc_expand : ∀ t ∈ Ioc (0 : ℝ) 1,
        u t = -psiRiemannLiouvilleIntegral φ α 0 h t +
          c 0 * (phiShift φ t) ^ (α - 1) +
          c 1 * (phiShift φ t) ^ (α - 2) +
          c 2 * (phiShift φ t) ^ (α - 3) := by
      intro t ht
      have hct := hc t ht
      rw [Fin.sum_univ_three] at hct
      simpa [phiShift_def, smul_eq_mul, mul_comm, add_assoc] using hct
    have hα_pos : 0 < α := by linarith
    have hh_inv : ContinuousOn (h ∘ IsPsiScale.invFun φ 0 1) (Icc (φ 0) (φ 1)) :=
      hh.comp hφ.continuousOn_invFun fun _ hw ↦ hφ.invFun_mem_Icc hw
    have hI_cont : ContinuousOn (psiRiemannLiouvilleIntegral φ α 0 h) (Icc 0 1) := by
      have hcI := continuousOn_riemannLiouvilleIntegral hα_pos hφ.map_lt.le hh_inv
      refine (hcI.comp hφ.continuousOn fun t ht ↦ hφ.image_Icc ▸ mem_image_of_mem φ ht).congr
        fun t ht ↦ ?_
      exact psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun hφ ht
    have hΦ_lim0 : Tendsto (phiShift φ) (𝓝[Ioc 0 1] 0) (nhds 0) := by
      have hcont : ContinuousWithinAt (phiShift φ) (Icc 0 1) 0 := by
        have hsub : ContinuousWithinAt (fun s : ℝ ↦ φ s - φ 0) (Icc 0 1) 0 :=
          (hφ.continuousOn 0 h0_cc).sub continuousWithinAt_const
        exact hsub.congr (fun s _ ↦ phiShift_def φ s) (phiShift_def φ 0)
      simpa [phiShift_zero] using hcont.tendsto.mono_left (nhdsWithin_mono _ Ioc_subset_Icc_self)
    have hΦ_pos_ev : ∀ᶠ t in 𝓝[Ioc (0 : ℝ) 1] 0, 0 < phiShift φ t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [phiShift_def]
      exact sub_pos.mpr (hφ.strictMonoOn h0_cc (Ioc_subset_Icc_self ht) ht.1)
    have hlim_u : Tendsto u (𝓝[Ioc 0 1] 0) (nhds 0) := by
      have h := (hu.continuousOn 0 h0_cc).tendsto.mono_left (nhdsWithin_mono _ Ioc_subset_Icc_self)
      rwa [hu.bc_zero] at h
    have hlim_I : Tendsto (psiRiemannLiouvilleIntegral φ α 0 h) (𝓝[Ioc 0 1] 0) (nhds 0) := by
      have h := (hI_cont 0 h0_cc).tendsto.mono_left (nhdsWithin_mono _ Ioc_subset_Icc_self)
      rwa [psiRiemannLiouvilleIntegral_same] at h
    have hlim_t1 : Tendsto (fun t ↦ (phiShift φ t) ^ (α - 1)) (𝓝[Ioc 0 1] 0) (nhds 0) := by
      have h0 : (0 : ℝ) ^ (α - 1) = 0 := Real.zero_rpow (by linarith)
      have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (α - 1)) 0 :=
        Real.continuousAt_rpow_const _ _ (Or.inr (by linarith))
      exact (h0 ▸ hcont.tendsto).comp hΦ_lim0
    have hlim_t2 : Tendsto (fun t ↦ (phiShift φ t) ^ (α - 2)) (𝓝[Ioc 0 1] 0) (nhds 0) := by
      have h0 : (0 : ℝ) ^ (α - 2) = 0 := Real.zero_rpow (by linarith)
      have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (α - 2)) 0 :=
        Real.continuousAt_rpow_const _ _ (Or.inr (by linarith))
      exact (h0 ▸ hcont.tendsto).comp hΦ_lim0
    have hc2 : c 2 = 0 := by
      have hlim_c2 : Tendsto (fun t ↦ c 2 * (phiShift φ t) ^ (α - 3)) (𝓝[Ioc 0 1] 0) (nhds 0) := by
        have hev : (fun t ↦ u t + psiRiemannLiouvilleIntegral φ α 0 h t -
            c 0 * (phiShift φ t) ^ (α - 1) - c 1 * (phiShift φ t) ^ (α - 2)) =ᶠ[𝓝[Ioc 0 1] 0]
            fun t ↦ c 2 * (phiShift φ t) ^ (α - 3) := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          linarith [hc_expand t ht]
        have h0 : Tendsto (fun t ↦ u t + psiRiemannLiouvilleIntegral φ α 0 h t -
            c 0 * (phiShift φ t) ^ (α - 1) - c 1 * (phiShift φ t) ^ (α - 2))
            (𝓝[Ioc 0 1] 0) (nhds (0 + 0 - c 0 * 0 - c 1 * 0)) :=
          ((hlim_u.add hlim_I).sub (tendsto_const_nhds.mul hlim_t1)).sub
            (tendsto_const_nhds.mul hlim_t2)
        rw [add_zero, mul_zero, mul_zero, sub_zero, sub_zero] at h0
        exact h0.congr' hev
      rcases hα_hi.eq_or_lt with rfl | hα_lt
      · have h1 : Tendsto (fun t ↦ c 2 * (phiShift φ t) ^ ((3 : ℝ) - 3))
            (𝓝[Ioc 0 1] 0) (nhds (c 2)) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t _
          norm_num
        exact tendsto_nhds_unique h1 hlim_c2
      · by_contra hc2_ne
        have hinv_lim : Tendsto (fun t ↦ (phiShift φ t) ^ (α - 3)) (𝓝[Ioc 0 1] 0) atTop := by
          have hpos_lim : Tendsto (fun t ↦ (phiShift φ t) ^ (3 - α)) (𝓝[Ioc 0 1] 0)
              (nhdsWithin 0 (Ioi 0)) := by
            refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
            · have h0 : (0 : ℝ) ^ (3 - α) = 0 := Real.zero_rpow (by linarith)
              have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (3 - α)) 0 :=
                Real.continuousAt_rpow_const _ _ (Or.inr (by linarith))
              exact (h0 ▸ hcont.tendsto).comp hΦ_lim0
            · filter_upwards [hΦ_pos_ev] with t ht
              exact Real.rpow_pos_of_pos ht _
          exact (tendsto_inv_nhdsGT_zero.comp hpos_lim).congr' (by
            filter_upwards [hΦ_pos_ev] with t ht
            rw [Function.comp_apply, ← Real.rpow_neg ht.le, neg_sub])
        have h_eq : (fun t ↦ (phiShift φ t) ^ (α - 3)) =ᶠ[𝓝[Ioc 0 1] 0]
            fun t ↦ (c 2)⁻¹ * (c 2 * (phiShift φ t) ^ (α - 3)) := by
          filter_upwards with t
          field_simp [hc2_ne]
        have h0_lim : Tendsto (fun t ↦ (phiShift φ t) ^ (α - 3)) (𝓝[Ioc 0 1] 0) (nhds 0) := by
          have h := (tendsto_const_nhds.mul hlim_c2).congr' h_eq.symm
          rwa [mul_zero] at h
        exact not_tendsto_nhds_of_tendsto_atTop hinv_lim 0 h0_lim
    have hφ_slope :
        Tendsto (fun t : ℝ ↦ (φ t - φ 0) / (t - 0)) (𝓝[Ioc 0 1] 0) (nhds (deriv φ 0)) := by
      have hs := hasDerivWithinAt_iff_tendsto_slope.mp (hφ.hasDerivWithinAt 0 h0_cc)
      refine (hs.mono_left
        (nhdsWithin_mono _ fun t ht ↦ ⟨Ioc_subset_Icc_self ht, ht.1.ne'⟩)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      rw [slope_def_field, div_eq_inv_mul]
    have hI_div_lim : Tendsto (fun t ↦ psiRiemannLiouvilleIntegral φ α 0 h t / phiShift φ t)
        (𝓝[Ioc 0 1] 0) (nhds 0) := by
      have h_hd : HasDerivWithinAt (psiRiemannLiouvilleIntegral φ α 0 h) 0 (Icc 0 1) 0 := by
        simpa [psiRiemannLiouvilleIntegral_same] using
          hasDerivWithinAt_psiRiemannLiouvilleIntegral_Icc hφ hα_lo hh 0 h0_cc
      have hu_slope : Tendsto (fun t : ℝ ↦ psiRiemannLiouvilleIntegral φ α 0 h t / (t - 0))
          (𝓝[Ioc 0 1] 0) (nhds 0) := by
        have hslope := hasDerivWithinAt_iff_tendsto_slope.mp h_hd
        refine (hslope.mono_left
          (nhdsWithin_mono _ fun t ht ↦ ⟨Ioc_subset_Icc_self ht, ht.1.ne'⟩)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t _
        rw [slope_def_field, psiRiemannLiouvilleIntegral_same, sub_zero, div_eq_inv_mul]
      have hquot := hu_slope.div hφ_slope (hφ.deriv_pos 0 h0_cc).ne'
      rw [zero_div] at hquot
      refine hquot.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t - 0 ≠ 0 := sub_ne_zero.mpr ht.1.ne'
      dsimp only [Pi.div_apply]
      rw [phiShift_def]
      field_simp [ht0]
    have hu_div_lim : Tendsto (fun t ↦ u t / phiShift φ t) (𝓝[Ioc 0 1] 0) (nhds 0) := by
      have hu_slope : Tendsto (fun t : ℝ ↦ u t / (t - 0)) (𝓝[Ioc 0 1] 0) (nhds 0) := by
        have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hu.bc_deriv_zero
        refine (hslope.mono_left
          (nhdsWithin_mono _ fun t ht ↦ ⟨Ioc_subset_Icc_self ht, ht.1.ne'⟩)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t _
        rw [slope_def_field, hu.bc_zero, sub_zero, div_eq_inv_mul]
      have hquot := hu_slope.div hφ_slope (hφ.deriv_pos 0 h0_cc).ne'
      rw [zero_div] at hquot
      refine hquot.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t - 0 ≠ 0 := sub_ne_zero.mpr ht.1.ne'
      dsimp only [Pi.div_apply]
      rw [phiShift_def]
      field_simp [ht0]
    have hc1 : c 1 = 0 := by
      have hlim_c1 : Tendsto (fun t ↦ c 1 * (phiShift φ t) ^ (α - 3)) (𝓝[Ioc 0 1] 0) (nhds 0) := by
        have hev : (fun t ↦ u t / phiShift φ t +
            psiRiemannLiouvilleIntegral φ α 0 h t / phiShift φ t -
            c 0 * (phiShift φ t) ^ (α - 2)) =ᶠ[𝓝[Ioc 0 1] 0]
            fun t ↦ c 1 * (phiShift φ t) ^ (α - 3) := by
          filter_upwards [self_mem_nhdsWithin, hΦ_pos_ev] with t ht hΦt
          have hct := hc_expand t ht
          rw [hc2, zero_mul, add_zero] at hct
          have hpow1 : (phiShift φ t) ^ (α - 1) / phiShift φ t = (phiShift φ t) ^ (α - 2) := by
            conv_lhs => rw [show α - 1 = (α - 2) + 1 by ring, Real.rpow_add hΦt, Real.rpow_one]
            field_simp [hΦt.ne']
          have hpow2 : (phiShift φ t) ^ (α - 2) / phiShift φ t = (phiShift φ t) ^ (α - 3) := by
            conv_lhs => rw [show α - 2 = (α - 3) + 1 by ring, Real.rpow_add hΦt, Real.rpow_one]
            field_simp [hΦt.ne']
          calc
            u t / phiShift φ t + psiRiemannLiouvilleIntegral φ α 0 h t / phiShift φ t -
                c 0 * (phiShift φ t) ^ (α - 2)
              = (u t + psiRiemannLiouvilleIntegral φ α 0 h t) / phiShift φ t -
                  c 0 * ((phiShift φ t) ^ (α - 1) / phiShift φ t) := by
                rw [add_div, hpow1]
            _ = (c 0 * (phiShift φ t) ^ (α - 1) + c 1 * (phiShift φ t) ^ (α - 2)) / phiShift φ t -
                  c 0 * ((phiShift φ t) ^ (α - 1) / phiShift φ t) := by
                rw [show u t + psiRiemannLiouvilleIntegral φ α 0 h t =
                  c 0 * (phiShift φ t) ^ (α - 1) + c 1 * (phiShift φ t) ^ (α - 2) by linarith]
            _ = c 1 * ((phiShift φ t) ^ (α - 2) / phiShift φ t) := by ring
            _ = c 1 * (phiShift φ t) ^ (α - 3) := by rw [hpow2]
        have h0 : Tendsto (fun t ↦ u t / phiShift φ t +
            psiRiemannLiouvilleIntegral φ α 0 h t / phiShift φ t -
            c 0 * (phiShift φ t) ^ (α - 2))
            (𝓝[Ioc 0 1] 0) (nhds (0 + 0 - c 0 * 0)) :=
          (hu_div_lim.add hI_div_lim).sub (tendsto_const_nhds.mul hlim_t2)
        rw [add_zero, mul_zero, sub_zero] at h0
        exact h0.congr' hev
      rcases hα_hi.eq_or_lt with rfl | hα_lt
      · have h1 : Tendsto (fun t ↦ c 1 * (phiShift φ t) ^ ((3 : ℝ) - 3))
            (𝓝[Ioc 0 1] 0) (nhds (c 1)) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t _
          norm_num
        exact tendsto_nhds_unique h1 hlim_c1
      · by_contra hc1_ne
        have hinv_lim : Tendsto (fun t ↦ (phiShift φ t) ^ (α - 3)) (𝓝[Ioc 0 1] 0) atTop := by
          have hpos_lim : Tendsto (fun t ↦ (phiShift φ t) ^ (3 - α)) (𝓝[Ioc 0 1] 0)
              (nhdsWithin 0 (Ioi 0)) := by
            refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
            · have h0 : (0 : ℝ) ^ (3 - α) = 0 := Real.zero_rpow (by linarith)
              have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (3 - α)) 0 :=
                Real.continuousAt_rpow_const _ _ (Or.inr (by linarith))
              exact (h0 ▸ hcont.tendsto).comp hΦ_lim0
            · filter_upwards [hΦ_pos_ev] with t ht
              exact Real.rpow_pos_of_pos ht _
          exact (tendsto_inv_nhdsGT_zero.comp hpos_lim).congr' (by
            filter_upwards [hΦ_pos_ev] with t ht
            rw [Function.comp_apply, ← Real.rpow_neg ht.le, neg_sub])
        have h_eq : (fun t ↦ (phiShift φ t) ^ (α - 3)) =ᶠ[𝓝[Ioc 0 1] 0]
            fun t ↦ (c 1)⁻¹ * (c 1 * (phiShift φ t) ^ (α - 3)) := by
          filter_upwards with t
          field_simp [hc1_ne]
        have h0_lim : Tendsto (fun t ↦ (phiShift φ t) ^ (α - 3)) (𝓝[Ioc 0 1] 0) (nhds 0) := by
          have h := (tendsto_const_nhds.mul hlim_c1).congr' h_eq.symm
          rwa [mul_zero] at h
        exact not_tendsto_nhds_of_tendsto_atTop hinv_lim 0 h0_lim
    let w_sol : ℝ → ℝ :=
      fun t ↦ -psiRiemannLiouvilleIntegral φ α 0 h t + c 0 * (phiShift φ t) ^ (α - 1)
    have hu_eq_w : EqOn u w_sol (Icc 0 1) := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp [w_sol, hu.bc_zero, psiRiemannLiouvilleIntegral_same, phiShift_zero,
          Real.zero_rpow (by linarith : α - 1 ≠ 0)]
      · simpa [w_sol, hc1, hc2] using hc_expand t ⟨ht_pos, ht.2⟩
    have hw_deriv1 : HasDerivWithinAt w_sol
        (-deriv φ 1 * psiRiemannLiouvilleIntegral φ (α - 1) 0 h 1 +
          c 0 * ((α - 1) * deriv φ 1 * (phiShift φ 1) ^ (α - 2)))
        (Icc 0 1) 1 := by
      have h1 := (hasDerivWithinAt_psiRiemannLiouvilleIntegral_Icc hφ hα_lo hh 1 h1_cc).fun_neg
      have h2 :=
        (hasDerivWithinAt_phiShift_rpow_Icc hφ (by linarith : 1 < α - 1) 1 h1_cc).const_mul (c 0)
      simpa [w_sol, show α - 1 - 1 = α - 2 by ring] using h1.fun_add h2
    have hu_deriv1 := hw_deriv1.congr hu_eq_w (hu_eq_w h1_cc)
    have hderiv_eq :
        -deriv φ 1 * psiRiemannLiouvilleIntegral φ (α - 1) 0 h 1 +
          c 0 * ((α - 1) * deriv φ 1 * (phiShift φ 1) ^ (α - 2)) = β * u η :=
      (uniqueDiffOn_Icc zero_lt_one 1 h1_cc).eq_deriv (Icc 0 1) hu_deriv1 hu.bc_deriv_one
    have hGam_ne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα_pos).ne'
    have hGam1_eq : Real.Gamma α = (α - 1) * Real.Gamma (α - 1) := by
      have h := Real.Gamma_add_one (by linarith : α - 1 ≠ 0)
      simpa [sub_add_cancel] using h
    have hI_rel : psiRiemannLiouvilleIntegral φ (α - 1) 0 h 1 =
        ((α - 1) / Real.Gamma α) *
          ∫ s in Ioo (0 : ℝ) 1, deriv φ s * (φ 1 - φ s) ^ (α - 2) * h s := by
      rw [psiRiemannLiouvilleIntegral_def, hGam1_eq, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [smul_eq_mul, show α - 1 - 1 = α - 2 by ring]
      have hG1 : Real.Gamma (α - 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      field_simp [hG1, (show α - 1 ≠ 0 by linarith)]
    have hI_η : psiRiemannLiouvilleIntegral φ α 0 h η =
        (1 / Real.Gamma α) *
          ∫ s in Ioo (0 : ℝ) η, deriv φ s * (φ η - φ s) ^ (α - 1) * h s := by
      rw [psiRiemannLiouvilleIntegral_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [smul_eq_mul]
      field_simp [hGam_ne]
    have huη_eq := hu_eq_w hη_cc
    dsimp only [w_sol] at huη_eq
    rw [huη_eq, hI_rel, hI_η] at hderiv_eq
    have hc0_eq : c 0 = bvpCoeffOne φ α β η h := by
      have hmul : c 0 * muConst φ α β η = bvpCoeffOne φ α β η h * muConst φ α β η := by
        have heq_cancel : bvpCoeffOne φ α β η h * muConst φ α β η =
            (1 / Real.Gamma α) *
              ((α - 1) * deriv φ 1 * (∫ s in Ioo 0 1, deriv φ s * (φ 1 - φ s) ^ (α - 2) * h s) -
                β * (∫ s in Ioo 0 η, deriv φ s * (φ η - φ s) ^ (α - 1) * h s)) := by
          rw [bvpCoeffOne_def]
          field_simp [hμ, hGam_ne]
        rw [heq_cancel, muConst_def]
        linear_combination hderiv_eq
      exact mul_right_cancel₀ hμ hmul
    intro t ht
    rw [hu_eq_w ht]
    dsimp only [w_sol]
    rw [hc0_eq]
    exact (integral_greensFun_eq_neg_integral_add_c1 hφ hα_lo hη hμ hh t ht).symm
  · intro hrep
    exact (lem1_3_integral_eq_bvp hφ hφcd hα_lo hα_hi hη hμ hh).congr
      hφ (Ioc_subset_Icc_self hη) (fun t ht ↦ (hrep t ht).symm) (fun _ _ ↦ rfl)

end BvpEquivalence

end Papers.arxiv_2106_00045
