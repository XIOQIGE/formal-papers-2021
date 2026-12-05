module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Herdegen, Johannes Muhle-Karbe,
   Florian Stebegg, "Liquidity Provision with Adverse Selection and Inventory Costs",
   arXiv:2107.12094 (v1), https://arxiv.org/abs/2107.12094. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_12094.Defs
public import Papers.arxiv_2107_12094.ConditionalPayoff
public import Papers.arxiv_2107_12094.OligopolyODEExistence

import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone

/-!
# Uniqueness and Full Well-Posedness of the Oligopoly ODE (`arXiv:2107.12094`, Theorem 2.16)

Formalizes a priori barrier enclosure (`eq:thm:estimate:R-`, `eq:thm:estimate:R+`,
`July26.tex:988-996`), local Lipschitz ordering of solutions (`July26.tex:1081`), Grönwall
log-barrier uniqueness (`July26.tex:1073-1107`), the bridge `AssType ∧ AssGOli → AssODEUni`, and
the complete well-posedness Theorem 2.16 (`\label{thm:ODE}`, `July26.tex:400-403, 948-962`).

## Main declarations

- `odeSol_apriori_estimates`, `leftLim_le_rightLim_of_apriori_estimates`,
  `odeSol_barrier_enclosure`: a priori sign bounds, barrier trapping, and `0-`/`0+` ordering.
- `odeSol_eqOn_Iio_of_eq_at`, `odeSol_eqOn_Ioi_of_eq_at`, `odeSol_strict_order_Iio`,
  `odeSol_strict_order_Ioi`: non-crossing and global ordering of ODE solutions on each half-line.
- `odeSol_unique_on_Iio_of_barrier`, `odeSol_unique_on_Ioi_of_barrier`,
  `odeSol_unique_of_barrier`: Grönwall uniqueness under `ODEBarrierHypotheses` and `AssODEUni`.
- `assODEUni_of_assType_assGOli`, `thm_ODE_of_barrier_assODEUni`, `thm_ODE_of_assType`,
  `thm_ODE_boundedDeriv_of_assType`, `thm_ODE_of_assODEEx_assODEUni`: Theorem 2.16
  (`\label{thm:ODE}`) under both standing and Appendix B assumptions.

## Formalization notes

See `Papers/arxiv-2107.12094/README.md` (`## Formalization Notes`): `AssODEUni` uses the reciprocal
polynomial tail exponent `(K + γ_d / γ_c) / ((K - 1) δ_±²)` required by the Appendix B proof
(`July26.tex:1091, 1104`).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2107_12094

section Helpers

private lemma integrable_eff_derivs {f : ℝ → ℝ} (hf_cd : ContDiff ℝ 1 f) (hf_pos : ∀ y, 0 < f y)
    (hf_int : Integrable f volume) :
    (∀ x : ℝ, 0 < effCDF f x) ∧ (∀ x : ℝ, 0 < effSurvival f x) ∧
      (∀ x : ℝ, HasDerivAt (effCDF f) (f x) x) ∧
      (∀ x : ℝ, HasDerivAt (effSurvival f) (-f x) x) ∧
      ContDiff ℝ 1 (effCDF f) ∧ ContDiff ℝ 1 (effSurvival f) := by
  have hf_cont := hf_cd.continuous
  have hsum (x : ℝ) : effCDF f x + effSurvival f x = ∫ y, f y := by
    rw [effCDF_def, effSurvival_def, ← compl_Iic, integral_add_compl measurableSet_Iic hf_int]
  have hpos_set {s : Set ℝ} {a b : ℝ} (hab : a < b) (hs : Ioc a b ⊆ s) : 0 < ∫ y in s, f y := by
    obtain ⟨m, _, hm⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hf_cont.continuousOn
    refine ((mul_pos (sub_pos.mpr hab) (hf_pos m)).trans_le ?_).trans_le
      (setIntegral_mono_set hf_int.integrableOn (ae_of_all _ fun y ↦ (hf_pos y).le)
        (Eventually.of_forall hs))
    rw [← smul_eq_mul, ← Real.volume_real_Ioc_of_le hab.le, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      hf_int.integrableOn measurableSet_Ioc fun _ hy ↦ hm (Ioc_subset_Icc_self hy)
  have hF_deriv (x : ℝ) : HasDerivAt (effCDF f) (f x) x := by
    have heq : effCDF f = fun t ↦ effCDF f 0 + ∫ y in (0 : ℝ)..t, f y := funext fun t ↦ by
      rw [effCDF_def, effCDF_def]
      rcases le_total 0 t with ht | ht
      · rw [← Iic_union_Ioc_eq_Iic ht, setIntegral_union (Iic_disjoint_Ioc le_rfl)
          measurableSet_Ioc hf_int.integrableOn hf_int.integrableOn,
          intervalIntegral.integral_of_le ht]
      · have h0 := setIntegral_union (Iic_disjoint_Ioc (a := t) (b := t) (c := 0) le_rfl)
          measurableSet_Ioc hf_int.integrableOn hf_int.integrableOn
        rw [Iic_union_Ioc_eq_Iic ht] at h0
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht]; linarith
    exact heq ▸ (intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 x)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hf_cont.continuousAt).const_add _
  have hFb_deriv (x : ℝ) : HasDerivAt (effSurvival f) (-f x) x :=
    (show effSurvival f = fun t ↦ (∫ y, f y) - effCDF f t from
      funext fun t ↦ eq_sub_of_add_eq' (hsum t)) ▸ (hF_deriv x).const_sub _
  have hcd_mk {h h' : ℝ → ℝ} (hd : ∀ x, HasDerivAt h (h' x) x) (hc : Continuous h') :
      ContDiff ℝ 1 h := contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hd x).differentiableAt,
    (funext fun x ↦ (hd x).deriv).symm ▸ hc⟩
  exact ⟨fun x ↦ effCDF_def f x ▸ hpos_set (sub_one_lt x) Ioc_subset_Iic_self,
    fun x ↦ effSurvival_def f x ▸ hpos_set (lt_add_one x) Ioc_subset_Ioi_self,
    hF_deriv, hFb_deriv, hcd_mk hF_deriv hf_cont, hcd_mk hFb_deriv hf_cont.neg⟩

private lemma deriv_nonneg_of_strictMonoOn {p : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hsm : StrictMonoOn p s) (hcd : ContDiffOn ℝ 1 p s) {n : ℝ} (hn : n ∈ s) :
    0 ≤ deriv p n := by
  have hd : HasDerivAt p (deriv p n) n :=
    ((hcd.differentiableOn one_ne_zero).differentiableAt (hs.mem_nhds hn)).hasDerivAt
  have hlim := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono n (s := Ioi n) fun _ hx ↦ ne_of_gt hx)
  refine ge_of_tendsto hlim ?_
  filter_upwards [nhdsWithin_le_nhds (hs.mem_nhds hn), self_mem_nhdsWithin] with x hxs hxn
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hsm hn hxs hxn).le) (sub_pos.mpr hxn).le

private lemma exists_zero_limits_of_strictMonoOn {p : ℝ → ℝ} (hsm : StrictMonoOn p ({0}ᶜ)) :
    ∃ p0M p0P : ℝ, Tendsto p (𝓝[<] 0) (𝓝 p0M) ∧ Tendsto p (𝓝[>] 0) (𝓝 p0P) ∧ p0M ≤ p0P := by
  let p0M := sSup (p '' Iio 0); let p0P := sInf (p '' Ioi 0)
  have hneM : (p '' Iio 0).Nonempty := ⟨p (-1), -1, by norm_num, rfl⟩
  have hneP : (p '' Ioi 0).Nonempty := ⟨p 1, 1, by norm_num, rfl⟩
  have hbddM : BddAbove (p '' Iio 0) := ⟨p 1, by
    rintro _ ⟨x, hx, rfl⟩; exact (hsm (ne_of_lt hx) one_ne_zero (hx.trans zero_lt_one)).le⟩
  have hbddP : BddBelow (p '' Ioi 0) := ⟨p (-1), by
    rintro _ ⟨x, hx, rfl⟩
    exact (hsm (by norm_num) (ne_of_gt hx) ((by norm_num : (-1 : ℝ) < 0).trans hx)).le⟩
  refine ⟨p0M, p0P, tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩,
    tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩, csSup_le hneM ?_⟩
  · obtain ⟨_, ⟨x, hx, rfl⟩, hax⟩ := exists_lt_of_lt_csSup hneM ha
    filter_upwards [Ioo_mem_nhdsLT hx] with t ht
    exact hax.trans (hsm (ne_of_lt hx) (ne_of_lt ht.2) ht.1)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (le_csSup hbddM ⟨t, ht, rfl⟩).trans_lt hb
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ha.trans_le (csInf_le hbddP ⟨t, ht, rfl⟩)
  · obtain ⟨_, ⟨x, hx, rfl⟩, hxb⟩ := exists_lt_of_csInf_lt hneP hb
    filter_upwards [Ioo_mem_nhdsGT hx] with t ht
    exact (hsm (ne_of_gt ht.1) (ne_of_gt hx) ht.2).trans hxb
  · rintro _ ⟨x, hx, rfl⟩; refine le_csInf hneP ?_
    rintro _ ⟨y, hy, rfl⟩; exact (hsm (ne_of_lt hx) (ne_of_gt hy) (hx.trans hy)).le

private lemma hasDerivAt_odeSol_minus {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ}
    (hp : IsOligopolyODESol K γc γd f g p) {n : ℝ} (hn : n < 0) :
    HasDerivAt p (((K : ℝ) - 1) * γc * odeNumA K γc γd g n (p n) /
      odeDenMinus K γc γd f g n (p n)) n := by
  rcases isOligopolyODESol_iff.mp hp with ⟨_, hcd, hM, _⟩
  rw [← (hM n hn).2]
  exact ((hcd.differentiableOn one_ne_zero).differentiableAt
    (isOpen_compl_singleton.mem_nhds hn.ne)).hasDerivAt

private lemma hasDerivAt_odeSol_plus {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ}
    (hp : IsOligopolyODESol K γc γd f g p) {n : ℝ} (hn : 0 < n) :
    HasDerivAt p (((K : ℝ) - 1) * γc * odeNumA K γc γd g n (p n) /
      odeDenPlus K γc γd f g n (p n)) n := by
  rcases isOligopolyODESol_iff.mp hp with ⟨_, hcd, _, hP⟩
  rw [← (hP n hn).2]
  exact ((hcd.differentiableOn one_ne_zero).differentiableAt
    (isOpen_compl_singleton.mem_nhds hn.ne')).hasDerivAt

private lemma hasDerivAt_odeNumA_z (K : ℕ) (γc γd : ℝ) {g : ℝ → ℝ} (hg_cd : ContDiff ℝ 1 g)
    (t z : ℝ) :
    HasDerivAt (fun y ↦ odeNumA K γc γd g t y) (-1 + deriv g (z + (K : ℝ) * γc * t)) z := by
  have h1 : HasDerivAt (fun y ↦ y + (K : ℝ) * γc * t) 1 z := by
    simpa using (hasDerivAt_id z).add_const ((K : ℝ) * γc * t)
  have hd : HasDerivAt (fun y ↦ γd * t - y + g (y + (K : ℝ) * γc * t))
      (0 - 1 + deriv g (z + (K : ℝ) * γc * t) * 1) z :=
    ((hasDerivAt_const z (γd * t)).fun_sub (hasDerivAt_id z)).fun_add
      ((hg_cd.differentiable one_ne_zero _).hasDerivAt.comp z h1)
  exact (show (fun y ↦ odeNumA K γc γd g t y) = fun y ↦ γd * t - y + g (y + (K : ℝ) * γc * t)
    from funext fun _ ↦ odeNumA_apply _ _ _ _ _ _).symm ▸ hd.congr_deriv (by ring)

private lemma hasDerivAt_odeDenMinus_z (K : ℕ) (γc γd : ℝ) {f g : ℝ → ℝ} (hf_cd : ContDiff ℝ 1 f)
    (hg_cd : ContDiff ℝ 1 g) (hf_pos : ∀ y, 0 < f y) (hf_int : Integrable f volume) (t z : ℝ) :
    HasDerivAt (fun y ↦ odeDenMinus K γc γd f g t y)
      (1 + deriv (fun u ↦ effCDF f u / f u) (z + (K : ℝ) * γc * t) -
        deriv g (z + (K : ℝ) * γc * t)) z := by
  obtain ⟨_, _, hFd, _, _, _⟩ := integrable_eff_derivs hf_cd hf_pos hf_int
  have h1 : HasDerivAt (fun y ↦ y + (K : ℝ) * γc * t) 1 z := by
    simpa using (hasDerivAt_id z).add_const ((K : ℝ) * γc * t)
  have hq : HasDerivAt (fun u ↦ effCDF f u / f u)
      (deriv (fun u ↦ effCDF f u / f u) (z + (K : ℝ) * γc * t)) (z + (K : ℝ) * γc * t) :=
    ((hFd _).fun_div (hf_cd.differentiable one_ne_zero _).hasDerivAt
      (hf_pos _).ne').differentiableAt.hasDerivAt
  have hd := (hq.comp z h1).fun_sub (hasDerivAt_odeNumA_z K γc γd hg_cd t z)
  exact (show (fun y ↦ odeDenMinus K γc γd f g t y) =
      fun y ↦ effCDF f (y + (K : ℝ) * γc * t) / f (y + (K : ℝ) * γc * t) -
        odeNumA K γc γd g t y from funext fun _ ↦ odeDenMinus_def _ _ _ _ _ _ _).symm ▸
    hd.congr_deriv (by ring)

private lemma hasDerivAt_odeDenPlus_z (K : ℕ) (γc γd : ℝ) {f g : ℝ → ℝ} (hf_cd : ContDiff ℝ 1 f)
    (hg_cd : ContDiff ℝ 1 g) (hf_pos : ∀ y, 0 < f y) (hf_int : Integrable f volume) (t z : ℝ) :
    HasDerivAt (fun y ↦ odeDenPlus K γc γd f g t y)
      (1 - deriv (fun u ↦ effSurvival f u / f u) (z + (K : ℝ) * γc * t) -
        deriv g (z + (K : ℝ) * γc * t)) z := by
  obtain ⟨_, _, _, hFbd, _, _⟩ := integrable_eff_derivs hf_cd hf_pos hf_int
  have h1 : HasDerivAt (fun y ↦ y + (K : ℝ) * γc * t) 1 z := by
    simpa using (hasDerivAt_id z).add_const ((K : ℝ) * γc * t)
  have hq0 := (hFbd (z + (K : ℝ) * γc * t)).fun_div
    (hf_cd.differentiable one_ne_zero _).hasDerivAt (hf_pos _).ne'
  have hq : HasDerivAt (fun u ↦ -(effSurvival f u / f u))
      (-deriv (fun u ↦ effSurvival f u / f u) (z + (K : ℝ) * γc * t)) (z + (K : ℝ) * γc * t) :=
    hq0.deriv ▸ hq0.fun_neg
  have hd := (hq.comp z h1).fun_sub (hasDerivAt_odeNumA_z K γc γd hg_cd t z)
  exact (show (fun y ↦ odeDenPlus K γc γd f g t y) =
      fun y ↦ -(effSurvival f (y + (K : ℝ) * γc * t) / f (y + (K : ℝ) * γc * t)) -
        odeNumA K γc γd g t y from funext fun _ ↦ odeDenPlus_def _ _ _ _ _ _ _).symm ▸
    hd.congr_deriv (by ring)

private lemma mvt_upper_of_hasDerivAt {φ φ' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn φ (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt φ (φ' x) x)
    (hle : ∀ x ∈ Ioo a b, φ' x ≤ M) : φ b - φ a ≤ M * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt; · simp
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope φ hlt hc fun x hx ↦
    (hd x hx).differentiableAt.differentiableWithinAt
  rw [(div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hξ_eq.symm, (hd ξ hξ).deriv]
  exact mul_le_mul_of_nonneg_right (hle ξ hξ) (sub_nonneg.mpr hab)

end Helpers

section APrioriBarrierEnclosure

/-- **A priori sign and fraction bounds (`eq:thm:estimate:R-`, `eq:thm:estimate:R+`,
`July26.tex:988-992`)** together with existence and ordering of one-sided limits at `0` for any
increasing `C¹` solution `p` of the oligopoly equilibrium ODE. -/
theorem odeSol_apriori_estimates {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hf_pos : ∀ y, 0 < f y) (hF_pos : ∀ y, 0 < effCDF f y)
    (hFb_pos : ∀ y, 0 < effSurvival f y) (hp : IsOligopolyODESol K γc γd f g p) :
    (∀ n < 0, 0 < odeDenMinus K γc γd f g n (p n) ∧ 0 ≤ odeNumA K γc γd g n (p n) ∧
        odeNumA K γc γd g n (p n) <
          effCDF f (p n + (K : ℝ) * γc * n) / f (p n + (K : ℝ) * γc * n)) ∧
      (∀ n > 0, odeDenPlus K γc γd f g n (p n) < 0 ∧ odeNumA K γc γd g n (p n) ≤ 0 ∧
        -(effSurvival f (p n + (K : ℝ) * γc * n) / f (p n + (K : ℝ) * γc * n)) <
          odeNumA K γc γd g n (p n)) ∧
      (∃ p0M p0P : ℝ, Tendsto p (𝓝[<] 0) (𝓝 p0M) ∧ Tendsto p (𝓝[>] 0) (𝓝 p0P) ∧ p0M ≤ p0P) := by
  rcases isOligopolyODESol_iff.mp hp with ⟨hsm, hcd, hM, hP⟩
  have hcK : 0 < ((K : ℝ) - 1) * γc :=
    mul_pos (sub_pos.mpr (by exact_mod_cast (by omega : 1 < K))) hγc
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_, exists_zero_limits_of_strictMonoOn hsm⟩
  · have hd_nn := deriv_nonneg_of_strictMonoOn isOpen_compl_singleton hsm hcd hn.ne
    obtain ⟨hBne, heq⟩ := hM n hn
    have hAB : 0 ≤ odeNumA K γc γd g n (p n) / odeDenMinus K γc γd f g n (p n) :=
      nonneg_of_mul_nonneg_right (by rw [← mul_div_assoc, ← heq]; exact hd_nn) hcK
    have hR : 0 < effCDF f (p n + (K : ℝ) * γc * n) / f (p n + (K : ℝ) * γc * n) :=
      div_pos (hF_pos _) (hf_pos _)
    have hB_def := odeDenMinus_def K γc γd f g n (p n)
    have hB_pos : 0 < odeDenMinus K γc γd f g n (p n) := by
      rcases lt_or_gt_of_ne hBne with hB_neg | hB_pos
      · have hA_np : odeNumA K γc γd g n (p n) ≤ 0 := by
          by_contra! hA_pos; exact absurd hAB (not_le.mpr (div_neg_of_pos_of_neg hA_pos hB_neg))
        linarith
      · exact hB_pos
    have hA_nn : 0 ≤ odeNumA K γc γd g n (p n) :=
      (div_nonneg_iff.mp hAB).elim And.left fun h ↦ absurd hB_pos (not_lt.mpr h.2)
    exact ⟨hB_pos, hA_nn, by linarith⟩
  · have hd_nn := deriv_nonneg_of_strictMonoOn isOpen_compl_singleton hsm hcd hn.ne'
    obtain ⟨hBne, heq⟩ := hP n hn
    have hAB : 0 ≤ odeNumA K γc γd g n (p n) / odeDenPlus K γc γd f g n (p n) :=
      nonneg_of_mul_nonneg_right (by rw [← mul_div_assoc, ← heq]; exact hd_nn) hcK
    have hS : 0 < effSurvival f (p n + (K : ℝ) * γc * n) / f (p n + (K : ℝ) * γc * n) :=
      div_pos (hFb_pos _) (hf_pos _)
    have hB_def := odeDenPlus_def K γc γd f g n (p n)
    have hB_neg : odeDenPlus K γc γd f g n (p n) < 0 := by
      rcases lt_or_gt_of_ne hBne with hB_neg | hB_pos
      · exact hB_neg
      · have hA_nn : 0 ≤ odeNumA K γc γd g n (p n) := by
          by_contra! hA_neg; exact absurd hAB (not_le.mpr (div_neg_of_neg_of_pos hA_neg hB_pos))
        linarith
    have hA_np : odeNumA K γc γd g n (p n) ≤ 0 :=
      (div_nonneg_iff.mp hAB).elim (fun h ↦ absurd hB_neg (not_lt.mpr h.2)) And.left
    exact ⟨hB_neg, hA_np, by linarith⟩

/-- **Limit ordering (`July26.tex:993-996`)**: any left branch satisfying `A(n, pM n) ≥ 0` on
`(-∞, 0)` and right branch satisfying `A(n, pP n) ≤ 0` on `(0, ∞)` satisfy
`lim_{n → 0-} pM n ≤ lim_{n → 0+} pP n` whenever `g` is continuous and `id - g` is strictly
increasing. -/
theorem leftLim_le_rightLim_of_apriori_estimates {K : ℕ} {γc γd : ℝ} {g pM pP : ℝ → ℝ}
    {L₁ L₂ : ℝ} (hg_cont : Continuous g) (hsm : StrictMono (fun y : ℝ ↦ y - g y))
    (hM_est : ∀ n < 0, 0 ≤ odeNumA K γc γd g n (pM n))
    (hP_est : ∀ n > 0, odeNumA K γc γd g n (pP n) ≤ 0)
    (hL₁ : Tendsto pM (𝓝[<] 0) (𝓝 L₁)) (hL₂ : Tendsto pP (𝓝[>] 0) (𝓝 L₂)) : L₁ ≤ L₂ := by
  have h1 : Tendsto (fun n ↦ odeNumA K γc γd g n (pM n)) (𝓝[<] 0) (𝓝 (-(L₁ - g L₁))) := by
    have h0 : Tendsto (fun n : ℝ ↦ n) (𝓝[<] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have harg : Tendsto (fun n ↦ pM n + (K : ℝ) * γc * n) (𝓝[<] 0) (𝓝 L₁) := by
      simpa only [mul_zero, add_zero] using hL₁.add (tendsto_const_nhds.mul h0)
    have ht := (((tendsto_const_nhds (x := γd)).mul h0).sub hL₁).add
      ((hg_cont.continuousAt.tendsto).comp harg)
    simpa only [odeNumA_apply, Function.comp_apply, mul_zero, zero_sub, neg_sub,
      show -L₁ + g L₁ = g L₁ - L₁ by ring] using ht
  have h2 : Tendsto (fun n ↦ odeNumA K γc γd g n (pP n)) (𝓝[>] 0) (𝓝 (-(L₂ - g L₂))) := by
    have h0 : Tendsto (fun n : ℝ ↦ n) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have harg : Tendsto (fun n ↦ pP n + (K : ℝ) * γc * n) (𝓝[>] 0) (𝓝 L₂) := by
      simpa only [mul_zero, add_zero] using hL₂.add (tendsto_const_nhds.mul h0)
    have ht := (((tendsto_const_nhds (x := γd)).mul h0).sub hL₂).add
      ((hg_cont.continuousAt.tendsto).comp harg)
    simpa only [odeNumA_apply, Function.comp_apply, mul_zero, zero_sub, neg_sub,
      show -L₂ + g L₂ = g L₂ - L₂ by ring] using ht
  have hle₁ := ge_of_tendsto h1 (Eventually.mono self_mem_nhdsWithin hM_est)
  have hle₂ := le_of_tendsto h2 (Eventually.mono self_mem_nhdsWithin hP_est)
  exact hsm.le_iff_le.mp (by linarith)

/-- **Strict a priori barrier enclosure** under `ODEBarrierHypotheses`: every solution `p` of the
oligopoly ODE lies strictly between `odeLowerMinus` and `odeUpperMinus` on `(-∞, 0)`, strictly
between `odeLowerPlus` and `odeUpperPlus` on `(0, ∞)`, has strictly positive derivative on
`ℝ \ {0}`, and has finite ordered limits at `0-` and `0+`. -/
theorem odeSol_barrier_enclosure {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hp : IsOligopolyODESol K γc γd f g p) :
    (∀ n < 0, odeLowerMinus K γc γd f g n < p n ∧ p n < odeUpperMinus K γc γd g n) ∧
      (∀ n > 0, odeLowerPlus K γc γd g n < p n ∧ p n < odeUpperPlus K γc γd f g n) ∧
      (∀ n ∈ ({0}ᶜ : Set ℝ), 0 < deriv p n) ∧
      (∃ p0M p0P : ℝ, Tendsto p (𝓝[<] 0) (𝓝 p0M) ∧ Tendsto p (𝓝[>] 0) (𝓝 p0P) ∧ p0M ≤ p0P) := by
  rcases odeBarrierHypotheses_iff.mp hB with
    ⟨hK, hγc, _, hδ, _, _, hf_cd, hg_cd, hf_pos, hf_int, _, hg_bnd, _, hfM_bnd, hfP_bnd⟩
  obtain ⟨hF_pos, hFb_pos, hFd, hFbd, hF_cd, hFb_cd⟩ := integrable_eff_derivs hf_cd hf_pos hf_int
  obtain ⟨hM_est, hP_est, hlims⟩ := odeSol_apriori_estimates hK hγc hf_pos hF_pos hFb_pos hp
  have hw_s := odeUpperMinus_props hB; have hv_s := odeLowerMinus_props hB
  have hvP_s := odeUpperPlus_props hB
  let φ0 : ℝ → ℝ := fun u ↦ u - g u
  let φM : ℝ → ℝ := fun u ↦ effCDF f u / f u + u - g u
  let φP : ℝ → ℝ := fun u ↦ -(effSurvival f u / f u) + u - g u
  let z0 := Function.invFun φ0 0; let k := (K : ℝ) * γc
  have hfd := hf_cd.differentiable one_ne_zero; have hgd := hg_cd.differentiable one_ne_zero
  have hφ0_sm : StrictMono φ0 := strictMono_of_deriv_pos fun y ↦ by
    rw [((hasDerivAt_id' y).fun_sub (hgd y).hasDerivAt).deriv]; exact hδ.trans_le (hg_bnd y).1
  have hφM_sm : StrictMonoOn φM (Iic z0) := strictMonoOn_of_deriv_pos (convex_Iic z0)
    (((hF_cd.div hf_cd fun u ↦ (hf_pos u).ne').add contDiff_id).sub hg_cd).continuous.continuousOn
    fun y hy ↦ by
      have hq := ((hFd y).fun_div (hfd y).hasDerivAt (hf_pos y).ne').differentiableAt.hasDerivAt
      rw [((hq.fun_add (hasDerivAt_id' y)).fun_sub (hgd y).hasDerivAt).deriv]
      linarith [(hfM_bnd y (interior_subset hy)).1]
  have hφP_sm : StrictMonoOn φP (Ici z0) := strictMonoOn_of_deriv_pos (convex_Ici z0)
    ((((hFb_cd.div hf_cd fun u ↦ (hf_pos u).ne').neg).add contDiff_id).sub
      hg_cd).continuous.continuousOn fun y hy ↦ by
      have hq0 := (hFbd y).fun_div (hfd y).hasDerivAt (hf_pos y).ne'
      have hq : HasDerivAt (fun u ↦ -(effSurvival f u / f u))
          (-deriv (fun u ↦ effSurvival f u / f u) y) y := hq0.deriv ▸ hq0.fun_neg
      rw [((hq.fun_add (hasDerivAt_id' y)).fun_sub (hgd y).hasDerivAt).deriv]
      linarith [(hfP_bnd y (interior_subset hy)).1]
  have hM_le : ∀ n < 0, odeLowerMinus K γc γd f g n < p n ∧ p n ≤ odeUpperMinus K γc γd g n :=
    fun n hn ↦ by
      obtain ⟨hBpos, hAnn, _⟩ := hM_est n hn
      have hwA := hw_s.2.2.2.1 n; rw [odeNumA_apply] at hAnn hwA
      have hp_le_w : p n ≤ odeUpperMinus K γc γd g n := by
        have := hφ0_sm.le_iff_le.mp (show φ0 (p n + k * n) ≤
          φ0 (odeUpperMinus K γc γd g n + k * n) by dsimp [φ0, k]; linarith)
        linarith
      have hv_lt_p : odeLowerMinus K γc γd f g n < p n := by
        obtain ⟨_, hv_lt_z0, hvB⟩ := hv_s.2.2.1 n hn.le
        rw [odeDenMinus_def, odeNumA_apply] at hBpos hvB
        by_contra! hle
        have hmono := hφM_sm.monotoneOn ((by linarith : p n + k * n ≤
          odeUpperMinus K γc γd g n + k * n).trans (hw_s.2.2.2.2.1 n hn.le)) hv_lt_z0.le
          (by linarith)
        dsimp [φM, k] at hmono; linarith
      exact ⟨hv_lt_p, hp_le_w⟩
  have hP_le : ∀ n > 0, odeLowerPlus K γc γd g n ≤ p n ∧ p n < odeUpperPlus K γc γd f g n :=
    fun n hn ↦ by
      obtain ⟨hBneg, hAnp, _⟩ := hP_est n hn
      have hwA := hw_s.2.2.2.1 n; rw [← hw_s.1] at hwA; rw [odeNumA_apply] at hAnp hwA
      have hw_le_p : odeLowerPlus K γc γd g n ≤ p n := by
        have := hφ0_sm.le_iff_le.mp (show φ0 (odeLowerPlus K γc γd g n + k * n) ≤
          φ0 (p n + k * n) by dsimp [φ0, k]; linarith)
        linarith
      have hp_lt_v : p n < odeUpperPlus K γc γd f g n := by
        obtain ⟨_, hv_gt_z0, hvB⟩ := hvP_s.2.2.1 n hn.le
        have hw_z0 := hw_s.2.2.2.2.2.1 n hn.le; rw [← hw_s.1] at hw_z0
        rw [odeDenPlus_def, odeNumA_apply] at hBneg hvB
        by_contra! hle
        have hmono := hφP_sm.monotoneOn hv_gt_z0.le
          (hw_z0.trans (show odeLowerPlus K γc γd g n + (K : ℝ) * γc * n ≤
            p n + (K : ℝ) * γc * n by linarith))
          (show odeUpperPlus K γc γd f g n + (K : ℝ) * γc * n ≤
            p n + (K : ℝ) * γc * n by linarith)
        dsimp [φP] at hmono; linarith
      exact ⟨hw_le_p, hp_lt_v⟩
  have hM_strict : ∀ n < 0, p n < odeUpperMinus K γc γd g n := fun n hn ↦ by
    refine (hM_le n hn).2.lt_of_ne fun heq ↦ ?_
    obtain ⟨w', hw'_d, _, _, hw'_pos⟩ := hw_s.2.2.2.2.2.2 n
    have hmin : IsLocalMin (fun t ↦ odeUpperMinus K γc γd g t - p t) n :=
      Eventually.mono (Iio_mem_nhds hn) fun t ht ↦ by
        simp only [heq, sub_self, sub_nonneg]; exact (hM_le t ht).2
    have hpd : HasDerivAt p 0 n := by
      simpa only [heq, hw_s.2.2.2.1 n, mul_zero, zero_div] using hasDerivAt_odeSol_minus hp hn
    linarith [hmin.hasDerivAt_eq_zero (hw'_d.sub hpd)]
  have hP_strict : ∀ n > 0, odeLowerPlus K γc γd g n < p n := fun n hn ↦ by
    refine (hP_le n hn).1.lt_of_ne fun heq ↦ ?_
    obtain ⟨w', hw'_d, _, _, hw'_pos⟩ := hw_s.2.2.2.2.2.2 n
    have hmin : IsLocalMin (fun t ↦ p t - odeLowerPlus K γc γd g t) n :=
      Eventually.mono (Ioi_mem_nhds hn) fun t ht ↦ by
        simp only [← heq, sub_self, sub_nonneg]; exact (hP_le t ht).1
    have hpd : HasDerivAt p 0 n := by
      have hA0 : odeNumA K γc γd g n (p n) = 0 := by rw [← heq, hw_s.1]; exact hw_s.2.2.2.1 n
      simpa only [hA0, mul_zero, zero_div] using hasDerivAt_odeSol_plus hp hn
    rw [hw_s.1] at hmin; linarith [hmin.hasDerivAt_eq_zero (hpd.sub hw'_d)]
  have hcK : 0 < ((K : ℝ) - 1) * γc :=
    mul_pos (sub_pos.mpr (by exact_mod_cast (by omega : 1 < K))) hγc
  refine ⟨fun n hn ↦ ⟨(hM_le n hn).1, hM_strict n hn⟩,
    fun n hn ↦ ⟨hP_strict n hn, (hP_le n hn).2⟩, fun n hn ↦ ?_, hlims⟩
  rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp hn) with hn' | hn'
  · have hb := odeNumA_odeDenMinus_bounds hB hn'.le (hM_le n hn').1.le (hM_strict n hn').le
    rw [(hasDerivAt_odeSol_minus hp hn').deriv]
    exact div_pos (mul_pos hcK (lt_of_lt_of_le (mul_pos hδ (sub_pos.mpr (hM_strict n hn'))) hb.1))
      (lt_of_lt_of_le (mul_pos hδ (sub_pos.mpr (hM_le n hn').1)) hb.2.2.1)
  · have hb := odeNumA_odeDenPlus_bounds hB hn'.le (hP_strict n hn').le (hP_le n hn').2.le
    rw [(hasDerivAt_odeSol_plus hp hn').deriv]
    exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hcK (by
      linarith [mul_pos hδ (sub_pos.mpr (hP_strict n hn')), hb.2.1]))
      (by linarith [mul_pos hδ (sub_pos.mpr (hP_le n hn').2), hb.2.2.2])

end APrioriBarrierEnclosure

section SolutionOrdering

private lemma abs_clamp_sub_le (a b y₁ y₂ : ℝ) :
    |max a (min b y₁) - max a (min b y₂)| ≤ |y₁ - y₂| := by
  have h1 : |max a (min b y₁) - max a (min b y₂)| ≤ |min b y₁ - min b y₂| := by
    simpa only [max_comm] using abs_max_sub_max_le_abs (min b y₁) (min b y₂) a
  have h2 : |min b y₁ - min b y₂| ≤ |y₁ - y₂| := by
    rcases le_total b y₁ with h₁ | h₁ <;> rcases le_total b y₂ with h₂ | h₂
    · simp [min_eq_left h₁, min_eq_left h₂]
    · rw [min_eq_left h₁, min_eq_right h₂, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_right h₁, min_eq_left h₂, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_right h₁, min_eq_right h₂]
  exact h1.trans h2

/-- General uniqueness on a connected open set `s` for a `C¹` quotient scalar ODE
`p'(t) = c * N(t, p(t)) / D(t, p(t))` when `D` never vanishes along solutions. -/
private lemma ode_eqOn_of_eq_at_quotient {s : Set ℝ} (hs_open : IsOpen s)
    (hs_conn : IsPreconnected s) {c : ℝ} {N D Nz Dz : ℝ × ℝ → ℝ}
    (hN_c : Continuous N) (hD_c : Continuous D) (hNz_c : Continuous Nz) (hDz_c : Continuous Dz)
    (hN_d : ∀ t z, HasDerivAt (fun y ↦ N (t, y)) (Nz (t, z)) z)
    (hD_d : ∀ t z, HasDerivAt (fun y ↦ D (t, y)) (Dz (t, z)) z)
    {p₁ p₂ : ℝ → ℝ} (hp₁_c : ContinuousOn p₁ s) (hp₂_c : ContinuousOn p₂ s)
    (hD₁ : ∀ t ∈ s, D (t, p₁ t) ≠ 0)
    (hp₁_d : ∀ t ∈ s, HasDerivAt p₁ (c * N (t, p₁ t) / D (t, p₁ t)) t)
    (hp₂_d : ∀ t ∈ s, HasDerivAt p₂ (c * N (t, p₂ t) / D (t, p₂ t)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) (heq₀ : p₁ t₀ = p₂ t₀) : Set.EqOn p₁ p₂ s := by
  let A : Set ℝ := {t ∈ s | p₁ t = p₂ t}
  let B : Set ℝ := {t ∈ s | p₁ t ≠ p₂ t}
  have hA_open : IsOpen A := isOpen_iff_mem_nhds.mpr fun a ⟨ha_s, ha_eq⟩ ↦ by
    let z₀ := p₁ a
    have hU : IsOpen {q : ℝ × ℝ | q.1 ∈ s ∧ D q ≠ 0} :=
      (hs_open.preimage continuous_fst).inter (isOpen_ne.preimage hD_c)
    obtain ⟨δ₁, hδ₁_pos, hbox⟩ := Metric.isOpen_iff.mp hU (a, z₀) ⟨ha_s, hD₁ a ha_s⟩
    let r₁ := δ₁ / 2; have hr₁_pos : 0 < r₁ := half_pos hδ₁_pos
    let Kbox : Set (ℝ × ℝ) := Icc (a - r₁) (a + r₁) ×ˢ Icc (z₀ - r₁) (z₀ + r₁)
    have hK_sub : Kbox ⊆ {q : ℝ × ℝ | q.1 ∈ s ∧ D q ≠ 0} := fun q hq ↦ by
      apply hbox
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      dsimp only
      have h1 : |q.1 - a| ≤ r₁ := abs_le.mpr ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
      have h2 : |q.2 - z₀| ≤ r₁ := abs_le.mpr ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
      exact ⟨by dsimp [r₁] at h1; linarith, by dsimp [r₁] at h2; linarith⟩
    let α : ℝ → ℝ → ℝ := fun t y ↦ c * N (t, y) / D (t, y)
    let αz : ℝ × ℝ → ℝ := fun q ↦ c * (Nz q * D q - N q * Dz q) / D q ^ 2
    have hαz_c : ContinuousOn (fun q ↦ |αz q|) Kbox :=
      (((continuousOn_const.mul ((hNz_c.mul hD_c).sub (hN_c.mul hDz_c)).continuousOn).div
        ((hD_c.pow 2).continuousOn) fun q hq ↦ pow_ne_zero 2 (hK_sub hq).2)).abs
    obtain ⟨qM, -, hqM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
      ((nonempty_Icc.mpr (by linarith)).prod (nonempty_Icc.mpr (by linarith))) hαz_c
    let L := |αz qM|; have hL_nn : 0 ≤ L := abs_nonneg _
    have hα_lip : ∀ t ∈ Icc (a - r₁) (a + r₁), ∀ y₁ ∈ Icc (z₀ - r₁) (z₀ + r₁),
        ∀ y₂ ∈ Icc (z₀ - r₁) (z₀ + r₁), |α t y₁ - α t y₂| ≤ L * |y₁ - y₂| := by
      intro t ht y₁ hy₁ y₂ hy₂
      have hdiff : ∀ y ∈ Icc (z₀ - r₁) (z₀ + r₁), HasDerivAt (α t) (αz (t, y)) y := fun y hy ↦
        (((hN_d t y).const_mul c).div (hD_d t y) (hK_sub ⟨ht, hy⟩).2).congr_deriv
          (by dsimp [αz]; ring)
      have hseg : ∀ u v : ℝ, u ∈ Icc (z₀ - r₁) (z₀ + r₁) → v ∈ Icc (z₀ - r₁) (z₀ + r₁) →
          u < v → |α t v - α t u| ≤ L * (v - u) := fun u v hu hv huv ↦ by
        obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope (α t) huv
          (fun y hy ↦ (hdiff y ⟨hu.1.trans hy.1,
            hy.2.trans hv.2⟩).continuousAt.continuousWithinAt)
          (fun y hy ↦ (hdiff y ⟨hu.1.trans hy.1.le,
            hy.2.le.trans hv.2⟩).differentiableAt.differentiableWithinAt)
        have hξm : (t, ξ) ∈ Kbox := ⟨ht, hu.1.trans hξ.1.le, hξ.2.le.trans hv.2⟩
        rw [(div_eq_iff (sub_ne_zero.mpr huv.ne')).mp hξ_eq.symm, abs_mul,
          abs_of_pos (sub_pos.mpr huv), (hdiff ξ hξm.2).deriv]
        exact mul_le_mul_of_nonneg_right (hqM hξm) (sub_pos.mpr huv).le
      rcases lt_trichotomy y₁ y₂ with hlt | rfl | hgt
      · rw [abs_sub_comm, abs_sub_comm y₁ y₂, abs_of_pos (sub_pos.mpr hlt)]
        exact hseg y₁ y₂ hy₁ hy₂ hlt
      · simp
      · rw [abs_of_pos (sub_pos.mpr hgt)]; exact hseg y₂ y₁ hy₂ hy₁ hgt
    let clamp : ℝ → ℝ := fun y ↦ max (z₀ - r₁) (min (z₀ + r₁) y)
    have hclamp_mem : ∀ y, clamp y ∈ Icc (z₀ - r₁) (z₀ + r₁) := fun y ↦
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hclamp_id : ∀ y ∈ Icc (z₀ - r₁) (z₀ + r₁), clamp y = y := fun y hy ↦ by
      dsimp [clamp]; rw [min_eq_right hy.2, max_eq_right hy.1]
    let αc : ℝ → ℝ → ℝ := fun t y ↦ α t (clamp y)
    have hαc_lip : ∀ t ∈ Icc (a - r₁) (a + r₁), ∀ y₁ y₂, |αc t y₁ - αc t y₂| ≤ L * |y₁ - y₂| :=
      fun t ht y₁ y₂ ↦ (hα_lip t ht _ (hclamp_mem y₁) _ (hclamp_mem y₂)).trans
        (mul_le_mul_of_nonneg_left (abs_clamp_sub_le (z₀ - r₁) (z₀ + r₁) y₁ y₂) hL_nn)
    have hp₁_at : ContinuousAt p₁ a := hp₁_c.continuousAt (hs_open.mem_nhds ha_s)
    have hp₂_at : ContinuousAt p₂ a := hp₂_c.continuousAt (hs_open.mem_nhds ha_s)
    have hmem0 : Icc (a - r₁) (a + r₁) ∈ 𝓝 a :=
      Icc_mem_nhds (by linarith) (by linarith)
    have hmem1 : ∀ᶠ t in 𝓝 a, p₁ t ∈ Icc (z₀ - r₁) (z₀ + r₁) :=
      hp₁_at.preimage_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
    have hmem2 : ∀ᶠ t in 𝓝 a, p₂ t ∈ Icc (z₀ - r₁) (z₀ + r₁) :=
      hp₂_at.preimage_mem_nhds (by
        rw [← ha_eq]; exact Icc_mem_nhds (by dsimp [z₀]; linarith) (by dsimp [z₀]; linarith))
    have hball : ∀ᶠ t in 𝓝 a, t ∈ Icc (a - r₁) (a + r₁) ∧
        p₁ t ∈ Icc (z₀ - r₁) (z₀ + r₁) ∧ p₂ t ∈ Icc (z₀ - r₁) (z₀ + r₁) :=
      Eventually.and hmem0 (Eventually.and hmem1 hmem2)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp hball
    let r₂ := δ₂ / 2; have hr₂_pos : 0 < r₂ := half_pos hδ₂_pos
    have hr₂_mem : ∀ t ∈ Icc (a - r₂) (a + r₂), t ∈ Icc (a - r₁) (a + r₁) ∧
        p₁ t ∈ Icc (z₀ - r₁) (z₀ + r₁) ∧ p₂ t ∈ Icc (z₀ - r₁) (z₀ + r₁) := fun t ht ↦ by
      have hdist : |t - a| ≤ r₂ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact hδ₂ (by rw [Real.dist_eq]; dsimp [r₂] at hdist; linarith)
    have hsub_s : Icc (a - r₂) (a + r₂) ⊆ s := fun t ht ↦
      (@hK_sub (t, p₁ t) ⟨(hr₂_mem t ht).1, (hr₂_mem t ht).2.1⟩).1
    have hlip_one : ∀ t ∈ Icc (a - r₂) (a + r₂), ∀ y₁ y₂, y₂ ≤ y₁ →
        αc t y₁ - αc t y₂ ≤ L * (y₁ - y₂) := fun t ht y₁ y₂ hy ↦
      (le_abs_self _).trans <| by
        simpa only [abs_of_nonneg (sub_nonneg.mpr hy)] using hαc_lip t (hr₂_mem t ht).1 y₁ y₂
    have hd1 : ∀ t ∈ Icc (a - r₂) (a + r₂), HasDerivAt p₁ (αc t (p₁ t)) t := fun t ht ↦ by
      dsimp [αc]; rw [hclamp_id (p₁ t) (hr₂_mem t ht).2.1]; exact hp₁_d t (hsub_s ht)
    have hd2 : ∀ t ∈ Icc (a - r₂) (a + r₂), HasDerivAt p₂ (αc t (p₂ t)) t := fun t ht ↦ by
      dsimp [αc]; rw [hclamp_id (p₂ t) (hr₂_mem t ht).2.2]; exact hp₂_d t (hsub_s ht)
    have hR1 := ODE.ode_comparison_le_of_le hL_nn
      (hp₁_c.mono fun t ht ↦ hsub_s ⟨by linarith [ht.1], ht.2⟩)
      (hp₂_c.mono fun t ht ↦ hsub_s ⟨by linarith [ht.1], ht.2⟩)
      (fun t ht ↦ hd1 t ⟨by linarith [ht.1], ht.2.le⟩)
      (fun t ht ↦ hd2 t ⟨by linarith [ht.1], ht.2.le⟩)
      (fun t ht ↦ hlip_one t ⟨by linarith [ht.1], ht.2.le⟩)
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) ha_eq.le
    have hR2 := ODE.ode_comparison_le_of_le hL_nn
      (hp₂_c.mono fun t ht ↦ hsub_s ⟨by linarith [ht.1], ht.2⟩)
      (hp₁_c.mono fun t ht ↦ hsub_s ⟨by linarith [ht.1], ht.2⟩)
      (fun t ht ↦ hd2 t ⟨by linarith [ht.1], ht.2.le⟩)
      (fun t ht ↦ hd1 t ⟨by linarith [ht.1], ht.2.le⟩)
      (fun t ht ↦ hlip_one t ⟨by linarith [ht.1], ht.2.le⟩)
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) ha_eq.ge
    have hL1 := ODE.ode_comparison_ge_of_backward hL_nn
      (hp₁_c.mono fun t ht ↦ hsub_s ⟨ht.1, by linarith [ht.2]⟩)
      (hp₂_c.mono fun t ht ↦ hsub_s ⟨ht.1, by linarith [ht.2]⟩)
      (fun t ht ↦ hd1 t ⟨ht.1.le, by linarith [ht.2]⟩)
      (fun t ht ↦ hd2 t ⟨ht.1.le, by linarith [ht.2]⟩)
      (fun t ht ↦ hαc_lip t (hr₂_mem t ⟨ht.1.le, by linarith [ht.2]⟩).1)
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) ha_eq.ge
    have hL2 := ODE.ode_comparison_ge_of_backward hL_nn
      (hp₂_c.mono fun t ht ↦ hsub_s ⟨ht.1, by linarith [ht.2]⟩)
      (hp₁_c.mono fun t ht ↦ hsub_s ⟨ht.1, by linarith [ht.2]⟩)
      (fun t ht ↦ hd2 t ⟨ht.1.le, by linarith [ht.2]⟩)
      (fun t ht ↦ hd1 t ⟨ht.1.le, by linarith [ht.2]⟩)
      (fun t ht ↦ hαc_lip t (hr₂_mem t ⟨ht.1.le, by linarith [ht.2]⟩).1)
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) ha_eq.le
    refine Filter.mem_of_superset (Icc_mem_nhds (by linarith : a - r₂ < a)
      (by linarith : a < a + r₂)) fun t ht ↦ ⟨hsub_s ht, ?_⟩
    rcases le_total t a with hta | hat
    · exact le_antisymm (hL2 t ⟨ht.1, hta⟩) (hL1 t ⟨ht.1, hta⟩)
    · exact le_antisymm (hR1 t ⟨hat, ht.2⟩) (hR2 t ⟨hat, ht.2⟩)
  have hB_open : IsOpen B := isOpen_iff_mem_nhds.mpr fun a ⟨ha_s, ha_ne⟩ ↦
    Filter.inter_mem (hs_open.mem_nhds ha_s) <|
      (((hp₁_c.continuousAt (hs_open.mem_nhds ha_s)).sub
        (hp₂_c.continuousAt (hs_open.mem_nhds ha_s))).eventually_ne (sub_ne_zero.mpr ha_ne)).mono
        fun _ ht ↦ sub_ne_zero.mp ht
  intro t ht; by_contra hne
  obtain ⟨y, _, ⟨_, h1⟩, ⟨_, h2⟩⟩ := hs_conn A B hA_open hB_open
    (fun x hx ↦ (em (p₁ x = p₂ x)).elim (fun h ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr ⟨hx, h⟩))
    ⟨t₀, ht₀, ht₀, heq₀⟩ ⟨t, ht, ht, hne⟩
  exact h2 h1

/-- If two solutions of the oligopoly ODE agree at a single `n₀ < 0`, they agree on `(-∞, 0)`. -/
theorem odeSol_eqOn_Iio_of_eq_at {K : ℕ} {γc γd : ℝ} {f g p₁ p₂ : ℝ → ℝ}
    (hf_cd : ContDiff ℝ 1 f) (hg_cd : ContDiff ℝ 1 g) (hf_pos : ∀ y, 0 < f y)
    (hf_int : Integrable f volume) (hp₁ : IsOligopolyODESol K γc γd f g p₁)
    (hp₂ : IsOligopolyODESol K γc γd f g p₂) {n₀ : ℝ} (hn₀ : n₀ < 0) (heq : p₁ n₀ = p₂ n₀) :
    Set.EqOn p₁ p₂ (Set.Iio 0) := by
  obtain ⟨_, _, _, _, hF_cd, _⟩ := integrable_eff_derivs hf_cd hf_pos hf_int
  have hqM_cd : ContDiff ℝ 1 (fun u ↦ effCDF f u / f u) := hF_cd.div hf_cd fun u ↦ (hf_pos u).ne'
  have hlin : Continuous (fun q : ℝ × ℝ ↦ q.2 + (K : ℝ) * γc * q.1) :=
    continuous_snd.add (continuous_const.mul continuous_fst)
  have hA_c : Continuous (fun q : ℝ × ℝ ↦ odeNumA K γc γd g q.1 q.2) := by
    simp only [odeNumA_apply]
    exact ((continuous_const.mul continuous_fst).sub continuous_snd).add
      (hg_cd.continuous.comp hlin)
  have hBM_c : Continuous (fun q : ℝ × ℝ ↦ odeDenMinus K γc γd f g q.1 q.2) := by
    simp only [odeDenMinus_def]; exact (hqM_cd.continuous.comp hlin).sub hA_c
  have hAz_c : Continuous (fun q : ℝ × ℝ ↦ -1 + deriv g (q.2 + (K : ℝ) * γc * q.1)) :=
    continuous_const.add ((contDiff_one_iff_deriv.mp hg_cd).2.comp hlin)
  have hBMz_c : Continuous (fun q : ℝ × ℝ ↦
      1 + deriv (fun u ↦ effCDF f u / f u) (q.2 + (K : ℝ) * γc * q.1) -
        deriv g (q.2 + (K : ℝ) * γc * q.1)) :=
    (continuous_const.add ((contDiff_one_iff_deriv.mp hqM_cd).2.comp hlin)).sub
      ((contDiff_one_iff_deriv.mp hg_cd).2.comp hlin)
  have hsub : Iio (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun _ ht ↦ ne_of_lt ht
  exact ode_eqOn_of_eq_at_quotient isOpen_Iio isPreconnected_Iio hA_c hBM_c hAz_c hBMz_c
    (hasDerivAt_odeNumA_z K γc γd hg_cd)
    (hasDerivAt_odeDenMinus_z K γc γd hf_cd hg_cd hf_pos hf_int)
    ((isOligopolyODESol_iff.mp hp₁).2.1.continuousOn.mono hsub)
    ((isOligopolyODESol_iff.mp hp₂).2.1.continuousOn.mono hsub)
    (fun t ht ↦ ((isOligopolyODESol_iff.mp hp₁).2.2.1 t ht).1)
    (fun t ht ↦ hasDerivAt_odeSol_minus hp₁ ht)
    (fun t ht ↦ hasDerivAt_odeSol_minus hp₂ ht) hn₀ heq

/-- If two solutions of the oligopoly ODE agree at a single `n₀ > 0`, they agree on `(0, ∞)`. -/
theorem odeSol_eqOn_Ioi_of_eq_at {K : ℕ} {γc γd : ℝ} {f g p₁ p₂ : ℝ → ℝ}
    (hf_cd : ContDiff ℝ 1 f) (hg_cd : ContDiff ℝ 1 g) (hf_pos : ∀ y, 0 < f y)
    (hf_int : Integrable f volume) (hp₁ : IsOligopolyODESol K γc γd f g p₁)
    (hp₂ : IsOligopolyODESol K γc γd f g p₂) {n₀ : ℝ} (hn₀ : 0 < n₀) (heq : p₁ n₀ = p₂ n₀) :
    Set.EqOn p₁ p₂ (Set.Ioi 0) := by
  obtain ⟨_, _, _, _, _, hFb_cd⟩ := integrable_eff_derivs hf_cd hf_pos hf_int
  have hqP_cd : ContDiff ℝ 1 (fun u ↦ effSurvival f u / f u) :=
    hFb_cd.div hf_cd fun u ↦ (hf_pos u).ne'
  have hlin : Continuous (fun q : ℝ × ℝ ↦ q.2 + (K : ℝ) * γc * q.1) :=
    continuous_snd.add (continuous_const.mul continuous_fst)
  have hA_c : Continuous (fun q : ℝ × ℝ ↦ odeNumA K γc γd g q.1 q.2) := by
    simp only [odeNumA_apply]
    exact ((continuous_const.mul continuous_fst).sub continuous_snd).add
      (hg_cd.continuous.comp hlin)
  have hBP_c : Continuous (fun q : ℝ × ℝ ↦ odeDenPlus K γc γd f g q.1 q.2) := by
    simp only [odeDenPlus_def]; exact (hqP_cd.continuous.neg.comp hlin).sub hA_c
  have hAz_c : Continuous (fun q : ℝ × ℝ ↦ -1 + deriv g (q.2 + (K : ℝ) * γc * q.1)) :=
    continuous_const.add ((contDiff_one_iff_deriv.mp hg_cd).2.comp hlin)
  have hBPz_c : Continuous (fun q : ℝ × ℝ ↦
      1 - deriv (fun u ↦ effSurvival f u / f u) (q.2 + (K : ℝ) * γc * q.1) -
        deriv g (q.2 + (K : ℝ) * γc * q.1)) :=
    (continuous_const.sub ((contDiff_one_iff_deriv.mp hqP_cd).2.comp hlin)).sub
      ((contDiff_one_iff_deriv.mp hg_cd).2.comp hlin)
  have hsub : Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun _ ht ↦ ne_of_gt ht
  exact ode_eqOn_of_eq_at_quotient isOpen_Ioi isPreconnected_Ioi hA_c hBP_c hAz_c hBPz_c
    (hasDerivAt_odeNumA_z K γc γd hg_cd)
    (hasDerivAt_odeDenPlus_z K γc γd hf_cd hg_cd hf_pos hf_int)
    ((isOligopolyODESol_iff.mp hp₁).2.1.continuousOn.mono hsub)
    ((isOligopolyODESol_iff.mp hp₂).2.1.continuousOn.mono hsub)
    (fun t ht ↦ ((isOligopolyODESol_iff.mp hp₁).2.2.2 t ht).1)
    (fun t ht ↦ hasDerivAt_odeSol_plus hp₁ ht)
    (fun t ht ↦ hasDerivAt_odeSol_plus hp₂ ht) hn₀ heq

private lemma strict_order_of_ne_on_interval {s : Set ℝ} (hs_conv : Convex ℝ s) {p₁ p₂ : ℝ → ℝ}
    (hp₁_c : ContinuousOn p₁ s) (hp₂_c : ContinuousOn p₂ s)
    (hne : ∀ t ∈ s, p₁ t ≠ p₂ t) {n₀ : ℝ} (hn₀ : n₀ ∈ s) :
    (∀ n ∈ s, p₁ n < p₂ n) ∨ (∀ n ∈ s, p₂ n < p₁ n) := by
  have hdiff_c : ContinuousOn (fun t ↦ p₁ t - p₂ t) s := hp₁_c.sub hp₂_c
  rcases lt_or_gt_of_ne (hne n₀ hn₀) with hlt | hgt
  · refine Or.inl fun n hn ↦ lt_of_not_ge fun hge ↦ ?_
    have hgt' : p₂ n < p₁ n := hge.lt_of_ne' (hne n hn)
    rcases le_total n₀ n with hord | hord
    · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hord
        (hdiff_c.mono (hs_conv.ordConnected.out hn₀ hn))
        (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Icc _ _)
      exact hne c (hs_conv.ordConnected.out hn₀ hn hc) (sub_eq_zero.mp hc0)
    · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hord
        (hdiff_c.mono (hs_conv.ordConnected.out hn hn₀))
        (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Icc _ _)
      exact hne c (hs_conv.ordConnected.out hn hn₀ hc) (sub_eq_zero.mp hc0)
  · refine Or.inr fun n hn ↦ lt_of_not_ge fun hge ↦ ?_
    have hlt' : p₁ n < p₂ n := hge.lt_of_ne (hne n hn)
    rcases le_total n₀ n with hord | hord
    · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hord
        (hdiff_c.mono (hs_conv.ordConnected.out hn₀ hn))
        (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Icc _ _)
      exact hne c (hs_conv.ordConnected.out hn₀ hn hc) (sub_eq_zero.mp hc0)
    · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hord
        (hdiff_c.mono (hs_conv.ordConnected.out hn hn₀))
        (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Icc _ _)
      exact hne c (hs_conv.ordConnected.out hn hn₀ hc) (sub_eq_zero.mp hc0)

/-- **Strict ordering on `(-∞, 0)` (`July26.tex:1081`)**: two distinct solutions of the oligopoly
ODE on `(-∞, 0)` are strictly ordered everywhere on `(-∞, 0)`. -/
theorem odeSol_strict_order_Iio {K : ℕ} {γc γd : ℝ} {f g p₁ p₂ : ℝ → ℝ}
    (hf_cd : ContDiff ℝ 1 f) (hg_cd : ContDiff ℝ 1 g) (hf_pos : ∀ y, 0 < f y)
    (hf_int : Integrable f volume) (hp₁ : IsOligopolyODESol K γc γd f g p₁)
    (hp₂ : IsOligopolyODESol K γc γd f g p₂) (hdiff : ∃ n₀ < 0, p₁ n₀ ≠ p₂ n₀) :
    (∀ n < 0, p₁ n < p₂ n) ∨ (∀ n < 0, p₂ n < p₁ n) := by
  obtain ⟨n₀, hn₀, hne₀⟩ := hdiff
  have hsub : Iio (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun _ ht ↦ ne_of_lt ht
  exact strict_order_of_ne_on_interval (convex_Iio 0)
    ((isOligopolyODESol_iff.mp hp₁).2.1.continuousOn.mono hsub)
    ((isOligopolyODESol_iff.mp hp₂).2.1.continuousOn.mono hsub)
    (fun t ht heq ↦ hne₀ (odeSol_eqOn_Iio_of_eq_at hf_cd hg_cd hf_pos hf_int hp₁ hp₂ ht heq hn₀))
    hn₀

/-- **Strict ordering on `(0, ∞)` (`July26.tex:1081`)**: two distinct solutions of the oligopoly
ODE on `(0, ∞)` are strictly ordered everywhere on `(0, ∞)`. -/
theorem odeSol_strict_order_Ioi {K : ℕ} {γc γd : ℝ} {f g p₁ p₂ : ℝ → ℝ}
    (hf_cd : ContDiff ℝ 1 f) (hg_cd : ContDiff ℝ 1 g) (hf_pos : ∀ y, 0 < f y)
    (hf_int : Integrable f volume) (hp₁ : IsOligopolyODESol K γc γd f g p₁)
    (hp₂ : IsOligopolyODESol K γc γd f g p₂) (hdiff : ∃ n₀ > 0, p₁ n₀ ≠ p₂ n₀) :
    (∀ n > 0, p₁ n < p₂ n) ∨ (∀ n > 0, p₂ n < p₁ n) := by
  obtain ⟨n₀, hn₀, hne₀⟩ := hdiff
  have hsub : Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun _ ht ↦ ne_of_gt ht
  exact strict_order_of_ne_on_interval (convex_Ioi 0)
    ((isOligopolyODESol_iff.mp hp₁).2.1.continuousOn.mono hsub)
    ((isOligopolyODESol_iff.mp hp₂).2.1.continuousOn.mono hsub)
    (fun t ht heq ↦ hne₀ (odeSol_eqOn_Ioi_of_eq_at hf_cd hg_cd hf_pos hf_int hp₁ hp₂ ht heq hn₀))
    hn₀

end SolutionOrdering

section GronwallUniqueness

private lemma tendsto_abs_mul_rpow_of_tail {h : ℝ → ℝ} {p : ℝ} {l : Filter ℝ}
    (hp : 0 < p) (hh_pos : ∀ z, 0 < h z)
    (htail : Tendsto (fun z : ℝ ↦ |z| ^ p⁻¹ * h z) l (𝓝 0)) :
    Tendsto (fun z : ℝ ↦ |z| * (h z) ^ p) l (𝓝 0) := by
  have hpow : Tendsto (fun z : ℝ ↦ (|z| ^ p⁻¹ * h z) ^ p) l (𝓝 ((0 : ℝ) ^ p)) :=
    ((Real.continuous_rpow_const hp.le).continuousAt.tendsto).comp htail
  rw [Real.zero_rpow hp.ne'] at hpow
  refine hpow.congr fun z ↦ ?_
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg z) _) (hh_pos z).le,
    ← Real.rpow_mul (abs_nonneg z), inv_mul_cancel₀ hp.ne', Real.rpow_one]

private lemma tendsto_rpow_of_abs_mul_rpow {h : ℝ → ℝ} {p : ℝ} {l : Filter ℝ}
    (hh_pos : ∀ z, 0 < h z) (habs : ∀ᶠ z in l, (1 : ℝ) ≤ |z|)
    (hlim : Tendsto (fun z : ℝ ↦ |z| * (h z) ^ p) l (𝓝 0)) :
    Tendsto (fun z : ℝ ↦ (h z) ^ p) l (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun z ↦ (Real.rpow_pos_of_pos (hh_pos z) p).le)
    (habs.mono fun z hz ↦ le_mul_of_one_le_left (Real.rpow_pos_of_pos (hh_pos z) p).le hz) hlim

private lemma odeUpperMinus_shift_props {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) :
    let u := fun t ↦ odeUpperMinus K γc γd g t + (K : ℝ) * γc * t
    let z0 := Function.invFun (fun y : ℝ ↦ y - g y) 0
    Monotone u ∧ Continuous u ∧
      (∀ n : ℝ, ∃ u' : ℝ, HasDerivAt u u' n ∧ 0 < u' ∧
        (1 - deriv g (u n)) * u' = γd + (K : ℝ) * γc) ∧
      (∀ n ≤ 0, (γd + (K : ℝ) * γc) * (-n) ≤ Cg * (z0 - u n)) ∧
      (∀ n ≥ 0, (γd + (K : ℝ) * γc) * n ≤ Cg * (u n - z0)) ∧
      Tendsto u atBot atBot ∧ Tendsto u atTop atTop := by
  rcases odeBarrierHypotheses_iff.mp hB with
    ⟨_, hγc, hγd, _, hCg, _, _, hg_cd, _, _, _, hg_bnd, _⟩
  have hw_s := odeUpperMinus_props hB
  let u : ℝ → ℝ := fun t ↦ odeUpperMinus K γc γd g t + (K : ℝ) * γc * t
  let z0 := Function.invFun (fun y : ℝ ↦ y - g y) 0
  let c := γd + (K : ℝ) * γc; have hc_pos : 0 < c := by positivity
  have hu_eq : ∀ t, u t - g (u t) = c * t := fun t ↦ by
    have hA := hw_s.2.2.2.1 t; rw [odeNumA_apply] at hA; dsimp [u, c]; linarith
  have hu_d : ∀ n : ℝ, ∃ u' : ℝ, HasDerivAt u u' n ∧ 0 < u' ∧ (1 - deriv g (u n)) * u' = c :=
    fun n ↦ by
      obtain ⟨w', hw'_d, _, _, hw'_pos⟩ := hw_s.2.2.2.2.2.2 n
      have hd : HasDerivAt u (w' + (K : ℝ) * γc) n :=
        hw'_d.add (by simpa using (hasDerivAt_id n).const_mul ((K : ℝ) * γc))
      have h1 : HasDerivAt (fun t ↦ u t - g (u t))
          ((1 - deriv g (u n)) * (w' + (K : ℝ) * γc)) n :=
        ((hasDerivAt_id' (u n)).fun_sub
          (hg_cd.differentiable one_ne_zero (u n)).hasDerivAt).comp n hd
      have h2 : HasDerivAt (fun t ↦ c * t) c n := by simpa using (hasDerivAt_id n).const_mul c
      exact ⟨w' + (K : ℝ) * γc, hd, by positivity, ((funext hu_eq) ▸ h1).unique h2⟩
  have h0 : z0 - g z0 = 0 := by
    have := hu_eq 0; simp only [u, mul_zero, add_zero, hw_s.2.1] at this; exact this
  have hφ_mvt : ∀ a b : ℝ, a ≤ b → (b - g b) - (a - g a) ≤ Cg * (b - a) := fun a b hab ↦
    mvt_upper_of_hasDerivAt hab (continuous_id.sub hg_cd.continuous).continuousOn
      (fun x _ ↦ (hasDerivAt_id' x).fun_sub (hg_cd.differentiable one_ne_zero x).hasDerivAt)
      (fun x _ ↦ (hg_bnd x).2)
  have hle : ∀ n ≤ 0, c * (-n) ≤ Cg * (z0 - u n) := fun n hn ↦ by
    linarith [hφ_mvt (u n) z0 (hw_s.2.2.2.2.1 n hn), hu_eq n]
  have hge : ∀ n ≥ 0, c * n ≤ Cg * (u n - z0) := fun n hn ↦ by
    linarith [hφ_mvt z0 (u n) (hw_s.2.2.2.2.2.1 n hn), hu_eq n]
  refine ⟨monotone_of_deriv_nonneg (fun n ↦ let ⟨_, hd, _, _⟩ := hu_d n; hd.differentiableAt)
      (fun n ↦ let ⟨_, hd, hp, _⟩ := hu_d n; hd.deriv.symm ▸ hp.le),
    hw_s.2.2.1.add (continuous_const.mul continuous_id), hu_d, hle, hge,
    tendsto_atBot.mpr fun B ↦ (eventually_le_atBot (min 0 (Cg * (B - z0) / c))).mono fun n hn ↦ by
      have h1 := hle n (hn.trans (min_le_left _ _))
      have h2 : n * c ≤ Cg * (B - z0) := (le_div_iff₀ hc_pos).mp (hn.trans (min_le_right _ _))
      nlinarith,
    tendsto_atTop.mpr fun B ↦ (eventually_ge_atTop (max 0 (Cg * (B - z0) / c))).mono fun n hn ↦ by
      have h1 := hge n ((le_max_left _ _).trans hn)
      have h2 : Cg * (B - z0) ≤ n * c := (div_le_iff₀ hc_pos).mp ((le_max_right _ _).trans hn)
      nlinarith⟩

private lemma gronwall_contra_Iio {K : ℕ} {γc γd : ℝ} {f g p₁ p₂ : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hUni : AssODEUni K γc γd f g)
    (hp₁ : IsOligopolyODESol K γc γd f g p₁) (hp₂ : IsOligopolyODESol K γc γd f g p₂)
    (hlt : ∀ n < 0, p₂ n < p₁ n) : False := by
  rcases odeBarrierHypotheses_iff.mp hB with
    ⟨hK, hγc, hγd, hδ, hCg, _, hf_cd, hg_cd, hf_pos, hf_int, _, hg_bnd, _, hfM_bnd, _⟩
  rcases assODEUni_def K γc γd f g ▸ hUni with
    ⟨_, _, nMinus, _, δMinus, _, _, _, hδM, _, hdgM, _, htailM, _⟩
  obtain ⟨hF_pos, _, hF_d, _, hF_cd, _⟩ := integrable_eff_derivs hf_cd hf_pos hf_int
  have h1_enc := odeSol_barrier_enclosure hB hp₁; have h2_enc := odeSol_barrier_enclosure hB hp₂
  have hw_s := odeUpperMinus_props hB; have hv_s := odeLowerMinus_props hB
  obtain ⟨hu_mono, hu_c, hu_d, hu_le, _, hu_bot, _⟩ := odeUpperMinus_shift_props hB
  let v := odeLowerMinus K γc γd f g; let w := odeUpperMinus K γc γd g
  let k := (K : ℝ) * γc; let c := γd + k; let cK := ((K : ℝ) - 1) * γc
  have hc_pos : 0 < c := by positivity
  have hcK_pos : 0 < cK := mul_pos (sub_pos.mpr (by exact_mod_cast (by omega : 1 < K))) hγc
  let u : ℝ → ℝ := fun n ↦ w n + k * n
  let z0 := Function.invFun (fun y : ℝ ↦ y - g y) 0
  obtain ⟨m₀, hm₀_neg, hm₀_u⟩ : ∃ m₀ < 0, u m₀ ≤ nMinus := by
    obtain ⟨m₀, h1, h2⟩ := ((hu_bot.eventually (eventually_le_atBot nMinus)).and
      (eventually_lt_atBot (0 : ℝ))).exists
    exact ⟨m₀, h2, h1⟩
  let pExp : ℝ := cK * δMinus ^ 2 / c; have hpExp_pos : 0 < pExp := by positivity
  let Δ : ℝ → ℝ := fun n ↦ p₁ n - p₂ n
  let Φ : ℝ → ℝ := fun n ↦ Δ n * (effCDF f (u n)) ^ pExp
  have hΦ_anti : AntitoneOn Φ (Iic m₀) := by
    have hΔ_c : ContinuousOn Δ (Iic m₀) :=
      ((isOligopolyODESol_iff.mp hp₁).2.1.continuousOn.mono fun _ ht ↦
        (lt_of_le_of_lt ht hm₀_neg).ne).sub
      ((isOligopolyODESol_iff.mp hp₂).2.1.continuousOn.mono fun _ ht ↦
        (lt_of_le_of_lt ht hm₀_neg).ne)
    have hFp_c : Continuous (fun n ↦ (effCDF f (u n)) ^ pExp) :=
      (Real.continuous_rpow_const hpExp_pos.le).comp (hF_cd.continuous.comp hu_c)
    have hΦ_d : ∀ n ∈ Iic m₀, ∃ d : ℝ, HasDerivAt Φ d n ∧ d ≤ 0 := fun n hn ↦ by
      have hn_neg : n < 0 := lt_of_le_of_lt hn hm₀_neg
      have hun_le : u n ≤ nMinus := (hu_mono hn).trans hm₀_u
      obtain ⟨u', hu'_d, hu'_pos, hu'_eq⟩ := hu_d n
      have hΔ_d :=
        (hasDerivAt_odeSol_minus hp₁ hn_neg).fun_sub (hasDerivAt_odeSol_minus hp₂ hn_neg)
      have hFp_d : HasDerivAt (fun t ↦ (effCDF f (u t)) ^ pExp)
          ((f (u n) * u') * pExp * (effCDF f (u n)) ^ (pExp - 1)) n :=
        ((hF_d (u n)).comp n hu'_d).rpow_const (Or.inl (hF_pos (u n)).ne')
      refine ⟨_, hΔ_d.mul hFp_d, ?_⟩
      have hB_eq : odeDenMinus K γc γd f g n (w n) = effCDF f (u n) / f (u n) := by
        rw [odeDenMinus_def, hw_s.2.2.2.1 n, sub_zero]
      have hB_mono : MonotoneOn (fun z ↦ odeDenMinus K γc γd f g n z) (Icc (v n) (w n)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun z _ ↦ (hasDerivAt_odeDenMinus_z K γc γd hf_cd hg_cd hf_pos hf_int n
            z).continuousAt.continuousWithinAt)
          (fun z _ ↦ (hasDerivAt_odeDenMinus_z K γc γd hf_cd hg_cd hf_pos hf_int n
            z).differentiableAt.differentiableWithinAt)
          (fun z hz ↦ by
            rw [interior_Icc] at hz
            rw [(hasDerivAt_odeDenMinus_z K γc γd hf_cd hg_cd hf_pos hf_int n z).deriv]
            linarith [(hfM_bnd (z + k * n) (by linarith [hz.2, hw_s.2.2.2.2.1 n hn_neg.le])).1])
      have h1b := h1_enc.1 n hn_neg; have h2b := h2_enc.1 n hn_neg; have h12 := hlt n hn_neg
      have hB2_pos : 0 < odeDenMinus K γc γd f g n (p₂ n) :=
        lt_of_lt_of_le (mul_pos hδ (sub_pos.mpr h2b.1))
          (odeNumA_odeDenMinus_bounds hB hn_neg.le h2b.1.le h2b.2.le).2.2.1
      have hB2_le_B1 := hB_mono ⟨h2b.1.le, h2b.2.le⟩ ⟨h1b.1.le, h1b.2.le⟩ h12.le
      have hB1_le_Bw :=
        hB_mono ⟨h1b.1.le, h1b.2.le⟩ ⟨(hv_s.2.2.1 n hn_neg.le).1.le, le_rfl⟩ h1b.2.le
      have hB1_pos := hB2_pos.trans_le hB2_le_B1
      have hA2_nn : 0 ≤ odeNumA K γc γd g n (p₂ n) :=
        (mul_nonneg hδ.le (sub_nonneg.mpr h2b.2.le)).trans
          (odeNumA_odeDenMinus_bounds hB hn_neg.le h2b.1.le h2b.2.le).1
      have hA_diff : odeNumA K γc γd g n (p₁ n) - odeNumA K γc γd g n (p₂ n) ≤ -δMinus * Δ n :=
        mvt_upper_of_hasDerivAt h12.le
          (fun z _ ↦ (hasDerivAt_odeNumA_z K γc γd hg_cd n z).continuousAt.continuousWithinAt)
          (fun z _ ↦ hasDerivAt_odeNumA_z K γc γd hg_cd n z)
          (fun z hz ↦ by
            have hz_le : z + k * n ≤ nMinus :=
              (by linarith [hz.2, h1b.2] : z + k * n ≤ u n).trans hun_le
            linarith [hdgM (z + k * n) hz_le])
      have hstep1 : odeNumA K γc γd g n (p₁ n) / odeDenMinus K γc γd f g n (p₁ n) -
          odeNumA K γc γd g n (p₂ n) / odeDenMinus K γc γd f g n (p₂ n) ≤
          (odeNumA K γc γd g n (p₁ n) - odeNumA K γc γd g n (p₂ n)) /
            odeDenMinus K γc γd f g n (p₁ n) := by
        rw [sub_div]; linarith [div_le_div_of_nonneg_left hA2_nn hB2_pos hB2_le_B1]
      have hstep2 : (odeNumA K γc γd g n (p₁ n) - odeNumA K γc γd g n (p₂ n)) /
          odeDenMinus K γc γd f g n (p₁ n) ≤
          (-δMinus * Δ n) / odeDenMinus K γc γd f g n (w n) := by
        refine (div_le_div_of_nonneg_right hA_diff hB1_pos.le).trans ?_
        rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (mul_nonneg hδM.le (sub_pos.mpr h12).le) hB1_pos hB1_le_Bw
      have hΔ'_le : cK * odeNumA K γc γd g n (p₁ n) / odeDenMinus K γc γd f g n (p₁ n) -
          cK * odeNumA K γc γd g n (p₂ n) / odeDenMinus K γc γd f g n (p₂ n) ≤
          -(cK * δMinus * (f (u n) / effCDF f (u n)) * Δ n) := by
        have hmul := mul_le_mul_of_nonneg_left (hstep1.trans hstep2) hcK_pos.le
        rw [hB_eq] at hmul
        have hrew : cK * ((-δMinus * Δ n) / (effCDF f (u n) / f (u n))) =
            -(cK * δMinus * (f (u n) / effCDF f (u n)) * Δ n) := by
          field_simp [(hF_pos (u n)).ne', (hf_pos (u n)).ne']
        have hlhs : cK * odeNumA K γc γd g n (p₁ n) / odeDenMinus K γc γd f g n (p₁ n) -
            cK * odeNumA K γc γd g n (p₂ n) / odeDenMinus K γc γd f g n (p₂ n) =
            cK * (odeNumA K γc γd g n (p₁ n) / odeDenMinus K γc γd f g n (p₁ n) -
              odeNumA K γc γd g n (p₂ n) / odeDenMinus K γc γd f g n (p₂ n)) := by ring
        rw [hlhs]; linarith
      have hu'_bnd : pExp * u' ≤ cK * δMinus := by
        have h1 : δMinus * u' ≤ c := by nlinarith [hdgM (u n) hun_le]
        dsimp [pExp]; rw [div_mul_eq_mul_div, div_le_iff₀ hc_pos]
        nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hcK_pos.le hδM.le)]
      have hpow_sub : (effCDF f (u n)) ^ (pExp - 1) =
          (effCDF f (u n)) ^ pExp / effCDF f (u n) := by
        rw [Real.rpow_sub (hF_pos (u n)), Real.rpow_one]
      have hfac : (cK * odeNumA K γc γd g n (p₁ n) / odeDenMinus K γc γd f g n (p₁ n) -
          cK * odeNumA K γc γd g n (p₂ n) / odeDenMinus K γc γd f g n (p₂ n)) *
            (effCDF f (u n)) ^ pExp +
          Δ n * (f (u n) * u' * pExp * (effCDF f (u n)) ^ (pExp - 1)) =
          ((cK * odeNumA K γc γd g n (p₁ n) / odeDenMinus K γc γd f g n (p₁ n) -
            cK * odeNumA K γc γd g n (p₂ n) / odeDenMinus K γc γd f g n (p₂ n)) +
            pExp * u' * (f (u n) / effCDF f (u n)) * Δ n) * (effCDF f (u n)) ^ pExp := by
        rw [hpow_sub]; field_simp [(hF_pos (u n)).ne']
      dsimp only [cK] at hfac; rw [hfac]
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.rpow_pos_of_pos (hF_pos (u n)) pExp).le
      have h2 := mul_le_mul_of_nonneg_right hu'_bnd
        (mul_nonneg (div_nonneg (hf_pos (u n)).le (hF_pos (u n)).le) (sub_pos.mpr h12).le)
      dsimp only [cK] at hΔ'_le h2; linarith
    exact antitoneOn_of_deriv_nonpos (convex_Iic m₀) (hΔ_c.mul hFp_c.continuousOn)
      (fun n hn ↦ let ⟨_, hd, _⟩ := hΦ_d n (interior_subset hn)
        hd.differentiableAt.differentiableWithinAt)
      (fun n hn ↦ let ⟨_, hd, hle⟩ := hΦ_d n (interior_subset hn); hd.deriv.symm ▸ hle)
  have hΦm₀_pos : 0 < Φ m₀ :=
    mul_pos (sub_pos.mpr (hlt m₀ hm₀_neg)) (Real.rpow_pos_of_pos (hF_pos (u m₀)) pExp)
  have hgap_bnd : ∀ n ≤ 0, w n - v n ≤ (w 0 - v 0) + (Cg / δ - 1) * (z0 - u n) := fun n hn ↦ by
    have hmvt := mvt_upper_of_hasDerivAt (φ := fun s ↦ v s - w s) (M := c * (1 / δ - 1 / Cg)) hn
      ((hv_s.2.1.sub hw_s.2.2.1.continuousOn).mono fun _ h ↦ h.2)
      (fun t ht ↦ let ⟨_, hv'_d, _⟩ := hv_s.2.2.2 t ht.2.le
        let ⟨_, hw'_d, _⟩ := hw_s.2.2.2.2.2.2 t
        (hv'_d.sub hw'_d).deriv.symm ▸ (hv'_d.sub hw'_d))
      (fun t ht ↦ by
        obtain ⟨v', hv'_d, _, hv'_u⟩ := hv_s.2.2.2 t ht.2.le
        obtain ⟨w', hw'_d, hw'_l, _, _⟩ := hw_s.2.2.2.2.2.2 t
        rw [(hv'_d.sub hw'_d).deriv]; dsimp [c, k] at *
        linarith [show c * (1 / δ - 1 / Cg) = c / δ - c / Cg by ring])
    have hδCg : 0 ≤ 1 / δ - 1 / Cg := by
      rw [sub_nonneg, one_div, one_div]; exact inv_anti₀ hδ ((hg_bnd 0).1.trans (hg_bnd 0).2)
    have hmul := mul_le_mul_of_nonneg_left (hu_le n hn) hδCg
    have halg : (1 / δ - 1 / Cg) * (Cg * (z0 - u n)) = (Cg / δ - 1) * (z0 - u n) := by
      field_simp [hδ.ne', hCg.ne']
    linarith
  have hexp_eq : pExp⁻¹ = ((K : ℝ) + γd / γc) / (((K : ℝ) - 1) * δMinus ^ 2) := by
    dsimp [pExp, cK, c, k]; field_simp [hγc.ne']; ring
  have hlim1 := tendsto_abs_mul_rpow_of_tail hpExp_pos hF_pos (hexp_eq ▸ htailM)
  have hlim0 := tendsto_rpow_of_abs_mul_rpow hF_pos
    ((eventually_le_atBot (-1 : ℝ)).mono fun z hz ↦ by
      rw [abs_of_neg (by linarith)]; linarith) hlim1
  let C₁ : ℝ := w 0 - v 0 + (Cg / δ - 1) * z0; let C₂ : ℝ := Cg / δ - 1
  have hlim_rhs :
      Tendsto (fun n : ℝ ↦ (C₁ + C₂ * |u n|) * (effCDF f (u n)) ^ pExp) atBot (𝓝 0) := by
    have hsum := (hlim0.const_mul C₁).add (hlim1.const_mul C₂)
    simp only [mul_zero, add_zero] at hsum
    exact (hsum.comp hu_bot).congr fun n ↦ by dsimp only [Function.comp_apply]; ring
  have hle_zero : Φ m₀ ≤ 0 := ge_of_tendsto hlim_rhs <| by
    filter_upwards [eventually_le_atBot m₀, hu_bot.eventually (eventually_le_atBot (0 : ℝ))]
      with n hn hun0
    change u n ≤ 0 at hun0
    have hn_neg : n < 0 := lt_of_le_of_lt hn hm₀_neg
    have hΔ_le : Δ n ≤ w n - v n := by
      have := h1_enc.1 n hn_neg; have := h2_enc.1 n hn_neg; dsimp [Δ, v, w]; linarith
    have hwv : w n - v n ≤ C₁ + C₂ * |u n| := by
      have hgap := hgap_bnd n hn_neg.le
      dsimp [C₁, C₂]; rw [abs_of_nonpos hun0]; linarith
    exact (hΦ_anti hn le_rfl hn).trans (mul_le_mul_of_nonneg_right (hΔ_le.trans hwv)
      (Real.rpow_pos_of_pos (hF_pos (u n)) pExp).le)
  linarith

private lemma gronwall_contra_Ioi {K : ℕ} {γc γd : ℝ} {f g p₁ p₂ : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hUni : AssODEUni K γc γd f g)
    (hp₁ : IsOligopolyODESol K γc γd f g p₁) (hp₂ : IsOligopolyODESol K γc γd f g p₂)
    (hlt : ∀ n > 0, p₂ n < p₁ n) : False := by
  rcases odeBarrierHypotheses_iff.mp hB with
    ⟨hK, hγc, hγd, hδ, hCg, _, hf_cd, hg_cd, hf_pos, hf_int, _, hg_bnd, _, _, hfP_bnd⟩
  rcases assODEUni_def K γc γd f g ▸ hUni with
    ⟨_, _, _, nPlus, _, δPlus, _, _, _, hδP, _, hdgP, _, htailP⟩
  obtain ⟨_, hFb_pos, _, hFb_d, _, hFb_cd⟩ := integrable_eff_derivs hf_cd hf_pos hf_int
  have h1_enc := odeSol_barrier_enclosure hB hp₁; have h2_enc := odeSol_barrier_enclosure hB hp₂
  have hw_s := odeUpperMinus_props hB; have hvP_s := odeUpperPlus_props hB
  obtain ⟨hu_mono, hu_c, hu_d, _, hu_ge, _, hu_top⟩ := odeUpperMinus_shift_props hB
  let wPlus := odeLowerPlus K γc γd g; let vPlus := odeUpperPlus K γc γd f g
  have hwP_eq : wPlus = odeUpperMinus K γc γd g := hw_s.1
  let k := (K : ℝ) * γc; let c := γd + k; let cK := ((K : ℝ) - 1) * γc
  have hc_pos : 0 < c := by positivity
  have hcK_pos : 0 < cK := mul_pos (sub_pos.mpr (by exact_mod_cast (by omega : 1 < K))) hγc
  let u : ℝ → ℝ := fun n ↦ odeUpperMinus K γc γd g n + k * n
  let z0 := Function.invFun (fun y : ℝ ↦ y - g y) 0
  obtain ⟨m₀, hm₀_pos, hm₀_u⟩ : ∃ m₀ > 0, nPlus ≤ u m₀ := by
    obtain ⟨m₀, h1, h2⟩ := ((hu_top.eventually (eventually_ge_atTop nPlus)).and
      (eventually_gt_atTop (0 : ℝ))).exists
    exact ⟨m₀, h2, h1⟩
  let pExp : ℝ := cK * δPlus ^ 2 / c; have hpExp_pos : 0 < pExp := by positivity
  let Δ : ℝ → ℝ := fun n ↦ p₁ n - p₂ n
  let Ψ : ℝ → ℝ := fun n ↦ Δ n * (effSurvival f (u n)) ^ pExp
  have hΨ_mono : MonotoneOn Ψ (Ici m₀) := by
    have hΔ_c : ContinuousOn Δ (Ici m₀) :=
      ((isOligopolyODESol_iff.mp hp₁).2.1.continuousOn.mono fun _ ht ↦
        (lt_of_lt_of_le hm₀_pos ht).ne').sub
      ((isOligopolyODESol_iff.mp hp₂).2.1.continuousOn.mono fun _ ht ↦
        (lt_of_lt_of_le hm₀_pos ht).ne')
    have hFbp_c : Continuous (fun n ↦ (effSurvival f (u n)) ^ pExp) :=
      (Real.continuous_rpow_const hpExp_pos.le).comp (hFb_cd.continuous.comp hu_c)
    have hΨ_d : ∀ n ∈ Ici m₀, ∃ d : ℝ, HasDerivAt Ψ d n ∧ 0 ≤ d := fun n hn ↦ by
      have hn_pos : 0 < n := lt_of_lt_of_le hm₀_pos hn
      have hun_ge : nPlus ≤ u n := hm₀_u.trans (hu_mono hn)
      obtain ⟨u', hu'_d, hu'_pos, hu'_eq⟩ := hu_d n
      have hΔ_d := (hasDerivAt_odeSol_plus hp₁ hn_pos).fun_sub (hasDerivAt_odeSol_plus hp₂ hn_pos)
      have hFbp_d : HasDerivAt (fun t ↦ (effSurvival f (u t)) ^ pExp)
          ((-f (u n) * u') * pExp * (effSurvival f (u n)) ^ (pExp - 1)) n :=
        ((hFb_d (u n)).comp n hu'_d).rpow_const (Or.inl (hFb_pos (u n)).ne')
      refine ⟨_, hΔ_d.mul hFbp_d, ?_⟩
      have hB_eq : -odeDenPlus K γc γd f g n (wPlus n) = effSurvival f (u n) / f (u n) := by
        rw [odeDenPlus_def, hwP_eq, hw_s.2.2.2.1 n, sub_zero, neg_neg]
      have hB_mono : MonotoneOn (fun z ↦ odeDenPlus K γc γd f g n z) (Icc (wPlus n) (vPlus n)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun z _ ↦ (hasDerivAt_odeDenPlus_z K γc γd hf_cd hg_cd hf_pos hf_int n
            z).continuousAt.continuousWithinAt)
          (fun z _ ↦ (hasDerivAt_odeDenPlus_z K γc γd hf_cd hg_cd hf_pos hf_int n
            z).differentiableAt.differentiableWithinAt)
          (fun z hz ↦ by
            rw [interior_Icc] at hz
            rw [(hasDerivAt_odeDenPlus_z K γc γd hf_cd hg_cd hf_pos hf_int n z).deriv]
            have hw_z0 := hw_s.2.2.2.2.2.1 n hn_pos.le; rw [← hwP_eq] at hw_z0
            linarith [(hfP_bnd (z + k * n) (by linarith [hz.1])).1])
      have h1b := h1_enc.2.1 n hn_pos; have h2b := h2_enc.2.1 n hn_pos; have h12 := hlt n hn_pos
      have hB1_neg : odeDenPlus K γc γd f g n (p₁ n) < 0 := by
        linarith [mul_pos hδ (sub_pos.mpr h1b.2),
          (odeNumA_odeDenPlus_bounds hB hn_pos.le h1b.1.le h1b.2.le).2.2.2]
      have hB2_le_B1 := hB_mono ⟨h2b.1.le, h2b.2.le⟩ ⟨h1b.1.le, h1b.2.le⟩ h12.le
      have hBw_le_B2 :=
        hB_mono ⟨le_rfl, (hvP_s.2.2.1 n hn_pos.le).1.le⟩ ⟨h2b.1.le, h2b.2.le⟩ h2b.1.le
      have hA1_np : odeNumA K γc γd g n (p₁ n) ≤ 0 := by
        linarith [mul_nonneg hδ.le (sub_nonneg.mpr h1b.1.le),
          (odeNumA_odeDenPlus_bounds hB hn_pos.le h1b.1.le h1b.2.le).2.1]
      have hA_diff : odeNumA K γc γd g n (p₁ n) - odeNumA K γc γd g n (p₂ n) ≤ -δPlus * Δ n :=
        mvt_upper_of_hasDerivAt h12.le
          (fun z _ ↦ (hasDerivAt_odeNumA_z K γc γd hg_cd n z).continuousAt.continuousWithinAt)
          (fun z _ ↦ hasDerivAt_odeNumA_z K γc γd hg_cd n z)
          (fun z hz ↦ by
            have hun_eq : u n = odeLowerPlus K γc γd g n + k * n := by
              dsimp [u]; rw [← hwP_eq]
            have hz_ge : nPlus ≤ z + k * n := hun_ge.trans (by linarith [hz.1, h2b.1])
            linarith [hdgP (z + k * n) hz_ge])
      have hstep1 : (-odeNumA K γc γd g n (p₁ n) - -odeNumA K γc γd g n (p₂ n)) /
          (-odeDenPlus K γc γd f g n (p₂ n)) ≤
          (-odeNumA K γc γd g n (p₁ n)) / (-odeDenPlus K γc γd f g n (p₁ n)) -
          (-odeNumA K γc γd g n (p₂ n)) / (-odeDenPlus K γc γd f g n (p₂ n)) := by
        rw [sub_div]
        linarith [div_le_div_of_nonneg_left (neg_nonneg.mpr hA1_np) (neg_pos.mpr hB1_neg)
          (neg_le_neg hB2_le_B1)]
      have hstep2 : (δPlus * Δ n) / (-odeDenPlus K γc γd f g n (wPlus n)) ≤
          (-odeNumA K γc γd g n (p₁ n) - -odeNumA K γc γd g n (p₂ n)) /
            (-odeDenPlus K γc γd f g n (p₂ n)) := by
        refine le_trans ?_ (div_le_div_of_nonneg_right (by linarith : δPlus * Δ n ≤
          -odeNumA K γc γd g n (p₁ n) - -odeNumA K γc γd g n (p₂ n)) (by linarith))
        exact div_le_div_of_nonneg_left (mul_nonneg hδP.le (sub_pos.mpr h12).le)
          (by linarith) (neg_le_neg hBw_le_B2)
      have hΔ'_ge : cK * δPlus * (f (u n) / effSurvival f (u n)) * Δ n ≤
          cK * odeNumA K γc γd g n (p₁ n) / odeDenPlus K γc γd f g n (p₁ n) -
          cK * odeNumA K γc γd g n (p₂ n) / odeDenPlus K γc γd f g n (p₂ n) := by
        have hmul := mul_le_mul_of_nonneg_left (hstep2.trans hstep1) hcK_pos.le
        rw [hB_eq] at hmul
        have hrew : cK * ((δPlus * Δ n) / (effSurvival f (u n) / f (u n))) =
            cK * δPlus * (f (u n) / effSurvival f (u n)) * Δ n := by
          field_simp [(hFb_pos (u n)).ne', (hf_pos (u n)).ne']
        have hrhs : cK * ((-odeNumA K γc γd g n (p₁ n)) / (-odeDenPlus K γc γd f g n (p₁ n)) -
            (-odeNumA K γc γd g n (p₂ n)) / (-odeDenPlus K γc γd f g n (p₂ n))) =
            cK * odeNumA K γc γd g n (p₁ n) / odeDenPlus K γc γd f g n (p₁ n) -
            cK * odeNumA K γc γd g n (p₂ n) / odeDenPlus K γc γd f g n (p₂ n) := by
          rw [neg_div_neg_eq, neg_div_neg_eq]; ring
        linarith
      have hu'_bnd : pExp * u' ≤ cK * δPlus := by
        have h1 : δPlus * u' ≤ c := by nlinarith [hdgP (u n) hun_ge]
        dsimp [pExp]; rw [div_mul_eq_mul_div, div_le_iff₀ hc_pos]
        nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hcK_pos.le hδP.le)]
      have hpow_sub : (effSurvival f (u n)) ^ (pExp - 1) =
          (effSurvival f (u n)) ^ pExp / effSurvival f (u n) := by
        rw [Real.rpow_sub (hFb_pos (u n)), Real.rpow_one]
      have hfac : (cK * odeNumA K γc γd g n (p₁ n) / odeDenPlus K γc γd f g n (p₁ n) -
          cK * odeNumA K γc γd g n (p₂ n) / odeDenPlus K γc γd f g n (p₂ n)) *
            (effSurvival f (u n)) ^ pExp +
          Δ n * (-f (u n) * u' * pExp * (effSurvival f (u n)) ^ (pExp - 1)) =
          ((cK * odeNumA K γc γd g n (p₁ n) / odeDenPlus K γc γd f g n (p₁ n) -
            cK * odeNumA K γc γd g n (p₂ n) / odeDenPlus K γc γd f g n (p₂ n)) -
            pExp * u' * (f (u n) / effSurvival f (u n)) * Δ n) *
            (effSurvival f (u n)) ^ pExp := by
        rw [hpow_sub]; field_simp [(hFb_pos (u n)).ne']; ring
      dsimp only [cK] at hfac; rw [hfac]
      refine mul_nonneg ?_ (Real.rpow_pos_of_pos (hFb_pos (u n)) pExp).le
      have h2 := mul_le_mul_of_nonneg_right hu'_bnd
        (mul_nonneg (div_nonneg (hf_pos (u n)).le (hFb_pos (u n)).le) (sub_pos.mpr h12).le)
      dsimp only [cK] at hΔ'_ge h2; linarith
    exact monotoneOn_of_deriv_nonneg (convex_Ici m₀) (hΔ_c.mul hFbp_c.continuousOn)
      (fun n hn ↦ let ⟨_, hd, _⟩ := hΨ_d n (interior_subset hn)
        hd.differentiableAt.differentiableWithinAt)
      (fun n hn ↦ let ⟨_, hd, hge⟩ := hΨ_d n (interior_subset hn); hd.deriv.symm ▸ hge)
  have hΨm₀_pos : 0 < Ψ m₀ :=
    mul_pos (sub_pos.mpr (hlt m₀ hm₀_pos)) (Real.rpow_pos_of_pos (hFb_pos (u m₀)) pExp)
  have hgap_bnd : ∀ n ≥ 0, vPlus n - wPlus n ≤ (vPlus 0 - wPlus 0) + (Cg / δ - 1) * (u n - z0) :=
    fun n hn ↦ by
      have hmvt := mvt_upper_of_hasDerivAt (φ := fun s ↦ vPlus s - wPlus s)
        (M := c * (1 / δ - 1 / Cg)) hn
        ((hvP_s.2.1.sub (hwP_eq ▸ hw_s.2.2.1).continuousOn).mono fun _ h ↦ h.1)
        (fun t ht ↦ let ⟨_, hv'_d, _⟩ := hvP_s.2.2.2 t ht.1.le
          let ⟨_, hw'_d, _⟩ := hw_s.2.2.2.2.2.2 t
          (hv'_d.sub (hwP_eq ▸ hw'_d)).deriv.symm ▸ (hv'_d.sub (hwP_eq ▸ hw'_d)))
        (fun t ht ↦ by
          obtain ⟨v', hv'_d, _, hv'_u⟩ := hvP_s.2.2.2 t ht.1.le
          obtain ⟨w', hw'_d, hw'_l, _, _⟩ := hw_s.2.2.2.2.2.2 t
          rw [(hv'_d.sub (hwP_eq ▸ hw'_d)).deriv]; dsimp [c, k] at *
          linarith [show c * (1 / δ - 1 / Cg) = c / δ - c / Cg by ring])
      have hδCg : 0 ≤ 1 / δ - 1 / Cg := by
        rw [sub_nonneg, one_div, one_div]; exact inv_anti₀ hδ ((hg_bnd 0).1.trans (hg_bnd 0).2)
      have hmul := mul_le_mul_of_nonneg_left (hu_ge n hn) hδCg
      have halg : (1 / δ - 1 / Cg) * (Cg * (u n - z0)) = (Cg / δ - 1) * (u n - z0) := by
        field_simp [hδ.ne', hCg.ne']
      linarith
  have hexp_eq : pExp⁻¹ = ((K : ℝ) + γd / γc) / (((K : ℝ) - 1) * δPlus ^ 2) := by
    dsimp [pExp, cK, c, k]; field_simp [hγc.ne']; ring
  have hlim1 := tendsto_abs_mul_rpow_of_tail hpExp_pos hFb_pos (hexp_eq ▸ htailP)
  have hlim0 := tendsto_rpow_of_abs_mul_rpow hFb_pos
    ((eventually_ge_atTop (1 : ℝ)).mono fun z hz ↦ by
      rw [abs_of_pos (by linarith)]; exact hz) hlim1
  let C₁ : ℝ := vPlus 0 - wPlus 0 - (Cg / δ - 1) * z0; let C₂ : ℝ := Cg / δ - 1
  have hlim_rhs : Tendsto (fun n : ℝ ↦ (C₁ + C₂ * |u n|) * (effSurvival f (u n)) ^ pExp)
      atTop (𝓝 0) := by
    have hsum := (hlim0.const_mul C₁).add (hlim1.const_mul C₂)
    simp only [mul_zero, add_zero] at hsum
    exact (hsum.comp hu_top).congr fun n ↦ by dsimp only [Function.comp_apply]; ring
  have hle_zero : Ψ m₀ ≤ 0 := ge_of_tendsto hlim_rhs <| by
    filter_upwards [eventually_ge_atTop m₀, hu_top.eventually (eventually_ge_atTop (0 : ℝ))]
      with n hn hun0
    change 0 ≤ u n at hun0
    have hn_pos : 0 < n := lt_of_lt_of_le hm₀_pos hn
    have hΔ_le : Δ n ≤ vPlus n - wPlus n := by
      have := h1_enc.2.1 n hn_pos; have := h2_enc.2.1 n hn_pos; dsimp [Δ, vPlus, wPlus]; linarith
    have hvw : vPlus n - wPlus n ≤ C₁ + C₂ * |u n| := by
      have hgap := hgap_bnd n hn_pos.le
      dsimp [C₁, C₂]; rw [abs_of_nonneg hun0]; linarith
    exact (hΨ_mono le_rfl hn hn).trans (mul_le_mul_of_nonneg_right (hΔ_le.trans hvw)
      (Real.rpow_pos_of_pos (hFb_pos (u n)) pExp).le)
  linarith

/-- **Left half-line uniqueness (`July26.tex:1073-1107`)**: under `ODEBarrierHypotheses` and
`AssODEUni`, any two solutions of the oligopoly ODE agree on `(-∞, 0)`. -/
theorem odeSol_unique_on_Iio_of_barrier {K : ℕ} {γc γd : ℝ} {f g p₁ p₂ : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hUni : AssODEUni K γc γd f g)
    (hp₁ : IsOligopolyODESol K γc γd f g p₁) (hp₂ : IsOligopolyODESol K γc γd f g p₂) :
    Set.EqOn p₁ p₂ (Set.Iio 0) := by
  rcases odeBarrierHypotheses_iff.mp hB with ⟨_, _, _, _, _, _, hf_cd, hg_cd, hf_pos, hf_int, _⟩
  intro n hn; by_contra hne
  rcases odeSol_strict_order_Iio hf_cd hg_cd hf_pos hf_int hp₁ hp₂ ⟨n, hn, hne⟩ with h | h
  · exact gronwall_contra_Iio hB hUni hp₂ hp₁ h
  · exact gronwall_contra_Iio hB hUni hp₁ hp₂ h

/-- **Right half-line uniqueness (`July26.tex:1073-1107`)**: under `ODEBarrierHypotheses` and
`AssODEUni`, any two solutions of the oligopoly ODE agree on `(0, ∞)`. -/
theorem odeSol_unique_on_Ioi_of_barrier {K : ℕ} {γc γd : ℝ} {f g p₁ p₂ : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hUni : AssODEUni K γc γd f g)
    (hp₁ : IsOligopolyODESol K γc γd f g p₁) (hp₂ : IsOligopolyODESol K γc γd f g p₂) :
    Set.EqOn p₁ p₂ (Set.Ioi 0) := by
  rcases odeBarrierHypotheses_iff.mp hB with ⟨_, _, _, _, _, _, hf_cd, hg_cd, hf_pos, hf_int, _⟩
  intro n hn; by_contra hne
  rcases odeSol_strict_order_Ioi hf_cd hg_cd hf_pos hf_int hp₁ hp₂ ⟨n, hn, hne⟩ with h | h
  · exact gronwall_contra_Ioi hB hUni hp₂ hp₁ h
  · exact gronwall_contra_Ioi hB hUni hp₁ hp₂ h

/-- **Global uniqueness on `ℝ \ {0}` (`\label{thm:ODE}`, `July26.tex:1073-1107`)**: under
`ODEBarrierHypotheses` and `AssODEUni`, any two solutions of the oligopoly ODE agree on
`{0}ᶜ`. -/
theorem odeSol_unique_of_barrier {K : ℕ} {γc γd : ℝ} {f g p₁ p₂ : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hUni : AssODEUni K γc γd f g)
    (hp₁ : IsOligopolyODESol K γc γd f g p₁) (hp₂ : IsOligopolyODESol K γc γd f g p₂) :
    Set.EqOn p₁ p₂ ({0}ᶜ) := fun _ hn ↦
  (lt_or_gt_of_ne (mem_compl_singleton_iff.mp hn)).elim
    (fun h ↦ odeSol_unique_on_Iio_of_barrier hB hUni hp₁ hp₂ h)
    (fun h ↦ odeSol_unique_on_Ioi_of_barrier hB hUni hp₁ hp₂ h)

end GronwallUniqueness

section BridgesAndThmODE

/-- Bridge `AssType ∧ AssGOli → AssODEUni` (`July26.tex:944-945`) via exponential tail decay of
log-concave densities (`effCDF_le_exp_decay`, `effSurvival_le_exp_decay`). -/
theorem assODEUni_of_assType_assGOli {Ω : Type*} [MeasurableSpace Ω]
    {fM fS : ℝ → ℝ} {ε S M : Ω → ℝ} {μ : Measure Ω} {K : ℕ} {γc γd : ℝ}
    (hγc : 0 < γc) (htype : AssType fM fS ε S M μ) (hg : AssGOli (condMean fM fS γc)) :
    AssODEUni K γc γd (effDensity fM fS γc) (condMean fM fS γc) := by
  let f := effDensity fM fS γc; let g := condMean fM fS γc
  obtain ⟨δ, hδ, hδ_le⟩ := exists_pos_one_sub_deriv_of_assType_assGOli htype hγc hg
  obtain ⟨C₁, _, r₁, hr₁, hF_dec⟩ := effCDF_le_exp_decay htype hγc
  obtain ⟨C₂, _, r₂, hr₂, hFb_dec⟩ := effSurvival_le_exp_decay htype hγc
  let α : ℝ := ((K : ℝ) + γd / γc) / (((K : ℝ) - 1) * δ ^ 2)
  have hF_lim : Tendsto (fun z : ℝ ↦ |z| ^ α * effCDF f z) atBot (𝓝 0) := by
    have hexp : Tendsto (fun z : ℝ ↦ C₁ * (|z| ^ α * Real.exp (r₁ * z))) atBot (𝓝 (C₁ * 0)) := by
      have hpos := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero α r₁ hr₁
      refine ((hpos.comp tendsto_neg_atBot_atTop).congr' ?_).const_mul C₁
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with z hz
      simp only [Function.comp_apply, abs_of_neg hz, mul_neg, neg_mul, neg_neg]
    rw [mul_zero] at hexp
    exact squeeze_zero'
      (Eventually.of_forall fun z ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg z) α)
        (effCDF_pos htype hγc z).le)
      (Eventually.of_forall fun z ↦ by
        calc |z| ^ α * effCDF f z ≤ |z| ^ α * (C₁ * Real.exp (r₁ * z)) :=
              mul_le_mul_of_nonneg_left (hF_dec z) (Real.rpow_nonneg (abs_nonneg z) α)
          _ = C₁ * (|z| ^ α * Real.exp (r₁ * z)) := by ring) hexp
  have hFb_lim : Tendsto (fun z : ℝ ↦ |z| ^ α * effSurvival f z) atTop (𝓝 0) := by
    have hexp : Tendsto (fun z : ℝ ↦ C₂ * (|z| ^ α * Real.exp (-r₂ * z))) atTop (𝓝 (C₂ * 0)) := by
      have hpos := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero α r₂ hr₂
      refine (hpos.congr' ?_).const_mul C₂
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
      rw [abs_of_pos hz]
    rw [mul_zero] at hexp
    exact squeeze_zero'
      (Eventually.of_forall fun z ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg z) α)
        (effSurvival_pos htype hγc z).le)
      (Eventually.of_forall fun z ↦ by
        calc |z| ^ α * effSurvival f z ≤ |z| ^ α * (C₂ * Real.exp (-r₂ * z)) :=
              mul_le_mul_of_nonneg_left (hFb_dec z) (Real.rpow_nonneg (abs_nonneg z) α)
          _ = C₂ * (|z| ^ α * Real.exp (-r₂ * z)) := by ring) hexp
  rw [assODEUni_def]
  exact ⟨contDiff_effDensity htype hγc, contDiff_condMean htype hγc,
    0, 0, δ, δ, le_rfl, le_rfl, hδ, hδ, fun y _ ↦ hδ_le y, fun y _ ↦ hδ_le y, hF_lim, hFb_lim⟩

/-- **Theorem 2.16 (`\label{thm:ODE}`) under `AssType ∧ AssGOli`** (`July26.tex:400-403`) for all
`γd ≥ 0`: unique increasing `C¹` solution on `ℝ \ {0}` with explicit barrier enclosure, positive
bounded derivatives, and ordered `0-`/`0+` limits. -/
theorem thm_ODE_of_assType {Ω : Type*} [MeasurableSpace Ω]
    {fM fS : ℝ → ℝ} {ε S M : Ω → ℝ} {μ : Measure Ω} {K : ℕ} {γc γd : ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hγd : 0 ≤ γd) (htype : AssType fM fS ε S M μ)
    (hg : AssGOli (condMean fM fS γc)) :
    let f := effDensity fM fS γc; let g := condMean fM fS γc
    ∃ p : ℝ → ℝ, IsOligopolyODESol K γc γd f g p ∧
      (∀ q : ℝ → ℝ, IsOligopolyODESol K γc γd f g q → Set.EqOn q p ({0}ᶜ)) ∧
      (∀ n < 0, odeLowerMinus K γc γd f g n < p n ∧ p n < odeUpperMinus K γc γd g n) ∧
      (∀ n > 0, odeLowerPlus K γc γd g n < p n ∧ p n < odeUpperPlus K γc γd f g n) ∧
      (∃ C > 0, ∀ n ∈ ({0}ᶜ : Set ℝ), 0 < deriv p n ∧ deriv p n ≤ C) ∧
      (∃ p0M p0P : ℝ, Tendsto p (𝓝[<] 0) (𝓝 p0M) ∧ Tendsto p (𝓝[>] 0) (𝓝 p0P) ∧
        p0M ≤ p0P ∧
        let yMinus := sInf {u : ℝ | effCDF f u / f u + u - g u = 0}
        let yPlus := sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0}
        let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
        yMinus < p0M ∧ p0M ≤ z0 ∧ z0 ≤ p0P ∧ p0P < yPlus) := by
  obtain ⟨_, _, hB⟩ := assType_assGOli_satisfies_barrier_hypotheses (γd := γd) hK hγc hγd htype hg
  have hUni := assODEUni_of_assType_assGOli (K := K) (γd := γd) hγc htype hg
  obtain ⟨p, hp_sol, hpM, hpP, hp_d, hlims⟩ := exists_oligopolyODESol_of_barrier hB
  exact ⟨p, hp_sol, fun q hq ↦ odeSol_unique_of_barrier hB hUni hq hp_sol, hpM, hpP, hp_d, hlims⟩

/-- **Theorem 2.16 (`\label{thm:ODE}`) with uniform lower derivative bound and `±∞` limits**
under `AssType ∧ AssGOli` and `0 < γd`. -/
theorem thm_ODE_boundedDeriv_of_assType {Ω : Type*} [MeasurableSpace Ω]
    {fM fS : ℝ → ℝ} {ε S M : Ω → ℝ} {μ : Measure Ω} {K : ℕ} {γc γd : ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hγd : 0 < γd) (htype : AssType fM fS ε S M μ)
    (hg : AssGOli (condMean fM fS γc)) :
    let f := effDensity fM fS γc; let g := condMean fM fS γc
    ∃ p : ℝ → ℝ, IsOligopolyODESol K γc γd f g p ∧
      (∀ q : ℝ → ℝ, IsOligopolyODESol K γc γd f g q → Set.EqOn q p ({0}ᶜ)) ∧
      (∀ n < 0, odeLowerMinus K γc γd f g n < p n ∧ p n < odeUpperMinus K γc γd g n) ∧
      (∀ n > 0, odeLowerPlus K γc γd g n < p n ∧ p n < odeUpperPlus K γc γd f g n) ∧
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ n ∈ ({0}ᶜ : Set ℝ), c₁ ≤ deriv p n ∧ deriv p n ≤ c₂) ∧
      (∃ p0M p0P : ℝ, Tendsto p (𝓝[<] 0) (𝓝 p0M) ∧ Tendsto p (𝓝[>] 0) (𝓝 p0P) ∧
        p0M ≤ p0P ∧
        let yMinus := sInf {u : ℝ | effCDF f u / f u + u - g u = 0}
        let yPlus := sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0}
        let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
        yMinus < p0M ∧ p0M < z0 ∧ z0 < p0P ∧ p0P < yPlus) ∧
      Tendsto p atBot atBot ∧ Tendsto p atTop atTop := by
  obtain ⟨_, _, hB⟩ :=
    assType_assGOli_satisfies_barrier_hypotheses (γd := γd) hK hγc hγd.le htype hg
  have hUni := assODEUni_of_assType_assGOli (K := K) (γd := γd) hγc htype hg
  obtain ⟨p, hp_sol, hpM, hpP, hp_d, hlims, hbot, htop⟩ :=
    exists_oligopolyODESol_boundedDeriv_of_assType_assGOli hK hγc hγd htype hg
  exact ⟨p, hp_sol, fun q hq ↦ odeSol_unique_of_barrier hB hUni hq hp_sol,
    hpM, hpP, hp_d, hlims, hbot, htop⟩

/-- **Complete barrier-based Theorem 2.16 (`\label{thm:ODE}(a)-(b)`)**: given
`ODEBarrierHypotheses` with `Cg < (γd + K * γc) / (K * γc)` and `AssODEUni`, there exists a
unique increasing `C¹` solution `p` on `{0}ᶜ` satisfying both part `(a)` (simultaneously for every
admissible `(εv, εw)` pair) and part `(b)` (uniform positive derivative bounds and `±∞` limits).
-/
theorem thm_ODE_of_barrier_assODEUni {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf)
    (hCg_lt : Cg < (γd + (K : ℝ) * γc) / ((K : ℝ) * γc)) (hUni : AssODEUni K γc γd f g) :
    ∃ p : ℝ → ℝ, IsOligopolyODESol K γc γd f g p ∧
      (∀ q : ℝ → ℝ, IsOligopolyODESol K γc γd f g q → Set.EqOn q p ({0}ᶜ)) ∧
      (∀ n < 0, odeLowerMinus K γc γd f g n < p n ∧ p n < odeUpperMinus K γc γd g n) ∧
      (∀ n > 0, odeLowerPlus K γc γd g n < p n ∧ p n < odeUpperPlus K γc γd f g n) ∧
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ n ∈ ({0}ᶜ : Set ℝ), c₁ ≤ deriv p n ∧ deriv p n ≤ c₂) ∧
      (∃ p0M p0P : ℝ, Tendsto p (𝓝[<] 0) (𝓝 p0M) ∧ Tendsto p (𝓝[>] 0) (𝓝 p0P) ∧
        p0M ≤ p0P ∧
        let yMinus := sInf {u : ℝ | effCDF f u / f u + u - g u = 0}
        let yPlus := sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0}
        let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
        yMinus < p0M ∧ p0M < z0 ∧ z0 < p0P ∧ p0P < yPlus ∧
        ∀ εv ∈ Set.Ioo (0 : ℝ) 1, ∀ εw ∈ Set.Ioo (0 : ℝ) 1,
          odeLowerEpsCond K γc γd δ Cf εv → odeUpperEpsCond K γc γd δ Cg Cf εw →
          εv + εw < 1 ∧
          (1 - εv) * yMinus + εv * z0 ≤ p0M ∧ p0M ≤ εw * yMinus + (1 - εw) * z0 ∧
          εw * yPlus + (1 - εw) * z0 ≤ p0P ∧ p0P ≤ (1 - εv) * yPlus + εv * z0) ∧
      Tendsto p atBot atBot ∧ Tendsto p atTop atTop := by
  obtain ⟨εv0, hεv0, εw0, hεw0, _, _, _, p, hp_sol, _, _, ⟨hc₁, hp_d⟩,
    ⟨p0M, p0P, h0M, h0P, h0le, h0_1, h0_2, h0_3, h0_4⟩, hbot, htop⟩ :=
    exists_oligopolyODESol_of_barrier_recipe hB hCg_lt
  have henc := odeSol_barrier_enclosure hB hp_sol
  have hyMinus_lt : sInf {u : ℝ | effCDF f u / f u + u - g u = 0} <
      Function.invFun (fun u ↦ u - g u) 0 := by
    have h := (odeLowerMinus_props hB).2.2.1 0 le_rfl
    rw [(odeLowerMinus_props hB).1, (odeUpperMinus_props hB).2.1] at h; exact h.1
  have hz0_lt : Function.invFun (fun u ↦ u - g u) 0 <
      sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0} := by
    have h := (odeUpperPlus_props hB).2.2.1 0 le_rfl
    rw [(odeUpperPlus_props hB).1, (odeUpperMinus_props hB).1,
      (odeUpperMinus_props hB).2.1] at h; exact h.1
  refine ⟨p, hp_sol, fun q hq ↦ odeSol_unique_of_barrier hB hUni hq hp_sol,
    henc.1, henc.2.1, ⟨_, _, hc₁, hp_d⟩, ⟨p0M, p0P, h0M, h0P, h0le,
      by nlinarith [hεv0.1, hyMinus_lt], by nlinarith [hεw0.1, hyMinus_lt],
      by nlinarith [hεw0.1, hz0_lt], by nlinarith [hεv0.1, hz0_lt],
      fun εv hεv εw hεw hCv hCw ↦ ?_⟩, hbot, htop⟩
  obtain ⟨hsum, p', hp'_sol, _, _, _, ⟨p0M', p0P', h0M', h0P', _, hb1, hb2, hb3, hb4⟩, _, _⟩ :=
    exists_oligopolyODESol_of_barrier_recipe_eps hB hεv hεw hCv hCw
  have heq : Set.EqOn p' p ({0}ᶜ) := odeSol_unique_of_barrier hB hUni hp'_sol hp_sol
  have hM_eq : p0M' = p0M := tendsto_nhds_unique h0M'
    (h0M.congr' (Eventually.mono self_mem_nhdsWithin fun t ht ↦ (heq (ne_of_lt ht)).symm))
  have hP_eq : p0P' = p0P := tendsto_nhds_unique h0P'
    (h0P.congr' (Eventually.mono self_mem_nhdsWithin fun t ht ↦ (heq (ne_of_gt ht)).symm))
  rw [hM_eq] at hb1 hb2; rw [hP_eq] at hb3 hb4
  exact ⟨hsum, hb1, hb2, hb3, hb4⟩

/-- **Theorem 2.16 (`\label{thm:ODE}(a)-(b)`) under Appendix B Assumptions `\label{ass:ODE:ex}`
and `\label{ass:ODE:uni}`** (`July26.tex:948-962`) together with integrability of `f` and
compact-gap monotonicity on `[y_-, (id - g)⁻¹(0)]` and `[(id - g)⁻¹(0), y_+]`. -/
theorem thm_ODE_of_assODEEx_assODEUni {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hγd : 0 ≤ γd) (hf_int : Integrable f volume)
    (hEx : AssODEEx K γc γd f g)
    (hGapM : ∀ y ∈ Set.Icc (sInf {u : ℝ | effCDF f u / f u + u - g u = 0})
        (Function.invFun (fun u : ℝ ↦ u - g u) 0),
      0 < 1 + deriv (fun u ↦ effCDF f u / f u) y - deriv g y)
    (hGapP : ∀ y ∈ Set.Icc (Function.invFun (fun u : ℝ ↦ u - g u) 0)
        (sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0}),
      0 < 1 - deriv (fun u ↦ effSurvival f u / f u) y - deriv g y)
    (hUni : AssODEUni K γc γd f g) :
    ∃ p : ℝ → ℝ, IsOligopolyODESol K γc γd f g p ∧
      (∀ q : ℝ → ℝ, IsOligopolyODESol K γc γd f g q → Set.EqOn q p ({0}ᶜ)) ∧
      (∀ n < 0, odeLowerMinus K γc γd f g n < p n ∧ p n < odeUpperMinus K γc γd g n) ∧
      (∀ n > 0, odeLowerPlus K γc γd g n < p n ∧ p n < odeUpperPlus K γc γd f g n) ∧
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ n ∈ ({0}ᶜ : Set ℝ), c₁ ≤ deriv p n ∧ deriv p n ≤ c₂) ∧
      (∃ p0M p0P : ℝ, Tendsto p (𝓝[<] 0) (𝓝 p0M) ∧ Tendsto p (𝓝[>] 0) (𝓝 p0P) ∧
        p0M ≤ p0P ∧
        let yMinus := sInf {u : ℝ | effCDF f u / f u + u - g u = 0}
        let yPlus := sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0}
        let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
        yMinus < p0M ∧ p0M < z0 ∧ z0 < p0P ∧ p0P < yPlus ∧
        ∃ δ Cg Cf : ℝ, Cg < (γd + (K : ℝ) * γc) / ((K : ℝ) * γc) ∧
          ODEBarrierHypotheses K γc γd f g δ Cg Cf ∧
          ∀ εv ∈ Set.Ioo (0 : ℝ) 1, ∀ εw ∈ Set.Ioo (0 : ℝ) 1,
            odeLowerEpsCond K γc γd δ Cf εv → odeUpperEpsCond K γc γd δ Cg Cf εw →
            εv + εw < 1 ∧
            (1 - εv) * yMinus + εv * z0 ≤ p0M ∧ p0M ≤ εw * yMinus + (1 - εw) * z0 ∧
            εw * yPlus + (1 - εw) * z0 ≤ p0P ∧ p0P ≤ (1 - εv) * yPlus + εv * z0) ∧
      Tendsto p atBot atBot ∧ Tendsto p atTop atTop := by
  obtain ⟨δ, Cg, Cf, hCg_lt, hB⟩ :=
    assODEEx_satisfies_barrier_hypotheses hK hγc hγd hf_int hEx hGapM hGapP
  obtain ⟨p, hp_sol, hp_uniq, hpM, hpP, hp_d,
    ⟨p0M, p0P, h0M, h0P, h0le, h1, h2, h3, h4, hpartA⟩, hbot, htop⟩ :=
    thm_ODE_of_barrier_assODEUni hB hCg_lt hUni
  exact ⟨p, hp_sol, hp_uniq, hpM, hpP, hp_d,
    ⟨p0M, p0P, h0M, h0P, h0le, h1, h2, h3, h4, δ, Cg, Cf, hCg_lt, hB, hpartA⟩, hbot, htop⟩

end BridgesAndThmODE

end Papers.arxiv_2107_12094
