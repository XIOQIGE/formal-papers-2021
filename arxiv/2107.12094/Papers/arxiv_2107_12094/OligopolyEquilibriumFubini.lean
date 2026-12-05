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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2107_12094.ClientHeterogeneous
public import Papers.arxiv_2107_12094.ClientSymmetric
public import Papers.arxiv_2107_12094.ConditionalPayoff
public import Papers.arxiv_2107_12094.Defs
public import Papers.arxiv_2107_12094.OligopolyEquilibriumPointwise
public import Papers.arxiv_2107_12094.OligopolyNecessary
public import Papers.arxiv_2107_12094.OligopolyODEExistence
public import Papers.arxiv_2107_12094.OligopolyODEUniqueness

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.Monotone

/-!
# Schedule Reconstruction and Global Payoff Dominance (`arXiv:2107.12094`, Theorem 2.19)

Formalizes price-schedule reconstruction `P_*(n) = ∫_0^n p_*(x) dx` from an oligopoly ODE
solution (`isPriceSchedule_integral_odeSol`, `isAdmissible_integral_odeSol`,
`eq_of_isPriceSchedule_eqOn_deriv`), barrier bridges (`assG_of_barrier`, `assMon_of_barrier`),
general compatible-deviation Fubini splitting (`fubini_split_of_compat`), and global payoff
dominance `dealerPayoffOli_le_self_of_barrier` (`July26.tex:1120-1279`) including strict
slope-limit truncations and `γd = 0`.
-/

public section

open Filter intervalIntegral MeasureTheory ProbabilityTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2107_12094

section ScheduleReconstruction

private lemma limUnder_congr' {α β : Type*} [Nonempty β] [TopologicalSpace β]
    {l : Filter α} {f g : α → β} (h : f =ᶠ[l] g) :
    limUnder l f = limUnder l g := by
  rw [limUnder, limUnder, Filter.map_congr h]

private lemma intervalIntegrable_of_strictMonoOn_compl_zero {p : ℝ → ℝ}
    (hsm : StrictMonoOn p ({0}ᶜ)) (hcd : ContDiffOn ℝ 1 p ({0}ᶜ)) (a b : ℝ) :
    IntervalIntegrable p volume a b := by
  have hpc : ContinuousOn p ({0}ᶜ) := hcd.continuousOn
  have h_le : ∀ u v : ℝ, u ≤ v → IntervalIntegrable p volume u v := fun u v huv ↦ by
    have hL : min (u - 1) (-1) < 0 := (min_le_right _ _).trans_lt (by norm_num)
    have hR : 0 < max (v + 1) 1 := one_pos.trans_le (le_max_right _ _)
    let C := max |p (min (u - 1) (-1))| |p (max (v + 1) 1)|
    have h_ae : (({0}ᶜ ∩ Ioc u v : Set ℝ) : Set ℝ) =ᵐ[volume] Ioc u v :=
      MeasureTheory.ae_iff.mpr <| measure_mono_null (fun x hx ↦ by
        by_contra h0
        exact hx (by simp [h0])) (measure_singleton (0 : ℝ))
    have h_aem : AEStronglyMeasurable p (volume.restrict (Ioc u v)) := by
      rw [← Measure.restrict_congr_set h_ae]
      exact (hpc.mono Set.inter_subset_left).aestronglyMeasurable
        (isOpen_compl_singleton.measurableSet.inter measurableSet_Ioc)
    have hIoc : IntegrableOn p (Ioc u v) volume := by
      refine (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono' h_aem ?_
      rw [← Measure.restrict_congr_set h_ae]
      filter_upwards [ae_restrict_mem
        (isOpen_compl_singleton.measurableSet.inter measurableSet_Ioc)] with x ⟨hx0, hxu, hxv⟩
      have hx_mem : x ∈ ({0}ᶜ : Set ℝ) := hx0
      have h1 : p (min (u - 1) (-1)) ≤ p x :=
        (hsm hL.ne hx_mem ((min_le_left _ _).trans_lt (by linarith))).le
      have h2 : p x ≤ p (max (v + 1) 1) :=
        (hsm hx_mem hR.ne' ((lt_of_le_of_lt hxv (lt_add_one v)).trans_le (le_max_left _ _))).le
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [neg_le_abs (p (min (u - 1) (-1))),
          le_max_left |p (min (u - 1) (-1))| |p (max (v + 1) 1)|],
        by linarith [le_abs_self (p (max (v + 1) 1)),
          le_max_right |p (min (u - 1) (-1))| |p (max (v + 1) 1)|]⟩
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr hIoc
  rcases le_total a b with hab | hba
  · exact h_le a b hab
  · exact (h_le b a hba).symm

/-- Reconstructs `P(n) = ∫_0^n p(x) dx` from an ODE solution `p`, proving differentiability
off `0`. -/
theorem hasDerivAt_integral_odeSol {p : ℝ → ℝ} (hsm : StrictMonoOn p ({0}ᶜ))
    (hcd : ContDiffOn ℝ 1 p ({0}ᶜ)) {n : ℝ} (hn : n ≠ 0) :
    HasDerivAt (fun t ↦ ∫ x in (0 : ℝ)..t, p x) (p n) n :=
  intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_of_strictMonoOn_compl_zero hsm hcd 0 n)
    (hcd.continuousOn.stronglyMeasurableAtFilter isOpen_compl_singleton n hn)
    (hcd.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hn))

/-- `deriv (fun t ↦ ∫ x in 0..t, p x) n = p n` for `n ≠ 0`. -/
theorem deriv_integral_odeSol {p : ℝ → ℝ} (hsm : StrictMonoOn p ({0}ᶜ))
    (hcd : ContDiffOn ℝ 1 p ({0}ᶜ)) {n : ℝ} (hn : n ≠ 0) :
    deriv (fun t ↦ ∫ x in (0 : ℝ)..t, p x) n = p n :=
  (hasDerivAt_integral_odeSol hsm hcd hn).deriv

/-- `P(n) = ∫_0^n p(x) dx` is a valid `C²`-off-`0` price schedule. -/
theorem isPriceSchedule_integral_odeSol {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ}
    (hp : IsOligopolyODESol K γc γd f g p) :
    IsPriceSchedule (fun n ↦ ∫ x in (0 : ℝ)..n, p x) := by
  rcases isOligopolyODESol_iff.mp hp with ⟨hsm, hcd, _⟩
  refine isPriceSchedule_iff.mpr ⟨intervalIntegral.continuous_primitive
    (intervalIntegrable_of_strictMonoOn_compl_zero hsm hcd) 0, intervalIntegral.integral_same, ?_⟩
  refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_compl_singleton).mpr
    ⟨fun n hn ↦ (hasDerivAt_integral_odeSol hsm hcd hn).differentiableAt.differentiableWithinAt,
      by simp, hcd.congr fun n hn ↦ deriv_integral_odeSol hsm hcd hn⟩

private lemma strictConvexOn_of_price_strictMono_deriv {P : ℝ → ℝ}
    (hPs : IsPriceSchedule P) (hm : StrictMonoOn (deriv P) ({0}ᶜ)) :
    StrictConvexOn ℝ Set.univ P := by
  have hN : StrictConvexOn ℝ (Iic 0) P :=
    (hm.mono fun _ (hx : _ ∈ interior (Iic 0)) ↦ by
      rw [interior_Iic] at hx; exact hx.ne).strictConvexOn_of_deriv
      (convex_Iic 0) hPs.continuous.continuousOn
  have hP : StrictConvexOn ℝ (Ici 0) P :=
    (hm.mono fun _ (hx : _ ∈ interior (Ici 0)) ↦ by
      rw [interior_Ici] at hx; exact hx.ne').strictConvexOn_of_deriv
      (convex_Ici 0) hPs.continuous.continuousOn
  have hslope {t s : ℝ} (ht : t < 0) (hs : 0 < s) :
      (P 0 - P t) / (0 - t) < (P s - P 0) / (s - 0) := by
    obtain ⟨c₁, hc₁, h₁⟩ := exists_deriv_eq_slope P ht hPs.continuous.continuousOn fun x hx ↦
      (hPs.differentiableAt hx.2.ne).differentiableWithinAt
    obtain ⟨c₂, hc₂, h₂⟩ := exists_deriv_eq_slope P hs hPs.continuous.continuousOn fun x hx ↦
      (hPs.differentiableAt hx.1.ne').differentiableWithinAt
    exact h₁ ▸ h₂ ▸ hm hc₁.2.ne hc₂.1.ne' (hc₁.2.trans hc₂.1)
  refine strictConvexOn_of_slope_strict_mono_adjacent convex_univ fun {x y z} _ _ hxy hyz ↦ ?_
  by_cases hz0 : z ≤ 0
  · exact hN.slope_strict_mono_adjacent (mem_Iic.mpr (by linarith)) hz0 hxy hyz
  by_cases hx0 : 0 ≤ x
  · exact hP.slope_strict_mono_adjacent hx0 (mem_Ici.mpr (by linarith)) hxy hyz
  push Not at hz0 hx0; rcases lt_trichotomy y 0 with hy | rfl | hy
  · have h2 := hslope hy hz0; rw [sub_zero, div_lt_div_iff₀ (by linarith) hz0] at h2
    exact (hN.slope_strict_mono_adjacent (mem_Iic.mpr hx0.le) le_rfl hxy hy).trans
      (by rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith)
  · exact hslope hx0 hz0
  · have h1 := hslope hx0 hy; rw [sub_zero, div_lt_div_iff₀ (by linarith) hy] at h1
    exact (show (P y - P x) / (y - x) < (P y - P 0) / (y - 0) by
      rw [sub_zero, div_lt_div_iff₀ (by linarith) hy]; nlinarith).trans
      (hP.slope_strict_mono_adjacent le_rfl (mem_Ici.mpr hz0.le) hy hyz)

/-- `P(n) = ∫_0^n p(x) dx` is admissible for `K ≥ 2` dealers. -/
theorem isAdmissible_integral_odeSol {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hp : IsOligopolyODESol K γc γd f g p) :
    IsAdmissible K γc (fun n ↦ ∫ x in (0 : ℝ)..n, p x) := by
  rcases isOligopolyODESol_iff.mp hp with ⟨hsm, hcd, _⟩
  have hPs := isPriceSchedule_integral_odeSol hp
  refine (isAdmissible_two_le_iff hK hγc).mpr
    ⟨hPs, strictConvexOn_of_price_strictMono_deriv hPs ?_⟩
  intro x hx y hy hxy
  rw [deriv_integral_odeSol hsm hcd hx, deriv_integral_odeSol hsm hcd hy]
  exact hsm hx hy hxy

/-- Two price schedules whose derivatives agree on `{0}ᶜ` are identical on `ℝ`. -/
theorem eq_of_isPriceSchedule_eqOn_deriv {P₁ P₂ : ℝ → ℝ}
    (hP₁ : IsPriceSchedule P₁) (hP₂ : IsPriceSchedule P₂)
    (heq : Set.EqOn (deriv P₁) (deriv P₂) ({0}ᶜ)) : P₁ = P₂ := by
  funext n
  let D : ℝ → ℝ := fun x ↦ P₁ x - P₂ x
  have hDc : Continuous D := hP₁.continuous.sub hP₂.continuous
  have hD0 : D 0 = 0 := by simp [D, hP₁.map_zero, hP₂.map_zero]
  have hDd : ∀ x ≠ 0, HasDerivAt D 0 x := fun x hx ↦ by
    have h1 := (hP₁.differentiableAt hx).hasDerivAt.sub (hP₂.differentiableAt hx).hasDerivAt
    rwa [heq hx, sub_self] at h1
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope D hn hDc.continuousOn fun x hx ↦
      (hDd x hx.2.ne).differentiableAt.differentiableWithinAt
    have h0 := (hDd c hc.2.ne).deriv
    rw [h0, hD0, zero_sub] at hce
    have := (eq_div_iff (sub_ne_zero.mpr hn.ne.symm)).mp hce
    linarith
  · exact hP₁.map_zero.trans hP₂.map_zero.symm
  · obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope D hn hDc.continuousOn fun x hx ↦
      (hDd x hx.1.ne').differentiableAt.differentiableWithinAt
    have h0 := (hDd c hc.1.ne').deriv
    rw [h0, hD0, sub_zero] at hce
    have := (eq_div_iff (sub_ne_zero.mpr hn.ne')).mp hce
    linarith

private lemma odeSol_integral_limits_and_marginalInv {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hp : IsOligopolyODESol K γc γd f g p) :
    let Pstar := fun n : ℝ ↦ ∫ x in (0 : ℝ)..n, p x
    limUnder (𝓝[<] 0) (deriv Pstar) = limUnder (𝓝[<] 0) p ∧
      limUnder (𝓝[>] 0) (deriv Pstar) = limUnder (𝓝[>] 0) p ∧
      leftSlopeLim Pstar = sInf ((fun t : ℝ ↦ (p t : EReal)) '' Set.Iio 0) ∧
      rightSlopeLim Pstar = sSup ((fun t : ℝ ↦ (p t : EReal)) '' Set.Ioi 0) ∧
      (∀ n ≠ 0, (marginalInv Pstar ((p n : ℝ) : EReal)).toReal = n) := by
  rcases isOligopolyODESol_iff.mp hp with ⟨hsm, hcd, _⟩
  let Pstar : ℝ → ℝ := fun n ↦ ∫ x in (0 : ℝ)..n, p x
  have hAdm := isAdmissible_integral_odeSol hK hγc hp
  have hLimL : limUnder (𝓝[<] 0) (deriv Pstar) = limUnder (𝓝[<] 0) p :=
    limUnder_congr' (eventually_nhdsWithin_of_forall fun x hx ↦
      deriv_integral_odeSol hsm hcd (mem_Iio.mp hx).ne)
  have hLimR : limUnder (𝓝[>] 0) (deriv Pstar) = limUnder (𝓝[>] 0) p :=
    limUnder_congr' (eventually_nhdsWithin_of_forall fun x hx ↦
      deriv_integral_odeSol hsm hcd (mem_Ioi.mp hx).ne')
  have hL : leftSlopeLim Pstar = sInf ((fun t : ℝ ↦ (p t : EReal)) '' Set.Iio 0) := by
    rw [leftSlopeLim_def]; congr 1; ext y; constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, by dsimp only [Pstar]; rw [deriv_integral_odeSol hsm hcd ht.ne]⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, by dsimp only [Pstar]; rw [deriv_integral_odeSol hsm hcd ht.ne]⟩
  have hR : rightSlopeLim Pstar = sSup ((fun t : ℝ ↦ (p t : EReal)) '' Set.Ioi 0) := by
    rw [rightSlopeLim_def]; congr 1; ext y; constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, by dsimp only [Pstar]; rw [deriv_integral_odeSol hsm hcd ht.ne']⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, by dsimp only [Pstar]; rw [deriv_integral_odeSol hsm hcd ht.ne']⟩
  refine ⟨hLimL, hLimR, hL, hR, fun n hn ↦ ?_⟩
  rw [← deriv_integral_odeSol hsm hcd hn, marginalInv_deriv hK hγc hAdm hn, EReal.toReal_coe]

/-- Transfers `AssFOli` between `p` and `deriv (fun n ↦ ∫ x in 0..n, p x)`. -/
theorem assFOli_integral_iff {γc γd : ℝ} {f g p : ℝ → ℝ}
    (hsm : StrictMonoOn p ({0}ᶜ)) (hcd : ContDiffOn ℝ 1 p ({0}ᶜ)) :
    AssFOli γc γd f g (deriv fun n ↦ ∫ x in (0 : ℝ)..n, p x) ↔ AssFOli γc γd f g p := by
  have hLimL : limUnder (𝓝[<] 0) (deriv fun n ↦ ∫ x in (0 : ℝ)..n, p x) =
      limUnder (𝓝[<] 0) p :=
    limUnder_congr' (eventually_nhdsWithin_of_forall fun x hx ↦
      deriv_integral_odeSol hsm hcd (mem_Iio.mp hx).ne)
  have hLimR : limUnder (𝓝[>] 0) (deriv fun n ↦ ∫ x in (0 : ℝ)..n, p x) =
      limUnder (𝓝[>] 0) p :=
    limUnder_congr' (eventually_nhdsWithin_of_forall fun x hx ↦
      deriv_integral_odeSol hsm hcd (mem_Ioi.mp hx).ne')
  rw [assFOli_def, assFOli_def, hLimL, hLimR]

end ScheduleReconstruction

section GlobalOptimality

private lemma barrier_eff_props {f : ℝ → ℝ} (hf_cd : ContDiff ℝ 1 f) (hf_pos : ∀ y, 0 < f y)
    (hf_int : Integrable f volume) :
    (∀ x, 0 < effCDF f x) ∧ (∀ x, 0 < effSurvival f x) ∧
      (∀ x, effCDF f x + effSurvival f x = ∫ y, f y) ∧
      (∀ y, HasDerivAt (effCDF f) (f y) y) ∧ (∀ y, HasDerivAt (effSurvival f) (-f y) y) ∧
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
  have hFd (y : ℝ) : HasDerivAt (effCDF f) (f y) y := by
    have heq : effCDF f = fun t ↦ effCDF f 0 + ∫ x in (0 : ℝ)..t, f x := funext fun t ↦ by
      rw [effCDF_def, effCDF_def]
      rcases le_total 0 t with ht | ht
      · rw [← Iic_union_Ioc_eq_Iic ht, setIntegral_union (Iic_disjoint_Ioc le_rfl)
          measurableSet_Ioc hf_int.integrableOn hf_int.integrableOn,
          intervalIntegral.integral_of_le ht]
      · have h0 := setIntegral_union (Iic_disjoint_Ioc (a := t) (b := t) (c := 0) le_rfl)
          measurableSet_Ioc hf_int.integrableOn hf_int.integrableOn
        rw [Iic_union_Ioc_eq_Iic ht] at h0
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht]; linarith
    exact heq ▸ (intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 y)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 y)) hf_cont.continuousAt).const_add _
  have hFbd (y : ℝ) : HasDerivAt (effSurvival f) (-f y) y :=
    (show effSurvival f = fun t ↦ (∫ x, f x) - effCDF f t from
      funext fun t ↦ eq_sub_of_add_eq' (hsum t)) ▸ (hFd y).const_sub _
  have hcd_mk {h h' : ℝ → ℝ} (hd : ∀ x, HasDerivAt h (h' x) x) (hc : Continuous h') :
      ContDiff ℝ 1 h := contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hd x).differentiableAt,
    (funext fun x ↦ (hd x).deriv).symm ▸ hc⟩
  exact ⟨fun x ↦ effCDF_def f x ▸ hpos_set (sub_one_lt x) Ioc_subset_Iic_self,
    fun x ↦ effSurvival_def f x ▸ hpos_set (lt_add_one x) Ioc_subset_Ioi_self,
    hsum, hFd, hFbd, hcd_mk hFd hf_cont, hcd_mk hFbd hf_cont.neg⟩

private lemma le_of_hasDerivAt_nonneg {φ φ' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn φ (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt φ (φ' x) x)
    (hnn : ∀ x ∈ Ioo a b, 0 ≤ φ' x) : φ a ≤ φ b := by
  rcases eq_or_lt_of_le hab with rfl | hlt; · exact le_rfl
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hlt hc hd
  have hdiff : φ b - φ a = φ' ξ * (b - a) := (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hξ_eq.symm
  linarith [mul_nonneg (hnn ξ hξ) (sub_nonneg.mpr hab)]

/-- Any `ODEBarrierHypotheses` tuple implies `AssG g`. -/
theorem assG_of_barrier {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) : AssG g := by
  rcases odeBarrierHypotheses_iff.mp hB with ⟨_, _, _, hδ, hCg, _, _, hg_cd, _, _, _, hg_bnd, _⟩
  have hg_diff := hg_cd.differentiable one_ne_zero
  let C : ℝ := 1 + Cg + |g 0|
  have hC : 0 < C := by positivity
  refine assG_iff.mpr ⟨hg_cd, C, hC, fun y ↦ ?_⟩
  have hdb (c : ℝ) : |deriv g c| ≤ 1 + Cg := abs_le.mpr
    ⟨by linarith [(hg_bnd c).2], by linarith [(hg_bnd c).1]⟩
  have hslope {a b : ℝ} (hab : a < b) : |g b - g a| ≤ (1 + Cg) * (b - a) := by
    obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope g hab hg_cd.continuous.continuousOn
      hg_diff.differentiableOn
    rw [(div_eq_iff (sub_ne_zero.mpr hab.ne')).mp hc.symm, abs_mul, abs_of_pos (sub_pos.mpr hab)]
    exact mul_le_mul_of_nonneg_right (hdb c) (sub_pos.mpr hab).le
  have hlip : |g y - g 0| ≤ (1 + Cg) * |y| := by
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [← abs_neg (g y - g 0), neg_sub]
      simpa [abs_of_neg hy] using hslope hy
    · simp
    · simpa [abs_of_pos hy] using hslope hy
  have htri : |g y| ≤ |g y - g 0| + |g 0| := by
    simpa only [sub_add_cancel] using abs_add_le (g y - g 0) (g 0)
  dsimp only [C]; nlinarith [abs_nonneg y, abs_nonneg (g 0), mul_nonneg hCg.le (abs_nonneg y)]

/-- `ODEBarrierHypotheses` together with normalization `∫ f = 1` and second moment `y^2 f ∈ L¹`
implies `AssMon f g`. -/
theorem assMon_of_barrier {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hf_one : ∫ y, f y = 1)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) : AssMon f g := by
  rcases odeBarrierHypotheses_iff.mp hB with
    ⟨_, _, _, hδ, _, _, hf_cd, hg_cd, hf_pos, hf_int, _, hg_bnd, _, hfM_bnd, hfP_bnd⟩
  obtain ⟨hF_pos, hFb_pos, _, hFd, hFbd, hF_cd, hFb_cd⟩ := barrier_eff_props hf_cd hf_pos hf_int
  have hfd := hf_cd.differentiable one_ne_zero; have hgd := hg_cd.differentiable one_ne_zero
  have hw_s := odeUpperMinus_props hB; have hv_s := odeLowerMinus_props hB
  have hvP_s := odeUpperPlus_props hB
  let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
  let yMinus := sInf {u : ℝ | effCDF f u / f u + u - g u = 0}
  let yPlus := sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0}
  have hz0_eq : z0 - g z0 = 0 := by
    have hA := hw_s.2.2.2.1 0; rw [hw_s.2.1, odeNumA_apply] at hA
    simp only [mul_zero, zero_sub, add_zero] at hA; linarith
  have hyM_lt : yMinus < z0 := by
    have h := (hv_s.2.2.1 0 le_rfl).2.1; rw [hv_s.1, mul_zero, add_zero] at h; exact h
  have hyM_eq : effCDF f yMinus / f yMinus + yMinus - g yMinus = 0 := by
    have hB0 := (hv_s.2.2.1 0 le_rfl).2.2
    rw [hv_s.1, odeDenMinus_def, odeNumA_apply] at hB0
    simp only [mul_zero, add_zero, zero_sub] at hB0; linarith
  have hz0_lt : z0 < yPlus := by
    have h := (hvP_s.2.2.1 0 le_rfl).2.1; rw [hvP_s.1, mul_zero, add_zero] at h; exact h
  have hyP_eq : -(effSurvival f yPlus / f yPlus) + yPlus - g yPlus = 0 := by
    have hB0 := (hvP_s.2.2.1 0 le_rfl).2.2
    rw [hvP_s.1, odeDenPlus_def, odeNumA_apply] at hB0
    simp only [mul_zero, add_zero, zero_sub] at hB0; linarith
  let φM : ℝ → ℝ := fun u ↦ effCDF f u / f u + u - g u
  let φP : ℝ → ℝ := fun u ↦ -(effSurvival f u / f u) + u - g u
  have hφM_cd : ContDiff ℝ 1 φM :=
    ((hF_cd.div hf_cd fun u ↦ (hf_pos u).ne').add contDiff_id).sub hg_cd
  have hφP_cd : ContDiff ℝ 1 φP :=
    (((hFb_cd.div hf_cd fun u ↦ (hf_pos u).ne').neg).add contDiff_id).sub hg_cd
  have hφM_d (y : ℝ) : HasDerivAt φM (1 + deriv (fun u ↦ effCDF f u / f u) y - deriv g y) y := by
    have hq := ((hFd y).fun_div (hfd y).hasDerivAt (hf_pos y).ne').differentiableAt.hasDerivAt
    exact ((hq.fun_add (hasDerivAt_id y)).fun_sub (hgd y).hasDerivAt).congr_deriv (by ring)
  have hφP_d (y : ℝ) :
      HasDerivAt φP (1 - deriv (fun u ↦ effSurvival f u / f u) y - deriv g y) y := by
    have hq := ((hFbd y).fun_div (hfd y).hasDerivAt (hf_pos y).ne').differentiableAt.hasDerivAt
    have h1 := (hq.fun_neg.fun_add (hasDerivAt_id y)).fun_sub (hgd y).hasDerivAt
    exact h1.congr_deriv (by ring)
  have hφ0_d (y : ℝ) : HasDerivAt (fun u ↦ u - g u) (1 - deriv g y) y :=
    (hasDerivAt_id y).fun_sub (hgd y).hasDerivAt
  have hφM_ge : ∀ y ≥ yMinus, 0 ≤ φM y := fun y hy ↦ by
    rcases le_or_gt y z0 with hyz | hzy
    · have h := le_of_hasDerivAt_nonneg hy hφM_cd.continuous.continuousOn (fun u _ ↦ hφM_d u)
        fun u hu ↦ hδ.le.trans (hfM_bnd u (hu.2.le.trans hyz)).1
      change φM yMinus ≤ φM y at h; linarith
    · have h := le_of_hasDerivAt_nonneg hzy.le (continuous_id.sub hg_cd.continuous).continuousOn
        (fun u _ ↦ hφ0_d u) fun u _ ↦ hδ.le.trans (hg_bnd u).1
      have hdiv : 0 < effCDF f y / f y := div_pos (hF_pos y) (hf_pos y)
      change z0 - g z0 ≤ y - g y at h; dsimp only [φM]; linarith
  have hφP_le : ∀ y ≤ yPlus, φP y ≤ 0 := fun y hy ↦ by
    rcases le_or_gt z0 y with hzy | hyz
    · have h := le_of_hasDerivAt_nonneg hy hφP_cd.continuous.continuousOn (fun u _ ↦ hφP_d u)
        fun u hu ↦ hδ.le.trans (hfP_bnd u (hzy.trans hu.1.le)).1
      change φP y ≤ φP yPlus at h; linarith
    · have h := le_of_hasDerivAt_nonneg hyz.le (continuous_id.sub hg_cd.continuous).continuousOn
        (fun u _ ↦ hφ0_d u) fun u _ ↦ hδ.le.trans (hg_bnd u).1
      have hdiv : 0 < effSurvival f y / f y := div_pos (hFb_pos y) (hf_pos y)
      change y - g y ≤ z0 - g z0 at h; dsimp only [φP]; linarith
  have hbot : Tendsto φM atBot atBot := tendsto_atBot.mpr fun B ↦
    (eventually_le_atBot (min yMinus ((B + δ * yMinus) / δ))).mono fun y hy ↦ by
      have hd (u : ℝ) : HasDerivAt (fun t ↦ φM t - δ * t)
          (1 + deriv (fun s ↦ effCDF f s / f s) u - deriv g u - δ) u :=
        (hφM_d u).fun_sub (by simpa using (hasDerivAt_id' u).const_mul δ)
      have hle := le_of_hasDerivAt_nonneg (φ := fun t ↦ φM t - δ * t)
        (hy.trans (min_le_left _ _))
        (hφM_cd.continuous.sub (continuous_const.mul continuous_id)).continuousOn
        (fun u _ ↦ hd u) fun u hu ↦ sub_nonneg.mpr (hfM_bnd u (hu.2.le.trans hyM_lt.le)).1
      have hB := (le_div_iff₀ hδ).mp (hy.trans (min_le_right _ _))
      linarith
  have htop : Tendsto φP atTop atTop := tendsto_atTop.mpr fun B ↦
    (eventually_ge_atTop (max yPlus ((B + δ * yPlus) / δ))).mono fun y hy ↦ by
      have hd (u : ℝ) : HasDerivAt (fun t ↦ φP t - δ * t)
          (1 - deriv (fun s ↦ effSurvival f s / f s) u - deriv g u - δ) u :=
        (hφP_d u).fun_sub (by simpa using (hasDerivAt_id' u).const_mul δ)
      have hle := le_of_hasDerivAt_nonneg (φ := fun t ↦ φP t - δ * t)
        (le_trans (le_max_left _ _) hy)
        (hφP_cd.continuous.sub (continuous_const.mul continuous_id)).continuousOn
        (fun u _ ↦ hd u) fun u hu ↦ sub_nonneg.mpr (hfP_bnd u (hz0_lt.le.trans hu.1.le)).1
      have hB := (div_le_iff₀ hδ).mp (le_trans (le_max_right _ _) hy)
      linarith
  rw [assMon_def, assMonLiteral_def]
  exact ⟨⟨hf_pos, hf_cd.continuous, hf_int, hf_one, hf2_int,
    ⟨hφM_cd.contDiffOn, fun y hy ↦ (hφM_d y).deriv ▸
      hδ.trans_le (hfM_bnd y (hy.le.trans hyM_lt.le)).1, hφM_ge⟩,
    ⟨hφP_cd.contDiffOn, fun y hy ↦ (hφP_d y).deriv ▸
      hδ.trans_le (hfP_bnd y (hz0_lt.le.trans hy.le)).1, hφP_le⟩⟩,
    ⟨yMinus, hyM_eq⟩, ⟨yPlus, hyP_eq⟩, hbot, htop⟩

private lemma payoffEReal_pos_mul_le_of_le {c : ℝ} (hc : 0 < c) {φ₁ φ₂ : ℝ → ℝ}
    (hle : payoffEReal φ₁ ≤ payoffEReal φ₂) :
    payoffEReal (fun y ↦ c * φ₁ y) ≤ payoffEReal (fun y ↦ c * φ₂ y) := by
  classical
  have hmax (h : ℝ → ℝ) : (fun y ↦ max (c * h y) 0) = fun y ↦ c * max (h y) 0 := funext fun y ↦ by
    rcases le_total 0 (h y) with hy | hy
    · rw [max_eq_left hy, max_eq_left (mul_nonneg hc.le hy)]
    · rw [max_eq_right hy, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc.le hy), mul_zero]
  have hint_iff (h : ℝ → ℝ) : Integrable (fun y ↦ c * h y) volume ↔ Integrable h volume :=
    ⟨fun hi ↦ (hi.const_mul c⁻¹).congr (ae_of_all _ fun y ↦ by field_simp [hc.ne']),
      fun hi ↦ hi.const_mul c⟩
  have hpos_iff (h : ℝ → ℝ) :
      Integrable (fun y ↦ max (c * h y) 0) volume ↔ Integrable (fun y ↦ max (h y) 0) volume := by
    rw [hmax]; exact hint_iff (fun y ↦ max (h y) 0)
  by_cases hi1 : Integrable φ₁ volume <;> by_cases hi2 : Integrable φ₂ volume
  · rw [payoffEReal_of_integrable ((hint_iff φ₁).mpr hi1),
      payoffEReal_of_integrable ((hint_iff φ₂).mpr hi2), MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, EReal.coe_le_coe_iff]
    rw [payoffEReal_of_integrable hi1, payoffEReal_of_integrable hi2, EReal.coe_le_coe_iff] at hle
    exact mul_le_mul_of_nonneg_left hle hc.le
  · by_cases hp2 : Integrable (fun y ↦ max (φ₂ y) 0) volume
    · rw [payoffEReal_of_integrable hi1, payoffEReal_of_not_integrable_of_posPart hi2 hp2] at hle
      exact absurd hle (not_le_of_gt (EReal.bot_lt_coe _))
    · have htop : payoffEReal (fun y ↦ c * φ₂ y) = ⊤ := by
        rw [payoffEReal_def]
        split_ifs with h1 h2
        · exact absurd ((hint_iff φ₂).mp h1) hi2
        · exact absurd ((hpos_iff φ₂).mp h2) hp2
        · rfl
      rw [htop]; exact le_top
  · by_cases hp1 : Integrable (fun y ↦ max (φ₁ y) 0) volume
    · rw [payoffEReal_of_not_integrable_of_posPart ((hint_iff φ₁).not.mpr hi1)
        ((hpos_iff φ₁).mpr hp1)]
      exact bot_le
    · have htop1 : payoffEReal φ₁ = ⊤ := by
        rw [payoffEReal_def]
        split_ifs
        rfl
      rw [htop1, payoffEReal_of_integrable hi2] at hle
      exact absurd hle (not_le_of_gt (EReal.coe_lt_top _))
  · by_cases hp1 : Integrable (fun y ↦ max (φ₁ y) 0) volume
    · rw [payoffEReal_of_not_integrable_of_posPart ((hint_iff φ₁).not.mpr hi1)
        ((hpos_iff φ₁).mpr hp1)]
      exact bot_le
    · have htop1 : payoffEReal φ₁ = ⊤ := by
        rw [payoffEReal_def]
        split_ifs
        rfl
      rw [htop1] at hle
      have hp2 : ¬ Integrable (fun y ↦ max (φ₂ y) 0) volume := fun hp2 ↦ by
        rw [payoffEReal_of_not_integrable_of_posPart hi2 hp2] at hle
        exact absurd hle (not_le_of_gt bot_lt_top)
      have htop2 : payoffEReal (fun y ↦ c * φ₂ y) = ⊤ := by
        rw [payoffEReal_def]
        split_ifs with h1 h2
        · exact absurd ((hint_iff φ₂).mp h1) hi2
        · exact absurd ((hpos_iff φ₂).mp h2) hp2
        · rfl
      rw [htop2]; exact le_top

/-- Positive density scaling preserves `dealerPayoffOli` ordering. -/
theorem dealerPayoffOli_smul_pos_le {K : ℕ} {γc γd : ℝ} {f g Pstar P1 P2 : ℝ → ℝ}
    {c : ℝ} (hc : 0 < c)
    (hle : dealerPayoffOli K γc γd (fun y ↦ c * f y) g Pstar P1 ≤
      dealerPayoffOli K γc γd (fun y ↦ c * f y) g Pstar P2) :
    dealerPayoffOli K γc γd f g Pstar P1 ≤ dealerPayoffOli K γc γd f g Pstar P2 := by
  have hrew (Q : ℝ → ℝ) : (fun y ↦ if hK : 0 < K then
      let n1 := optTradeHet K γc (fun k : Fin K ↦ if k.1 = 0 then Q else Pstar) y ⟨0, hK⟩
      (Q n1 - g y * n1 - (γd / 2) * n1 ^ 2) * f y else 0) =
      fun y ↦ c⁻¹ * (if hK : 0 < K then
        let n1 := optTradeHet K γc (fun k : Fin K ↦ if k.1 = 0 then Q else Pstar) y ⟨0, hK⟩
        (Q n1 - g y * n1 - (γd / 2) * n1 ^ 2) * (c * f y) else 0) := funext fun y ↦ by
    split_ifs with hK
    · field_simp [hc.ne']
    · ring
  rw [dealerPayoffOli_def, dealerPayoffOli_def, hrew P1, hrew P2]
  exact payoffEReal_pos_mul_le_of_le (inv_pos.mpr hc) (by simpa [dealerPayoffOli_def] using hle)

/-- Normalizing a positive integrable density `f` by `(∫ f)⁻¹` preserves `ODEBarrierHypotheses`,
`IsOligopolyODESol`, and `AssFOli`. -/
theorem scale_barrier_props {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) :
    let c := ∫ t, f t
    let f₁ := fun y ↦ c⁻¹ * f y
    0 < c ∧ (∫ y, f₁ y = 1) ∧ Integrable (fun y ↦ y ^ 2 * f₁ y) volume ∧
      (∀ u, effCDF f₁ u = c⁻¹ * effCDF f u) ∧ (∀ u, effSurvival f₁ u = c⁻¹ * effSurvival f u) ∧
      (∀ u, effCDF f₁ u / f₁ u = effCDF f u / f u) ∧
      (∀ u, effSurvival f₁ u / f₁ u = effSurvival f u / f u) ∧
      ODEBarrierHypotheses K γc γd f₁ g δ Cg Cf ∧
      (IsOligopolyODESol K γc γd f g p → IsOligopolyODESol K γc γd f₁ g p) ∧
      (AssFOli γc γd f g p → AssFOli γc γd f₁ g p) := by
  intro c f₁
  rcases odeBarrierHypotheses_iff.mp hB with
    ⟨hK, hγc, hγd, hδ, hCg, hCf, hf_cd, hg_cd, hf_pos, hf_int, hCg_le, hg_bnd, hg_lt,
      hfM_bnd, hfP_bnd⟩
  obtain ⟨hFp, hFbp, hsum, _⟩ := barrier_eff_props hf_cd hf_pos hf_int
  have hc : 0 < c := by linarith [hFp 0, hFbp 0, hsum 0]
  have hf1_pos : ∀ y, 0 < f₁ y := fun y ↦ mul_pos (inv_pos.mpr hc) (hf_pos y)
  have hf1_int : Integrable f₁ volume := hf_int.const_mul c⁻¹
  have hf1_one : ∫ y, f₁ y = 1 := by
    rw [show (∫ y, f₁ y) = c⁻¹ * ∫ y, f y from MeasureTheory.integral_const_mul c⁻¹ f,
      inv_mul_cancel₀ hc.ne']
  have hf1_sq : Integrable (fun y ↦ y ^ 2 * f₁ y) volume :=
    (hf2_int.const_mul c⁻¹).congr (ae_of_all _ fun y ↦ by dsimp [f₁]; ring)
  have hF1 (u : ℝ) : effCDF f₁ u = c⁻¹ * effCDF f u := by
    rw [effCDF_def, effCDF_def, MeasureTheory.integral_const_mul]
  have hFb1 (u : ℝ) : effSurvival f₁ u = c⁻¹ * effSurvival f u := by
    rw [effSurvival_def, effSurvival_def, MeasureTheory.integral_const_mul]
  have hqF (u : ℝ) : effCDF f₁ u / f₁ u = effCDF f u / f u := by
    rw [hF1]; dsimp [f₁]; field_simp [hc.ne', (hf_pos u).ne']
  have hqFb (u : ℝ) : effSurvival f₁ u / f₁ u = effSurvival f u / f u := by
    rw [hFb1]; dsimp [f₁]; field_simp [hc.ne', (hf_pos u).ne']
  have hqF_eq : (fun u ↦ effCDF f₁ u / f₁ u) = fun u ↦ effCDF f u / f u := funext hqF
  have hqFb_eq : (fun u ↦ effSurvival f₁ u / f₁ u) = fun u ↦ effSurvival f u / f u := funext hqFb
  have hqFb_neg : (fun u ↦ -(effSurvival f₁ u / f₁ u)) = fun u ↦ -(effSurvival f u / f u) :=
    funext fun u ↦ by rw [hqFb u]
  refine ⟨hc, hf1_one, hf1_sq, hF1, hFb1, hqF, hqFb, ?_, fun hp ↦ ?_, fun hFOli ↦ ?_⟩
  · refine odeBarrierHypotheses_iff.mpr ⟨hK, hγc, hγd, hδ, hCg, hCf, contDiff_const.mul hf_cd,
      hg_cd, hf1_pos, hf1_int, hCg_le, hg_bnd, hg_lt, ?_, ?_⟩
    · simp only [hqF_eq]; exact hfM_bnd
    · simp only [hqFb_eq]; exact hfP_bnd
  · rcases isOligopolyODESol_iff.mp hp with ⟨hsm, hcd, hM, hP⟩
    refine isOligopolyODESol_iff.mpr ⟨hsm, hcd, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
    · simpa only [odeDenMinus_def, hqF] using hM n hn
    · simpa only [odeDenPlus_def, hqFb] using hP n hn
  · simpa only [assFOli_def, hqF_eq, hqFb_neg] using hFOli

private lemma deriv_P_bounds_of_adm {K : ℕ} {γc : ℝ} {P : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hP : IsAdmissible K γc P) :
    (∀ x b : ℝ, 0 < x → x ≤ b → limUnder (𝓝[>] 0) (deriv P) ≤ deriv P x ∧ deriv P x ≤ deriv P b) ∧
      (∀ a x : ℝ, a ≤ x → x < 0 →
        deriv P a ≤ deriv P x ∧ deriv P x ≤ limUnder (𝓝[<] 0) (deriv P)) := by
  have h1 := isAdmissible_one_of_isAdmissible hK hγc hP
  have hd := deriv_strictMonoOn_of_isAdmissible hK hγc hP
  have hdr := tendsto_deriv_right_zero_of_isAdmissible_one h1
  have hdl := tendsto_deriv_left_zero_of_isAdmissible_one h1
  refine ⟨fun x b hx hxb ↦ ⟨?_, hd.monotoneOn hx.ne' (hx.trans_le hxb).ne' hxb⟩,
    fun a x hax hx ↦ ⟨hd.monotoneOn (hax.trans_lt hx).ne hx.ne hax, ?_⟩⟩
  · exact le_of_tendsto hdr (eventually_of_mem (Ioo_mem_nhdsGT hx) fun t ht ↦
      (hd ht.1.ne' hx.ne' ht.2).le)
  · exact ge_of_tendsto hdl (eventually_of_mem (Ioo_mem_nhdsLT hx) fun t ht ↦
      (hd hx.ne ht.2.ne ht.1).le)

private lemma intervalIntegral_deriv_sub_linear_eq {K : ℕ} {γc γd : ℝ} (hK : 2 ≤ K) (hγc : 0 < γc)
    {P : ℝ → ℝ} (hP : IsAdmissible K γc P) {n : ℝ} (hn : n ≠ 0) :
    IntervalIntegrable (fun x ↦ deriv P x - γd * x) volume 0 n ∧
      ∫ x in (0 : ℝ)..n, (deriv P x - γd * x) = P n - (γd / 2) * n ^ 2 := by
  have hPs := hP.isPriceSchedule
  have hFc : Continuous (fun x ↦ P x - (γd / 2) * x ^ 2) :=
    hPs.continuous.sub (continuous_const.mul (continuous_pow 2))
  have hFd : ∀ x ≠ 0, HasDerivAt (fun t ↦ P t - (γd / 2) * t ^ 2) (deriv P x - γd * x) x :=
    fun x hx ↦ (hPs.differentiableAt hx).hasDerivAt.sub
      (by convert (hasDerivAt_pow 2 x).const_mul (γd / 2) using 1; simp; ring)
  have hwm : Measurable (fun x ↦ deriv P x - γd * x) :=
    (measurable_deriv P).sub (measurable_const.mul measurable_id)
  have hbnds := deriv_P_bounds_of_adm hK hγc hP
  rcases lt_or_gt_of_ne hn with h | h
  · have hIoc : IntegrableOn (fun x ↦ deriv P x - γd * x) (Ioc n 0) := by
      rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := |deriv P n| +
        |limUnder (𝓝[<] 0) (deriv P)| + |γd| * |n|)).mono' hwm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      obtain ⟨h1, h2⟩ := hbnds.2 n x hx.1.le hx.2
      have ha1 : |deriv P x| ≤ |deriv P n| + |limUnder (𝓝[<] 0) (deriv P)| := abs_le.mpr
        ⟨by linarith [neg_le_abs (deriv P n), abs_nonneg (limUnder (𝓝[<] 0) (deriv P))],
         by linarith [le_abs_self (limUnder (𝓝[<] 0) (deriv P)), abs_nonneg (deriv P n)]⟩
      have ha2 : |γd * x| ≤ |γd| * |n| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by
          rw [abs_of_neg hx.2, abs_of_neg h]; linarith [hx.1]) (abs_nonneg _)
      exact (Real.norm_eq_abs _).trans_le ((abs_sub _ _).trans (add_le_add ha1 ha2))
    have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le h.le).mpr hIoc
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.le hFc.continuousOn
      (fun _ hx ↦ hFd _ hx.2.ne) hint
    simp only [hPs.map_zero, zero_pow two_ne_zero, mul_zero, sub_zero, zero_sub] at hftc
    exact ⟨hint.symm, by rw [intervalIntegral.integral_symm, hftc]; ring⟩
  · have hIoc : IntegrableOn (fun x ↦ deriv P x - γd * x) (Ioc 0 n) := by
      refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := |limUnder (𝓝[>] 0) (deriv P)| +
        |deriv P n| + |γd| * |n|)).mono' hwm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      obtain ⟨h1, h2⟩ := hbnds.1 x n hx.1 hx.2
      have ha1 : |deriv P x| ≤ |limUnder (𝓝[>] 0) (deriv P)| + |deriv P n| := abs_le.mpr
        ⟨by linarith [neg_le_abs (limUnder (𝓝[>] 0) (deriv P)), abs_nonneg (deriv P n)],
         by linarith [le_abs_self (deriv P n), abs_nonneg (limUnder (𝓝[>] 0) (deriv P))]⟩
      have ha2 : |γd * x| ≤ |γd| * |n| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by
          rw [abs_of_pos hx.1, abs_of_pos h]; exact hx.2) (abs_nonneg _)
      exact (Real.norm_eq_abs _).trans_le ((abs_sub _ _).trans (add_le_add ha1 ha2))
    have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le h.le).mpr hIoc
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.le hFc.continuousOn
      (fun _ hx ↦ hFd _ hx.1.ne') hint
    simp only [hPs.map_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at hftc; exact ⟨hint, hftc⟩

private lemma integrable_fubini_oli_half_eq {K : ℕ} {γc γd : ℝ} {f g Pstar P1 : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hG : AssG g) (hf_pos : ∀ y, 0 < f y) (hf_cont : Continuous f)
    (hf_int : Integrable f volume) (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume)
    (hcomp : AreCompatible K γc (fun k : Fin K ↦ if k.1 = 0 then P1 else Pstar))
    (s c₀ : ℝ) (hs : |s| = 1) {a b : ℝ → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hlen : ∀ y, a y < b y → b y - a y =
      |optTradeHet K γc (fun k : Fin K ↦ if k.1 = 0 then P1 else Pstar) y ⟨0, by omega⟩|)
    (hbnd : ∀ y, a y < b y → ∀ x ∈ Ioo (a y) (b y),
      |deriv P1 x - γd * x| ≤
        c₀ + (1 + γc * (K : ℝ) * (exists_linear_bound_optTradeHet hK hγc hcomp).choose +
          |γd| * (exists_linear_bound_optTradeHet hK hγc hcomp).choose) * (1 + |y|)) :
    Integrable (fun p : ℝ × ℝ ↦ if a p.1 < p.2 ∧ p.2 < b p.1
      then s * ((deriv P1 p.2 - γd * p.2) - g p.1) * f p.1 else 0) (volume.prod volume) := by
  rcases assG_iff.mp hG with ⟨hg_cd, Cg, _, hCg⟩
  let Cn := (exists_linear_bound_optTradeHet hK hγc hcomp).choose
  have hCn_spec := (exists_linear_bound_optTradeHet hK hγc hcomp).choose_spec
  have hCn_pos : 0 < Cn := hCn_spec.1
  let A1 : ℝ := |c₀| + 1 + γc * (K : ℝ) * Cn + |γd| * Cn + Cg
  have hA1 : 0 ≤ A1 := by positivity
  let F : ℝ × ℝ → ℝ := fun p ↦ if a p.1 < p.2 ∧ p.2 < b p.1
    then s * ((deriv P1 p.2 - γd * p.2) - g p.1) * f p.1 else 0
  have hF_meas : Measurable F := Measurable.ite
    ((measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd (hb.comp measurable_fst)))
    ((measurable_const.mul ((((measurable_deriv P1).sub (measurable_const.mul measurable_id)).comp
      measurable_snd).sub (hg_cd.continuous.measurable.comp measurable_fst))).mul
      (hf_cont.measurable.comp measurable_fst)) measurable_const
  have hmaj : Integrable (fun y ↦ Cn * A1 * (1 + |y|) ^ 2 * f y) volume := by
    refine ((hf_int.add hf2_int).const_mul (2 * (Cn * A1))).mono'
      (((continuous_const.mul ((continuous_const.add continuous_abs).pow 2)).mul
        hf_cont)).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCn_pos.le hA1)
      (sq_nonneg _)) (hf_pos y).le)]
    have hsq1 : (1 + |y|) ^ 2 ≤ 2 * (1 + y ^ 2) := by
      nlinarith [sq_nonneg (|y| - 1), sq_abs y]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq1 (mul_nonneg hCn_pos.le hA1))
      (hf_pos y).le).trans_eq (by dsimp only [Pi.add_apply]; ring)
  refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hF_meas.aestronglyMeasurable.eNorm]
  refine (lintegral_mono fun y ↦ ?_).trans_lt hmaj.hasFiniteIntegral
  let Cy := A1 * (1 + |y|) * f y
  have hCy : 0 ≤ Cy := mul_nonneg (mul_nonneg hA1 (by positivity)) (hf_pos y).le
  by_cases hab : a y < b y
  · have hlen_le : b y - a y ≤ Cn * (1 + |y|) := (hlen y hab).trans_le (hCn_spec.2 y ⟨0, by omega⟩)
    calc ∫⁻ x, ‖F (y, x)‖ₑ
        ≤ ∫⁻ x, (Ioo (a y) (b y)).indicator (fun _ ↦ ENNReal.ofReal Cy) x :=
          lintegral_mono fun x ↦ by
            by_cases hx : a y < x ∧ x < b y
            · rw [Set.indicator_of_mem (mem_Ioo.mpr hx)]
              simp only [F, hx.1, hx.2, and_self, ↓reduceIte, Real.eNorm_eq_ofReal_abs]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [abs_mul, abs_mul, hs, one_mul, abs_of_nonneg (hf_pos y).le]
              refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (hf_pos y).le
              have h1 := hbnd y hab x hx
              have h2 := hCg y
              have h3 : c₀ ≤ |c₀| * (1 + |y|) := (le_abs_self c₀).trans (le_mul_of_one_le_right
                (abs_nonneg _) (by linarith [abs_nonneg y]))
              have h4 : c₀ + (1 + γc * (K : ℝ) * Cn + |γd| * Cn) * (1 + |y|) +
                  Cg * (1 + |y|) ≤ A1 * (1 + |y|) := by dsimp [A1]; linarith
              linarith
            · rw [Set.indicator_of_notMem (mem_Ioo.not.mpr hx)]; simp [F, hx]
      _ ≤ ‖Cn * A1 * (1 + |y|) ^ 2 * f y‖ₑ := by
          rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
            ← ENNReal.ofReal_mul hCy, Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg (mul_nonneg (by positivity) (hf_pos y).le)]
          exact ENNReal.ofReal_le_ofReal (by
            calc Cy * (b y - a y) ≤ Cy * (Cn * (1 + |y|)) :=
                  mul_le_mul_of_nonneg_left hlen_le hCy
              _ = Cn * A1 * (1 + |y|) ^ 2 * f y := by dsimp [Cy]; ring)
  · rw [show (fun x ↦ ‖F (y, x)‖ₑ) = fun _ ↦ 0 from funext fun x ↦ by
      simp only [F, show ¬(a y < x ∧ x < b y) from fun h ↦ hab (h.1.trans h.2), ↓reduceIte,
        eNorm_zero], lintegral_zero]; exact bot_le

private lemma priceSchedule_sub_le_of_deriv_le {P : ℝ → ℝ} (hPs : IsPriceSchedule P)
    {M : ℝ} (hM : ∀ c ≠ 0, deriv P c ≤ M) {a b : ℝ} (hab : a ≤ b) :
    P b - P a ≤ M * (b - a) := by
  have hmvt {u v : ℝ} (huv : u < v) (h0 : 0 ∉ Ioo u v) : P v - P u ≤ M * (v - u) := by
    obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope P huv hPs.continuous.continuousOn fun x hx ↦
      (hPs.differentiableAt (fun h0x ↦ h0 (h0x ▸ hx))).differentiableWithinAt
    rw [(div_eq_iff (sub_ne_zero.mpr huv.ne')).mp hce.symm]
    exact mul_le_mul_of_nonneg_right (hM c fun h0c ↦ h0 (h0c ▸ hc)) (sub_nonneg.mpr huv.le)
  rcases eq_or_lt_of_le hab with rfl | hlt; · simp
  by_cases h0 : (0 : ℝ) ∈ Ioo a b
  · linarith [hmvt h0.1 (fun h ↦ h.2.ne rfl), hmvt h0.2 (fun h ↦ h.1.ne' rfl)]
  · exact hmvt hlt h0

private lemma priceSchedule_le_sub_of_le_deriv {P : ℝ → ℝ} (hPs : IsPriceSchedule P)
    {M : ℝ} (hM : ∀ c ≠ 0, M ≤ deriv P c) {a b : ℝ} (hab : a ≤ b) :
    M * (b - a) ≤ P b - P a := by
  have hmvt {u v : ℝ} (huv : u < v) (h0 : 0 ∉ Ioo u v) : M * (v - u) ≤ P v - P u := by
    obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope P huv hPs.continuous.continuousOn fun x hx ↦
      (hPs.differentiableAt (fun h0x ↦ h0 (h0x ▸ hx))).differentiableWithinAt
    rw [(div_eq_iff (sub_ne_zero.mpr huv.ne')).mp hce.symm]
    exact mul_le_mul_of_nonneg_right (hM c fun h0c ↦ h0 (h0c ▸ hc)) (sub_nonneg.mpr huv.le)
  rcases eq_or_lt_of_le hab with rfl | hlt; · simp
  by_cases h0 : (0 : ℝ) ∈ Ioo a b
  · linarith [hmvt h0.1 (fun h ↦ h.2.ne rfl), hmvt h0.2 (fun h ↦ h.1.ne' rfl)]
  · exact hmvt hlt h0

private lemma sum_update_gen {K : ℕ} (F : Fin K → ℝ → ℝ) (n : Fin K → ℝ) (k : Fin K) (a : ℝ) :
    ∑ j : Fin K, F j (Function.update n k a j) = ∑ j : Fin K, F j (n j) - F k (n k) + F k a := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase _ (fun j ↦ F j (n j)) (Finset.mem_univ k), Function.update_self,
    Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
  ring

private lemma fubini_split_of_compat {K : ℕ} {γc γd : ℝ} {f g Pstar P1 : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hG : AssG g) (hMon : AssMon f g)
    (hAdm_1 : IsAdmissible K γc P1)
    (hcomp : AreCompatible K γc (fun k : Fin K ↦ if k.1 = 0 then P1 else Pstar)) :
    let P : Fin K → ℝ → ℝ := fun k ↦ if k.1 = 0 then P1 else Pstar
    let nOfY : ℝ → ℝ := fun y ↦ optTradeHet K γc P y ⟨0, by omega⟩
    let w : ℝ → ℝ := fun x ↦ deriv P1 x - γd * x
    let Ineg : ℝ → ℝ := fun x ↦ ∫ y, if nOfY y < x ∧ x < 0 then (g y - w x) * f y else 0
    let Ipos : ℝ → ℝ := fun x ↦ ∫ y, if 0 < x ∧ x < nOfY y then (w x - g y) * f y else 0
    IntegrableOn Ineg (Set.Iio 0) volume ∧ IntegrableOn Ipos (Set.Ioi 0) volume ∧
      dealerPayoffOli K γc γd f g Pstar P1 =
        (((∫ x in Set.Iio 0, Ineg x) + (∫ x in Set.Ioi 0, Ipos x) : ℝ) : EReal) := by
  let P : Fin K → ℝ → ℝ := fun k ↦ if k.1 = 0 then P1 else Pstar
  let k0 : Fin K := ⟨0, by omega⟩
  let nOfY : ℝ → ℝ := fun y ↦ optTradeHet K γc P y k0
  let w : ℝ → ℝ := fun x ↦ deriv P1 x - γd * x
  have hMon0 := hMon
  rw [assMon_def, assMonLiteral_def] at hMon0
  rcases hMon0 with ⟨⟨hf_pos, hf_cont, hf_int, _, hf2_int, _⟩, _⟩
  have hn_meas : Measurable nOfY := (continuous_optTradeHet hK hγc hcomp k0).measurable
  have hCn_spec := (exists_linear_bound_optTradeHet hK hγc hcomp).choose_spec
  let Cn := (exists_linear_bound_optTradeHet hK hγc hcomp).choose
  have hbnds := deriv_P_bounds_of_adm hK hγc hAdm_1
  have hd_bnd (y : ℝ) (hy : nOfY y ≠ 0) :
      |deriv P1 (nOfY y)| ≤ (1 + γc * (K : ℝ) * Cn) * (1 + |y|) := by
    have h0 := optTradeHet_foc hK hγc hcomp (y := y) (k := k0) hy
    have hfoc : deriv P1 (nOfY y) = y - γc * ∑ j : Fin K, optTradeHet K γc P y j := by
      simp only [k0, ↓reduceIte] at h0; linarith
    rw [hfoc]
    have hs : |∑ j : Fin K, optTradeHet K γc P y j| ≤ (K : ℝ) * (Cn * (1 + |y|)) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦
        show |optTradeHet K γc P y j| ≤ Cn * (1 + |y|) from hCn_spec.2 y j).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul]))
    calc |y - γc * ∑ j, optTradeHet K γc P y j|
        ≤ |y| + γc * |∑ j, optTradeHet K γc P y j| := by
          simpa [abs_mul, abs_of_pos hγc] using abs_sub y (γc * ∑ j, optTradeHet K γc P y j)
      _ ≤ |y| + γc * ((K : ℝ) * (Cn * (1 + |y|))) := by
          linarith [mul_le_mul_of_nonneg_left hs hγc.le]
      _ ≤ (1 + γc * (K : ℝ) * Cn) * (1 + |y|) := by nlinarith [abs_nonneg y]
  have hF_pos : Integrable (fun p : ℝ × ℝ ↦ if 0 < p.2 ∧ p.2 < nOfY p.1
      then (w p.2 - g p.1) * f p.1 else 0) (volume.prod volume) := by
    refine (integrable_fubini_oli_half_eq (γd := γd) hK hγc hG hf_pos hf_cont hf_int hf2_int
      hcomp 1 |limUnder (𝓝[>] 0) (deriv P1)| abs_one measurable_const hn_meas
      (fun y hy ↦ by rw [sub_zero, abs_of_pos hy]) fun y hy x hx ↦ ?_).congr
      (ae_of_all _ fun ⟨y, x⟩ ↦ by dsimp only [w]; simp only [one_mul])
    change |deriv P1 x - γd * x| ≤ |limUnder (𝓝[>] 0) (deriv P1)| +
      (1 + γc * (K : ℝ) * Cn + |γd| * Cn) * (1 + |y|)
    obtain ⟨h1, h2⟩ := hbnds.1 x (nOfY y) hx.1 hx.2.le
    have hd := hd_bnd y hy.ne'
    have hM_nn : 0 ≤ (1 + γc * (K : ℝ) * Cn) * (1 + |y|) :=
      mul_nonneg (by have := hCn_spec.1; positivity) (by positivity)
    have hdx_bnd : |deriv P1 x| ≤ |limUnder (𝓝[>] 0) (deriv P1)| +
        (1 + γc * (K : ℝ) * Cn) * (1 + |y|) := abs_le.mpr
      ⟨by linarith [neg_le_abs (limUnder (𝓝[>] 0) (deriv P1)), (abs_le.mp hd).1, hM_nn],
       by linarith [(abs_le.mp hd).2, abs_nonneg (limUnder (𝓝[>] 0) (deriv P1)), hM_nn]⟩
    have hxg : |γd * x| ≤ |γd| * Cn * (1 + |y|) := by
      rw [abs_mul, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_of_pos hx.1]
      exact hx.2.le.trans ((le_abs_self _).trans
        (show |nOfY y| ≤ Cn * (1 + |y|) from hCn_spec.2 y k0))
    exact (abs_sub _ _).trans (by linarith)
  have hF_neg : Integrable (fun p : ℝ × ℝ ↦ if nOfY p.1 < p.2 ∧ p.2 < 0
      then (g p.1 - w p.2) * f p.1 else 0) (volume.prod volume) := by
    refine (integrable_fubini_oli_half_eq (γd := γd) hK hγc hG hf_pos hf_cont hf_int hf2_int
      hcomp (-1) |limUnder (𝓝[<] 0) (deriv P1)| (by simp) hn_meas measurable_const
      (fun y hy ↦ by rw [zero_sub, abs_of_neg hy]) fun y hy x hx ↦ ?_).congr
      (ae_of_all _ fun ⟨y, x⟩ ↦ by dsimp only [w]; split_ifs <;> ring)
    change |deriv P1 x - γd * x| ≤ |limUnder (𝓝[<] 0) (deriv P1)| +
      (1 + γc * (K : ℝ) * Cn + |γd| * Cn) * (1 + |y|)
    obtain ⟨h1, h2⟩ := hbnds.2 (nOfY y) x hx.1.le hx.2
    have hd := hd_bnd y hy.ne
    have hM_nn : 0 ≤ (1 + γc * (K : ℝ) * Cn) * (1 + |y|) :=
      mul_nonneg (by have := hCn_spec.1; positivity) (by positivity)
    have hdx_bnd : |deriv P1 x| ≤ |limUnder (𝓝[<] 0) (deriv P1)| +
        (1 + γc * (K : ℝ) * Cn) * (1 + |y|) := abs_le.mpr
      ⟨by linarith [(abs_le.mp hd).1, abs_nonneg (limUnder (𝓝[<] 0) (deriv P1)), hM_nn],
       by linarith [le_abs_self (limUnder (𝓝[<] 0) (deriv P1)), (abs_le.mp hd).2, hM_nn]⟩
    have hxg : |γd * x| ≤ |γd| * Cn * (1 + |y|) := by
      rw [abs_mul, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_of_neg hx.2]
      have : -nOfY y ≤ Cn * (1 + |y|) := (neg_le_abs _).trans (hCn_spec.2 y k0)
      linarith [hx.1]
    exact (abs_sub _ _).trans (by linarith)
  have hpay := dealerPayoffOli_eq_integral_of_areCompatible (γd := γd) hK hγc hG hMon hcomp
  have hφ_int := integrable_dealerPayoffOli_of_areCompatible (γd := γd) hK hγc hG hMon hcomp
  let φ : ℝ → ℝ := fun y ↦ (P1 (nOfY y) - g y * nOfY y - (γd / 2) * nOfY y ^ 2) * f y
  have hm1 : MeasurableSet {y : ℝ | nOfY y < 0} := measurableSet_lt hn_meas measurable_const
  have hm2 : MeasurableSet {y : ℝ | 0 < nOfY y} := measurableSet_lt measurable_const hn_meas
  have hm0 : MeasurableSet {y : ℝ | nOfY y ≠ 0} :=
    (measurableSet_eq_fun hn_meas (measurable_const (a := (0 : ℝ)))).compl
  have hzero : ∫ y in {y : ℝ | nOfY y ≠ 0}ᶜ, φ y = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
      have h0 : nOfY y = 0 := by simpa using hy
      simp [φ, h0, hAdm_1.isPriceSchedule.map_zero]
  have hsplit : ∫ y, φ y =
      (∫ y in {y : ℝ | nOfY y < 0}, φ y) + (∫ y in {y : ℝ | 0 < nOfY y}, φ y) := by
    rw [← integral_add_compl hm0 hφ_int, hzero, add_zero,
      show {y : ℝ | nOfY y ≠ 0} = {y : ℝ | nOfY y < 0} ∪ {y : ℝ | 0 < nOfY y} from
        Set.ext fun _ ↦ ne_iff_lt_or_gt, setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦
        (show nOfY _ < 0 from h1).not_gt h2) hm2 hφ_int.integrableOn hφ_int.integrableOn]
  have hswap_neg := integral_integral_swap (f := fun y x ↦
    if nOfY y < x ∧ x < 0 then (g y - w x) * f y else 0) hF_neg
  have hswap_pos := integral_integral_swap (f := fun y x ↦
    if 0 < x ∧ x < nOfY y then (w x - g y) * f y else 0) hF_pos
  have hLHS_neg : (∫ y, ∫ x, if nOfY y < x ∧ x < 0 then (g y - w x) * f y else 0) =
      ∫ y in {y : ℝ | nOfY y < 0}, φ y := by
    rw [← MeasureTheory.integral_indicator hm1]
    congr 1; ext y; by_cases hy : nOfY y < 0
    · rw [Set.indicator_of_mem hy]
      have hiw := intervalIntegral_deriv_sub_linear_eq (γd := γd) hK hγc hAdm_1 hy.ne
      have hset : (fun x ↦ if nOfY y < x ∧ x < 0 then (g y - w x) * f y else 0) =
          (Ioo (nOfY y) 0).indicator (fun x ↦ (g y - w x) * f y) := funext fun x ↦ by
        by_cases hx : nOfY y < x ∧ x < 0 <;> simp [Set.indicator, hx]
      have hint_w : IntegrableOn w (Ioc (nOfY y) 0) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hy.le).mp hiw.1.symm
      rw [hset, MeasureTheory.integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
        MeasureTheory.integral_mul_const, integral_sub (integrableOn_const (hs := by
          rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) hint_w, setIntegral_const,
        Real.volume_real_Ioc_of_le hy.le, zero_sub, smul_eq_mul,
        ← intervalIntegral.integral_of_le hy.le]
      dsimp only [w, φ]
      rw [intervalIntegral.integral_symm, hiw.2]; ring
    · rw [Set.indicator_of_notMem hy]
      simp [show ∀ x, ¬(nOfY y < x ∧ x < 0) from fun x h ↦ hy (h.1.trans h.2)]
  have hLHS_pos : (∫ y, ∫ x, if 0 < x ∧ x < nOfY y then (w x - g y) * f y else 0) =
      ∫ y in {y : ℝ | 0 < nOfY y}, φ y := by
    rw [← MeasureTheory.integral_indicator hm2]
    congr 1; ext y; by_cases hy : 0 < nOfY y
    · rw [Set.indicator_of_mem hy]
      have hiw := intervalIntegral_deriv_sub_linear_eq (γd := γd) hK hγc hAdm_1 hy.ne'
      have hset : (fun x ↦ if 0 < x ∧ x < nOfY y then (w x - g y) * f y else 0) =
          (Ioo 0 (nOfY y)).indicator (fun x ↦ (w x - g y) * f y) := funext fun x ↦ by
        by_cases hx : 0 < x ∧ x < nOfY y <;> simp [Set.indicator, hx]
      have hint_w : IntegrableOn w (Ioc 0 (nOfY y)) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hy.le).mp hiw.1
      rw [hset, MeasureTheory.integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
        MeasureTheory.integral_mul_const, integral_sub hint_w (integrableOn_const (hs := by
          rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)), setIntegral_const,
        Real.volume_real_Ioc_of_le hy.le, sub_zero, smul_eq_mul,
        ← intervalIntegral.integral_of_le hy.le, hiw.2]
      dsimp only [φ]; ring
    · rw [Set.indicator_of_notMem hy]
      simp [show ∀ x, ¬(0 < x ∧ x < nOfY y) from fun x h ↦ hy (h.1.trans h.2)]
  have hRHS_neg : (∫ x, ∫ y, if nOfY y < x ∧ x < 0 then (g y - w x) * f y else 0) =
      ∫ x in Set.Iio 0, ∫ y, if nOfY y < x ∧ x < 0 then (g y - w x) * f y else 0 := by
    rw [← MeasureTheory.integral_indicator measurableSet_Iio]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x < 0
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      simp [show ∀ y, ¬(nOfY y < x ∧ x < 0) from fun y h ↦ hx h.2]
  have hRHS_pos : (∫ x, ∫ y, if 0 < x ∧ x < nOfY y then (w x - g y) * f y else 0) =
      ∫ x in Set.Ioi 0, ∫ y, if 0 < x ∧ x < nOfY y then (w x - g y) * f y else 0 := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : 0 < x
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      simp [show ∀ y, ¬(0 < x ∧ x < nOfY y) from fun y h ↦ hx h.1]
  refine ⟨hF_neg.integral_prod_right.integrableOn, hF_pos.integral_prod_right.integrableOn, ?_⟩
  rw [hpay]; congr 1
  rw [show (∫ y, _) = ∫ y, φ y from rfl, hsplit, ← hLHS_neg, ← hLHS_pos, hswap_neg, hswap_pos,
    hRHS_neg, hRHS_pos]

private lemma neg_integrand_le_etaMinus3_diag {K : ℕ} {γc γd : ℝ} {f g p P1 : ℝ → ℝ}
    {δ Cg Cf : ℝ} (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) (hp : IsOligopolyODESol K γc γd f g p)
    (hFOli : AssFOli γc γd f g p) (hAdm_1 : IsAdmissible K γc P1)
    (hcomp : AreCompatible K γc (fun k : Fin K ↦
      if k.1 = 0 then P1 else fun n ↦ ∫ x in (0 : ℝ)..n, p x)) :
    let Pstar : ℝ → ℝ := fun n ↦ ∫ x in (0 : ℝ)..n, p x
    let P : Fin K → ℝ → ℝ := fun k ↦ if k.1 = 0 then P1 else Pstar
    let nOfY : ℝ → ℝ := fun y ↦ optTradeHet K γc P y ⟨0, by
      have := (odeBarrierHypotheses_iff.mp hB).1; omega⟩
    ∀ x ∈ Set.Iio 0, (∫ y, if nOfY y < x ∧ x < 0 then
        (g y - (deriv P1 x - γd * x)) * f y else 0) ≤ etaMinus3 K γc γd f g x x (p x) := by
  intro Pstar P nOfY x hx
  rcases odeBarrierHypotheses_iff.mp hB with
    ⟨hK, hγc, _, _, _, _, hf_cd, hg_cd, hf_pos, hf_int, _⟩
  have hG : AssG g := assG_of_barrier hB
  rcases assG_iff.mp hG with ⟨_, Cg, _, hCg⟩
  have hf1_int : Integrable (fun y ↦ |y| * f y) volume := (hf_int.add hf2_int).mono'
    (continuous_abs.mul hf_cd.continuous).aestronglyMeasurable (ae_of_all _ fun y ↦ by
      simp only [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hf_pos y).le, Pi.add_apply]
      nlinarith [sq_nonneg (|y| - 1), sq_abs y, (hf_pos y).le])
  have hgf_int : Integrable (fun y ↦ g y * f y) volume := ((hf_int.add hf1_int).const_mul Cg).mono'
    (hg_cd.continuous.mul hf_cd.continuous).aestronglyMeasurable (ae_of_all _ fun y ↦ by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_pos y).le, Pi.add_apply]
      exact (mul_le_mul_of_nonneg_right (hCg y) (hf_pos y).le).trans_eq (by ring))
  let k0 : Fin K := ⟨0, by omega⟩; let j0 : Fin K := ⟨1, by omega⟩
  have hj0_ne : j0 ≠ k0 := fun h ↦ by have := congrArg Fin.val h; simp [j0, k0] at this
  have hP0 : P k0 = P1 := by simp [P, k0]
  have hPj : P j0 = Pstar := by simp [P, j0]
  have hAdm_star := isAdmissible_integral_odeSol hK hγc hp
  rcases isOligopolyODESol_iff.mp hp with ⟨hsm, hcd, _⟩
  obtain ⟨hLimL, hLimR, hLstar, hRstar, hInv⟩ := odeSol_integral_limits_and_marginalInv hK hγc hp
  have hx_mem : x < 0 := mem_Iio.mp hx
  let m : ℝ := deriv P1 x
  rcases le_or_gt (m : EReal) (compatLeftLim P) with hmL | hmL
  · have h_not : ∀ y, ¬(nOfY y < x) := fun y hny ↦ by
      have hne : nOfY y ≠ 0 := (hny.trans hx_mem).ne
      have him : nOfY y ∈ (fun z ↦ optTradeHet K γc P z k0) ''
          {z | optTradeHet K γc P z k0 ≠ 0} := ⟨y, hne, rfl⟩
      rw [image_optTradeHet_tradeSet_eq_deriv hK hγc hcomp k0] at him
      have hlt_d := deriv_strictMonoOn_of_isAdmissible hK hγc hAdm_1 hne hx_mem.ne hny
      simp only [k0, ↓reduceIte] at him
      exact absurd (him.2.1.trans (EReal.coe_lt_coe_iff.mpr hlt_d)) (not_lt_of_ge hmL)
    rw [show (fun y ↦ if nOfY y < x ∧ x < 0 then (g y - (m - γd * x)) * f y else 0) =
        fun _ ↦ 0 from funext fun y ↦ by simp [h_not y], MeasureTheory.integral_zero]
    exact etaMinus3_diag_nonneg hB hG hf2_int hp hx_mem
  · rcases lt_or_ge (m : EReal) (compatRightLim P) with hmR | hmR
    · let y0 : ℝ := oliEffY K γc Pstar x m
      have hcan : nOfY y0 = x := by
        have him : x ∈ {n : ℝ | n ≠ 0 ∧ compatLeftLim P < ((deriv (P k0) n : ℝ) : EReal) ∧
            ((deriv (P k0) n : ℝ) : EReal) < compatRightLim P} := by
          rw [hP0]; exact ⟨hx_mem.ne, hmL, hmR⟩
        rw [← image_optTradeHet_tradeSet_eq_deriv hK hγc hcomp k0] at him
        rcases him with ⟨y, hy_ne, hy_eq⟩
        have hfoc := optTradeHet_foc_erase hK hγc hcomp (y := y) (k := k0) hy_ne
        have hsum : ∑ j ∈ Finset.univ.erase k0,
            (marginalInv (P j) ((m : ℝ) : EReal)).toReal =
            ((K : ℝ) - 1) * (marginalInv Pstar ((m : ℝ) : EReal)).toReal := by
          have hcon : ∀ j ∈ Finset.univ.erase k0, P j = Pstar := fun j hj ↦ by
            have hj0 : j.1 ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hj) (Fin.ext h)
            simp [P, hj0]
          rw [Finset.sum_congr rfl fun j hj ↦ by rw [hcon j hj]]
          simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k0),
            Finset.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
        dsimp only at hy_eq
        simp only [k0, ↓reduceIte] at hfoc
        rw [hy_eq, hsum] at hfoc
        have hy_val : y = y0 := by
          dsimp only [y0, m]; rw [oliEffY_apply, hfoc]; ring
        exact hy_val ▸ hy_eq
      have h_eq (y : ℝ) : nOfY y < x ↔ y < y0 := by
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · by_contra! hle
          linarith [hcan.symm.trans_le (monotone_optTradeHet hK hγc hcomp k0 hle)]
        · have hy_neg : nOfY y < 0 := ((monotone_optTradeHet hK hγc hcomp k0 h.le).trans_eq
            hcan).trans_lt hx_mem
          have hlt := strictMonoOn_optTradeHet_tradeSet hK hγc hcomp k0
            hy_neg.ne (by change nOfY y0 ≠ 0; rw [hcan]; exact hx_mem.ne) h
          change nOfY y < nOfY y0 at hlt; rwa [hcan] at hlt
      have hint_eq : (∫ y, if nOfY y < x ∧ x < 0 then (g y - (m - γd * x)) * f y else 0) =
          etaMinus3 K γc γd f g x ((marginalInv Pstar (m : EReal)).toReal) m := by
        rw [show (fun y ↦ if nOfY y < x ∧ x < 0 then (g y - (m - γd * x)) * f y else 0) =
            (Iio y0).indicator (fun y ↦ g y * f y - (m - γd * x) * f y) from funext fun y ↦ by
          by_cases hy : y < y0
          · simp only [Set.indicator_of_mem (mem_Iio.mpr hy), hx_mem, (h_eq y).mpr hy,
              and_self, ↓reduceIte]; ring
          · simp only [Set.indicator_of_notMem (mem_Iio.not.mpr hy),
              show ¬(nOfY y < x ∧ x < 0) from fun h ↦ hy ((h_eq y).mp h.1), ↓reduceIte]]
        have hy0_eq : y0 = effY3 K γc x (marginalInv Pstar (m : EReal)).toReal m := by
          dsimp only [y0]; rw [oliEffY_apply, effY3_apply]
        rw [MeasureTheory.integral_indicator measurableSet_Iio, setIntegral_congr_set Iio_ae_eq_Iic,
          integral_sub hgf_int.integrableOn (hf_int.integrableOn.const_mul _),
          MeasureTheory.integral_const_mul, etaMinus3_apply, effCDF_def, ← hy0_eq]
        ring
      rw [hint_eq]
      have hL_star : leftSlopeLim Pstar < (m : EReal) :=
        ((by rw [compatLeftLim_def, ← hPj]; exact le_iSup (leftSlopeLim ∘ P) j0 :
          leftSlopeLim Pstar ≤ compatLeftLim P)).trans_lt hmL
      have hR_star : (m : EReal) < rightSlopeLim Pstar :=
        hmR.trans_le (by rw [compatRightLim_def, ← hPj]; exact iInf_le (rightSlopeLim ∘ P) j0)
      rcases lt_or_ge m (limUnder (𝓝[<] 0) p) with hm_M | hm_M
      · obtain ⟨ξ, hξ, hξ_d⟩ := exists_neg_deriv_eq_of_mem_Ioo hK hγc hAdm_star hL_star
          (EReal.coe_lt_coe_iff.mpr (hLimL ▸ hm_M))
        have hpξ : p ξ = m := by
          have := EReal.coe_eq_coe_iff.mp hξ_d
          rwa [deriv_integral_odeSol hsm hcd hξ.ne] at this
        have hξ_inv : (marginalInv Pstar (m : EReal)).toReal = ξ := by
          rw [← hpξ, hInv ξ hξ.ne]
        rw [hξ_inv, ← hpξ]
        exact etaMinus3_le_diag_of_neg hB hG hf2_int hp hFOli hx_mem hξ
      · rcases le_or_gt m (limUnder (𝓝[>] 0) p) with hm_P | hm_P
        · have h0_inv : (marginalInv Pstar (m : EReal)).toReal = 0 :=
            toReal_marginalInv_eq_zero_of_mem_Icc hK hγc hAdm_star ⟨hLimL ▸ hm_M, hLimR ▸ hm_P⟩
          rw [h0_inv]
          exact etaMinus3_zero_le_diag hB hG hf2_int hp hFOli hx_mem hm_M
        · obtain ⟨ξ, hξ, hξ_d⟩ := exists_pos_deriv_eq_of_mem_Ioo hK hγc hAdm_star
            (EReal.coe_lt_coe_iff.mpr (hLimR ▸ hm_P)) hR_star
          have hpξ : p ξ = m := by
            have := EReal.coe_eq_coe_iff.mp hξ_d
            rwa [deriv_integral_odeSol hsm hcd hξ.ne'] at this
          have hξ_inv : (marginalInv Pstar (m : EReal)).toReal = ξ := by
            rw [← hpξ, hInv ξ hξ.ne']
          rw [hξ_inv, ← hpξ]
          exact etaMinus3_le_diag_of_pos hB hG hf2_int hp hFOli hx_mem hξ
    · have hm_lt_R1 : (m : EReal) < rightSlopeLim P1 :=
        deriv_lt_rightSlopeLim hK hγc hAdm_1 hx_mem.ne
      have hr_star_le : rightSlopeLim Pstar ≤ (m : EReal) := by
        have hmin : min (rightSlopeLim P1) (rightSlopeLim Pstar) ≤ compatRightLim P := by
          rw [compatRightLim_def]
          exact le_iInf fun k ↦ by
            dsimp only [P]; split_ifs <;> [exact min_le_left _ _; exact min_le_right _ _]
        exact (min_le_iff.mp (hmin.trans hmR)).elim
          (fun h ↦ absurd hm_lt_R1 (not_lt_of_ge h)) id
      have hr_top : rightSlopeLim Pstar < ⊤ := hr_star_le.trans_lt (EReal.coe_lt_top m)
      have hr_bot : ⊥ < rightSlopeLim Pstar :=
        (EReal.bot_lt_coe _).trans (deriv_lt_rightSlopeLim hK hγc hAdm_star one_ne_zero)
      have hr_coe : ((rightSlopeLim Pstar).toReal : EReal) = rightSlopeLim Pstar :=
        EReal.coe_toReal hr_top.ne hr_bot.ne'
      have hr_le_m : (rightSlopeLim Pstar).toReal ≤ m :=
        EReal.coe_le_coe_iff.mp (hr_coe.symm ▸ hr_star_le)
      have h_all : ∀ y, nOfY y < x := fun y ↦ by
        by_contra! hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · have him : x ∈ (fun z ↦ optTradeHet K γc P z k0) ''
              {z | optTradeHet K γc P z k0 ≠ 0} :=
            ⟨y, by simpa [heq] using hx_mem.ne, heq.symm⟩
          rw [image_optTradeHet_tradeSet_eq_deriv hK hγc hcomp k0] at him
          simp only [k0, ↓reduceIte] at him
          exact absurd (hmR.trans_lt him.2.2) (lt_irrefl _)
        · let n := optTradeHet K γc P y; let t := n k0 - x
          have ht : 0 < t := sub_pos.mpr hlt
          let n' := Function.update (Function.update n k0 x) j0 (n j0 + t)
          have hsum_eq : ∑ j : Fin K, n' j = ∑ j : Fin K, n j := by
            rw [sum_update_gen (fun _ z ↦ z), Function.update_of_ne hj0_ne,
              sum_update_gen (fun _ z ↦ z)]; dsimp [t]; ring
          have hP_diff : ∑ j : Fin K, P j (n' j) - ∑ j : Fin K, P j (n j) =
              (Pstar (n j0 + t) - Pstar (n j0)) - (P1 (n k0) - P1 x) := by
            rw [sum_update_gen P, Function.update_of_ne hj0_ne, sum_update_gen P, hP0, hPj]; ring
          have hP1_lt : m * t < P1 (n k0) - P1 x := by
            have hsc := ((isAdmissible_two_le_iff hK hγc).mp hAdm_1).2
            have hs := hsc.deriv_lt_slope (mem_univ x) (mem_univ (n k0)) hlt
              (hAdm_1.isPriceSchedule.differentiableAt hx_mem.ne)
            rw [slope_def_field, lt_div_iff₀ ht] at hs; exact hs
          have hPs_le : Pstar (n j0 + t) - Pstar (n j0) ≤ (rightSlopeLim Pstar).toReal * t :=
            (priceSchedule_sub_le_of_deriv_le hAdm_star.isPriceSchedule (fun c hc ↦
              EReal.coe_le_coe_iff.mp
                (hr_coe.symm ▸ (deriv_lt_rightSlopeLim hK hγc hAdm_star hc).le))
              (show n j0 ≤ n j0 + t by linarith)).trans_eq (by ring)
          have hpay_lt : clientPayoff K γc P y n < clientPayoff K γc P y n' := by
            have hcp : clientPayoff K γc P y n' - clientPayoff K γc P y n =
                (P1 (n k0) - P1 x) - (Pstar (n j0 + t) - Pstar (n j0)) := by
              simp only [clientPayoff_apply, hsum_eq]; linarith
            linarith [mul_le_mul_of_nonneg_right hr_le_m ht.le]
          exact absurd (isMaxOn_optTradeHet hK hγc hcomp y (mem_univ n')) (not_le_of_gt hpay_lt)
      have hint_eq : (∫ y, if nOfY y < x ∧ x < 0 then (g y - (m - γd * x)) * f y else 0) =
          (γd * x - m) * (∫ u, f u) + ∫ u, g u * f u := by
        rw [show (fun y ↦ if nOfY y < x ∧ x < 0 then (g y - (m - γd * x)) * f y else 0) =
            fun y ↦ g y * f y - (m - γd * x) * f y from funext fun y ↦ by
          simp only [h_all y, hx_mem, and_self, ↓reduceIte]; ring,
          integral_sub hgf_int (hf_int.const_mul _), MeasureTheory.integral_const_mul]; ring
      rw [hint_eq]
      have hf_nn : 0 ≤ ∫ u, f u := integral_nonneg fun u ↦ (hf_pos u).le
      have hcmp : (γd * x - m) * (∫ u, f u) + ∫ u, g u * f u ≤
          (γd * x - (rightSlopeLim Pstar).toReal) * (∫ u, f u) + ∫ u, g u * f u := by
        nlinarith
      rw [hRstar] at hcmp hr_top
      exact hcmp.trans (etaMinus3_rlim_le_diag hB hG hf2_int hp hFOli hx_mem hr_top)

private lemma pos_integrand_le_etaPlus3_diag {K : ℕ} {γc γd : ℝ} {f g p P1 : ℝ → ℝ}
    {δ Cg Cf : ℝ} (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) (hp : IsOligopolyODESol K γc γd f g p)
    (hFOli : AssFOli γc γd f g p) (hAdm_1 : IsAdmissible K γc P1)
    (hcomp : AreCompatible K γc (fun k : Fin K ↦
      if k.1 = 0 then P1 else fun n ↦ ∫ x in (0 : ℝ)..n, p x)) :
    let Pstar : ℝ → ℝ := fun n ↦ ∫ x in (0 : ℝ)..n, p x
    let P : Fin K → ℝ → ℝ := fun k ↦ if k.1 = 0 then P1 else Pstar
    let nOfY : ℝ → ℝ := fun y ↦ optTradeHet K γc P y ⟨0, by
      have := (odeBarrierHypotheses_iff.mp hB).1; omega⟩
    ∀ x ∈ Set.Ioi 0, (∫ y, if 0 < x ∧ x < nOfY y then
        ((deriv P1 x - γd * x) - g y) * f y else 0) ≤ etaPlus3 K γc γd f g x x (p x) := by
  intro Pstar P nOfY x hx
  rcases odeBarrierHypotheses_iff.mp hB with
    ⟨hK, hγc, _, _, _, _, hf_cd, hg_cd, hf_pos, hf_int, _⟩
  have hG : AssG g := assG_of_barrier hB
  rcases assG_iff.mp hG with ⟨_, Cg, _, hCg⟩
  have hf1_int : Integrable (fun y ↦ |y| * f y) volume := (hf_int.add hf2_int).mono'
    (continuous_abs.mul hf_cd.continuous).aestronglyMeasurable (ae_of_all _ fun y ↦ by
      simp only [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hf_pos y).le, Pi.add_apply]
      nlinarith [sq_nonneg (|y| - 1), sq_abs y, (hf_pos y).le])
  have hgf_int : Integrable (fun y ↦ g y * f y) volume := ((hf_int.add hf1_int).const_mul Cg).mono'
    (hg_cd.continuous.mul hf_cd.continuous).aestronglyMeasurable (ae_of_all _ fun y ↦ by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_pos y).le, Pi.add_apply]
      exact (mul_le_mul_of_nonneg_right (hCg y) (hf_pos y).le).trans_eq (by ring))
  let k0 : Fin K := ⟨0, by omega⟩; let j0 : Fin K := ⟨1, by omega⟩
  have hj0_ne : j0 ≠ k0 := fun h ↦ by have := congrArg Fin.val h; simp [j0, k0] at this
  have hP0 : P k0 = P1 := by simp [P, k0]
  have hPj : P j0 = Pstar := by simp [P, j0]
  have hAdm_star := isAdmissible_integral_odeSol hK hγc hp
  rcases isOligopolyODESol_iff.mp hp with ⟨hsm, hcd, _⟩
  obtain ⟨hLimL, hLimR, hLstar, hRstar, hInv⟩ := odeSol_integral_limits_and_marginalInv hK hγc hp
  have hx_mem : 0 < x := mem_Ioi.mp hx
  let m : ℝ := deriv P1 x
  rcases le_or_gt (compatRightLim P) (m : EReal) with hmR | hmR
  · have h_not : ∀ y, ¬(x < nOfY y) := fun y hny ↦ by
      have hne : nOfY y ≠ 0 := (hx_mem.trans hny).ne'
      have him : nOfY y ∈ (fun z ↦ optTradeHet K γc P z k0) ''
          {z | optTradeHet K γc P z k0 ≠ 0} := ⟨y, hne, rfl⟩
      rw [image_optTradeHet_tradeSet_eq_deriv hK hγc hcomp k0] at him
      have hlt_d := deriv_strictMonoOn_of_isAdmissible hK hγc hAdm_1 hx_mem.ne' hne hny
      simp only [k0, ↓reduceIte] at him
      exact absurd ((EReal.coe_lt_coe_iff.mpr hlt_d).trans him.2.2) (not_lt_of_ge hmR)
    rw [show (fun y ↦ if 0 < x ∧ x < nOfY y then ((m - γd * x) - g y) * f y else 0) =
        fun _ ↦ 0 from funext fun y ↦ by simp [h_not y], MeasureTheory.integral_zero]
    exact etaPlus3_diag_nonneg hB hG hf2_int hp hx_mem
  · rcases lt_or_ge (compatLeftLim P) (m : EReal) with hmL | hmL
    · let y0 : ℝ := oliEffY K γc Pstar x m
      have hcan : nOfY y0 = x := by
        have him : x ∈ {n : ℝ | n ≠ 0 ∧ compatLeftLim P < ((deriv (P k0) n : ℝ) : EReal) ∧
            ((deriv (P k0) n : ℝ) : EReal) < compatRightLim P} := by
          rw [hP0]; exact ⟨hx_mem.ne', hmL, hmR⟩
        rw [← image_optTradeHet_tradeSet_eq_deriv hK hγc hcomp k0] at him
        rcases him with ⟨y, hy_ne, hy_eq⟩
        have hfoc := optTradeHet_foc_erase hK hγc hcomp (y := y) (k := k0) hy_ne
        have hsum : ∑ j ∈ Finset.univ.erase k0,
            (marginalInv (P j) ((m : ℝ) : EReal)).toReal =
            ((K : ℝ) - 1) * (marginalInv Pstar ((m : ℝ) : EReal)).toReal := by
          have hcon : ∀ j ∈ Finset.univ.erase k0, P j = Pstar := fun j hj ↦ by
            have hj0 : j.1 ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hj) (Fin.ext h)
            simp [P, hj0]
          rw [Finset.sum_congr rfl fun j hj ↦ by rw [hcon j hj]]
          simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k0),
            Finset.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
        dsimp only at hy_eq
        simp only [k0, ↓reduceIte] at hfoc
        rw [hy_eq, hsum] at hfoc
        have hy_val : y = y0 := by
          dsimp only [y0, m]; rw [oliEffY_apply, hfoc]; ring
        exact hy_val ▸ hy_eq
      have h_eq (y : ℝ) : x < nOfY y ↔ y0 < y := by
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · by_contra! hle
          linarith [(monotone_optTradeHet hK hγc hcomp k0 hle).trans_eq hcan]
        · have hy_pos : 0 < nOfY y := hx_mem.trans_le (hcan.symm.trans_le
            (monotone_optTradeHet hK hγc hcomp k0 h.le))
          have hlt := strictMonoOn_optTradeHet_tradeSet hK hγc hcomp k0
            (by change nOfY y0 ≠ 0; rw [hcan]; exact hx_mem.ne') hy_pos.ne' h
          change nOfY y0 < nOfY y at hlt; rwa [hcan] at hlt
      have hint_eq : (∫ y, if 0 < x ∧ x < nOfY y then ((m - γd * x) - g y) * f y else 0) =
          etaPlus3 K γc γd f g x ((marginalInv Pstar (m : EReal)).toReal) m := by
        rw [show (fun y ↦ if 0 < x ∧ x < nOfY y then ((m - γd * x) - g y) * f y else 0) =
            (Ioi y0).indicator (fun y ↦ (m - γd * x) * f y - g y * f y) from funext fun y ↦ by
          by_cases hy : y0 < y
          · simp only [Set.indicator_of_mem (mem_Ioi.mpr hy), hx_mem, (h_eq y).mpr hy,
              and_self, ↓reduceIte]; ring
          · simp only [Set.indicator_of_notMem (mem_Ioi.not.mpr hy),
              show ¬(0 < x ∧ x < nOfY y) from fun h ↦ hy ((h_eq y).mp h.2), ↓reduceIte]]
        have hy0_eq : y0 = effY3 K γc x (marginalInv Pstar (m : EReal)).toReal m := by
          dsimp only [y0]; rw [oliEffY_apply, effY3_apply]
        rw [MeasureTheory.integral_indicator measurableSet_Ioi,
          integral_sub (hf_int.integrableOn.const_mul _) hgf_int.integrableOn,
          MeasureTheory.integral_const_mul, etaPlus3_apply, effSurvival_def, ← hy0_eq]
      rw [hint_eq]
      have hL_star : leftSlopeLim Pstar < (m : EReal) :=
        ((by rw [compatLeftLim_def, ← hPj]; exact le_iSup (leftSlopeLim ∘ P) j0 :
          leftSlopeLim Pstar ≤ compatLeftLim P)).trans_lt hmL
      have hR_star : (m : EReal) < rightSlopeLim Pstar :=
        hmR.trans_le (by rw [compatRightLim_def, ← hPj]; exact iInf_le (rightSlopeLim ∘ P) j0)
      rcases lt_or_ge (limUnder (𝓝[>] 0) p) m with hm_P | hm_P
      · obtain ⟨ξ, hξ, hξ_d⟩ := exists_pos_deriv_eq_of_mem_Ioo hK hγc hAdm_star
          (EReal.coe_lt_coe_iff.mpr (hLimR ▸ hm_P)) hR_star
        have hpξ : p ξ = m := by
          have := EReal.coe_eq_coe_iff.mp hξ_d
          rwa [deriv_integral_odeSol hsm hcd hξ.ne'] at this
        have hξ_inv : (marginalInv Pstar (m : EReal)).toReal = ξ := by
          rw [← hpξ, hInv ξ hξ.ne']
        rw [hξ_inv, ← hpξ]
        exact etaPlus3_le_diag_of_pos hB hG hf2_int hp hFOli hx_mem hξ
      · rcases le_or_gt (limUnder (𝓝[<] 0) p) m with hm_M | hm_M
        · have h0_inv : (marginalInv Pstar (m : EReal)).toReal = 0 :=
            toReal_marginalInv_eq_zero_of_mem_Icc hK hγc hAdm_star ⟨hLimL ▸ hm_M, hLimR ▸ hm_P⟩
          rw [h0_inv]
          exact etaPlus3_zero_le_diag hB hG hf2_int hp hFOli hx_mem hm_P
        · obtain ⟨ξ, hξ, hξ_d⟩ := exists_neg_deriv_eq_of_mem_Ioo hK hγc hAdm_star hL_star
            (EReal.coe_lt_coe_iff.mpr (hLimL ▸ hm_M))
          have hpξ : p ξ = m := by
            have := EReal.coe_eq_coe_iff.mp hξ_d
            rwa [deriv_integral_odeSol hsm hcd hξ.ne] at this
          have hξ_inv : (marginalInv Pstar (m : EReal)).toReal = ξ := by
            rw [← hpξ, hInv ξ hξ.ne]
          rw [hξ_inv, ← hpξ]
          exact etaPlus3_le_diag_of_neg hB hG hf2_int hp hFOli hx_mem hξ
    · have hL1_lt_m : leftSlopeLim P1 < (m : EReal) :=
        leftSlopeLim_lt_deriv hK hγc hAdm_1 hx_mem.ne'
      have hl_star_ge : (m : EReal) ≤ leftSlopeLim Pstar := by
        have hmax : compatLeftLim P ≤ max (leftSlopeLim P1) (leftSlopeLim Pstar) := by
          rw [compatLeftLim_def]
          exact iSup_le fun k ↦ by
            dsimp only [P]; split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
        exact (le_max_iff.mp (hmL.trans hmax)).elim
          (fun h ↦ absurd hL1_lt_m (not_lt_of_ge h)) id
      have hl_bot : ⊥ < leftSlopeLim Pstar := (EReal.bot_lt_coe m).trans_le hl_star_ge
      have hl_top : leftSlopeLim Pstar < ⊤ :=
        (leftSlopeLim_lt_deriv hK hγc hAdm_star (by norm_num : (-1 : ℝ) ≠ 0)).trans
          (EReal.coe_lt_top _)
      have hl_coe : ((leftSlopeLim Pstar).toReal : EReal) = leftSlopeLim Pstar :=
        EReal.coe_toReal hl_top.ne hl_bot.ne'
      have hm_le_l : m ≤ (leftSlopeLim Pstar).toReal :=
        EReal.coe_le_coe_iff.mp (hl_coe.symm ▸ hl_star_ge)
      have h_all : ∀ y, x < nOfY y := fun y ↦ by
        by_contra! hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · have him : x ∈ (fun z ↦ optTradeHet K γc P z k0) ''
              {z | optTradeHet K γc P z k0 ≠ 0} :=
            ⟨y, show optTradeHet K γc P y k0 ≠ 0 from by
              change nOfY y ≠ 0; rw [heq]; exact hx_mem.ne', heq⟩
          rw [image_optTradeHet_tradeSet_eq_deriv hK hγc hcomp k0] at him
          simp only [k0, ↓reduceIte] at him
          exact absurd (him.2.1.trans_le hmL) (lt_irrefl _)
        · let n := optTradeHet K γc P y; let t := x - n k0
          have ht : 0 < t := sub_pos.mpr hlt
          let n' := Function.update (Function.update n k0 x) j0 (n j0 - t)
          have hsum_eq : ∑ j : Fin K, n' j = ∑ j : Fin K, n j := by
            rw [sum_update_gen (fun _ z ↦ z), Function.update_of_ne hj0_ne,
              sum_update_gen (fun _ z ↦ z)]; dsimp [t]; ring
          have hP_diff : ∑ j : Fin K, P j (n' j) - ∑ j : Fin K, P j (n j) =
              (P1 x - P1 (n k0)) - (Pstar (n j0) - Pstar (n j0 - t)) := by
            rw [sum_update_gen P, Function.update_of_ne hj0_ne, sum_update_gen P, hP0, hPj]; ring
          have hP1_lt : P1 x - P1 (n k0) < m * t := by
            have hsc := ((isAdmissible_two_le_iff hK hγc).mp hAdm_1).2
            have hs := hsc.slope_lt_deriv (mem_univ (n k0)) (mem_univ x) hlt
              (hAdm_1.isPriceSchedule.differentiableAt hx_mem.ne')
            rw [slope_def_field, div_lt_iff₀ ht] at hs; exact hs
          have hPs_ge : (leftSlopeLim Pstar).toReal * t ≤ Pstar (n j0) - Pstar (n j0 - t) := by
            have h1 := priceSchedule_le_sub_of_le_deriv hAdm_star.isPriceSchedule (fun c hc ↦
              EReal.coe_le_coe_iff.mp
                (hl_coe.symm ▸ (leftSlopeLim_lt_deriv hK hγc hAdm_star hc).le))
              (show n j0 - t ≤ n j0 by linarith)
            rwa [sub_sub_cancel] at h1
          have hpay_lt : clientPayoff K γc P y n < clientPayoff K γc P y n' := by
            have hcp : clientPayoff K γc P y n' - clientPayoff K γc P y n =
                (Pstar (n j0) - Pstar (n j0 - t)) - (P1 x - P1 (n k0)) := by
              simp only [clientPayoff_apply, hsum_eq]; linarith
            linarith [mul_le_mul_of_nonneg_right hm_le_l ht.le]
          exact absurd (isMaxOn_optTradeHet hK hγc hcomp y (mem_univ n')) (not_le_of_gt hpay_lt)
      have hint_eq : (∫ y, if 0 < x ∧ x < nOfY y then ((m - γd * x) - g y) * f y else 0) =
          (m - γd * x) * (∫ u, f u) - ∫ u, g u * f u := by
        rw [show (fun y ↦ if 0 < x ∧ x < nOfY y then ((m - γd * x) - g y) * f y else 0) =
            fun y ↦ (m - γd * x) * f y - g y * f y from funext fun y ↦ by
          simp only [h_all y, hx_mem, and_self, ↓reduceIte]; ring,
          integral_sub (hf_int.const_mul _) hgf_int, MeasureTheory.integral_const_mul]
      rw [hint_eq]
      have hf_nn : 0 ≤ ∫ u, f u := integral_nonneg fun u ↦ (hf_pos u).le
      have hcmp : (m - γd * x) * (∫ u, f u) - ∫ u, g u * f u ≤
          ((leftSlopeLim Pstar).toReal - γd * x) * (∫ u, f u) - ∫ u, g u * f u := by
        nlinarith
      rw [hLstar] at hcmp hl_bot
      exact hcmp.trans (etaPlus3_llim_le_diag hB hG hf2_int hp hFOli hx_mem hl_bot)

private lemma dealerPayoffOli_le_self_of_barrier_norm {K : ℕ} {γc γd : ℝ} {f g p P1 : ℝ → ℝ}
    {δ Cg Cf : ℝ} (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf)
    (hf_one : ∫ y, f y = 1) (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume)
    (hp : IsOligopolyODESol K γc γd f g p) (hFOli : AssFOli γc γd f g p)
    (hcomp : AreCompatible K γc (fun k : Fin K ↦
      if k.1 = 0 then P1 else fun n ↦ ∫ x in (0 : ℝ)..n, p x)) :
    let Pstar : ℝ → ℝ := fun n ↦ ∫ x in (0 : ℝ)..n, p x
    dealerPayoffOli K γc γd f g Pstar P1 ≤ dealerPayoffOli K γc γd f g Pstar Pstar := by
  intro Pstar
  rcases odeBarrierHypotheses_iff.mp hB with ⟨hK, hγc, _⟩
  have hG := assG_of_barrier hB
  have hMon := assMon_of_barrier hB hf_one hf2_int
  have hAdm_star := isAdmissible_integral_odeSol hK hγc hp
  have hAdm_1 : IsAdmissible K γc P1 := by
    simpa using (areCompatible_iff.mp hcomp).1 ⟨0, by omega⟩
  obtain ⟨hsm, hcd, _⟩ := isOligopolyODESol_iff.mp hp
  have hInv := (odeSol_integral_limits_and_marginalInv hK hγc hp).2.2.2.2
  obtain ⟨_, hdiag_neg_int, hdiag_pos_int, hpay_star⟩ := dealerPayoffOli_eq_fubini (γd := γd)
    hK hγc hG hMon hAdm_star hAdm_star rfl rfl
  obtain ⟨h1_neg_int, h1_pos_int, hpay_1⟩ :=
    fubini_split_of_compat (γd := γd) hK hγc hG hMon hAdm_1 hcomp
  have h_neg_congr : ∀ x ∈ Set.Iio (0 : ℝ),
      oliEtaMinus K γc γd f g Pstar x (deriv Pstar x) = etaMinus3 K γc γd f g x x (p x) :=
    fun x hx ↦ by
      have hne := (mem_Iio.mp hx).ne
      have hd : deriv Pstar x = p x := deriv_integral_odeSol hsm hcd hne
      have hy_eq : p x + γc * x + γc * ((K : ℝ) - 1) * x = p x + (K : ℝ) * γc * x := by ring
      dsimp only [Pstar] at hd ⊢
      rw [oliEtaMinus_apply, oliEffY_apply, hd, hInv x hne, etaMinus3_apply, effY3_diag, hy_eq]
  have h_pos_congr : ∀ x ∈ Set.Ioi (0 : ℝ),
      oliEtaPlus K γc γd f g Pstar x (deriv Pstar x) = etaPlus3 K γc γd f g x x (p x) :=
    fun x hx ↦ by
      have hne := (mem_Ioi.mp hx).ne'
      have hd : deriv Pstar x = p x := deriv_integral_odeSol hsm hcd hne
      have hy_eq : p x + γc * x + γc * ((K : ℝ) - 1) * x = p x + (K : ℝ) * γc * x := by ring
      dsimp only [Pstar] at hd ⊢
      rw [oliEtaPlus_apply, oliEffY_apply, hd, hInv x hne, etaPlus3_apply, effY3_diag, hy_eq]
  have hdiag_neg_int' : IntegrableOn (fun x ↦ etaMinus3 K γc γd f g x x (p x)) (Set.Iio 0) :=
    hdiag_neg_int.congr_fun h_neg_congr measurableSet_Iio
  have hdiag_pos_int' : IntegrableOn (fun x ↦ etaPlus3 K γc γd f g x x (p x)) (Set.Ioi 0) :=
    hdiag_pos_int.congr_fun h_pos_congr measurableSet_Ioi
  have hneg_le : (∫ x in Set.Iio 0, ∫ y, if optTradeHet K γc (fun k : Fin K ↦
        if k.1 = 0 then P1 else Pstar) y ⟨0, by omega⟩ < x ∧ x < 0
      then (g y - (deriv P1 x - γd * x)) * f y else 0) ≤
      ∫ x in Set.Iio 0, oliEtaMinus K γc γd f g Pstar x (deriv Pstar x) := by
    rw [setIntegral_congr_fun measurableSet_Iio h_neg_congr]
    exact setIntegral_mono_on h1_neg_int hdiag_neg_int' measurableSet_Iio
      (neg_integrand_le_etaMinus3_diag hB hf2_int hp hFOli hAdm_1 hcomp)
  have hpos_le : (∫ x in Set.Ioi 0, ∫ y, if 0 < x ∧ x < optTradeHet K γc (fun k : Fin K ↦
        if k.1 = 0 then P1 else Pstar) y ⟨0, by omega⟩
      then ((deriv P1 x - γd * x) - g y) * f y else 0) ≤
      ∫ x in Set.Ioi 0, oliEtaPlus K γc γd f g Pstar x (deriv Pstar x) := by
    rw [setIntegral_congr_fun measurableSet_Ioi h_pos_congr]
    exact setIntegral_mono_on h1_pos_int hdiag_pos_int' measurableSet_Ioi
      (pos_integrand_le_etaPlus3_diag hB hf2_int hp hFOli hAdm_1 hcomp)
  rw [hpay_1, hpay_star, EReal.coe_le_coe_iff]
  linarith

/-- **Global payoff dominance (`July26.tex:1120-1279`)**: under `ODEBarrierHypotheses`,
`y² f ∈ L¹`, and `AssFOli`, no compatible unilateral deviation `P₁` improves dealer 1's payoff
over `P_*(n) = ∫_0^n p(x) dx`. -/
theorem dealerPayoffOli_le_self_of_barrier {K : ℕ} {γc γd : ℝ} {f g p P1 : ℝ → ℝ}
    {δ Cg Cf : ℝ} (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) (hp : IsOligopolyODESol K γc γd f g p)
    (hFOli : AssFOli γc γd f g p)
    (hcomp : AreCompatible K γc (fun k : Fin K ↦
      if k.1 = 0 then P1 else fun n ↦ ∫ x in (0 : ℝ)..n, p x)) :
    let Pstar : ℝ → ℝ := fun n ↦ ∫ x in (0 : ℝ)..n, p x
    dealerPayoffOli K γc γd f g Pstar P1 ≤ dealerPayoffOli K γc γd f g Pstar Pstar := by
  obtain ⟨hc, hf1_one, hf1_sq, _, _, _, _, hB1, hp1, hFOli1⟩ := scale_barrier_props hB hf2_int
  have hle := dealerPayoffOli_le_self_of_barrier_norm hB1 hf1_one hf1_sq (hp1 hp) (hFOli1 hFOli)
    hcomp
  exact dealerPayoffOli_smul_pos_le (inv_pos.mpr hc) hle

end GlobalOptimality

end Papers.arxiv_2107_12094
