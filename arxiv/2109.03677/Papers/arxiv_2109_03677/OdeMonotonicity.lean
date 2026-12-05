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

public import Papers.arxiv_2109_03677.OdeCriticalAndZeros

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt

/-!
# Boundedness and Monotonicity of Self-Similar ODE Solutions (Lemmas `ln5`–`ln6`)

Formalization of Lemmas `ln5` and `ln6`: boundedness of $(\alpha, \tau, \eta)$ on half-intervals
with infinitely many zeros of $\tau$ ($c < 0$), and eventual monotonicity of $\alpha, \tau, \eta$
toward $\omega_{\pm}$ when $c \ge 0$ or when unbounded ($c < 0$).

## Main declarations

- `lem_ln5_left`, `lem_ln5_right`, `lem_ln5`, `lem_ln6`.

## Source correspondence & errata

- `Self_similar_cone2021.tex` Sec. 2 (`Lemma ln5`, `Lemma ln6`, lines 623–676).
- Errata: None (uses the repaired lightlike region `setC` with $\eta \ge 0$ from `OdeSystem.lean`).
-/

public section

open Filter Set Topology
open scoped Pointwise

namespace Papers.arxiv_2109_03677

/-! ### 1. Calculus, Sign, and Monotonicity Helpers -/

private lemma exists_mem_Ioo_nhdsGT {P : ℝ → Prop} {a b : ℝ} (hab : a < b)
    (h : ∀ᶠ x in 𝓝[>] a, P x) : ∃ t ∈ Ioo a b, P t :=
  let ⟨c, hc, hP⟩ := (nhdsGT_basis a).eventually_iff.mp h
  ⟨(a + min b c) / 2, ⟨by linarith [lt_min hab hc], by linarith [min_le_left b c, lt_min hab hc]⟩,
    hP ⟨by linarith [lt_min hab hc], by linarith [min_le_right b c, lt_min hab hc]⟩⟩

private lemma exists_mem_Ioo_nhdsLT {P : ℝ → Prop} {a b : ℝ} (hab : a < b)
    (h : ∀ᶠ x in 𝓝[<] b, P x) : ∃ t ∈ Ioo a b, P t :=
  let ⟨c, hc, hP⟩ := (nhdsLT_basis b).eventually_iff.mp h
  ⟨(max a c + b) / 2, ⟨by linarith [le_max_left a c, max_lt hab hc], by linarith [max_lt hab hc]⟩,
    hP ⟨by linarith [le_max_right a c, max_lt hab hc], by linarith [max_lt hab hc]⟩⟩

private lemma interior_max_of_endpoints {f : ℝ → ℝ} {a b t : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (ht : t ∈ Ioo a b) (ha : f a < f t) (hb : f b < f t) :
    ∃ m ∈ Ioo a b, IsLocalMax f m := by
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab.le⟩ hc
  have hft : f t ≤ f m := hmax ⟨ht.1.le, ht.2.le⟩
  have hoo : m ∈ Ioo a b :=
    ⟨lt_of_le_of_ne hm.1 (by rintro rfl; linarith), lt_of_le_of_ne hm.2 (by rintro rfl; linarith)⟩
  exact ⟨m, hoo, hmax.isLocalMax (mem_of_superset (Ioo_mem_nhds hoo.1 hoo.2) Ioo_subset_Icc_self)⟩

private lemma pos_of_continuousOn_ne_zero {f : ℝ → ℝ} {K : Set ℝ} (hK : K.OrdConnected)
    (hf : ContinuousOn f K) (hne : ∀ t ∈ K, f t ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ K) (hf₀ : 0 < f t₀) :
    ∀ t ∈ K, 0 < f t := fun t ht ↦ by
  by_contra hle; have hft := lt_of_le_of_ne (not_lt.mp hle) (hne t ht)
  rcases le_total t₀ t with h | h <;>
    [obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc' h (hf.mono (hK.out ht₀ ht)) ⟨hft.le, hf₀.le⟩;
     obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc h (hf.mono (hK.out ht ht₀)) ⟨hft.le, hf₀.le⟩] <;>
    exact hne z (by first | exact hK.out ht₀ ht hz | exact hK.out ht ht₀ hz) hfz

private lemma monotone_or_antitone_of_deriv_ne_zero {f f' : ℝ → ℝ} {K : Set ℝ}
    (hK : K.OrdConnected) (hf : ContinuousOn f K) (hd : ∀ t ∈ interior K, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (interior K)) (hne : ∀ t ∈ interior K, f' t ≠ 0) :
    MonotoneOn f K ∨ AntitoneOn f K := by
  by_cases hneK : (interior K).Nonempty
  · obtain ⟨t₀, ht₀⟩ := hneK; have hord := hK.convex.interior.ordConnected
    rcases lt_or_gt_of_ne (hne t₀ ht₀) with hneg | hpos
    · exact Or.inr (antitoneOn_of_hasDerivWithinAt_nonpos hK.convex hf
        (fun t ht ↦ (hd t ht).hasDerivWithinAt) fun t ht ↦ by
          linarith [show 0 < -f' t from pos_of_continuousOn_ne_zero hord hf'.neg
            (fun u hu ↦ neg_ne_zero.mpr (hne u hu)) ht₀ (neg_pos.mpr hneg) t ht])
    · exact Or.inl (monotoneOn_of_hasDerivWithinAt_nonneg hK.convex hf
        (fun t ht ↦ (hd t ht).hasDerivWithinAt)
        fun t ht ↦ (pos_of_continuousOn_ne_zero hord hf' hne ht₀ hpos t ht).le)
  · exact Or.inl (monotoneOn_of_hasDerivWithinAt_nonneg hK.convex hf
      (fun t ht ↦ (hd t ht).hasDerivWithinAt) fun t ht ↦ absurd ⟨t, ht⟩ hneK)

private lemma alpha_abs_le_of_tau_ne_zero {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hsol : IsSsSolOn a c ψ I) {p q x : ℝ} (hp : p ∈ I) (hq : q ∈ I) (hpq : p ≤ q)
    (hx : x ∈ Icc p q) (hno : ∀ t ∈ Ioo p q, (ψ t).2.1 ≠ 0) :
    |(ψ x).1| ≤ max |(ψ p).1| |(ψ q).1| := by
  have hsub := hsol.ordConnected.out hp hq
  have hbox : ∀ {u v w : ℝ}, u ≤ w → w ≤ v → |w| ≤ max |u| |v| := fun {u v w} hu hw ↦
    abs_le.mpr ⟨by linarith [neg_abs_le u, le_max_left |u| |v|],
      by linarith [le_abs_self v, le_max_right |u| |v|]⟩
  rcases monotone_or_antitone_of_deriv_ne_zero ordConnected_Icc
      ((continuous_fst.comp_continuousOn hsol.continuousOn).mono hsub)
      (fun t ht ↦ hasDerivAt_alpha hsol (hsub (interior_subset ht)))
      (((continuous_fst.comp continuous_snd).comp_continuousOn hsol.continuousOn).mono
        (interior_subset.trans hsub))
      (fun t ht ↦ by rw [interior_Icc] at ht; exact hno t ht) with hm | ha
  · exact hbox (hm ⟨le_rfl, hpq⟩ hx hx.1) (hm hx ⟨hpq, le_rfl⟩ hx.2)
  · rw [max_comm]; exact hbox (ha hx ⟨hpq, le_rfl⟩ hx.2) (ha ⟨le_rfl, hpq⟩ hx hx.1)

private lemma tau_max_on_Ioo_of_pos {a c : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    {p q : ℝ} (hp : p ∈ I) (hq : q ∈ I) (hpq : p < q)
    (hτp : (ψ p).2.1 = 0) (hτq : (ψ q).2.1 = 0) (hτ_pos : ∀ t ∈ Ioo p q, 0 < (ψ t).2.1) :
    ∃ m ∈ Ioo p q, deriv (fun t ↦ (ψ t).2.1) m = 0 ∧ 0 < (ψ m).2.1 ∧
      c + a * (ψ m).2.1 < 0 ∧ ∀ t ∈ Icc p q, (ψ t).2.1 ^ 2 ≤ (-c / a) ^ 2 := by
  have hsol := hmax.isSsSolOn; have hsub := hsol.ordConnected.out hp hq
  obtain ⟨m, hm, hm_max⟩ := isCompact_Icc.exists_isMaxOn ⟨p, left_mem_Icc.mpr hpq.le⟩
    (((continuous_fst.comp continuous_snd).comp_continuousOn hsol.continuousOn).mono hsub)
  have hm_pos : 0 < (ψ m).2.1 := (hτ_pos ((p + q) / 2) ⟨by linarith, by linarith⟩).trans_le
    (hm_max ⟨by linarith, by linarith⟩)
  have hoo : m ∈ Ioo p q :=
    ⟨lt_of_le_of_ne hm.1 (by rintro rfl; linarith), lt_of_le_of_ne hm.2 (by rintro rfl; linarith)⟩
  have hloc : IsLocalMax (fun t ↦ (ψ t).2.1) m :=
    hm_max.isLocalMax (mem_of_superset (Ioo_mem_nhds hoo.1 hoo.2) Ioo_subset_Icc_self)
  have hcab : c + a * (ψ m).2.1 < 0 := by
    nlinarith [(lem_ln3 ha hmax hnontriv (hsub hm) hloc.deriv_eq_zero).2.2.2.1.mp hloc]
  refine ⟨m, hoo, hloc.deriv_eq_zero, hm_pos, hcab, fun t ht ↦ ?_⟩
  have h0 : 0 ≤ (ψ t).2.1 := (eq_or_lt_of_le ht.1).elim (fun h ↦ h ▸ hτp.ge) fun hpt ↦
    (eq_or_lt_of_le ht.2).elim (fun h ↦ h ▸ hτq.ge) fun htq ↦ (hτ_pos t ⟨hpt, htq⟩).le
  have htm : (ψ t).2.1 ≤ (ψ m).2.1 := hm_max ht
  nlinarith [(le_div_iff₀ ha).mpr (by nlinarith : (ψ t).2.1 * a ≤ -c)]

private lemma norm_bdd_of_inv_alpha_eta {ψ : ℝ → ℝ × ℝ × ℝ} {I J : Set ℝ} (hJI : J ⊆ I)
    (hinv : ∀ s ∈ I, |ssInvariant (ψ s)| ≤ 1) {Mα Mη : ℝ}
    (hα : ∀ s ∈ J, |(ψ s).1| ≤ Mα) (hη : ∀ s ∈ J, |(ψ s).2.2| ≤ Mη) :
    ∃ M : ℝ, ∀ s ∈ J, ‖ψ s‖ ≤ M := by
  let A := max 0 Mα; let B := max 0 Mη; let Mτ := 1 + A + B
  have hA : 0 ≤ A := le_max_left _ _; have hB : 0 ≤ B := le_max_left _ _
  refine ⟨max A (max Mτ B), fun s hs ↦ ?_⟩
  have hi := (abs_le.mp (hinv s (hJI hs))).2; rw [ssInvariant_def] at hi
  have ha := (hα s hs).trans (le_max_right 0 Mα); have he := (hη s hs).trans (le_max_right 0 Mη)
  have hmul : -((ψ s).1 * (ψ s).2.2) ≤ A * B :=
    (neg_le_abs _).trans (abs_mul (ψ s).1 (ψ s).2.2 ▸ mul_le_mul ha he (abs_nonneg _) hA)
  have hsq : (ψ s).2.1 ^ 2 ≤ Mτ ^ 2 := by nlinarith [mul_nonneg hA hB]
  rw [sq_le_sq, abs_of_nonneg (by positivity : 0 ≤ Mτ)] at hsq
  simp only [Prod.norm_def, Real.norm_eq_abs]
  exact max_le (ha.trans (le_max_left _ _))
    ((max_le (hsq.trans (le_max_left _ _)) (he.trans (le_max_right _ _))).trans (le_max_right _ _))

private lemma bdd_setHC_of_lyapG_bdd {a c : ℝ} (hc : c < 0) {ψ : ℝ → ℝ × ℝ × ℝ}
    {I : Set ℝ} (hsol : IsSsSolOn a c ψ I) (hHC : ψ 0 ∈ setH ∪ setC) {J : Set ℝ}
    (hJI : J ⊆ I) (hg_bdd : ∃ U : ℝ, ∀ s ∈ J, lyapG c (ψ s) ≤ U) :
    ∃ M : ℝ, ∀ s ∈ J, ‖ψ s‖ ≤ M := by
  obtain ⟨U, hU⟩ := hg_bdd
  have hα : ∀ s ∈ J, (ψ s).1 ≤ 0 := fun s hs ↦ hHC.elim
    (fun hH ↦ (mem_setH_iff.mp (mem_setH_of_isSsSolOn hsol hH (hJI hs))).2.le)
    fun hC ↦ (mem_setC_iff.mp (mem_setC_of_isSsSolOn hsol hC (hJI hs))).2.2.1
  have hη : ∀ s ∈ J, 0 ≤ (ψ s).2.2 := fun s hs ↦ hHC.elim
    (fun hH ↦ (setH_eta_pos (mem_setH_of_isSsSolOn hsol hH (hJI hs))).le)
    fun hC ↦ (mem_setC_iff.mp (mem_setC_of_isSsSolOn hsol hC (hJI hs))).2.2.2
  refine norm_bdd_of_inv_alpha_eta hJI (fun s hs ↦ by
      rw [ssInvariant_eq_of_isSsSolOn hsol hs]
      exact hHC.elim (fun hH ↦ by rw [(mem_setH_iff.mp hH).1]; norm_num)
        (fun hC ↦ by rw [(mem_setC_iff.mp hC).2.1]; norm_num))
    (Mα := max 0 (U / (-c))) (Mη := max 0 U) (fun s hs ↦ ?_) (fun s hs ↦ ?_) <;>
    have hg := hU s hs <;> rw [lyapG_def] at hg
  · rw [abs_of_nonpos (hα s hs)]
    exact ((le_div_iff₀ (neg_pos.mpr hc)).mpr (by nlinarith [hη s hs])).trans (le_max_right _ _)
  · rw [abs_of_nonneg (hη s hs)]
    exact (show (ψ s).2.2 ≤ U by nlinarith [hα s hs]).trans (le_max_right _ _)

/-! ### 2. Boundedness From Infinitely Many Zeros of $\tau$ (Lemma `ln5`) -/

private lemma exists_seq_zeros_left {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    {sbar : ℝ} (hsbar : sbar ∈ I) (hinf : (I ∩ Iio sbar ∩ {s | (ψ s).2.1 = 0}).Infinite) :
    ∃ s : ℕ → ℝ, StrictAnti s ∧ (∀ n, s n ∈ I ∩ Iio sbar ∧ (ψ (s n)).2.1 = 0) ∧
      (∀ x ∈ I ∩ Iio sbar, ∃ n, s n < x) ∧ (∀ n t, t ∈ Ioo (s (n + 1)) (s n) → (ψ t).2.1 ≠ 0) ∧
      (∀ k t, t ∈ Ioo (s (2 * k + 1)) (s (2 * k)) → 0 < (ψ t).2.1) ∧
      (∀ k, IsLocalMax (fun t ↦ (ψ t).1) (s (2 * k))) ∧
      (∀ k, IsLocalMin (fun t ↦ (ψ t).1) (s (2 * k + 1))) := by
  classical
  have hsol := hmax.isSsSolOn; let τ : ℝ → ℝ := fun t ↦ (ψ t).2.1
  let Z := I ∩ Iio sbar ∩ {s | τ s = 0}
  have hcont_τ := (continuous_fst.comp continuous_snd).comp_continuousOn hsol.continuousOn
  have hτ_d : ∀ t ∈ I, HasDerivAt τ (deriv τ t) t :=
    fun _ ht ↦ (hasDerivAt_tau hsol ht).deriv ▸ hasDerivAt_tau hsol ht
  have hτ_nd := fun t ht ↦ deriv_tau_ne_zero_of_tau_eq_zero hsol hnontriv (s₀ := t) ht
  have hfin_Icc : ∀ {u v : ℝ}, u ∈ I → v ∈ I → (Icc u v ∩ {s | τ s = 0}).Finite :=
    fun hu hv ↦ finite_zeros_of_compact
      (fun s hs ↦ (hτ_d s (hsol.ordConnected.out hu hv hs)).differentiableAt)
      fun s hs ↦ hτ_nd s (hsol.ordConnected.out hu hv hs)
  have hprev : ∀ x ∈ Z, ∃ p ∈ Z, p < x ∧ ∀ t ∈ Ioo p x, τ t ≠ 0 := fun x hx ↦ by
    obtain ⟨y, hyZ, hy_not⟩ := (hinf.sdiff (hfin_Icc hx.1.1 hsbar)).nonempty
    have hyx : y < x := by by_contra hge; exact hy_not ⟨⟨not_lt.mp hge, hyZ.1.2.le⟩, hyZ.2⟩
    have hfin := hfin_Icc hyZ.1.1 hx.1.1; let F := hfin.toFinset.filter (· < x)
    have hyF : y ∈ F := Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr ⟨⟨le_rfl, hyx.le⟩, hyZ.2⟩, hyx⟩
    let p := F.max' ⟨y, hyF⟩; have hp := Finset.mem_filter.mp (Finset.max'_mem F ⟨y, hyF⟩)
    have hpm := hfin.mem_toFinset.mp hp.1
    exact ⟨p, ⟨⟨hsol.ordConnected.out hyZ.1.1 hx.1.1 hpm.1, hp.2.trans hx.1.2⟩, hpm.2⟩, hp.2,
      fun t ht hτt ↦ by linarith [Finset.le_max' F t (Finset.mem_filter.mpr
        ⟨hfin.mem_toFinset.mpr ⟨⟨hpm.1.1.trans ht.1.le, ht.2.le⟩, hτt⟩, ht.2⟩), ht.1]⟩
  choose prev hpm hplt hpno using hprev; obtain ⟨u₀, hu₀⟩ := hinf.nonempty
  let v : ℕ → {x // x ∈ Z} := Nat.rec ⟨u₀, hu₀⟩ fun _ x ↦ ⟨prev x.1 x.2, hpm x.1 x.2⟩
  let u := fun n ↦ (v n).1; have hu_mem := fun n ↦ (v n).2
  have hu_step : ∀ n, u (n + 1) < u n := fun n ↦ hplt (u n) (hu_mem n)
  have hu_anti := strictAnti_nat_of_succ_lt hu_step; have hu_no := fun n ↦ hpno (u n) (hu_mem n)
  have h_slope_gt : ∀ {σ : ℝ} (p q : ℝ), p ∈ I → τ p = 0 → p < q →
      (∀ t ∈ Ioo p q, 0 < σ * τ t) → 0 ≤ σ * deriv τ p := fun {σ} p q hp hτp hpq hpos ↦
    ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp ((hτ_d p hp).const_mul σ)).mono_left
      (nhdsGT_le_nhdsNE p)) (Filter.eventually_of_mem (Ioo_mem_nhdsGT hpq) fun t ht ↦ by
        rw [slope_def_field, hτp, mul_zero, sub_zero]
        exact (div_pos (hpos t ht) (sub_pos.mpr ht.1)).le)
  have hflip : ∀ (n : ℕ) (σ : ℝ), σ ^ 2 = 1 → (∀ t ∈ Ioo (u (n + 1)) (u n), 0 < σ * τ t) →
      ∀ t ∈ Ioo (u (n + 2)) (u (n + 1)), 0 < (-σ) * τ t := fun n σ hσ hpos ↦ by
    have hσ_ne : σ ≠ 0 := fun h ↦ by simp [h] at hσ
    have hq := (hu_mem (n + 1)).1.1; have hτq := (hu_mem (n + 1)).2
    have hd_pos := lt_of_le_of_ne (h_slope_gt _ (u n) hq hτq (hu_step n) hpos)
      (mul_ne_zero hσ_ne (hτ_nd _ hq hτq)).symm
    obtain ⟨t₀, ht₀, hsl⟩ := exists_mem_Ioo_nhdsLT (hu_step (n + 1))
      (((hasDerivAt_iff_tendsto_slope.mp ((hτ_d _ hq).const_mul σ)).mono_left
        (nhdsLT_le_nhdsNE _)).eventually (eventually_gt_nhds hd_pos))
    rw [slope_def_field, hτq, mul_zero, sub_zero] at hsl
    exact pos_of_continuousOn_ne_zero ordConnected_Ioo ((hcont_τ.mono (Ioo_subset_Icc_self.trans
      (hsol.ordConnected.out (hu_mem (n + 2)).1.1 hq))).const_mul (-σ))
      (fun r hr ↦ mul_ne_zero (neg_ne_zero.mpr hσ_ne) (hu_no (n + 1) r hr)) ht₀
      (by by_contra h0; exact hsl.not_ge (div_nonpos_of_nonneg_of_nonpos (by linarith)
        (sub_neg.mpr ht₀.2).le))
  let mid := (u 1 + u 0) / 2; have h10 : u 1 < u 0 := hu_step 0
  have hmid : mid ∈ Ioo (u 1) (u 0) := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  let shift : ℕ := if 0 < τ mid then 0 else 1; let s : ℕ → ℝ := fun n ↦ u (shift + n)
  have hs_anti : StrictAnti s := fun _ _ h ↦ hu_anti (Nat.add_lt_add_left h _)
  have hs_mem : ∀ n, s n ∈ I ∩ Iio sbar ∧ τ (s n) = 0 := fun n ↦ hu_mem (shift + n)
  have hs_alt : ∀ n t, t ∈ Ioo (s (n + 1)) (s n) → 0 < (-1 : ℝ) ^ n * τ t := by
    intro n; induction n with
    | zero =>
      have hpos0 : ∀ σ : ℝ, σ ≠ 0 → 0 < σ * τ mid → ∀ t ∈ Ioo (u 1) (u 0), 0 < σ * τ t :=
        fun σ hσ h0 ↦ pos_of_continuousOn_ne_zero ordConnected_Ioo ((hcont_τ.mono
          (Ioo_subset_Icc_self.trans (hsol.ordConnected.out (hu_mem 1).1.1
          (hu_mem 0).1.1))).const_mul σ) (fun r hr ↦ mul_ne_zero hσ (hu_no 0 r hr)) hmid h0
      rw [pow_zero]; dsimp [s, shift]; split_ifs with h
      · exact fun t ht ↦ by simpa using hpos0 1 one_ne_zero (by simpa using h) t ht
      · simpa using hflip 0 (-1) (by norm_num) (hpos0 (-1) (by norm_num)
          (by linarith [lt_of_le_of_ne (not_lt.mp h) (hu_no 0 mid hmid)]))
    | succ n ih =>
      rw [pow_succ', neg_one_mul]
      simpa [s, Nat.add_assoc] using hflip (shift + n) ((-1 : ℝ) ^ n)
        (by rw [← pow_mul, mul_comm, pow_mul]; norm_num) ih
  refine ⟨s, hs_anti, hs_mem, fun x hx ↦ ?_, fun n ↦ hu_no (shift + n),
    fun k t ht ↦ by simpa [pow_mul] using hs_alt (2 * k) t ht, fun k ↦ ?_, fun k ↦ ?_⟩
  · by_contra hnot; push Not at hnot
    exact (hfin_Icc hx.1 hsbar).not_infinite (Set.infinite_of_injective_forall_mem hs_anti.injective
      fun n ↦ ⟨⟨hnot n, (hs_mem n).1.2.le⟩, (hs_mem n).2⟩)
  · have hq := (hs_mem (2 * k)).1.1; have hτq : τ (s (2 * k)) = 0 := (hs_mem (2 * k)).2
    have hle : deriv τ (s (2 * k)) ≤ 0 := le_of_tendsto
      ((hasDerivAt_iff_tendsto_slope.mp (hτ_d _ hq)).mono_left (nhdsLT_le_nhdsNE _))
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT (hs_anti (show 2 * k < 2 * k + 1 by omega)))
        fun t ht ↦ by rw [slope_def_field, hτq, sub_zero]; exact (div_neg_of_pos_of_neg
          (by simpa [pow_mul] using hs_alt (2 * k) t ht) (sub_neg.mpr ht.2)).le)
    have hlt := lt_of_le_of_ne hle (hτ_nd _ hq hτq)
    rw [deriv_tau_eq hsol hq, show (ψ (s (2 * k))).2.1 = 0 from hτq, mul_zero, add_zero] at hlt
    exact (lem_ln1 hmax hnontriv hq (by rw [deriv_alpha_eq hsol hq]; exact hτq)).2.2.1.mpr hlt
  · have hp := (hs_mem (2 * k + 1)).1.1; have hτp : τ (s (2 * k + 1)) = 0 := (hs_mem (2 * k + 1)).2
    have hge := h_slope_gt (σ := 1) (s (2 * k + 1)) (s (2 * k)) hp hτp
      (hs_anti (show 2 * k < 2 * k + 1 by omega))
      fun t ht ↦ by simpa [pow_mul] using hs_alt (2 * k) t ht
    have hgt := lt_of_le_of_ne (by simpa using hge) (hτ_nd _ hp hτp).symm
    rw [deriv_tau_eq hsol hp, show (ψ (s (2 * k + 1))).2.1 = 0 from hτp, mul_zero, add_zero] at hgt
    exact (lem_ln1 hmax hnontriv hp (by rw [deriv_alpha_eq hsol hp]; exact hτp)).2.1.mpr hgt

private lemma setS_claim_alpha_eta {a c : ℝ} (ha : 0 < a) (hc : c < 0) {ψ : ℝ → ℝ × ℝ × ℝ}
    {I : Set ℝ} (hψ : IsSsSolOn a c ψ I) (hS : ψ 0 ∈ setS) {p q : ℝ} (hp : p ∈ I) (hq : q ∈ I)
    (hpq : p ≤ q) (hτp : (ψ p).2.1 = 0) (hτq : (ψ q).2.1 = 0) (hprod : 0 < (ψ p).1 * (ψ q).1) :
    (ψ p).1 ≤ (ψ q).1 ∧ (ψ q).2.2 ≤ (ψ p).2.2 := by
  have hg := antitoneOn_lyapG ha hψ hp hq hpq; simp only [lyapG_def] at hg
  have hpS := mem_setS_iff.mp (mem_setS_of_isSsSolOn hψ hS hp)
  have hqS := mem_setS_iff.mp (mem_setS_of_isSsSolOn hψ hS hq)
  rw [ssInvariant_def, hτp, sq, mul_zero, add_zero] at hpS
  rw [ssInvariant_def, hτq, sq, mul_zero, add_zero] at hqS
  have h1 := mul_nonneg (show 0 ≤ 2 * ((ψ p).1 * (ψ q).1) by linarith) (sub_nonneg.mpr hg)
  have hkey : 0 ≤ (2 * c * (ψ p).1 * (ψ q).1 - 1) * ((ψ p).1 - (ψ q).1) := by
    rw [show (2 * c * (ψ p).1 * (ψ q).1 - 1) * ((ψ p).1 - (ψ q).1) =
      2 * ((ψ p).1 * (ψ q).1) * ((c * (ψ p).1 + (ψ p).2.2) - (c * (ψ q).1 + (ψ q).2.2)) -
        (ψ q).1 * (2 * (ψ p).1 * (ψ p).2.2 - 1) +
        (ψ p).1 * (2 * (ψ q).1 * (ψ q).2.2 - 1) by ring, hpS, hqS]; linarith
  have hα : (ψ p).1 ≤ (ψ q).1 := by
    linarith [nonpos_of_mul_nonneg_right hkey (by nlinarith)]
  have hη : 0 ≤ 2 * ((ψ p).1 * (ψ q).1) * ((ψ p).2.2 - (ψ q).2.2) := by
    rw [show 2 * ((ψ p).1 * (ψ q).1) * ((ψ p).2.2 - (ψ q).2.2) = (ψ q).1 - (ψ p).1 +
      (ψ q).1 * (2 * (ψ p).1 * (ψ p).2.2 - 1) - (ψ p).1 * (2 * (ψ q).1 * (ψ q).2.2 - 1) by ring,
      hpS, hqS]; linarith
  exact ⟨hα, by linarith [nonneg_of_mul_nonneg_right hη (by linarith)]⟩

private lemma lyapG_le_of_crossing {a c : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    (hinv_ge : -1 ≤ ssInvariant (ψ 0)) {p q x : ℝ} (hp : p ∈ I) (hq : q ∈ I) (hx : x ∈ I)
    (hpq : p < q) (hqx : q ≤ x) (hτp : (ψ p).2.1 = 0) (hτq : (ψ q).2.1 = 0)
    (hτ_pos : ∀ t ∈ Ioo p q, 0 < (ψ t).2.1) {α₀ : ℝ} (hα₀ : α₀ < 0)
    (h1 : (ψ p).1 ≤ α₀) (h2 : α₀ ≤ (ψ q).1) :
    lyapG c (ψ x) ≤ c * α₀ + (1 + (-c / a) ^ 2) / (-2 * α₀) := by
  have hsol := hmax.isSsSolOn; have hsub := hsol.ordConnected.out hp hq
  obtain ⟨t, ht, hαt⟩ := intermediate_value_Icc hpq.le
    ((continuous_fst.comp_continuousOn hsol.continuousOn).mono hsub) ⟨h1, h2⟩
  obtain ⟨_, _, _, _, _, hτ_sq⟩ := tau_max_on_Ioo_of_pos ha hmax hnontriv hp hq hpq hτp hτq hτ_pos
  have hinv' := hinv_ge.trans (ssInvariant_eq_of_isSsSolOn hsol (hsub ht)).symm.le
  rw [ssInvariant_def, show (ψ t).1 = α₀ from hαt] at hinv'
  have hηt : (ψ t).2.2 ≤ (1 + (-c / a) ^ 2) / (-2 * α₀) :=
    (le_div_iff₀ (by linarith)).mpr (by linarith [hτ_sq t ht])
  have hg := antitoneOn_lyapG ha hsol (hsub ht) hx (ht.2.trans hqx)
  simp only [lyapG_def] at hg ⊢; rw [show (ψ t).1 = α₀ from hαt] at hg; linarith

private lemma alpha_bdd_of_seq_bdd {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hsol : IsSsSolOn a c ψ I) {sbar : ℝ} (hsbar : sbar ∈ I) {s : ℕ → ℝ} (hs_anti : StrictAnti s)
    (hs_mem : ∀ n, s n ∈ I ∩ Iio sbar ∧ (ψ (s n)).2.1 = 0)
    (hs_cof : ∀ x ∈ I ∩ Iio sbar, ∃ n, s n < x)
    (hs_no : ∀ n t, t ∈ Ioo (s (n + 1)) (s n) → (ψ t).2.1 ≠ 0)
    {M₀ : ℝ} (hseq : ∀ n, |(ψ (s n)).1| ≤ M₀) :
    ∃ Mα : ℝ, ∀ x ∈ I ∩ Iio sbar, |(ψ x).1| ≤ Mα := by
  classical
  obtain ⟨M₁, hM1⟩ := (isCompact_Icc.image_of_continuousOn
    ((continuous_fst.comp_continuousOn hsol.continuousOn).mono
      (hsol.ordConnected.out (hs_mem 0).1.1 hsbar)).abs).bddAbove
  refine ⟨max M₀ M₁, fun x hx ↦ ?_⟩
  by_cases hxs0 : s 0 ≤ x
  · exact (hM1 ⟨x, ⟨hxs0, hx.2.le⟩, rfl⟩).trans (le_max_right _ _)
  · have hfind := Nat.find_spec (hs_cof x hx)
    cases h_eq : Nat.find (hs_cof x hx) with
    | zero => exact absurd (h_eq ▸ hfind).le (by linarith)
    | succ m =>
      have hxm := not_lt.mp (Nat.find_min (hs_cof x hx) (by rw [h_eq]; exact Nat.lt_succ_self m))
      exact (alpha_abs_le_of_tau_ne_zero hsol (hs_mem (m + 1)).1.1 (hs_mem m).1.1
        (hs_anti (Nat.lt_succ_self m)).le ⟨(h_eq ▸ hfind).le, hxm⟩ (hs_no m)).trans
        ((max_le (hseq (m + 1)) (hseq m)).trans (le_max_left _ _))

private lemma lem_ln5_left_hc {a c : ℝ} (ha : 0 < a) (hc : c < 0) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I) (hHC : ψ 0 ∈ setH ∪ setC)
    {sbar : ℝ} (hsbar : sbar ∈ I) {s : ℕ → ℝ} (hs_anti : StrictAnti s)
    (hs_mem : ∀ n, s n ∈ I ∩ Iio sbar ∧ (ψ (s n)).2.1 = 0)
    (hs_cof : ∀ x ∈ I ∩ Iio sbar, ∃ n, s n < x)
    (hs_no : ∀ n t, t ∈ Ioo (s (n + 1)) (s n) → (ψ t).2.1 ≠ 0)
    (hs_pos : ∀ k t, t ∈ Ioo (s (2 * k + 1)) (s (2 * k)) → 0 < (ψ t).2.1)
    (hs_lmax : ∀ k, IsLocalMax (fun t ↦ (ψ t).1) (s (2 * k)))
    (hs_lmin : ∀ k, IsLocalMin (fun t ↦ (ψ t).1) (s (2 * k + 1))) :
    ∃ M : ℝ, ∀ s ∈ I ∩ Iio sbar, ‖ψ s‖ ≤ M := by
  have hsol := hmax.isSsSolOn
  have hinv_ge : -1 ≤ ssInvariant (ψ 0) := hHC.elim (fun hH ↦ (mem_setH_iff.mp hH).1.ge)
    fun hC ↦ by rw [(mem_setC_iff.mp hC).2.1]; norm_num
  have hα_le : ∀ t ∈ I, (ψ t).1 ≤ 0 := fun t ht ↦ hHC.elim
    (fun hH ↦ (mem_setH_iff.mp (mem_setH_of_isSsSolOn hsol hH ht)).2.le)
    fun hC ↦ (mem_setC_iff.mp (mem_setC_of_isSsSolOn hsol hC ht)).2.2.1
  have hMα_ex : ∃ Mα : ℝ, ∀ x ∈ I ∩ Iio sbar, |(ψ x).1| ≤ Mα := by
    have hcrit : ∀ j, deriv (fun t ↦ (ψ t).1) (s j) = 0 :=
      fun j ↦ by rw [deriv_alpha_eq hsol (hs_mem j).1.1, (hs_mem j).2]
    by_contra hnot; let α₀ := -Real.sqrt (1 / (-2 * c))
    have hα₀_neg : α₀ < 0 := neg_lt_zero.mpr (Real.sqrt_pos.mpr (div_pos one_pos (by linarith)))
    have hα₀_id : 2 * c * α₀ ^ 2 + 1 = 0 := by
      have hc0 := hc.ne; dsimp [α₀]
      rw [neg_sq, Real.sq_sqrt (div_nonneg zero_le_one (by linarith))]; field_simp; ring
    obtain ⟨k₀, hk₀⟩ : ∃ k₀, ∀ k ≥ k₀, (ψ (s (2 * k + 1))).1 < α₀ ∧ α₀ < (ψ (s (2 * k))).1 := by
      rcases hHC with hH | hC
      · refine ⟨0, fun k _ ↦ ⟨?_, ?_⟩⟩
        · have := ((lem_ln1 hmax hnontriv (hs_mem (2 * k + 1)).1.1
            (hcrit _)).2.2.2.2.1 hc hH).1.mp (hs_lmin k)
          nlinarith [hα_le _ (hs_mem (2 * k + 1)).1.1,
            show α₀ ^ 2 < (ψ (s (2 * k + 1))).1 ^ 2 by nlinarith]
        · have := ((lem_ln1 hmax hnontriv (hs_mem (2 * k)).1.1
            (hcrit _)).2.2.2.2.1 hc hH).2.mp (hs_lmax k)
          nlinarith [hα_le _ (hs_mem (2 * k)).1.1,
            show (ψ (s (2 * k))).1 ^ 2 < α₀ ^ 2 by nlinarith]
      · have hC_even : ∀ k, (ψ (s (2 * k))).1 = 0 := fun k ↦ ((lem_ln1 hmax hnontriv
          (hs_mem (2 * k)).1.1 (hcrit _)).2.2.2.2.2 hc hC).2.mp (hs_lmax k)
        have hC_odd : ∀ k, (ψ (s (2 * k + 1))).1 < 0 ∧ (ψ (s (2 * k + 1))).2.2 = 0 := fun k ↦ by
          have hα := ((lem_ln1 hmax hnontriv (hs_mem (2 * k + 1)).1.1
            (hcrit _)).2.2.2.2.2 hc hC).1.mp (hs_lmin k)
          have hinv := (mem_setC_iff.mp (mem_setC_of_isSsSolOn hsol hC
            (hs_mem (2 * k + 1)).1.1)).2.1
          rw [ssInvariant_def, (hs_mem (2 * k + 1)).2] at hinv
          exact ⟨hα, (mul_eq_zero.mp (by linarith)).resolve_left hα.ne⟩
        have hodd_mono : Antitone (fun k ↦ (ψ (s (2 * k + 1))).1) := antitone_nat_of_succ_le
          fun k ↦ by
            have hg := antitoneOn_lyapG ha hsol (hs_mem (2 * (k + 1) + 1)).1.1
              (hs_mem (2 * k + 1)).1.1 (hs_anti (by omega)).le
            simp only [lyapG_def] at hg; rw [(hC_odd (k + 1)).2, (hC_odd k).2] at hg; nlinarith
        obtain ⟨k₀, hk₀⟩ : ∃ k₀, (ψ (s (2 * k₀ + 1))).1 < α₀ := by
          by_contra hle; push Not at hle
          exact hnot (alpha_bdd_of_seq_bdd hsol hsbar hs_anti hs_mem hs_cof hs_no (M₀ := -α₀)
            fun n ↦ (Nat.even_or_odd n).elim
              (fun ⟨k, hk⟩ ↦ by subst hk; rw [← two_mul, hC_even k, abs_zero]; linarith)
              fun ⟨k, hk⟩ ↦ by subst hk; rw [abs_of_neg (hC_odd k).1]; linarith [hle k])
        exact ⟨k₀, fun k hk ↦ ⟨(hodd_mono hk).trans_lt hk₀, by rw [hC_even k]; exact hα₀_neg⟩⟩
    obtain ⟨M, hM⟩ := bdd_setHC_of_lyapG_bdd hc hsol hHC (J := I ∩ Iio sbar) (fun _ h ↦ h.1)
      ⟨c * α₀ + (1 + (-c / a) ^ 2) / (-2 * α₀), fun x hx ↦ by
        obtain ⟨n, hnx⟩ := hs_cof x hx; let k := max k₀ n
        exact lyapG_le_of_crossing ha hmax hnontriv hinv_ge (hs_mem (2 * k + 1)).1.1
          (hs_mem (2 * k)).1.1 hx.1 (hs_anti (by omega))
          ((hs_anti.antitone (by omega : n ≤ 2 * k)).trans hnx.le) (hs_mem (2 * k + 1)).2
          (hs_mem (2 * k)).2 (hs_pos k) hα₀_neg (hk₀ k (le_max_left _ _)).1.le
          (hk₀ k (le_max_left _ _)).2.le⟩
    exact hnot ⟨M, fun x hx ↦ (Real.norm_eq_abs (ψ x).1 ▸ norm_fst_le (ψ x)).trans (hM x hx)⟩
  obtain ⟨Mα, hMα⟩ := hMα_ex; let K := (-c) * (1 + (-c / a) ^ 2) / 2
  refine bdd_setHC_of_lyapG_bdd hc hsol hHC (J := I ∩ Iio sbar) (fun _ h ↦ h.1)
    ⟨(-c) * Mα + (1 + K), fun x hx ↦ ?_⟩
  obtain ⟨n, hnx⟩ := hs_cof x hx
  obtain ⟨m, hm_oo, hm_crit, hm_pos, hm_cab, hτ_sq⟩ := tau_max_on_Ioo_of_pos ha hmax hnontriv
    (hs_mem (2 * n + 1)).1.1 (hs_mem (2 * n)).1.1 (hs_anti (by omega)) (hs_mem (2 * n + 1)).2
    (hs_mem (2 * n)).2 (hs_pos n)
  have hmI := hsol.ordConnected.out (hs_mem (2 * n + 1)).1.1 (hs_mem (2 * n)).1.1
    ⟨hm_oo.1.le, hm_oo.2.le⟩
  have hηm_le_sq : (ψ m).2.2 ^ 2 ≤ -(c + a * (ψ m).2.1) * (1 + (ψ m).2.1 ^ 2) / 2 := by
    rcases hHC with hH | hC <;>
      [obtain ⟨_, hnovo⟩ := lem_novo_setH hsol hH hmI;
       obtain ⟨_, hnovo⟩ := lem_novo_setC hsol hC hmI] <;>
      rw [hm_crit, mul_zero, add_zero] at hnovo <;> nlinarith
  have hmul := mul_le_mul (show -(c + a * (ψ m).2.1) ≤ -c by nlinarith [ha, hm_pos])
    (by linarith [hτ_sq m ⟨hm_oo.1.le, hm_oo.2.le⟩] : 1 + (ψ m).2.1 ^ 2 ≤ 1 + (-c / a) ^ 2)
    (by positivity) (by linarith)
  have hηm_le : (ψ m).2.2 ≤ 1 + K := by dsimp [K]; nlinarith [sq_nonneg ((ψ m).2.2 - 1 / 2)]
  have hαm_le : c * (ψ m).1 ≤ (-c) * Mα := by
    have := abs_le.mp (hMα m ⟨hmI, hm_oo.2.trans (hs_mem (2 * n)).1.2⟩); nlinarith [hc, hα_le m hmI]
  have hg := antitoneOn_lyapG ha hsol hmI hx.1
    (hm_oo.2.le.trans ((hs_anti.antitone (by omega : n ≤ 2 * n)).trans hnx.le))
  simp only [lyapG_def] at hg ⊢; linarith

/-- **Lemma `ln5` (left half-interval)**: when $c < 0$ and $\tau$ has infinitely many zeros in
$I \cap (-\infty, \bar{s})$, the solution $\psi$ is bounded on $I \cap (-\infty, \bar{s})$. -/
theorem lem_ln5_left {a c : ℝ} (ha : 0 < a) (hc : c < 0) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    (h0 : ψ 0 ∈ setH ∪ setC ∪ setS) {sbar : ℝ} (hsbar : sbar ∈ I)
    (hinf : (I ∩ Iio sbar ∩ {s | (ψ s).2.1 = 0}).Infinite) :
    ∃ M : ℝ, ∀ s ∈ I ∩ Iio sbar, ‖ψ s‖ ≤ M := by
  have hsol := hmax.isSsSolOn
  obtain ⟨s, hs_anti, hs_mem, hs_cof, hs_no, hs_pos, hs_lmax, hs_lmin⟩ :=
    exists_seq_zeros_left hmax hnontriv hsbar hinf
  rcases h0 with hHC | hS
  · exact lem_ln5_left_hc ha hc hmax hnontriv hHC hsbar hs_anti hs_mem hs_cof hs_no hs_pos
      hs_lmax hs_lmin
  · have hinv_ge : -1 ≤ ssInvariant (ψ 0) := by rw [mem_setS_iff.mp hS]; norm_num
    have hsign_S : ∀ r ∈ I, (ψ r).2.1 = 0 →
        (IsLocalMax (fun t ↦ (ψ t).1) r → 0 < (ψ r).1 ∧ 0 < (ψ r).2.2) ∧
        (IsLocalMin (fun t ↦ (ψ t).1) r → (ψ r).1 < 0 ∧ (ψ r).2.2 < 0) := fun r hr hτr ↦ by
      have hln1 := lem_ln1 hmax hnontriv hr (by rw [deriv_alpha_eq hsol hr, hτr])
      have hrS := mem_setS_iff.mp (mem_setS_of_isSsSolOn hsol hS hr)
      rw [ssInvariant_def, hτr, sq, mul_zero, add_zero] at hrS
      have hid : 2 * (ψ r).1 * (c * (ψ r).1 - (ψ r).2.2) < 0 := by nlinarith [sq_nonneg (ψ r).1]
      exact ⟨fun h ↦ by have := hln1.2.2.1.mp h; constructor <;> nlinarith,
        fun h ↦ by have := hln1.2.1.mp h; constructor <;> nlinarith⟩
    have hpos_all := fun k ↦ (hsign_S _ (hs_mem (2 * k)).1.1 (hs_mem (2 * k)).2).1 (hs_lmax k)
    have hneg_all := fun k ↦
      (hsign_S _ (hs_mem (2 * k + 1)).1.1 (hs_mem (2 * k + 1)).2).2 (hs_lmin k)
    have heven_le : ∀ k, (ψ (s (2 * k))).1 ≤ (ψ (s 0)).1 := fun k ↦
      (setS_claim_alpha_eta ha hc hsol hS (hs_mem (2 * k)).1.1 (hs_mem 0).1.1
        (hs_anti.antitone (Nat.zero_le _)) (hs_mem (2 * k)).2 (hs_mem 0).2
        (mul_pos (hpos_all k).1 (hpos_all 0).1)).1
    have hodd_le : ∀ k, (ψ (s (2 * k + 1))).1 ≤ (ψ (s 1)).1 ∧
        (ψ (s 1)).2.2 ≤ (ψ (s (2 * k + 1))).2.2 := fun k ↦
      setS_claim_alpha_eta ha hc hsol hS (hs_mem (2 * k + 1)).1.1 (hs_mem 1).1.1
        (hs_anti.antitone (by omega)) (hs_mem (2 * k + 1)).2 (hs_mem 1).2
        (mul_pos_of_neg_of_neg (hneg_all k).1 (hneg_all 0).1)
    let U₁ := c * (ψ (s 1)).1 + (1 + (-c / a) ^ 2) / (-2 * (ψ (s 1)).1)
    let Mg := max |lyapG c (ψ sbar)| |U₁|
    have hg_abs : ∀ x ∈ I ∩ Iio sbar, |lyapG c (ψ x)| ≤ Mg := fun x hx ↦ by
      obtain ⟨n, hnx⟩ := hs_cof x hx
      have h1 : lyapG c (ψ sbar) ≤ lyapG c (ψ x) := antitoneOn_lyapG ha hsol hx.1 hsbar hx.2.le
      have h2 := lyapG_le_of_crossing ha hmax hnontriv hinv_ge (hs_mem (2 * n + 1)).1.1
        (hs_mem (2 * n)).1.1 hx.1 (hs_anti (by omega)) ((hs_anti.antitone (by omega :
          n ≤ 2 * n)).trans hnx.le) (hs_mem (2 * n + 1)).2 (hs_mem (2 * n)).2 (hs_pos n)
        (hneg_all 0).1 (hodd_le n).1 ((hneg_all 0).1.le.trans (hpos_all n).1.le)
      refine abs_le.mpr ⟨?_, ?_⟩
      · linarith [neg_abs_le (lyapG c (ψ sbar)), le_max_left |lyapG c (ψ sbar)| |U₁|]
      · linarith [le_abs_self U₁, le_max_right |lyapG c (ψ sbar)| |U₁|]
    obtain ⟨Mα, hMα⟩ := alpha_bdd_of_seq_bdd hsol hsbar hs_anti hs_mem hs_cof hs_no
      (M₀ := max (ψ (s 0)).1 ((Mg - (ψ (s 1)).2.2) / (-c))) fun n ↦ (Nat.even_or_odd n).elim
        (fun ⟨k, hk⟩ ↦ by subst hk; rw [← two_mul, abs_of_pos (hpos_all k).1]
                          exact (heven_le k).trans (le_max_left _ _))
        fun ⟨k, hk⟩ ↦ by
          have hg := (abs_le.mp (by simpa [lyapG_def] using hg_abs _ (hs_mem (2 * k + 1)).1)).2
          rw [hk, abs_of_neg (hneg_all k).1]
          exact ((le_div_iff₀ (neg_pos.mpr hc)).mpr (by linarith [(hodd_le k).2])).trans
            (le_max_right _ _)
    exact norm_bdd_of_inv_alpha_eta (fun _ h ↦ h.1)
      (fun s hs ↦ by rw [mem_setS_iff.mp (mem_setS_of_isSsSolOn hsol hS hs)]; norm_num)
      hMα (Mη := Mg + (-c) * Mα) fun x hx ↦ by
        have hg := abs_le.mp (by simpa [lyapG_def] using hg_abs x hx)
        have hα := abs_le.mp (hMα x hx); rw [abs_le]; constructor <;> nlinarith

private def revSsSol (ψ : ℝ → ℝ × ℝ × ℝ) (s : ℝ) : ℝ × ℝ × ℝ :=
  (-(ψ (-s)).1, (ψ (-s)).2.1, -(ψ (-s)).2.2)

private lemma isSsSolOn_rev {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hsol : IsSsSolOn a c ψ I) : IsSsSolOn a c (revSsSol ψ) (Neg.neg ⁻¹' I) := by
  rw [isSsSolOn_iff]
  refine ⟨hsol.isOpen.preimage continuous_neg,
    ⟨fun _ h1 _ h2 _ h ↦ hsol.ordConnected.out h2 h1 ⟨neg_le_neg h.2, neg_le_neg h.1⟩⟩,
    by simpa using hsol.zero_mem, fun s hs ↦ (((hasDerivAt_alpha hsol hs).scomp s
      (hasDerivAt_neg s)).neg.congr_deriv (by simp only [revSsSol, ssVecField_fst]; ring)).prodMk
      ((((hasDerivAt_tau hsol hs).scomp s (hasDerivAt_neg s)).congr_deriv
        (by simp only [revSsSol, ssVecField_snd_fst]; ring)).prodMk
      (((hasDerivAt_eta hsol hs).scomp s (hasDerivAt_neg s)).neg.congr_deriv
        (by simp only [revSsSol, ssVecField_snd_snd]; ring)))⟩

private lemma isMaximalSsSol_rev {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) : IsMaximalSsSol a c (revSsSol ψ) (Neg.neg ⁻¹' I) := by
  let J : Set ℝ := Neg.neg ⁻¹' I
  have hnorm : ∀ s, ‖revSsSol ψ s‖ = ‖ψ (-s)‖ :=
    fun s ↦ by simp [revSsSol, Prod.norm_def, Real.norm_eq_abs]
  rw [isMaximalSsSol_iff]
  refine ⟨isSsSolOn_rev hmax.isSsSolOn, fun K δ hδ hδ0 ↦ ?_, fun ⟨B, hB⟩ ↦ ?_, fun ⟨B, hB⟩ ↦ ?_⟩
  · obtain ⟨hsub, heq⟩ := hmax.maximal (isSsSolOn_rev hδ) (by
      simpa [revSsSol] using congrArg (fun p : ℝ × ℝ × ℝ ↦ (-p.1, p.2.1, -p.2.2)) hδ0)
    exact ⟨fun s hs ↦ hsub (by simpa using hs), fun s hs ↦ by
      simpa [revSsSol] using congrArg (fun p : ℝ × ℝ × ℝ ↦ (-p.1, p.2.1, -p.2.2))
        (heq (show -s ∈ Neg.neg ⁻¹' K by simpa using hs))⟩
  · have hI : BddBelow I := ⟨-B, fun t ht ↦ by linarith [hB (show -t ∈ J by simpa [J] using ht)]⟩
    rw [show sSup J = -sInf I by rw [show J = -I from rfl, Real.sSup_neg]]
    exact ((hmax.tendsto_norm_nhdsGT hI).comp (by simpa using
      (tendsto_neg_nhdsLT : Tendsto Neg.neg (𝓝[<] (-sInf I)) _))).congr fun s ↦ (hnorm s).symm
  · have hI : BddAbove I := ⟨-B, fun t ht ↦ by linarith [hB (show -t ∈ J by simpa [J] using ht)]⟩
    rw [show sInf J = -sSup I by rw [show J = -I from rfl, Real.sInf_neg]]
    exact ((hmax.tendsto_norm_nhdsLT hI).comp tendsto_neg_nhdsGT_neg).congr fun s ↦ (hnorm s).symm

private lemma isTrivialSsSol_rev_iff {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} :
    IsTrivialSsSol (revSsSol ψ) (Neg.neg ⁻¹' I) ↔ IsTrivialSsSol ψ I := by
  rw [isTrivialSsSol_iff, isTrivialSsSol_iff]
  exact ⟨fun ⟨b, hb⟩ ↦ ⟨b, fun s hs ↦ by simpa [revSsSol] using hb (-s) (by simpa using hs)⟩,
    fun ⟨b, hb⟩ ↦ ⟨b, fun s hs ↦ hb (-s) hs⟩⟩

/-- **Lemma `ln5` (right half-interval)**: when $c < 0$ and $\tau$ has infinitely many zeros in
$I \cap (\bar{s}, \infty)$, the solution $\psi$ is bounded on $I \cap (\bar{s}, \infty)$. -/
theorem lem_ln5_right {a c : ℝ} (ha : 0 < a) (hc : c < 0) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    (h0 : ψ 0 ∈ setH ∪ setC ∪ setS) {sbar : ℝ} (hsbar : sbar ∈ I)
    (hinf : (I ∩ Ioi sbar ∩ {s | (ψ s).2.1 = 0}).Infinite) :
    ∃ M : ℝ, ∀ s ∈ I ∩ Ioi sbar, ‖ψ s‖ ≤ M := by
  have hsol := hmax.isSsSolOn
  rcases h0 with hHC | hS
  · exact bdd_setHC_of_lyapG_bdd hc hsol hHC (J := I ∩ Ioi sbar) (fun _ h ↦ h.1)
      ⟨lyapG c (ψ sbar), fun _ hs ↦ antitoneOn_lyapG ha hsol hsbar hs.1 hs.2.le⟩
  · have hS' : revSsSol ψ 0 ∈ setS := by simpa [revSsSol, mem_setS_iff, ssInvariant_def] using hS
    have hinf' : (Neg.neg ⁻¹' I ∩ Iio (-sbar) ∩ {s | (revSsSol ψ s).2.1 = 0}).Infinite := by
      refine (hinf.image neg_injective.injOn).mono ?_; rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨by simpa using hx.1.1, neg_lt_neg hx.1.2⟩, by simpa [revSsSol] using hx.2⟩
    obtain ⟨M, hM⟩ := lem_ln5_left ha hc (isMaximalSsSol_rev hmax)
      (isTrivialSsSol_rev_iff.not.mpr hnontriv) (Or.inr hS') (by simpa using hsbar) hinf'
    exact ⟨M, fun s hs ↦ by
      simpa [revSsSol, Prod.norm_def, Real.norm_eq_abs] using
        hM (-s) ⟨by simpa using hs.1, neg_lt_neg hs.2⟩⟩

/-- **Lemma `ln5`** (`\label{ln5}`): if $c < 0$ and $\tau$ has infinitely many zeros on
$(\omega_-, \bar{s})$ (resp. $(\bar{s}, \omega_+)$), then $\psi = (\alpha, \tau, \eta)$ is
bounded on $(\omega_-, \bar{s})$ (resp. $(\bar{s}, \omega_+)$). -/
theorem lem_ln5 {a c : ℝ} (ha : 0 < a) (hc : c < 0) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    (h0 : ψ 0 ∈ setH ∪ setC ∪ setS) {sbar : ℝ} (hsbar : sbar ∈ I) :
    ((I ∩ Iio sbar ∩ {s | (ψ s).2.1 = 0}).Infinite → ∃ M : ℝ, ∀ s ∈ I ∩ Iio sbar, ‖ψ s‖ ≤ M) ∧
    ((I ∩ Ioi sbar ∩ {s | (ψ s).2.1 = 0}).Infinite → ∃ M : ℝ, ∀ s ∈ I ∩ Ioi sbar, ‖ψ s‖ ≤ M) :=
  ⟨lem_ln5_left ha hc hmax hnontriv h0 hsbar, lem_ln5_right ha hc hmax hnontriv h0 hsbar⟩

/-! ### 3. Eventual Monotonicity of $\alpha$, $\tau$, and $\eta$ (Lemma `ln6`) -/

private lemma atMostOne_crit_tau_of_no_zeros {a c : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ}
    {I J : Set ℝ} (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    (hJ : J.OrdConnected) (hJI : J ⊆ I)
    (hno : ∀ t ∈ J, (ψ t).2.1 ≠ 0 ∧ c + a * (ψ t).2.1 ≠ 0) :
    ∀ x ∈ J, ∀ y ∈ J, deriv (fun t ↦ (ψ t).2.1) x = 0 →
      deriv (fun t ↦ (ψ t).2.1) y = 0 → x = y := by
  have hsol := hmax.isSsSolOn
  have hcont_τ := (continuous_fst.comp continuous_snd).comp_continuousOn hsol.continuousOn
  let p : ℝ → ℝ := fun t ↦ (c + a * (ψ t).2.1) * (ψ t).2.1
  have hcont_p : ContinuousOn p J :=
    (continuousOn_const.add (continuousOn_const.mul (hcont_τ.mono hJI))).mul (hcont_τ.mono hJI)
  have hne_p : ∀ t ∈ J, p t ≠ 0 := fun t ht ↦ mul_ne_zero (hno t ht).2 (hno t ht).1
  intro x hx y hy hdx hdy; by_contra hxy; wlog hlt : x < y generalizing x y
  · exact this y hy x hx hdy hdx (Ne.symm hxy) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hxy))
  have hd2_tau : ∀ z ∈ J, deriv (fun t ↦ (ψ t).2.1) z = 0 →
      HasDerivAt (deriv (fun t ↦ (ψ t).2.1)) (2 * p z) z := fun z hz hdz ↦
    (hasDerivAt2_tau hsol (hJI hz)).congr_deriv (by
      dsimp [p]; rw [← deriv_tau_eq hsol (hJI hz), hdz, mul_zero, zero_add]; ring)
  have hfind_max : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc x y) → (∀ᶠ t in 𝓝[≠] x, g x < g t) →
      (∀ᶠ t in 𝓝[≠] y, g y < g t) → ∃ m ∈ Ioo x y, IsLocalMax g m := fun {g} hg hgx hgy ↦
    (le_total (g x) (g y)).elim
      (fun hle ↦ let ⟨t, ht, hyt⟩ := exists_mem_Ioo_nhdsLT hlt ((nhdsLT_le_nhdsNE y) hgy)
        interior_max_of_endpoints hlt hg ht (hle.trans_lt hyt) hyt)
      fun hle ↦ let ⟨t, ht, hxt⟩ := exists_mem_Ioo_nhdsGT hlt ((nhdsGT_le_nhdsNE x) hgx)
        interior_max_of_endpoints hlt hg ht hxt (hle.trans_lt hxt)
  rcases lt_or_gt_of_ne (hne_p x hx) with hneg | hpos
  · have hneg_all : ∀ z ∈ J, p z < 0 := fun z hz ↦ neg_pos.mp (pos_of_continuousOn_ne_zero hJ
      hcont_p.neg (fun u hu ↦ neg_ne_zero.mpr (hne_p u hu)) hx (neg_pos.mpr hneg) z hz)
    have hs := fun z hz hdz ↦ strictLocalMax_of_hasDerivAt2_neg (hasDerivAt_tau hsol
      (hJI hz)).continuousAt hdz (hd2_tau z hz hdz) (by linarith [hneg_all z hz])
    obtain ⟨m, hm, hm_loc⟩ := hfind_max (hcont_τ.mono ((hJ.out hx hy).trans hJI)).neg
      ((hs x hx hdx).mono fun _ h ↦ by simpa using h)
      ((hs y hy hdy).mono fun _ h ↦ by simpa using h)
    have hmJ := hJ.out hx hy ⟨hm.1.le, hm.2.le⟩
    have hm_min : IsLocalMin (fun t ↦ (ψ t).2.1) m := by simpa using hm_loc.neg
    have := (lem_ln3 ha hmax hnontriv (hJI hmJ) hm_min.deriv_eq_zero).2.2.1.mp hm_min
    have hpm := hneg_all m hmJ; dsimp [p] at hpm; linarith
  · have hpos_all := pos_of_continuousOn_ne_zero hJ hcont_p hne_p hx hpos
    have hs := fun z hz hdz ↦ strictLocalMin_of_hasDerivAt2_pos (hasDerivAt_tau hsol
      (hJI hz)).continuousAt hdz (hd2_tau z hz hdz) (by linarith [hpos_all z hz])
    obtain ⟨m, hm, hm_loc⟩ :=
      hfind_max (hcont_τ.mono ((hJ.out hx hy).trans hJI)) (hs x hx hdx) (hs y hy hdy)
    have hmJ := hJ.out hx hy ⟨hm.1.le, hm.2.le⟩
    have := (lem_ln3 ha hmax hnontriv (hJI hmJ) hm_loc.deriv_eq_zero).2.2.2.1.mp hm_loc
    have hpm := hpos_all m hmJ; dsimp [p] at hpm; linarith

private abbrev Mono3 (ψ : ℝ → ℝ × ℝ × ℝ) (J : Set ℝ) : Prop :=
  (MonotoneOn (fun t ↦ (ψ t).1) J ∨ AntitoneOn (fun t ↦ (ψ t).1) J) ∧
  (MonotoneOn (fun t ↦ (ψ t).2.1) J ∨ AntitoneOn (fun t ↦ (ψ t).2.1) J) ∧
  (MonotoneOn (fun t ↦ (ψ t).2.2) J ∨ AntitoneOn (fun t ↦ (ψ t).2.2) J)

private lemma monotone3_of_no_zeros_and_crit {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I J : Set ℝ}
    (hsol : IsSsSolOn a c ψ I) (hJ_open : IsOpen J) (hJ_ord : J.OrdConnected) (hJI : J ⊆ I)
    (hno : ∀ t ∈ J, (ψ t).2.1 ≠ 0 ∧ c + a * (ψ t).2.1 ≠ 0)
    (hno_τ' : ∀ t ∈ J, deriv (fun r ↦ (ψ r).2.1) t ≠ 0) : Mono3 ψ J := by
  have hα := (continuous_fst.comp_continuousOn hsol.continuousOn).mono hJI
  have hτ := ((continuous_fst.comp continuous_snd).comp_continuousOn hsol.continuousOn).mono hJI
  have hη := ((continuous_snd.comp continuous_snd).comp_continuousOn hsol.continuousOn).mono hJI
  have hint := hJ_open.interior_eq
  exact ⟨monotone_or_antitone_of_deriv_ne_zero hJ_ord hα (fun t ht ↦ hasDerivAt_alpha hsol
      (hJI (hint ▸ ht))) (hτ.mono interior_subset) (fun t ht ↦ (hno t (hint ▸ ht)).1),
    monotone_or_antitone_of_deriv_ne_zero hJ_ord hτ (fun t ht ↦ hasDerivAt_tau hsol
      (hJI (hint ▸ ht))) (((continuousOn_const.add (continuousOn_const.mul hτ)).mul hα).sub hη
      |>.mono interior_subset) (fun t ht ↦ by
        rw [← deriv_tau_eq hsol (hJI (hint ▸ ht))]; exact hno_τ' t (hint ▸ ht)),
    monotone_or_antitone_of_deriv_ne_zero hJ_ord hη (fun t ht ↦ hasDerivAt_eta hsol
      (hJI (hint ▸ ht))) (((continuousOn_const.add (continuousOn_const.mul hτ)).neg.mul hτ).mono
      interior_subset) (fun t ht ↦
        mul_ne_zero (neg_ne_zero.mpr (hno t (hint ▸ ht)).2) (hno t (hint ▸ ht)).1)⟩

private lemma exists_avoid_left {I S : Set ℝ} (hI : IsOpen I) (hS_sub : S ⊆ I) (hS_fin : S.Finite)
    {b : ℝ} (hb : b ∈ I) : ∃ u ∈ I ∩ Iio b, ∀ t ∈ I ∩ Iio u, t ∉ S := by
  classical
  let F := insert b hS_fin.toFinset
  have hpI : F.min' (Finset.insert_nonempty _ _) ∈ I :=
    (Finset.mem_insert.mp (Finset.min'_mem F _)).elim (fun h ↦ by rw [h]; exact hb)
      fun h ↦ hS_sub (hS_fin.mem_toFinset.mp h)
  obtain ⟨u, hu, huI⟩ := exists_mem_Ioo_nhdsLT
    (sub_one_lt (F.min' (Finset.insert_nonempty _ _))) (nhdsWithin_le_nhds (hI.mem_nhds hpI))
  exact ⟨u, ⟨huI, hu.2.trans_le (Finset.min'_le F b (Finset.mem_insert_self _ _))⟩,
    fun t ht htS ↦ absurd (ht.2.trans hu.2) (not_lt.mpr
      (Finset.min'_le F t (Finset.mem_insert_of_mem (hS_fin.mem_toFinset.mpr htS))))⟩

private lemma exists_monotone_left_of_finite {a c : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ}
    {I : Set ℝ} (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    {b : ℝ} (hb : b ∈ I) (hfin_τ : (I ∩ Iio b ∩ {s | (ψ s).2.1 = 0}).Finite)
    (hfin_k : (I ∩ {s | c + a * (ψ s).2.1 = 0}).Finite) :
    ∃ s₁ ∈ I ∩ Iio b, Mono3 ψ (I ∩ Iio s₁) := by
  have hsol := hmax.isSsSolOn
  obtain ⟨u, hu, hu_no⟩ := exists_avoid_left hsol.isOpen
    (union_subset (inter_subset_left.trans inter_subset_left) inter_subset_left)
    (hfin_τ.union hfin_k) hb
  have hno : ∀ t ∈ I ∩ Iio u, (ψ t).2.1 ≠ 0 ∧ c + a * (ψ t).2.1 ≠ 0 := fun t ht ↦
    ⟨fun h ↦ hu_no t ht (Or.inl ⟨⟨ht.1, ht.2.trans hu.2⟩, h⟩),
      fun h ↦ hu_no t ht (Or.inr ⟨ht.1, h⟩)⟩
  have hcrit := atMostOne_crit_tau_of_no_zeros ha hmax hnontriv
    (hsol.ordConnected.inter ordConnected_Iio) inter_subset_left hno
  by_cases hex : ∃ m ∈ I ∩ Iio u, deriv (fun t ↦ (ψ t).2.1) m = 0
  · obtain ⟨m, hm, hdm⟩ := hex
    refine ⟨m, ⟨hm.1, hm.2.trans hu.2⟩, monotone3_of_no_zeros_and_crit hsol
      (hsol.isOpen.inter isOpen_Iio) (hsol.ordConnected.inter ordConnected_Iio) inter_subset_left
      (fun t ht ↦ hno t ⟨ht.1, ht.2.trans hm.2⟩)
      fun t ht hdt ↦ absurd (hcrit t ⟨ht.1, ht.2.trans hm.2⟩ m hm hdt hdm) ht.2.ne⟩
  · push Not at hex
    exact ⟨u, hu, monotone3_of_no_zeros_and_crit hsol (hsol.isOpen.inter isOpen_Iio)
      (hsol.ordConnected.inter ordConnected_Iio) inter_subset_left hno hex⟩

private lemma exists_monotone_right_of_finite {a c : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ}
    {I : Set ℝ} (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    {b : ℝ} (hb : b ∈ I) (hfin_τ : (I ∩ Ioi b ∩ {s | (ψ s).2.1 = 0}).Finite)
    (hfin_k : (I ∩ {s | c + a * (ψ s).2.1 = 0}).Finite) :
    ∃ s₂ ∈ I ∩ Ioi b, Mono3 ψ (I ∩ Ioi s₂) := by
  obtain ⟨u, hu, hm1, hm2, hm3⟩ := exists_monotone_left_of_finite ha (isMaximalSsSol_rev hmax)
    (isTrivialSsSol_rev_iff.not.mpr hnontriv) (b := -b) (by simpa using hb)
    ((hfin_τ.preimage neg_injective.injOn).subset fun s hs ↦ ⟨⟨hs.1.1, lt_neg.mp hs.1.2⟩, hs.2⟩)
    ((hfin_k.preimage neg_injective.injOn).subset fun _ hs ↦ ⟨hs.1, hs.2⟩)
  have hrev : ∀ {g : ℝ → ℝ}, (MonotoneOn (fun t ↦ g (-t)) (Neg.neg ⁻¹' I ∩ Iio u) ∨
      AntitoneOn (fun t ↦ g (-t)) (Neg.neg ⁻¹' I ∩ Iio u)) →
      MonotoneOn g (I ∩ Ioi (-u)) ∨ AntitoneOn g (I ∩ Ioi (-u)) := fun h ↦
    let sw {a : ℝ} (ha : a ∈ I ∩ Ioi (-u)) : -a ∈ Neg.neg ⁻¹' I ∩ Iio u :=
      ⟨by simpa using ha.1, neg_lt.mp ha.2⟩
    h.elim (fun hm ↦ Or.inr fun _ hx _ hy hxy ↦ by simpa using hm (sw hy) (sw hx) (neg_le_neg hxy))
      fun ha' ↦ Or.inl fun _ hx _ hy hxy ↦ by simpa using ha' (sw hy) (sw hx) (neg_le_neg hxy)
  have hneg : ∀ {f : ℝ → ℝ}, (MonotoneOn (fun t ↦ -f (-t)) (Neg.neg ⁻¹' I ∩ Iio u) ∨
      AntitoneOn (fun t ↦ -f (-t)) (Neg.neg ⁻¹' I ∩ Iio u)) →
      MonotoneOn f (I ∩ Ioi (-u)) ∨ AntitoneOn f (I ∩ Ioi (-u)) := fun {f} h ↦
    (hrev (g := -f) h).elim (fun m ↦ Or.inr fun _ hx _ hy hxy ↦ neg_le_neg_iff.mp (m hx hy hxy))
      fun a' ↦ Or.inl fun _ hx _ hy hxy ↦ neg_le_neg_iff.mp (a' hx hy hxy)
  exact ⟨-u, ⟨by simpa using hu.1, lt_neg.mp hu.2⟩, hneg hm1, hrev hm2, hneg hm3⟩

private lemma finite_zeros_of_unbdd {ψ : ℝ → ℝ × ℝ × ℝ} {J : Set ℝ}
    (hbdd : (J ∩ {s | (ψ s).2.1 = 0}).Infinite → ∃ M : ℝ, ∀ s ∈ J, ‖ψ s‖ ≤ M)
    (hunbdd : (¬ ∃ M : ℝ, ∀ s ∈ J, |(ψ s).1| ≤ M) ∨
      (¬ ∃ M : ℝ, ∀ s ∈ J, |(ψ s).2.1| ≤ M) ∨ (¬ ∃ M : ℝ, ∀ s ∈ J, |(ψ s).2.2| ≤ M)) :
    (J ∩ {s | (ψ s).2.1 = 0}).Finite := by
  by_contra hinf; obtain ⟨M, hM⟩ := hbdd hinf
  rcases hunbdd with h | h | h <;> exact h ⟨M, fun s hs ↦ by
    have := hM s hs; simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] at this
    first | exact this.1 | exact this.2.1 | exact this.2.2⟩

/-- **Lemma `ln6`** (`\label{ln6}`): eventual monotonicity of $\alpha$, $\tau$, and $\eta$ toward
both endpoints of $I$ when $c \ge 0$, and toward an endpoint when $c < 0$ and at least one
component is unbounded there. -/
theorem lem_ln6 {a c : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    (h0 : ψ 0 ∈ setH ∪ setC ∪ setS) :
    (0 ≤ c → ∃ s₁ ∈ I, ∃ s₂ ∈ I, s₁ ≤ s₂ ∧
      ((MonotoneOn (fun t ↦ (ψ t).1) (I ∩ Iio s₁) ∨ AntitoneOn (fun t ↦ (ψ t).1) (I ∩ Iio s₁)) ∧
       (MonotoneOn (fun t ↦ (ψ t).2.1) (I ∩ Iio s₁) ∨
         AntitoneOn (fun t ↦ (ψ t).2.1) (I ∩ Iio s₁)) ∧
       (MonotoneOn (fun t ↦ (ψ t).2.2) (I ∩ Iio s₁) ∨
         AntitoneOn (fun t ↦ (ψ t).2.2) (I ∩ Iio s₁))) ∧
      ((MonotoneOn (fun t ↦ (ψ t).1) (I ∩ Ioi s₂) ∨ AntitoneOn (fun t ↦ (ψ t).1) (I ∩ Ioi s₂)) ∧
       (MonotoneOn (fun t ↦ (ψ t).2.1) (I ∩ Ioi s₂) ∨
         AntitoneOn (fun t ↦ (ψ t).2.1) (I ∩ Ioi s₂)) ∧
       (MonotoneOn (fun t ↦ (ψ t).2.2) (I ∩ Ioi s₂) ∨
         AntitoneOn (fun t ↦ (ψ t).2.2) (I ∩ Ioi s₂)))) ∧
    (c < 0 → ∀ sbar ∈ I,
      (((¬ ∃ M : ℝ, ∀ s ∈ I ∩ Iio sbar, |(ψ s).1| ≤ M) ∨
        (¬ ∃ M : ℝ, ∀ s ∈ I ∩ Iio sbar, |(ψ s).2.1| ≤ M) ∨
        (¬ ∃ M : ℝ, ∀ s ∈ I ∩ Iio sbar, |(ψ s).2.2| ≤ M)) →
        ∃ s₁ ∈ I ∩ Iio sbar,
        (MonotoneOn (fun t ↦ (ψ t).1) (I ∩ Iio s₁) ∨ AntitoneOn (fun t ↦ (ψ t).1) (I ∩ Iio s₁)) ∧
          (MonotoneOn (fun t ↦ (ψ t).2.1) (I ∩ Iio s₁) ∨
            AntitoneOn (fun t ↦ (ψ t).2.1) (I ∩ Iio s₁)) ∧
          (MonotoneOn (fun t ↦ (ψ t).2.2) (I ∩ Iio s₁) ∨
            AntitoneOn (fun t ↦ (ψ t).2.2) (I ∩ Iio s₁))) ∧
      (((¬ ∃ M : ℝ, ∀ s ∈ I ∩ Ioi sbar, |(ψ s).1| ≤ M) ∨
        (¬ ∃ M : ℝ, ∀ s ∈ I ∩ Ioi sbar, |(ψ s).2.1| ≤ M) ∨
        (¬ ∃ M : ℝ, ∀ s ∈ I ∩ Ioi sbar, |(ψ s).2.2| ≤ M)) →
        ∃ s₂ ∈ I ∩ Ioi sbar,
        (MonotoneOn (fun t ↦ (ψ t).1) (I ∩ Ioi s₂) ∨ AntitoneOn (fun t ↦ (ψ t).1) (I ∩ Ioi s₂)) ∧
          (MonotoneOn (fun t ↦ (ψ t).2.1) (I ∩ Ioi s₂) ∨
            AntitoneOn (fun t ↦ (ψ t).2.1) (I ∩ Ioi s₂)) ∧
          (MonotoneOn (fun t ↦ (ψ t).2.2) (I ∩ Ioi s₂) ∨
            AntitoneOn (fun t ↦ (ψ t).2.2) (I ∩ Ioi s₂)))) := by
  have hsol := hmax.isSsSolOn; have hfin_k := (lem_ln4_iii ha hmax hnontriv h0).1
  refine ⟨fun hc ↦ ?_, fun hc _ hsbar ↦ ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩⟩
  · have hfin_τ := (lem_ln4_i ha hc hmax hnontriv).1
    obtain ⟨s₁, hs₁, hm₁⟩ := exists_monotone_left_of_finite ha hmax hnontriv hsol.zero_mem
      (hfin_τ.subset fun _ h ↦ ⟨h.1.1, h.2⟩) hfin_k
    obtain ⟨s₂, hs₂, hm₂⟩ := exists_monotone_right_of_finite ha hmax hnontriv hsol.zero_mem
      (hfin_τ.subset fun _ h ↦ ⟨h.1.1, h.2⟩) hfin_k
    exact ⟨s₁, hs₁.1, s₂, hs₂.1, hs₁.2.le.trans hs₂.2.le, hm₁, hm₂⟩
  · exact exists_monotone_left_of_finite ha hmax hnontriv hsbar
      (finite_zeros_of_unbdd (lem_ln5_left ha hc hmax hnontriv h0 hsbar) hu) hfin_k
  · exact exists_monotone_right_of_finite ha hmax hnontriv hsbar
      (finite_zeros_of_unbdd (lem_ln5_right ha hc hmax hnontriv h0 hsbar) hu) hfin_k

end Papers.arxiv_2109_03677
