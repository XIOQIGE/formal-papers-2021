module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Alegría, Juan C. Pozo, "Non-local
   in time telegraph equations and very slowly growing variances", arXiv:2101.07323 (v1),
   https://arxiv.org/abs/2101.07323, DOI: https://doi.org/10.1090/proc/15390.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07323.VolterraResolvent

import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Prüss Positivity Theorem for $(\mathcal{PC})$ Kernel Pairs

Formalization of Prüss's positivity theorem (Proposition 4.5 of Prüss 1993) for Sonine kernel
pairs $(k, \ell) \in (\mathcal{PC})$ in `arXiv:2101.07323v1`, proved under standard Lean axioms:

- Strict positivity of $k$ at some $\tau > 0$ (`IsPCKernelPair.exists_pos_left`).
- Almost-everywhere nonnegativity of the conjugate kernel $\ell$ on $(0, \infty)$
  (`IsPCKernelPair.ae_nonneg_right`).
- Almost-everywhere nonnegativity of the scalar Volterra resolvent $r_\eta$ on $(0, \infty)$ for
  all $\eta \ge 0$ (`IsPCKernelPair.ae_nonneg_scalarResolvent`).

## Main declarations

- `Papers.arxiv_2101_07323.IsPCKernelPair.exists_pos_left`
- `Papers.arxiv_2101_07323.IsPCKernelPair.ae_nonneg_right`
- `Papers.arxiv_2101_07323.IsPCKernelPair.ae_nonneg_scalarResolvent`

## Source correspondence

In `Non-local-Tele-_Alegria-Pozo_-Accepted-Version.tex`
(`arXiv:2101.07323v1`):

- Section 1 (`(\mathcal{PC})`, L112–115) and Section 2 (L190, citing Prüss 1993, Proposition 4.5):
  positivity of $\ell$ and of the scalar Volterra resolvents $r_\eta$ for $\eta \ge 0$.

## Formalization Notes

None in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2101_07323

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

private lemma locallyIntegrableOn_Ici_iff {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} :
    LocallyIntegrableOn f (Ici (0 : ℝ)) volume ↔
      ∀ T ≥ (0 : ℝ), IntegrableOn f (Icc 0 T) volume := by
  refine ⟨fun hf T hT ↦ hf.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc,
    fun hf x hx ↦ ?_⟩
  refine ⟨Icc 0 (x + 1), ?_, hf (x + 1) (by linarith [mem_Ici.mp hx])⟩
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  exact ⟨Iio (x + 1), Iio_mem_nhds (by linarith), fun y hy ↦ ⟨hy.2, hy.1.le⟩⟩

private lemma exists_measurable_ae_eq_Ici {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {f : ℝ → E}
    (hf : LocallyIntegrableOn f (Ici (0 : ℝ)) volume) :
    ∃ g : ℝ → E, Measurable g ∧ (∀ t < 0, g t = 0) ∧
      g =ᵐ[volume.restrict (Ici 0)] f := by
  have haesm : AEStronglyMeasurable f (volume.restrict (Ici (0 : ℝ))) :=
    hf.aestronglyMeasurable
  let g : ℝ → E := (Ici (0 : ℝ)).indicator (haesm.mk f)
  refine ⟨g, haesm.stronglyMeasurable_mk.measurable.indicator measurableSet_Ici,
    fun t ht ↦ indicator_of_notMem (not_le.mpr ht) _, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ici, haesm.ae_eq_mk] with t ht hmk
  simp [g, indicator_of_mem ht, hmk]

private lemma locallyIntegrableOn_const_mul {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Ici 0) volume) (c : ℝ) :
    LocallyIntegrableOn (fun x ↦ c * f x) (Ici 0) volume :=
  locallyIntegrableOn_Ici_iff.mpr fun T hT ↦ (locallyIntegrableOn_Ici_iff.mp hf T hT).const_mul c

private lemma eqOn_Ici_of_continuousOn_of_ae_eq {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Ici 0)) (hf₂ : ContinuousOn f₂ (Ici 0))
    (hae : f₁ =ᵐ[volume.restrict (Ici 0)] f₂) :
    EqOn f₁ f₂ (Ici 0) := by
  intro t₀ ht₀
  by_contra hne
  have hpos : 0 < |f₁ t₀ - f₂ t₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hcont : ContinuousWithinAt (fun t ↦ |f₁ t - f₂ t|) (Ici 0) t₀ :=
    continuous_abs.continuousAt.comp_continuousWithinAt ((hf₁ t₀ ht₀).sub (hf₂ t₀ ht₀))
  have hnhds : Ioi (|f₁ t₀ - f₂ t₀| / 2) ∈ 𝓝 ((fun t ↦ |f₁ t - f₂ t|) t₀) :=
    Ioi_mem_nhds (half_lt_self hpos)
  rcases Metric.mem_nhdsWithin_iff.mp (hcont hnhds) with ⟨δ, hδ, hball⟩
  have hsub : Ioc t₀ (t₀ + δ / 2) ⊆ {t : ℝ | t ∈ Ici 0 ∧ f₁ t ≠ f₂ t} := by
    intro t ht
    have ht_mem : t ∈ Metric.ball t₀ δ ∩ Ici 0 := by
      refine ⟨?_, le_trans ht₀ ht.1.le⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
      linarith [ht.2]
    have hgt : |f₁ t₀ - f₂ t₀| / 2 < |f₁ t - f₂ t| := hball ht_mem
    exact ⟨ht_mem.2, sub_ne_zero.mp (abs_pos.mp (lt_trans (half_pos hpos) hgt))⟩
  have hnull : volume {t : ℝ | t ∈ Ici 0 ∧ f₁ t ≠ f₂ t} = 0 := by
    rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Ici] at hae
    exact measure_mono_null (fun t ht ↦ show t ∈ {a | f₁ a ≠ f₂ a} ∩ Ici 0 from ⟨ht.2, ht.1⟩) hae
  have hvol : volume (Ioc t₀ (t₀ + δ / 2)) = 0 := measure_mono_null hsub hnull
  rw [Real.volume_Ioc, add_sub_cancel_left, ENNReal.ofReal_eq_zero] at hvol
  linarith

private lemma exists_pos_exp_tilt_abs_lt_half {g : ℝ → ℝ} (hg : Measurable g)
    (hgi : IntegrableOn g (Ici 0)) (c : ℝ) (hc : 0 ≤ c) :
    ∃ α : ℝ, 0 < α ∧ ∫ t in Ici 0, Real.exp (-α * t) * (c * |g t|) < 1 / 2 := by
  let μ : Measure ℝ := volume.restrict (Ici 0)
  let F : ℕ → ℝ → ℝ := fun n t ↦ Real.exp (-((n : ℝ) + 1) * t) * (c * |g t|)
  have hlim : Tendsto (fun n : ℕ ↦ ∫ t, F n t ∂μ) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun t ↦ c * |g t|)
      (fun n ↦ (by fun_prop : Measurable (F n)).aestronglyMeasurable) (hgi.norm.const_mul c)
      (fun n ↦ ae_restrict_of_forall_mem measurableSet_Ici fun t (ht : 0 ≤ t) ↦ by
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
          (mul_nonneg hc (abs_nonneg _)))]
        exact mul_le_of_le_one_left (mul_nonneg hc (abs_nonneg _))
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (by linarith [Nat.cast_nonneg (α := ℝ) n]) ht)))
      (by
        have hzero : ({0} : Set ℝ)ᶜ ∈ ae μ := mem_ae_iff.mpr (by
          rw [compl_compl, Measure.restrict_apply (measurableSet_singleton 0)]
          exact measure_mono_null inter_subset_left Real.volume_singleton)
        filter_upwards [ae_restrict_mem measurableSet_Ici, hzero] with t (ht : 0 ≤ t) ht0
        have hatBot : Tendsto (fun n : ℕ ↦ -((n : ℝ) + 1) * t) atTop atBot :=
          (tendsto_neg_atTop_atBot.comp (Tendsto.atTop_mul_const (lt_of_le_of_ne ht (Ne.symm ht0))
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
              (tendsto_const_nhds (x := (1 : ℝ)))))).congr
            fun n ↦ by dsimp only [Function.comp_apply]; ring
        simpa only [F, Function.comp_apply, zero_mul] using
          (Real.tendsto_exp_atBot.comp hatBot).mul_const (c * |g t|))
  simp only [integral_zero] at hlim
  rcases (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists with ⟨n, hn⟩
  exact ⟨(n : ℝ) + 1, by positivity, hn⟩

private lemma tendsto_inv_mul_integral_nhdsGT_zero {F : ℝ → ℝ} (hF : Continuous F) (A : ℝ) :
    Tendsto (fun ε : ℝ ↦ ε⁻¹ * ∫ u in A..(A + ε), F u) (𝓝[>] 0) (𝓝 (F A)) := by
  have hd : HasDerivAt (fun x ↦ ∫ u in A..x, F u) (F A) A :=
    (hF.integral_hasStrictDerivAt A A).hasDerivAt
  have hsub : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ hx ↦ ne_of_gt hx
  have hsl := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left (nhdsWithin_mono 0 hsub)
  simpa only [intervalIntegral.integral_same, sub_zero, smul_eq_mul] using hsl

private lemma intervalIntegrable_of_locIntegrableOn {k : ℝ → ℝ}
    (hk : LocallyIntegrableOn k (Ici 0) volume) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable k volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  exact (locallyIntegrableOn_Ici_iff.mp hk b (ha.trans hab)).mono_set (Icc_subset_Icc_left ha)

private lemma integrableOn_shift_Ioc_of_locIntegrableOn {k : ℝ → ℝ}
    (hk : LocallyIntegrableOn k (Ici 0) volume) {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) :
    IntegrableOn (fun v ↦ k (v + c)) (Ioc 0 ε) volume := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hε.le]
  have h := (intervalIntegrable_of_locIntegrableOn hk hc (by linarith : c ≤ ε + c)).comp_add_right
    c
  simpa only [sub_self, add_sub_cancel_right] using h

/-- For any $(k, \ell) \in (\mathcal{PC})$, $k$ is strictly positive at some point $\tau > 0$. -/
theorem IsPCKernelPair.exists_pos_left {k ℓ : ℝ → ℝ} (h : IsPCKernelPair k ℓ) :
    ∃ τ > 0, 0 < k τ := by
  by_contra! hle
  have hk0 : ∀ t > 0, k t = 0 := fun t ht ↦ le_antisymm (hle t ht) (h.nonneg_left ht)
  have hc1 := h.conv_eq_one zero_lt_one
  rw [halfLineConv_eq_setIntegral_Ioc,
    setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ (0 : ℝ))
      fun s hs ↦ by simp [hk0 s hs.1],
    integral_zero] at hc1
  exact zero_ne_one hc1

private lemma single_avg_approx {k : ℝ → ℝ}
    (hk_loc : LocallyIntegrableOn k (Ici 0) volume)
    (hk_nn : ∀ t > 0, 0 ≤ k t) (hk_anti : AntitoneOn k (Ioi 0)) {T : ℝ} (hT : 0 ≤ T) :
    ∃ K g : ℝ → ℝ → ℝ,
      (∀ ε > 0, Continuous (K ε)) ∧
      (∀ ε > 0, ∀ t, 0 ≤ K ε t) ∧
      (∀ ε > 0, ∀ t > 0, K ε t ≤ k t) ∧
      (∀ ε > 0, LocallyIntegrableOn (g ε) (Ici 0) volume) ∧
      (∀ ε > 0, ∀ u, g ε u ≤ 0) ∧
      (∀ ε > 0, ∀ s ≥ 0, K ε s = K ε 0 + halfLineConv 1 (g ε) s) ∧
      Tendsto (fun ε ↦ ∫ t in Icc 0 T, |k t - K ε t|) (𝓝[>] 0) (𝓝 0) := by
  let F : ℝ → ℝ := fun x ↦ halfLineConv 1 k (max x 0)
  have hF_cont : Continuous F :=
    (continuousOn_halfLineConv_of_continuousOn_left continuousOn_const hk_loc).comp_continuous
      (continuous_id.max continuous_const) fun x ↦ le_max_right x 0
  have hF_eq : ∀ x ≥ 0, F x = ∫ u in (0 : ℝ)..x, k u := fun x hx ↦ by
    dsimp only [F]
    rw [max_eq_left hx, halfLineConv_comm, halfLineConv_eq_intervalIntegral _ _ hx]; simp
  have hF_zero : F 0 = 0 := by rw [hF_eq 0 le_rfl, intervalIntegral.integral_same]
  let K : ℝ → ℝ → ℝ := fun ε t ↦ ε⁻¹ * (F (max t 0 + ε) - F (max t 0))
  let g : ℝ → ℝ → ℝ := fun ε u ↦ if 0 < u then ε⁻¹ * (k (u + ε) - k u) else 0
  have hK_cont : ∀ ε > 0, Continuous (K ε) := fun ε _ ↦ by dsimp only [K]; fun_prop
  have hK_int_eq : ∀ {ε : ℝ}, 0 < ε → ∀ t ≥ 0,
      K ε t = ε⁻¹ * ∫ v in (0 : ℝ)..ε, k (v + t) := fun {ε} hε t ht ↦ by
    dsimp only [K]
    rw [max_eq_left ht, hF_eq (t + ε) (by linarith), hF_eq t ht,
      ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_locIntegrableOn hk_loc le_rfl ht)
        (intervalIntegrable_of_locIntegrableOn hk_loc ht (by linarith)),
      add_sub_cancel_left, intervalIntegral.integral_comp_add_right (fun u ↦ k u) t, zero_add,
      add_comm ε t]
  have hK_nn : ∀ ε > 0, ∀ t, 0 ≤ K ε t := fun ε hε t ↦ by
    have heq : K ε t = K ε (max t 0) := by dsimp only [K]; rw [max_eq_left (le_max_right t 0)]
    rw [heq, hK_int_eq hε (max t 0) (le_max_right t 0)]
    refine mul_nonneg (inv_nonneg.mpr hε.le) ?_
    rw [intervalIntegral.integral_of_le hε.le]
    exact setIntegral_nonneg measurableSet_Ioc fun v hv ↦
      hk_nn _ (add_pos_of_pos_of_nonneg hv.1 (le_max_right t 0))
  have hK_le : ∀ ε > 0, ∀ t > 0, K ε t ≤ k t := fun ε hε t ht ↦ by
    rw [hK_int_eq hε t ht.le, intervalIntegral.integral_of_le hε.le]
    have hle : ∫ v in Ioc 0 ε, k (v + t) ≤ ∫ _ in Ioc 0 ε, k t :=
      setIntegral_mono_on (integrableOn_shift_Ioc_of_locIntegrableOn hk_loc ht.le hε)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
        fun v hv ↦ hk_anti ht (add_pos hv.1 ht) (le_add_of_nonneg_left hv.1.le)
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hε.le] at hle
    exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hε.le)).trans_eq
      (inv_mul_cancel_left₀ hε.ne' (k t))
  have hg_loc : ∀ ε > 0, LocallyIntegrableOn (g ε) (Ici 0) volume := fun ε hε ↦ by
    rw [locallyIntegrableOn_Ici_iff]
    intro U hU
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have hshift : IntervalIntegrable (fun u ↦ k (u + ε)) volume 0 U := by
      have h := (intervalIntegrable_of_locIntegrableOn hk_loc hε.le
        (by linarith : ε ≤ U + ε)).comp_add_right ε
      simpa only [sub_self, add_sub_cancel_right] using h
    have hi : IntegrableOn (fun u ↦ ε⁻¹ * (k (u + ε) - k u)) (Ioc 0 U) :=
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hU).mp hshift).sub
        ((locallyIntegrableOn_Ici_iff.mp hk_loc U hU).mono_set Ioc_subset_Icc_self)).const_mul ε⁻¹
    exact hi.congr_fun (fun u hu ↦ by simp [g, hu.1]) measurableSet_Ioc
  have hg_np : ∀ ε > 0, ∀ u, g ε u ≤ 0 := fun ε hε u ↦ by
    dsimp only [g]
    split_ifs with hu
    · exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hε.le)
        (sub_nonpos.mpr (hk_anti hu (add_pos hu hε) (le_add_of_nonneg_right hε.le)))
    · exact le_rfl
  have hK_ftc : ∀ ε > 0, ∀ s ≥ 0, K ε s = K ε 0 + halfLineConv 1 (g ε) s := fun ε hε s hs ↦ by
    rw [halfLineConv_comm, halfLineConv_eq_intervalIntegral _ _ hs,
      intervalIntegral.integral_of_le hs]
    have hcongr : ∫ u in Ioc 0 s, g ε u * (1 : ℝ → ℝ) (s - u) =
        ∫ u in (0 : ℝ)..s, ε⁻¹ * (k (u + ε) - k u) := by
      rw [intervalIntegral.integral_of_le hs]
      exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by simp [g, hu.1]
    have hshift : IntervalIntegrable (fun u ↦ k (u + ε)) volume 0 s := by
      have h := (intervalIntegrable_of_locIntegrableOn hk_loc hε.le
        (by linarith : ε ≤ s + ε)).comp_add_right ε
      simpa only [sub_self, add_sub_cancel_right] using h
    rw [hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hshift
        (intervalIntegrable_of_locIntegrableOn hk_loc le_rfl hs),
      intervalIntegral.integral_comp_add_right k ε, zero_add]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_locIntegrableOn hk_loc le_rfl hε.le)
      (intervalIntegrable_of_locIntegrableOn hk_loc hε.le (by linarith : ε ≤ s + ε))
    dsimp only [K]
    rw [max_eq_left hs, max_self, zero_add, hF_zero, sub_zero, hF_eq (s + ε) (by linarith),
      hF_eq s hs, hF_eq ε hε.le]
    linear_combination -ε⁻¹ * h1
  refine ⟨K, g, hK_cont, hK_nn, hK_le, hg_loc, hg_np, hK_ftc, ?_⟩
  have hlim : Tendsto (fun ε : ℝ ↦
      F T - ((ε⁻¹ * ∫ u in T..(T + ε), F u) - (ε⁻¹ * ∫ u in (0 : ℝ)..ε, F u)))
      (𝓝[>] 0) (𝓝 (F T - (F T - F 0))) :=
    tendsto_const_nhds.sub
      ((tendsto_inv_mul_integral_nhdsGT_zero hF_cont T).sub
        (by simpa only [zero_add] using tendsto_inv_mul_integral_nhdsGT_zero hF_cont 0))
  rw [hF_zero, sub_zero, sub_self] at hlim
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_)
  dsimp only
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    setIntegral_congr_fun measurableSet_Ioc (g := fun t ↦ k t - K ε t) fun t ht ↦
      abs_of_nonneg (sub_nonneg.mpr (hK_le ε hε t ht.1)),
    integral_sub ((locallyIntegrableOn_Ici_iff.mp hk_loc T hT).mono_set Ioc_subset_Icc_self)
      ((hK_cont ε hε).integrableOn_Icc.mono_set Ioc_subset_Icc_self),
    ← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_of_le hT, ← hF_eq T hT]
  have hK_T : ∫ t in (0 : ℝ)..T, K ε t =
      ε⁻¹ * ((∫ u in T..(T + ε), F u) - ∫ u in (0 : ℝ)..ε, F u) := by
    have hc : ∫ t in (0 : ℝ)..T, K ε t = ε⁻¹ * ∫ t in (0 : ℝ)..T, (F (t + ε) - F t) := by
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hT,
        intervalIntegral.integral_of_le hT]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        dsimp only [K]; rw [max_eq_left ht.1.le]
    rw [hc, intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun t ↦ F (t + ε)).intervalIntegrable 0 T)
        (hF_cont.intervalIntegrable 0 T),
      intervalIntegral.integral_comp_add_right F ε, zero_add]
    have ha1 := intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable (μ := volume) 0 ε)
      (hF_cont.intervalIntegrable (μ := volume) ε (T + ε))
    have ha2 := intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable (μ := volume) 0 T)
      (hF_cont.intervalIntegrable (μ := volume) T (T + ε))
    linear_combination ε⁻¹ * (ha1 - ha2)
  rw [hK_T]; ring

private lemma volterra_sol_continuousOn {k g : ℝ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hk : LocallyIntegrableOn k (Ici 0) volume) (hg : ContinuousOn g (Ici 0)) :
    let y := fun t ↦ μ * (g t - μ * halfLineConv g (scalarResolvent μ k) t)
    ContinuousOn y (Ici 0) ∧ ∀ t ≥ 0, μ⁻¹ * y t + halfLineConv k y t = g t := by
  intro y
  have hr_loc := locallyIntegrableOn_scalarResolvent μ hk
  have hg_loc : LocallyIntegrableOn g (Ici 0) volume :=
    locallyIntegrableOn_Ici_iff.mpr fun T _ ↦ (hg.mono Icc_subset_Ici_self).integrableOn_Icc
  have hy_cont : ContinuousOn y (Ici 0) :=
    continuousOn_const.mul
      (hg.sub (continuousOn_const.mul (continuousOn_halfLineConv_of_continuousOn_left hg hr_loc)))
  refine ⟨hy_cont, fun t ht ↦ ?_⟩
  have hae : (fun s ↦ μ⁻¹ * y s + halfLineConv k y s) =ᵐ[volume.restrict (Ici 0)] g := by
    have hk_ae : k =ᵐ[volume.restrict (Ici 0)]
        (scalarResolvent μ k + fun u ↦ μ * halfLineConv k (scalarResolvent μ k) u) :=
      (ae_scalarResolvent_add_conv_comm_eq μ hk).mono fun u hu ↦ hu.symm
    let rg : ℝ → ℝ := fun v ↦ μ * halfLineConv (scalarResolvent μ k) g v
    have hy_split : y = fun u ↦ μ * (g - rg) u :=
      funext fun u ↦ by dsimp only [y, rg, Pi.sub_apply]; rw [halfLineConv_comm g _ u]
    filter_upwards [ae_halfLineConv_assoc_loc hk hr_loc hg_loc,
      ae_halfLineConv_sub_right_loc hk hg_loc
        (locallyIntegrableOn_const_mul (locallyIntegrableOn_halfLineConv hr_loc hg_loc) μ),
      ae_halfLineConv_add_left_loc hr_loc
        (locallyIntegrableOn_const_mul (locallyIntegrableOn_halfLineConv hk hr_loc) μ) hg_loc]
      with s hassoc hsub hadd
    have hkg : halfLineConv k g s = halfLineConv (scalarResolvent μ k) g s +
        μ * halfLineConv (halfLineConv k (scalarResolvent μ k)) g s := by
      rw [halfLineConv_congr_ae_Ici hk_ae (Eventually.of_forall fun _ ↦ rfl) s]
      simp only [Pi.add_apply] at hadd
      rw [hadd, halfLineConv_const_mul]
    have hky : halfLineConv k y s =
        μ * (halfLineConv k g s -
          μ * halfLineConv k (halfLineConv (scalarResolvent μ k) g) s) := by
      rw [hy_split, halfLineConv_mul_const]
      simp only [Pi.sub_apply] at hsub
      rw [hsub, halfLineConv_mul_const]
    dsimp only [y]
    rw [inv_mul_cancel_left₀ hμ.ne', hky, ← hassoc, hkg,
      halfLineConv_comm g (scalarResolvent μ k) s]
    ring
  exact eqOn_Ici_of_continuousOn_of_ae_eq
    ((continuousOn_const.mul hy_cont).add
      ((continuousOn_halfLineConv_of_continuousOn_left hy_cont hk).congr
        fun u _ ↦ halfLineConv_comm k y u))
    hg hae ht

private lemma pos_of_antitone_avg_volterra {K g y : ℝ → ℝ} {μ δ : ℝ}
    (hg_loc : LocallyIntegrableOn g (Ici 0) volume)
    (hg_np : ∀ u, g u ≤ 0) (hK_ftc : ∀ s ≥ 0, K s = K 0 + halfLineConv 1 g s)
    (hμ : 0 < μ) (hδ : 0 < δ) (hy_cont : ContinuousOn y (Ici 0))
    (hy_eq : ∀ t ≥ 0, μ⁻¹ * y t + halfLineConv K y t = 1 + δ * t) :
    ∀ t ≥ 0, 0 < y t := by
  intro T hT
  by_contra! hyT
  let y_ext : ℝ → ℝ := fun t ↦ y (max t 0)
  have hy_ext_cont : Continuous y_ext :=
    hy_cont.comp_continuous (continuous_id.max continuous_const) fun t ↦ le_max_right t 0
  let S : Set ℝ := Icc 0 T ∩ {t | y_ext t ≤ 0}
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le hy_ext_cont continuous_const)
  have hS_ne : S.Nonempty := ⟨T, ⟨hT, le_rfl⟩, by
    change y_ext T ≤ 0; dsimp only [y_ext]; rwa [max_eq_left hT]⟩
  have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
  let t₁ := sInf S
  have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hy0 : y 0 = μ := by
    have h0 := hy_eq 0 le_rfl
    rw [halfLineConv_eq_zero_of_nonpos le_rfl, mul_zero, add_zero, add_zero] at h0
    have h1 := congr_arg (μ * ·) h0
    rwa [mul_inv_cancel_left₀ hμ.ne', mul_one] at h1
  have ht₁_pos : 0 < t₁ := by
    refine lt_of_le_of_ne ht₁_mem.1.1 fun h0 ↦ ?_
    have hle : y_ext t₁ ≤ 0 := ht₁_mem.2
    dsimp only [y_ext] at hle
    rw [← h0, max_self, hy0] at hle; linarith
  have hy_pos_lt : ∀ s ∈ Ico 0 t₁, 0 < y s := fun s hs ↦ by
    by_contra! hle
    have hs_mem : s ∈ S := ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, by
      change y_ext s ≤ 0; dsimp only [y_ext]; rwa [max_eq_left hs.1]⟩
    exact not_lt_of_ge (csInf_le hS_bdd hs_mem) hs.2
  let seq : ℕ → ℝ := fun n ↦ t₁ - t₁ / ((n : ℝ) + 2)
  have hseq_mem : ∀ n, seq n ∈ Ioo 0 t₁ := fun n ↦ by
    have hd_pos : 0 < t₁ / ((n : ℝ) + 2) := div_pos ht₁_pos (by positivity)
    have hd_lt : t₁ / ((n : ℝ) + 2) < t₁ :=
      div_lt_self ht₁_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by dsimp only [seq]; linarith, by dsimp only [seq]; linarith⟩
  have hseq_lim : Tendsto seq atTop (𝓝 t₁) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
  have hyt₁_eq : y t₁ = 0 := by
    have hlim : Tendsto (y_ext ∘ seq) atTop (𝓝 (y_ext t₁)) :=
      hy_ext_cont.continuousAt.tendsto.comp hseq_lim
    have hge := ge_of_tendsto hlim (Eventually.of_forall fun n ↦ by
      dsimp only [Function.comp_apply, y_ext]
      rw [max_eq_left (hseq_mem n).1.le]
      exact (hy_pos_lt _ ⟨(hseq_mem n).1.le, (hseq_mem n).2⟩).le)
    have hle : y_ext t₁ ≤ 0 := ht₁_mem.2
    dsimp only [y_ext] at hge hle
    rw [max_eq_left ht₁_pos.le] at hge hle
    exact le_antisymm hle hge
  have hy_loc : LocallyIntegrableOn y (Ici 0) volume :=
    locallyIntegrableOn_Ici_iff.mpr fun U _ ↦ (hy_cont.mono Icc_subset_Ici_self).integrableOn_Icc
  let H_ext : ℝ → ℝ := fun u ↦ halfLineConv g y (max u 0)
  have hH_cont : Continuous H_ext :=
    (((continuousOn_halfLineConv_of_continuousOn_left hy_cont hg_loc).congr
      fun u _ ↦ halfLineConv_comm g y u).comp_continuous
      (continuous_id.max continuous_const) fun u ↦ le_max_right u 0)
  have hconv_split : ∀ t ≥ 0,
      halfLineConv K y t = K 0 * halfLineConv 1 y t + halfLineConv 1 (halfLineConv g y) t :=
    fun t ht ↦ by
      have hy_sub_cont : ContinuousOn (fun s ↦ y (t - s)) (Icc 0 t) :=
        (hy_cont.mono Icc_subset_Ici_self).comp (continuousOn_const.sub continuousOn_id)
          (s := Icc 0 t) fun s hs ↦ ⟨sub_nonneg.mpr hs.2, sub_le_self t hs.1⟩
      have hi1 : IntegrableOn (fun s ↦ (K 0 : ℝ) * y (t - s)) (Icc 0 t) :=
        hy_sub_cont.integrableOn_Icc.const_mul (K 0)
      have hi2 : IntegrableOn (fun s ↦ halfLineConv 1 g s * y (t - s)) (Icc 0 t) :=
        (((continuousOn_halfLineConv_of_continuousOn_left continuousOn_const hg_loc).mono
          Icc_subset_Ici_self).mul hy_sub_cont).integrableOn_Icc
      have hK_eq : halfLineConv K y t =
          halfLineConv ((fun _ ↦ K 0) + halfLineConv 1 g) y t :=
        halfLineConv_congr (fun s hs ↦ by simp only [Pi.add_apply]; exact hK_ftc s hs)
          (fun _ _ ↦ rfl) t
      have hconst_fn : (fun _ : ℝ ↦ K 0) = fun s ↦ K 0 * (1 : ℝ → ℝ) s :=
        funext fun _ ↦ (mul_one _).symm
      rw [hK_eq, halfLineConv_add_left hi1 hi2, hconst_fn, halfLineConv_const_mul,
        ← halfLineConv_one_assoc hg_loc hy_loc t]
  let G : ℝ → ℝ :=
    fun t ↦ 1 + δ * t - K 0 * (∫ u in (0 : ℝ)..t, y_ext u) - ∫ u in (0 : ℝ)..t, H_ext u
  have hG_eq : G =ᶠ[𝓝 t₁] fun t ↦ μ⁻¹ * y_ext t := by
    filter_upwards [Ioi_mem_nhds ht₁_pos] with t (ht : 0 < t)
    dsimp only [G, y_ext]
    rw [max_eq_left ht.le]
    have h1 : ∫ u in (0 : ℝ)..t, y_ext u = halfLineConv 1 y t := by
      rw [halfLineConv_comm, halfLineConv_eq_intervalIntegral _ _ ht.le,
        intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
        dsimp only [y_ext]; rw [max_eq_left hu.1.le, Pi.one_apply, mul_one]
    have h2 : ∫ u in (0 : ℝ)..t, H_ext u = halfLineConv 1 (halfLineConv g y) t := by
      rw [halfLineConv_comm, halfLineConv_eq_intervalIntegral _ _ ht.le,
        intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
        dsimp only [H_ext]; rw [max_eq_left hu.1.le, Pi.one_apply, mul_one]
    rw [h1, h2]; linarith [hy_eq t ht.le, hconv_split t ht.le]
  have hd_y : HasDerivAt (fun t ↦ μ⁻¹ * y_ext t) (δ - K 0 * y_ext t₁ - H_ext t₁) t₁ := by
    have hd1 : HasDerivAt (fun t ↦ 1 + δ * t) δ t₁ := by
      simpa using ((hasDerivAt_id t₁).const_mul δ).const_add 1
    exact (((hd1.sub ((hy_ext_cont.integral_hasStrictDerivAt 0 t₁).hasDerivAt.const_mul
      (K 0))).sub (hH_cont.integral_hasStrictDerivAt 0 t₁).hasDerivAt)).congr_of_eventuallyEq
      hG_eq.symm
  have hH_np : H_ext t₁ ≤ 0 := by
    dsimp only [H_ext]
    rw [max_eq_left ht₁_pos.le, halfLineConv_apply]
    refine setIntegral_nonpos measurableSet_Icc fun s hs ↦
      mul_nonpos_of_nonpos_of_nonneg (hg_np s) ?_
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · rw [sub_zero, hyt₁_eq]
    · exact (hy_pos_lt (t₁ - s) ⟨sub_nonneg.mpr hs.2, sub_lt_self t₁ hs_pos⟩).le
  have hL_pos : 0 < δ - K 0 * y_ext t₁ - H_ext t₁ := by
    dsimp only [y_ext]; rw [max_eq_left ht₁_pos.le, hyt₁_eq, mul_zero, sub_zero]; linarith
  have hsl : Tendsto (fun n ↦ (seq n - t₁)⁻¹ * (μ⁻¹ * y_ext (seq n) - μ⁻¹ * y_ext t₁))
      atTop (𝓝 (δ - K 0 * y_ext t₁ - H_ext t₁)) := by
    have hnhds : Tendsto seq atTop (𝓝[≠] t₁) :=
      tendsto_nhdsWithin_iff.mpr ⟨hseq_lim, Eventually.of_forall fun n ↦ (hseq_mem n).2.ne⟩
    refine ((hasDerivAt_iff_tendsto_slope.mp hd_y).comp hnhds).congr fun n ↦ ?_
    rw [Function.comp_apply, slope_def_field, div_eq_inv_mul]
  have hL_np : δ - K 0 * y_ext t₁ - H_ext t₁ ≤ 0 :=
    le_of_tendsto hsl (Eventually.of_forall fun n ↦ by
      dsimp only [y_ext]
      rw [max_eq_left (hseq_mem n).1.le, max_eq_left ht₁_pos.le, hyt₁_eq, mul_zero, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg
        (inv_nonpos.mpr (sub_nonpos.mpr (hseq_mem n).2.le))
        (mul_nonneg (inv_nonneg.mpr hμ.le)
          (hy_pos_lt _ ⟨(hseq_mem n).1.le, (hseq_mem n).2⟩).le))
  linarith

private def volterraSolOne (k : ℝ → ℝ) (μ t : ℝ) : ℝ :=
  μ * (1 - μ * halfLineConv 1 (scalarResolvent μ k) t)

private lemma neg_integral_of_continuousOn_neg {y : ℝ → ℝ} (hy_cont : ContinuousOn y (Ici 0))
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hneg : y t₀ < 0) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧ ∫ s in Icc t₀ (t₀ + r), y s < 0 := by
  have hnhds : Iio (y t₀ / 2) ∈ 𝓝 (y t₀) := Iio_mem_nhds (by linarith)
  rcases Metric.mem_nhdsWithin_iff.mp (hy_cont t₀ ht₀ hnhds) with ⟨r₀, hr₀, hball⟩
  let r := min (r₀ / 2) (1 / 2)
  have hr_pos : 0 < r := lt_min (half_pos hr₀) (by norm_num)
  refine ⟨r, hr_pos, min_le_right _ _, ?_⟩
  have hle : ∫ s in Icc t₀ (t₀ + r), y s ≤ ∫ _ in Icc t₀ (t₀ + r), (y t₀ / 2) := by
    refine setIntegral_mono_on
      (IntegrableOn.mono_set
        ((hy_cont.mono Icc_subset_Ici_self).integrableOn_Icc (μ := volume) (a := 0) (b := t₀ + 1))
        (Icc_subset_Icc ht₀ (by dsimp only [r]; linarith [min_le_right (r₀ / 2) (1 / 2)])))
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun s hs ↦ ?_
    have hmem : s ∈ Metric.ball t₀ r₀ ∩ Ici 0 := by
      refine ⟨?_, ht₀.trans hs.1⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      linarith [hs.2, min_le_left (r₀ / 2) (1 / 2)]
    exact le_of_lt (hball hmem)
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, add_sub_cancel_left,
    ENNReal.toReal_ofReal hr_pos.le] at hle
  nlinarith

private lemma exp_tilt_volterra_pointwise_bound {k K y_μ y_ε : ℝ → ℝ} {μ ε α T : ℝ}
    (hμ : 0 < μ) (hε : 0 < ε) (hα : 0 < α) (hT : 0 ≤ T)
    (hk_loc : LocallyIntegrableOn k (Ici 0) volume) (hK_cont : Continuous K)
    (hy_cont : ContinuousOn y_μ (Ici 0)) (hyε_cont : ContinuousOn y_ε (Ici 0))
    (hy_eq : ∀ s ≥ 0, μ⁻¹ * y_μ s + halfLineConv k y_μ s = 1)
    (hyε_eq : ∀ s ≥ 0, μ⁻¹ * y_ε s + halfLineConv K y_ε s = 1 + ε * s) :
    ∀ s ∈ Icc (0 : ℝ) T,
      |Real.exp (-α * s) * (y_ε s - y_μ s)| ≤
        μ * |halfLineConv (fun u ↦ Real.exp (-α * u) * K u)
          (fun u ↦ Real.exp (-α * u) * (y_ε u - y_μ u)) s| +
        μ * ε * (T * 1) +
        μ * |halfLineConv (fun u ↦ Real.exp (-α * u) * (k u - K u))
          (fun u ↦ Real.exp (-α * u) * y_μ u) s| := by
  intro s hs
  have h1 := hyε_eq s hs.1
  have h2 := hy_eq s hs.1
  have hconv_sub : halfLineConv K y_ε s - halfLineConv k y_μ s =
      halfLineConv K (y_ε - y_μ) s - halfLineConv (k - K) y_μ s := by
    have hi_K_yε : IntegrableOn (fun u ↦ K u * y_ε (s - u)) (Icc 0 s) :=
      ((hK_cont.continuousOn.mono Icc_subset_Ici_self).mul
        ((hyε_cont.mono Icc_subset_Ici_self).comp (continuousOn_const.sub continuousOn_id)
          (s := Icc 0 s) fun u hu ↦ ⟨sub_nonneg.mpr hu.2, sub_le_self s hu.1⟩)).integrableOn_Icc
    have hi_K_yμ : IntegrableOn (fun u ↦ K u * y_μ (s - u)) (Icc 0 s) :=
      ((hK_cont.continuousOn.mono Icc_subset_Ici_self).mul
        ((hy_cont.mono Icc_subset_Ici_self).comp (continuousOn_const.sub continuousOn_id)
          (s := Icc 0 s) fun u hu ↦ ⟨sub_nonneg.mpr hu.2, sub_le_self s hu.1⟩)).integrableOn_Icc
    have hi_k_yμ : IntegrableOn (fun u ↦ k u * y_μ (s - u)) (Icc 0 s) := by
      rcases isCompact_Icc.exists_bound_of_continuousOn
        (s := Icc 0 s) (hy_cont.mono Icc_subset_Ici_self) with ⟨B, hB⟩
      have hks := locallyIntegrableOn_Ici_iff.mp hk_loc s hs.1
      refine (hks.norm.mul_const (max B 0)).mono'
        (hks.aestronglyMeasurable.mul
          (((hy_cont.mono Icc_subset_Ici_self).comp (continuousOn_const.sub continuousOn_id)
            (s := Icc 0 s)
            fun u hu ↦ ⟨sub_nonneg.mpr hu.2, sub_le_self s hu.1⟩).aestronglyMeasurable
            measurableSet_Icc)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((hB (s - u) ⟨sub_nonneg.mpr hu.2, sub_le_self s hu.1⟩).trans (le_max_left B 0))
        (norm_nonneg _)
    rw [halfLineConv_sub_right hi_K_yε hi_K_yμ, halfLineConv_sub_left hi_k_yμ hi_K_yμ]; ring
  have hlin : y_ε s - y_μ s =
      -μ * halfLineConv K (y_ε - y_μ) s + μ * ε * s + μ * halfLineConv (k - K) y_μ s := by
    have hsub :
        μ⁻¹ * (y_ε s - y_μ s) + (halfLineConv K y_ε s - halfLineConv k y_μ s) = ε * s := by
      linarith
    rw [hconv_sub] at hsub
    have hm := congr_arg (μ * ·) hsub
    have hcancel : μ * (μ⁻¹ * (y_ε s - y_μ s)) = y_ε s - y_μ s := mul_inv_cancel_left₀ hμ.ne' _
    linarith
  let eT := fun u ↦ Real.exp (-α * u) * (y_ε u - y_μ u)
  let KT := fun u ↦ Real.exp (-α * u) * K u
  let dT := fun u ↦ Real.exp (-α * u) * (k u - K u)
  let yT := fun u ↦ Real.exp (-α * u) * y_μ u
  have hexp_eq : eT s = -μ * halfLineConv KT eT s + μ * ε * (Real.exp (-α * s) * s) +
      μ * halfLineConv dT yT s := by
    dsimp only [eT]; rw [hlin]
    have he1 := exp_mul_halfLineConv K (y_ε - y_μ) α s
    have he2 := exp_mul_halfLineConv (k - K) y_μ α s
    dsimp only [KT, dT, yT, Pi.sub_apply] at he1 he2 ⊢
    linear_combination -μ * he1 + μ * he2
  change |eT s| ≤ μ * |halfLineConv KT eT s| + μ * ε * (T * 1) + μ * |halfLineConv dT yT s|
  rw [hexp_eq]
  have habs1 : |-μ * halfLineConv KT eT s + μ * ε * (Real.exp (-α * s) * s) +
      μ * halfLineConv dT yT s| ≤
      |-μ * halfLineConv KT eT s| + |μ * ε * (Real.exp (-α * s) * s)| +
        |μ * halfLineConv dT yT s| :=
    (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
  rw [abs_mul, abs_neg, abs_of_pos hμ, abs_mul, abs_mul, abs_of_pos hμ, abs_of_pos hε,
    abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hs.1, abs_mul, abs_of_pos hμ] at habs1
  have hexp_le : Real.exp (-α * s) * s ≤ T * 1 := by
    have hle1 : Real.exp (-α * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
    nlinarith [hs.2, Real.exp_pos (-α * s)]
  linarith [mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hμ.le hε.le)]

private lemma exp_tilt_volterra_integral_bound {k K y_μ y_ε : ℝ → ℝ} {μ ε α T : ℝ}
    (hμ : 0 < μ) (hε : 0 < ε) (hα : 0 < α) (hT : 0 ≤ T)
    (hk_loc : LocallyIntegrableOn k (Ici 0) volume)
    (hK_cont : Continuous K) (hK_nn : ∀ t, 0 ≤ K t) (hK_le : ∀ t > 0, K t ≤ k t)
    (hα_k : μ * ∫ s in Icc 0 T, Real.exp (-α * s) * k s ≤ 1 / 2)
    (hy_cont : ContinuousOn y_μ (Ici 0)) (hyε_cont : ContinuousOn y_ε (Ici 0))
    (hy_eq : ∀ s ≥ 0, μ⁻¹ * y_μ s + halfLineConv k y_μ s = 1)
    (hyε_eq : ∀ s ≥ 0, μ⁻¹ * y_ε s + halfLineConv K y_ε s = 1 + ε * s) :
    ∫ s in Icc 0 T, |Real.exp (-α * s) * (y_ε s - y_μ s)| ≤
      2 * μ * ε * (T * (T + 1)) +
        2 * μ * (∫ s in Icc 0 T, |Real.exp (-α * s) * y_μ s|) * ∫ s in Icc 0 T, |k s - K s| := by
  let eT : ℝ → ℝ := fun s ↦ Real.exp (-α * s) * (y_ε s - y_μ s)
  let KT : ℝ → ℝ := fun s ↦ Real.exp (-α * s) * K s
  let dT : ℝ → ℝ := fun s ↦ Real.exp (-α * s) * (k s - K s)
  let yT : ℝ → ℝ := fun s ↦ Real.exp (-α * s) * y_μ s
  let Y_norm := ∫ s in Icc 0 T, |yT s|
  have heT_loc : LocallyIntegrableOn eT (Ici 0) volume :=
    locallyIntegrableOn_Ici_iff.mpr fun U _ ↦
      ((Continuous.continuousOn (by fun_prop)).mul
        ((hyε_cont.sub hy_cont).mono Icc_subset_Ici_self)).integrableOn_Icc
  have hKT_loc : LocallyIntegrableOn KT (Ici 0) volume :=
    locallyIntegrableOn_Ici_iff.mpr fun U _ ↦ (by fun_prop : Continuous KT).integrableOn_Icc
  have hdT_loc : LocallyIntegrableOn dT (Ici 0) volume :=
    locallyIntegrableOn_Ici_iff.mpr fun U hU ↦ by
      have hkU := (locallyIntegrableOn_Ici_iff.mp hk_loc U hU).sub hK_cont.integrableOn_Icc
      exact ((hkU.norm.const_mul 1).mono'
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul hkU.aestronglyMeasurable)
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
            dsimp only [dT, Pi.sub_apply]
            rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_right
              (Real.exp_le_one_iff.mpr (by nlinarith [hu.1])) (norm_nonneg _)))
  have hyT_loc : LocallyIntegrableOn yT (Ici 0) volume :=
    locallyIntegrableOn_Ici_iff.mpr fun U _ ↦
      ((Continuous.continuousOn (by fun_prop)).mul
        (hy_cont.mono Icc_subset_Ici_self)).integrableOn_Icc
  have heT_id := exp_tilt_volterra_pointwise_bound hμ hε hα hT hk_loc hK_cont hy_cont hyε_cont
    hy_eq hyε_eq
  have hi_lhs : IntegrableOn (fun s ↦ |eT s|) (Icc 0 T) :=
    (locallyIntegrableOn_Ici_iff.mp heT_loc T hT).norm
  have hi_KTeT : IntegrableOn (fun s ↦ |halfLineConv KT eT s|) (Icc 0 T) :=
    (locallyIntegrableOn_Ici_iff.mp (locallyIntegrableOn_halfLineConv hKT_loc heT_loc) T hT).norm
  have hi_dTyT : IntegrableOn (fun s ↦ |halfLineConv dT yT s|) (Icc 0 T) :=
    (locallyIntegrableOn_Ici_iff.mp (locallyIntegrableOn_halfLineConv hdT_loc hyT_loc) T hT).norm
  have hi1 : IntegrableOn (fun s ↦ μ * |halfLineConv KT eT s|) (Icc 0 T) :=
    hi_KTeT.const_mul μ
  have hi2 : IntegrableOn (fun _ : ℝ ↦ μ * ε * (T * 1)) (Icc 0 T) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hi3 : IntegrableOn (fun s ↦ μ * |halfLineConv dT yT s|) (Icc 0 T) :=
    hi_dTyT.const_mul μ
  have hi12 : IntegrableOn (fun s ↦ μ * |halfLineConv KT eT s| + μ * ε * (T * 1)) (Icc 0 T) :=
    hi1.add hi2
  have hI0 := setIntegral_mono_on hi_lhs (hi12.add hi3) measurableSet_Icc heT_id
  have hI : ∫ s in Icc 0 T, |eT s| ≤
      (μ * ∫ s in Icc 0 T, |halfLineConv KT eT s|) +
        T * (μ * ε * (T * 1)) + (μ * ∫ s in Icc 0 T, |halfLineConv dT yT s|) := by
    refine hI0.trans_eq ?_
    change ∫ s in Icc 0 T, (μ * |halfLineConv KT eT s| + μ * ε * (T * 1)) +
        μ * |halfLineConv dT yT s| = _
    rw [integral_add hi12 hi3, integral_add hi1 hi2, setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hT,
      integral_const_mul, integral_const_mul]
  have hY1 := setIntegral_Icc_abs_halfLineConv_le_loc hKT_loc heT_loc hT
  have hY2 := setIntegral_Icc_abs_halfLineConv_le_loc hdT_loc hyT_loc hT
  have hKT_le : μ * ∫ s in Icc 0 T, |KT s| ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left ?_ hμ.le).trans hα_k
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have h_exp_k : IntegrableOn (fun s ↦ Real.exp (-α * s) * k s) (Icc 0 T) :=
      (locallyIntegrableOn_Ici_iff.mp hk_loc T hT).norm.mono'
        ((by fun_prop : Continuous fun s ↦ Real.exp (-α * s)).aestronglyMeasurable.mul
          (locallyIntegrableOn_Ici_iff.mp hk_loc T hT).aestronglyMeasurable)
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact mul_le_of_le_one_left (norm_nonneg _)
              (Real.exp_le_one_iff.mpr (by nlinarith [hs.1])))
    refine setIntegral_mono_on
      (IntegrableOn.mono_set (locallyIntegrableOn_Ici_iff.mp hKT_loc T hT).norm
        Ioc_subset_Icc_self)
      (IntegrableOn.mono_set h_exp_k Ioc_subset_Icc_self)
      measurableSet_Ioc fun s hs ↦ ?_
    dsimp only [KT]
    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hK_nn s)]
    exact mul_le_mul_of_nonneg_left (hK_le s hs.1) (Real.exp_pos _).le
  have hdT_le : ∫ s in Icc 0 T, |dT s| ≤ ∫ s in Icc 0 T, |k s - K s| := by
    refine setIntegral_mono_on (locallyIntegrableOn_Ici_iff.mp hdT_loc T hT).norm
      ((locallyIntegrableOn_Ici_iff.mp hk_loc T hT).sub hK_cont.integrableOn_Icc).norm
      measurableSet_Icc fun s hs ↦ ?_
    dsimp only [dT]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [hs.1]))
  have hstep1 :
      μ * ∫ s in Icc 0 T, |halfLineConv KT eT s| ≤ (1 / 2) * ∫ s in Icc 0 T, |eT s| := by
    calc μ * ∫ s in Icc 0 T, |halfLineConv KT eT s|
      _ ≤ (μ * ∫ s in Icc 0 T, |KT s|) * ∫ s in Icc 0 T, |eT s| :=
          (mul_le_mul_of_nonneg_left hY1 hμ.le).trans_eq (mul_assoc _ _ _).symm
      _ ≤ (1 / 2) * ∫ s in Icc 0 T, |eT s| :=
          mul_le_mul_of_nonneg_right hKT_le
            (setIntegral_nonneg measurableSet_Icc fun s _ ↦ abs_nonneg (eT s))
  have hstep2 : μ * ∫ s in Icc 0 T, |halfLineConv dT yT s| ≤
      μ * Y_norm * ∫ s in Icc 0 T, |k s - K s| := by
    have hnn_y : 0 ≤ Y_norm := setIntegral_nonneg measurableSet_Icc fun s _ ↦ abs_nonneg (yT s)
    calc μ * ∫ s in Icc 0 T, |halfLineConv dT yT s|
      _ ≤ μ * ((∫ s in Icc 0 T, |dT s|) * Y_norm) := mul_le_mul_of_nonneg_left hY2 hμ.le
      _ ≤ μ * ((∫ s in Icc 0 T, |k s - K s|) * Y_norm) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdT_le hnn_y) hμ.le
      _ = μ * Y_norm * ∫ s in Icc 0 T, |k s - K s| := by ring
  have hT_le : T * (μ * ε * (T * 1)) ≤ μ * ε * (T * (T + 1)) := by
    nlinarith [mul_nonneg hμ.le hε.le]
  linarith

private lemma volterra_sol_one_nonneg {k : ℝ → ℝ}
    (hk_loc : LocallyIntegrableOn k (Ici 0) volume)
    (hk_nn : ∀ t > 0, 0 ≤ k t) (hk_anti : AntitoneOn k (Ioi 0)) {μ : ℝ} (hμ : 0 < μ) :
    ContinuousOn (volterraSolOne k μ) (Ici 0) ∧
      (∀ t ≥ 0, μ⁻¹ * volterraSolOne k μ t + halfLineConv k (volterraSolOne k μ) t = 1) ∧
      (∀ t ≥ 0, 0 ≤ volterraSolOne k μ t) := by
  rcases volterra_sol_continuousOn hμ hk_loc (continuousOn_const (c := (1 : ℝ))) with
    ⟨hy_cont₀, hy_eq₀⟩
  have hy_cont : ContinuousOn (volterraSolOne k μ) (Ici 0) := hy_cont₀
  have hy_eq : ∀ t ≥ 0, μ⁻¹ * volterraSolOne k μ t + halfLineConv k (volterraSolOne k μ) t = 1 :=
    hy_eq₀
  refine ⟨hy_cont, hy_eq, fun t₀ ht₀ ↦ ?_⟩
  by_contra! hneg
  rcases neg_integral_of_continuousOn_neg hy_cont ht₀ hneg with ⟨r, hr_pos, hr_le, hint_neg⟩
  let T := t₀ + 1
  have hT : 0 ≤ T := by positivity
  rcases single_avg_approx hk_loc hk_nn hk_anti hT with
    ⟨K, g_d, hK_cont, hK_nn, hK_le, hgd_loc, hgd_np, hK_ftc, hK_L1⟩
  rcases exists_measurable_ae_eq_Ici hk_loc with ⟨k_m, hk_m, _, hk_ae⟩
  let kT : ℝ → ℝ := (Icc 0 T).indicator k_m
  have hkT_i : IntegrableOn kT (Ici 0) :=
    ((integrable_indicator_iff measurableSet_Icc).mpr
      ((locallyIntegrableOn_Ici_iff.mp hk_loc T hT).congr_fun_ae
        (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hk_ae.symm))).integrableOn
  rcases exists_pos_exp_tilt_abs_lt_half (hk_m.indicator measurableSet_Icc) hkT_i μ hμ.le with
    ⟨α, hα, hα_lt⟩
  have hα_k : μ * ∫ s in Icc 0 T, Real.exp (-α * s) * k s ≤ 1 / 2 := by
    have heq : ∫ s in Ici 0, Real.exp (-α * s) * (μ * |kT s|) =
        μ * ∫ s in Icc 0 T, Real.exp (-α * s) * k s := by
      have h1 : (fun s ↦ Real.exp (-α * s) * (μ * |kT s|)) =
          (Icc 0 T).indicator fun s ↦ μ * (Real.exp (-α * s) * |k_m s|) :=
        funext fun s ↦ by
          by_cases hs : s ∈ Icc 0 T
          · simp [kT, hs]; ring
          · simp [kT, hs]
      rw [h1, setIntegral_indicator measurableSet_Icc,
        inter_eq_self_of_subset_right Icc_subset_Ici_self, integral_const_mul]
      congr 1
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae_restrict_of_subset
          (Ioc_subset_Icc_self.trans Icc_subset_Ici_self) hk_ae] with s hs hks
      rw [hks, abs_of_nonneg (hk_nn s hs.1)]
    linarith
  let Y_norm := ∫ s in Icc 0 T, |Real.exp (-α * s) * volterraSolOne k μ s|
  have hlim_zero : Tendsto (fun ε : ℝ ↦ Real.exp (α * T) *
      (2 * μ * ε * (T * (T + 1)) + 2 * μ * Y_norm * ∫ s in Icc 0 T, |k s - K ε s|))
      (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ ↦ 2 * μ * ε * (T * (T + 1))) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_id : Tendsto (fun ε : ℝ ↦ ε) (𝓝 0) (𝓝 0))).const_mul (2 * μ)).mul_const
        (T * (T + 1))
    have h2 := hK_L1.const_mul (2 * μ * Y_norm)
    rw [mul_zero] at h2
    simpa using (h1.add h2).const_mul (Real.exp (α * T))
  have hlim_add : Tendsto (fun ε : ℝ ↦ (∫ s in Icc t₀ (t₀ + r), volterraSolOne k μ s) +
      Real.exp (α * T) *
        (2 * μ * ε * (T * (T + 1)) + 2 * μ * Y_norm * ∫ s in Icc 0 T, |k s - K ε s|))
      (𝓝[>] 0) (𝓝 (∫ s in Icc t₀ (t₀ + r), volterraSolOne k μ s)) := by
    simpa only [add_zero] using
      hlim_zero.const_add (∫ s in Icc t₀ (t₀ + r), volterraSolOne k μ s)
  have hint_ge : 0 ≤ ∫ s in Icc t₀ (t₀ + r), volterraSolOne k μ s := by
    refine ge_of_tendsto hlim_add (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_)
    let g_ε : ℝ → ℝ := fun s ↦ 1 + ε * s
    let y_ε : ℝ → ℝ := fun s ↦ μ * (g_ε s - μ * halfLineConv g_ε (scalarResolvent μ (K ε)) s)
    have hKε_loc : LocallyIntegrableOn (K ε) (Ici 0) volume :=
      locallyIntegrableOn_Ici_iff.mpr fun U _ ↦ (hK_cont ε hε).integrableOn_Icc
    rcases volterra_sol_continuousOn hμ hKε_loc (by fun_prop : ContinuousOn g_ε (Ici 0)) with
      ⟨hyε_cont, hyε_eq⟩
    have hyε_pos : ∀ s ≥ 0, 0 < y_ε s :=
      pos_of_antitone_avg_volterra (hgd_loc ε hε) (hgd_np ε hε)
        (hK_ftc ε hε) hμ hε hyε_cont hyε_eq
    have hint_eT := exp_tilt_volterra_integral_bound hμ hε hα hT hk_loc (hK_cont ε hε)
      (hK_nn ε hε) (hK_le ε hε) hα_k hy_cont hyε_cont hy_eq hyε_eq
    have hsub_Icc : Icc t₀ (t₀ + r) ⊆ Icc 0 T := Icc_subset_Icc ht₀ (by dsimp only [T]; linarith)
    have hyε_int_nn : 0 ≤ ∫ s in Icc t₀ (t₀ + r), y_ε s :=
      setIntegral_nonneg measurableSet_Icc fun s hs ↦ (hyε_pos s (ht₀.trans hs.1)).le
    let eT : ℝ → ℝ := fun s ↦ Real.exp (-α * s) * (y_ε s - volterraSolOne k μ s)
    have heT_int : IntegrableOn (fun s ↦ |eT s|) (Icc 0 T) :=
      (((Continuous.continuousOn (by fun_prop)).mul
        ((hyε_cont.sub hy_cont).mono Icc_subset_Ici_self)).integrableOn_Icc).norm
    have hdiff_le : ∫ s in Icc t₀ (t₀ + r), (y_ε s - volterraSolOne k μ s) ≤
        Real.exp (α * T) * ∫ s in Icc 0 T, |eT s| := by
      have h1 : ∫ s in Icc t₀ (t₀ + r), (y_ε s - volterraSolOne k μ s) ≤
          ∫ s in Icc t₀ (t₀ + r), Real.exp (α * T) * |eT s| := by
        refine setIntegral_mono_on
          (IntegrableOn.mono_set
            (((hyε_cont.sub hy_cont).mono Icc_subset_Ici_self).integrableOn_Icc (μ := volume))
            hsub_Icc)
          (IntegrableOn.mono_set (heT_int.const_mul (Real.exp (α * T))) hsub_Icc)
          measurableSet_Icc fun s hs ↦ ?_
        have hsT := hsub_Icc hs
        dsimp only [eT]
        rw [abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc, ← Real.exp_add]
        exact (le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _)
          (Real.one_le_exp (by nlinarith [hsT.2])))
      rw [integral_const_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (setIntegral_mono_set heT_int (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (Eventually.of_forall fun _ hs ↦ hsub_Icc hs))
        (Real.exp_pos _).le)
    have hsplit := integral_sub
      (IntegrableOn.mono_set
        ((hyε_cont.mono Icc_subset_Ici_self).integrableOn_Icc (μ := volume) (a := 0) (b := T))
        hsub_Icc)
      (IntegrableOn.mono_set
        ((hy_cont.mono Icc_subset_Ici_self).integrableOn_Icc (μ := volume) (a := 0) (b := T))
        hsub_Icc)
    linarith [mul_le_mul_of_nonneg_left hint_eT (Real.exp_pos (α * T)).le]
  linarith

private lemma volterra_sol_one_tile_bound {k : ℝ → ℝ}
    (hk_loc : LocallyIntegrableOn k (Ici 0) volume)
    (hk_nn : ∀ t > 0, 0 ≤ k t) (hk_anti : AntitoneOn k (Ioi 0))
    {τ : ℝ} (hτ_pos : 0 < τ) (hkτ : 0 < k τ) {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    ∫ s in Icc ((n : ℝ) * τ) (((n : ℝ) + 1) * τ), volterraSolOne k μ s ≤ (k τ)⁻¹ := by
  rcases volterra_sol_one_nonneg hk_loc hk_nn hk_anti hμ with ⟨hy_cont, hy_eq, hy_nn⟩
  have ht_pos : 0 < ((n : ℝ) + 1) * τ := by positivity
  have hconv_le : halfLineConv k (volterraSolOne k μ) (((n : ℝ) + 1) * τ) ≤ 1 := by
    linarith [hy_eq (((n : ℝ) + 1) * τ) ht_pos.le,
      mul_nonneg (inv_nonneg.mpr hμ.le) (hy_nn _ ht_pos.le)]
  have hsub : Ico ((n : ℝ) * τ) (((n : ℝ) + 1) * τ) ⊆ Ico 0 (((n : ℝ) + 1) * τ) :=
    Ico_subset_Ico_left (by positivity)
  have hks_int : IntegrableOn (fun s ↦ volterraSolOne k μ s * k (((n : ℝ) + 1) * τ - s))
      (Ico 0 (((n : ℝ) + 1) * τ)) := by
    rcases isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc 0 (((n : ℝ) + 1) * τ)) (hy_cont.mono Icc_subset_Ici_self) with ⟨B, hB⟩
    have hk_sub : IntegrableOn (fun s ↦ k (((n : ℝ) + 1) * τ - s))
        (Icc 0 (((n : ℝ) + 1) * τ)) := by
      rw [← intervalIntegrable_iff_integrableOn_Icc_of_le ht_pos.le]
      have h := (intervalIntegrable_of_locIntegrableOn hk_loc le_rfl ht_pos.le).comp_sub_left
        (((n : ℝ) + 1) * τ)
      simpa only [sub_self, sub_zero] using h.symm
    refine IntegrableOn.mono_set ((hk_sub.norm.const_mul (max B 0)).mono'
      (((hy_cont.mono Icc_subset_Ici_self).aestronglyMeasurable measurableSet_Icc).mul
        hk_sub.aestronglyMeasurable) ?_) Ico_subset_Icc_self
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hB s hs).trans (le_max_left B 0)) (norm_nonneg _)
  have hlow : k τ * ∫ s in Icc ((n : ℝ) * τ) (((n : ℝ) + 1) * τ), volterraSolOne k μ s ≤
      halfLineConv k (volterraSolOne k μ) (((n : ℝ) + 1) * τ) := by
    rw [halfLineConv_comm, halfLineConv_apply,
      ← Measure.restrict_congr_set Ico_ae_eq_Icc,
      ← Measure.restrict_congr_set Ico_ae_eq_Icc, ← integral_const_mul]
    refine (setIntegral_mono_on
      (IntegrableOn.mono_set
        (((hy_cont.mono Icc_subset_Ici_self).integrableOn_Icc (μ := volume) (a := 0)
          (b := ((n : ℝ) + 1) * τ)).const_mul (k τ))
        (Ico_subset_Icc_self.trans (Icc_subset_Icc_left (by positivity))))
      (hks_int.mono_set hsub) measurableSet_Ico fun s hs ↦ ?_).trans
      (setIntegral_mono_set hks_int
        (ae_restrict_of_forall_mem measurableSet_Ico fun s hs ↦
          mul_nonneg (hy_nn s hs.1) (hk_nn _ (sub_pos.mpr hs.2)))
        (Eventually.of_forall fun _ hs ↦ hsub hs))
    rw [mul_comm (k τ)]
    exact mul_le_mul_of_nonneg_left
      (hk_anti (sub_pos.mpr hs.2) hτ_pos (by linarith [hs.1]))
      (hy_nn s (le_trans (by positivity) hs.1))
  rw [inv_eq_one_div, le_div_iff₀ hkτ, mul_comm]
  exact hlow.trans hconv_le

private lemma volterra_sol_one_bound_Icc {k : ℝ → ℝ}
    (hk_loc : LocallyIntegrableOn k (Ici 0) volume)
    (hk_nn : ∀ t > 0, 0 ≤ k t) (hk_anti : AntitoneOn k (Ioi 0))
    {τ : ℝ} (hτ_pos : 0 < τ) (hkτ : 0 < k τ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C ≥ 0, ∀ μ > 0, ∫ s in Icc 0 T, |volterraSolOne k μ s| ≤ C := by
  let N : ℕ := ⌈T / τ⌉₊
  refine ⟨(N : ℝ) * (k τ)⁻¹, by positivity, fun μ hμ ↦ ?_⟩
  rcases volterra_sol_one_nonneg hk_loc hk_nn hk_anti hμ with ⟨hy_cont, _, hy_nn⟩
  have hNT : T ≤ (N : ℝ) * τ := (div_le_iff₀ hτ_pos).mp (Nat.le_ceil (T / τ))
  have h1 : ∫ s in Icc 0 T, |volterraSolOne k μ s| ≤
      ∫ s in (0 : ℝ)..((N : ℝ) * τ), volterraSolOne k μ s := by
    rw [setIntegral_congr_fun measurableSet_Icc fun s hs ↦ abs_of_nonneg (hy_nn s hs.1),
      intervalIntegral.integral_of_le (hT.trans hNT),
      ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact setIntegral_mono_set
      (IntegrableOn.mono_set
        ((hy_cont.mono Icc_subset_Ici_self).integrableOn_Icc (μ := volume) (a := 0)
          (b := (N : ℝ) * τ))
        Ioc_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hy_nn s hs.1.le)
      (Eventually.of_forall fun s hs ↦ ⟨hs.1, hs.2.trans hNT⟩)
  have hsum : ∀ m : ℕ,
      ∫ s in (0 : ℝ)..((m : ℝ) * τ), volterraSolOne k μ s ≤ (m : ℝ) * (k τ)⁻¹ := by
    intro m
    induction m with
    | zero => simp
    | succ j ih =>
        have hy_ext_c : Continuous (fun s ↦ volterraSolOne k μ (max s 0)) :=
          hy_cont.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hy_ext_c.intervalIntegrable (μ := volume) 0 ((j : ℝ) * τ))
          (hy_ext_c.intervalIntegrable (μ := volume) ((j : ℝ) * τ) (((j : ℝ) + 1) * τ))
        have heq1 : ∫ s in (0 : ℝ)..((j : ℝ) * τ), volterraSolOne k μ (max s 0) =
            ∫ s in (0 : ℝ)..((j : ℝ) * τ), volterraSolOne k μ s := by
          rw [intervalIntegral.integral_of_le (by positivity),
            intervalIntegral.integral_of_le (by positivity)]
          exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
            congr_arg (volterraSolOne k μ) (max_eq_left hs.1.le)
        have heq2 : ∫ s in ((j : ℝ) * τ)..(((j : ℝ) + 1) * τ), volterraSolOne k μ (max s 0) =
            ∫ s in Icc ((j : ℝ) * τ) (((j : ℝ) + 1) * τ), volterraSolOne k μ s := by
          rw [intervalIntegral.integral_of_le (by linarith [hτ_pos]),
            ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
          exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
            congr_arg (volterraSolOne k μ) (max_eq_left (le_trans (by positivity) hs.1.le))
        have heq3 : ∫ s in (0 : ℝ)..(((j + 1 : ℕ) : ℝ) * τ), volterraSolOne k μ s =
            ∫ s in (0 : ℝ)..(((j : ℝ) + 1) * τ), volterraSolOne k μ (max s 0) := by
          push_cast
          rw [intervalIntegral.integral_of_le (by positivity),
            intervalIntegral.integral_of_le (by positivity)]
          exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
            congr_arg (volterraSolOne k μ) (max_eq_left hs.1.le).symm
        rw [heq3, ← hadj, heq1, heq2, Nat.cast_succ]
        exact (add_le_add ih
          (volterra_sol_one_tile_bound hk_loc hk_nn hk_anti hτ_pos hkτ hμ j)).trans_eq
          (by ring)
  exact h1.trans (hsum N)

private lemma halfLineConv_one_sub_volterra_sol_eq {k ℓ : ℝ → ℝ}
    (hk_loc : LocallyIntegrableOn k (Ici 0) volume)
    (hk_nn : ∀ t > 0, 0 ≤ k t) (hk_anti : AntitoneOn k (Ioi 0))
    (hℓ_loc : LocallyIntegrableOn ℓ (Ici 0) volume)
    (hconv : ∀ᵐ t ∂(volume.restrict (Ioi 0)), halfLineConv k ℓ t = 1)
    {μ : ℝ} (hμ : 0 < μ) {t : ℝ} (ht : 0 ≤ t) :
    halfLineConv 1 ℓ t - halfLineConv 1 (volterraSolOne k μ) t =
      μ⁻¹ * halfLineConv ℓ (volterraSolOne k μ) t := by
  rcases volterra_sol_one_nonneg hk_loc hk_nn hk_anti hμ with ⟨hy_cont, hy_eq, _⟩
  have hy_loc : LocallyIntegrableOn (volterraSolOne k μ) (Ici 0) volume :=
    locallyIntegrableOn_Ici_iff.mpr fun U _ ↦ (hy_cont.mono Icc_subset_Ici_self).integrableOn_Icc
  have hconv_Ici : halfLineConv k ℓ =ᵐ[volume.restrict (Ici 0)] (1 : ℝ → ℝ) := by
    rwa [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  have hae : (fun s ↦ halfLineConv 1 (volterraSolOne k μ) s +
      μ⁻¹ * halfLineConv ℓ (volterraSolOne k μ) s) =ᵐ[volume.restrict (Ici 0)]
      halfLineConv 1 ℓ := by
    filter_upwards [ae_halfLineConv_assoc_loc hℓ_loc hk_loc hy_loc,
      ae_halfLineConv_add_right_loc hℓ_loc (locallyIntegrableOn_halfLineConv hk_loc hy_loc)
        (locallyIntegrableOn_const_mul hy_loc μ⁻¹)] with s hassoc hadd
    have h1 : halfLineConv 1 (volterraSolOne k μ) s =
        halfLineConv (halfLineConv ℓ k) (volterraSolOne k μ) s :=
      halfLineConv_congr_ae_Ici
        (hconv_Ici.symm.trans (Eventually.of_forall fun u ↦ halfLineConv_comm k ℓ u))
        (Eventually.of_forall fun _ ↦ rfl) s
    have hsum_ae : (halfLineConv k (volterraSolOne k μ) + fun u ↦ μ⁻¹ * volterraSolOne k μ u)
        =ᵐ[volume.restrict (Ici 0)] (1 : ℝ → ℝ) :=
      ae_restrict_of_forall_mem measurableSet_Ici fun u hu ↦ by
        simp only [Pi.add_apply, Pi.one_apply]; linarith [hy_eq u hu]
    simp only [Pi.add_apply] at hadd
    rw [h1, hassoc, ← halfLineConv_mul_const, ← hadd,
      halfLineConv_congr_ae_Ici (Eventually.of_forall fun _ ↦ rfl) hsum_ae s,
      halfLineConv_comm ℓ 1 s]
  have heq := eqOn_Ici_of_continuousOn_of_ae_eq
    ((continuousOn_halfLineConv_of_continuousOn_left continuousOn_const hy_loc).add
      (continuousOn_const.mul
        ((continuousOn_halfLineConv_of_continuousOn_left hy_cont hℓ_loc).congr
          fun u _ ↦ halfLineConv_comm ℓ (volterraSolOne k μ) u)))
    (continuousOn_halfLineConv_of_continuousOn_left continuousOn_const hℓ_loc)
    hae ht
  change halfLineConv 1 (volterraSolOne k μ) t + μ⁻¹ * halfLineConv ℓ (volterraSolOne k μ) t =
    halfLineConv 1 ℓ t at heq
  linarith

private lemma monotoneOn_halfLineConv_one_of_antitone_conv_ae_one {k ℓ : ℝ → ℝ}
    (hk_loc : LocallyIntegrableOn k (Ici 0) volume)
    (hk_nn : ∀ t > 0, 0 ≤ k t) (hk_anti : AntitoneOn k (Ioi 0))
    {τ : ℝ} (hτ_pos : 0 < τ) (hkτ : 0 < k τ)
    (hℓ_loc : LocallyIntegrableOn ℓ (Ici 0) volume)
    (hconv : ∀ᵐ t ∂(volume.restrict (Ioi 0)), halfLineConv k ℓ t = 1) :
    MonotoneOn (halfLineConv 1 ℓ) (Ici 0) := by
  intro a (ha : 0 ≤ a) b (hb : 0 ≤ b) hab
  let L₁_ext : ℝ → ℝ := fun t ↦ halfLineConv 1 ℓ (max t 0)
  have hL₁_cont : Continuous L₁_ext :=
    (continuousOn_halfLineConv_of_continuousOn_left continuousOn_const hℓ_loc).comp_continuous
      (continuous_id.max continuous_const) fun t ↦ le_max_right t 0
  have havg_le : ∀ h > 0, h⁻¹ * (∫ u in a..(a + h), L₁_ext u) ≤
      h⁻¹ * ∫ u in b..(b + h), L₁_ext u := by
    intro h hh
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hh.le)
    let T := b + h
    have hT : 0 ≤ T := by positivity
    rcases volterra_sol_one_bound_Icc hk_loc hk_nn hk_anti hτ_pos hkτ hT with ⟨C, _, hC⟩
    have hL1_μ : ∀ μ > 0,
        ∫ t in Icc 0 T, |halfLineConv 1 ℓ t - halfLineConv 1 (volterraSolOne k μ) t| ≤
          μ⁻¹ * ((∫ s in Icc 0 T, |ℓ s|) * C) := by
      intro μ hμ
      rcases volterra_sol_one_nonneg hk_loc hk_nn hk_anti hμ with ⟨hy_cont, _, _⟩
      have hy_loc : LocallyIntegrableOn (volterraSolOne k μ) (Ici 0) volume :=
        locallyIntegrableOn_Ici_iff.mpr fun U _ ↦
          (hy_cont.mono Icc_subset_Ici_self).integrableOn_Icc
      rw [setIntegral_congr_fun measurableSet_Icc fun t ht ↦ by
        rw [halfLineConv_one_sub_volterra_sol_eq hk_loc hk_nn hk_anti hℓ_loc hconv hμ ht.1,
          abs_mul, abs_of_pos (inv_pos.mpr hμ)],
        integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        ((setIntegral_Icc_abs_halfLineConv_le_loc hℓ_loc hy_loc hT).trans
          (mul_le_mul_of_nonneg_left (hC μ hμ)
            (setIntegral_nonneg measurableSet_Icc fun s _ ↦ abs_nonneg (ℓ s))))
        (inv_nonneg.mpr hμ.le)
    have hdiff_le : ∀ n : ℕ,
        (∫ u in a..(a + h), L₁_ext u) - ∫ u in b..(b + h), L₁_ext u ≤
          2 * (((n : ℝ) + 1)⁻¹ * ((∫ s in Icc 0 T, |ℓ s|) * C)) := by
      intro n
      let μ : ℝ := (n : ℝ) + 1
      have hμ : 0 < μ := by positivity
      rcases volterra_sol_one_nonneg hk_loc hk_nn hk_anti hμ with ⟨hy_cont, _, hy_nn⟩
      have hy_loc : LocallyIntegrableOn (volterraSolOne k μ) (Ici 0) volume :=
        locallyIntegrableOn_Ici_iff.mpr fun U _ ↦
          (hy_cont.mono Icc_subset_Ici_self).integrableOn_Icc
      let Y_ext : ℝ → ℝ := fun u ↦ halfLineConv 1 (volterraSolOne k μ) (max u 0)
      have hY_cont : Continuous Y_ext :=
        (continuousOn_halfLineConv_of_continuousOn_left continuousOn_const
          hy_loc).comp_continuous (continuous_id.max continuous_const) fun u ↦ le_max_right u 0
      have hY_mono : MonotoneOn (halfLineConv 1 (volterraSolOne k μ)) (Ici 0) := by
        intro x₁ (hx₁ : 0 ≤ x₁) x₂ _ hx₁₂
        rw [halfLineConv_comm 1 _ x₁, halfLineConv_comm 1 _ x₂,
          halfLineConv_eq_intervalIntegral _ _ hx₁,
          halfLineConv_eq_intervalIntegral _ _ (hx₁.trans hx₁₂)]
        have h0 : ∫ s in (0 : ℝ)..x₁, volterraSolOne k μ s * (1 : ℝ → ℝ) (x₁ - s) =
            ∫ s in (0 : ℝ)..x₁, volterraSolOne k μ s := by simp
        have h2 : ∫ s in (0 : ℝ)..x₂, volterraSolOne k μ s * (1 : ℝ → ℝ) (x₂ - s) =
            ∫ s in (0 : ℝ)..x₂, volterraSolOne k μ s := by simp
        rw [h0, h2, ← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_of_locIntegrableOn hy_loc le_rfl hx₁)
          (intervalIntegrable_of_locIntegrableOn hy_loc hx₁ hx₁₂)]
        refine le_add_of_nonneg_right ?_
        rw [intervalIntegral.integral_of_le hx₁₂]
        exact setIntegral_nonneg measurableSet_Ioc fun s hs ↦ hy_nn s (hx₁.trans hs.1.le)
      have hYa_le_Yb : ∫ u in a..(a + h), Y_ext u ≤ ∫ u in b..(b + h), Y_ext u := by
        have hYa : ∫ u in a..(a + h), Y_ext u = ∫ u in (0 : ℝ)..h, Y_ext (u + a) := by
          simpa only [zero_add, add_comm h a] using
            (intervalIntegral.integral_comp_add_right Y_ext a (a := 0) (b := h)).symm
        have hYb : ∫ u in b..(b + h), Y_ext u = ∫ u in (0 : ℝ)..h, Y_ext (u + b) := by
          simpa only [zero_add, add_comm h b] using
            (intervalIntegral.integral_comp_add_right Y_ext b (a := 0) (b := h)).symm
        rw [hYa, hYb, intervalIntegral.integral_of_le hh.le,
          intervalIntegral.integral_of_le hh.le]
        exact setIntegral_mono_on
          ((hY_cont.comp (continuous_id.add continuous_const)).integrableOn_Icc.mono_set
            Ioc_subset_Icc_self)
          ((hY_cont.comp (continuous_id.add continuous_const)).integrableOn_Icc.mono_set
            Ioc_subset_Icc_self)
          measurableSet_Ioc fun u hu ↦ by
            dsimp only [Y_ext]
            rw [max_eq_left (by linarith [hu.1, ha]), max_eq_left (by linarith [hu.1, hb])]
            exact hY_mono (mem_Ici.mpr (by linarith [hu.1, ha]))
              (mem_Ici.mpr (by linarith [hu.1, hb])) (by linarith [hab])
      have herr_sub : ∀ c : ℝ, 0 ≤ c → c + h ≤ T →
          |(∫ u in c..(c + h), L₁_ext u) - ∫ u in c..(c + h), Y_ext u| ≤
            ∫ t in Icc 0 T, |halfLineConv 1 ℓ t - halfLineConv 1 (volterraSolOne k μ) t| := by
        intro c hc hcT
        rw [← intervalIntegral.integral_sub (hL₁_cont.intervalIntegrable c (c + h))
            (hY_cont.intervalIntegrable c (c + h)),
          intervalIntegral.integral_of_le (by linarith)]
        refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
        rw [setIntegral_congr_fun measurableSet_Ioc
          (g := fun u ↦ |halfLineConv 1 ℓ u - halfLineConv 1 (volterraSolOne k μ) u|)
          fun u hu ↦ by
            dsimp only [L₁_ext, Y_ext]; rw [Real.norm_eq_abs, max_eq_left (hc.trans hu.1.le)]]
        exact setIntegral_mono_set
          (((continuousOn_halfLineConv_of_continuousOn_left continuousOn_const hℓ_loc).sub
            (continuousOn_halfLineConv_of_continuousOn_left continuousOn_const hy_loc)
            |>.mono Icc_subset_Ici_self).integrableOn_Icc.norm)
          (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (Eventually.of_forall fun u hu ↦ ⟨hc.trans hu.1.le, hu.2.trans hcT⟩)
      linarith [(le_abs_self _).trans (herr_sub a ha (by dsimp only [T]; linarith)),
        (neg_le_abs _).trans (herr_sub b hb le_rfl), hL1_μ μ hμ]
    have hlim0 : Tendsto (fun n : ℕ ↦
        2 * (((n : ℝ) + 1)⁻¹ * ((∫ s in Icc 0 T, |ℓ s|) * C))) atTop (𝓝 0) := by
      simpa using ((tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
          (tendsto_const_nhds (x := (1 : ℝ))))).mul_const
            ((∫ s in Icc 0 T, |ℓ s|) * C)).const_mul 2
    linarith [ge_of_tendsto hlim0 (Eventually.of_forall hdiff_le)]
  have hle_ext := ge_of_tendsto
    ((tendsto_inv_mul_integral_nhdsGT_zero hL₁_cont b).sub
      (tendsto_inv_mul_integral_nhdsGT_zero hL₁_cont a))
    (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦ sub_nonneg.mpr (havg_le h hh))
  dsimp only [L₁_ext] at hle_ext
  rw [max_eq_left ha, max_eq_left hb] at hle_ext
  linarith

private lemma ae_nonneg_of_antitone_conv_ae_one {k ℓ : ℝ → ℝ}
    (hk_loc : LocallyIntegrableOn k (Ici 0) volume)
    (hk_nn : ∀ t > 0, 0 ≤ k t) (hk_anti : AntitoneOn k (Ioi 0))
    (hpos : ∃ τ > 0, 0 < k τ) (hℓ_loc : LocallyIntegrableOn ℓ (Ici 0) volume)
    (hconv : ∀ᵐ t ∂(volume.restrict (Ioi 0)), halfLineConv k ℓ t = 1) :
    ∀ᵐ t ∂(volume.restrict (Ioi 0)), 0 ≤ ℓ t := by
  rcases hpos with ⟨τ, hτ_pos, hkτ⟩
  have hL₁_mono := monotoneOn_halfLineConv_one_of_antitone_conv_ae_one hk_loc hk_nn hk_anti
    hτ_pos hkτ hℓ_loc hconv
  let ℓ_ext : ℝ → ℝ := (Ici 0).indicator ℓ
  have hℓ_loc_all : LocallyIntegrable ℓ_ext volume := fun x ↦ by
    refine ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
    rw [← integrable_indicator_iff measurableSet_Icc]
    have hsub : Icc (x - 1) (x + 1) ∩ Ici 0 ⊆ Icc 0 (max (x + 1) 0) :=
      fun y hy ↦ ⟨hy.2, hy.1.2.trans (le_max_left _ _)⟩
    have heq : (Icc (x - 1) (x + 1)).indicator ℓ_ext =
        (Icc (x - 1) (x + 1) ∩ Ici 0).indicator ℓ :=
      funext fun y ↦ by by_cases hy : y ∈ Icc (x - 1) (x + 1) <;>
        by_cases hy0 : y ∈ Ici (0 : ℝ) <;> simp [ℓ_ext, hy, hy0]
    rw [heq, integrable_indicator_iff (measurableSet_Icc.inter measurableSet_Ici)]
    exact (locallyIntegrableOn_Ici_iff.mp hℓ_loc (max (x + 1) 0) (le_max_right _ _)).mono_set hsub
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae ((Besicovitch.vitaliFamily volume).ae_tendsto_average hℓ_loc_all)]
    with x (hx : 0 < x) havg
  have hnn : 0 ≤ ℓ_ext x := by
    refine ge_of_tendsto (havg.comp (Besicovitch.tendsto_filterAt volume x)) ?_
    filter_upwards [Ioo_mem_nhdsGT hx] with r hr
    rw [Function.comp_apply, Real.closedBall_eq_Icc, setAverage_eq, smul_eq_mul]
    refine mul_nonneg (inv_nonneg.mpr measureReal_nonneg) ?_
    have hxr_nn : 0 ≤ x - r := sub_nonneg.mpr hr.2.le
    have hcongr : ∫ y in Icc (x - r) (x + r), ℓ_ext y = ∫ y in (x - r)..(x + r), ℓ y := by
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc,
        intervalIntegral.integral_of_le (by linarith [hr.1])]
      exact setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ by
        have hy0 : y ∈ Ici (0 : ℝ) := hxr_nn.trans hy.1.le
        simp [ℓ_ext, indicator_of_mem hy0]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_locIntegrableOn hℓ_loc (a := 0) (b := x - r) le_rfl hxr_nn)
      (intervalIntegrable_of_locIntegrableOn hℓ_loc (a := x - r) (b := x + r) hxr_nn
        (by linarith [hr.1]))
    have h0a : ∫ y in (0 : ℝ)..(x - r), ℓ y = halfLineConv 1 ℓ (x - r) := by
      rw [halfLineConv_comm, halfLineConv_eq_intervalIntegral _ _ hxr_nn]; simp
    have h0b : ∫ y in (0 : ℝ)..(x + r), ℓ y = halfLineConv 1 ℓ (x + r) := by
      rw [halfLineConv_comm, halfLineConv_eq_intervalIntegral _ _ (by linarith [hr.1, hx])]; simp
    rw [hcongr]
    have h_mono := hL₁_mono (mem_Ici.mpr hxr_nn)
      (mem_Ici.mpr (by linarith [hr.1, hx] : 0 ≤ x + r)) (by linarith [hr.1] : x - r ≤ x + r)
    linarith
  have hx0 : x ∈ Ici (0 : ℝ) := hx.le
  dsimp only [ℓ_ext] at hnn
  rwa [indicator_of_mem hx0] at hnn

/-- Prüss's positivity theorem (part 1): for any $(k, \ell) \in (\mathcal{PC})$, the conjugate
kernel $\ell$ is nonnegative almost everywhere on $(0, \infty)$. -/
theorem IsPCKernelPair.ae_nonneg_right {k ℓ : ℝ → ℝ} (h : IsPCKernelPair k ℓ) :
    ∀ᵐ t ∂(volume.restrict (Ioi 0)), 0 ≤ ℓ t :=
  ae_nonneg_of_antitone_conv_ae_one h.locIntegrable_left (fun _ ht ↦ h.nonneg_left ht)
    h.antitoneOn_left h.exists_pos_left h.locIntegrable_right
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht ↦ h.conv_eq_one ht)

/-- Prüss's positivity theorem (part 2): for any $(k, \ell) \in (\mathcal{PC})$ and $\eta \ge 0$,
the scalar Volterra resolvent $r_\eta$ is nonnegative almost everywhere on $(0, \infty)$. -/
theorem IsPCKernelPair.ae_nonneg_scalarResolvent {k ℓ : ℝ → ℝ} (h : IsPCKernelPair k ℓ)
    {η : ℝ} (hη : 0 ≤ η) :
    ∀ᵐ t ∂(volume.restrict (Ioi 0)), 0 ≤ scalarResolvent η ℓ t := by
  rcases h.exists_pos_left with ⟨τ, hτ, hkτ⟩
  have h1_loc : LocallyIntegrableOn (fun _ : ℝ ↦ η) (Ici 0) volume :=
    locallyIntegrableOn_Ici_iff.mpr fun _ _ ↦ integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hr_loc := locallyIntegrableOn_scalarResolvent η h.locIntegrable_right
  refine ae_nonneg_of_antitone_conv_ae_one (h.locIntegrable_left.add h1_loc)
    (fun t ht ↦ add_nonneg (h.nonneg_left ht) hη)
    (fun a ha b hb hab ↦ add_le_add_left (h.antitoneOn_left ha hb hab) η)
    ⟨τ, hτ, add_pos_of_pos_of_nonneg hkτ hη⟩ hr_loc ?_
  have hconv_Ici : halfLineConv k ℓ =ᵐ[volume.restrict (Ici 0)] (1 : ℝ → ℝ) := by
    rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    exact ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht ↦ h.conv_eq_one ht
  have hae_Ici : halfLineConv (k + fun _ ↦ η) (scalarResolvent η ℓ)
      =ᵐ[volume.restrict (Ici 0)] (1 : ℝ → ℝ) := by
    filter_upwards [ae_halfLineConv_add_left_loc h.locIntegrable_left h1_loc hr_loc,
      ae_halfLineConv_add_right_loc h.locIntegrable_left hr_loc
        (locallyIntegrableOn_const_mul
          (locallyIntegrableOn_halfLineConv h.locIntegrable_right hr_loc) η),
      ae_halfLineConv_assoc_loc h.locIntegrable_left h.locIntegrable_right hr_loc,
      hconv_Ici] with t hleft hright hassoc hkℓ
    simp only [Pi.add_apply, Pi.one_apply] at hleft hright hkℓ ⊢
    have hres_ae : (scalarResolvent η ℓ + fun u ↦ η * halfLineConv ℓ (scalarResolvent η ℓ) u)
        =ᵐ[volume.restrict (Ici 0)] ℓ :=
      ae_scalarResolvent_add_conv_comm_eq η h.locIntegrable_right
    have hk_eq : halfLineConv k ℓ t = halfLineConv k (scalarResolvent η ℓ) t +
        η * halfLineConv k (halfLineConv ℓ (scalarResolvent η ℓ)) t := by
      rw [← halfLineConv_congr_ae_Ici (Eventually.of_forall fun _ ↦ rfl) hres_ae t,
        hright, halfLineConv_mul_const]
    have h1_eq : halfLineConv (fun _ : ℝ ↦ η) (scalarResolvent η ℓ) t =
        η * halfLineConv 1 (scalarResolvent η ℓ) t := by
      have hm : (fun _ : ℝ ↦ η) = fun s ↦ η * (1 : ℝ → ℝ) s := funext fun _ ↦ (mul_one η).symm
      rw [hm, halfLineConv_const_mul]
    have hassoc' : halfLineConv (halfLineConv k ℓ) (scalarResolvent η ℓ) t =
        halfLineConv 1 (scalarResolvent η ℓ) t :=
      halfLineConv_congr_ae_Ici hconv_Ici (Eventually.of_forall fun _ ↦ rfl) t
    rw [hleft, h1_eq]
    linear_combination hkℓ - hk_eq + η * (hassoc - hassoc')
  rwa [← Measure.restrict_congr_set Ioi_ae_eq_Ici] at hae_Ici

end Papers.arxiv_2101_07323
