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

public import Papers.arxiv_2101_07323.PCKernelLaplace

import PaperLib.Analysis.CompletelyMonotone.Subordination
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.CompletelyMonotone.FiniteDifference.Basic
import TauCeti.Analysis.CompletelyMonotone.FiniteDifference.Laplace

/-!
# $(\mathcal{PC})$ Inverse Subordinator Laws, Continuity, and Moments

Construction and analytic properties of the operational-time probability measure
`pcSubordinatorLaw ℓ t` associated to a $(\mathcal{PC})$ kernel pair $(k, \ell)$ in
`arXiv:2101.07323v1`, proved under standard Lean axioms:

- Continuity of $t \mapsto (1 * r_\eta)(t)$ and the Laplace profile `pcSubordinatorLaplace ℓ t s`
  on $[0, \infty)$, together with bounds $0 \le 1 - s(1 * r_s)(t) \le 1$ for $t, s \ge 0$.
- Finite-difference complete monotonicity of $s \mapsto 1 - s(1 * r_s)(t)$ via recursive resolvent
  chains and the Hausdorff–Bernstein–Widder representation `pcSubordinatorLaw ℓ t` as a
  probability measure on $\mathbb{R}_{\ge 0}$ with Laplace transform $1 - s(1 * r_s)(t)$.
- Weak continuity $t \mapsto \int G(\tau)\,\mathrm{d}\nu_t(\tau)$ on $[0, \infty)$ for bounded
  continuous $G \colon \mathbb{R}_{\ge 0} \to E$.
- First-moment identity $\int \tau\,\mathrm{d}\nu_t(\tau) = (1 * \ell)(t)$ and square
  integrability ($L^2$ membership) of $\tau \mapsto \tau$ under $\nu_t$ for all $t \ge 0$.

## Main declarations

- `Papers.arxiv_2101_07323.IsPCKernelPair.continuousOn_conv_one_scalarResolvent`
- `Papers.arxiv_2101_07323.pcSubordinatorLaplace_zero`,
  `Papers.arxiv_2101_07323.pcSubordinatorLaplace_apply_zero`,
  `Papers.arxiv_2101_07323.IsPCKernelPair.continuousOn_pcSubordinatorLaplace_t`
- `Papers.arxiv_2101_07323.IsPCKernelPair.pcSubordinatorLaplace_nonneg`,
  `Papers.arxiv_2101_07323.IsPCKernelPair.pcSubordinatorLaplace_le_one`
- `Papers.arxiv_2101_07323.IsPCKernelPair`:
  `isContinuousCompletelyMonotoneOnIoi_pcSubordinatorLaplace`,
  `isProbabilityMeasure_pcSubordinatorLaw`, `laplaceTransform_pcSubordinatorLaw`,
  `Papers.arxiv_2101_07323.IsPCKernelPair.integral_exp_neg_mul_pcSubordinatorLaw`
- `Papers.arxiv_2101_07323.IsPCKernelPair.continuousOn_integral_pcSubordinatorLaw`
- `Papers.arxiv_2101_07323.IsPCKernelPair.integrable_coe_pcSubordinatorLaw`,
  `Papers.arxiv_2101_07323.IsPCKernelPair.integral_coe_pcSubordinatorLaw`,
  `Papers.arxiv_2101_07323.IsPCKernelPair.memLp_coe_two_pcSubordinatorLaw`

## Source correspondence

In `Non-local-Tele-_Alegria-Pozo_-Accepted-Version.tex`
(`arXiv:2101.07323v1`):

- Section 1 (`(\mathcal{PC})`, L112–115, subordinated process and operational-time law, L134–139).
- Section 2 (``, ``, L179–191): scalar Volterra resolvents and
  associated $(\mathcal{PC})$ subordinator measures.

## Formalization Notes

None in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2101_07323

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Local Integrability and Half-Line Convolution Helpers -/

private lemma locallyIntegrableOn_Ici_iff {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} :
    LocallyIntegrableOn f (Ici (0 : ℝ)) volume ↔
      ∀ T ≥ (0 : ℝ), IntegrableOn f (Icc 0 T) volume := by
  refine ⟨fun hf T _ ↦ hf.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc,
    fun hf x hx ↦ ?_⟩
  refine ⟨Icc 0 (x + 1), ?_, hf (x + 1) (by linarith [mem_Ici.mp hx])⟩
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  exact ⟨Iio (x + 1), Iio_mem_nhds (by linarith), fun y hy ↦ ⟨hy.2, hy.1.le⟩⟩

private lemma exists_nonneg_measurable_ae_eq_Ici {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Ici 0) volume)
    (hnn : ∀ᵐ t ∂(volume.restrict (Ioi 0)), 0 ≤ f t) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ t, 0 ≤ g t) ∧ g =ᵐ[volume.restrict (Ici 0)] f := by
  have haesm : AEStronglyMeasurable f (volume.restrict (Ici (0 : ℝ))) :=
    hf.aestronglyMeasurable
  let g₀ : ℝ → ℝ := (Ici (0 : ℝ)).indicator (haesm.mk f)
  have hg₀_m : Measurable g₀ :=
    haesm.stronglyMeasurable_mk.measurable.indicator measurableSet_Ici
  have hg₀_ae : g₀ =ᵐ[volume.restrict (Ici 0)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ici, haesm.ae_eq_mk] with t ht hmk
    simp [g₀, indicator_of_mem ht, hmk]
  have hnn_Ici : ∀ᵐ t ∂(volume.restrict (Ici 0)), 0 ≤ f t := by
    rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]; exact hnn
  refine ⟨fun t ↦ max (g₀ t) 0, hg₀_m.max measurable_const, fun t ↦ le_max_right _ _, ?_⟩
  filter_upwards [hg₀_ae, hnn_Ici] with t ht hft
  rw [ht, max_eq_left hft]

private lemma ae_sub_left_of_ae_Ici {p : ℝ → Prop}
    (hp : ∀ᵐ u ∂(volume.restrict (Ici 0)), p u) {t : ℝ} :
    ∀ᵐ s ∂(volume.restrict (Icc 0 t)), p (t - s) := by
  have hnull : volume ({u : ℝ | ¬p u} ∩ Ici 0) = 0 := by
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ici] at hp; exact hp
  rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
  have hpre : {s : ℝ | ¬(s ∈ Icc 0 t → p (t - s))} ⊆
      (fun s ↦ t - s) ⁻¹' ({u : ℝ | ¬p u} ∩ Ici 0) := by
    intro s hs
    rw [mem_ofPred_eq, Classical.not_imp] at hs
    exact ⟨hs.2, sub_nonneg.mpr hs.1.2⟩
  exact measure_mono_null hpre
    ((Measure.measurePreserving_sub_left volume t).measure_preimage
      (NullMeasurableSet.of_null hnull) |>.trans hnull)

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
  rcases Metric.mem_nhdsWithin_iff.mp (hcont hnhds) with ⟨δ, _, hball⟩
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

private lemma integrableOn_mul_sub_Icc_of_continuousOn_left {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (hg : LocallyIntegrableOn g (Ici 0) volume)
    {u : ℝ} (hu : 0 ≤ u) :
    IntegrableOn (fun y ↦ f y * g (u - y)) (Icc 0 u) volume := by
  rcases isCompact_Icc.exists_bound_of_continuousOn (hf.mono Icc_subset_Ici_self) with ⟨B, hB⟩
  have hgs : IntegrableOn (fun y ↦ g (u - y)) (Icc 0 u) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le hu]
    have hsub := ((intervalIntegrable_iff_integrableOn_Icc_of_le hu).mpr
      (locallyIntegrableOn_Ici_iff.mp hg u hu)).comp_sub_left u
    simpa only [sub_self, sub_zero] using hsub.symm
  have hf_m : AEStronglyMeasurable f (volume.restrict (Icc 0 u)) :=
    (hf.mono Icc_subset_Ici_self).aestronglyMeasurable measurableSet_Icc
  refine (hgs.norm.const_mul (max B 0)).mono' (hf_m.mul hgs.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hB y hy).trans (le_max_left B 0)) (norm_nonneg _)

private lemma halfLineConv_nonneg_of_ae_nonneg {f g : ℝ → ℝ}
    (hf : ∀ᵐ u ∂(volume.restrict (Ioi 0)), 0 ≤ f u)
    (hg : ∀ᵐ u ∂(volume.restrict (Ioi 0)), 0 ≤ g u) (t : ℝ) :
    0 ≤ halfLineConv f g t := by
  by_cases ht : t ≤ 0
  · rw [halfLineConv_eq_zero_of_nonpos ht]
  · rw [halfLineConv_apply]
    have hf_Ici : ∀ᵐ u ∂(volume.restrict (Ici 0)), 0 ≤ f u := by
      rwa [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    have hg_Ici : ∀ᵐ u ∂(volume.restrict (Ici 0)), 0 ≤ g u := by
      rwa [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hf_Ici,
      ae_sub_left_of_ae_Ici hg_Ici (t := t)] with s hfs hgs
    exact mul_nonneg hfs hgs

private lemma halfLineConv_one_mono_ae {f g : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Ici 0) volume)
    (hg : LocallyIntegrableOn g (Ici 0) volume)
    (hle : f ≤ᵐ[volume.restrict (Ici 0)] g) {t : ℝ} (ht : 0 ≤ t) :
    halfLineConv 1 f t ≤ halfLineConv 1 g t := by
  rw [halfLineConv_comm 1 f t, halfLineConv_comm 1 g t, halfLineConv_apply, halfLineConv_apply]
  refine integral_mono_ae
    ((locallyIntegrableOn_Ici_iff.mp hf t ht).congr_fun
      (fun u _ ↦ by simp) measurableSet_Icc)
    ((locallyIntegrableOn_Ici_iff.mp hg t ht).congr_fun
      (fun u _ ↦ by simp) measurableSet_Icc) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hle] with u hu
  simpa only [Pi.one_apply, mul_one] using hu

/-! ### 2. Continuity, Boundary Values, and Bounds of `pcSubordinatorLaplace` -/

/-- Continuity of $t \mapsto (1 * r_\eta)(t)$ on $[0, \infty)$ for any $\eta \in \mathbb{R}$
and $(k, \ell) \in (\mathcal{PC})$. -/
theorem IsPCKernelPair.continuousOn_conv_one_scalarResolvent {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) (η : ℝ) :
    ContinuousOn (halfLineConv 1 (scalarResolvent η ℓ)) (Ici 0) :=
  continuousOn_halfLineConv_of_continuousOn_left continuousOn_const
    (locallyIntegrableOn_scalarResolvent η h.locIntegrable_right)

/-- At Laplace argument $s = 0$, `pcSubordinatorLaplace ℓ t 0 = 1`. -/
theorem pcSubordinatorLaplace_zero (ℓ : ℝ → ℝ) (t : ℝ) :
    pcSubordinatorLaplace ℓ t 0 = 1 := by
  rw [pcSubordinatorLaplace_apply, zero_mul, sub_zero]

/-- At nonpositive time $t \le 0$, `pcSubordinatorLaplace ℓ t s = 1`. -/
theorem pcSubordinatorLaplace_of_nonpos (ℓ : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) (s : ℝ) :
    pcSubordinatorLaplace ℓ t s = 1 := by
  rw [pcSubordinatorLaplace_apply, halfLineConv_eq_zero_of_nonpos ht, mul_zero, sub_zero]

/-- At time $t = 0$, `pcSubordinatorLaplace ℓ 0 s = 1`. -/
theorem pcSubordinatorLaplace_apply_zero (ℓ : ℝ → ℝ) (s : ℝ) :
    pcSubordinatorLaplace ℓ 0 s = 1 :=
  pcSubordinatorLaplace_of_nonpos ℓ le_rfl s

/-- Continuity in time $t \in [0, \infty)$ of $t \mapsto 1 - s(1 * r_s)(t)$ for every
$s \in \mathbb{R}$ and $(k, \ell) \in (\mathcal{PC})$. -/
theorem IsPCKernelPair.continuousOn_pcSubordinatorLaplace_t {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) (s : ℝ) :
    ContinuousOn (fun t ↦ pcSubordinatorLaplace ℓ t s) (Ici 0) :=
  ((continuousOn_const.sub
    (continuousOn_const.mul (h.continuousOn_conv_one_scalarResolvent s))).congr
      fun t _ ↦ pcSubordinatorLaplace_apply ℓ t s)

private lemma conv_left_scalarResolvent_add_mul_conv_one {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) :
    halfLineConv k (scalarResolvent s ℓ) t + s * halfLineConv 1 (scalarResolvent s ℓ) t = 1 := by
  have hsum := (h.add_const_scalarResolvent hs).conv_eq_one ht
  have hr_loc := locallyIntegrableOn_scalarResolvent s h.locIntegrable_right
  have hsum_int : ∫ u in Icc 0 t, (k u + s) * scalarResolvent s ℓ (t - u) = 1 := by
    simpa only [halfLineConv_apply] using hsum
  have htot_i : IntegrableOn (fun u ↦ (k u + s) * scalarResolvent s ℓ (t - u)) (Icc 0 t) :=
    not_not.mp fun hni ↦ zero_ne_one ((integral_undef hni).symm.trans hsum_int)
  have hsr_i : IntegrableOn (fun u ↦ s * scalarResolvent s ℓ (t - u)) (Icc 0 t) := by
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le ht.le]
    have hsub := ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.le).mpr
      (locallyIntegrableOn_Ici_iff.mp hr_loc t ht.le)).comp_sub_left t
    exact ((by simpa only [sub_self, sub_zero] using hsub.symm :
      IntervalIntegrable (fun u ↦ scalarResolvent s ℓ (t - u)) volume 0 t)).const_mul s
  have hkr_i : IntegrableOn (fun u ↦ k u * scalarResolvent s ℓ (t - u)) (Icc 0 t) :=
    (htot_i.sub hsr_i).congr_fun (fun u _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Icc
  have hadd_fn : (fun u ↦ k u + s) = k + fun u ↦ s * (1 : ℝ → ℝ) u := funext fun _ ↦ by simp
  have hsr_i' : IntegrableOn
      (fun u ↦ (fun y ↦ s * (1 : ℝ → ℝ) y) u * scalarResolvent s ℓ (t - u)) (Icc 0 t) := by
    simpa using hsr_i
  rw [hadd_fn, halfLineConv_add_left hkr_i hsr_i', halfLineConv_const_mul] at hsum
  exact hsum

/-- Nonnegativity $0 \le 1 - s(1 * r_s)(t)$ for all $t, s \ge 0$ when
$(k, \ell) \in (\mathcal{PC})$. -/
theorem IsPCKernelPair.pcSubordinatorLaplace_nonneg {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    0 ≤ pcSubordinatorLaplace ℓ t s := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [pcSubordinatorLaplace_apply_zero]; exact zero_le_one
  · have hkr_nn : 0 ≤ halfLineConv k (scalarResolvent s ℓ) t :=
      halfLineConv_nonneg_of_ae_nonneg
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hu ↦ h.nonneg_left hu)
        (h.ae_nonneg_scalarResolvent hs) t
    have hsplit := conv_left_scalarResolvent_add_mul_conv_one h ht_pos hs
    rw [pcSubordinatorLaplace_apply]
    linarith

/-- Upper bound $1 - s(1 * r_s)(t) \le 1$ for all $t, s \ge 0$ when
$(k, \ell) \in (\mathcal{PC})$. -/
theorem IsPCKernelPair.pcSubordinatorLaplace_le_one {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) {t s : ℝ} (hs : 0 ≤ s) :
    pcSubordinatorLaplace ℓ t s ≤ 1 := by
  have h1r_nn : 0 ≤ halfLineConv 1 (scalarResolvent s ℓ) t :=
    halfLineConv_nonneg_of_ae_nonneg
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ zero_le_one)
      (h.ae_nonneg_scalarResolvent hs) t
  rw [pcSubordinatorLaplace_apply]
  linarith [mul_nonneg hs h1r_nn]

/-! ### 3. Complete Monotonicity of $s \mapsto 1 - s(1 * r_s)(t)$ -/

private def resChain (ℓ : ℝ → ℝ) (d₀ : ℝ) : List ℝ → ℝ → ℝ → ℝ
  | [], s, t => pcSubordinatorLaplace ℓ t (s + d₀)
  | d :: ds, s, t => halfLineConv (resChain ℓ d₀ ds s) (scalarResolvent (s + d) ℓ) t

private lemma resChain_continuousOn {k ℓ : ℝ → ℝ} (h : IsPCKernelPair k ℓ)
    (d₀ : ℝ) (ds : List ℝ) (s : ℝ) :
    ContinuousOn (resChain ℓ d₀ ds s) (Ici 0) := by
  induction ds with
  | nil => simpa only [resChain] using h.continuousOn_pcSubordinatorLaplace_t (s + d₀)
  | cons d ds ih =>
      exact continuousOn_halfLineConv_of_continuousOn_left ih
        (locallyIntegrableOn_scalarResolvent (s + d) h.locIntegrable_right)

private lemma resChain_nonneg {k ℓ : ℝ → ℝ} (h : IsPCKernelPair k ℓ)
    {d₀ : ℝ} (hd₀ : 0 ≤ d₀) {ds : List ℝ} (hds : ∀ d ∈ ds, 0 ≤ d)
    {s : ℝ} (hs : 0 ≤ s) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ resChain ℓ d₀ ds s u := by
  induction ds generalizing u with
  | nil => exact h.pcSubordinatorLaplace_nonneg hu (add_nonneg hs hd₀)
  | cons d ds ih =>
      have hd : 0 ≤ d := hds d (by simp)
      have hds' : ∀ a ∈ ds, 0 ≤ a := fun a ha ↦ hds a (List.mem_cons_of_mem d ha)
      exact halfLineConv_nonneg_of_ae_nonneg
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ih hds' hx.le)
        (h.ae_nonneg_scalarResolvent (add_nonneg hs hd)) u

private lemma continuousOn_list_sum {F : List (ℝ → ℝ)}
    (hF : ∀ f ∈ F, ContinuousOn f (Ici 0)) :
    ContinuousOn (fun y ↦ (F.map fun f ↦ f y).sum) (Ici 0) := by
  induction F with
  | nil => simpa using continuousOn_const
  | cons f F ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (hF f (by simp)).add (ih fun g hg ↦ hF g (List.mem_cons_of_mem f hg))

private lemma halfLineConv_list_sum_left {F : List (ℝ → ℝ)}
    (hF : ∀ f ∈ F, ContinuousOn f (Ici 0)) {g : ℝ → ℝ}
    (hg : LocallyIntegrableOn g (Ici 0) volume) {u : ℝ} (hu : 0 ≤ u) :
    halfLineConv (fun y ↦ (F.map fun f ↦ f y).sum) g u =
      (F.map fun f ↦ halfLineConv f g u).sum := by
  induction F with
  | nil =>
      simp only [List.map_nil, List.sum_nil]
      exact halfLineConv_zero_left g u
  | cons f F ih =>
      have hF' : ∀ f' ∈ F, ContinuousOn f' (Ici 0) :=
        fun f' hf' ↦ hF f' (List.mem_cons_of_mem f hf')
      have hf_i := integrableOn_mul_sub_Icc_of_continuousOn_left (hF f (by simp)) hg hu
      have hF_i := integrableOn_mul_sub_Icc_of_continuousOn_left (continuousOn_list_sum hF') hg hu
      simp only [List.map_cons, List.sum_cons]
      rw [show (fun y ↦ f y + (F.map fun f' ↦ f' y).sum) = f + fun y ↦ (F.map fun f' ↦ f' y).sum
          from rfl,
        halfLineConv_add_left hf_i hF_i, ih hF']

private lemma resChain_fwdDiff {k ℓ : ℝ → ℝ} (h : IsPCKernelPair k ℓ)
    {d₀ : ℝ} (hd₀ : 0 ≤ d₀) {ds : List ℝ} (hds : ∀ d ∈ ds, 0 ≤ d)
    {step : ℝ} (hstep : 0 ≤ step) :
    ∃ terms : List (ℝ × ℝ × List ℝ),
      (∀ q ∈ terms, 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ ∀ a ∈ q.2.2, 0 ≤ a) ∧
      ∀ s ≥ 0, ∀ u ≥ 0,
        fwdDiff step (fun σ ↦ resChain ℓ d₀ ds σ u) s =
          -((terms.map fun q ↦ q.1 * resChain ℓ q.2.1 q.2.2 s u).sum) := by
  induction ds with
  | nil =>
      refine ⟨[(step, d₀, [d₀ + step])], ?_, fun s _ u hu ↦ ?_⟩
      · intro q hq
        rw [List.mem_singleton] at hq
        subst hq
        refine ⟨hstep, hd₀, fun a ha ↦ ?_⟩
        rw [List.mem_singleton] at ha
        linarith
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, resChain]
        let σ₀ := s + d₀
        let σ₁ := s + step + d₀
        have hr₀_loc := locallyIntegrableOn_scalarResolvent σ₀ h.locIntegrable_right
        have hr₁_loc := locallyIntegrableOn_scalarResolvent σ₁ h.locIntegrable_right
        have h1_i : IntegrableOn (fun y ↦ (1 : ℝ → ℝ) y * scalarResolvent σ₁ ℓ (u - y))
            (Icc 0 u) :=
          integrableOn_mul_sub_Icc_of_continuousOn_left continuousOn_const hr₁_loc hu
        have h2_i : IntegrableOn
            (fun y ↦ (σ₀ * halfLineConv 1 (scalarResolvent σ₀ ℓ) y) *
              scalarResolvent σ₁ ℓ (u - y))
            (Icc 0 u) :=
          integrableOn_mul_sub_Icc_of_continuousOn_left
            (continuousOn_const.mul (h.continuousOn_conv_one_scalarResolvent σ₀)) hr₁_loc hu
        have hsplit : halfLineConv (fun y ↦ pcSubordinatorLaplace ℓ y σ₀)
            (scalarResolvent σ₁ ℓ) u =
            halfLineConv 1 (scalarResolvent σ₁ ℓ) u -
              σ₀ * halfLineConv (halfLineConv 1 (scalarResolvent σ₀ ℓ))
                (scalarResolvent σ₁ ℓ) u := by
          have hfn : (fun y ↦ pcSubordinatorLaplace ℓ y σ₀) =
              (1 : ℝ → ℝ) - fun y ↦ σ₀ * halfLineConv 1 (scalarResolvent σ₀ ℓ) y :=
            funext fun y ↦ pcSubordinatorLaplace_apply ℓ y σ₀
          rw [hfn, halfLineConv_sub_left h1_i h2_i, halfLineConv_const_mul]
        have hassoc := halfLineConv_one_assoc hr₀_loc hr₁_loc u
        have hres := halfLineConv_one_scalarResolvent_sub σ₀ σ₁ h.locIntegrable_right u
        rw [show s + (d₀ + step) = σ₁ by dsimp only [σ₁]; ring,
          show fwdDiff step (fun σ ↦ pcSubordinatorLaplace ℓ u (σ + d₀)) s =
            pcSubordinatorLaplace ℓ u σ₁ - pcSubordinatorLaplace ℓ u σ₀ from rfl,
          pcSubordinatorLaplace_apply, pcSubordinatorLaplace_apply, hsplit, ← hassoc]
        have hσ : σ₁ = σ₀ + step := by dsimp only [σ₀, σ₁]; ring
        have hres' : -(σ₀ - σ₁) = step := by dsimp only [σ₀, σ₁]; ring
        rw [hres'] at hres
        linear_combination σ₀ * hres - (halfLineConv 1 (scalarResolvent σ₁ ℓ) u) * hσ
  | cons d ds ih =>
      have hd : 0 ≤ d := hds d (by simp)
      have hds' : ∀ a ∈ ds, 0 ≤ a := fun a ha ↦ hds a (List.mem_cons_of_mem d ha)
      rcases ih hds' with ⟨terms', hterms'_nn, hterms'_eq⟩
      refine ⟨(step, d₀, (d + step) :: d :: ds) ::
          terms'.map fun q ↦ (q.1, q.2.1, (d + step) :: q.2.2), ?_, fun s hs u hu ↦ ?_⟩
      · intro q hq
        rw [List.mem_cons] at hq
        rcases hq with rfl | hq
        · refine ⟨hstep, hd₀, fun a ha ↦ ?_⟩
          rw [List.mem_cons] at ha
          rcases ha with rfl | ha
          · exact add_nonneg hd hstep
          · exact hds a ha
        · rcases List.mem_map.mp hq with ⟨q', hq', rfl⟩
          rcases hterms'_nn q' hq' with ⟨h1, h2, h3⟩
          refine ⟨h1, h2, fun a ha ↦ ?_⟩
          rw [List.mem_cons] at ha
          rcases ha with rfl | ha
          · exact add_nonneg hd hstep
          · exact h3 a ha
      · let f₁ := resChain ℓ d₀ ds (s + step)
        let f₀ := resChain ℓ d₀ ds s
        let r₁ := scalarResolvent (s + (d + step)) ℓ
        let r₀ := scalarResolvent (s + d) ℓ
        have hf₁_cont : ContinuousOn f₁ (Ici 0) := resChain_continuousOn h d₀ ds (s + step)
        have hf₀_cont : ContinuousOn f₀ (Ici 0) := resChain_continuousOn h d₀ ds s
        have hr₁_loc := locallyIntegrableOn_scalarResolvent (s + (d + step)) h.locIntegrable_right
        have hr₀_loc := locallyIntegrableOn_scalarResolvent (s + d) h.locIntegrable_right
        have hf₀_loc : LocallyIntegrableOn f₀ (Ici 0) volume :=
          locallyIntegrableOn_Ici_iff.mpr fun T _ ↦
            (hf₀_cont.mono Icc_subset_Ici_self).integrableOn_Icc
        have hT1 : halfLineConv f₁ r₁ u - halfLineConv f₀ r₁ u =
            -((terms'.map fun q ↦ q.1 * resChain ℓ q.2.1 ((d + step) :: q.2.2) s u).sum) := by
          have hi1 := integrableOn_mul_sub_Icc_of_continuousOn_left hf₁_cont hr₁_loc hu
          have hi0 := integrableOn_mul_sub_Icc_of_continuousOn_left hf₀_cont hr₁_loc hu
          rw [← halfLineConv_sub_left hi1 hi0]
          have hsub_eq : EqOn (f₁ - f₀)
              (fun y ↦ -((terms'.map fun q ↦ q.1 * resChain ℓ q.2.1 q.2.2 s y).sum)) (Ici 0) :=
            fun y hy ↦ hterms'_eq s hs y hy
          rw [halfLineConv_congr hsub_eq (fun _ _ ↦ rfl) u,
            show (fun y ↦ -((terms'.map fun q ↦ q.1 * resChain ℓ q.2.1 q.2.2 s y).sum)) =
              fun y ↦ (-1 : ℝ) * (terms'.map fun q ↦ q.1 * resChain ℓ q.2.1 q.2.2 s y).sum from
                funext fun _ ↦ by ring,
            halfLineConv_const_mul]
          let F : List (ℝ → ℝ) := terms'.map fun q ↦ fun y ↦ q.1 * resChain ℓ q.2.1 q.2.2 s y
          have hF_cont : ∀ g ∈ F, ContinuousOn g (Ici 0) := fun g hg ↦ by
            rcases List.mem_map.mp hg with ⟨q, _, rfl⟩
            exact continuousOn_const.mul (resChain_continuousOn h q.2.1 q.2.2 s)
          have hsum_eq : (fun y ↦ (terms'.map fun q ↦ q.1 * resChain ℓ q.2.1 q.2.2 s y).sum) =
              fun y ↦ (F.map fun g ↦ g y).sum := by
            ext y; simp [F, Function.comp_def]
          rw [hsum_eq, halfLineConv_list_sum_left hF_cont hr₁_loc hu]
          simp only [F, List.map_map, Function.comp_def, halfLineConv_const_mul]
          rw [neg_one_mul]
          rfl
        have hT2 : halfLineConv f₀ r₁ u - halfLineConv f₀ r₀ u =
            -step * resChain ℓ d₀ ((d + step) :: d :: ds) s u := by
          have hae : (fun v ↦ halfLineConv f₀ r₁ v - halfLineConv f₀ r₀ v)
              =ᵐ[volume.restrict (Ici 0)]
              fun v ↦ -step * resChain ℓ d₀ ((d + step) :: d :: ds) s v := by
            filter_upwards [ae_halfLineConv_sub_right_loc hf₀_loc hr₁_loc hr₀_loc,
              ae_halfLineConv_assoc_loc hf₀_loc hr₀_loc hr₁_loc] with v hsub hassoc
            have hres_ae : r₁ - r₀ =ᵐ[volume.restrict (Ici 0)]
                fun y ↦ -step * halfLineConv r₀ r₁ y := by
              filter_upwards [ae_scalarResolvent_sub_scalarResolvent (s + (d + step)) (s + d)
                h.locIntegrable_right] with y hy
              simp only [r₁, r₀, Pi.sub_apply] at hy ⊢
              rw [show s + (d + step) - (s + d) = step by ring] at hy
              rw [hy, halfLineConv_comm]
            have hconv_eq : halfLineConv f₀ (r₁ - r₀) v =
                -step * halfLineConv f₀ (halfLineConv r₀ r₁) v := by
              rw [halfLineConv_congr_ae_Ici (Eventually.of_forall fun _ ↦ rfl) hres_ae v,
                halfLineConv_mul_const]
            simp only [Pi.sub_apply] at hsub
            rw [← hsub, hconv_eq, ← hassoc]
            rfl
          exact eqOn_Ici_of_continuousOn_of_ae_eq
            ((continuousOn_halfLineConv_of_continuousOn_left hf₀_cont hr₁_loc).sub
              (continuousOn_halfLineConv_of_continuousOn_left hf₀_cont hr₀_loc))
            (continuousOn_const.mul (resChain_continuousOn h d₀ ((d + step) :: d :: ds) s))
            hae hu
        have hlhs : fwdDiff step (fun σ ↦ resChain ℓ d₀ (d :: ds) σ u) s =
            (halfLineConv f₁ r₁ u - halfLineConv f₀ r₁ u) +
              (halfLineConv f₀ r₁ u - halfLineConv f₀ r₀ u) := by
          change halfLineConv (resChain ℓ d₀ ds (s + step))
              (scalarResolvent (s + step + d) ℓ) u -
              halfLineConv (resChain ℓ d₀ ds s) (scalarResolvent (s + d) ℓ) u = _
          rw [show s + step + d = s + (d + step) by ring]
          dsimp only [f₁, f₀, r₁, r₀]
          ring
        rw [hlhs, hT1, hT2]
        simp only [List.map_cons, List.map_map, List.sum_cons, Function.comp_def]
        ring

private lemma fwdDiffList_list_sum {α : Type*} (l : List ℝ) (L : List α)
    (F : α → ℝ → ℝ) (s : ℝ) :
    TauCeti.fwdDiffList l (fun σ ↦ (L.map fun a ↦ F a σ).sum) s =
      (L.map fun a ↦ TauCeti.fwdDiffList l (F a) s).sum := by
  induction L with
  | nil =>
      have h0 := TauCeti.fwdDiffList_const_smul (0 : ℝ) l (fun _ : ℝ ↦ (1 : ℝ))
      simpa only [List.map_nil, List.sum_nil, smul_eq_mul, zero_mul] using congrFun h0 s
  | cons a L ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [show (fun σ ↦ F a σ + (L.map fun b ↦ F b σ).sum) =
          fun σ ↦ F a σ + (fun τ ↦ (L.map fun b ↦ F b τ).sum) σ from rfl,
        TauCeti.fwdDiffList_add]
      dsimp only
      rw [ih]

private lemma mul_list_sum_eq {α : Type*} (c : ℝ) (L : List α) (f : α → ℝ) :
    c * (L.map f).sum = (L.map fun a ↦ c * f a).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]

private lemma fwdDiffList_resChain_nonneg {k ℓ : ℝ → ℝ} (h : IsPCKernelPair k ℓ) :
    ∀ (l : List ℝ), (∀ step ∈ l, 0 ≤ step) →
      ∀ {d₀ : ℝ}, 0 ≤ d₀ → ∀ {ds : List ℝ}, (∀ d ∈ ds, 0 ≤ d) →
        ∀ {s : ℝ}, 0 ≤ s → ∀ {u : ℝ}, 0 ≤ u →
          0 ≤ (-1 : ℝ) ^ l.length *
            TauCeti.fwdDiffList l (fun σ ↦ resChain ℓ d₀ ds σ u) s := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
      intro _ d₀ hd₀ ds hds s hs u hu
      simp only [List.length_nil, pow_zero, one_mul, TauCeti.fwdDiffList_nil]
      exact resChain_nonneg h hd₀ hds hs hu
  | append_singleton l' step ih =>
      intro hl d₀ hd₀ ds hds s hs u hu
      have hl' : ∀ x ∈ l', 0 ≤ x := fun x hx ↦ hl x (List.mem_append_left [step] hx)
      have hstep : 0 ≤ step := hl step (by simp)
      rcases resChain_fwdDiff h hd₀ hds hstep with ⟨terms, hterms_nn, hterms_eq⟩
      rw [TauCeti.fwdDiffList_append]
      have hcongr : TauCeti.fwdDiffList l'
            (TauCeti.fwdDiffList [step] (fun σ ↦ resChain ℓ d₀ ds σ u)) s =
          TauCeti.fwdDiffList l'
            (fun σ ↦ -((terms.map fun q ↦ q.1 * resChain ℓ q.2.1 q.2.2 σ u).sum)) s := by
        refine TauCeti.fwdDiffList_congr hl' (fun σ hσ ↦ ?_) hs
        simpa only [TauCeti.fwdDiffList_cons, TauCeti.fwdDiffList_nil] using hterms_eq σ hσ u hu
      rw [hcongr, TauCeti.fwdDiffList_neg]
      dsimp only
      rw [fwdDiffList_list_sum, List.length_append, List.length_singleton, pow_add, pow_one]
      have hconst : (terms.map fun q ↦
            TauCeti.fwdDiffList l' (fun σ ↦ q.1 * resChain ℓ q.2.1 q.2.2 σ u) s).sum =
          (terms.map fun q ↦
            q.1 * TauCeti.fwdDiffList l' (fun σ ↦ resChain ℓ q.2.1 q.2.2 σ u) s).sum := by
        congr 1; refine List.map_congr_left fun q _ ↦ ?_
        have hsm := congrFun (TauCeti.fwdDiffList_const_smul q.1 l'
          (fun σ ↦ resChain ℓ q.2.1 q.2.2 σ u)) s
        simpa only [smul_eq_mul] using hsm
      rw [hconst, show (-1 : ℝ) ^ l'.length * (-1 : ℝ) *
            -((terms.map fun q ↦
                q.1 * TauCeti.fwdDiffList l' (fun σ ↦ resChain ℓ q.2.1 q.2.2 σ u) s).sum) =
          (-1 : ℝ) ^ l'.length *
            (terms.map fun q ↦
              q.1 * TauCeti.fwdDiffList l' (fun σ ↦ resChain ℓ q.2.1 q.2.2 σ u) s).sum by ring,
        mul_list_sum_eq]
      refine List.sum_nonneg fun x hx ↦ ?_
      rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
      rcases hterms_nn q hq with ⟨hq1, hq2, hq3⟩
      rw [show (-1 : ℝ) ^ l'.length *
            (q.1 * TauCeti.fwdDiffList l' (fun σ ↦ resChain ℓ q.2.1 q.2.2 σ u) s) =
          q.1 * ((-1 : ℝ) ^ l'.length *
            TauCeti.fwdDiffList l' (fun σ ↦ resChain ℓ q.2.1 q.2.2 σ u) s) by ring]
      exact mul_nonneg hq1 (ih hl' hq2 hq3 hs hu)

/-- Right-continuity at $0$ and difference complete monotonicity yield
`TauCeti.IsContinuousCompletelyMonotoneOnIoi` for $s \mapsto 1 - s(1 * r_s)(t)$ at $t > 0$. -/
theorem IsPCKernelPair.isContinuousCompletelyMonotoneOnIoi_pcSubordinatorLaplace
    {k ℓ : ℝ → ℝ} (h : IsPCKernelPair k ℓ) {t : ℝ} (ht : 0 < t) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi (pcSubordinatorLaplace ℓ t) := by
  have hdiff : TauCeti.IsDifferenceCompletelyMonotone (pcSubordinatorLaplace ℓ t) :=
    TauCeti.isDifferenceCompletelyMonotone_iff.mpr fun l hl s hs ↦ by
      have h0 := fwdDiffList_resChain_nonneg h l hl (d₀ := 0) le_rfl (ds := []) (by simp) hs ht.le
      have hcongr : TauCeti.fwdDiffList l (fun σ ↦ resChain ℓ 0 [] σ t) s =
          TauCeti.fwdDiffList l (pcSubordinatorLaplace ℓ t) s := by
        refine TauCeti.fwdDiffList_congr hl (fun σ _ ↦ ?_) hs
        simp [resChain]
      rwa [hcongr] at h0
  have hcont0 : ContinuousWithinAt (pcSubordinatorLaplace ℓ t) (Ici 0) 0 := by
    rw [ContinuousWithinAt, pcSubordinatorLaplace_zero]
    have hid : Tendsto (fun s : ℝ ↦ s) (𝓝[Ici 0] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds continuousAt_id.tendsto
    have hlow : Tendsto (fun s : ℝ ↦ 1 - s * halfLineConv 1 ℓ t) (𝓝[Ici 0] 0) (𝓝 1) := by
      simpa only [zero_mul, sub_zero] using
        tendsto_const_nhds.sub (hid.mul_const (halfLineConv 1 ℓ t))
    have hle_ev : ∀ᶠ s in 𝓝[Ici 0] 0,
        1 - s * halfLineConv 1 ℓ t ≤ pcSubordinatorLaplace ℓ t s := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 ≤ s)
      have hconv_le : halfLineConv 1 (scalarResolvent s ℓ) t ≤ halfLineConv 1 ℓ t :=
        halfLineConv_one_mono_ae (locallyIntegrableOn_scalarResolvent s h.locIntegrable_right)
          h.locIntegrable_right (h.scalarResolvent_ae_le_right hs) ht.le
      rw [pcSubordinatorLaplace_apply]
      linarith [mul_le_mul_of_nonneg_left hconv_le hs]
    have hge_ev : ∀ᶠ s in 𝓝[Ici 0] 0, pcSubordinatorLaplace ℓ t s ≤ (1 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 ≤ s)
      exact h.pcSubordinatorLaplace_le_one hs
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds hle_ev hge_ev
  exact hdiff.isContinuousCompletelyMonotoneOnIoi hcont0

/-! ### 4. Operational-Time Probability Measure `pcSubordinatorLaw` and Weak Continuity -/

/-- For every $(k, \ell) \in (\mathcal{PC})$ and $t \in \mathbb{R}$, `pcSubordinatorLaw ℓ t` is a
probability measure on $\mathbb{R}_{\ge 0}$. -/
theorem IsPCKernelPair.isProbabilityMeasure_pcSubordinatorLaw {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) (t : ℝ) :
    IsProbabilityMeasure (pcSubordinatorLaw ℓ t) := by
  by_cases ht : t ≤ 0
  · rw [pcSubordinatorLaw_of_nonpos ℓ ht]
    infer_instance
  · rw [pcSubordinatorLaw_of_pos ℓ (not_le.mp ht)]
    exact TauCeti.isProbabilityMeasure_bernsteinMeasure
      (h.isContinuousCompletelyMonotoneOnIoi_pcSubordinatorLaplace (not_le.mp ht))
      (pcSubordinatorLaplace_zero ℓ t)

/-- Exact Laplace transform of `pcSubordinatorLaw ℓ t`:
$(\mathcal{L}\nu_t)(s) = 1 - s(1 * r_s)(t)$ for all $t \ge 0$ and $s \ge 0$. -/
theorem IsPCKernelPair.laplaceTransform_pcSubordinatorLaw {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    TauCeti.laplaceTransform (pcSubordinatorLaw ℓ t) s = pcSubordinatorLaplace ℓ t s := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [pcSubordinatorLaw_of_nonpos ℓ le_rfl, TauCeti.laplaceTransform_dirac,
      pcSubordinatorLaplace_apply_zero]
    simp
  · rw [pcSubordinatorLaw_of_pos ℓ ht_pos]
    exact TauCeti.laplaceTransform_bernsteinMeasure
      (h.isContinuousCompletelyMonotoneOnIoi_pcSubordinatorLaplace ht_pos) hs

/-- Exponential integral form of the Laplace transform of `pcSubordinatorLaw ℓ t`:
$\int_{\mathbb{R}_{\ge 0}} \mathrm{e}^{-s\tau}\,\mathrm{d}\nu_t(\tau) = 1 - s(1 * r_s)(t)$ for
all $t \ge 0$ and $s \ge 0$. -/
theorem IsPCKernelPair.integral_exp_neg_mul_pcSubordinatorLaw {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ∫ τ : ℝ≥0, Real.exp (-s * (τ : ℝ)) ∂(pcSubordinatorLaw ℓ t) =
      pcSubordinatorLaplace ℓ t s := by
  simp_rw [neg_mul, ← TauCeti.laplaceTransform_apply]
  exact h.laplaceTransform_pcSubordinatorLaw ht hs

/-- Weak continuity of $t \mapsto \int G(\tau)\,\mathrm{d}\nu_t(\tau)$ on $[0, \infty)$ for
every bounded continuous map $G \colon \mathbb{R}_{\ge 0} \to E$ into a Banach space $E$. -/
theorem IsPCKernelPair.continuousOn_integral_pcSubordinatorLaw {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {G : ℝ≥0 → E} (hG_cont : Continuous G)
    (hG_bdd : ∃ M : ℝ, ∀ u : ℝ≥0, ‖G u‖ ≤ M) :
    ContinuousOn (fun t ↦ ∫ τ : ℝ≥0, G τ ∂(pcSubordinatorLaw ℓ t)) (Ici 0) := by
  have : ∀ t : ℝ, IsFiniteMeasure (pcSubordinatorLaw ℓ t) := fun t ↦
    have : IsProbabilityMeasure (pcSubordinatorLaw ℓ t) :=
      h.isProbabilityMeasure_pcSubordinatorLaw t
    inferInstance
  intro t₀ (ht₀ : 0 ≤ t₀)
  refine TauCeti.tendsto_integral_of_tendsto_laplaceTransform_natCast (fun m ↦ ?_) hG_cont hG_bdd
  have hcont : ContinuousWithinAt (fun t ↦ pcSubordinatorLaplace ℓ t (m : ℝ)) (Ici 0) t₀ :=
    h.continuousOn_pcSubordinatorLaplace_t (m : ℝ) t₀ ht₀
  rw [h.laplaceTransform_pcSubordinatorLaw ht₀ (Nat.cast_nonneg m)]
  refine hcont.tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 ≤ t)
  exact (h.laplaceTransform_pcSubordinatorLaw ht (Nat.cast_nonneg m)).symm

/-! ### 5. First and Second Moments of `pcSubordinatorLaw` -/

private lemma conv_one_sub_conv_one_scalarResolvent_eq {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) (s t : ℝ) :
    halfLineConv 1 ℓ t - halfLineConv 1 (scalarResolvent s ℓ) t =
      s * halfLineConv 1 (halfLineConv (scalarResolvent s ℓ) ℓ) t := by
  have hsub := halfLineConv_one_scalarResolvent_sub 0 s h.locIntegrable_right t
  have h0_eq : EqOn (scalarResolvent 0 ℓ) ℓ (Ici 0) := fun u hu ↦ scalarResolvent_zero_eta ℓ hu
  have h1 : halfLineConv 1 (scalarResolvent 0 ℓ) t = halfLineConv 1 ℓ t :=
    halfLineConv_congr (fun _ _ ↦ rfl) h0_eq t
  have h2 : halfLineConv 1 (halfLineConv (scalarResolvent 0 ℓ) (scalarResolvent s ℓ)) t =
      halfLineConv 1 (halfLineConv (scalarResolvent s ℓ) ℓ) t :=
    halfLineConv_congr (fun _ _ ↦ rfl) (fun u _ ↦ by
      rw [halfLineConv_congr h0_eq (fun _ _ ↦ rfl) u, halfLineConv_comm]) t
  rw [h1, h2] at hsub
  simpa only [zero_sub, neg_neg] using hsub

private lemma conv_one_conv_scalarResolvent_right_le {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    halfLineConv 1 (halfLineConv (scalarResolvent s ℓ) ℓ) t ≤
      halfLineConv 1 (halfLineConv ℓ ℓ) t := by
  rcases exists_nonneg_measurable_ae_eq_Ici h.locIntegrable_right h.ae_nonneg_right with
    ⟨ℓ_p, hℓ_m, hℓ_nn, hℓ_ae⟩
  have hr_loc := locallyIntegrableOn_scalarResolvent s h.locIntegrable_right
  rcases exists_nonneg_measurable_ae_eq_Ici hr_loc (h.ae_nonneg_scalarResolvent hs) with
    ⟨r_p, hr_m, _, hr_ae⟩
  let ℓ_t : ℝ → ℝ := (Icc 0 t).indicator ℓ_p
  let r_t : ℝ → ℝ := (Icc 0 t).indicator r_p
  have hℓt_i : IntegrableOn ℓ_t (Ici 0) :=
    ((integrable_indicator_iff measurableSet_Icc).mpr
      ((locallyIntegrableOn_Ici_iff.mp h.locIntegrable_right t ht).congr_fun_ae
        (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hℓ_ae.symm))).integrableOn
  have hrt_i : IntegrableOn r_t (Ici 0) :=
    ((integrable_indicator_iff measurableSet_Icc).mpr
      ((locallyIntegrableOn_Ici_iff.mp hr_loc t ht).congr_fun_ae
        (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hr_ae.symm))).integrableOn
  have hr_le_ℓ : r_p ≤ᵐ[volume.restrict (Ici 0)] ℓ_p := by
    filter_upwards [hr_ae, hℓ_ae, h.scalarResolvent_ae_le_right hs] with u hru hℓu hle
    rwa [hru, hℓu]
  have hae_le : halfLineConv (scalarResolvent s ℓ) ℓ ≤ᵐ[volume.restrict (Icc 0 t)]
      halfLineConv ℓ ℓ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self
        (ae_integrableOn_Icc_mul_sub_of_signed (hr_m.indicator measurableSet_Icc)
          (hℓ_m.indicator measurableSet_Icc) hrt_i hℓt_i),
      ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self
        (ae_integrableOn_Icc_mul_sub_of_signed (hℓ_m.indicator measurableSet_Icc)
          (hℓ_m.indicator measurableSet_Icc) hℓt_i hℓt_i)] with u hu hi1 hi2
    have h1 : halfLineConv r_t ℓ_t u = halfLineConv (scalarResolvent s ℓ) ℓ u := by
      dsimp only [r_t, ℓ_t]
      rw [halfLineConv_indicator_Icc hu.2, halfLineConv_congr_ae_Ici hr_ae hℓ_ae u]
    have h2 : halfLineConv ℓ_t ℓ_t u = halfLineConv ℓ ℓ u := by
      dsimp only [ℓ_t]
      rw [halfLineConv_indicator_Icc hu.2, halfLineConv_congr_ae_Ici hℓ_ae hℓ_ae u]
    rw [← h1, ← h2, halfLineConv_apply, halfLineConv_apply]
    refine integral_mono_ae hi1 hi2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hr_le_ℓ] with y hy hle
    have hy_t : y ∈ Icc 0 t := ⟨hy.1, hy.2.trans hu.2⟩
    have huy_t : u - y ∈ Icc 0 t := ⟨sub_nonneg.mpr hy.2, (sub_le_self u hy.1).trans hu.2⟩
    dsimp only [r_t, ℓ_t]
    rw [indicator_of_mem hy_t, indicator_of_mem hy_t, indicator_of_mem huy_t]
    exact mul_le_mul_of_nonneg_right hle (hℓ_nn (u - y))
  rw [halfLineConv_comm 1 (halfLineConv (scalarResolvent s ℓ) ℓ) t,
    halfLineConv_comm 1 (halfLineConv ℓ ℓ) t, halfLineConv_apply, halfLineConv_apply]
  refine integral_mono_ae
    ((locallyIntegrableOn_Ici_iff.mp
      (locallyIntegrableOn_halfLineConv hr_loc h.locIntegrable_right) t ht).congr_fun
        (fun u _ ↦ by simp) measurableSet_Icc)
    ((locallyIntegrableOn_Ici_iff.mp
      (locallyIntegrableOn_halfLineConv h.locIntegrable_right h.locIntegrable_right) t
        ht).congr_fun (fun u _ ↦ by simp) measurableSet_Icc) ?_
  filter_upwards [hae_le] with u hu
  simpa only [Pi.one_apply, mul_one] using hu

private lemma tendsto_one_sub_exp_neg_mul_div (x : ℝ) :
    Tendsto (fun s : ℝ ↦ (1 - Real.exp (-s * x)) / s) (𝓝[>] 0) (𝓝 x) := by
  have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s * x)) (-x) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -s * x) (-1 * x) 0 :=
      (hasDerivAt_neg (0 : ℝ)).mul_const x
    simpa only [neg_zero, zero_mul, Real.exp_zero, one_mul, neg_one_mul] using h1.exp
  have hsub : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ (hs : 0 < _) ↦ hs.ne'
  have hsl := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left (nhdsWithin_mono 0 hsub)
  have hlim : Tendsto (fun s : ℝ ↦ -(s⁻¹ * (Real.exp (-s * x) - 1))) (𝓝[>] 0) (𝓝 (-(-x))) := by
    simpa only [zero_add, sub_zero, neg_zero, zero_mul, Real.exp_zero, smul_eq_mul] using hsl.neg
  rw [neg_neg] at hlim
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦ ?_)
  dsimp only
  field_simp [hs.ne']
  ring

private lemma one_sub_exp_neg_mul_div_le {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    0 ≤ (1 - Real.exp (-s * x)) / s ∧ (1 - Real.exp (-s * x)) / s ≤ x := by
  have h1 : Real.exp (-s * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h2 := Real.add_one_le_exp (-s * x)
  exact ⟨div_nonneg (sub_nonneg.mpr h1) hs.le, (div_le_iff₀ hs).mpr (by linarith)⟩

private lemma integrable_exp_neg_mul_nnreal {μ : Measure ℝ≥0} [IsFiniteMeasure μ]
    {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun τ : ℝ≥0 ↦ Real.exp (-s * (τ : ℝ))) μ :=
  Integrable.of_bound
    ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).aestronglyMeasurable)
    1 (Eventually.of_forall fun τ ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) τ.2))

private lemma integral_one_sub_exp_neg_mul_div {k ℓ : ℝ → ℝ} (h : IsPCKernelPair k ℓ)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s) :
    ∫ τ : ℝ≥0, (1 - Real.exp (-s * (τ : ℝ))) / s ∂(pcSubordinatorLaw ℓ t) =
      halfLineConv 1 (scalarResolvent s ℓ) t := by
  have : IsProbabilityMeasure (pcSubordinatorLaw ℓ t) :=
    h.isProbabilityMeasure_pcSubordinatorLaw t
  have hexp_i : Integrable (fun τ : ℝ≥0 ↦ Real.exp (-s * (τ : ℝ))) (pcSubordinatorLaw ℓ t) :=
    integrable_exp_neg_mul_nnreal hs.le
  have hmul : (fun τ : ℝ≥0 ↦ (1 - Real.exp (-s * (τ : ℝ))) / s) =
      fun τ : ℝ≥0 ↦ s⁻¹ * ((1 : ℝ) - Real.exp (-s * (τ : ℝ))) := funext fun _ ↦ by ring
  rw [hmul, integral_const_mul, integral_sub (integrable_const (1 : ℝ)) hexp_i,
    integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
    h.integral_exp_neg_mul_pcSubordinatorLaw ht hs.le, pcSubordinatorLaplace_apply]
  field_simp [hs.ne']
  ring

/-- Integrability of the operational-time coordinate $\tau \mapsto \tau$ under
`pcSubordinatorLaw ℓ t` for every $t \ge 0$. -/
theorem IsPCKernelPair.integrable_coe_pcSubordinatorLaw {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun τ : ℝ≥0 ↦ (τ : ℝ)) (pcSubordinatorLaw ℓ t) := by
  let ν := pcSubordinatorLaw ℓ t
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_pcSubordinatorLaw t
  let s : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hs_pos : ∀ n : ℕ, 0 < s n := fun n ↦ by dsimp only [s]; positivity
  let f : ℕ → ℝ≥0 → ℝ := fun n τ ↦ (1 - Real.exp (-s n * (τ : ℝ))) / s n
  let F : ℕ → ℝ≥0 → ℝ≥0∞ := fun n τ ↦ ENNReal.ofReal (f n τ)
  have hf_nn : ∀ n τ, 0 ≤ f n τ := fun n τ ↦
    (one_sub_exp_neg_mul_div_le (hs_pos n) τ.2).1
  have hF_m : ∀ n, Measurable (F n) := fun n ↦
    ENNReal.measurable_ofReal.comp
      (((continuous_const.sub (Real.continuous_exp.comp
        (continuous_const.mul NNReal.continuous_coe))).div_const (s n)).measurable)
  have hs_lim : Tendsto s atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))),
      Eventually.of_forall hs_pos⟩
  have hlim_pt : ∀ τ : ℝ≥0, Tendsto (fun n ↦ F n τ) atTop (𝓝 (ENNReal.ofReal (τ : ℝ))) :=
    fun τ ↦ ENNReal.tendsto_ofReal ((tendsto_one_sub_exp_neg_mul_div (τ : ℝ)).comp hs_lim)
  have hfatou := MeasureTheory.lintegral_liminf_le (μ := ν) (u := atTop) hF_m
  have hliminf_eq : (fun τ : ℝ≥0 ↦ Filter.liminf (fun n ↦ F n τ) atTop) =
      fun τ : ℝ≥0 ↦ ENNReal.ofReal (τ : ℝ) :=
    funext fun τ ↦ (hlim_pt τ).liminf_eq
  rw [hliminf_eq] at hfatou
  have hint_le : ∀ n : ℕ, ∫⁻ τ, F n τ ∂ν ≤ ENNReal.ofReal (halfLineConv 1 ℓ t) := fun n ↦ by
    have hf_cont : Continuous (f n) :=
      (continuous_const.sub (Real.continuous_exp.comp
        (continuous_const.mul NNReal.continuous_coe))).div_const (s n)
    have hf_bdd : ∀ τ : ℝ≥0, ‖f n τ‖ ≤ (s n)⁻¹ := fun τ ↦ by
      rw [Real.norm_of_nonneg (hf_nn n τ)]
      have hexp_pos : 0 < Real.exp (-s n * (τ : ℝ)) := Real.exp_pos _
      rw [div_le_iff₀ (hs_pos n), inv_mul_cancel₀ (hs_pos n).ne']
      linarith
    have hf_int : Integrable (f n) ν := Integrable.of_bound hf_cont.aestronglyMeasurable (s n)⁻¹
      (Eventually.of_forall hf_bdd)
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall (hf_nn n)),
      integral_one_sub_exp_neg_mul_div h ht (hs_pos n)]
    exact ENNReal.ofReal_le_ofReal (halfLineConv_one_mono_ae
      (locallyIntegrableOn_scalarResolvent (s n) h.locIntegrable_right)
      h.locIntegrable_right (h.scalarResolvent_ae_le_right (hs_pos n).le) ht)
  have hfin : ∫⁻ τ : ℝ≥0, ENNReal.ofReal (τ : ℝ) ∂ν < ⊤ :=
    (hfatou.trans (Filter.liminf_le_of_frequently_le
      (Eventually.frequently (Eventually.of_forall hint_le)))).trans_lt ENNReal.ofReal_lt_top
  refine ⟨NNReal.continuous_coe.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  simpa only [Real.eNorm_eq_ofReal (NNReal.coe_nonneg _)] using hfin

/-- First-moment identity for the $(\mathcal{PC})$ inverse subordinator:
$\int_{\mathbb{R}_{\ge 0}} \tau\,\mathrm{d}\nu_t(\tau) = (1 * \ell)(t)$ for all $t \ge 0$. -/
theorem IsPCKernelPair.integral_coe_pcSubordinatorLaw {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ τ : ℝ≥0, (τ : ℝ) ∂(pcSubordinatorLaw ℓ t) = halfLineConv 1 ℓ t := by
  let ν := pcSubordinatorLaw ℓ t
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_pcSubordinatorLaw t
  have hint_coe := h.integrable_coe_pcSubordinatorLaw ht
  have hdct : Tendsto (fun s : ℝ ↦ ∫ τ : ℝ≥0, (1 - Real.exp (-s * (τ : ℝ))) / s ∂ν)
      (𝓝[>] 0) (𝓝 (∫ τ : ℝ≥0, (τ : ℝ) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun s (τ : ℝ≥0) ↦ (1 - Real.exp (-s * (τ : ℝ))) / s)
      (fun τ : ℝ≥0 ↦ (τ : ℝ)) ?_ ?_ hint_coe ?_
    · filter_upwards [self_mem_nhdsWithin] with s _
      exact ((continuous_const.sub (Real.continuous_exp.comp
        (continuous_const.mul NNReal.continuous_coe))).div_const s).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      refine Eventually.of_forall fun τ : ℝ≥0 ↦ ?_
      have hb := one_sub_exp_neg_mul_div_le hs (NNReal.coe_nonneg τ)
      rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
      exact hb.2
    · exact Eventually.of_forall fun τ : ℝ≥0 ↦ tendsto_one_sub_exp_neg_mul_div (τ : ℝ)
  have hval : Tendsto (fun s : ℝ ↦ ∫ τ : ℝ≥0, (1 - Real.exp (-s * (τ : ℝ))) / s ∂ν)
      (𝓝[>] 0) (𝓝 (halfLineConv 1 ℓ t)) := by
    have hid : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds continuousAt_id.tendsto
    have hlow : Tendsto (fun s : ℝ ↦ halfLineConv 1 ℓ t -
        s * halfLineConv 1 (halfLineConv ℓ ℓ) t) (𝓝[>] 0) (𝓝 (halfLineConv 1 ℓ t)) := by
      simpa only [zero_mul, sub_zero] using
        tendsto_const_nhds.sub (hid.mul_const (halfLineConv 1 (halfLineConv ℓ ℓ) t))
    have hlim_conv : Tendsto (fun s : ℝ ↦ halfLineConv 1 (scalarResolvent s ℓ) t)
        (𝓝[>] 0) (𝓝 (halfLineConv 1 ℓ t)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        have hdiff := conv_one_sub_conv_one_scalarResolvent_eq h s t
        have hle := conv_one_conv_scalarResolvent_right_le h ht hs.le
        linarith [mul_le_mul_of_nonneg_left hle hs.le]
      · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        exact halfLineConv_one_mono_ae
          (locallyIntegrableOn_scalarResolvent s h.locIntegrable_right)
          h.locIntegrable_right (h.scalarResolvent_ae_le_right hs.le) ht
    refine hlim_conv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    exact (integral_one_sub_exp_neg_mul_div h ht hs).symm
  exact tendsto_nhds_unique hdct hval

private lemma quad_exp_rem_nonneg (u : ℝ) : 0 ≤ u - 1 + Real.exp (-u) := by
  linarith [Real.add_one_le_exp (-u)]

private lemma tendsto_quad_exp_rem_div (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun s : ℝ ↦ (s * x - 1 + Real.exp (-s * x)) / s ^ 2) (𝓝[>] 0) (𝓝 (x ^ 2 / 2)) := by
  have hbound : ∀ᶠ s in 𝓝[>] 0,
      |(s * x - 1 + Real.exp (-s * x)) / s ^ 2 - x ^ 2 / 2| ≤ s * x ^ 3 := by
    have hlt : ∀ᶠ s in 𝓝[>] 0, s < (x + 1)⁻¹ :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.eventually (gt_mem_nhds (by positivity))
    filter_upwards [self_mem_nhdsWithin, hlt] with s (hs : 0 < s) hslt
    have hsx_le : |-s * x| ≤ 1 := by
      rw [abs_mul, abs_neg, abs_of_pos hs, abs_of_nonneg hx]
      have hx1 : 0 < x + 1 := by positivity
      have h1 : s * (x + 1) ≤ 1 := by
        rw [inv_eq_one_div] at hslt
        exact ((lt_div_iff₀ hx1).mp hslt).le
      nlinarith
    have hb := Real.exp_bound hsx_le (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat, Nat.succ_eq_add_one] at hb
    rw [show (3 : ℕ) + 1 = 4 by norm_num,
      show (Nat.factorial 3 : ℝ) = 6 by norm_num,
      abs_mul, abs_neg, abs_of_pos hs, abs_of_nonneg hx] at hb
    have hrem : |Real.exp (-s * x) - (1 + -s * x + (-s * x) ^ 2 / 2)| ≤
        s ^ 3 * x ^ 3 := by
      refine hb.trans ?_
      rw [mul_pow]
      nlinarith [pow_nonneg hs.le 3, pow_nonneg hx 3]
    have hs2_pos : (0 : ℝ) < s ^ 2 := sq_pos_of_pos hs
    have hdiff : (s * x - 1 + Real.exp (-s * x)) / s ^ 2 - x ^ 2 / 2 =
        (Real.exp (-s * x) - (1 + -s * x + (-s * x) ^ 2 / 2)) / s ^ 2 := by
      field_simp [hs.ne']
      ring
    rw [hdiff, abs_div, abs_of_pos hs2_pos, div_le_iff₀ hs2_pos]
    nlinarith [pow_nonneg hs.le 3, pow_nonneg hx 3]
  have hid : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds continuousAt_id.tendsto
  have hzero : Tendsto (fun s : ℝ ↦ s * x ^ 3) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using hid.mul_const (x ^ 3)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hbound.mono fun _ hs ↦ by simpa only [Real.norm_eq_abs] using hs) hzero

/-- Square integrability ($\tau \in L^2(\nu_t)$) of the operational-time coordinate under
`pcSubordinatorLaw ℓ t` for every $t \ge 0$. -/
theorem IsPCKernelPair.memLp_coe_two_pcSubordinatorLaw {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun τ : ℝ≥0 ↦ (τ : ℝ)) 2 (pcSubordinatorLaw ℓ t) := by
  let ν := pcSubordinatorLaw ℓ t
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_pcSubordinatorLaw t
  have hint_coe := h.integrable_coe_pcSubordinatorLaw ht
  let s : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hs_pos : ∀ n : ℕ, 0 < s n := fun n ↦ by dsimp only [s]; positivity
  let g : ℕ → ℝ≥0 → ℝ := fun n τ ↦ (s n * (τ : ℝ) - 1 + Real.exp (-s n * (τ : ℝ))) / s n ^ 2
  let G : ℕ → ℝ≥0 → ℝ≥0∞ := fun n τ ↦ ENNReal.ofReal (g n τ)
  have hg_nn : ∀ n τ, 0 ≤ g n τ := fun n τ ↦ by
    dsimp only [g]
    refine div_nonneg ?_ (sq_nonneg _)
    simpa only [neg_mul] using quad_exp_rem_nonneg (s n * (τ : ℝ))
  have hG_m : ∀ n, Measurable (G n) := fun n ↦
    ENNReal.measurable_ofReal.comp
      ((((continuous_const.mul NNReal.continuous_coe).sub continuous_const).add
        (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe))).div_const
          (s n ^ 2)).measurable
  have hs_lim : Tendsto s atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))),
      Eventually.of_forall hs_pos⟩
  have hlim_pt : ∀ τ : ℝ≥0,
      Tendsto (fun n ↦ G n τ) atTop (𝓝 (ENNReal.ofReal ((τ : ℝ) ^ 2 / 2))) :=
    fun τ ↦ ENNReal.tendsto_ofReal ((tendsto_quad_exp_rem_div (τ : ℝ) τ.2).comp hs_lim)
  have hfatou := MeasureTheory.lintegral_liminf_le (μ := ν) (u := atTop) hG_m
  have hliminf_eq : (fun τ : ℝ≥0 ↦ Filter.liminf (fun n ↦ G n τ) atTop) =
      fun τ : ℝ≥0 ↦ ENNReal.ofReal ((τ : ℝ) ^ 2 / 2) :=
    funext fun τ ↦ (hlim_pt τ).liminf_eq
  rw [hliminf_eq] at hfatou
  have hint_le : ∀ n : ℕ,
      ∫⁻ τ, G n τ ∂ν ≤ ENNReal.ofReal (halfLineConv 1 (halfLineConv ℓ ℓ) t) := fun n ↦ by
    have hexp_i := integrable_exp_neg_mul_nnreal (μ := ν) (hs_pos n).le
    have heq_g : g n = fun τ : ℝ≥0 ↦
        (s n ^ 2)⁻¹ * (s n * (τ : ℝ) - 1 + Real.exp (-s n * (τ : ℝ))) :=
      funext fun τ ↦ by dsimp only [g]; ring
    have hg_int : Integrable (g n) ν := by
      rw [heq_g]
      exact (((hint_coe.const_mul (s n)).sub (integrable_const (1 : ℝ))).add hexp_i).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall (hg_nn n))]
    have hg_val : ∫ τ : ℝ≥0, g n τ ∂ν =
        halfLineConv 1 (halfLineConv (scalarResolvent (s n) ℓ) ℓ) t := by
      have hlin_i : Integrable (fun τ : ℝ≥0 ↦ s n * (τ : ℝ) - 1) ν :=
        (hint_coe.const_mul (s n)).sub (integrable_const (1 : ℝ))
      have hmul_i : Integrable (fun τ : ℝ≥0 ↦ s n * (τ : ℝ)) ν := hint_coe.const_mul (s n)
      rw [heq_g, integral_const_mul, integral_add hlin_i hexp_i,
        integral_sub hmul_i (integrable_const (1 : ℝ)),
        integral_const_mul, integral_const, smul_eq_mul,
        Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
        h.integral_coe_pcSubordinatorLaw ht,
        h.integral_exp_neg_mul_pcSubordinatorLaw ht (hs_pos n).le, pcSubordinatorLaplace_apply]
      have hsub := conv_one_sub_conv_one_scalarResolvent_eq h (s n) t
      have hsn : s n ≠ 0 := (hs_pos n).ne'
      field_simp [hsn]
      linear_combination (s n) * hsub
    rw [hg_val]
    exact ENNReal.ofReal_le_ofReal (conv_one_conv_scalarResolvent_right_le h ht (hs_pos n).le)
  have hfin_half : ∫⁻ τ : ℝ≥0, ENNReal.ofReal ((τ : ℝ) ^ 2 / 2) ∂ν < ⊤ :=
    (hfatou.trans (Filter.liminf_le_of_frequently_le
      (Eventually.frequently (Eventually.of_forall hint_le)))).trans_lt ENNReal.ofReal_lt_top
  have hsq_half_int : Integrable (fun τ : ℝ≥0 ↦ (τ : ℝ) ^ 2 / 2) ν := by
    refine ⟨((NNReal.continuous_coe.pow 2).div_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simpa only [Real.eNorm_eq_ofReal (div_nonneg (sq_nonneg _) zero_le_two)] using hfin_half
  have hsq_int : Integrable (fun τ : ℝ≥0 ↦ (τ : ℝ) ^ 2) ν := by
    simpa only [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hsq_half_int.const_mul 2
  exact (memLp_two_iff_integrable_sq NNReal.continuous_coe.aestronglyMeasurable).mpr hsq_int

end Papers.arxiv_2101_07323
