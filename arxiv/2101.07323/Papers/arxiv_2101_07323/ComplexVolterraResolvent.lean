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

public import Papers.arxiv_2101_07323.Defs

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Complex Scalar Volterra Resolvents

Existence and local integrability of the complex integral scalar Volterra resolvent
`complexScalarResolvent η ℓ` solving $r_\eta + \eta (r_\eta * \ell) = \ell$ on $[0, \infty)$ for
every $\eta \in \mathbb{C}$ and $\ell \in L^1_{\mathrm{loc}}([0, \infty); \mathbb{C})$ in
`arXiv:2101.07323v1`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2101_07323.isComplexScalarResolvent_complexScalarResolvent`

## Source correspondence

In `Non-local-Tele-_Alegria-Pozo_-Accepted-Version.tex`
(`arXiv:2101.07323v1`):

- Section 2 (``, ``, L179–184): complex scalar Volterra
  resolvent for $\eta \in \mathbb{C}$ and $\ell \in L^1_{\mathrm{loc}}(\mathbb{R}_+)$.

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

private lemma complexHalfLineConv_comm (f g : ℝ → ℂ) (t : ℝ) :
    complexHalfLineConv f g t = complexHalfLineConv g f t := by
  rw [complexHalfLineConv_apply, complexHalfLineConv_apply,
    ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
    ← integral_sub_left_eq_self _ volume t]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  by_cases hs : s ∈ Icc (0 : ℝ) t
  · have hts : t - s ∈ Icc (0 : ℝ) t := ⟨sub_nonneg.mpr hs.2, sub_le_self t hs.1⟩
    simp [indicator_of_mem hs, indicator_of_mem hts, mul_comm]
  · have hts : t - s ∉ Icc (0 : ℝ) t := fun h ↦ hs ⟨by linarith [h.2], by linarith [h.1]⟩
    simp [indicator_of_notMem hs, indicator_of_notMem hts]

private lemma complexHalfLineConv_congr_ae_Ici {f₁ f₂ g₁ g₂ : ℝ → ℂ}
    (hf : f₁ =ᵐ[volume.restrict (Ici 0)] f₂) (hg : g₁ =ᵐ[volume.restrict (Ici 0)] g₂) (t : ℝ) :
    complexHalfLineConv f₁ g₁ t = complexHalfLineConv f₂ g₂ t := by
  have h1 : complexHalfLineConv f₁ g₁ t = complexHalfLineConv f₂ g₁ t := by
    rw [complexHalfLineConv_apply, complexHalfLineConv_apply]
    exact integral_congr_ae <|
      (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hf).mono fun s hs ↦ by
        dsimp only; rw [hs]
  rw [h1, complexHalfLineConv_comm f₂ g₁ t, complexHalfLineConv_comm f₂ g₂ t]
  rw [complexHalfLineConv_apply, complexHalfLineConv_apply]
  exact integral_congr_ae <|
    (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hg).mono fun s hs ↦ by
      dsimp only; rw [hs]

private lemma measurable_complexHalfLineConv {f g : ℝ → ℂ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (complexHalfLineConv f g) := by
  let K : ℝ × ℝ → ℂ :=
    {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1}.indicator fun q ↦ f q.2 * g (q.1 - q.2)
  have hK : Measurable K :=
    (by fun_prop : Measurable fun q : ℝ × ℝ ↦ f q.2 * g (q.1 - q.2)).indicator
      ((measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst))
  have heq : complexHalfLineConv f g = fun t ↦ ∫ s, K (t, s) := funext fun t ↦ by
    rw [complexHalfLineConv_apply, ← integral_indicator measurableSet_Icc]
    exact integral_congr_ae (Eventually.of_forall fun s ↦ by
      by_cases hs : 0 ≤ s ∧ s ≤ t <;> simp [K, Set.indicator, hs])
  rw [heq]; exact hK.stronglyMeasurable.integral_prod_right'.measurable

private lemma measurable_complexHalfLineConvIter {f : ℝ → ℂ} (hf : Measurable f) :
    ∀ n : ℕ, Measurable (complexHalfLineConvIter f n)
  | 0 => by
      have heq : complexHalfLineConvIter f 0 = (Ici (0 : ℝ)).indicator f :=
        funext (complexHalfLineConvIter_zero f)
      rw [heq]; exact hf.indicator measurableSet_Ici
  | n + 1 => by
      have heq : complexHalfLineConvIter f (n + 1) =
          complexHalfLineConv (complexHalfLineConvIter f n) f :=
        funext (complexHalfLineConvIter_succ f n)
      rw [heq]
      exact measurable_complexHalfLineConv (measurable_complexHalfLineConvIter hf n) hf

private lemma complexHalfLineConvIter_congr_ae_succ {f₁ f₂ : ℝ → ℂ}
    (hf : f₁ =ᵐ[volume.restrict (Ici 0)] f₂) :
    ∀ (n : ℕ) (t : ℝ),
      complexHalfLineConvIter f₁ (n + 1) t = complexHalfLineConvIter f₂ (n + 1) t
  | 0, t => by
      simp only [complexHalfLineConvIter_succ]
      have h0 : complexHalfLineConvIter f₁ 0 =ᵐ[volume.restrict (Ici 0)]
          complexHalfLineConvIter f₂ 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Ici, hf] with s hs hfs
        simp [complexHalfLineConvIter_zero, indicator_of_mem hs, hfs]
      exact complexHalfLineConv_congr_ae_Ici h0 hf t
  | n + 1, t => by
      simp only [complexHalfLineConvIter_succ]
      exact complexHalfLineConv_congr_ae_Ici
        (Eventually.of_forall (complexHalfLineConvIter_congr_ae_succ hf n)) hf t

private lemma enorm_complexHalfLineConvIter_le {g : ℝ → ℂ} :
    ∀ (n : ℕ) (t : ℝ),
      ‖complexHalfLineConvIter g n t‖ₑ ≤ halfLineConvPowENN (fun s ↦ ‖g s‖ₑ) n t
  | 0, t => by by_cases ht : 0 ≤ t <;> simp [complexHalfLineConvIter_zero, Set.indicator, ht]
  | n + 1, t => by
      rw [complexHalfLineConvIter_succ, complexHalfLineConv_apply, halfLineConvPowENN_succ,
        halfLineConvENN_apply]
      refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun s ↦ ?_)
      rw [eNorm_mul]
      exact mul_le_mul_of_nonneg_right (enorm_complexHalfLineConvIter_le n s) zero_le

private lemma exists_pos_exp_tilt_enorm_lt_half {g : ℝ → ℂ} (hg : Measurable g)
    (hgi : IntegrableOn g (Ici 0)) (c : ℝ) (hc : 0 ≤ c) :
    ∃ α : ℝ, 0 < α ∧ ∫ t in Ici 0, Real.exp (-α * t) * (c * ‖g t‖) < 1 / 2 := by
  let μ : Measure ℝ := volume.restrict (Ici 0)
  let F : ℕ → ℝ → ℝ := fun n t ↦ Real.exp (-((n : ℝ) + 1) * t) * (c * ‖g t‖)
  have hlim : Tendsto (fun n : ℕ ↦ ∫ t, F n t ∂μ) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun t ↦ c * ‖g t‖)
      (fun n ↦ (by fun_prop : Measurable (F n)).aestronglyMeasurable) (hgi.norm.const_mul c)
      (fun n ↦ ae_restrict_of_forall_mem measurableSet_Ici fun t (ht : 0 ≤ t) ↦ by
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
          (mul_nonneg hc (norm_nonneg _)))]
        exact mul_le_of_le_one_left (mul_nonneg hc (norm_nonneg _))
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
          (Real.tendsto_exp_atBot.comp hatBot).mul_const (c * ‖g t‖))
  simp only [integral_zero] at hlim
  rcases (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists with ⟨n, hn⟩
  exact ⟨(n : ℝ) + 1, by positivity, hn⟩

/-- Existence and local integrability of the complex scalar Volterra resolvent: for every
$\eta \in \mathbb{C}$ and $\ell \in L^1_{\mathrm{loc}}([0, \infty); \mathbb{C})$, the Neumann series
`complexScalarResolvent η ℓ` satisfies `IsComplexScalarResolvent η ℓ (complexScalarResolvent η ℓ)`.
-/
theorem isComplexScalarResolvent_complexScalarResolvent (η : ℂ) {ℓ : ℝ → ℂ}
    (hℓ : LocallyIntegrableOn ℓ (Ici 0) volume) :
    IsComplexScalarResolvent η ℓ (complexScalarResolvent η ℓ) := by
  by_cases hη : η = 0
  · subst hη
    have h0 : ∀ t ≥ 0, complexScalarResolvent 0 ℓ t = ℓ t := fun t ht ↦ by
      have hm : t ∈ Ici (0 : ℝ) := ht
      rw [complexScalarResolvent_apply, tsum_eq_single 0]
      · simp [complexHalfLineConvIter_zero, indicator_of_mem hm]
      · intro n hn; simp [zero_pow hn]
    refine isComplexScalarResolvent_iff.mpr ⟨locallyIntegrableOn_Ici_iff.mpr fun T hT ↦
      (locallyIntegrableOn_Ici_iff.mp hℓ T hT).congr_fun
        (fun t ht ↦ (h0 t ht.1).symm) measurableSet_Icc, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [h0 t ht.le, zero_mul, add_zero]
  · rcases exists_measurable_ae_eq_Ici hℓ with ⟨ℓ_m, hℓ_m, _, hℓ_ae⟩
    have hrae : complexScalarResolvent η ℓ_m =ᵐ[volume.restrict (Ici 0)]
        complexScalarResolvent η ℓ := by
      filter_upwards [ae_restrict_mem measurableSet_Ici, hℓ_ae] with t ht hℓt
      rw [complexScalarResolvent_apply, complexScalarResolvent_apply]
      refine tsum_congr fun n ↦ ?_
      cases n with
      | zero => simp [complexHalfLineConvIter_zero, indicator_of_mem ht, hℓt]
      | succ m => rw [complexHalfLineConvIter_congr_ae_succ hℓ_ae m t]
    have hT_props : ∀ T ≥ (0 : ℝ),
        IntegrableOn (complexScalarResolvent η ℓ_m) (Icc 0 T) ∧
          ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
            complexScalarResolvent η ℓ_m t +
              η * complexHalfLineConv (complexScalarResolvent η ℓ_m) ℓ_m t = ℓ_m t := by
      intro T hT
      let ℓT : ℝ → ℂ := (Icc 0 T).indicator ℓ_m
      have hℓT_m : Measurable ℓT := hℓ_m.indicator measurableSet_Icc
      have hℓT_i : IntegrableOn ℓT (Ici 0) :=
        ((integrable_indicator_iff measurableSet_Icc).mpr
          ((locallyIntegrableOn_Ici_iff.mp hℓ T hT).congr_fun_ae
            (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hℓ_ae.symm))).integrableOn
      rcases exists_pos_exp_tilt_enorm_lt_half hℓT_m hℓT_i ‖η‖ (norm_nonneg η) with ⟨α, hα, hlt⟩
      let g : ℝ → ℂ := fun s ↦ (-η) * (Real.exp (-α * s) : ℂ) * ℓT s
      have hg_m : Measurable g := by fun_prop
      have hterm_eq : ∀ (n : ℕ) (t : ℝ), t ≤ T →
          complexHalfLineConvIter g n t =
            (-η) ^ (n + 1) * (Real.exp (-α * t) : ℂ) * complexHalfLineConvIter ℓ_m n t := by
        intro n
        induction n with
        | zero =>
            intro t ht
            by_cases ht0 : 0 ≤ t
            · have h1 : t ∈ Icc 0 T := ⟨ht0, ht⟩
              have h2 : t ∈ Ici (0 : ℝ) := ht0
              simp [g, ℓT, complexHalfLineConvIter_zero, indicator_of_mem h1, indicator_of_mem h2,
                mul_assoc]
            · have h2 : t ∉ Ici (0 : ℝ) := ht0
              simp [complexHalfLineConvIter_zero, indicator_of_notMem h2]
        | succ m ih =>
            intro t ht
            simp only [complexHalfLineConvIter_succ, complexHalfLineConv_apply]
            have hcongr : ∫ s in Icc 0 t, complexHalfLineConvIter g m s * g (t - s) =
                ∫ s in Icc 0 t, (-η) ^ (m + 1 + 1) * (Real.exp (-α * t) : ℂ) *
                  (complexHalfLineConvIter ℓ_m m s * ℓ_m (t - s)) := by
              refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
              rw [ih s (hs.2.trans ht)]
              have hts : t - s ∈ Icc 0 T := ⟨sub_nonneg.mpr hs.2, (sub_le_self t hs.1).trans ht⟩
              have hexp : Real.exp (-α * s) * Real.exp (-α * (t - s)) = Real.exp (-α * t) := by
                rw [← Real.exp_add]; congr 1; ring
              dsimp only [g, ℓT]
              rw [indicator_of_mem hts]
              calc (-η) ^ (m + 1) * (Real.exp (-α * s) : ℂ) * complexHalfLineConvIter ℓ_m m s *
                    (-η * (Real.exp (-α * (t - s)) : ℂ) * ℓ_m (t - s))
                  = (-η) ^ (m + 1 + 1) *
                      ((Real.exp (-α * s) : ℂ) * (Real.exp (-α * (t - s)) : ℂ)) *
                      (complexHalfLineConvIter ℓ_m m s * ℓ_m (t - s)) := by
                    rw [pow_succ]; ring
                _ = _ := by rw [← Complex.ofReal_mul, hexp]
            rw [hcongr, integral_const_mul]
      let Φ : ℝ → ℝ≥0∞ := fun s ↦ ‖g s‖ₑ
      have hΦ_m : Measurable Φ := hg_m.eNorm
      have hgnorm : ∀ s, ‖g s‖ = Real.exp (-α * s) * (‖η‖ * ‖ℓT s‖) := fun s ↦ by
        simp only [g, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)]
        ring
      have hg_norm_i : IntegrableOn (fun s ↦ ‖g s‖) (Ici 0) := by
        simp_rw [hgnorm]
        refine (hℓT_i.norm.const_mul ‖η‖).mono'
          (by fun_prop : Measurable fun s ↦
            Real.exp (-α * s) * (‖η‖ * ‖ℓT s‖)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ici] with s (hs : 0 ≤ s)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)))]
        exact mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hs))
      have hΦ_int : ∫⁻ s in Ici 0, Φ s ≤ ENNReal.ofReal (1 / 2) := by
        have heq_l : ∫⁻ s in Ici 0, Φ s = ENNReal.ofReal (∫ s in Ici 0, ‖g s‖) := by
          rw [ofReal_integral_eq_lintegral_ofReal hg_norm_i
            (Eventually.of_forall fun _ ↦ norm_nonneg _)]
          exact lintegral_congr fun s ↦ (ofReal_norm (g s)).symm
        rw [heq_l]
        refine ENNReal.ofReal_le_ofReal ?_
        simp_rw [hgnorm]; exact hlt.le
      have htsum_lt : (∫⁻ t in Ici 0, ∑' n : ℕ, ‖complexHalfLineConvIter g n t‖ₑ) < ⊤ := by
        rw [lintegral_tsum fun n ↦ (measurable_complexHalfLineConvIter hg_m n).eNorm.aemeasurable]
        refine lt_of_le_of_lt (b := ∑' n : ℕ, (ENNReal.ofReal (1 / 2)) ^ (n + 1)) ?_ ?_
        · gcongr with n
          exact (lintegral_mono (enorm_complexHalfLineConvIter_le n)).trans
            ((lintegral_Ici_halfLineConvPowENN hΦ_m n).le.trans (pow_le_pow_left' hΦ_int (n + 1)))
        · have hgeom : (∑' n : ℕ, (ENNReal.ofReal (1 / 2)) ^ (n + 1)) =
              ENNReal.ofReal (1 / 2) * ∑' n : ℕ, (ENNReal.ofReal (1 / 2)) ^ n := by
            simp_rw [pow_succ', ENNReal.tsum_mul_left]
          rw [hgeom, ENNReal.tsum_geometric]
          refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
          rw [ENNReal.inv_lt_top, tsub_pos_iff_lt, ← ENNReal.ofReal_one]
          exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
      let S : ℝ → ℂ := fun t ↦ ∑' n : ℕ, complexHalfLineConvIter g n t
      have hS_m : Measurable S :=
        Measurable.tsum fun n ↦ measurable_complexHalfLineConvIter hg_m n
      have hsum_ae : ∀ᵐ t ∂(volume.restrict (Ici 0)),
          Summable fun n : ℕ ↦ ‖complexHalfLineConvIter g n t‖ := by
        filter_upwards [ae_lt_top (Measurable.tsum fun n ↦
          (measurable_complexHalfLineConvIter hg_m n).eNorm) htsum_lt.ne] with t ht
        exact ENNReal.tsum_coe_ne_top_iff_summable_coe.mp (by simpa [eNorm_eq_nnNorm] using ht.ne)
      let absS : ℝ → ℝ := fun t ↦ ∑' n : ℕ, ‖complexHalfLineConvIter g n t‖
      have habsS_m : Measurable absS :=
        Measurable.tsum fun n ↦ (measurable_complexHalfLineConvIter hg_m n).norm
      have habsS_i : IntegrableOn absS (Ici 0) := by
        refine ⟨habsS_m.aestronglyMeasurable, lt_of_le_of_lt (lintegral_mono_ae ?_) htsum_lt⟩
        filter_upwards [hsum_ae] with t ht
        rw [Real.eNorm_eq_ofReal (tsum_nonneg fun _ ↦ norm_nonneg _),
          ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) ht]
        exact le_of_eq (tsum_congr fun n ↦ ofReal_norm _)
      have hS_i : IntegrableOn S (Ici 0) := by
        refine habsS_i.mono' hS_m.aestronglyMeasurable ?_
        filter_upwards [hsum_ae] with t ht
        exact norm_tsum_le_tsum_norm ht
      have hSr : ∀ t ≤ T,
          S t = (-η) * (Real.exp (-α * t) : ℂ) * complexScalarResolvent η ℓ_m t := by
        intro t ht
        dsimp only [S]
        rw [complexScalarResolvent_apply, ← tsum_mul_left]
        refine tsum_congr fun n ↦ ?_
        rw [hterm_eq n t ht, pow_succ']; ring
      have hS_eq_r : ∀ t ≤ T,
          complexScalarResolvent η ℓ_m t = (-η)⁻¹ * (Real.exp (α * t) : ℂ) * S t := by
        intro t ht
        rw [hSr t ht]
        have hexp : (Real.exp (α * t) : ℂ) * (Real.exp (-α * t) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
        symm
        calc (-η)⁻¹ * (Real.exp (α * t) : ℂ) *
              ((-η) * (Real.exp (-α * t) : ℂ) * complexScalarResolvent η ℓ_m t)
            = ((-η)⁻¹ * (-η)) * ((Real.exp (α * t) : ℂ) * (Real.exp (-α * t) : ℂ)) *
                complexScalarResolvent η ℓ_m t := by ring
          _ = complexScalarResolvent η ℓ_m t := by
              rw [inv_mul_cancel₀ (neg_ne_zero.mpr hη), hexp, one_mul, one_mul]
      have hr_int_T : IntegrableOn (complexScalarResolvent η ℓ_m) (Icc 0 T) := by
        have hb : IntegrableOn (fun t ↦ (Real.exp (α * t) : ℂ) * S t) (Icc 0 T) :=
          (hS_i.mono_set Icc_subset_Ici_self).bdd_mul
            (by fun_prop : Continuous fun t ↦ (Real.exp (α * t) : ℂ)).aestronglyMeasurable
            (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
              exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hα.le))
        exact IntegrableOn.congr_fun (hb.const_mul (-η)⁻¹)
          (fun t ht ↦ by rw [hS_eq_r t ht.2]; ring) measurableSet_Icc
      refine ⟨hr_int_T, ?_⟩
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hsum_ae,
        ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self
          (ae_integrableOn_Icc_mul_sub habsS_m hg_m.norm
            (fun _ _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)
            habsS_i hg_norm_i)] with t ht hsum_t hslice
      have hsum_sub : ∀ᵐ s ∂(volume.restrict (Icc 0 t)),
          Summable fun n ↦ ‖complexHalfLineConvIter g n s‖ :=
        ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hsum_ae
      have hhasSum : HasSum (fun n : ℕ ↦ complexHalfLineConv (complexHalfLineConvIter g n) g t)
          (complexHalfLineConv S g t) := by
        simp only [complexHalfLineConv_apply]
        refine hasSum_integral_of_dominated_convergence
          (fun n s ↦ ‖complexHalfLineConvIter g n s‖ * ‖g (t - s)‖)
          (fun n ↦ ((measurable_complexHalfLineConvIter hg_m n).mul
            (hg_m.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
          (fun _ ↦ Eventually.of_forall fun _ ↦ (norm_mul _ _).le)
          (by filter_upwards [hsum_sub] with s hs; exact hs.mul_right _)
          (hslice.congr_fun (fun s _ ↦ by dsimp only [absS]; rw [← tsum_mul_right])
            measurableSet_Icc)
          (by filter_upwards [hsum_sub] with s hs
              exact hs.of_norm.hasSum.mul_right (g (t - s)))
      have hS_eq : S t - complexHalfLineConv S g t = g t := by
        have ht0 : t ∈ Ici (0 : ℝ) := ht.1
        have htail : (∑' n : ℕ, complexHalfLineConvIter g (n + 1) t) =
            complexHalfLineConv S g t := by
          simp_rw [complexHalfLineConvIter_succ]
          exact hhasSum.tsum_eq
        have hsplit := hsum_t.of_norm.tsum_eq_zero_add
        dsimp only [S]
        rw [hsplit, htail, complexHalfLineConvIter_zero, indicator_of_mem ht0]
        ring
      have hconv_rel : complexHalfLineConv S g t =
          (η ^ 2 : ℂ) * (Real.exp (-α * t) : ℂ) *
            complexHalfLineConv (complexScalarResolvent η ℓ_m) ℓ_m t := by
        rw [complexHalfLineConv_apply, complexHalfLineConv_apply, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
        have hsT : s ≤ T := hs.2.trans ht.2
        have hts : t - s ∈ Icc 0 T := ⟨sub_nonneg.mpr hs.2, (sub_le_self t hs.1).trans ht.2⟩
        have hexp : Real.exp (-α * s) * Real.exp (-α * (t - s)) = Real.exp (-α * t) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hSr s hsT]
        dsimp only [g, ℓT]
        rw [indicator_of_mem hts]
        calc (-η) * (Real.exp (-α * s) : ℂ) * complexScalarResolvent η ℓ_m s *
              (-η * (Real.exp (-α * (t - s)) : ℂ) * ℓ_m (t - s))
            = η ^ 2 * ((Real.exp (-α * s) : ℂ) * (Real.exp (-α * (t - s)) : ℂ)) *
                (complexScalarResolvent η ℓ_m s * ℓ_m (t - s)) := by ring
          _ = _ := by rw [← Complex.ofReal_mul, hexp]
      have hg_t : g t = (-η) * (Real.exp (-α * t) : ℂ) * ℓ_m t := by
        dsimp only [g, ℓT]; rw [indicator_of_mem ht]
      rw [hSr t ht.2, hconv_rel, hg_t] at hS_eq
      have hne : (-η) * (Real.exp (-α * t) : ℂ) ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr hη) (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
      exact mul_left_cancel₀ hne (by linear_combination hS_eq)
    refine isComplexScalarResolvent_iff.mpr ⟨locallyIntegrableOn_Ici_iff.mpr fun T hT ↦
      (hT_props T hT).1.congr_fun_ae
        (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hrae), ?_⟩
    refine ae_restrict_of_ae_restrict_of_subset Ioi_subset_Ici_self ?_
    have hcov : (⋃ N : ℕ, Icc (0 : ℝ) N) = Ici 0 :=
      Subset.antisymm (iUnion_subset fun _ ↦ Icc_subset_Ici_self) fun x hx ↦
        mem_iUnion.mpr ⟨⌈x⌉₊, hx, Nat.le_ceil x⟩
    have hae_m : ∀ᵐ t ∂(volume.restrict (Ici 0)),
        complexScalarResolvent η ℓ_m t +
          η * complexHalfLineConv (complexScalarResolvent η ℓ_m) ℓ_m t = ℓ_m t := by
      rw [← hcov, ae_restrict_iUnion_iff]
      exact fun N ↦ (hT_props N (Nat.cast_nonneg N)).2
    filter_upwards [hℓ_ae, hrae, hae_m] with t hℓt hrt heq
    rwa [hrt, hℓt, complexHalfLineConv_congr_ae_Ici hrae hℓ_ae t] at heq

end Papers.arxiv_2101_07323
