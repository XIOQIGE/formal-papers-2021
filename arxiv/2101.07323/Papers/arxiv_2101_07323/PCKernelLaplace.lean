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

public import Papers.arxiv_2101_07323.PCKernelPositivity

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Shifted $(\mathcal{PC})$ Closure and Real Laplace Transforms of Resolvents

Shifted $(\mathcal{PC})$ closure, exponential integrability, and real Laplace transform identities
for Sonine kernel pairs $(k, \ell) \in (\mathcal{PC})$ and their scalar Volterra resolvents
`scalarResolvent η ℓ` in `arXiv:2101.07323v1`, proved under standard Lean axioms:

- Shifted $(\mathcal{PC})$ closure $(k + \eta, r_\eta) \in (\mathcal{PC})$ and comparison bound
  $r_\eta \le \ell$ a.e. for $\eta \ge 0$.
- Exponential integrability of $k$, $\ell$, $r_\eta$, and $1 * r_\eta$ on $(0, \infty)$ for
  $s > 0$.
- Sonine Laplace product identity $s\,\widehat{k}(s)\,\widehat{\ell}(s) = 1$, strict positivity
  $\widehat{k}(s) > 0$ and $\widehat{\ell}(s) > 0$, vanishing
  $\lim_{s \to \infty} \widehat{\ell}(s) = 0$, and the exact Laplace transform formulas for
  $r_\eta$, $1 * r_\eta$, and `pcSubordinatorLaplace`.

## Main declarations

- `Papers.arxiv_2101_07323.IsPCKernelPair.add_const_scalarResolvent`
- `Papers.arxiv_2101_07323.IsPCKernelPair.scalarResolvent_ae_le_right`
- `Papers.arxiv_2101_07323.IsPCKernelPair.integrableOn_exp_mul_left`
- `Papers.arxiv_2101_07323.IsPCKernelPair.integrableOn_exp_mul_right`
- `Papers.arxiv_2101_07323.IsPCKernelPair.realLaplaceTransform_left_mul_right`
- `Papers.arxiv_2101_07323.IsPCKernelPair.realLaplaceTransform_left_pos`
- `Papers.arxiv_2101_07323.IsPCKernelPair.realLaplaceTransform_right_pos`
- `Papers.arxiv_2101_07323.IsPCKernelPair.tendsto_realLaplaceTransform_right_atTop`
- `Papers.arxiv_2101_07323.IsPCKernelPair.integrableOn_exp_mul_scalarResolvent`
- `Papers.arxiv_2101_07323.IsPCKernelPair.realLaplaceTransform_scalarResolvent`
- `Papers.arxiv_2101_07323.IsPCKernelPair.integrableOn_exp_mul_conv_one_scalarResolvent`
- `Papers.arxiv_2101_07323.IsPCKernelPair.realLaplaceTransform_conv_one_scalarResolvent`
- `Papers.arxiv_2101_07323.IsPCKernelPair.realLaplaceTransform_pcSubordinatorLaplace`

## Source correspondence

In `Non-local-Tele-_Alegria-Pozo_-Accepted-Version.tex`
(`arXiv:2101.07323v1`):

- Section 1 (`(\mathcal{PC})`, L112–115), Section 2 (``, L179–191, and L256–259):
  Laplace transforms of $(\mathcal{PC})$ kernels, scalar Volterra resolvents, and decay at
  infinity.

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

private lemma ae_integrableOn_Icc_mul_sub_of_measurable_loc {u v : ℝ → ℝ}
    (hu : Measurable u) (hv : Measurable v)
    (hui : ∀ T ≥ (0 : ℝ), IntegrableOn u (Icc 0 T))
    (hvi : ∀ T ≥ (0 : ℝ), IntegrableOn v (Icc 0 T)) :
    ∀ᵐ t ∂(volume.restrict (Ici 0)), IntegrableOn (fun s ↦ u s * v (t - s)) (Icc 0 t) := by
  have hcov : (⋃ N : ℕ, Icc (0 : ℝ) N) = Ici 0 :=
    Subset.antisymm (iUnion_subset fun _ ↦ Icc_subset_Ici_self) fun x hx ↦
      mem_iUnion.mpr ⟨⌈x⌉₊, hx, Nat.le_ceil x⟩
  rw [← hcov, ae_restrict_iUnion_iff]; intro N
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self
      (ae_integrableOn_Icc_mul_sub_of_signed (hu.indicator measurableSet_Icc)
        (hv.indicator measurableSet_Icc)
        (((integrable_indicator_iff measurableSet_Icc).mpr (hui N hN)).integrableOn)
        (((integrable_indicator_iff measurableSet_Icc).mpr (hvi N hN)).integrableOn))]
    with t ht hint
  refine hint.congr_fun (fun u₀ hu₀ ↦ ?_) measurableSet_Icc
  have huN : u₀ ∈ Icc 0 (N : ℝ) := ⟨hu₀.1, hu₀.2.trans ht.2⟩
  have htuN : t - u₀ ∈ Icc 0 (N : ℝ) := ⟨sub_nonneg.mpr hu₀.2, (sub_le_self t hu₀.1).trans ht.2⟩
  simp [indicator_of_mem huN, indicator_of_mem htuN]

private lemma halfLineConvENN_assoc {F G H : ℝ → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G) (hH : Measurable H) (t : ℝ) :
    halfLineConvENN (halfLineConvENN F G) H t =
      halfLineConvENN F (halfLineConvENN G H) t := by
  by_cases ht : t < 0
  · rw [halfLineConvENN_eq_zero_of_nonpos ht.le, halfLineConvENN_eq_zero_of_nonpos ht.le]
  · let Δ : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ t}
    have hΔ : MeasurableSet Δ :=
      (measurableSet_le measurable_const measurable_fst).inter
        ((measurableSet_le measurable_fst measurable_snd).inter
          (measurableSet_le measurable_snd measurable_const))
    let Φ : ℝ → ℝ → ℝ≥0∞ := fun s v ↦
      Δ.indicator (fun p ↦ F p.1 * G (p.2 - p.1) * H (t - p.2)) (s, v)
    have hΦ : Measurable (Function.uncurry Φ) :=
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦
        F p.1 * G (p.2 - p.1) * H (t - p.2)).indicator hΔ
    have hLHS : halfLineConvENN (halfLineConvENN F G) H t = ∫⁻ v, ∫⁻ s, Φ s v := by
      rw [halfLineConvENN_apply, ← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun v ↦ ?_
      by_cases hv : v ∈ Icc 0 t
      · rw [indicator_of_mem hv, halfLineConvENN_apply,
          ← lintegral_mul_const _ (by fun_prop : Measurable fun s ↦ F s * G (v - s)),
          ← lintegral_indicator measurableSet_Icc]
        exact lintegral_congr fun s ↦ by
          by_cases hs : s ∈ Icc 0 v
          · have hp : (s, v) ∈ Δ := ⟨hs.1, hs.2, hv.2⟩
            simp [Φ, indicator_of_mem hs, indicator_of_mem hp]
          · have hp : (s, v) ∉ Δ := fun h ↦ hs ⟨h.1, h.2.1⟩
            simp [Φ, indicator_of_notMem hs, indicator_of_notMem hp]
      · rw [indicator_of_notMem hv]; symm
        refine (lintegral_eq_zero_iff (hΦ.comp (measurable_id.prodMk measurable_const))).mpr
          (Eventually.of_forall fun s ↦ ?_)
        have hp : (s, v) ∉ Δ := fun h ↦ hv ⟨h.1.trans h.2.1, h.2.2⟩
        simp [Φ, indicator_of_notMem hp]
    have hRHS : halfLineConvENN F (halfLineConvENN G H) t = ∫⁻ s, ∫⁻ v, Φ s v := by
      rw [halfLineConvENN_apply, ← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun s ↦ ?_
      by_cases hs : s ∈ Icc 0 t
      · rw [indicator_of_mem hs, halfLineConvENN_apply,
          ← lintegral_const_mul _ (by fun_prop : Measurable fun u ↦ G u * H (t - s - u)),
          ← lintegral_indicator measurableSet_Icc,
          ← lintegral_add_left_eq_self (fun v ↦ Φ s v) s]
        refine lintegral_congr fun z ↦ ?_
        by_cases hz : z ∈ Icc 0 (t - s)
        · have hp : (s, s + z) ∈ Δ := ⟨hs.1, le_add_of_nonneg_right hz.1, by linarith [hz.2]⟩
          have hsub1 : s + z - s = z := by ring
          have hsub2 : t - (s + z) = t - s - z := by ring
          simp [Φ, indicator_of_mem hz, indicator_of_mem hp, hsub1, hsub2, mul_assoc]
        · have hp : (s, s + z) ∉ Δ := fun h ↦ hz ⟨by linarith [h.2.1], by linarith [h.2.2]⟩
          simp [Φ, indicator_of_notMem hz, indicator_of_notMem hp]
      · rw [indicator_of_notMem hs]; symm
        refine (lintegral_eq_zero_iff (hΦ.comp (measurable_const.prodMk measurable_id))).mpr
          (Eventually.of_forall fun v ↦ ?_)
        have hp : (s, v) ∉ Δ := fun h ↦ hs ⟨h.1, h.2.1.trans h.2.2⟩
        simp [Φ, indicator_of_notMem hp]
    rw [hLHS, hRHS, lintegral_lintegral_swap hΦ.aemeasurable]

private lemma exists_nonneg_measurable_ae_eq_Ici {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Ici 0) volume)
    (hnn : ∀ᵐ t ∂(volume.restrict (Ioi 0)), 0 ≤ f t) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ t, 0 ≤ g t) ∧ g =ᵐ[volume.restrict (Ici 0)] f := by
  rcases exists_measurable_ae_eq_Ici hf with ⟨g₀, hg₀_m, _, hg₀_ae⟩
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

/-- Shifted $(\mathcal{PC})$ closure (Prüss Proposition 4.5): for
$(k, \ell) \in (\mathcal{PC})$ and $\eta \ge 0$, the pair $(k + \eta, r_\eta)$ also satisfies
condition $(\mathcal{PC})$. -/
theorem IsPCKernelPair.add_const_scalarResolvent {k ℓ : ℝ → ℝ} (h : IsPCKernelPair k ℓ)
    {η : ℝ} (hη : 0 ≤ η) :
    IsPCKernelPair (fun t ↦ k t + η) (scalarResolvent η ℓ) := by
  have hr_loc := locallyIntegrableOn_scalarResolvent η h.locIntegrable_right
  refine isPCKernelPair_iff.mpr
    ⟨h.locIntegrable_left.add (locallyIntegrableOn_Ici_iff.mpr fun _ _ ↦
        integrableOn_const (hs := measure_Icc_lt_top.ne)),
      fun t ht ↦ add_nonneg (h.nonneg_left ht) hη,
      fun a ha b hb hab ↦ add_le_add_left (h.antitoneOn_left ha hb hab) η,
      hr_loc, fun t ht ↦ ?_⟩
  rcases exists_nonneg_measurable_ae_eq_Ici h.locIntegrable_left
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hu ↦ h.nonneg_left hu) with
    ⟨k_p, hk_m, hk_nn, hk_ae⟩
  rcases exists_nonneg_measurable_ae_eq_Ici h.locIntegrable_right h.ae_nonneg_right with
    ⟨ℓ_p, hℓ_m, hℓ_nn, hℓ_ae⟩
  rcases exists_nonneg_measurable_ae_eq_Ici hr_loc (h.ae_nonneg_scalarResolvent hη) with
    ⟨r_p, hr_m, hr_nn, hr_ae⟩
  let F : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (k_p s)
  let G : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (ℓ_p s)
  let H : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (r_p s)
  have hF_m : Measurable F := ENNReal.measurable_ofReal.comp hk_m
  have hG_m : Measurable G := ENNReal.measurable_ofReal.comp hℓ_m
  have hH_m : Measurable H := ENNReal.measurable_ofReal.comp hr_m
  have hFG_one : ∀ u > 0, halfLineConvENN F G u = 1 := fun u hu ↦ by
    have hc : ∫ s in Icc 0 u, k_p s * ℓ_p (u - s) = 1 := by
      rw [← halfLineConv_apply, halfLineConv_congr_ae_Ici hk_ae hℓ_ae u, h.conv_eq_one hu]
    have hint : IntegrableOn (fun s ↦ k_p s * ℓ_p (u - s)) (Icc 0 u) :=
      not_not.mp fun hni ↦ zero_ne_one ((integral_undef hni).symm.trans hc)
    rw [halfLineConvENN_apply,
      setLIntegral_congr_fun measurableSet_Icc
        (g := fun s ↦ ENNReal.ofReal (k_p s * ℓ_p (u - s)))
        fun s _ ↦ (ENNReal.ofReal_mul (hk_nn s)).symm,
      ← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun s ↦ mul_nonneg (hk_nn s) (hℓ_nn (u - s))),
      hc, ENNReal.ofReal_one]
  have hGH_eq : ∀ᵐ u ∂(volume.restrict (Ici 0)),
      G u = H u + ENNReal.ofReal η * halfLineConvENN G H u := by
    have hℓr_i : ∀ T ≥ (0 : ℝ), IntegrableOn ℓ_p (Icc 0 T) := fun T hT ↦
      (locallyIntegrableOn_Ici_iff.mp h.locIntegrable_right T hT).congr_fun_ae
        (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hℓ_ae.symm)
    have hri : ∀ T ≥ (0 : ℝ), IntegrableOn r_p (Icc 0 T) := fun T hT ↦
      (locallyIntegrableOn_Ici_iff.mp hr_loc T hT).congr_fun_ae
        (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hr_ae.symm)
    filter_upwards [hℓ_ae, hr_ae, ae_scalarResolvent_add_conv_comm_eq η h.locIntegrable_right,
      ae_integrableOn_Icc_mul_sub_of_measurable_loc hℓ_m hr_m hℓr_i hri] with u hℓu hru hres hi
    have hconv_enn : halfLineConvENN G H u = ENNReal.ofReal (halfLineConv ℓ_p r_p u) := by
      rw [halfLineConvENN_apply, halfLineConv_apply,
        ofReal_integral_eq_lintegral_ofReal hi
          (Eventually.of_forall fun s ↦ mul_nonneg (hℓ_nn s) (hr_nn (u - s)))]
      exact setLIntegral_congr_fun measurableSet_Icc fun s _ ↦ (ENNReal.ofReal_mul (hℓ_nn s)).symm
    have hnn_conv : 0 ≤ halfLineConv ℓ_p r_p u :=
      halfLineConv_nonneg (fun s _ ↦ hℓ_nn s) (fun s _ ↦ hr_nn s) u
    dsimp only [G, H]
    rw [hconv_enn, ← ENNReal.ofReal_mul hη,
      ← ENNReal.ofReal_add (hr_nn u) (mul_nonneg hη hnn_conv),
      hℓu, hru, halfLineConv_congr_ae_Ici hℓ_ae hr_ae u, hres]
  have h1r_nn : 0 ≤ halfLineConv 1 (scalarResolvent η ℓ) t := by
    rw [← halfLineConv_congr_ae_Ici (Eventually.of_forall fun _ ↦ rfl) hr_ae t]
    exact halfLineConv_nonneg (fun _ _ ↦ zero_le_one) (fun s _ ↦ hr_nn s) t
  have hFGH : halfLineConvENN F (halfLineConvENN G H) t =
      ENNReal.ofReal (halfLineConv 1 (scalarResolvent η ℓ) t) := by
    rw [← halfLineConvENN_assoc hF_m hG_m hH_m t, halfLineConvENN_apply,
      ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      setLIntegral_congr_fun measurableSet_Ioc (g := fun s ↦ H (t - s)) fun s hs ↦ by
        rw [hFG_one s hs.1, one_mul],
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have hri_t : IntegrableOn (fun s ↦ r_p (t - s)) (Icc 0 t) := by
      rw [← intervalIntegrable_iff_integrableOn_Icc_of_le ht.le]
      have hsub := ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.le).mpr
        ((locallyIntegrableOn_Ici_iff.mp hr_loc t ht.le).congr_fun_ae
          (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hr_ae.symm))).comp_sub_left t
      simpa only [sub_self, sub_zero] using hsub.symm
    rw [← ofReal_integral_eq_lintegral_ofReal hri_t (Eventually.of_forall fun s ↦ hr_nn (t - s)),
      ← halfLineConv_congr_ae_Ici (Eventually.of_forall fun _ ↦ rfl) hr_ae t, halfLineConv_apply]
    simp only [Pi.one_apply, one_mul]
  have hsplit_enn : 1 = halfLineConvENN F H t +
      ENNReal.ofReal (η * halfLineConv 1 (scalarResolvent η ℓ) t) := by
    have hG_comm : halfLineConvENN F G t = halfLineConvENN G F t := halfLineConvENN_comm F G t
    have hcongr : halfLineConvENN G F t =
        ∫⁻ u in Icc 0 t, (H u + ENNReal.ofReal η * halfLineConvENN G H u) * F (t - u) := by
      rw [halfLineConvENN_apply]
      exact lintegral_congr_ae <|
        (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hGH_eq).mono fun u hu ↦ by
          dsimp only; rw [hu]
    rw [← hFG_one t ht, hG_comm, hcongr]
    simp_rw [add_mul]
    have hF_shift : Measurable fun u ↦ F (t - u) := hF_m.comp (measurable_const.sub measurable_id)
    have hHF_m : Measurable fun u ↦ H u * F (t - u) := hH_m.mul hF_shift
    have hGHF_m : Measurable fun u ↦ halfLineConvENN G H u * F (t - u) :=
      (measurable_halfLineConvENN hG_m hH_m).mul hF_shift
    rw [lintegral_add_left hHF_m,
      ← halfLineConvENN_apply H F t, halfLineConvENN_comm H F t,
      setLIntegral_congr_fun measurableSet_Icc
        (g := fun u ↦ ENNReal.ofReal η * (halfLineConvENN G H u * F (t - u)))
        fun u _ ↦ mul_assoc _ _ _,
      lintegral_const_mul _ hGHF_m,
      ← halfLineConvENN_apply (halfLineConvENN G H) F t,
      halfLineConvENN_comm (halfLineConvENN G H) F t, hFGH, ENNReal.ofReal_mul hη]
  have hFH_lt : halfLineConvENN F H t < ⊤ := by
    have hle : halfLineConvENN F H t ≤ 1 := hsplit_enn.symm ▸ le_self_add
    exact hle.trans_lt ENNReal.one_lt_top
  have hkr_int : IntegrableOn (fun s ↦ k_p s * r_p (t - s)) (Icc 0 t) := by
    refine ⟨(hk_m.mul (hr_m.comp (measurable_const.sub measurable_id))).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm,
      setLIntegral_congr_fun measurableSet_Icc (g := fun s ↦ F s * H (t - s)) fun s _ ↦ by
        rw [Real.eNorm_eq_ofReal (mul_nonneg (hk_nn s) (hr_nn (t - s))),
          ENNReal.ofReal_mul (hk_nn s)]]
    simpa [halfLineConvENN_apply] using hFH_lt
  have hFH_eq :
      halfLineConvENN F H t = ENNReal.ofReal (halfLineConv k (scalarResolvent η ℓ) t) := by
    rw [← halfLineConv_congr_ae_Ici hk_ae hr_ae t, halfLineConv_apply,
      ofReal_integral_eq_lintegral_ofReal hkr_int
        (Eventually.of_forall fun s ↦ mul_nonneg (hk_nn s) (hr_nn (t - s))),
      halfLineConvENN_apply]
    exact setLIntegral_congr_fun measurableSet_Icc fun s _ ↦ (ENNReal.ofReal_mul (hk_nn s)).symm
  have hkr_nn : 0 ≤ halfLineConv k (scalarResolvent η ℓ) t := by
    rw [← halfLineConv_congr_ae_Ici hk_ae hr_ae t]
    exact halfLineConv_nonneg (fun s _ ↦ hk_nn s) (fun s _ ↦ hr_nn s) t
  rw [hFH_eq, ← ENNReal.ofReal_add hkr_nn (mul_nonneg hη h1r_nn)] at hsplit_enn
  have hreal_sum : halfLineConv k (scalarResolvent η ℓ) t +
      η * halfLineConv 1 (scalarResolvent η ℓ) t = 1 := by
    have hto := congr_arg ENNReal.toReal hsplit_enn
    rwa [ENNReal.toReal_one, ENNReal.toReal_ofReal (add_nonneg hkr_nn (mul_nonneg hη h1r_nn)),
      eq_comm] at hto
  have hkr_orig : IntegrableOn (fun s ↦ k s * scalarResolvent η ℓ (t - s)) (Icc 0 t) :=
    hkr_int.congr_fun_ae <|
      ((ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hk_ae).mp <|
        (ae_sub_left_of_ae_Ici hr_ae (t := t)).mono fun s (hrs : r_p (t - s) = _) hks ↦ by
          dsimp only; rw [hks, hrs])
  have h1r_orig : IntegrableOn (fun s ↦ η * scalarResolvent η ℓ (t - s)) (Icc 0 t) := by
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le ht.le]
    have hsub := ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.le).mpr
      (locallyIntegrableOn_Ici_iff.mp hr_loc t ht.le)).comp_sub_left t
    exact ((by simpa only [sub_self, sub_zero] using hsub.symm :
      IntervalIntegrable (fun s ↦ scalarResolvent η ℓ (t - s)) volume 0 t)).const_mul η
  have hadd_fn : (fun s ↦ k s + η) = k + fun s ↦ η * (1 : ℝ → ℝ) s :=
    funext fun s ↦ by simp
  rw [hadd_fn, halfLineConv_add_left hkr_orig (by simpa using h1r_orig), halfLineConv_const_mul,
    hreal_sum]

/-- Almost-everywhere upper bound $r_\eta \le \ell$ on $[0, \infty)$ for any $(k, \ell) \in
(\mathcal{PC})$ and $\eta \ge 0$. -/
theorem IsPCKernelPair.scalarResolvent_ae_le_right {k ℓ : ℝ → ℝ} (h : IsPCKernelPair k ℓ)
    {η : ℝ} (hη : 0 ≤ η) :
    scalarResolvent η ℓ ≤ᵐ[volume.restrict (Ici 0)] ℓ := by
  rcases exists_nonneg_measurable_ae_eq_Ici h.locIntegrable_right h.ae_nonneg_right with
    ⟨ℓ_p, _, hℓ_nn, hℓ_ae⟩
  rcases exists_nonneg_measurable_ae_eq_Ici
    (locallyIntegrableOn_scalarResolvent η h.locIntegrable_right)
    (h.ae_nonneg_scalarResolvent hη) with ⟨r_p, _, hr_nn, hr_ae⟩
  filter_upwards [ae_scalarResolvent_add_conv_comm_eq η h.locIntegrable_right] with t ht
  have hnn : 0 ≤ halfLineConv ℓ (scalarResolvent η ℓ) t := by
    rw [← halfLineConv_congr_ae_Ici hℓ_ae hr_ae t]
    exact halfLineConv_nonneg (fun s _ ↦ hℓ_nn s) (fun s _ ↦ hr_nn s) t
  linarith [mul_nonneg hη hnn]

/-! ### Laplace Transforms of $(\mathcal{PC})$ Kernels and Resolvents -/

/-- Exponential integrability of $k$ on $(0, \infty)$ for all $s > 0$ when
$(k, \ell) \in (\mathcal{PC})$. -/
theorem IsPCKernelPair.integrableOn_exp_mul_left {k ℓ : ℝ → ℝ} (h : IsPCKernelPair k ℓ)
    {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * k t) (Ioi 0) volume := by
  have hk_Ioc : IntegrableOn (fun t ↦ Real.exp (-s * t) * k t) (Ioc 0 1) volume := by
    have hk_int : IntegrableOn k (Ioc 0 1) volume :=
      (locallyIntegrableOn_Ici_iff.mp h.locIntegrable_left 1 zero_le_one).mono_set
        Ioc_subset_Icc_self
    refine hk_int.norm.mono'
      ((by fun_prop : Continuous fun t ↦ Real.exp (-s * t)).aestronglyMeasurable.mul
        hk_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) ht.1.le))
  have hk_Ioi : IntegrableOn (fun t ↦ Real.exp (-s * t) * k t) (Ioi 1) volume := by
    have h_exp : IntegrableOn (fun t ↦ k 1 * Real.exp (-s * t)) (Ioi 1) volume :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 1).const_mul (k 1)
    have hk_aesm : AEStronglyMeasurable k (volume.restrict (Ioi 1)) :=
      (h.locIntegrable_left.mono_set
        ((Ioi_subset_Ioi zero_le_one).trans Ioi_subset_Ici_self)).aestronglyMeasurable
    refine h_exp.mono'
      ((by fun_prop : Continuous fun t ↦ Real.exp (-s * t)).aestronglyMeasurable.mul hk_aesm) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have hk_nn := h.nonneg_left (zero_lt_one.trans ht)
    have hk_le : k t ≤ k 1 := h.antitoneOn_left zero_lt_one (zero_lt_one.trans ht) ht.le
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.norm_of_nonneg hk_nn]
    exact (mul_le_mul_of_nonneg_left hk_le (Real.exp_pos _).le).trans_eq (mul_comm _ _)
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hk_Ioc.union hk_Ioi

/-- Exponential integrability of $\ell$ on $(0, \infty)$ for all $s > 0$ when
$(k, \ell) \in (\mathcal{PC})$. -/
theorem IsPCKernelPair.integrableOn_exp_mul_right {k ℓ : ℝ → ℝ} (h : IsPCKernelPair k ℓ)
    {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * ℓ t) (Ioi 0) volume := by
  rcases h.exists_pos_left with ⟨τ, hτ_pos, hkτ⟩
  rcases exists_nonneg_measurable_ae_eq_Ici h.locIntegrable_right h.ae_nonneg_right with
    ⟨ℓ_p, hℓ_m, hℓ_nn, hℓ_ae⟩
  rcases exists_nonneg_measurable_ae_eq_Ici h.locIntegrable_left
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hu ↦ h.nonneg_left hu) with
    ⟨k_p, hk_m, hk_nn, hk_ae⟩
  have htile : ∀ n : ℕ, ∫⁻ t in Ioc ((n : ℝ) * τ) (((n : ℝ) + 1) * τ),
      ENNReal.ofReal (ℓ_p t) ≤ ENNReal.ofReal ((k τ)⁻¹) := fun n ↦ by
    have ht_pos : 0 < ((n : ℝ) + 1) * τ := by positivity
    have hc : ∫ u in Icc 0 (((n : ℝ) + 1) * τ), ℓ_p u * k_p (((n : ℝ) + 1) * τ - u) = 1 := by
      rw [← halfLineConv_apply, halfLineConv_comm,
        halfLineConv_congr_ae_Ici hk_ae hℓ_ae, h.conv_eq_one ht_pos]
    have hint : IntegrableOn (fun u ↦ ℓ_p u * k_p (((n : ℝ) + 1) * τ - u))
        (Icc 0 (((n : ℝ) + 1) * τ)) :=
      not_not.mp fun hni ↦ zero_ne_one ((integral_undef hni).symm.trans hc)
    have hsub : Ioo ((n : ℝ) * τ) (((n : ℝ) + 1) * τ) ⊆ Icc 0 (((n : ℝ) + 1) * τ) :=
      fun u hu ↦ ⟨le_trans (by positivity) hu.1.le, hu.2.le⟩
    have hk_ae_sub : ∀ᵐ u ∂(volume.restrict (Ioo ((n : ℝ) * τ) (((n : ℝ) + 1) * τ))),
        k τ ≤ k_p (((n : ℝ) + 1) * τ - u) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae_restrict_of_subset hsub
          (ae_sub_left_of_ae_Ici hk_ae (t := ((n : ℝ) + 1) * τ))]
        with u hu (hkeq : k_p _ = k _)
      rw [hkeq]
      exact h.antitoneOn_left (sub_pos.mpr hu.2) hτ_pos (by linarith [hu.1])
    have hle_enn : ENNReal.ofReal (k τ) *
        ∫⁻ u in Ioc ((n : ℝ) * τ) (((n : ℝ) + 1) * τ), ENNReal.ofReal (ℓ_p u) ≤ 1 := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← lintegral_const_mul _ (by fun_prop)]
      have h1 : ∫⁻ u in Ioo ((n : ℝ) * τ) (((n : ℝ) + 1) * τ),
          ENNReal.ofReal (k τ) * ENNReal.ofReal (ℓ_p u) ≤
          ∫⁻ u in Icc 0 (((n : ℝ) + 1) * τ),
            ENNReal.ofReal (ℓ_p u * k_p (((n : ℝ) + 1) * τ - u)) := by
        refine (lintegral_mono_ae (hk_ae_sub.mono fun u hu ↦ ?_)).trans
          (lintegral_mono_set hsub)
        rw [mul_comm (ENNReal.ofReal (k τ)), ← ENNReal.ofReal_mul (hℓ_nn u)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hu (hℓ_nn u))
      have h2 : ∫⁻ u in Icc 0 (((n : ℝ) + 1) * τ),
          ENNReal.ofReal (ℓ_p u * k_p (((n : ℝ) + 1) * τ - u)) = 1 := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun u ↦ mul_nonneg (hℓ_nn u) (hk_nn _)), hc, ENNReal.ofReal_one]
      exact h1.trans_eq h2
    have hpos_enn : ENNReal.ofReal (k τ) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hkτ
    rw [ENNReal.ofReal_inv_of_pos hkτ, ← one_div,
      ENNReal.le_div_iff_mul_le (Or.inl hpos_enn) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hle_enn
  have hcov : (⋃ n : ℕ, Ioc ((n : ℝ) * τ) (((n : ℝ) + 1) * τ)) = Ioi (0 : ℝ) := by
    refine Subset.antisymm (iUnion_subset fun n x hx ↦ lt_of_le_of_lt (by positivity) hx.1)
      fun x (hx : 0 < x) ↦ mem_iUnion.mpr ?_
    let m : ℕ := ⌈x / τ⌉₊ - 1
    have hpos_ceil : 1 ≤ ⌈x / τ⌉₊ := Nat.one_le_iff_ne_zero.mpr
      (Nat.ceil_pos.mpr (div_pos hx hτ_pos)).ne'
    have hm : (m : ℝ) + 1 = (⌈x / τ⌉₊ : ℝ) := by exact_mod_cast Nat.sub_add_cancel hpos_ceil
    refine ⟨m, ?_, ?_⟩
    · have hlt : (m : ℝ) < x / τ := by
        by_cases hm0 : m = 0
        · rw [hm0, Nat.cast_zero]; exact div_pos hx hτ_pos
        · linarith [Nat.ceil_lt_add_one (div_pos hx hτ_pos).le]
      exact (lt_div_iff₀ hτ_pos).mp hlt
    · rw [hm]; exact (div_le_iff₀ hτ_pos).mp (Nat.le_ceil _)
  have hp_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * ℓ_p t) (Ioi 0) := by
    refine ⟨((Continuous.measurable (by fun_prop)).mul hℓ_m).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, ← hcov]
    refine (lintegral_iUnion_le _ _).trans_lt ?_
    have hr_lt : ENNReal.ofReal (Real.exp (-s * τ)) < 1 :=
      ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
    have hterm_le : ∀ n : ℕ, ∫⁻ t in Ioc ((n : ℝ) * τ) (((n : ℝ) + 1) * τ),
        ‖Real.exp (-s * t) * ℓ_p t‖ₑ ≤
        ENNReal.ofReal ((k τ)⁻¹) * (ENNReal.ofReal (Real.exp (-s * τ))) ^ n := fun n ↦ by
      have h1 : ∫⁻ t in Ioc ((n : ℝ) * τ) (((n : ℝ) + 1) * τ), ‖Real.exp (-s * t) * ℓ_p t‖ₑ ≤
          ∫⁻ t in Ioc ((n : ℝ) * τ) (((n : ℝ) + 1) * τ),
            (ENNReal.ofReal (Real.exp (-s * τ))) ^ n * ENNReal.ofReal (ℓ_p t) := by
        refine setLIntegral_mono (by fun_prop) fun t ht ↦ ?_
        rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.exp_pos _).le (hℓ_nn t)),
          ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
          ← Real.exp_nat_mul]
        exact mul_le_mul_of_nonneg_right
          (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [ht.1]))) zero_le
      have hof_m : Measurable fun t ↦ ENNReal.ofReal (ℓ_p t) :=
        ENNReal.measurable_ofReal.comp hℓ_m
      rw [lintegral_const_mul _ hof_m,
        mul_comm ((ENNReal.ofReal (Real.exp (-s * τ))) ^ n)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (htile n) zero_le)
    refine (tsum_le_tsum hterm_le).trans_lt ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hr_lt))
  exact hp_int.congr_fun_ae <|
    (ae_restrict_of_ae_restrict_of_subset Ioi_subset_Ici_self hℓ_ae).mono fun t ht ↦ by
      dsimp only; rw [ht]

/-- Laplace-domain Sonine identity $s\,\widehat{k}(s)\,\widehat{\ell}(s) = 1$ for
$(k, \ell) \in (\mathcal{PC})$ and $s > 0$. -/
theorem IsPCKernelPair.realLaplaceTransform_left_mul_right {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) {s : ℝ} (hs : 0 < s) :
    s * LaplaceTransform.realLaplaceTransform k s *
      LaplaceTransform.realLaplaceTransform ℓ s = 1 := by
  rcases exists_nonneg_measurable_ae_eq_Ici h.locIntegrable_left
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hu ↦ h.nonneg_left hu) with
    ⟨k_p, hk_m, hk_nn, hk_ae⟩
  rcases exists_nonneg_measurable_ae_eq_Ici h.locIntegrable_right h.ae_nonneg_right with
    ⟨ℓ_p, hℓ_m, hℓ_nn, hℓ_ae⟩
  let f : ℝ → ℝ := fun t ↦ Real.exp (-s * t) * k_p t
  let g : ℝ → ℝ := fun t ↦ Real.exp (-s * t) * ℓ_p t
  have hf_m : Measurable f := (by fun_prop : Measurable fun t ↦ Real.exp (-s * t)).mul hk_m
  have hg_m : Measurable g := (by fun_prop : Measurable fun t ↦ Real.exp (-s * t)).mul hℓ_m
  have hf_i : IntegrableOn f (Ici 0) := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    exact (h.integrableOn_exp_mul_left hs).congr_fun_ae <|
      (ae_restrict_of_ae_restrict_of_subset Ioi_subset_Ici_self hk_ae.symm).mono fun t ht ↦ by
        dsimp only [f]; rw [ht]
  have hg_i : IntegrableOn g (Ici 0) := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    exact (h.integrableOn_exp_mul_right hs).congr_fun_ae <|
      (ae_restrict_of_ae_restrict_of_subset Ioi_subset_Ici_self hℓ_ae.symm).mono fun t ht ↦ by
        dsimp only [g]; rw [ht]
  have hf_eq : ∫ t in Ici 0, f t = LaplaceTransform.realLaplaceTransform k s := by
    rw [LaplaceTransform.realLaplaceTransform_def, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    exact integral_congr_ae <|
      (ae_restrict_of_ae_restrict_of_subset Ioi_subset_Ici_self hk_ae).mono fun t ht ↦ by
        dsimp only [f]; rw [ht]
  have hg_eq : ∫ t in Ici 0, g t = LaplaceTransform.realLaplaceTransform ℓ s := by
    rw [LaplaceTransform.realLaplaceTransform_def, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    exact integral_congr_ae <|
      (ae_restrict_of_ae_restrict_of_subset Ioi_subset_Ici_self hℓ_ae).mono fun t ht ↦ by
        dsimp only [g]; rw [ht]
  have hmul := setIntegral_Ici_halfLineConv hf_m hg_m
    (fun t _ ↦ mul_nonneg (Real.exp_pos _).le (hk_nn t))
    (fun t _ ↦ mul_nonneg (Real.exp_pos _).le (hℓ_nn t)) hf_i hg_i
  have hconv_exp : ∫ t in Ici 0, halfLineConv f g t = s⁻¹ := by
    rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    have hcongr : ∫ t in Ioi 0, halfLineConv f g t = ∫ t in Ioi 0, Real.exp (-s * t) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      dsimp only [f, g]
      rw [← exp_mul_halfLineConv k_p ℓ_p s t, halfLineConv_congr_ae_Ici hk_ae hℓ_ae t,
        h.conv_eq_one ht, mul_one]
    rw [hcongr, integral_exp_mul_Ioi (neg_lt_zero.mpr hs) 0]
    simp [div_eq_mul_inv]
  rw [hf_eq, hg_eq, hconv_exp] at hmul
  rw [mul_assoc, ← hmul, mul_inv_cancel₀ hs.ne']

/-- Strict positivity $\widehat{k}(s) > 0$ for all $s > 0$ when $(k, \ell) \in (\mathcal{PC})$. -/
theorem IsPCKernelPair.realLaplaceTransform_left_pos {k ℓ : ℝ → ℝ} (h : IsPCKernelPair k ℓ)
    {s : ℝ} (hs : 0 < s) :
    0 < LaplaceTransform.realLaplaceTransform k s := by
  have hnn : 0 ≤ LaplaceTransform.realLaplaceTransform k s := by
    rw [LaplaceTransform.realLaplaceTransform_def]
    exact setIntegral_nonneg measurableSet_Ioi fun t ht ↦
      mul_nonneg (Real.exp_pos _).le (h.nonneg_left ht)
  have hne : LaplaceTransform.realLaplaceTransform k s ≠ 0 := fun h0 ↦ by
    have h1 := h.realLaplaceTransform_left_mul_right hs
    rw [h0, mul_zero, zero_mul] at h1
    exact zero_ne_one h1
  exact lt_of_le_of_ne hnn hne.symm

/-- Strict positivity $\widehat{\ell}(s) > 0$ for all $s > 0$ when $(k, \ell) \in (\mathcal{PC})$.
-/
theorem IsPCKernelPair.realLaplaceTransform_right_pos {k ℓ : ℝ → ℝ} (h : IsPCKernelPair k ℓ)
    {s : ℝ} (hs : 0 < s) :
    0 < LaplaceTransform.realLaplaceTransform ℓ s := by
  rw [LaplaceTransform.realLaplaceTransform_def]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun t ↦ Real.exp (-s * t) * ℓ t :=
    h.ae_nonneg_right.mono fun t ht ↦ mul_nonneg (Real.exp_pos _).le ht
  have hint := h.integrableOn_exp_mul_right hs
  rcases eq_or_lt_of_le (integral_nonneg_of_ae hnn) with h0 | hpos
  · exfalso
    have hae0 := (setIntegral_eq_zero_iff_of_nonneg_ae hnn hint).mp h0.symm
    have hℓ0 : ℓ =ᵐ[volume.restrict (Ici 0)] (0 : ℝ → ℝ) := by
      rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
      exact hae0.mono fun t ht ↦ (mul_eq_zero.mp ht).resolve_left (Real.exp_ne_zero _)
    have hc1 := h.conv_eq_one zero_lt_one
    rw [halfLineConv_congr_ae_Ici (Eventually.of_forall fun _ ↦ rfl) hℓ0 1,
      halfLineConv_zero_right] at hc1
    exact zero_ne_one hc1
  · exact hpos

/-- Vanishing at infinity $\lim_{s \to \infty} \widehat{\ell}(s) = 0$ for any
$(k, \ell) \in (\mathcal{PC})$. -/
theorem IsPCKernelPair.tendsto_realLaplaceTransform_right_atTop {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) :
    Tendsto (LaplaceTransform.realLaplaceTransform ℓ) atTop (𝓝 0) := by
  have heq : LaplaceTransform.realLaplaceTransform ℓ =
      fun s ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * ℓ t :=
    funext (LaplaceTransform.realLaplaceTransform_def ℓ)
  rw [heq]
  have hlim : Tendsto (fun s ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * ℓ t) atTop
      (𝓝 (∫ _ in Ioi (0 : ℝ), (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun s t ↦ Real.exp (-s * t) * ℓ t) (l := (atTop : Filter ℝ))
      (fun t ↦ ‖Real.exp (-1 * t) * ℓ t‖) ?_ ?_
      (h.integrableOn_exp_mul_right zero_lt_one).norm ?_
    · filter_upwards [Ici_mem_atTop (1 : ℝ)] with s (hs : 1 ≤ s)
      exact (h.integrableOn_exp_mul_right
        (lt_of_lt_of_le zero_lt_one hs)).aestronglyMeasurable
    · filter_upwards [Ici_mem_atTop (1 : ℝ)] with s (hs : 1 ≤ s)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (norm_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hexp : Tendsto (fun s : ℝ ↦ -s * t) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const ht)).congr fun s ↦ by
          dsimp only [Function.comp_apply, id_eq]; ring
      simpa only [Function.comp_apply, zero_mul] using
        (Real.tendsto_exp_atBot.comp hexp).mul_const (ℓ t)
  simpa only [integral_zero] using hlim

/-- Exponential integrability of `scalarResolvent η ℓ` on $(0, \infty)$ for $\eta \ge 0$ and
$s > 0$ when $(k, \ell) \in (\mathcal{PC})$. -/
theorem IsPCKernelPair.integrableOn_exp_mul_scalarResolvent {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) {η s : ℝ} (hη : 0 ≤ η) (hs : 0 < s) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * scalarResolvent η ℓ t) (Ioi 0) volume :=
  (h.add_const_scalarResolvent hη).integrableOn_exp_mul_right hs

/-- Exact Laplace transform
$\widehat{r_\eta}(s) = \widehat{\ell}(s) / (1 + \eta \widehat{\ell}(s))$ for
$(k, \ell) \in (\mathcal{PC})$, $\eta \ge 0$, and $s > 0$. -/
theorem IsPCKernelPair.realLaplaceTransform_scalarResolvent {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) {η s : ℝ} (hη : 0 ≤ η) (hs : 0 < s) :
    LaplaceTransform.realLaplaceTransform (scalarResolvent η ℓ) s =
      LaplaceTransform.realLaplaceTransform ℓ s /
        (1 + η * LaplaceTransform.realLaplaceTransform ℓ s) := by
  rcases exists_nonneg_measurable_ae_eq_Ici h.locIntegrable_right h.ae_nonneg_right with
    ⟨ℓ_p, hℓ_m, hℓ_nn, hℓ_ae⟩
  rcases exists_nonneg_measurable_ae_eq_Ici
    (locallyIntegrableOn_scalarResolvent η h.locIntegrable_right)
    (h.ae_nonneg_scalarResolvent hη) with ⟨r_p, hr_m, hr_nn, hr_ae⟩
  let f : ℝ → ℝ := fun t ↦ Real.exp (-s * t) * r_p t
  let g : ℝ → ℝ := fun t ↦ Real.exp (-s * t) * ℓ_p t
  have hf_m : Measurable f := (by fun_prop : Measurable fun t ↦ Real.exp (-s * t)).mul hr_m
  have hg_m : Measurable g := (by fun_prop : Measurable fun t ↦ Real.exp (-s * t)).mul hℓ_m
  have hf_i : IntegrableOn f (Ici 0) := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    exact (h.integrableOn_exp_mul_scalarResolvent hη hs).congr_fun_ae <|
      (ae_restrict_of_ae_restrict_of_subset Ioi_subset_Ici_self hr_ae.symm).mono fun t ht ↦ by
        dsimp only [f]; rw [ht]
  have hg_i : IntegrableOn g (Ici 0) := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    exact (h.integrableOn_exp_mul_right hs).congr_fun_ae <|
      (ae_restrict_of_ae_restrict_of_subset Ioi_subset_Ici_self hℓ_ae.symm).mono fun t ht ↦ by
        dsimp only [g]; rw [ht]
  have hf_eq :
      ∫ t in Ici 0, f t = LaplaceTransform.realLaplaceTransform (scalarResolvent η ℓ) s := by
    rw [LaplaceTransform.realLaplaceTransform_def, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    exact integral_congr_ae <|
      (ae_restrict_of_ae_restrict_of_subset Ioi_subset_Ici_self hr_ae).mono fun t ht ↦ by
        dsimp only [f]; rw [ht]
  have hg_eq : ∫ t in Ici 0, g t = LaplaceTransform.realLaplaceTransform ℓ s := by
    rw [LaplaceTransform.realLaplaceTransform_def, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    exact integral_congr_ae <|
      (ae_restrict_of_ae_restrict_of_subset Ioi_subset_Ici_self hℓ_ae).mono fun t ht ↦ by
        dsimp only [g]; rw [ht]
  have hconv_i := integrableOn_halfLineConv_Ici hf_m hg_m
    (fun t _ ↦ mul_nonneg (Real.exp_pos _).le (hr_nn t))
    (fun t _ ↦ mul_nonneg (Real.exp_pos _).le (hℓ_nn t)) hf_i hg_i
  have hmul := setIntegral_Ici_halfLineConv hf_m hg_m
    (fun t _ ↦ mul_nonneg (Real.exp_pos _).le (hr_nn t))
    (fun t _ ↦ mul_nonneg (Real.exp_pos _).le (hℓ_nn t)) hf_i hg_i
  have hae_eq : g =ᵐ[volume.restrict (Ici 0)] fun t ↦ f t + η * halfLineConv f g t := by
    filter_upwards [hℓ_ae, hr_ae, ae_scalarResolvent_add_conv_eq η h.locIntegrable_right]
      with t hℓt hrt hres
    dsimp only [f, g]
    have h1 :
        halfLineConv f g t = Real.exp (-s * t) * halfLineConv (scalarResolvent η ℓ) ℓ t := by
      rw [← exp_mul_halfLineConv r_p ℓ_p s t, halfLineConv_congr_ae_Ici hr_ae hℓ_ae t]
    rw [hℓt, hrt, h1, ← hres]; ring
  have hint_sum : ∫ t in Ici 0, g t =
      (∫ t in Ici 0, f t) + η * ((∫ t in Ici 0, f t) * ∫ t in Ici 0, g t) := by
    calc ∫ t in Ici 0, g t
      _ = ∫ t in Ici 0, (f t + η * halfLineConv f g t) := integral_congr_ae hae_eq
      _ = (∫ t in Ici 0, f t) + η * ∫ t in Ici 0, halfLineConv f g t := by
          rw [integral_add hf_i (hconv_i.const_mul η), integral_const_mul]
      _ = (∫ t in Ici 0, f t) + η * ((∫ t in Ici 0, f t) * ∫ t in Ici 0, g t) := by rw [hmul]
  rw [hf_eq, hg_eq] at hint_sum
  have hden : 0 < 1 + η * LaplaceTransform.realLaplaceTransform ℓ s :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg hη (h.realLaplaceTransform_right_pos hs).le)
  exact eq_div_of_mul_eq hden.ne' (by linarith)

/-- Exponential integrability of `halfLineConv 1 (scalarResolvent η ℓ)` on $(0, \infty)$ for
$\eta \ge 0$ and $s > 0$ when $(k, \ell) \in (\mathcal{PC})$. -/
theorem IsPCKernelPair.integrableOn_exp_mul_conv_one_scalarResolvent {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) {η s : ℝ} (hη : 0 ≤ η) (hs : 0 < s) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * halfLineConv 1 (scalarResolvent η ℓ) t)
      (Ioi 0) volume := by
  rcases exists_nonneg_measurable_ae_eq_Ici
    (locallyIntegrableOn_scalarResolvent η h.locIntegrable_right)
    (h.ae_nonneg_scalarResolvent hη) with ⟨r_p, hr_m, hr_nn, hr_ae⟩
  let u : ℝ → ℝ := fun t ↦ Real.exp (-s * t)
  let v : ℝ → ℝ := fun t ↦ Real.exp (-s * t) * r_p t
  have hu_m : Measurable u := by fun_prop
  have hv_m : Measurable v := hu_m.mul hr_m
  have hu_i : IntegrableOn u (Ici 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).congr_set_ae Ioi_ae_eq_Ici.symm
  have hv_i : IntegrableOn v (Ici 0) := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    exact (h.integrableOn_exp_mul_scalarResolvent hη hs).congr_fun_ae <|
      (ae_restrict_of_ae_restrict_of_subset Ioi_subset_Ici_self hr_ae.symm).mono fun t ht ↦ by
        dsimp only [v]; rw [ht]
  have hconv_i : IntegrableOn (halfLineConv u v) (Ici 0) :=
    integrableOn_halfLineConv_Ici hu_m hv_m (fun t _ ↦ (Real.exp_pos _).le)
      (fun t _ ↦ mul_nonneg (Real.exp_pos _).le (hr_nn t)) hu_i hv_i
  refine (hconv_i.mono_set Ioi_subset_Ici_self).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  have h1_eq : u = fun y ↦ Real.exp (-s * y) * (1 : ℝ → ℝ) y :=
    funext fun _ ↦ (mul_one _).symm
  rw [h1_eq]
  dsimp only [v]
  rw [← exp_mul_halfLineConv 1 r_p s t,
    halfLineConv_congr_ae_Ici (Eventually.of_forall fun _ ↦ rfl) hr_ae t]

/-- Exact Laplace transform $\widehat{1 * r_\eta}(s) = \widehat{\ell}(s) /
(s\,(1 + \eta\,\widehat{\ell}(s)))$ for $(k, \ell) \in (\mathcal{PC})$, $\eta \ge 0$, and
$s > 0$. -/
theorem IsPCKernelPair.realLaplaceTransform_conv_one_scalarResolvent {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) {η s : ℝ} (hη : 0 ≤ η) (hs : 0 < s) :
    LaplaceTransform.realLaplaceTransform (halfLineConv 1 (scalarResolvent η ℓ)) s =
      LaplaceTransform.realLaplaceTransform ℓ s /
        (s * (1 + η * LaplaceTransform.realLaplaceTransform ℓ s)) := by
  rcases exists_nonneg_measurable_ae_eq_Ici
    (locallyIntegrableOn_scalarResolvent η h.locIntegrable_right)
    (h.ae_nonneg_scalarResolvent hη) with ⟨r_p, hr_m, hr_nn, hr_ae⟩
  let u : ℝ → ℝ := fun t ↦ Real.exp (-s * t)
  let v : ℝ → ℝ := fun t ↦ Real.exp (-s * t) * r_p t
  have hu_m : Measurable u := by fun_prop
  have hv_m : Measurable v := hu_m.mul hr_m
  have hu_i : IntegrableOn u (Ici 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).congr_set_ae Ioi_ae_eq_Ici.symm
  have hv_i : IntegrableOn v (Ici 0) := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    exact (h.integrableOn_exp_mul_scalarResolvent hη hs).congr_fun_ae <|
      (ae_restrict_of_ae_restrict_of_subset Ioi_subset_Ici_self hr_ae.symm).mono fun t ht ↦ by
        dsimp only [v]; rw [ht]
  have hu_eq : ∫ t in Ici 0, u t = s⁻¹ := by
    rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici, integral_exp_mul_Ioi (neg_lt_zero.mpr hs) 0]
    simp [div_eq_mul_inv]
  have hv_eq :
      ∫ t in Ici 0, v t = LaplaceTransform.realLaplaceTransform (scalarResolvent η ℓ) s := by
    rw [LaplaceTransform.realLaplaceTransform_def, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    exact integral_congr_ae <|
      (ae_restrict_of_ae_restrict_of_subset Ioi_subset_Ici_self hr_ae).mono fun t ht ↦ by
        dsimp only [v]; rw [ht]
  have hconv_eq : ∫ t in Ici 0, halfLineConv u v t =
      LaplaceTransform.realLaplaceTransform (halfLineConv 1 (scalarResolvent η ℓ)) s := by
    rw [LaplaceTransform.realLaplaceTransform_def, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have h1_eq : u = fun y ↦ Real.exp (-s * y) * (1 : ℝ → ℝ) y :=
      funext fun _ ↦ (mul_one _).symm
    rw [h1_eq]
    dsimp only [v]
    rw [← exp_mul_halfLineConv 1 r_p s t,
      halfLineConv_congr_ae_Ici (Eventually.of_forall fun _ ↦ rfl) hr_ae t]
  have hmul := setIntegral_Ici_halfLineConv hu_m hv_m (fun t _ ↦ (Real.exp_pos _).le)
    (fun t _ ↦ mul_nonneg (Real.exp_pos _).le (hr_nn t)) hu_i hv_i
  rw [hconv_eq, hu_eq, hv_eq, h.realLaplaceTransform_scalarResolvent hη hs, inv_mul_eq_div,
    div_div, mul_comm _ s] at hmul
  exact hmul

/-- Exact Laplace transform of the $(\mathcal{PC})$ subordinator Laplace exponent profile
$t \mapsto 1 - \eta (1 * r_\eta)(t)$ for $(k, \ell) \in (\mathcal{PC})$, $\eta \ge 0$, and
$s > 0$. -/
theorem IsPCKernelPair.realLaplaceTransform_pcSubordinatorLaplace {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) {η s : ℝ} (hη : 0 ≤ η) (hs : 0 < s) :
    LaplaceTransform.realLaplaceTransform (fun t ↦ pcSubordinatorLaplace ℓ t η) s =
      (s * (1 + η * LaplaceTransform.realLaplaceTransform ℓ s))⁻¹ := by
  have h1_i : IntegrableOn (fun t ↦ Real.exp (-s * t) * (1 : ℝ)) (Ioi 0) volume := by
    simpa only [mul_one] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
  have h2_i : IntegrableOn
      (fun t ↦ Real.exp (-s * t) * (η * halfLineConv 1 (scalarResolvent η ℓ) t))
      (Ioi 0) volume := by
    have heq : (fun t ↦ Real.exp (-s * t) * (η * halfLineConv 1 (scalarResolvent η ℓ) t)) =
        fun t ↦ η * (Real.exp (-s * t) * halfLineConv 1 (scalarResolvent η ℓ) t) :=
      funext fun t ↦ by ring
    rw [heq]
    exact (h.integrableOn_exp_mul_conv_one_scalarResolvent hη hs).const_mul η
  have hcongr : ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * pcSubordinatorLaplace ℓ t η =
      ∫ t in Ioi (0 : ℝ),
        (Real.exp (-s * t) * (1 : ℝ) -
          Real.exp (-s * t) * (η * halfLineConv 1 (scalarResolvent η ℓ) t)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      simp only [pcSubordinatorLaplace_apply]; ring
  rw [LaplaceTransform.realLaplaceTransform_def, hcongr, integral_sub h1_i h2_i]
  have h1_val : ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * (1 : ℝ) = s⁻¹ := by
    simp only [mul_one, integral_exp_mul_Ioi (neg_lt_zero.mpr hs) 0, mul_zero, Real.exp_zero]
    rw [neg_div_neg_eq, one_div]
  have h2_val : ∫ t in Ioi (0 : ℝ),
        Real.exp (-s * t) * (η * halfLineConv 1 (scalarResolvent η ℓ) t) =
      η * LaplaceTransform.realLaplaceTransform (halfLineConv 1 (scalarResolvent η ℓ)) s := by
    rw [LaplaceTransform.realLaplaceTransform_def, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
  rw [h1_val, h2_val, h.realLaplaceTransform_conv_one_scalarResolvent hη hs]
  have hden : 1 + η * LaplaceTransform.realLaplaceTransform ℓ s ≠ 0 :=
    (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg hη (h.realLaplaceTransform_right_pos hs).le)).ne'
  field_simp [hs.ne', hden]
  ring

end Papers.arxiv_2101_07323
