module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Veronika Auer-Volkmann, Lisa Beck, Bernd
   Schmidt, "Eigendamage: an Eigendeformation model for the variational approximation of
   cohesive fracture -- a one-dimensional case study", arXiv:2106.06470 (arXiv:2106.06470v2),
   https://arxiv.org/abs/2106.06470, DOI: https://doi.org/10.1007/s10231-022-01196-9. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06470.Spaces
public import TauCeti.Analysis.Sobolev.W1p.Interval.Basic

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Nemytskii Continuity, `L^p` Step Approximation, and `W^{1,p}_0` Sawtooth Construction

Support lemmas for `Remark 6.2` (`rmk:W-Wrelax`): Nemytskii `L^p → L¹` continuity under
`p`-growth, `L^p(a, b)` density of equal-width step functions, and the bounded `W^{1,p}_0(a, b)`
oscillatory sawtooth primitive `w1p0_of_piecewiseSawtooth`.

## Main declarations

- `Papers.«arxiv-2106.06470».tendsto_integral_comp_of_tendsto_eLpNorm`.
- `Papers.«arxiv-2106.06470».exists_step_eLpNorm_sub_lt`.
- `Papers.«arxiv-2106.06470».piecewiseSawtooth`, `measurable_piecewiseSawtooth`,
  `abs_piecewiseSawtooth_le`, `intervalIntegral_comp_piecewiseSawtooth`,
  `w1p0_of_piecewiseSawtooth`.

## Source correspondence

- `arXiv:2106.06470v2`: Section `sec:upper-limit`, Remark `rmk:W-Wrelax` (`main.tex:1383–1390`).

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2106_06470

/-! ### 1. Nemytskii `L^p → L¹` continuity and `L^p` step-function density -/

/-- Elementary `p`-power triangle inequality `|x|^p ≤ 2^p (|x - y|^p + |y|^p)`. -/
theorem abs_add_rpow_le {p : ℝ} (hp : 0 ≤ p) (x y : ℝ) :
    |x| ^ p ≤ 2 ^ p * (|x - y| ^ p + |y| ^ p) := by
  have h1 : |x| ≤ 2 * max |x - y| |y| := by
    calc |x| = |(x - y) + y| := by ring_nf
      _ ≤ |x - y| + |y| := abs_add_le _ _
      _ ≤ max |x - y| |y| + max |x - y| |y| := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max |x - y| |y| := by ring
  have hmax : (max |x - y| |y|) ^ p ≤ |x - y| ^ p + |y| ^ p := by
    rcases le_total |x - y| |y| with hle | hle
    · rw [max_eq_right hle]; exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
    · rw [max_eq_left hle]; exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
  calc |x| ^ p ≤ (2 * max |x - y| |y|) ^ p := Real.rpow_le_rpow (abs_nonneg _) h1 hp
    _ = 2 ^ p * (max |x - y| |y|) ^ p :=
        Real.mul_rpow zero_le_two (le_max_of_le_right (abs_nonneg _))
    _ ≤ 2 ^ p * (|x - y| ^ p + |y| ^ p) :=
        mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg zero_le_two _)

/-- Integrability and norm identity `∫ |f|^p = ‖f‖_{L^p}^p` for `MemLp f (ofReal p) μ`. -/
theorem integral_abs_rpow_eq {μ : Measure ℝ} {p : ℝ} (hp : 0 < p) {f : ℝ → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    Integrable (fun x ↦ |f x| ^ p) μ ∧
      ∫ x, |f x| ^ p ∂μ = (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ p := by
  have hr0 : (ENNReal.ofReal p) ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hint : Integrable (fun x ↦ |f x| ^ p) μ := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using
      hf.integrable_norm_rpow hr0 ENNReal.ofReal_ne_top
  refine ⟨hint, ?_⟩
  have heq := Lp.integral_norm_rpow_eq_norm_rpow hr0 ENNReal.ofReal_ne_top (hf.toLp f)
  rw [Lp.norm_toLp f hf, ENNReal.toReal_ofReal hp.le] at heq
  rw [← heq]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ by
    change |f x| ^ p = ‖hf.toLp f x‖ ^ p; rw [hx, Real.norm_eq_abs])

/-- `L^1` integrability of `Φ ∘ f` on `(a, b)` for continuous `Φ ≥ 0` with `p`-growth. -/
theorem integrableOn_of_pGrowth {a b p C : ℝ} (hp : 0 < p) {Φ : ℝ → ℝ}
    (hΦ_cont : Continuous Φ) (hΦ_nn : ∀ r, 0 ≤ Φ r) (hΦ_bdd : ∀ r, Φ r ≤ C * |r| ^ p + C)
    {f : ℝ → ℝ} (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (Ioo a b))) :
    IntegrableOn (fun x ↦ Φ (f x)) (Ioo a b) volume := by
  have hc : IntegrableOn (fun _ : ℝ ↦ C) (Ioo a b) volume :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  have hm : AEStronglyMeasurable (fun x ↦ Φ (f x)) (volume.restrict (Ioo a b)) :=
    (hΦ_cont.measurable.comp_aemeasurable hf.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  refine (((integral_abs_rpow_eq hp hf).1.const_mul C).add hc).mono' hm (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hΦ_nn (f x))]
  exact hΦ_bdd (f x)

/-- Nemytskii `L^p → L¹` continuity on `(a, b)` for continuous functions `Φ ≥ 0` with
`Φ(r) ≤ C |r|^p + C`. -/
theorem tendsto_integral_comp_of_tendsto_eLpNorm {a b p C : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C)
    {Φ : ℝ → ℝ} (hΦ_cont : Continuous Φ) (hΦ_nn : ∀ r, 0 ≤ Φ r)
    (hΦ_bdd : ∀ r, Φ r ≤ C * |r| ^ p + C) {fSeq : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hfSeq : ∀ n, MemLp (fSeq n) (ENNReal.ofReal p) (volume.restrict (Ioo a b)))
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (Ioo a b)))
    (hlim : Tendsto (fun n ↦ eLpNorm (fSeq n - f) (ENNReal.ofReal p)
      (volume.restrict (Ioo a b))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x in Ioo a b, Φ (fSeq n x)) atTop (𝓝 (∫ x in Ioo a b, Φ (f x))) := by
  let μ := volume.restrict (Ioo a b)
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hr0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hμ_fin : volume (Ioo a b) < ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  let G₀ : ℝ → ℝ := fun x ↦ C * 2 ^ p * |f x| ^ p + C
  have hG₀_int : Integrable G₀ μ :=
    ((integral_abs_rpow_eq hp0 hf).1.const_mul (C * 2 ^ p)).add (integrableOn_const hμ_fin.ne)
  have hΦ_meas (g : ℝ → ℝ) (hg : MemLp g (ENNReal.ofReal p) μ) :
      AEStronglyMeasurable (fun x ↦ Φ (g x)) μ :=
    (hΦ_cont.measurable.comp_aemeasurable hg.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hΦ_int (n : ℕ) : Integrable (fun x ↦ Φ (fSeq n x)) μ :=
    integrableOn_of_pGrowth hp0 hΦ_cont hΦ_nn hΦ_bdd (hfSeq n)
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ms, hms, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm hr0 (hlim.comp hns)).exists_seq_tendsto_ae
  let idx : ℕ → ℕ := fun k ↦ ns (ms k)
  let M : ℕ → ℝ → ℝ := fun k x ↦ min (Φ (fSeq (idx k) x)) (G₀ x)
  have hM_int (k : ℕ) : Integrable (M k) μ :=
    hG₀_int.mono' ((hΦ_meas _ (hfSeq _)).inf hG₀_int.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hΦ_nn _) (by dsimp [G₀]; positivity))]
        exact min_le_right _ _)
  have hΦf_le_G₀ (x : ℝ) : Φ (f x) ≤ G₀ x := by
    have h1 := (hΦ_bdd (f x)).trans (add_le_add (mul_le_mul_of_nonneg_left
      (by simpa [Real.zero_rpow hp0.ne'] using abs_add_rpow_le hp0.le (f x) 0) hC) le_rfl)
    dsimp [G₀]; linarith
  have hM_tend : Tendsto (fun k ↦ ∫ x, M k x ∂μ) atTop (𝓝 (∫ x, Φ (f x) ∂μ)) :=
    tendsto_integral_of_dominated_convergence G₀ (fun k ↦ (hM_int k).aestronglyMeasurable) hG₀_int
      (fun k ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hΦ_nn _) (by dsimp [G₀]; positivity))]
        exact min_le_right _ _)
      (hae.mono fun x hx ↦ by
        simpa [M, min_eq_left (hΦf_le_G₀ x)] using
          ((hΦ_cont.tendsto _).comp hx).min (tendsto_const_nhds (x := G₀ x)))
  have hrem_tend : Tendsto (fun k ↦ ∫ x, Φ (fSeq (idx k) x) - M k x ∂μ) atTop (𝓝 0) := by
    have htr : Tendsto (fun k ↦ (eLpNorm (fSeq (idx k) - f) (ENNReal.ofReal p) μ).toReal)
        atTop (𝓝 0) := ENNReal.toReal_zero ▸ (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (hlim.comp (hns.comp hms.tendsto_atTop))
    have hrp : Tendsto (fun k ↦ C * 2 ^ p *
        (eLpNorm (fSeq (idx k) - f) (ENNReal.ofReal p) μ).toReal ^ p) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow hp0.ne'] using
        ((Real.continuousAt_rpow_const 0 p (Or.inr hp0.le)).tendsto.comp htr).const_mul (C * 2 ^ p)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrp
      (fun k ↦ integral_nonneg fun x ↦ sub_nonneg.mpr (min_le_left _ _)) fun k ↦ ?_
    have hsub_mem := (hfSeq (idx k)).sub hf
    rw [← (integral_abs_rpow_eq hp0 hsub_mem).2, ← integral_const_mul]
    refine integral_mono ((hΦ_int _).sub (hM_int k))
      ((integral_abs_rpow_eq hp0 hsub_mem).1.const_mul _) fun x ↦ ?_
    have hbd := (hΦ_bdd (fSeq (idx k) x)).trans (add_le_add
      (mul_le_mul_of_nonneg_left (abs_add_rpow_le hp0.le (fSeq (idx k) x) (f x)) hC) le_rfl)
    rcases le_total (Φ (fSeq (idx k) x)) (G₀ x) with hle | hle
    · rw [show M k x = Φ (fSeq (idx k) x) from min_eq_left hle, sub_self]; positivity
    · rw [show M k x = G₀ x from min_eq_right hle]; dsimp [G₀] at *; linarith
  refine ⟨ms, ?_⟩
  have heq (k : ℕ) : (∫ x, M k x ∂μ) + ∫ x, Φ (fSeq (idx k) x) - M k x ∂μ =
      ∫ x in Ioo a b, Φ (fSeq (idx k) x) := by
    change (∫ x, M k x ∂μ) + ∫ x, Φ (fSeq (idx k) x) - M k x ∂μ = ∫ x, Φ (fSeq (idx k) x) ∂μ
    rw [integral_sub (hΦ_int _) (hM_int k), add_sub_cancel]
  simpa only [add_zero] using (hM_tend.add hrem_tend).congr fun k ↦ heq k

/-- Cell index of `x ∈ (a, b)` in a uniform `M`-subdivision of `(a, b)`. -/
theorem nat_floor_Ico_mem {a b : ℝ} {M : ℕ} (hab : a < b) (hM : 0 < M) {x : ℝ} (hx : x ∈ Ioo a b) :
    let h : ℝ := (b - a) / M
    let m : ℕ := Nat.floor ((x - a) / h)
    m < M ∧ x ∈ Ico (a + (m : ℝ) * h) (a + ((m : ℝ) + 1) * h) := by
  intro h m
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hM)
  have hm_nn : 0 ≤ (x - a) / h := div_nonneg (sub_nonneg.mpr hx.1.le) hh_pos.le
  have hm_lt : m < M := (Nat.floor_lt hm_nn).mpr <| by
    rw [div_lt_iff₀ hh_pos, show (M : ℝ) * h = b - a by dsimp [h]; field_simp]; linarith [hx.2]
  have h1 := (le_div_iff₀ hh_pos).mp (Nat.floor_le hm_nn)
  have h2 := (div_lt_iff₀ hh_pos).mp (Nat.lt_floor_add_one ((x - a) / h))
  exact ⟨hm_lt, ⟨by linarith, by linarith⟩⟩

/-- Disjoint sum evaluation over uniform subinterval indicators. -/
theorem sum_Ico_indicator_eq {a h : ℝ} (hh : 0 < h) {M : ℕ} (v : Fin M → ℝ → ℝ)
    {x : ℝ} {j : Fin M} (hx : x ∈ Ico (a + (j.1 : ℝ) * h) (a + ((j.1 : ℝ) + 1) * h)) :
    (∑ k : Fin M, (Ico (a + (k.1 : ℝ) * h) (a + ((k.1 : ℝ) + 1) * h)).indicator (v k) x) =
      v j x := by
  rw [Finset.sum_eq_single (M := ℝ) j _ (fun hn ↦ (hn (Finset.mem_univ _)).elim)]
  · exact indicator_of_mem hx _
  · intro k _ hne
    refine indicator_of_notMem (fun hm ↦ hne (Fin.ext ?_)) _
    by_contra hkn
    rcases lt_or_gt_of_ne hkn with hlt | hgt
    · have hle : (k.1 : ℝ) + 1 ≤ j.1 := by exact_mod_cast Nat.succ_le_of_lt hlt
      nlinarith [hm.2, hx.1, hh]
    · have hle : (j.1 : ℝ) + 1 ≤ k.1 := by exact_mod_cast Nat.succ_le_of_lt hgt
      nlinarith [hm.1, hx.2, hh]

/-- Refinement cell containment: subcell `k` of `(N * K)` lies inside cell `k / K` of `N`. -/
theorem mem_Ico_div_of_mem_Ico_mul {a b : ℝ} (hab : a < b) {N K : ℕ}
    (hN : 0 < N) (hK : 0 < K) {k : ℕ} {x : ℝ}
    (hx : x ∈ Ico (a + (k : ℝ) * ((b - a) / ((N * K : ℕ) : ℝ)))
      (a + ((k : ℝ) + 1) * ((b - a) / ((N * K : ℕ) : ℝ)))) :
    x ∈ Ico (a + ((k / K : ℕ) : ℝ) * ((b - a) / N))
      (a + (((k / K : ℕ) : ℝ) + 1) * ((b - a) / N)) := by
  have h' := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (Nat.mul_pos hN hK))
  have hh_eq : (b - a) / (N : ℝ) = (K : ℝ) * ((b - a) / ((N * K : ℕ) : ℝ)) := by
    push_cast; field_simp
  have hlo : (k / K) * K ≤ k := Nat.div_mul_le_self k K
  have hhi : k + 1 ≤ (k / K + 1) * K := by
    rw [add_mul, one_mul, Nat.add_one_le_iff]
    exact Nat.lt_div_mul_add hK
  have hlo_r : ((k / K : ℕ) : ℝ) * K ≤ k := by exact_mod_cast hlo
  have hhi_r : (k : ℝ) + 1 ≤ (((k / K : ℕ) : ℝ) + 1) * K := by exact_mod_cast hhi
  rw [hh_eq]
  exact ⟨by nlinarith [hx.1, h'], by nlinarith [hx.2, h']⟩

/-- `L^p(a, b)` membership of an equal-width step function. -/
theorem memLp_stepFun (a b p : ℝ) (N : ℕ) (d : Fin N → ℝ) :
    MemLp (fun x ↦ ∑ j : Fin N, (Ico (a + (j : ℝ) * ((b - a) / N))
      (a + ((j : ℝ) + 1) * ((b - a) / N))).indicator (fun _ ↦ d j) x)
      (ENNReal.ofReal p) (volume.restrict (Ioo a b)) :=
  MemLp.of_bound
    (Finset.measurable_sum _ fun _ _ ↦
      measurable_const.indicator measurableSet_Ico).aestronglyMeasurable
    (∑ j : Fin N, |d j|) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ ↦ by
          by_cases hx : x ∈ Ico (a + (j : ℝ) * ((b - a) / N)) (a + ((j : ℝ) + 1) * ((b - a) / N))
          · simp [hx]
          · simp [hx]))

/-- `L^p(a, b)` density of equal-width step functions on `(a, b)` (`1 ≤ p`). -/
theorem exists_step_eLpNorm_sub_lt {a b p : ℝ} (hab : a < b) (hp : 1 ≤ p) {ξ : ℝ → ℝ}
    (hξ : MemLp ξ (ENNReal.ofReal p) (volume.restrict (Ioo a b))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (d : Fin N → ℝ), 0 < N ∧
      (eLpNorm (fun x ↦ ξ x - ∑ j : Fin N,
        (Ico (a + (j : ℝ) * ((b - a) / N))
          (a + ((j : ℝ) + 1) * ((b - a) / N))).indicator (fun _ ↦ d j) x)
        (ENNReal.ofReal p) (volume.restrict (Ioo a b))).toReal < δ := by
  let μ := volume.restrict (Ioo a b)
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hμ_fin : volume (Ioo a b) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne
  have : μ.WeaklyRegular := Measure.WeaklyRegular.restrict_of_measure_ne_top hμ_fin
  obtain ⟨ϕ, hϕ_le, -⟩ := hξ.exists_boundedContinuous_eLpNorm_sub_le ENNReal.ofReal_ne_top
    (ENNReal.ofReal_pos.mpr (by linarith : 0 < δ / 3)).ne'
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hvol_pow : (μ univ ^ (ENNReal.ofReal p).toReal⁻¹) = ENNReal.ofReal ((b - a) ^ (1 / p)) := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.toReal_ofReal hp0.le, one_div,
      ← ENNReal.ofReal_rpow_of_pos hba_pos]
  let ε₁ : ℝ := (δ / 3) / ((b - a) ^ (1 / p))
  have hε₁_pos : 0 < ε₁ := div_pos (by linarith) (Real.rpow_pos_of_pos hba_pos _)
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous ϕ.continuous.continuousOn) ε₁ hε₁_pos
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / ρ)
  let N : ℕ := N₀ + 1
  have hN_pos : 0 < N := Nat.succ_pos N₀
  let h : ℝ := (b - a) / N
  have hh_pos : 0 < h := div_pos hba_pos (Nat.cast_pos.mpr hN_pos)
  have hh_lt : h < ρ := (div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)).mpr <| by
    have h1 := (div_lt_iff₀ hρ_pos).mp hN₀
    have h2 : (N₀ : ℝ) < N := by exact_mod_cast Nat.lt_succ_self N₀
    nlinarith
  let d : Fin N → ℝ := fun j ↦ ϕ (a + (j : ℝ) * h)
  let s : ℝ → ℝ := fun x ↦ ∑ j : Fin N,
    (Ico (a + (j : ℝ) * h) (a + ((j : ℝ) + 1) * h)).indicator (fun _ ↦ d j) x
  have hs_meas : Measurable s :=
    Finset.measurable_sum _ fun _ _ ↦ measurable_const.indicator measurableSet_Ico
  have hpt : ∀ x ∈ Ioo a b, |ϕ x - s x| ≤ ε₁ := fun x hx ↦ by
    obtain ⟨hj₀_lt, hj₀_mem⟩ := nat_floor_Ico_mem hab hN_pos hx
    let jFin : Fin N := ⟨Nat.floor ((x - a) / h), hj₀_lt⟩
    change x ∈ Ico (a + (jFin.1 : ℝ) * h) (a + ((jFin.1 : ℝ) + 1) * h) at hj₀_mem
    dsimp only [s]; rw [sum_Ico_indicator_eq hh_pos (fun k _ ↦ d k) hj₀_mem]
    have hy_mem : a + (jFin.1 : ℝ) * h ∈ Icc a b :=
      ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh_pos.le),
        by nlinarith [hj₀_mem.1, hx.2]⟩
    have hdist : dist x (a + (jFin.1 : ℝ) * h) < ρ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hj₀_mem.1)]
      exact (by linarith [hj₀_mem.2] : x - (a + (jFin.1 : ℝ) * h) < h).trans hh_lt
    exact (hρ x (Ioo_subset_Icc_self hx) (a + (jFin.1 : ℝ) * h) hy_mem hdist).le
  have hϕs_le : eLpNorm (⇑ϕ - s) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (δ / 3) := by
    have hm : AEStronglyMeasurable (⇑ϕ - s) μ :=
      (ϕ.continuous.measurable.sub hs_meas).aestronglyMeasurable
    refine (eLpNorm_le_of_ae_bound hm ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦
      by simpa [Real.norm_eq_abs] using hpt x hx)).trans ?_
    rw [hvol_pow, ← ENNReal.ofReal_mul (Real.rpow_nonneg hba_pos.le _)]
    dsimp only [ε₁]
    rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos hba_pos _).ne']
  have htri : eLpNorm (fun x ↦ ξ x - s x) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3) := by
    rw [show (fun x ↦ ξ x - s x) = (ξ - ⇑ϕ) + (⇑ϕ - s) by ext x; simp]
    exact (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)).trans (add_le_add hϕ_le hϕs_le)
  have hfinal : eLpNorm (fun x ↦ ξ x - s x) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (2 * δ / 3) := by
    refine htri.trans_eq ?_; rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
  exact ⟨N, d, hN_pos, (ENNReal.toReal_mono ENNReal.ofReal_ne_top hfinal).trans_lt
    ((ENNReal.toReal_ofReal (by linarith)).le.trans_lt (by linarith))⟩

/-! ### 2. Piecewise sawtooth `W^{1,p}_0(a, b)` perturbation -/

/-- Fine-scale two-valued sawtooth function switching between `v₁ j` and `v₂ j` on each of `K`
subcells of cell `j : Fin N`. -/
noncomputable def piecewiseSawtooth (a b : ℝ) (N K : ℕ) (θ v₁ v₂ : Fin N → ℝ)
    (x : ℝ) : ℝ :=
  ∑ m : Fin (N * K),
    let h' : ℝ := (b - a) / ((N * K : ℕ) : ℝ)
    let j : Fin N := ⟨m.1 / K, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq m.2 (mul_comm N K))⟩
    let p : ℝ := a + (m.1 : ℝ) * h'
    let q : ℝ := a + ((m.1 : ℝ) + 1) * h'
    (Ico p q).indicator (fun t ↦ if t < p + θ j * h' then v₁ j else v₂ j) x

/-- Definitional expansion of `piecewiseSawtooth`. -/
theorem piecewiseSawtooth_def (a b : ℝ) (N K : ℕ) (θ v₁ v₂ : Fin N → ℝ) (x : ℝ) :
    piecewiseSawtooth a b N K θ v₁ v₂ x =
      ∑ m : Fin (N * K),
        let h' : ℝ := (b - a) / ((N * K : ℕ) : ℝ)
        let j : Fin N := ⟨m.1 / K, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq m.2 (mul_comm N K))⟩
        let p : ℝ := a + (m.1 : ℝ) * h'
        let q : ℝ := a + ((m.1 : ℝ) + 1) * h'
        (Ico p q).indicator (fun t ↦ if t < p + θ j * h' then v₁ j else v₂ j) x := by
  rw [piecewiseSawtooth]

/-- Measurability of `piecewiseSawtooth`. -/
theorem measurable_piecewiseSawtooth (a b : ℝ) (N K : ℕ) (θ v₁ v₂ : Fin N → ℝ) :
    Measurable (piecewiseSawtooth a b N K θ v₁ v₂) :=
  Finset.measurable_sum _ fun _ _ ↦ Measurable.indicator
    (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const) measurableSet_Ico

/-- Uniform pointwise bound on `piecewiseSawtooth`. -/
theorem abs_piecewiseSawtooth_le {a b : ℝ} (hab : a < b) (N K : ℕ) (θ v₁ v₂ : Fin N → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hv : ∀ j, |v₁ j| ≤ B ∧ |v₂ j| ≤ B) (x : ℝ) :
    |piecewiseSawtooth a b N K θ v₁ v₂ x| ≤ B := by
  by_cases hNK : N * K = 0
  · have : IsEmpty (Fin (N * K)) := by rw [hNK]; infer_instance
    simp [piecewiseSawtooth, hB]
  let h' : ℝ := (b - a) / ((N * K : ℕ) : ℝ)
  have hh'_pos : 0 < h' := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNK))
  by_cases hx : ∃ m : Fin (N * K), x ∈ Ico (a + (m.1 : ℝ) * h') (a + ((m.1 : ℝ) + 1) * h')
  · obtain ⟨m₀, hm₀⟩ := hx
    rw [piecewiseSawtooth, sum_Ico_indicator_eq hh'_pos _ hm₀]
    split_ifs
    · exact (hv _).1
    · exact (hv _).2
  · push Not at hx
    rw [piecewiseSawtooth, Finset.sum_eq_zero fun m _ ↦ indicator_of_notMem (hx m) _, abs_zero]
    exact hB

/-- Interval integral of `Φ ∘ piecewiseSawtooth` over a single fine subcell `k`. -/
theorem intervalIntegral_comp_piecewiseSawtooth {a b : ℝ} (hab : a < b) {N K : ℕ}
    (hN : 0 < N) (hK : 0 < K) {θ v₁ v₂ : Fin N → ℝ} (hθ : ∀ j, θ j ∈ Icc (0 : ℝ) 1)
    (Φ : ℝ → ℝ) (k : Fin (N * K)) :
    let h' : ℝ := (b - a) / ((N * K : ℕ) : ℝ)
    let p : ℝ := a + (k.1 : ℝ) * h'
    let q : ℝ := a + ((k.1 : ℝ) + 1) * h'
    let j : Fin N := ⟨k.1 / K, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (mul_comm N K))⟩
    IntervalIntegrable (fun t ↦ Φ (piecewiseSawtooth a b N K θ v₁ v₂ t)) volume p q ∧
      ∫ t in p..q, Φ (piecewiseSawtooth a b N K θ v₁ v₂ t) =
        h' * (θ j * Φ (v₁ j) + (1 - θ j) * Φ (v₂ j)) := by
  intro h' p q j
  have hh'_pos : 0 < h' := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (Nat.mul_pos hN hK))
  let mid : ℝ := p + θ j * h'
  have hpm : p ≤ mid := le_add_of_nonneg_right (mul_nonneg (hθ j).1 hh'_pos.le)
  have hmq : mid ≤ q := by dsimp [mid, p, q]; nlinarith [(hθ j).2]
  have hval_on (t : ℝ) (ht : t ∈ Ico p q) :
      piecewiseSawtooth a b N K θ v₁ v₂ t = if t < mid then v₁ j else v₂ j :=
    sum_Ico_indicator_eq hh'_pos _ ht
  have hint1 :
      IntervalIntegrable (fun t ↦ Φ (piecewiseSawtooth a b N K θ v₁ v₂ t)) volume p mid := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpm]
    refine ((integrableOn_const (s := Ioo p mid) (C := Φ (v₁ j))
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)).congr_fun (fun t ht ↦ ?_)
      measurableSet_Ioo).congr_set_ae Ioo_ae_eq_Ioc.symm
    rw [hval_on t ⟨ht.1.le, ht.2.trans_le hmq⟩, ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h]
  have hint2 :
      IntervalIntegrable (fun t ↦ Φ (piecewiseSawtooth a b N K θ v₁ v₂ t)) volume mid q := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hmq]
    refine ((integrableOn_const (s := Ioo mid q) (C := Φ (v₂ j))
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)).congr_fun (fun t ht ↦ ?_)
      measurableSet_Ioo).congr_set_ae Ioo_ae_eq_Ioc.symm
    rw [hval_on t ⟨hpm.trans ht.1.le, ht.2⟩,
      ite_eq_right_iff.mpr fun h ↦ absurd ht.1.le (not_le.mpr h)]
  have hi1 : ∫ t in p..mid, Φ (piecewiseSawtooth a b N K θ v₁ v₂ t) = θ j * h' * Φ (v₁ j) := by
    rw [intervalIntegral.integral_of_le hpm, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
      setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
        rw [hval_on t ⟨ht.1.le, ht.2.trans_le hmq⟩, ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h],
      setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hpm]
    dsimp [mid]; ring
  have hi2 : ∫ t in mid..q, Φ (piecewiseSawtooth a b N K θ v₁ v₂ t) =
      (1 - θ j) * h' * Φ (v₂ j) := by
    rw [intervalIntegral.integral_of_le hmq, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
      setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
        rw [hval_on t ⟨hpm.trans ht.1.le, ht.2⟩,
          ite_eq_right_iff.mpr fun h ↦ absurd ht.1.le (not_le.mpr h)],
      setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hmq]
    dsimp [mid, p, q]; ring
  refine ⟨hint1.trans hint2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hi1, hi2]; ring

/-- Constructing a `W^{1,p}_0(a, b)` primitive for a zero-average `piecewiseSawtooth` derivative
with explicit `L^∞` and `L^p` norm bounds. -/
theorem w1p0_of_piecewiseSawtooth {a b p B : ℝ} (hab : a < b) (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] {N K : ℕ} (hN : 0 < N) (hK : 0 < K)
    {θ v₁ v₂ : Fin N → ℝ} (hθ : ∀ j, θ j ∈ Icc (0 : ℝ) 1)
    (hzero : ∀ j, θ j * v₁ j + (1 - θ j) * v₂ j = 0)
    (hB : 0 ≤ B) (hv : ∀ j, |v₁ j| ≤ B ∧ |v₂ j| ≤ B) :
    let h' : ℝ := (b - a) / ((N * K : ℕ) : ℝ)
    let z := piecewiseSawtooth a b N K θ v₁ v₂
    ∃ V : W1p0 volume (iooOpens a b) (ENNReal.ofReal p),
      (W1p.gradient (V : W1p volume (iooOpens a b) (ENNReal.ofReal p)) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo a b)] z ∧
      eLpNorm (W1p.value (V : W1p volume (iooOpens a b) (ENNReal.ofReal p))) ⊤
        (volume.restrict (Ioo a b)) ≤ ENNReal.ofReal (B * h') ∧
      ‖W1p.value (V : W1p volume (iooOpens a b) (ENNReal.ofReal p))‖ ≤
        (b - a) ^ (1 / p) * (B * h') := by
  intro h' z
  let M : ℕ := N * K
  have hM_pos : 0 < M := Nat.mul_pos hN hK
  have hh'_pos : 0 < h' := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hM_pos)
  have hz_meas : Measurable z := measurable_piecewiseSawtooth a b N K θ v₁ v₂
  have hz_bdd : ∀ x, |z x| ≤ B := abs_piecewiseSawtooth_le hab N K θ v₁ v₂ hB hv
  have hz_supp : ∀ x ∉ Ico a b, z x = 0 := fun x hx ↦
    Finset.sum_eq_zero fun m _ ↦ indicator_of_notMem (fun hm ↦ hx <| by
      have hm2 : ((m.1 : ℝ) + 1) * h' ≤ b - a := by
        have hm_le : (m.1 : ℝ) + 1 ≤ ((N * K : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt m.2
        calc ((m.1 : ℝ) + 1) * h' ≤ ((N * K : ℕ) : ℝ) * ((b - a) / ((N * K : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right hm_le hh'_pos.le
          _ = b - a := mul_div_cancel₀ _ (by positivity)
      exact ⟨by linarith [hm.1, mul_nonneg (Nat.cast_nonneg m.1) hh'_pos.le], by linarith [hm.2]⟩) _
  have hz_glob : Integrable z volume := by
    have hfin : volume (Ico a b) ≠ ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top.ne
    refine (integrableOn_const hfin (C := B)).integrable_indicator measurableSet_Ico |>.mono'
      hz_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]; by_cases hx : x ∈ Ico a b
    · rw [indicator_of_mem hx]; exact hz_bdd x
    · rw [indicator_of_notMem hx, hz_supp x hx, abs_zero]
  have hz_int : IntegrableOn z (Ioo a b) volume := hz_glob.integrableOn
  have hz_mem : MemLp z (ENNReal.ofReal p) (volume.restrict (Ioo a b)) :=
    MemLp.of_bound hz_meas.aestronglyMeasurable B (ae_of_all _ hz_bdd)
  let P : ℕ → ℝ := fun k ↦ a + (k : ℝ) * h'
  have hP0 : P 0 = a := by simp [P]
  have hPM : P M = b := by dsimp [P, h', M]; push_cast; field_simp; ring
  have hP_int_zero : ∀ k : ℕ, k ≤ M → ∫ s in a..P k, z s = 0 := fun k hk ↦ by
    rw [← hP0, ← intervalIntegral.sum_integral_adjacent_intervals
      (fun m _ ↦ hz_glob.intervalIntegrable)]
    exact Finset.sum_eq_zero fun m hm ↦ by
      have hmM : m < M := (Finset.mem_range.mp hm).trans_le hk
      have h := (intervalIntegral_comp_piecewiseSawtooth (θ := θ) (v₁ := v₁) (v₂ := v₂)
        hab hN hK hθ id ⟨m, hmM⟩).2
      dsimp only [P, z, id, h'] at h ⊢; push_cast at h ⊢
      simpa [hzero _] using h
  let v : ℝ → ℝ := fun t ↦ ∫ s in a..t, z s
  have hv_cont : Continuous v := hz_glob.continuous_primitive a
  have hv_bdd : ∀ t ∈ Icc a b, |v t| ≤ B * h' := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with htb_eq | htb
    · have hvb : v b = 0 := by simpa [v, hPM] using hP_int_zero M le_rfl
      rw [htb_eq, hvb, abs_zero]; positivity
    · rcases eq_or_lt_of_le ht.1 with hta_eq | hta
      · rw [← hta_eq]; dsimp only [v]
        rw [intervalIntegral.integral_same, abs_zero]; positivity
      · obtain ⟨hm_lt, hm_mem⟩ := nat_floor_Ico_mem hab hM_pos ⟨hta, htb⟩
        let m : ℕ := Nat.floor ((t - a) / h')
        have hm_mem' : t ∈ Ico (P m) (P (m + 1)) := by simpa [P, m, h', M] using hm_mem
        have hv_eq : v t = ∫ s in P m..t, z s := by
          have hadj := intervalIntegral.integral_add_adjacent_intervals (a := a) (b := P m)
            (c := t) hz_glob.intervalIntegrable hz_glob.intervalIntegrable
          rw [hP_int_zero m hm_lt.le, zero_add] at hadj; exact hadj.symm
        rw [hv_eq]
        have hnorm : |∫ s in P m..t, z s| ≤ B * |t - P m| :=
          (Real.norm_eq_abs _).symm.trans_le <| intervalIntegral.norm_integral_le_of_norm_le_const
            (fun s _ ↦ by simpa [Real.norm_eq_abs] using hz_bdd s)
        have hdiff : |t - P m| ≤ h' := by
          rw [abs_of_nonneg (sub_nonneg.mpr hm_mem'.1)]
          dsimp [P] at hm_mem' ⊢; push_cast at hm_mem'; linarith [hm_mem'.2]
        exact hnorm.trans (mul_le_mul_of_nonneg_left hdiff hB)
  have hv_mem : MemLp v (ENNReal.ofReal p) (volume.restrict (Ioo a b)) :=
    MemLp.of_bound hv_cont.aestronglyMeasurable (B * h')
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
        simpa [Real.norm_eq_abs] using hv_bdd t (Ioo_subset_Icc_self ht))
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have hw : HasWeakFDerivOn volume Ω v (fun t ↦ innerSL ℝ (z t)) := by
    apply TauCeti.hasWeakFDerivOn_iff.2; intro d
    simpa [Pi.smul_def, smul_eq_mul, real_inner_comm, mul_comm] using
      (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hz_int).smul_direction d
  let V₁ : W1p volume Ω (ENNReal.ofReal p) :=
    TauCeti.W1p.mk (hv_mem.toLp v) (hz_mem.toLp z)
      ((hw.congr_ae hv_mem.coeFn_toLp.symm).congr_ae_deriv <|
        hz_mem.coeFn_toLp.mono fun t ht ↦ by dsimp only; rw [ht])
  have hV₁_val : (W1p.value V₁ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] v := by
    rw [W1p.value_mk]; exact hv_mem.coeFn_toLp
  have hV₁_grad : (W1p.gradient V₁ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] z := by
    rw [W1p.gradient_mk]; exact hz_mem.coeFn_toLp
  have hV₁_mem : V₁ ∈ w1p0Submodule volume Ω (ENNReal.ofReal p) := by
    rw [W1p.mem_w1p0Submodule_Ioo_iff ENNReal.ofReal_ne_top hab]
    refine ⟨?_, ?_⟩
    · filter_upwards [hV₁_val, ae_restrict_mem measurableSet_Ioo] with t ht htI
      rw [ht]; dsimp only [v]
      rw [intervalIntegral.integral_of_le htI.1.le, intervalIntegral.integral_of_le htI.1.le,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo_right htI.2.le) hV₁_grad.symm)
    · rw [intervalIntegral.integral_of_le hab.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
        integral_congr_ae hV₁_grad, setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le hab.le]
      simpa [hPM] using hP_int_zero M le_rfl
  refine ⟨⟨V₁, hV₁_mem⟩, hV₁_grad, ?_, ?_⟩
  · have hmeas : AEStronglyMeasurable (W1p.value V₁ : ℝ → ℝ) (volume.restrict (Ioo a b)) :=
      Lp.aestronglyMeasurable (W1p.value V₁)
    change eLpNorm (W1p.value V₁ : ℝ → ℝ) ⊤ (volume.restrict (Ioo a b)) ≤ _
    rw [eLpNorm_exponent_top hmeas]
    refine eLpNormEssSup_le_of_ae_bound ?_
    filter_upwards [hV₁_val, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [Real.norm_eq_abs, ht]; exact hv_bdd t (Ioo_subset_Icc_self htI)
  · change ‖W1p.value V₁‖ ≤ _
    rw [Lp.norm_def]
    have hmeas : AEStronglyMeasurable (W1p.value V₁ : ℝ → ℝ) (volume.restrict (Ioo a b)) :=
      Lp.aestronglyMeasurable (W1p.value V₁)
    have hle := eLpNorm_le_of_ae_bound (p := ENNReal.ofReal p) hmeas
      ((hV₁_val.and (ae_restrict_mem measurableSet_Ioo)).mono fun t ⟨ht, htI⟩ ↦ by
        rw [Real.norm_eq_abs, ht]; exact hv_bdd t (Ioo_subset_Icc_self htI))
    have hpow : ((volume.restrict (Ioo a b)) univ ^ (ENNReal.ofReal p).toReal⁻¹ *
        ENNReal.ofReal (B * h')).toReal = (b - a) ^ (1 / p) * (B * h') := by
      have hp0 : 0 < p := zero_lt_one.trans_le hp
      rw [Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.toReal_ofReal hp0.le,
        ENNReal.ofReal_rpow_of_pos (sub_pos.mpr hab), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (Real.rpow_nonneg (sub_pos.mpr hab).le _),
        ENNReal.toReal_ofReal (mul_nonneg hB hh'_pos.le), one_div]
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
      ENNReal.ofReal_ne_top) hle).trans_eq hpow

end Papers.arxiv_2106_06470
