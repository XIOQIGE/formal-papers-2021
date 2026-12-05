module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Z. Fino and Mohamed Ali Hamza,
   "Blow-up of solutions to semilinear wave equations with a time-dependent strong damping",
   arXiv:2111.01433 (v1), https://arxiv.org/abs/2111.01433. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2111_01433.LinearInhomogeneous
public import Papers.arxiv_2111_01433.LinearStrong
public import Papers.arxiv_2111_01433.WeakSolution

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.Sobolev.Wkp.Density
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Measurable Representatives and Strong Duhamel Regularity for Mild-to-Weak Equivalence

Auxiliary constructions supporting the mild-to-weak equivalence for the semilinear strongly damped
wave equation `u_{tt} - Δu - (1 + t)^{-β} Δu_t = |u|^p` on `ℝⁿ`:

1. Jointly measurable space-time representatives of continuous `L²(ℝⁿ)`-valued curves on `[0, T]`
   and their local `L^p((0, T) × K)` integrability.
2. Spatial `L²(ℝⁿ)` slices of compactly supported `C²` test functions, weak Laplacian symmetry,
   and strong `H²(ℝⁿ)` lifts of the Duhamel propagator kernel solving the damped wave equation.

## Main declarations

* `exists_measurable_ae_eq_of_continuousOn_Icc`: existence of a jointly measurable space-time
  representative for a continuous `L²(ℝⁿ)`-valued curve.
* `weakTestPairing`: spatial weak differential pairing against a test function `ψ`.
* `strongDuhamel`, `strongDuhamelVel`: `H²(ℝⁿ)` lifts of the Duhamel kernel and its velocity.

## Source correspondence

* Remark `\ref{mildweak}` (`\mbox{Mild $\rightarrow$ Weak}`) in Section 4 of `arXiv:2111.01433v1`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal FourierTransform Gradient InnerProductSpace Interval
  Laplacian Real RealInnerProductSpace

namespace Papers.arxiv_2111_01433

/-! ### Jointly measurable representative of a continuous `L²(ℝⁿ)`-valued curve -/

section MeasurableRep

variable {n : ℕ}

private lemma eLpNorm_two_sub_le_of_slices {T : ℝ} (hT : 0 < T) {f g : ℝ × Space n → ℝ}
    (hf : Measurable f) (hg : Measurable g) {C : ℝ} (hC : 0 ≤ C)
    (hslice : ∀ t ∈ Ioo 0 T,
      eLpNorm (fun x ↦ f (t, x) - g (t, x)) 2 volume ≤ ENNReal.ofReal C) :
    eLpNorm (fun tx ↦ f tx - g tx) 2 ((volume.restrict (Ioo 0 T)).prod volume) ≤
      ENNReal.ofReal (√T * C) := by
  let μT : Measure ℝ := volume.restrict (Ioo 0 T)
  let μP : Measure (ℝ × Space n) := μT.prod volume
  have hmeas : Measurable (fun tx : ℝ × Space n ↦ f tx - g tx) := hf.sub hg
  have hslice_int (t : ℝ) (ht : t ∈ Ioo 0 T) :
      ∫⁻ x : Space n, (‖f (t, x) - g (t, x)‖ₑ) ^ (2 : ℝ) ∂volume ≤ ENNReal.ofReal (C ^ 2) := by
    have hsm : AEStronglyMeasurable (fun x : Space n ↦ f (t, x) - g (t, x)) volume :=
      (hmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have h2 : eLpNorm (fun x ↦ f (t, x) - g (t, x)) 2 volume =
        (∫⁻ x : Space n, (‖f (t, x) - g (t, x)‖ₑ) ^ (2 : ℝ) ∂volume) ^ ((1 : ℝ) / 2) := by
      simpa using (eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hsm).trans
        (eLpNorm'_eq_lintegral_eNorm _ 2 volume)
    have hpow := ENNReal.rpow_le_rpow (h2 ▸ hslice t ht) (by norm_num : (0 : ℝ) ≤ 2)
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hC (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two] at hpow
  have hprod : ∫⁻ tx : ℝ × Space n, (‖f tx - g tx‖ₑ) ^ (2 : ℝ) ∂μP ≤
      ENNReal.ofReal (T * C ^ 2) := by
    rw [lintegral_prod _ (hmeas.eNorm.pow_const 2).aemeasurable]
    calc ∫⁻ t : ℝ, ∫⁻ x : Space n, (‖f (t, x) - g (t, x)‖ₑ) ^ (2 : ℝ) ∂volume ∂μT
        ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (C ^ 2) ∂μT :=
          lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall hslice_int))
      _ = ENNReal.ofReal (C ^ 2) * μT univ := lintegral_const _
      _ = ENNReal.ofReal (T * C ^ 2) := by
          rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
            ← ENNReal.ofReal_mul (sq_nonneg C), mul_comm]
  have hp2 : eLpNorm (fun tx ↦ f tx - g tx) 2 μP =
      (∫⁻ tx : ℝ × Space n, (‖f tx - g tx‖ₑ) ^ (2 : ℝ) ∂μP) ^ ((1 : ℝ) / 2) := by
    simpa using (eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top
      hmeas.aestronglyMeasurable).trans (eLpNorm'_eq_lintegral_eNorm _ 2 μP)
  rw [hp2]
  calc (∫⁻ tx : ℝ × Space n, (‖f tx - g tx‖ₑ) ^ (2 : ℝ) ∂μP) ^ ((1 : ℝ) / 2)
      ≤ (ENNReal.ofReal (T * C ^ 2)) ^ ((1 : ℝ) / 2) := ENNReal.rpow_le_rpow hprod (by norm_num)
    _ = ENNReal.ofReal ((T * C ^ 2) ^ ((1 : ℝ) / 2)) :=
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hT.le (sq_nonneg C))
          (by norm_num : (0 : ℝ) ≤ 1 / 2)
    _ = ENNReal.ofReal (√T * C) := by
        rw [Real.mul_rpow hT.le (sq_nonneg C), ← Real.sqrt_eq_rpow,
          ← Real.rpow_two C, ← Real.rpow_mul hC, mul_one_div_cancel two_ne_zero, Real.rpow_one]

/-- Every continuous `L²(ℝⁿ)`-valued curve on `[0, T]` (`T > 0`) admits a jointly measurable
space-time representative agreeing with the curve a.e. in space for a.e. `t ∈ (0, T)`. -/
theorem exists_measurable_ae_eq_of_continuousOn_Icc {T : ℝ} (hT : 0 < T)
    {v : ℝ → L2Space n} (hv : ContinuousOn v (Icc 0 T)) :
    ∃ F : ℝ × Space n → ℝ, Measurable F ∧
      ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        (fun x ↦ F (t, x)) =ᵐ[volume] (v t : Space n → ℝ) := by
  let μT : Measure ℝ := volume.restrict (Ioo 0 T)
  let μP : Measure (ℝ × Space n) := μT.prod volume
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hv
  have hstep (m : ℕ) : ∃ N : ℕ, 0 < N ∧
      ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, |t₁ - t₂| ≤ T / (N : ℝ) →
        ‖v t₁ - v t₂‖ ≤ (1 / 2 : ℝ) ^ (m + 1) := by
    obtain ⟨δ, hδ, hδ_uc⟩ :=
      Metric.uniformContinuousOn_iff.mp huc ((1 / 2 : ℝ) ^ (m + 1)) (by positivity)
    obtain ⟨M, hM⟩ := exists_nat_gt (T / δ)
    refine ⟨M + 1, Nat.succ_pos M, fun t₁ ht₁ t₂ ht₂ hdist ↦ ?_⟩
    have hN_pos : (0 : ℝ) < (M + 1 : ℕ) := by positivity
    have hlt : dist t₁ t₂ < δ := by
      rw [Real.dist_eq]
      refine hdist.trans_lt ((div_lt_iff₀ hN_pos).mpr ?_)
      have hM' : T < (M : ℝ) * δ := (div_lt_iff₀ hδ).mp hM
      have hM1 : (M : ℝ) < ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self M
      nlinarith
    rw [← dist_eq_norm]; exact (hδ_uc t₁ ht₁ t₂ ht₂ hlt).le
  choose N hN_pos hN_uc using hstep
  let grid (m : ℕ) (t : ℝ) : ℕ := min (Nat.floor (t * (N m : ℝ) / T)) (N m - 1)
  let pt (m k : ℕ) : ℝ := (k : ℝ) * (T / (N m : ℝ))
  let slice (m k : ℕ) : Space n → ℝ := (Lp.aestronglyMeasurable (v (pt m k))).mk (v (pt m k))
  let approx (m : ℕ) (tx : ℝ × Space n) : ℝ :=
    ∑ k ∈ Finset.range (N m),
      (Ico (pt m k) (pt m (k + 1))).indicator (fun _ ↦ (1 : ℝ)) tx.1 * slice m k tx.2
  have hpt_mem (m k : ℕ) (hk : k < N m) : pt m k ∈ Icc 0 T := by
    have hN : (0 : ℝ) < (N m : ℝ) := by exact_mod_cast hN_pos m
    have hk' : (k : ℝ) ≤ (N m : ℝ) := by exact_mod_cast hk.le
    refine ⟨by dsimp [pt]; positivity, ?_⟩
    calc (k : ℝ) * (T / (N m : ℝ)) ≤ (N m : ℝ) * (T / (N m : ℝ)) := by gcongr
      _ = T := mul_div_cancel₀ T hN.ne'
  have happrox_meas (m : ℕ) : Measurable (approx m) :=
    Finset.measurable_sum _ fun k _ ↦
      ((measurable_const.indicator measurableSet_Ico).comp measurable_fst).mul
        ((Lp.aestronglyMeasurable (v (pt m k))).stronglyMeasurable_mk.measurable.comp
          measurable_snd)
  have hgrid_lt (m : ℕ) {t : ℝ} (_ : t ∈ Ioo 0 T) : grid m t < N m :=
    lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (hN_pos m) zero_lt_one)
  have ht_mem_Ico (m : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
      t ∈ Ico (pt m (grid m t)) (pt m (grid m t + 1)) := by
    have hN : (0 : ℝ) < (N m : ℝ) := by exact_mod_cast hN_pos m
    have h0 : 0 ≤ t * (N m : ℝ) / T := by positivity [ht.1.le]
    have hmin_le : (grid m t : ℝ) ≤ (Nat.floor (t * (N m : ℝ) / T) : ℝ) := by
      exact_mod_cast Nat.min_le_left _ _
    refine ⟨?_, ?_⟩
    · calc pt m (grid m t) = (grid m t : ℝ) * (T / (N m : ℝ)) := rfl
        _ ≤ (t * (N m : ℝ) / T) * (T / (N m : ℝ)) := by
            gcongr; exact hmin_le.trans (Nat.floor_le h0)
        _ = t := by field_simp [hN.ne', hT.ne']
    · by_cases hcase : Nat.floor (t * (N m : ℝ) / T) ≤ N m - 1
      · have hcast : ((Nat.floor (t * (N m : ℝ) / T) + 1 : ℕ) : ℝ) =
            (Nat.floor (t * (N m : ℝ) / T) : ℝ) + 1 := by push_cast; rfl
        rw [show grid m t = Nat.floor (t * (N m : ℝ) / T) from Nat.min_eq_left hcase]
        calc t = (t * (N m : ℝ) / T) * (T / (N m : ℝ)) := by field_simp [hN.ne', hT.ne']
          _ < ((Nat.floor (t * (N m : ℝ) / T) : ℝ) + 1) * (T / (N m : ℝ)) := by
              gcongr; exact Nat.lt_floor_add_one _
          _ = pt m (Nat.floor (t * (N m : ℝ) / T) + 1) := by dsimp [pt]; rw [hcast]
      · have hsucc : grid m t + 1 = N m := by
          rw [show grid m t = N m - 1 from Nat.min_eq_right (le_of_not_ge hcase)]
          exact Nat.sub_add_cancel (hN_pos m)
        rw [hsucc]
        calc t < T := ht.2
          _ = (N m : ℝ) * (T / (N m : ℝ)) := (mul_div_cancel₀ T hN.ne').symm
          _ = pt m (N m) := rfl
  have happrox_slice_ae (m : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
      (fun x ↦ approx m (t, x)) =ᵐ[volume] (v (pt m (grid m t)) : Space n → ℝ) := by
    have hk_mem : grid m t ∈ Finset.range (N m) := Finset.mem_range.mpr (hgrid_lt m ht)
    have hsum_eq (x : Space n) : approx m (t, x) = slice m (grid m t) x := by
      dsimp only [approx]
      rw [Finset.sum_eq_single (grid m t) (fun k _ hkne ↦ ?_) (fun hnot ↦ absurd hk_mem hnot)]
      · simp [indicator_of_mem (ht_mem_Ico m ht)]
      · have hdisj : t ∉ Ico (pt m k) (pt m (k + 1)) := by
          intro hk_in; have ht_in := ht_mem_Ico m ht
          have hN : (0 : ℝ) < (N m : ℝ) := by exact_mod_cast hN_pos m
          rcases lt_or_gt_of_ne hkne with hlt | hgt
          · have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (grid m t : ℝ) := by
              exact_mod_cast Nat.succ_le_of_lt hlt
            have : pt m (k + 1) ≤ pt m (grid m t) := by dsimp [pt]; gcongr
            linarith [hk_in.2, ht_in.1]
          · have hg1 : ((grid m t + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
              exact_mod_cast Nat.succ_le_of_lt hgt
            have : pt m (grid m t + 1) ≤ pt m k := by dsimp [pt]; gcongr
            linarith [ht_in.2, hk_in.1]
        simp [indicator_of_notMem hdisj]
    filter_upwards [(Lp.aestronglyMeasurable (v (pt m (grid m t)))).ae_eq_mk] with x hx
    rw [hsum_eq x, hx]
  have hslice_dist (m : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
      eLpNorm (fun x ↦ approx m (t, x) - (v t : Space n → ℝ) x) 2 volume ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1)) := by
    have hae : (fun x ↦ approx m (t, x) - (v t : Space n → ℝ) x) =ᵐ[volume]
        (v (pt m (grid m t)) - v t : L2Space n) := by
      filter_upwards [happrox_slice_ae m ht, Lp.coeFn_sub (v (pt m (grid m t))) (v t)] with x h1 h2
      rw [h1, h2, Pi.sub_apply]
    rw [eLpNorm_congr_ae hae, ← Lp.eNorm_def, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have ht_in := ht_mem_Ico m ht
    have hN : (0 : ℝ) < (N m : ℝ) := by exact_mod_cast hN_pos m
    have hcast : ((grid m t + 1 : ℕ) : ℝ) = (grid m t : ℝ) + 1 := by push_cast; rfl
    have habs : |pt m (grid m t) - t| ≤ T / (N m : ℝ) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht_in.1)]
      have h1 : t ≤ pt m (grid m t + 1) := ht_in.2.le
      dsimp [pt] at h1 ⊢; rw [hcast] at h1; nlinarith
    exact hN_uc m _ (hpt_mem m _ (hgrid_lt m ht)) t (Ioo_subset_Icc_self ht) habs
  have hdiff_slice (m : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
      eLpNorm (fun x ↦ approx (m + 1) (t, x) - approx m (t, x)) 2 volume ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
    have hsplit : (fun x ↦ approx (m + 1) (t, x) - approx m (t, x)) =
        (fun x ↦ approx (m + 1) (t, x) - (v t : Space n → ℝ) x) -
          (fun x ↦ approx m (t, x) - (v t : Space n → ℝ) x) := by ext x; simp
    rw [hsplit]
    calc eLpNorm ((fun x ↦ approx (m + 1) (t, x) - (v t : Space n → ℝ) x) -
            (fun x ↦ approx m (t, x) - (v t : Space n → ℝ) x)) 2 volume
        ≤ eLpNorm (fun x ↦ approx (m + 1) (t, x) - (v t : Space n → ℝ) x) 2 volume +
            eLpNorm (fun x ↦ approx m (t, x) - (v t : Space n → ℝ) x) 2 volume :=
          eLpNorm_sub_le one_le_two
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1 + 1)) + ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1)) :=
          add_le_add (hslice_dist (m + 1) ht) (hslice_dist m ht)
      _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1 + 1) + (1 / 2 : ℝ) ^ (m + 1)) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hpow1 : (1 / 2 : ℝ) ^ (m + 1 + 1) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m := by ring
          have hpow2 : (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by ring
          rw [hpow1, hpow2]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]
  have hmemLp0 : MemLp (approx 0) 2 μP := by
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hv.norm
    simp only [norm_norm] at hM₀
    let C₀ : ℝ := max M₀ 0
    have h0 : eLpNorm (fun tx ↦ approx 0 tx - (0 : ℝ × Space n → ℝ) tx) 2 μP ≤
        ENNReal.ofReal (√T * C₀) := by
      refine eLpNorm_two_sub_le_of_slices hT (happrox_meas 0) measurable_zero
        (C := C₀) (le_max_right M₀ 0) fun t ht ↦ ?_
      simp only [Pi.zero_apply, sub_zero]
      rw [eLpNorm_congr_ae (happrox_slice_ae 0 ht), ← Lp.eNorm_def, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal
        ((hM₀ _ (hpt_mem 0 _ (hgrid_lt 0 ht))).trans (le_max_left M₀ 0))
    have hbound : eLpNorm (approx 0) 2 μP ≤ ENNReal.ofReal (√T * C₀) := by
      simpa only [Pi.zero_apply, sub_zero] using h0
    exact lt_of_le_of_lt hbound ENNReal.ofReal_lt_top
  have hmemLp : ∀ m : ℕ, MemLp (approx m) 2 μP := by
    intro m; induction m with
    | zero => exact hmemLp0
    | succ k ih =>
      have hdiff_mem : MemLp (fun tx ↦ approx (k + 1) tx - approx k tx) 2 μP :=
        lt_of_le_of_lt (eLpNorm_two_sub_le_of_slices hT (happrox_meas (k + 1))
          (happrox_meas k) (by positivity) fun t ht ↦ hdiff_slice k ht) ENNReal.ofReal_lt_top
      have hsum_eq : (fun tx ↦ approx (k + 1) tx - approx k tx) + approx k = approx (k + 1) := by
        ext tx; simp
      exact hsum_eq ▸ hdiff_mem.add ih
  let A : ℕ → Lp ℝ 2 μP := fun m ↦ (hmemLp m).toLp (approx m)
  have hA_cauchy : CauchySeq A := by
    refine cauchySeq_of_le_geometric (1 / 2) (√T) (by norm_num) fun m ↦ ?_
    rw [dist_eq_norm, norm_sub_rev, Lp.norm_def]
    have hae : ((A (m + 1) - A m : Lp ℝ 2 μP) : ℝ × Space n → ℝ) =ᵐ[μP]
        fun tx ↦ approx (m + 1) tx - approx m tx := by
      filter_upwards [Lp.coeFn_sub (A (m + 1)) (A m), (hmemLp (m + 1)).coeFn_toLp,
        (hmemLp m).coeFn_toLp] with tx h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    rw [eLpNorm_congr_ae hae]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      (eLpNorm_two_sub_le_of_slices hT (happrox_meas (m + 1)) (happrox_meas m) (by positivity)
        fun t ht ↦ hdiff_slice m ht)
  obtain ⟨Alim, hAlim⟩ := cauchySeq_tendsto_of_complete hA_cauchy
  let F : ℝ × Space n → ℝ := (Lp.aestronglyMeasurable Alim).mk Alim
  have hF_lp : Tendsto (fun m ↦ eLpNorm (approx m - F) 2 μP) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun m ↦ ENNReal.ofReal ‖A m - Alim‖) atTop (𝓝 (ENNReal.ofReal 0)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_iff_norm_sub_tendsto_zero.mp hAlim)
    rw [ENNReal.ofReal_zero] at hnorm
    refine hnorm.congr fun m ↦ ?_
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (A m) Alim, (hmemLp m).coeFn_toLp,
      (Lp.aestronglyMeasurable Alim).ae_eq_mk] with tx h1 h2 h3
    rw [h1, Pi.sub_apply, Pi.sub_apply, h2, h3]
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top two_ne_zero ENNReal.ofNat_ne_top
      hF_lp).exists_seq_tendsto_ae
  refine ⟨F, (Lp.aestronglyMeasurable Alim).stronglyMeasurable_mk.measurable, ?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hns_ae,
    ae_restrict_mem measurableSet_Ioo] with t ht_lim ht
  have hslice_tend : Tendsto (fun i ↦ eLpNorm ((fun x ↦ approx (ns i) (t, x)) -
      (v t : Space n → ℝ)) 2 volume) atTop (𝓝 0) := by
    have h0 : Tendsto (fun i ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (ns i + 1))) atTop
        (𝓝 (ENNReal.ofReal 0)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          ((tendsto_add_atTop_nat 1).comp hns_mono.tendsto_atTop))
    rw [ENNReal.ofReal_zero] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _ ↦ zero_le) (fun i ↦ ?_)
    simpa [Pi.sub_def] using hslice_dist (ns i) ht
  obtain ⟨ms, hms_mono, hms_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top two_ne_zero ENNReal.ofNat_ne_top
      hslice_tend).exists_seq_tendsto_ae
  filter_upwards [ht_lim, hms_ae] with x hx1 hx2
  exact tendsto_nhds_unique (hx1.comp hms_mono.tendsto_atTop) hx2

/-- Joint local `L^p` integrability on `(0, T) × K` for any jointly `AEStronglyMeasurable`
representative of a continuous `H¹(ℝⁿ)`-valued curve. -/
theorem integrableOn_rpow_of_aestronglyMeasurable_ae_eq {n : ℕ} {p T : ℝ}
    (hn : 1 ≤ n) (hp : IsAdmissibleExponent n p)
    {u : ℝ → H1Space n} (hu_cont : ContinuousOn u (Icc 0 T))
    {u_rep : ℝ → Space n → ℝ}
    (hmeas : AEStronglyMeasurable (Function.uncurry u_rep)
      ((volume.restrict (Ioo 0 T)).prod (volume : Measure (Space n))))
    (hae : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      u_rep t =ᵐ[volume] (h1ValueL n (u t) : Space n → ℝ))
    {K : Set (Space n)} (hK : IsCompact K) :
    IntegrableOn (fun tx : ℝ × Space n ↦ |u_rep tx.1 tx.2| ^ p) (Ioo 0 T ×ˢ K)
      (volume.prod volume) := by
  have hp0 : 0 ≤ p := (zero_lt_one.trans hp.one_lt).le
  rw [IntegrableOn, ← Measure.prod_restrict]
  let μT : Measure ℝ := volume.restrict (Ioo 0 T)
  let μK : Measure (Space n) := volume.restrict K
  have hmeas_K : AEStronglyMeasurable (fun tx : ℝ × Space n ↦ |u_rep tx.1 tx.2| ^ p)
      (μT.prod μK) :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr hp0).comp_aestronglyMeasurable
      (hmeas.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_powerNonlinL2 hn hp).comp_continuousOn hu_cont).norm
  simp only [Function.comp_apply, norm_norm] at hM₀
  let M : ℝ := max M₀ 0
  have hfin : HasFiniteIntegral (fun tx : ℝ × Space n ↦ |u_rep tx.1 tx.2| ^ p) (μT.prod μK) := by
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hmeas_K.eNorm]
    have hinner : ∀ᵐ t ∂μT,
        ∫⁻ x : Space n, ‖|u_rep t x| ^ p‖ₑ ∂μK ≤ ENNReal.ofReal (√(volume.real K) * M) := by
      filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht_ae ht
      have hcongr : ∫⁻ x : Space n, ‖|u_rep t x| ^ p‖ₑ ∂μK =
          ∫⁻ x : Space n, ENNReal.ofReal (|h1ValueL n (u t) x| ^ p) ∂μK := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae ht_ae] with x hx
        rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) p), hx]
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_powerNonlin_of_isCompact hn hp (u t) hK)
        (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hMt : ‖powerNonlinL2 n p hn hp (u t)‖ ≤ M :=
        (hM₀ t (Ioo_subset_Icc_self ht)).trans (le_max_left M₀ 0)
      calc ∫ x in K, |h1ValueL n (u t) x| ^ p
          ≤ √(volume.real K) * ‖powerNonlinL2 n p hn hp (u t)‖ :=
            setIntegral_abs_rpow_le hn hp (u t) hK
        _ ≤ √(volume.real K) * M := by gcongr
    calc ∫⁻ t : ℝ, ∫⁻ x : Space n, ‖|u_rep t x| ^ p‖ₑ ∂μK ∂μT
        ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (√(volume.real K) * M) ∂μT := lintegral_mono_ae hinner
      _ = ENNReal.ofReal (√(volume.real K) * M) * μT univ := lintegral_const _
      _ < ⊤ := by
          rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  exact ⟨hmeas_K, hfin⟩

end MeasurableRep

/-! ### Spatial test-function pairing, Green's identity, and strong Duhamel flow -/

section TestPairingAndDuhamel

variable {n : ℕ}

/-- Any continuous compactly supported function on `ℝⁿ` belongs to `L²(ℝⁿ)`. -/
theorem memLp_of_continuous_hasCompactSupport {g : Space n → ℝ}
    (hg_cont : Continuous g) (hg_cpt : HasCompactSupport g) :
    MemLp g 2 (volume : Measure (Space n)) := by
  rw [memLp_two_iff_integrable_sq hg_cont.aestronglyMeasurable]
  exact (hg_cont.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hg_cpt.isCompact fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport hx])

/-- Embed a continuous compactly supported function on `ℝⁿ` into `L²(ℝⁿ)`. -/
@[expose] def toL2OfCompact (g : Space n → ℝ) (hg_cont : Continuous g)
    (hg_cpt : HasCompactSupport g) : L2Space n :=
  (memLp_of_continuous_hasCompactSupport hg_cont hg_cpt).toLp g

private lemma toL2OfCompact_ae_eq {g : Space n → ℝ} (hg_cont : Continuous g)
    (hg_cpt : HasCompactSupport g) :
    (toL2OfCompact g hg_cont hg_cpt : Space n → ℝ) =ᵐ[volume] g := by
  dsimp only [toL2OfCompact]
  exact (memLp_of_continuous_hasCompactSupport hg_cont hg_cpt).coeFn_toLp

/-- Inner product in `L²(ℝⁿ)` against `toL2OfCompact g`. -/
theorem inner_toL2OfCompact (f : L2Space n) {g : Space n → ℝ}
    (hg_cont : Continuous g) (hg_cpt : HasCompactSupport g) :
    ⟪f, toL2OfCompact g hg_cont hg_cpt⟫_ℝ = ∫ x : Space n, f x * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [toL2OfCompact_ae_eq hg_cont hg_cpt] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma inner_weakLaplacianL_toL2OfCompact (v : H2Space n) {g : Space n → ℝ}
    (hg_cd : ContDiff ℝ 2 g) (hg_cpt : HasCompactSupport g) :
    ⟪weakLaplacianL n v, toL2OfCompact g hg_cd.continuous hg_cpt⟫_ℝ =
      ⟪h2ToL2L n v, toL2OfCompact (Δ g) hg_cd.continuous_laplacian hg_cpt.laplacian⟫_ℝ := by
  have h_test (φ : 𝓓((⊤ : Opens (Space n)), ℝ)) :
      ⟪weakLaplacianL n (h2OfTest n φ), toL2OfCompact g hg_cd.continuous hg_cpt⟫_ℝ =
        ⟪h2ToL2L n (h2OfTest n φ),
          toL2OfCompact (Δ g) hg_cd.continuous_laplacian hg_cpt.laplacian⟫_ℝ := by
    rw [inner_toL2OfCompact, inner_toL2OfCompact]
    have hL : ∫ x : Space n, weakLaplacianL n (h2OfTest n φ) x * g x =
        ∫ x : Space n, g x * Δ (φ : Space n → ℝ) x :=
      integral_congr_ae (by filter_upwards [weakLaplacianL_h2OfTest_ae_eq φ] with x hx; rw [hx,
        mul_comm])
    have hR : ∫ x : Space n, h2ToL2L n (h2OfTest n φ) x * Δ g x =
        ∫ x : Space n, (φ : Space n → ℝ) x * Δ g x :=
      integral_congr_ae (by filter_upwards [h2ToL2L_h2OfTest_ae_eq φ] with x hx; rw [hx])
    rw [hL, hR]
    have h1 := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian
      (μ := (volume : Measure (Space n))) (φ.contDiff.of_le (by norm_num))
      (hg_cd.of_le (by norm_num)) hg_cpt
    have h2 := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian
      (μ := (volume : Measure (Space n))) hg_cd (φ.contDiff.of_le (by norm_num))
      φ.hasCompactSupport
    have hgrad_symm : ∫ x : Space n, ⟪∇ (φ : Space n → ℝ) x, ∇ g x⟫_ℝ =
        ∫ x : Space n, ⟪∇ g x, ∇ (φ : Space n → ℝ) x⟫_ℝ :=
      integral_congr_ae (.of_forall fun x ↦ real_inner_comm _ _)
    linarith [h1, h2, hgrad_symm]
  refine (denseRange_h2OfTest n).induction_on v ?_ h_test
  exact isClosed_eq ((weakLaplacianL n).continuous.inner continuous_const)
    ((h2ToL2L n).continuous.inner continuous_const)

/-- Continuity of a spatial slice `x ↦ F t x` from joint continuity of `Function.uncurry F`. -/
theorem continuous_slice_of_uncurry {F : ℝ → Space n → ℝ}
    (hF : Continuous (Function.uncurry F)) (t : ℝ) : Continuous (F t) :=
  hF.comp ((continuous_const (y := t)).prodMk continuous_id)

/-- Compact support of a spatial slice `x ↦ F t x` from compact support of `Function.uncurry F`. -/
theorem hasCompactSupport_slice_of_uncurry {F : ℝ → Space n → ℝ}
    (hF : HasCompactSupport (Function.uncurry F)) (t : ℝ) : HasCompactSupport (F t) :=
  hasCompactSupport_uncurry_slice hF t

private lemma hasDerivAt_slice_left {g : ℝ × Space n → ℝ} {t : ℝ} {x : Space n}
    (hg : DifferentiableAt ℝ g (t, x)) :
    HasDerivAt (fun s ↦ g (s, x)) (fderiv ℝ g (t, x) (1, 0)) t := by
  have hL : HasFDerivAt (fun s : ℝ ↦ (s, x)) (ContinuousLinearMap.inl ℝ ℝ (Space n)) t := by
    simpa [add_comm] using
      ((ContinuousLinearMap.inl ℝ ℝ (Space n)).hasFDerivAt.const_add ((0 : ℝ), x))
  simpa [Function.comp_def] using (hg.hasFDerivAt.comp t hL).hasDerivAt

private lemma hasDerivAt_toL2OfCompact_slice
    (G G' : ℝ → Space n → ℝ) {K : Set (Space n)} (hK : IsCompact K)
    (hG_supp : ∀ τ x, x ∉ K → G τ x = 0)
    (hG'_supp : ∀ τ x, x ∉ K → G' τ x = 0)
    (hG_cont : ∀ τ, Continuous (G τ))
    (hG_cpt : ∀ τ, HasCompactSupport (G τ))
    (hG'_cont : Continuous (Function.uncurry G'))
    (hG'_cpt : ∀ τ, HasCompactSupport (G' τ))
    (hderiv : ∀ τ x, HasDerivAt (fun ρ ↦ G ρ x) (G' τ x) τ) (t : ℝ) :
    HasDerivAt (fun τ ↦ toL2OfCompact (G τ) (hG_cont τ) (hG_cpt τ))
      (toL2OfCompact (G' t) (continuous_slice_of_uncurry hG'_cont t) (hG'_cpt t)) t := by
  let Φ : ℝ → L2Space n := fun τ ↦ toL2OfCompact (G τ) (hG_cont τ) (hG_cpt τ)
  let Φ' : L2Space n :=
    toL2OfCompact (G' t) (continuous_slice_of_uncurry hG'_cont t) (hG'_cpt t)
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  rw [Metric.eventually_nhds_iff]
  have huc := ((isCompact_Icc (a := t - 1) (b := t + 1)).prod hK).uniformContinuousOn_of_continuous
    hG'_cont.continuousOn
  let η : ℝ := ε / (√(volume.real K) + 1)
  have hη_pos : 0 < η := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp huc η hη_pos
  refine ⟨min 1 δ₁, lt_min zero_lt_one hδ₁_pos, fun h hh ↦ ?_⟩
  rw [dist_zero_right, Real.norm_eq_abs] at hh
  have hh1 : |h| < 1 := hh.trans_le (min_le_left _ _)
  have hhδ : |h| < δ₁ := hh.trans_le (min_le_right _ _)
  have hpt_bound (x : Space n) : |G (t + h) x - G t x - h * G' t x| ≤ η * |h| := by
    by_cases hxK : x ∈ K
    · have hsub_deriv : ∀ ρ ∈ [[t, t + h]],
          HasDerivAt (fun s ↦ G s x - s * G' t x) (G' ρ x - G' t x) ρ := fun ρ _ ↦ by
        convert (hderiv ρ x).sub ((hasDerivAt_id ρ).mul_const (G' t x)) using 1
        · ext s; simp
        · ring
      have hrho_bound : ∀ ρ ∈ [[t, t + h]], ‖G' ρ x - G' t x‖ ≤ η := by
        intro ρ hρ
        have hρ_sub : |ρ - t| ≤ |h| := by
          rcases le_total 0 h with hh0 | hh0
          · rw [uIcc_of_le (by linarith)] at hρ
            rw [abs_of_nonneg (sub_nonneg.mpr hρ.1), abs_of_nonneg hh0]; linarith [hρ.2]
          · rw [uIcc_of_ge (by linarith)] at hρ
            rw [abs_of_nonpos (sub_nonpos.mpr hρ.2), abs_of_nonpos hh0]; linarith [hρ.1]
        have hρ_mem : ρ ∈ Icc (t - 1) (t + 1) := by
          have := abs_le.mp (hρ_sub.trans hh1.le); exact ⟨by linarith, by linarith⟩
        have hpd : dist (ρ, x) (t, x) < δ₁ := by
          rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
          exact hρ_sub.trans_lt hhδ
        have hlt := hδ₁ (ρ, x) ⟨hρ_mem, hxK⟩ (t, x) ⟨⟨by linarith, by linarith⟩, hxK⟩ hpd
        simpa only [Function.uncurry_apply_pair, Real.dist_eq, Real.norm_eq_abs] using hlt.le
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun ρ hρ ↦ (hsub_deriv ρ hρ).hasDerivWithinAt) hrho_bound (convex_uIcc t (t + h))
        left_mem_uIcc right_mem_uIcc
      simp only [Real.norm_eq_abs, add_sub_cancel_left] at hmvt
      have heq : G (t + h) x - (t + h) * G' t x - (G t x - t * G' t x) =
          G (t + h) x - G t x - h * G' t x := by ring
      rwa [heq] at hmvt
    · rw [hG_supp (t + h) x hxK, hG_supp t x hxK, hG'_supp t x hxK]
      simp only [sub_self, mul_zero, abs_zero]; positivity
  have hae : ((Φ (t + h) - Φ t - h • Φ' : L2Space n) : Space n → ℝ) =ᵐ[volume]
      fun x ↦ G (t + h) x - G t x - h * G' t x := by
    filter_upwards [Lp.coeFn_sub (Φ (t + h) - Φ t) (h • Φ'), Lp.coeFn_sub (Φ (t + h)) (Φ t),
      Lp.coeFn_smul h Φ', toL2OfCompact_ae_eq (hG_cont (t + h)) (hG_cpt (t + h)),
      toL2OfCompact_ae_eq (hG_cont t) (hG_cpt t),
      toL2OfCompact_ae_eq (continuous_slice_of_uncurry hG'_cont t)
        (hG'_cpt t)] with x h1 h2 h3 h4 h5 h6
    dsimp only [Φ, Φ']
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, smul_eq_mul, h4, h5, h6]
  have hK0 : 0 ≤ volume.real K := measureReal_nonneg
  have hsq_le : ‖Φ (t + h) - Φ t - h • Φ'‖ ^ 2 ≤ (√(volume.real K) * (η * |h|)) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hint1 : Integrable (fun x : Space n ↦ ‖(Φ (t + h) - Φ t - h • Φ') x‖ ^ 2) volume :=
      (Lp.memLp _).integrable_norm_pow two_ne_zero
    have hint2 : Integrable (K.indicator fun _ : Space n ↦ (η * |h|) ^ 2) volume :=
      (integrableOn_const (hs := hK.measure_ne_top)).integrable_indicator hK.measurableSet
    calc ∫ x : Space n, ‖(Φ (t + h) - Φ t - h • Φ') x‖ ^ 2
        ≤ ∫ x : Space n, K.indicator (fun _ ↦ (η * |h|) ^ 2) x := by
          refine integral_mono_ae hint1 hint2 ?_
          filter_upwards [hae] with x hx
          rw [Real.norm_eq_abs, hx]
          by_cases hxK : x ∈ K
          · rw [indicator_of_mem hxK]
            exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hpt_bound x)
          · rw [indicator_of_notMem hxK, hG_supp (t + h) x hxK, hG_supp t x hxK, hG'_supp t x hxK]
            simp
      _ = volume.real K * (η * |h|) ^ 2 := by
          rw [integral_indicator hK.measurableSet, setIntegral_const, smul_eq_mul]
      _ = (√(volume.real K) * (η * |h|)) ^ 2 := by
          rw [mul_pow (√(volume.real K)), Real.sq_sqrt hK0]
  have hnorm_le : ‖Φ (t + h) - Φ t - h • Φ'‖ ≤ √(volume.real K) * (η * |h|) :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le
  rw [Real.norm_eq_abs]
  calc ‖Φ (t + h) - Φ t - h • Φ'‖ ≤ √(volume.real K) * (η * |h|) := hnorm_le
    _ = (√(volume.real K) * η) * |h| := by ring
    _ ≤ ε * |h| := by
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg h)
        dsimp only [η]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [Real.sqrt_nonneg (volume.real K)]

/-- Time slice `x ↦ ψ(t, x)` of a weak test function viewed in `L²(ℝⁿ)`. -/
@[expose] def weakTestL2 {T : ℝ} (ψ : ℝ × Space n → ℝ) (hψ : IsWeakTestFun n T ψ) (t : ℝ) :
    L2Space n :=
  toL2OfCompact (fun x ↦ ψ (t, x)) (hψ.1.continuous.comp (continuous_const.prodMk continuous_id))
    (hasCompactSupport_uncurry_slice hψ.2.1 t)

/-- Time derivative slice `x ↦ ∂_t ψ(t, x)` of a weak test function viewed in `L²(ℝⁿ)`. -/
@[expose] def weakTestDtL2 {T : ℝ} (ψ : ℝ × Space n → ℝ) (hψ : IsWeakTestFun n T ψ) (t : ℝ) :
    L2Space n :=
  toL2OfCompact (@weakTestDt n ψ t)
    (continuous_slice_of_uncurry hψ.continuous_weakTestDt t)
    (hasCompactSupport_slice_of_uncurry hψ.hasCompactSupport_weakTestDt t)

/-- Second time derivative slice `x ↦ ∂_{tt} ψ(t, x)` viewed in `L²(ℝⁿ)`. -/
@[expose] def weakTestDttL2 {T : ℝ} (ψ : ℝ × Space n → ℝ) (hψ : IsWeakTestFun n T ψ) (t : ℝ) :
    L2Space n :=
  toL2OfCompact (@weakTestDtt n ψ t)
    (continuous_slice_of_uncurry hψ.continuous_weakTestDtt t)
    (hasCompactSupport_slice_of_uncurry hψ.hasCompactSupport_weakTestDtt t)

/-- Spatial Laplacian slice `x ↦ Δ_x ψ(t, x)` viewed in `L²(ℝⁿ)`. -/
@[expose] def weakTestLapL2 {T : ℝ} (ψ : ℝ × Space n → ℝ) (hψ : IsWeakTestFun n T ψ) (t : ℝ) :
    L2Space n :=
  toL2OfCompact (@weakTestLap n ψ t)
    (continuous_slice_of_uncurry hψ.continuous_weakTestLap t)
    (hasCompactSupport_slice_of_uncurry hψ.hasCompactSupport_weakTestLap t)

/-- Mixed derivative slice `x ↦ Δ_x ∂_t ψ(t, x)` viewed in `L²(ℝⁿ)`. -/
@[expose] def weakTestLapDtL2 {T : ℝ} (ψ : ℝ × Space n → ℝ) (hψ : IsWeakTestFun n T ψ) (t : ℝ) :
    L2Space n :=
  toL2OfCompact (@weakTestLapDt n ψ t)
    (continuous_slice_of_uncurry hψ.continuous_weakTestLapDt t)
    (hasCompactSupport_slice_of_uncurry hψ.hasCompactSupport_weakTestLapDt t)

/-- Spatial weak differential operator pairing against `ψ` at time `t`. -/
@[expose] def weakTestPairing {T : ℝ} (β : ℝ) (ψ : ℝ × Space n → ℝ) (hψ : IsWeakTestFun n T ψ)
    (t : ℝ) (f : L2Space n) : ℝ :=
  ⟪f, weakTestDttL2 ψ hψ t⟫_ℝ + (1 + t) ^ (-β) * ⟪f, weakTestLapDtL2 ψ hψ t⟫_ℝ -
    ⟪f, weakTestLapL2 ψ hψ t⟫_ℝ - β * (1 + t) ^ (-(β + 1)) * ⟪f, weakTestLapL2 ψ hψ t⟫_ℝ

/-- Unfolding lemma for `weakTestPairing`. -/
theorem weakTestPairing_def {T : ℝ} (β : ℝ) (ψ : ℝ × Space n → ℝ) (hψ : IsWeakTestFun n T ψ)
    (t : ℝ) (f : L2Space n) :
    weakTestPairing β ψ hψ t f =
      ⟪f, weakTestDttL2 ψ hψ t⟫_ℝ + (1 + t) ^ (-β) * ⟪f, weakTestLapDtL2 ψ hψ t⟫_ℝ -
        ⟪f, weakTestLapL2 ψ hψ t⟫_ℝ - β * (1 + t) ^ (-(β + 1)) * ⟪f, weakTestLapL2 ψ hψ t⟫_ℝ :=
  rfl

/-- Inner product with `weakTestL2` as a spatial integral. -/
theorem inner_weakTestL2 (f : L2Space n) {T : ℝ} {ψ : ℝ × Space n → ℝ}
    (hψ : IsWeakTestFun n T ψ) (t : ℝ) :
    ⟪f, weakTestL2 ψ hψ t⟫_ℝ = ∫ x : Space n, f x * ψ (t, x) := inner_toL2OfCompact f _ _

/-- Inner product with `weakTestDtL2` as a spatial integral. -/
theorem inner_weakTestDtL2 (f : L2Space n) {T : ℝ} {ψ : ℝ × Space n → ℝ}
    (hψ : IsWeakTestFun n T ψ) (t : ℝ) :
    ⟪f, weakTestDtL2 ψ hψ t⟫_ℝ = ∫ x : Space n, f x * @weakTestDt n ψ t x :=
      inner_toL2OfCompact f _ _

/-- Inner product with `weakTestLapL2` as a spatial integral. -/
theorem inner_weakTestLapL2 (f : L2Space n) {T : ℝ} {ψ : ℝ × Space n → ℝ}
    (hψ : IsWeakTestFun n T ψ) (t : ℝ) :
    ⟪f, weakTestLapL2 ψ hψ t⟫_ℝ = ∫ x : Space n, f x * @weakTestLap n ψ t x :=
  inner_toL2OfCompact f _ _

/-- Symmetry of the weak Laplacian against `weakTestL2` in `L²(ℝⁿ)`. -/
theorem inner_weakLaplacianL_weakTestL2 (v : H2Space n) {T : ℝ} {ψ : ℝ × Space n → ℝ}
    (hψ : IsWeakTestFun n T ψ) (t : ℝ) :
    ⟪weakLaplacianL n v, weakTestL2 ψ hψ t⟫_ℝ = ⟪h2ToL2L n v, weakTestLapL2 ψ hψ t⟫_ℝ :=
  inner_weakLaplacianL_toL2OfCompact v
    ((hψ.1.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)) _

/-- Strong `L²(ℝⁿ)` time derivative of `weakTestL2`. -/
theorem hasDerivAt_weakTestL2 {T : ℝ} {ψ : ℝ × Space n → ℝ} (hψ : IsWeakTestFun n T ψ)
    (t : ℝ) : HasDerivAt (weakTestL2 ψ hψ) (weakTestDtL2 ψ hψ t) t := by
  let K : Set (Space n) := Prod.snd '' tsupport ψ
  have hsupp {G : ℝ × Space n → ℝ} (hG : ∀ p, p ∉ tsupport ψ → G p = 0) (τ : ℝ) (x : Space n)
      (hx : x ∉ K) : G (τ, x) = 0 := hG (τ, x) fun hp ↦ hx ⟨(τ, x), hp, rfl⟩
  exact hasDerivAt_toL2OfCompact_slice (fun τ x ↦ ψ (τ, x)) (@weakTestDt n ψ)
    (hψ.2.1.isCompact.image continuous_snd)
    (hsupp fun _ hp ↦ image_eq_zero_of_notMem_tsupport hp)
    (hsupp (G := Function.uncurry (@weakTestDt n ψ)) fun p hp ↦ by
      change @weakTestDt n ψ p.1 p.2 = 0
      rw [weakTestDt_eq_fderiv (hψ.1.of_le (by norm_num)) p.1 p.2,
        fderiv_of_notMem_tsupport ℝ hp]; simp)
    _ _ hψ.continuous_weakTestDt _
    (fun τ x ↦ (hasDerivAt_slice_left (hψ.1.differentiable (by decide) (τ, x))).congr_deriv
      (weakTestDt_eq_fderiv (hψ.1.of_le (by norm_num)) τ x).symm) t

/-- Strong `L²(ℝⁿ)` time derivative of `weakTestDtL2`. -/
theorem hasDerivAt_weakTestDtL2 {T : ℝ} {ψ : ℝ × Space n → ℝ} (hψ : IsWeakTestFun n T ψ)
    (t : ℝ) : HasDerivAt (weakTestDtL2 ψ hψ) (weakTestDttL2 ψ hψ t) t := by
  let K : Set (Space n) := Prod.snd '' tsupport ψ
  have hsupp {G : ℝ × Space n → ℝ} (hG : ∀ p, p ∉ tsupport ψ → G p = 0) (τ : ℝ) (x : Space n)
      (hx : x ∉ K) : G (τ, x) = 0 := hG (τ, x) fun hp ↦ hx ⟨(τ, x), hp, rfl⟩
  exact hasDerivAt_toL2OfCompact_slice (@weakTestDt n ψ) (@weakTestDtt n ψ)
    (hψ.2.1.isCompact.image continuous_snd)
    (hsupp (G := Function.uncurry (@weakTestDt n ψ)) fun p hp ↦ by
      change @weakTestDt n ψ p.1 p.2 = 0
      rw [weakTestDt_eq_fderiv (hψ.1.of_le (by norm_num)) p.1 p.2,
        fderiv_of_notMem_tsupport ℝ hp]; simp)
    (hsupp fun p hp ↦ by
      have h0 : ψ =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.1 hp
      have hid : iteratedFDeriv ℝ 2 ψ p = 0 := by rw [(h0.iteratedFDeriv ℝ 2).eq_of_nhds]; simp
      change @weakTestDtt n ψ p.1 p.2 = 0
      rw [weakTestDtt_eq_iteratedFDeriv (hψ.1.of_le (by norm_num)) p.1 p.2, hid]; simp)
    _ _ hψ.continuous_weakTestDtt _
    (fun τ x ↦ by
      have hdt : (fun ρ ↦ @weakTestDt n ψ ρ x) = fun ρ ↦ fderiv ℝ ψ (ρ, x) (1, 0) := by
        ext ρ; exact weakTestDt_eq_fderiv (hψ.1.of_le (by norm_num)) ρ x
      have hg : ContDiff ℝ 1 (fun p : ℝ × Space n ↦ fderiv ℝ ψ p (1, 0)) :=
        (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Space n))).contDiff.comp
          (hψ.1.fderiv_right (by norm_num))
      have hd := hasDerivAt_slice_left (hg.differentiable one_ne_zero (τ, x))
      rw [hdt]; refine hd.congr_deriv ?_
      have hd_eq : deriv (fun ρ ↦ @weakTestDt n ψ ρ x) τ = @weakTestDtt n ψ τ x := by
        rw [weakTestDtt_def, iteratedDeriv_succ, iteratedDeriv_one]; rfl
      rw [← hd_eq, hdt]; exact hd.deriv.symm) t

/-- Strong `L²(ℝⁿ)` time derivative of `weakTestLapL2`. -/
theorem hasDerivAt_weakTestLapL2 {T : ℝ} {ψ : ℝ × Space n → ℝ} (hψ : IsWeakTestFun n T ψ)
    (t : ℝ) : HasDerivAt (weakTestLapL2 ψ hψ) (weakTestLapDtL2 ψ hψ t) t := by
  let K : Set (Space n) := Prod.snd '' tsupport ψ
  have hsupp {G : ℝ × Space n → ℝ} (hG : ∀ p, p ∉ tsupport ψ → G p = 0) (τ : ℝ) (x : Space n)
      (hx : x ∉ K) : G (τ, x) = 0 := hG (τ, x) fun hp ↦ hx ⟨(τ, x), hp, rfl⟩
  exact hasDerivAt_toL2OfCompact_slice (@weakTestLap n ψ) (@weakTestLapDt n ψ)
    (hψ.2.1.isCompact.image continuous_snd)
    (hsupp fun p hp ↦ by
      have h0 : ψ =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.1 hp
      have hid : iteratedFDeriv ℝ 2 ψ p = 0 := by rw [(h0.iteratedFDeriv ℝ 2).eq_of_nhds]; simp
      change @weakTestLap n ψ p.1 p.2 = 0
      rw [weakTestLap_eq_sum_iteratedFDeriv (hψ.1.of_le (by norm_num)) p.1 p.2, hid]; simp)
    (hsupp fun p hp ↦ by
      have h0 : ψ =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.1 hp
      have hfd : (fun q ↦ fderiv ℝ ψ q (1, 0)) =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := by
        filter_upwards [h0.fderiv (𝕜 := ℝ)] with q hq; simp [hq]
      have hid : iteratedFDeriv ℝ 2 (fun q : ℝ × Space n ↦ fderiv ℝ ψ q (1, 0)) p = 0 := by
        rw [(hfd.iteratedFDeriv ℝ 2).eq_of_nhds]; simp
      change @weakTestLapDt n ψ p.1 p.2 = 0
      rw [weakTestLapDt_eq_sum_iteratedFDeriv hψ.1 p.1 p.2, hid]; simp)
    _ _ hψ.continuous_weakTestLapDt
    (fun τ ↦ hasCompactSupport_slice_of_uncurry hψ.hasCompactSupport_weakTestLapDt τ)
    (fun τ x ↦ by
      let b := stdOrthonormalBasis ℝ (Space n)
      have hlap : (fun ρ ↦ @weakTestLap n ψ ρ x) =
          fun ρ ↦ ∑ i, iteratedFDeriv ℝ 2 ψ (ρ, x) ![(0, b i), (0, b i)] := by
        ext ρ; exact weakTestLap_eq_sum_iteratedFDeriv (hψ.1.of_le (by norm_num)) ρ x
      have hterm (i : Fin (Module.finrank ℝ (Space n))) :
          HasDerivAt (fun ρ ↦ iteratedFDeriv ℝ 2 ψ (ρ, x) ![(0, b i), (0, b i)])
            (deriv (fun ρ ↦ iteratedFDeriv ℝ 2 ψ (ρ, x) ![(0, b i), (0, b i)]) τ) τ := by
        have h1 : ContDiff ℝ 1 (fun p : ℝ × Space n ↦
            iteratedFDeriv ℝ 2 ψ p ![(0, b i), (0, b i)]) :=
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝ × Space n) ℝ
            ![(0, b i), (0, b i)]).contDiff.comp (hψ.1.iteratedFDeriv_right (m := 1) le_rfl)
        have hd := ((h1.differentiable one_ne_zero (τ, x)).comp τ
          (differentiableAt_id.prodMk (differentiableAt_const x))).hasDerivAt
        exact hd.deriv ▸ hd
      have hd_eq : ∑ i, deriv (fun ρ ↦ iteratedFDeriv ℝ 2 ψ (ρ, x) ![(0, b i), (0, b i)]) τ =
          @weakTestLapDt n ψ τ x := by
        rw [weakTestLapDt_eq_deriv_weakTestLap hψ.1 τ x, hlap,
          deriv_fun_sum fun i _ ↦ (hterm i).differentiableAt]
      rw [hlap, ← hd_eq]; exact HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i) t

/-- Continuity of `t ↦ weakTestDttL2 ψ hψ t` in `L²(ℝⁿ)`. -/
theorem continuous_weakTestDttL2 {T : ℝ} {ψ : ℝ × Space n → ℝ} (hψ : IsWeakTestFun n T ψ) :
    Continuous (weakTestDttL2 ψ hψ) := by
  refine continuous_iff_continuousAt.mpr fun (t : ℝ) ↦ ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  let K : Set (Space n) := Prod.snd '' tsupport ψ
  have hK : IsCompact K := hψ.2.1.isCompact.image continuous_snd
  have huc := ((isCompact_Icc (a := t - 1) (b := t + 1)).prod hK).uniformContinuousOn_of_continuous
    hψ.continuous_weakTestDtt.continuousOn
  rw [Metric.tendsto_nhds]; intro ε hε
  let η : ℝ := ε / (√(volume.real K) + 1)
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  rw [Metric.eventually_nhds_iff]
  refine ⟨min 1 δ, lt_min zero_lt_one hδ, fun (τ : ℝ) hτ ↦ ?_⟩
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
  have hτ1 : |τ - t| < 1 := by simpa only [Real.dist_eq] using hτ.trans_le (min_le_left _ _)
  have hτδ : dist τ t < δ := hτ.trans_le (min_le_right _ _)
  have hae : ((weakTestDttL2 ψ hψ τ - weakTestDttL2 ψ hψ t : L2Space n) : Space n → ℝ) =ᵐ[volume]
      fun x ↦ @weakTestDtt n ψ τ x - @weakTestDtt n ψ t x := by
    filter_upwards [Lp.coeFn_sub (weakTestDttL2 ψ hψ τ) (weakTestDttL2 ψ hψ t),
      toL2OfCompact_ae_eq _ _, toL2OfCompact_ae_eq _ _] with x h1 h2 h3
    rw [h1, Pi.sub_apply]
    dsimp only [weakTestDttL2]
    rw [h2, h3]
  have hK0 : 0 ≤ volume.real K := measureReal_nonneg
  have hsq : ‖weakTestDttL2 ψ hψ τ - weakTestDttL2 ψ hψ t‖ ^ 2 ≤ (√(volume.real K) * η) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hint1 : Integrable (fun x : Space n ↦
      ‖(weakTestDttL2 ψ hψ τ - weakTestDttL2 ψ hψ t) x‖ ^ 2)
        volume := (Lp.memLp _).integrable_norm_pow two_ne_zero
    have hint2 : Integrable (K.indicator fun _ : Space n ↦ η ^ 2) volume :=
      (integrableOn_const (hs := hK.measure_ne_top)).integrable_indicator hK.measurableSet
    calc ∫ x : Space n, ‖(weakTestDttL2 ψ hψ τ - weakTestDttL2 ψ hψ t) x‖ ^ 2
        ≤ ∫ x : Space n, K.indicator (fun _ ↦ η ^ 2) x := by
          refine integral_mono_ae hint1 hint2 ?_
          filter_upwards [hae] with x hx; rw [Real.norm_eq_abs, hx]
          by_cases hxK : x ∈ K
          · rw [indicator_of_mem hxK]
            have hpd : dist (τ, x) (t, x) < δ := by
              simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hτδ
            have hlt := hδ_uc (τ, x) ⟨⟨by linarith [abs_lt.mp hτ1], by linarith [abs_lt.mp hτ1]⟩,
              hxK⟩ (t, x) ⟨⟨by linarith, by linarith⟩, hxK⟩ hpd
            simp only [Function.uncurry_apply_pair, Real.dist_eq] at hlt
            exact (sq_le_sq₀ (abs_nonneg _) hη.le).mpr hlt.le
          · have hsupp (ρ : ℝ) : @weakTestDtt n ψ ρ x = 0 := by
              have hp : (ρ, x) ∉ tsupport ψ := fun hp ↦ hxK ⟨(ρ, x), hp, rfl⟩
              have h0 : ψ =ᶠ[𝓝 (ρ, x)] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.1 hp
              have hid : iteratedFDeriv ℝ 2 ψ (ρ, x) = 0 := by
                rw [(h0.iteratedFDeriv ℝ 2).eq_of_nhds]; simp
              rw [weakTestDtt_eq_iteratedFDeriv (hψ.1.of_le (by norm_num)) ρ x, hid]; simp
            rw [indicator_of_notMem hxK, hsupp τ, hsupp t]; simp
      _ = volume.real K * η ^ 2 := by
          rw [integral_indicator hK.measurableSet, setIntegral_const, smul_eq_mul]
      _ = (√(volume.real K) * η) ^ 2 := by rw [mul_pow, Real.sq_sqrt hK0]
  have hnorm : ‖weakTestDttL2 ψ hψ τ - weakTestDttL2 ψ hψ t‖ ≤ √(volume.real K) * η :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  calc ‖weakTestDttL2 ψ hψ τ - weakTestDttL2 ψ hψ t‖ ≤ √(volume.real K) * η := hnorm
    _ < ε := by
        dsimp only [η]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [Real.sqrt_nonneg (volume.real K)]

/-- Terminal vanishing of `weakTestL2` at `t = T`. -/
theorem weakTestL2_end {T : ℝ} {ψ : ℝ × Space n → ℝ} (hψ : IsWeakTestFun n T ψ) :
    weakTestL2 ψ hψ T = 0 := by
  dsimp only [weakTestL2]; refine Lp.ext ?_
  filter_upwards [toL2OfCompact_ae_eq _ _, Lp.coeFn_zero ℝ 2 volume] with x hx1 hx2
  rw [hx1, hψ.2.2.1 x, hx2, Pi.zero_apply]

/-- Terminal vanishing of `weakTestDtL2` at `t = T`. -/
theorem weakTestDtL2_end {T : ℝ} {ψ : ℝ × Space n → ℝ} (hψ : IsWeakTestFun n T ψ) :
    weakTestDtL2 ψ hψ T = 0 := by
  dsimp only [weakTestDtL2]; refine Lp.ext ?_
  filter_upwards [toL2OfCompact_ae_eq _ _, Lp.coeFn_zero ℝ 2 volume] with x hx1 hx2
  rw [hx1, weakTestDt_def, hψ.2.2.2 x, hx2, Pi.zero_apply]

/-- Terminal vanishing of `weakTestLapL2` at `t = T`. -/
theorem weakTestLapL2_end {T : ℝ} {ψ : ℝ × Space n → ℝ} (hψ : IsWeakTestFun n T ψ) :
    weakTestLapL2 ψ hψ T = 0 := by
  dsimp only [weakTestLapL2]; refine Lp.ext ?_
  filter_upwards [toL2OfCompact_ae_eq _ _, Lp.coeFn_zero ℝ 2 volume] with x hx1 hx2
  have h0 : (fun y ↦ ψ (T, y)) = 0 := funext hψ.2.2.1
  rw [hx1, weakTestLap_def, h0, hx2, Pi.zero_apply,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp

/-- Existence of an `H²(ℝⁿ)` lift for the Duhamel kernel applied to `w₁ ∈ H²(ℝⁿ)`. -/
theorem exists_strongDuhamel_val (n : ℕ) (β s : ℝ) (w₁ : H2Space n) (t : ℝ)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    ∃ w : H2Space n, h2ToL2L n w = h1ValueL n (duhamelKernel n β t s (h2ToL2L n w₁)) := by
  let f := h1ValueL n (duhamelKernel n β t s (h2ToL2L n w₁))
  let F₁ := (𝓕 (toComplexL2 n (h2ToL2L n w₁)) : L2Spaceℂ n)
  have hmeas : AEStronglyMeasurable (fun ξ : Space n ↦
      (2 * π * ‖ξ‖) ^ 2 * ‖(𝓕 (toComplexL2 n f) : L2Spaceℂ n) ξ‖) volume :=
    ((continuous_const.mul continuous_norm).pow 2).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable (𝓕 (toComplexL2 n f) : L2Spaceℂ n)).norm
  have hmem1 : MemLp (fun ξ : Space n ↦ (2 * π * ‖ξ‖) * ‖F₁ ξ‖) 2 volume := by
    have h := memLp_mul_fourier_h1ValueL (h2ToH1L n w₁); rwa [← h2ToL2L_apply w₁] at h
  refine exists_h2ToL2L_eq_of_memLp_fourier (hmem1.mono' hmeas ?_)
  filter_upwards [fourier_duhamelKernel_eq_of_nonneg β hs hst (h2ToL2L n w₁)] with ξ hξ
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _)), hξ, norm_mul,
    Complex.norm_real, Real.norm_eq_abs]
  set r : ℝ := 2 * π * ‖ξ‖
  have hr : 0 ≤ r := by positivity
  have h1 : |r * odeEntry01 β r t s| ≤ 1 := mul_abs_odeEntry01_le_one β r hs hst
  rw [abs_mul, abs_of_nonneg hr] at h1
  calc r ^ 2 * (|odeEntry01 β r t s| * ‖F₁ ξ‖)
      = (r * (r * |odeEntry01 β r t s|)) * ‖F₁ ξ‖ := by ring
    _ ≤ (r * 1) * ‖F₁ ξ‖ := by gcongr
    _ = r * ‖F₁ ξ‖ := by ring

/-- Existence of an `H²(ℝⁿ)` lift for the Duhamel velocity kernel applied to `w₁ ∈ H²(ℝⁿ)`. -/
theorem exists_strongDuhamelVel_val (n : ℕ) (β s : ℝ) (w₁ : H2Space n) (t : ℝ)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    ∃ wv : H2Space n, h2ToL2L n wv = duhamelKernelVel n β t s (h2ToL2L n w₁) := by
  let f := duhamelKernelVel n β t s (h2ToL2L n w₁)
  let F₁ := (𝓕 (toComplexL2 n (h2ToL2L n w₁)) : L2Spaceℂ n)
  have hmeas : AEStronglyMeasurable (fun ξ : Space n ↦
      (2 * π * ‖ξ‖) ^ 2 * ‖(𝓕 (toComplexL2 n f) : L2Spaceℂ n) ξ‖) volume :=
    ((continuous_const.mul continuous_norm).pow 2).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable (𝓕 (toComplexL2 n f) : L2Spaceℂ n)).norm
  refine exists_h2ToL2L_eq_of_memLp_fourier ((memLp_sq_mul_fourier_h2ToL2L w₁).mono' hmeas ?_)
  filter_upwards [fourier_duhamelKernelVel_eq_of_nonneg β hs hst (h2ToL2L n w₁)] with ξ hξ
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _)), hξ, norm_mul,
    Complex.norm_real, Real.norm_eq_abs]
  set r : ℝ := 2 * π * ‖ξ‖
  have h11 : |odeEntry11 β r t s| ≤ 1 := abs_odeEntry11_le_one β r hs hst
  calc r ^ 2 * (|odeEntry11 β r t s| * ‖F₁ ξ‖)
      = |odeEntry11 β r t s| * (r ^ 2 * ‖F₁ ξ‖) := by ring
    _ ≤ 1 * (r ^ 2 * ‖F₁ ξ‖) := by gcongr
    _ = r ^ 2 * ‖F₁ ξ‖ := one_mul _

/-- `H²(ℝⁿ)`-valued lift of the Duhamel kernel applied to `w₁ ∈ H²(ℝⁿ)`. -/
@[expose] def strongDuhamel (n : ℕ) (β s : ℝ) (w₁ : H2Space n) (t : ℝ) : H2Space n :=
  if h : 0 ≤ s ∧ s ≤ t then (exists_strongDuhamel_val n β s w₁ t h.1 h.2).choose else 0

/-- `H²(ℝⁿ)`-valued lift of the Duhamel velocity kernel applied to `w₁ ∈ H²(ℝⁿ)`. -/
@[expose] def strongDuhamelVel (n : ℕ) (β s : ℝ) (w₁ : H2Space n) (t : ℝ) : H2Space n :=
  if h : 0 ≤ s ∧ s ≤ t then (exists_strongDuhamelVel_val n β s w₁ t h.1 h.2).choose else 0

/-- `L²` image of `strongDuhamel` equals the `H¹` Duhamel kernel for `0 ≤ s ≤ t`. -/
theorem h2ToL2L_strongDuhamel {β s t : ℝ} (w₁ : H2Space n) (hs : 0 ≤ s) (hst : s ≤ t) :
    h2ToL2L n (strongDuhamel n β s w₁ t) =
      h1ValueL n (duhamelKernel n β t s (h2ToL2L n w₁)) := by
  simp only [strongDuhamel, hs, hst, and_self, ↓reduceDIte]
  exact (exists_strongDuhamel_val n β s w₁ t hs hst).choose_spec

/-- `L²` image of `strongDuhamelVel` equals the Duhamel velocity kernel for `0 ≤ s ≤ t`. -/
theorem h2ToL2L_strongDuhamelVel {β s t : ℝ} (w₁ : H2Space n) (hs : 0 ≤ s) (hst : s ≤ t) :
    h2ToL2L n (strongDuhamelVel n β s w₁ t) =
      duhamelKernelVel n β t s (h2ToL2L n w₁) := by
  simp only [strongDuhamelVel, hs, hst, and_self, ↓reduceDIte]
  exact (exists_strongDuhamelVel_val n β s w₁ t hs hst).choose_spec

/-- Right-hand `L²(ℝⁿ)` time derivative of `strongDuhamelVel` solving the damped wave PDE. -/
theorem hasDerivWithinAt_h2ToL2L_strongDuhamelVel {β s t : ℝ} (w₁ : H2Space n)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    HasDerivWithinAt (fun τ ↦ h2ToL2L n (strongDuhamelVel n β s w₁ τ))
      (weakLaplacianL n (strongDuhamel n β s w₁ t) +
        (1 + t) ^ (-β) • weakLaplacianL n (strongDuhamelVel n β s w₁ t)) (Ici s) t := by
  let D : ℝ := max 1 ((1 + (t + 1)) ^ (-β))
  have hD : 0 ≤ D := le_max_of_le_left zero_le_one
  have hd_le {τ : ℝ} (hτ : τ ∈ Icc s (t + 1)) : dampingCoeff β τ ≤ D := by
    rw [dampingCoeff_eq_of_nonneg β (hs.trans hτ.1)]
    rcases le_total 0 (-β) with hβ | hβ
    · exact le_max_of_le_right
        (Real.rpow_le_rpow (by linarith [hs.trans hτ.1]) (by linarith [hτ.2]) hβ)
    · exact le_max_of_le_left
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hs.trans hτ.1]) hβ)
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  suffices h_sq : Tendsto (fun τ ↦ ‖slope (fun ρ ↦ h2ToL2L n (strongDuhamelVel n β s w₁ ρ)) t τ -
      (weakLaplacianL n (strongDuhamel n β s w₁ t) +
        (1 + t) ^ (-β) • weakLaplacianL n (strongDuhamelVel n β s w₁ t))‖ ^ 2)
      (𝓝[Ici s \ {t}] t) (𝓝 0) by
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp h_sq
  refine tendsto_iff_seq_tendsto.2 fun seq hseq ↦ ?_
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp ((hseq.eventually eventually_mem_nhdsWithin).and
    ((tendsto_nhdsWithin_iff.mp hseq).1.eventually (Iio_mem_nhds (lt_add_one t))))
  rw [← tendsto_add_atTop_iff_nat K₀]
  let u : ℕ → ℝ := fun k ↦ seq (k + K₀)
  have hu_mem (k : ℕ) : u k ∈ Icc s (t + 1) :=
    ⟨(hK₀ (k + K₀) (Nat.le_add_left _ _)).1.1, (hK₀ (k + K₀) (Nat.le_add_left _ _)).2.le⟩
  have hu_ne (k : ℕ) : u k ≠ t := (hK₀ (k + K₀) (Nat.le_add_left _ _)).1.2
  have hu_tend : Tendsto u atTop (𝓝[{t}ᶜ] t) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨((tendsto_nhdsWithin_iff.mp hseq).1.comp (tendsto_add_atTop_nat K₀)),
        .of_forall fun k ↦ hu_ne k⟩
  let w' : L2Space n := weakLaplacianL n (strongDuhamel n β s w₁ t) +
    (1 + t) ^ (-β) • weakLaplacianL n (strongDuhamelVel n β s w₁ t)
  let w : ℝ → L2Space n := fun ρ ↦ h2ToL2L n (strongDuhamelVel n β s w₁ ρ)
  have hint_eq : (fun k : ℕ ↦ ‖slope w t (u k) - w'‖ ^ 2) = fun k ↦
      ∫ ξ : Space n, ‖(𝓕 (toComplexL2 n (slope w t (u k) - w')) : L2Spaceℂ n) ξ‖ ^ 2 :=
    funext fun k ↦ by
      rw [← toComplexL2_norm, ← Lp.norm_fourier_eq, ← Lp.integral_norm_sq_eq_norm_sq]
  dsimp only [Function.comp_def]; rw [hint_eq]
  let F : ℕ → Space n → ℝ := fun k ξ ↦
    ‖(𝓕 (toComplexL2 n (slope w t (u k) - w')) : L2Spaceℂ n) ξ‖ ^ 2
  let F₁ : L2Spaceℂ n := 𝓕 (toComplexL2 n (h2ToL2L n w₁))
  let B : ℝ → ℝ := fun r ↦ 2 * (r + r ^ 2 * D)
  let bound : Space n → ℝ := fun ξ ↦ (B (2 * π * ‖ξ‖) * ‖F₁ ξ‖) ^ 2
  have hF_meas (k : ℕ) : AEStronglyMeasurable (F k) volume :=
    ((Lp.memLp _).integrable_norm_pow two_ne_zero).aestronglyMeasurable
  have hB_memLp : MemLp (fun ξ : Space n ↦ B (2 * π * ‖ξ‖) * ‖F₁ ξ‖) 2 volume := by
    have hm1 : MemLp (fun ξ : Space n ↦ (2 * π * ‖ξ‖) * ‖F₁ ξ‖) 2 volume := by
      have h := memLp_mul_fourier_h1ValueL (h2ToH1L n w₁); rwa [← h2ToL2L_apply w₁] at h
    refine ((hm1.add ((memLp_sq_mul_fourier_h2ToL2L w₁).const_mul D)).const_mul 2).ae_eq
      (.of_forall fun ξ ↦ ?_)
    simp only [Pi.add_apply, B]; ring
  let 𝓕ℝ : L2Spaceℂ n →ₗ[ℝ] L2Spaceℂ n :=
    (Lp.fourierTransformₗᵢ (Space n) ℂ).toLinearMap.restrictScalars ℝ
  have hw'_fourier : (⇑(𝓕 (toComplexL2 n w') : L2Spaceℂ n)) =ᵐ[volume]
      fun ξ ↦ ((-(2 * π * ‖ξ‖) ^ 2 * odeEntry01 β (2 * π * ‖ξ‖) t s -
        (2 * π * ‖ξ‖) ^ 2 * dampingCoeff β t * odeEntry11 β (2 * π * ‖ξ‖) t s : ℝ) : ℂ) * F₁ ξ := by
    have hsum : (𝓕 (toComplexL2 n w') : L2Spaceℂ n) =
        (𝓕 (toComplexL2 n (weakLaplacianL n (strongDuhamel n β s w₁ t))) : L2Spaceℂ n) +
          (1 + t) ^ (-β) •
            (𝓕 (toComplexL2 n (weakLaplacianL n (strongDuhamelVel n β s w₁ t))) : L2Spaceℂ n) := by
      change 𝓕ℝ (toComplexL2 n w') = _
      rw [(toComplexL2 n).map_add, (toComplexL2 n).map_smul, 𝓕ℝ.map_add, 𝓕ℝ.map_smul]; rfl
    filter_upwards [Lp.ext_iff.mp hsum,
      Lp.coeFn_add (𝓕 (toComplexL2 n (weakLaplacianL n (strongDuhamel n β s w₁ t))) : L2Spaceℂ n)
        ((1 + t) ^ (-β) •
          (𝓕 (toComplexL2 n (weakLaplacianL n (strongDuhamelVel n β s w₁ t))) : L2Spaceℂ n)),
      Lp.coeFn_smul ((1 + t) ^ (-β))
        (𝓕 (toComplexL2 n (weakLaplacianL n (strongDuhamelVel n β s w₁ t))) : L2Spaceℂ n),
      fourier_ofReal_weakLaplacianL (strongDuhamel n β s w₁ t),
      fourier_ofReal_weakLaplacianL (strongDuhamelVel n β s w₁ t),
      fourier_duhamelKernel_eq_of_nonneg β hs hst (h2ToL2L n w₁),
      fourier_duhamelKernelVel_eq_of_nonneg β hs hst (h2ToL2L n w₁)] with
      ξ g1 g2 g3 g4 g5 g6 g7
    rw [g1, g2, Pi.add_apply, g3, Pi.smul_apply, g4, g5, h2ToL2L_strongDuhamel w₁ hs hst,
      h2ToL2L_strongDuhamelVel w₁ hs hst, g6, g7, Complex.real_smul,
      dampingCoeff_eq_of_nonneg β (hs.trans hst)]
    push_cast; ring
  have h_ae : ∀ᵐ ξ ∂(volume : Measure (Space n)), ∀ k : ℕ,
      (𝓕 (toComplexL2 n (slope w t (u k) - w')) : L2Spaceℂ n) ξ =
        (((u k - t)⁻¹ * (odeEntry11 β (2 * π * ‖ξ‖) (u k) s - odeEntry11 β (2 * π * ‖ξ‖) t s) -
          (-(2 * π * ‖ξ‖) ^ 2 * odeEntry01 β (2 * π * ‖ξ‖) t s -
            (2 * π * ‖ξ‖) ^ 2 * dampingCoeff β t * odeEntry11 β (2 * π * ‖ξ‖) t s) : ℝ) : ℂ) *
          F₁ ξ := by
    rw [ae_all_iff]; intro k
    have hL : (𝓕 (toComplexL2 n (slope w t (u k) - w')) : L2Spaceℂ n) =
        (u k - t)⁻¹ • ((𝓕 (toComplexL2 n (w (u k))) : L2Spaceℂ n) -
          (𝓕 (toComplexL2 n (w t)) : L2Spaceℂ n)) - (𝓕 (toComplexL2 n w') : L2Spaceℂ n) := by
      change 𝓕ℝ (toComplexL2 n (slope w t (u k) - w')) = _
      rw [slope_def_module, (toComplexL2 n).map_sub, (toComplexL2 n).map_smul,
        (toComplexL2 n).map_sub, 𝓕ℝ.map_sub, 𝓕ℝ.map_smul, 𝓕ℝ.map_sub]; rfl
    filter_upwards [Lp.ext_iff.mp hL,
      Lp.coeFn_sub ((u k - t)⁻¹ • ((𝓕 (toComplexL2 n (w (u k))) : L2Spaceℂ n) -
        (𝓕 (toComplexL2 n (w t)) : L2Spaceℂ n))) (𝓕 (toComplexL2 n w') : L2Spaceℂ n),
      Lp.coeFn_smul (u k - t)⁻¹ ((𝓕 (toComplexL2 n (w (u k))) : L2Spaceℂ n) -
        (𝓕 (toComplexL2 n (w t)) : L2Spaceℂ n)),
      Lp.coeFn_sub (𝓕 (toComplexL2 n (w (u k))) : L2Spaceℂ n)
        (𝓕 (toComplexL2 n (w t)) : L2Spaceℂ n),
      fourier_duhamelKernelVel_eq_of_nonneg β hs (hu_mem k).1 (h2ToL2L n w₁),
      fourier_duhamelKernelVel_eq_of_nonneg β hs hst (h2ToL2L n w₁),
      hw'_fourier] with ξ g1 g2 g3 g4 g5 g6 g7
    have hwu : w (u k) = duhamelKernelVel n β (u k) s (h2ToL2L n w₁) :=
      h2ToL2L_strongDuhamelVel w₁ hs (hu_mem k).1
    have hwt : w t = duhamelKernelVel n β t s (h2ToL2L n w₁) :=
      h2ToL2L_strongDuhamelVel w₁ hs hst
    rw [g1, g2, Pi.sub_apply, g3, Pi.smul_apply, g4, Pi.sub_apply, hwu, hwt, g5, g6, g7,
      Complex.real_smul]
    push_cast; ring
  have hF_bound (k : ℕ) : ∀ᵐ ξ ∂(volume : Measure (Space n)), ‖F k ξ‖ ≤ bound ξ := by
    filter_upwards [h_ae] with ξ hξ
    rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [F, bound]; rw [hξ k, norm_mul,
      Complex.norm_real, Real.norm_eq_abs]
    refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) 2
    set r : ℝ := 2 * π * ‖ξ‖
    have hr : 0 ≤ r := by positivity
    let b (τ : ℝ) : ℝ := -(r ^ 2) * odeEntry01 β r τ s - r ^ 2 * dampingCoeff β τ *
      odeEntry11 β r τ s
    have hb_le : ∀ τ ∈ Icc s (t + 1), |b τ| ≤ r + r ^ 2 * D := by
      intro τ hτ
      have h01 : r ^ 2 * |odeEntry01 β r τ s| ≤ r := by
        have h1 := mul_abs_odeEntry01_le_one β r hs hτ.1
        rw [abs_mul, abs_of_nonneg hr] at h1
        calc r ^ 2 * |odeEntry01 β r τ s| = r * (r * |odeEntry01 β r τ s|) := by ring
          _ ≤ r * 1 := mul_le_mul_of_nonneg_left h1 hr
          _ = r := mul_one r
      have h11 := abs_odeEntry11_le_one β r hs hτ.1
      calc |b τ| ≤ |-(r ^ 2) * odeEntry01 β r τ s| +
        |r ^ 2 * dampingCoeff β τ * odeEntry11 β r τ s| :=
            abs_sub _ _
        _ = r ^ 2 * |odeEntry01 β r τ s| + r ^ 2 * (dampingCoeff β τ * |odeEntry11 β r τ s|) := by
            rw [neg_mul, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg r),
              abs_of_nonneg (dampingCoeff_pos β τ).le, mul_assoc]
        _ ≤ r + r ^ 2 * (D * 1) := by gcongr; exact hd_le hτ
        _ = r + r ^ 2 * D := by ring
    have hmvt : |odeEntry11 β r (u k) s - odeEntry11 β r t s| ≤ (r + r ^ 2 * D) * |u k - t| :=
      (convex_Icc s (t + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun ρ _ ↦ (hasDerivAt_odeEntry11 β r s ρ).hasDerivWithinAt)
        (fun ρ hρ ↦ by simpa only [Real.norm_eq_abs] using hb_le ρ hρ)
        ⟨hst, by linarith⟩ (hu_mem k)
    have hne' : |u k - t| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr (hu_ne k))
    have hslope : |(u k - t)⁻¹ * (odeEntry11 β r (u k) s - odeEntry11 β r t s)| ≤ r + r ^ 2 * D :=
      by
      rw [abs_mul, abs_inv]
      calc |u k - t|⁻¹ * |odeEntry11 β r (u k) s - odeEntry11 β r t s|
          ≤ |u k - t|⁻¹ * ((r + r ^ 2 * D) * |u k - t|) :=
            mul_le_mul_of_nonneg_left hmvt (by positivity)
        _ = r + r ^ 2 * D := by field_simp [hne']
    calc |(u k - t)⁻¹ * (odeEntry11 β r (u k) s - odeEntry11 β r t s) - b t|
        ≤ |(u k - t)⁻¹ * (odeEntry11 β r (u k) s - odeEntry11 β r t s)| + |b t| := abs_sub _ _
      _ ≤ (r + r ^ 2 * D) + (r + r ^ 2 * D) := add_le_add hslope (hb_le t ⟨hst, by linarith⟩)
      _ = B r := by dsimp only [B]; ring
  have hF_lim : ∀ᵐ ξ ∂(volume : Measure (Space n)), Tendsto (fun k ↦ F k ξ) atTop (𝓝 0) := by
    filter_upwards [h_ae] with ξ hξ
    have hFeq : (fun k ↦ F k ξ) = fun k ↦
        ‖(((u k - t)⁻¹ * (odeEntry11 β (2 * π * ‖ξ‖) (u k) s - odeEntry11 β (2 * π * ‖ξ‖) t s) -
          (-(2 * π * ‖ξ‖) ^ 2 * odeEntry01 β (2 * π * ‖ξ‖) t s -
            (2 * π * ‖ξ‖) ^ 2 * dampingCoeff β t * odeEntry11 β (2 * π * ‖ξ‖) t s) : ℝ) : ℂ) *
          F₁ ξ‖ ^ 2 := funext fun k ↦ by dsimp only [F]; rw [hξ k]
    rw [hFeq]; set r : ℝ := 2 * π * ‖ξ‖
    have hd := (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_odeEntry11 β r s t)).comp hu_tend
    have hlim' := hd.sub_const
      (-(r ^ 2) * odeEntry01 β r t s - r ^ 2 * dampingCoeff β t * odeEntry11 β r t s)
    rw [sub_self] at hlim'
    have hlim : Tendsto (fun k ↦
        (u k - t)⁻¹ * (odeEntry11 β r (u k) s - odeEntry11 β r t s) -
          (-(r ^ 2) * odeEntry01 β r t s - r ^ 2 * dampingCoeff β t * odeEntry11 β r t s))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, slope_def_field, div_eq_inv_mul] using hlim'
    have hsum := ((Complex.continuous_ofReal.tendsto 0).comp hlim).mul_const (F₁ ξ)
    simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul, norm_zero,
      zero_pow two_ne_zero] using (hsum.norm).pow 2
  simpa only [integral_zero] using
    tendsto_integral_of_dominated_convergence bound hF_meas hB_memLp.integrable_sq hF_bound hF_lim

end TestPairingAndDuhamel

end Papers.arxiv_2111_01433
