module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helge Knutsen, "Daubechies' time-frequency
   localization operator on Cantor type sets II", arXiv:2104.10976v1,
   https://arxiv.org/abs/2104.10976v1, DOI: https://doi.org/10.1016/j.jfa.2022.109412. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Group.Pointwise
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.IntermediateValue

/-!
# Gamma Probability Densities and Antitone Layer-Cake Comparison

This module formalizes the real-analytic and measure-theoretic foundations for Helge Knutsen,
"Daubechies' time-frequency localization operator on Cantor type sets II" (`arXiv:2104.10976`),
entirely under standard Lean axioms:

1. Gamma probability densities $f_k(r) = \frac{r^k}{k!} e^{-r}$, monotonicity, symmetry
   inequality $f_k(k - t) \le f_k(k + t)$, improper tail integrals, and the optimal localization
   ball bound $\int_S f_k(r)\,dr \le 1 - e^{-|S|}$.
2. A layer-cake comparison lemma for antitone nonnegative weights against cumulative Lebesgue
   measure.
-/

open MeasureTheory Filter Topology
open scoped Pointwise

namespace Papers.arxiv_2104_10976

public section

/-! ### 1. Gamma Probability Density and Optimal Localization Ball -/

/-- The `k`-th Gamma probability density `f_k(r) = (r ^ k / k!) * exp (-r)`. -/
noncomputable def gammaDensity (k : ℕ) (r : ℝ) : ℝ :=
  r ^ k / (k.factorial : ℝ) * Real.exp (-r)

theorem gammaDensity_def :
    gammaDensity = fun (k : ℕ) (r : ℝ) ↦ r ^ k / (k.factorial : ℝ) * Real.exp (-r) := by rfl

@[simp]
theorem gammaDensity_apply (k : ℕ) (r : ℝ) :
    gammaDensity k r = r ^ k / (k.factorial : ℝ) * Real.exp (-r) := by rfl

theorem gammaDensity_zero (r : ℝ) : gammaDensity 0 r = Real.exp (-r) := by simp

theorem gammaDensity_nonneg (k : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ gammaDensity k r := by
  rw [gammaDensity_apply]; positivity

theorem gammaDensity_pos (k : ℕ) {r : ℝ} (hr : 0 < r) : 0 < gammaDensity k r := by
  rw [gammaDensity_apply]; positivity

theorem continuous_gammaDensity (k : ℕ) : Continuous (gammaDensity k) := by
  rw [gammaDensity_def]; fun_prop

theorem hasDerivAt_gammaDensity_succ (k : ℕ) (r : ℝ) :
    HasDerivAt (gammaDensity (k + 1)) (gammaDensity k r - gammaDensity (k + 1) r) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (k + 1) / ((k + 1).factorial : ℝ))
      (((k + 1 : ℕ) : ℝ) * r ^ k / ((k + 1).factorial : ℝ)) r :=
    (hasDerivAt_pow (k + 1) r).div_const _
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-r)) r := by
    simpa using (hasDerivAt_neg r).exp
  rw [gammaDensity_def]
  refine (h1.mul h2).congr_deriv ?_
  simp only [Nat.factorial_succ, Nat.cast_mul]
  have hfac : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  field_simp [hfac]; ring

private lemma gammaDensity_sub_succ (m : ℕ) (r : ℝ) :
    gammaDensity m r - gammaDensity (m + 1) r =
      (((m + 1 : ℕ) : ℝ) - r) * r ^ m / (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) *
        Real.exp (-r) := by
  simp only [gammaDensity_apply, Nat.factorial_succ, Nat.cast_mul]
  have h1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have h2 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [h1, h2]; ring

theorem strictMonoOn_gammaDensity_Icc {k : ℕ} (hk : 1 ≤ k) :
    StrictMonoOn (gammaDensity k) (Set.Icc 0 (k : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 _) (continuous_gammaDensity _).continuousOn ?_
  intro r hr
  rw [interior_Icc] at hr
  rw [(hasDerivAt_gammaDensity_succ m r).deriv, gammaDensity_sub_succ]
  have hr0 : 0 < r := hr.1
  have hsub : 0 < ((m + 1 : ℕ) : ℝ) - r := sub_pos.mpr hr.2
  positivity

theorem monotoneOn_gammaDensity_Icc (k : ℕ) :
    MonotoneOn (gammaDensity k) (Set.Icc 0 (k : ℝ)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · intro a ha b hb _
    have ha0 : a = 0 := le_antisymm (by simpa using ha.2) ha.1
    have hb0 : b = 0 := le_antisymm (by simpa using hb.2) hb.1
    rw [ha0, hb0]
  · exact (strictMonoOn_gammaDensity_Icc hk).monotoneOn

theorem strictAntiOn_gammaDensity_Ici (k : ℕ) :
    StrictAntiOn (gammaDensity k) (Set.Ici (k : ℝ)) := by
  rcases k with _ | m
  · simp only [Nat.cast_zero]
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) (continuous_gammaDensity 0).continuousOn ?_
    intro r _
    have hd : HasDerivAt (gammaDensity 0) (-Real.exp (-r)) r := by
      have h0 : gammaDensity 0 = fun x : ℝ ↦ Real.exp (-x) := funext gammaDensity_zero
      rw [h0]; simpa using (hasDerivAt_neg r).exp
    rw [hd.deriv]; exact neg_lt_zero.mpr (Real.exp_pos _)
  · refine strictAntiOn_of_deriv_neg (convex_Ici _) (continuous_gammaDensity _).continuousOn ?_
    intro r hr
    rw [interior_Ici] at hr
    rw [(hasDerivAt_gammaDensity_succ m r).deriv, gammaDensity_sub_succ]
    have hrk : ((m + 1 : ℕ) : ℝ) < r := hr
    have hr0 : 0 < r := lt_trans (by positivity) hrk
    have hsub : 0 < r - ((m + 1 : ℕ) : ℝ) := sub_pos.mpr hrk
    have heq : (((m + 1 : ℕ) : ℝ) - r) * r ^ m / (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) *
        Real.exp (-r) = -((r - ((m + 1 : ℕ) : ℝ)) * r ^ m /
          (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) * Real.exp (-r)) := by ring
    rw [heq]; exact neg_lt_zero.mpr (by positivity)

theorem antitoneOn_gammaDensity_Ici (k : ℕ) :
    AntitoneOn (gammaDensity k) (Set.Ici (k : ℝ)) :=
  (strictAntiOn_gammaDensity_Ici k).antitoneOn

theorem gammaDensity_sub_le_add (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (htk : t ≤ (k : ℝ)) :
    gammaDensity k ((k : ℝ) - t) ≤ gammaDensity k ((k : ℝ) + t) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have ht : t = 0 := le_antisymm (by simpa using htk) ht0
    simp [ht]
  · rcases eq_or_lt_of_le htk with rfl | htlt
    · simp only [sub_self, gammaDensity_apply, zero_pow (Nat.pos_iff_ne_zero.mp hk), zero_div,
        zero_mul]
      exact gammaDensity_nonneg k (by positivity)
    · have hkm : 0 < (k : ℝ) - t := sub_pos.mpr htlt
      have hkp : 0 < (k : ℝ) + t := by linarith
      let h : ℝ → ℝ := fun s ↦
        (k : ℝ) * Real.log ((k : ℝ) - s) - (k : ℝ) * Real.log ((k : ℝ) + s) + 2 * s
      have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) (k : ℝ),
          HasDerivAt h (-(2 * s ^ 2) / (((k : ℝ) - s) * ((k : ℝ) + s))) s := by
        intro s hs
        have hsm : (k : ℝ) - s ≠ 0 := ne_of_gt (sub_pos.mpr hs.2)
        have hsp : (k : ℝ) + s ≠ 0 := ne_of_gt (by linarith [hs.1, hs.2])
        have hd1 : HasDerivAt (fun u ↦ (k : ℝ) * Real.log ((k : ℝ) - u))
            ((k : ℝ) * ((-1) / ((k : ℝ) - s))) s := by
          simpa using (((hasDerivAt_const s (k : ℝ)).sub (hasDerivAt_id s)).log hsm).const_mul _
        have hd2 : HasDerivAt (fun u ↦ (k : ℝ) * Real.log ((k : ℝ) + u))
            ((k : ℝ) * (1 / ((k : ℝ) + s))) s := by
          simpa using (((hasDerivAt_const s (k : ℝ)).add (hasDerivAt_id s)).log hsp).const_mul _
        have hd3 : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 s := by
          simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
        convert (hd1.sub hd2).add hd3 using 1
        field_simp [hsm, hsp]; ring
      have hcont : ContinuousOn h (Set.Ico 0 (k : ℝ)) := by
        refine ((continuousOn_const.mul ?_).sub (continuousOn_const.mul ?_)).add
          (continuousOn_const.mul continuousOn_id)
        · exact (continuousOn_const.sub continuousOn_id).log fun s hs ↦
            ne_of_gt (sub_pos.mpr hs.2)
        · exact (continuousOn_const.add continuousOn_id).log fun s hs ↦
            ne_of_gt (by dsimp; linarith [hs.1, hs.2])
      have hanti : AntitoneOn h (Set.Ico 0 (k : ℝ)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ico 0 (k : ℝ)) hcont ?_ ?_
        · intro s hs; rw [interior_Ico] at hs
          exact (hderiv s hs).differentiableAt.differentiableWithinAt
        · intro s hs; rw [interior_Ico] at hs; rw [(hderiv s hs).deriv]
          have hden : 0 < ((k : ℝ) - s) * ((k : ℝ) + s) :=
            mul_pos (sub_pos.mpr hs.2) (by linarith [hs.1, hs.2])
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hden.le
      have hle : h t ≤ 0 := by
        simpa [h] using hanti ⟨le_rfl, Nat.cast_pos.mpr hk⟩ ⟨ht0, htlt⟩ ht0
      have hlog : Real.log (gammaDensity k ((k : ℝ) - t)) ≤
          Real.log (gammaDensity k ((k : ℝ) + t)) := by
        have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        simp only [gammaDensity_apply]
        rw [Real.log_mul (div_ne_zero (pow_ne_zero k hkm.ne') hfac) (Real.exp_ne_zero _),
          Real.log_mul (div_ne_zero (pow_ne_zero k hkp.ne') hfac) (Real.exp_ne_zero _),
          Real.log_div (pow_ne_zero k hkm.ne') hfac,
          Real.log_div (pow_ne_zero k hkp.ne') hfac,
          Real.log_pow, Real.log_pow, Real.log_exp, Real.log_exp]
        linarith [hle]
      exact (Real.log_le_log_iff (gammaDensity_pos k hkm) (gammaDensity_pos k hkp)).mp hlog

private lemma hasDerivAt_neg_sum_gammaDensity (k : ℕ) (r : ℝ) :
    HasDerivAt (fun x ↦ -∑ n ∈ Finset.range (k + 1), gammaDensity n x) (gammaDensity k r) r := by
  induction k with
  | zero =>
    have hfun : (fun x ↦ -∑ n ∈ Finset.range 1, gammaDensity n x) = fun x ↦ -Real.exp (-x) := by
      ext x; simp
    rw [hfun, gammaDensity_zero]
    simpa using (hasDerivAt_neg r).exp.fun_neg
  | succ k ih =>
    have hfun : (fun x ↦ -∑ n ∈ Finset.range (k + 2), gammaDensity n x) =
        fun x ↦ (-∑ n ∈ Finset.range (k + 1), gammaDensity n x) - gammaDensity (k + 1) x := by
      ext x; rw [Finset.sum_range_succ]; ring
    rw [hfun]
    convert ih.sub (hasDerivAt_gammaDensity_succ k r) using 1
    ring

private lemma tendsto_neg_sum_gammaDensity (k : ℕ) :
    Tendsto (fun x ↦ -∑ n ∈ Finset.range (k + 1), gammaDensity n x) atTop (𝓝 0) := by
  have hterm : ∀ n : ℕ, Tendsto (fun x ↦ gammaDensity n x) atTop (𝓝 0) := by
    intro n
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul ((n.factorial : ℝ)⁻¹)
    simp only [mul_zero] at h
    exact h.congr fun x ↦ by simp only [gammaDensity_apply]; ring
  have hsum : ∀ m : ℕ, Tendsto (fun x ↦ ∑ n ∈ Finset.range m, gammaDensity n x) atTop (𝓝 0) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      simp only [Finset.sum_range_succ]
      simpa using ih.add (hterm m)
  simpa using (hsum (k + 1)).neg

theorem integrableOn_gammaDensity_Ioi (k : ℕ) (a : ℝ) :
    IntegrableOn (gammaDensity k) (Set.Ioi a) volume := by
  have htail : IntegrableOn (gammaDensity k) (Set.Ioi (max a 0)) volume :=
    integrableOn_Ioi_deriv_of_nonneg'
      (fun x _ ↦ hasDerivAt_neg_sum_gammaDensity k x)
      (fun x hx ↦ gammaDensity_nonneg k (le_trans (le_max_right a 0) hx.le))
      (tendsto_neg_sum_gammaDensity k)
  have hcomp : IntegrableOn (gammaDensity k) (Set.Ioc a (max a 0)) volume :=
    ((continuous_gammaDensity k).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  rw [(Set.Ioc_union_Ioi_eq_Ioi (le_max_left a 0)).symm]
  exact hcomp.union htail

theorem integrableOn_gammaDensity_Ici (k : ℕ) (a : ℝ) :
    IntegrableOn (gammaDensity k) (Set.Ici a) volume :=
  (integrableOn_gammaDensity_Ioi k a).congr_set_ae Ioi_ae_eq_Ici.symm

theorem intervalIntegral_gammaDensity_succ (k : ℕ) (a b : ℝ) :
    ∫ r in a..b, gammaDensity (k + 1) r =
      (∫ r in a..b, gammaDensity k r) - (gammaDensity (k + 1) b - gammaDensity (k + 1) a) := by
  have hftc : ∫ r in a..b, (gammaDensity k r - gammaDensity (k + 1) r) =
      gammaDensity (k + 1) b - gammaDensity (k + 1) a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ hasDerivAt_gammaDensity_succ k r)
      (((continuous_gammaDensity k).sub (continuous_gammaDensity (k + 1))).intervalIntegrable a b)
  rw [intervalIntegral.integral_sub
    ((continuous_gammaDensity k).intervalIntegrable a b)
    ((continuous_gammaDensity (k + 1)).intervalIntegrable a b)] at hftc
  linarith

theorem setIntegral_gammaDensity_Ioi (k : ℕ) (x : ℝ) :
    ∫ r in Set.Ioi x, gammaDensity k r =
      Real.exp (-x) * ∑ n ∈ Finset.range (k + 1), x ^ n / (n.factorial : ℝ) := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun r _ ↦ hasDerivAt_neg_sum_gammaDensity k r)
    (integrableOn_gammaDensity_Ioi k x)
    (tendsto_neg_sum_gammaDensity k)
  rw [h, zero_sub, neg_neg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by simp only [gammaDensity_apply]; ring

theorem setIntegral_gammaDensity_Ioi_zero (k : ℕ) :
    ∫ r in Set.Ioi (0 : ℝ), gammaDensity k r = 1 := by
  rw [setIntegral_gammaDensity_Ioi, neg_zero, Real.exp_zero, one_mul, Finset.sum_range_succ']
  simp

theorem setIntegral_gammaDensity_le_one (k : ℕ) {S : Set ℝ}
    (hsub : S ⊆ Set.Ici (0 : ℝ)) :
    ∫ r in S, gammaDensity k r ≤ 1 := by
  calc ∫ r in S, gammaDensity k r
      ≤ ∫ r in Set.Ici (0 : ℝ), gammaDensity k r :=
        setIntegral_mono_set (integrableOn_gammaDensity_Ici k 0)
          (ae_restrict_of_forall_mem measurableSet_Ici fun r hr ↦ gammaDensity_nonneg k hr)
          hsub.eventuallySubset
    _ = ∫ r in Set.Ioi (0 : ℝ), gammaDensity k r := integral_Ici_eq_integral_Ioi
    _ = 1 := setIntegral_gammaDensity_Ioi_zero k

private lemma setIntegral_le_of_levelSet {f : ℝ → ℝ} {S T : Set ℝ} {c : ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hSsub : S ⊆ Set.Ici (0 : ℝ)) (hTsub : T ⊆ Set.Ici (0 : ℝ))
    (hvol : volume S = volume T) (hTfin : volume T ≠ ⊤)
    (hf : IntegrableOn f (Set.Ici (0 : ℝ)) volume)
    (hge : ∀ r ∈ T, c ≤ f r) (hle : ∀ r ∈ Set.Ici (0 : ℝ) \ T, f r ≤ c) :
    ∫ r in S, f r ≤ ∫ r in T, f r := by
  have hSfin : volume S ≠ ⊤ := hvol ▸ hTfin
  have hfinI : volume (S ∩ T) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hSfin.lt_top)
  have hdisjTS : Disjoint (T ∩ S) (T \ S) := disjoint_inf_sdiff
  have hST_eq : volume (S \ T) = volume (T \ S) := by
    have h1 : volume (S ∩ T) + volume (S \ T) = volume S := by
      rw [← measure_union disjoint_inf_sdiff (hS.diff hT), Set.inter_union_sdiff]
    have h2 : volume (S ∩ T) + volume (T \ S) = volume T := by
      rw [Set.inter_comm S T, ← measure_union hdisjTS (hT.diff hS), Set.inter_union_sdiff]
    exact (ENNReal.add_right_inj hfinI).mp (by rw [h1, h2, hvol])
  have hSsplit : ∫ r in S, f r = (∫ r in S ∩ T, f r) + (∫ r in S \ T, f r) := by
    conv_lhs => rw [← Set.inter_union_sdiff S T]
    exact setIntegral_union disjoint_inf_sdiff (hS.diff hT)
      (hf.mono_set (Set.inter_subset_left.trans hSsub))
      (hf.mono_set (Set.sdiff_subset.trans hSsub))
  have hTsplit : ∫ r in T, f r = (∫ r in S ∩ T, f r) + (∫ r in T \ S, f r) := by
    conv_lhs => rw [← Set.inter_union_sdiff T S]
    rw [setIntegral_union hdisjTS (hT.diff hS)
      (hf.mono_set (Set.inter_subset_left.trans hTsub))
      (hf.mono_set (Set.sdiff_subset.trans hTsub)), Set.inter_comm T S]
  have hfinST : volume (S \ T) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono Set.sdiff_subset) hSfin.lt_top)
  have hfinTS : volume (T \ S) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono Set.sdiff_subset) hTfin.lt_top)
  have hle1 : ∫ r in S \ T, f r ≤ c * volume.real (S \ T) := by
    calc ∫ r in S \ T, f r
        ≤ ∫ _ in S \ T, c := setIntegral_mono_on (hf.mono_set (Set.sdiff_subset.trans hSsub))
          (integrableOn_const hfinST) (hS.diff hT) fun r hr ↦ hle r ⟨hSsub hr.1, hr.2⟩
      _ = c * volume.real (S \ T) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hle2 : c * volume.real (T \ S) ≤ ∫ r in T \ S, f r := by
    calc c * volume.real (T \ S)
        = ∫ _ in T \ S, c := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ r in T \ S, f r := setIntegral_mono_on (integrableOn_const hfinTS)
          (hf.mono_set (Set.sdiff_subset.trans hTsub)) (hT.diff hS) fun r hr ↦ hge r hr.1
  have hreal : volume.real (S \ T) = volume.real (T \ S) := by simp only [Measure.real, hST_eq]
  rw [hreal] at hle1
  linarith [hSsplit, hTsplit, hle1, hle2]

theorem setIntegral_gammaDensity_le_ball (k : ℕ) {S : Set ℝ}
    (hS : MeasurableSet S) (hsub : S ⊆ Set.Ici (0 : ℝ)) (hfin : volume S ≠ ⊤) :
    ∫ r in S, gammaDensity k r ≤ 1 - Real.exp (-volume.real S) := by
  induction k generalizing S with
  | zero =>
    set t := volume.real S
    have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
    have hvol : volume S = volume (Set.Icc (0 : ℝ) t) := by
      simp only [t, Measure.real, Real.volume_Icc, sub_zero, ENNReal.ofReal_toReal hfin]
    have hbat : ∫ r in S, gammaDensity 0 r ≤ ∫ r in Set.Icc (0 : ℝ) t, gammaDensity 0 r := by
      refine setIntegral_le_of_levelSet (c := gammaDensity 0 t) hS measurableSet_Icc hsub
        (fun _ hr ↦ hr.1) hvol (hvol ▸ hfin) (integrableOn_gammaDensity_Ici 0 0) ?_ ?_
      · intro r hr
        exact antitoneOn_gammaDensity_Ici 0 (by simpa using hr.1) (by simpa using ht0) hr.2
      · intro r hr
        exact antitoneOn_gammaDensity_Ici 0 (by simpa using ht0) (by simpa using hr.1)
          (le_of_not_ge fun hle ↦ hr.2 ⟨hr.1, hle⟩)
    have heval : ∫ r in Set.Icc (0 : ℝ) t, gammaDensity 0 r = 1 - Real.exp (-t) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht0]
      have hd : ∀ r ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt (fun x : ℝ ↦ -Real.exp (-x)) (gammaDensity 0 r) r := fun r _ ↦ by
        rw [gammaDensity_zero]; simpa using (hasDerivAt_neg r).exp.fun_neg
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_gammaDensity 0).intervalIntegrable 0 t)]
      simp [sub_eq_add_neg, add_comm]
    exact hbat.trans_eq heval
  | succ k ih =>
    set t := volume.real S
    have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
    rcases eq_or_lt_of_le ht0 with htzero | htpos
    · have hS0 : volume S = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp htzero.symm |>.resolve_right hfin
      simp [← htzero, Measure.restrict_eq_zero.mpr hS0]
    · let h : ℝ → ℝ := fun a ↦ gammaDensity (k + 1) (a + t) - gammaDensity (k + 1) a
      have hcont : ContinuousOn h (Set.Icc 0 ((k + 1 : ℕ) : ℝ)) :=
        (((continuous_gammaDensity (k + 1)).comp (continuous_id.add continuous_const)).sub
          (continuous_gammaDensity (k + 1))).continuousOn
      have hh0 : 0 < h 0 := by
        simp only [h, zero_add, gammaDensity_apply, zero_pow (Nat.succ_ne_zero k), zero_div,
          zero_mul, sub_zero]
        exact gammaDensity_pos (k + 1) htpos
      have hhk : h ((k + 1 : ℕ) : ℝ) < 0 := by
        simp only [h, sub_neg]
        exact strictAntiOn_gammaDensity_Ici (k + 1) le_rfl
          (show ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + t by linarith) (by linarith)
      obtain ⟨a, haIcc, haeq⟩ := intermediate_value_Icc' (Nat.cast_nonneg (k + 1)) hcont
        ⟨hhk.le, hh0.le⟩
      have hfa : gammaDensity (k + 1) (a + t) = gammaDensity (k + 1) a := sub_eq_zero.mp haeq
      have hkat : ((k + 1 : ℕ) : ℝ) ≤ a + t := by
        by_contra hlt; push Not at hlt
        have := strictMonoOn_gammaDensity_Icc (Nat.succ_le_succ (Nat.zero_le k))
          haIcc ⟨by linarith [haIcc.1], hlt.le⟩ (by linarith)
        linarith
      set T := Set.Icc a (a + t)
      have hTsub : T ⊆ Set.Ici (0 : ℝ) := fun r hr ↦ le_trans haIcc.1 hr.1
      have hvolT : volume S = volume T := by
        simp only [T, t, Measure.real, Real.volume_Icc, add_sub_cancel_left,
          ENNReal.ofReal_toReal hfin]
      have hbat : ∫ r in S, gammaDensity (k + 1) r ≤ ∫ r in T, gammaDensity (k + 1) r := by
        refine setIntegral_le_of_levelSet (c := gammaDensity (k + 1) a)
          hS measurableSet_Icc hsub hTsub hvolT (hvolT ▸ hfin)
          (integrableOn_gammaDensity_Ici (k + 1) 0) ?_ ?_
        · intro r hr
          rcases le_total r ((k + 1 : ℕ) : ℝ) with hrk | hkr
          · exact monotoneOn_gammaDensity_Icc (k + 1) haIcc ⟨hTsub hr, hrk⟩ hr.1
          · rw [← hfa]; exact antitoneOn_gammaDensity_Ici (k + 1) hkr hkat hr.2
        · intro r hr
          rcases lt_or_ge r a with hra | har
          · exact monotoneOn_gammaDensity_Icc (k + 1) ⟨hr.1, hra.le.trans haIcc.2⟩ haIcc hra.le
          · have hgt : a + t < r := lt_of_not_ge fun hle ↦ hr.2 ⟨har, hle⟩
            rw [← hfa]; exact antitoneOn_gammaDensity_Ici (k + 1) hkat (hkat.trans hgt.le) hgt.le
      have hstep : ∫ r in T, gammaDensity (k + 1) r = ∫ r in T, gammaDensity k r := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
          intervalIntegral_gammaDensity_succ, hfa, sub_self, sub_zero,
          intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
      calc ∫ r in S, gammaDensity (k + 1) r
          ≤ ∫ r in T, gammaDensity (k + 1) r := hbat
        _ = ∫ r in T, gammaDensity k r := hstep
        _ ≤ 1 - Real.exp (-volume.real T) := ih measurableSet_Icc hTsub (hvolT ▸ hfin)
        _ = 1 - Real.exp (-t) := by simp only [Measure.real, ← hvolT, t]

private lemma volume_real_smul {c : ℝ} (hc : 0 ≤ c) (S : Set ℝ) :
    volume.real (c • S) = c * volume.real S := by
  have h := Measure.addHaar_smul_of_nonneg (μ := volume) hc S
  simp [Measure.real, h, Module.finrank_self, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]

theorem setIntegral_gammaDensity_pi_smul_le_ball (k : ℕ) {E : Set ℝ}
    (hE : MeasurableSet E) (hsub : E ⊆ Set.Ici (0 : ℝ)) (hfin : volume E ≠ ⊤) :
    ∫ r in (Real.pi • E), gammaDensity k r ≤ 1 - Real.exp (-(Real.pi * volume.real E)) := by
  have hmeas : MeasurableSet (Real.pi • E) := hE.const_smul₀ Real.pi
  have hsub' : Real.pi • E ⊆ Set.Ici (0 : ℝ) := by
    rintro _ ⟨x, hx, rfl⟩; exact mul_nonneg Real.pi_pos.le (hsub hx)
  have hvol : volume (Real.pi • E) = ENNReal.ofReal Real.pi * volume E := by
    rw [Measure.addHaar_smul_of_nonneg (μ := volume) Real.pi_pos.le E]
    simp [Module.finrank_self]
  have hfin' : volume (Real.pi • E) ≠ ⊤ := hvol ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  simpa [volume_real_smul Real.pi_pos.le E] using
    setIntegral_gammaDensity_le_ball k hmeas hsub' hfin'

/-! ### 2. Decreasing-Weight Integral Comparison Lemma -/

theorem setIntegral_le_of_antitone_of_measure_Icc_le {L : ℝ}
    {S₁ S₂ : Set ℝ} (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    (hsub₁ : S₁ ⊆ Set.Icc 0 L) (hsub₂ : S₂ ⊆ Set.Icc 0 L)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Icc 0 L))
    (hg_anti : AntitoneOn g (Set.Icc 0 L))
    (hg_nn : ∀ t ∈ Set.Icc 0 L, 0 ≤ g t)
    (hmeas : ∀ t ∈ Set.Icc 0 L,
      volume.real (S₁ ∩ Set.Icc 0 t) ≤ volume.real (S₂ ∩ Set.Icc 0 t)) :
    ∫ t in S₁, g t ≤ ∫ t in S₂, g t := by
  have hint : IntegrableOn g (Set.Icc 0 L) volume := hg_cont.integrableOn_Icc
  have hint₁ : IntegrableOn g S₁ volume := hint.mono_set hsub₁
  have hint₂ : IntegrableOn g S₂ volume := hint.mono_set hsub₂
  have hnn₁ : 0 ≤ᵐ[volume.restrict S₁] g :=
    ae_restrict_of_forall_mem hS₁ fun t ht ↦ hg_nn t (hsub₁ ht)
  have hnn₂ : 0 ≤ᵐ[volume.restrict S₂] g :=
    ae_restrict_of_forall_mem hS₂ fun t ht ↦ hg_nn t (hsub₂ ht)
  rw [integral_eq_lintegral_of_nonneg_ae hnn₁ hint₁.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hnn₂ hint₂.aestronglyMeasurable]
  refine ENNReal.toReal_mono ?_ ?_
  · exact ne_of_lt (hint₂.hasFiniteIntegral.trans_le' (lintegral_mono fun t ↦ by
      by_cases h : 0 ≤ g t
      · simp [Real.eNorm_eq_ofReal h]
      · simp [ENNReal.ofReal_of_nonpos (le_of_not_ge h)]))
  · rw [lintegral_eq_lintegral_meas_lt _ hnn₁ hint₁.aestronglyMeasurable.aemeasurable,
      lintegral_eq_lintegral_meas_lt _ hnn₂ hint₂.aestronglyMeasurable.aemeasurable]
    refine lintegral_mono fun u ↦ ?_
    rw [Measure.restrict_apply' hS₁, Measure.restrict_apply' hS₂]
    set A := {t ∈ Set.Icc (0 : ℝ) L | u < g t}
    have hEq₁ : {t | u < g t} ∩ S₁ = S₁ ∩ A := by
      ext t; exact ⟨fun ⟨ht, hS⟩ ↦ ⟨hS, hsub₁ hS, ht⟩, fun ⟨hS, _, ht⟩ ↦ ⟨ht, hS⟩⟩
    have hEq₂ : {t | u < g t} ∩ S₂ = S₂ ∩ A := by
      ext t; exact ⟨fun ⟨ht, hS⟩ ↦ ⟨hS, hsub₂ hS, ht⟩, fun ⟨hS, _, ht⟩ ↦ ⟨ht, hS⟩⟩
    rw [hEq₁, hEq₂]
    rcases A.eq_empty_or_nonempty with hAempty | hAne
    · simp [hAempty]
    · set c := sSup A
      have hbdd : BddAbove A := ⟨L, fun t ht ↦ ht.1.2⟩
      have hc0 : 0 ≤ c := by obtain ⟨t₀, ht₀⟩ := hAne; exact le_trans ht₀.1.1 (le_csSup hbdd ht₀)
      have hcL : c ≤ L := csSup_le hAne fun t ht ↦ ht.1.2
      have hIco_sub : Set.Ico 0 c ⊆ A := by
        intro t ht
        obtain ⟨s, hsA, hts⟩ := (lt_csSup_iff hbdd hAne).mp ht.2
        have htIcc : t ∈ Set.Icc 0 L := ⟨ht.1, ht.2.le.trans hcL⟩
        exact ⟨htIcc, lt_of_lt_of_le hsA.2 (hg_anti htIcc hsA.1 hts.le)⟩
      have hvolEq : ∀ S : Set ℝ, volume (S ∩ A) = volume (S ∩ Set.Icc 0 c) := fun S ↦ by
        apply le_antisymm
        · exact measure_mono (Set.inter_subset_inter_right S fun t ht ↦ ⟨ht.1.1, le_csSup hbdd ht⟩)
        · have hsub_u : S ∩ Set.Icc 0 c ⊆ S ∩ A ∪ {c} := by
            rintro t ⟨htS, ht0, htc⟩
            rcases eq_or_lt_of_le htc with rfl | hlt
            · exact Or.inr rfl
            · exact Or.inl ⟨htS, hIco_sub ⟨ht0, hlt⟩⟩
          calc volume (S ∩ Set.Icc 0 c)
              ≤ volume (S ∩ A ∪ {c}) := measure_mono hsub_u
            _ ≤ volume (S ∩ A) + volume ({c} : Set ℝ) := measure_union_le _ _
            _ = volume (S ∩ A) := by simp
      rw [hvolEq S₁, hvolEq S₂]
      have hfin₁ : volume (S₁ ∩ Set.Icc 0 c) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_right) measure_Icc_lt_top)
      have hfin₂ : volume (S₂ ∩ Set.Icc 0 c) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_right) measure_Icc_lt_top)
      exact (ENNReal.toReal_le_toReal hfin₁ hfin₂).mp (hmeas c ⟨hc0, hcL⟩)

end

end Papers.arxiv_2104_10976
