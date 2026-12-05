module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Yu. Mehdiyeva, Y. T. Mehraliyev, E. I.
   Azizbayov, "Nonlinear inverse problem for identifying a coefficient of the lowest term in
   hyperbolic equation with nonlocal conditions", arXiv:2110.15578,
   https://arxiv.org/abs/2110.15578. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15578.CoupledEstimates
public import Papers.arxiv_2110_15578.ModalSystem

import PaperLib.Analysis.Fourier.SamarskiiIonkinSystem.BesselDecay
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_2110_15578.Equivalence

/-!
# Regularity Reconstruction from Modal Fixed Points for `arXiv:2110.15578`

This module proves the converse reconstruction theorem for `IsModalOperatorSolution`: any
modal operator fixed point $z = (u, a) \in E_T^3$ yields a classical solution
`(B2Space3.eval (ET3Space.u z) β, ET3Space.evalA z)` of the auxiliary inverse boundary value
problem `(1)–(3), (6), (7)`, verified under standard Lean axioms.

Rather than requiring uniform $\ell^1$ summability of modal second time-derivatives
$\sup_t |u_n''(t)|$, the proof pairs a uniform MVT + FTC $\ell^1$ bound on first time-derivatives
with $L^1(0, t)$ dominated termwise integration of the differentiated modal series via
`MeasureTheory.integral_tsum_of_summable_integral_norm`, recovering $C^2[0, T]$ time regularity,
joint continuity of $u_t$ and $u_{tt}$ on $D_T$, and PDE `(1)`.
-/

public section

namespace Papers.arxiv_2110_15578

open MeasureTheory Set Filter Topology

/-! ### 1. Calculus, Mean-Value, and Interval-Integral Helpers -/

private def clampIcc (a b x : ℝ) : ℝ := max a (min b x)

private lemma continuous_clampIcc (a b : ℝ) : Continuous (clampIcc a b) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma clampIcc_mem {a b : ℝ} (hab : a ≤ b) (x : ℝ) : clampIcc a b x ∈ Set.Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma clampIcc_eq_of_mem {a b x : ℝ} (hx : x ∈ Set.Icc a b) : clampIcc a b x = x := by
  dsimp [clampIcc]; rw [min_eq_right hx.2, max_eq_right hx.1]

private lemma contDiffOn_two_and_derivs_of_hasDerivWithinAt {a b : ℝ} (hab : a < b)
    {y y₁ y₂ : ℝ → ℝ}
    (hy₁ : ∀ t ∈ Set.Icc a b, HasDerivWithinAt y (y₁ t) (Set.Icc a b) t)
    (hy₂ : ∀ t ∈ Set.Icc a b, HasDerivWithinAt y₁ (y₂ t) (Set.Icc a b) t)
    (hy₂_cont : ContinuousOn y₂ (Set.Icc a b)) :
    ContDiffOn ℝ 2 y (Set.Icc a b) ∧
      (∀ t ∈ Set.Icc a b, derivWithin y (Set.Icc a b) t = y₁ t) ∧
      (∀ t ∈ Set.Icc a b, iteratedDerivWithin 2 y (Set.Icc a b) t = y₂ t) := by
  have hs := uniqueDiffOn_Icc hab
  have hy_d : DifferentiableOn ℝ y (Set.Icc a b) := fun t ht ↦ (hy₁ t ht).differentiableWithinAt
  have hy₁_d : DifferentiableOn ℝ y₁ (Set.Icc a b) :=
    fun t ht ↦ (hy₂ t ht).differentiableWithinAt
  have hd1 : ∀ t ∈ Set.Icc a b, derivWithin y (Set.Icc a b) t = y₁ t :=
    fun t ht ↦ (hy₁ t ht).derivWithin (hs t ht)
  have hd2 : ∀ t ∈ Set.Icc a b, iteratedDerivWithin 2 y (Set.Icc a b) t = y₂ t := fun t ht ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one,
      derivWithin_congr hd1 (hd1 t ht)]
    exact (hy₂ t ht).derivWithin (hs t ht)
  refine ⟨(contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hs).mpr ⟨fun m hm ↦ ?_,
    fun m hm ↦ ?_⟩, hd1, hd2⟩
  · match m with
    | 0 => simpa only [iteratedDerivWithin_zero] using hy_d.continuousOn
    | 1 => exact hy₁_d.continuousOn.congr fun t ht ↦ by rw [iteratedDerivWithin_one, hd1 t ht]
    | 2 => exact hy₂_cont.congr fun t ht ↦ hd2 t ht
  · match m with
    | 0 => simpa only [iteratedDerivWithin_zero] using hy_d
    | 1 => exact hy₁_d.congr fun t ht ↦ by rw [iteratedDerivWithin_one, hd1 t ht]

private lemma hasDerivWithinAt_of_contDiffOn_two {T : ℝ} (hT : 0 < T) {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y (Set.Icc 0 T)) :
    (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt y (derivWithin y (Set.Icc 0 T) t) (Set.Icc 0 T) t) ∧
    (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (derivWithin y (Set.Icc 0 T))
      (iteratedDerivWithin 2 y (Set.Icc 0 T) t) (Set.Icc 0 T) t) ∧
    ContinuousOn (derivWithin y (Set.Icc 0 T)) (Set.Icc 0 T) ∧
    ContinuousOn (iteratedDerivWithin 2 y (Set.Icc 0 T)) (Set.Icc 0 T) := by
  have hs := uniqueDiffOn_Icc hT
  have h1c : ContinuousOn (derivWithin y (Set.Icc 0 T)) (Set.Icc 0 T) := by
    simpa only [iteratedDerivWithin_one] using
      hy.continuousOn_iteratedDerivWithin (by norm_num : ((1 : ℕ) : WithTop ℕ∞) ≤ 2) hs
  refine ⟨fun t ht ↦ ((hy.of_le (by norm_num)).differentiableOn one_ne_zero t ht
    ).hasDerivWithinAt, fun t ht ↦ ?_, h1c, hy.continuousOn_iteratedDerivWithin le_rfl hs⟩
  have hd := (hy.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) hs t ht
    ).hasDerivWithinAt
  rw [iteratedDerivWithin_one] at hd
  exact hd.congr_deriv (by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one])

private lemma integral_eq_sub_of_hasDerivWithinAt_Icc {T : ℝ} {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 T)) (hf'_cont : ContinuousOn f' (Set.Icc 0 T))
    (hd : ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt f (f' τ) (Set.Icc 0 T) τ)
    {a b : ℝ} (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T) (hab : a ≤ b) :
    ∫ τ in a..b, f' τ = f b - f a := by
  have hsub := Set.Icc_subset_Icc ha.1 hb.2
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hf_cont.mono hsub)
    (fun τ hτ ↦ ?_) ((hf'_cont.mono (by rw [Set.uIcc_of_le hab]; exact hsub)).intervalIntegrable)
  have hτ0 : τ ∈ Set.Ioo 0 T := ⟨ha.1.trans_lt hτ.1, hτ.2.trans_le hb.2⟩
  exact (hd τ ⟨hτ0.1.le, hτ0.2.le⟩).hasDerivAt (Icc_mem_nhds hτ0.1 hτ0.2)

private lemma hasDerivWithinAt_integral_Icc {T : ℝ} (hT : 0 ≤ T) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 0 T)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun s ↦ ∫ τ in (0 : ℝ)..s, w τ) (w t) (Set.Icc 0 T) t := by
  simpa using intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
    (F := fun τ _ ↦ w τ) (Ft := fun _ _ ↦ 0) (hw.comp continuousOn_fst fun _ hp ↦ hp.1)
    continuousOn_const (fun τ _ s _ ↦ hasDerivWithinAt_const s (Set.Icc 0 T) _)
    ⟨le_rfl, hT⟩ ht self_mem_nhdsWithin (hasDerivWithinAt_id t (Set.Icc 0 T))

private lemma abs_derivWithin_le_of_contDiffOn_two {T : ℝ} (hT : 0 < T) {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y (Set.Icc 0 T)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |derivWithin y (Set.Icc 0 T) t| ≤ (2 / T) * supNormIcc T y +
      ∫ τ in (0 : ℝ)..T, |iteratedDerivWithin 2 y (Set.Icc 0 T) τ| := by
  obtain ⟨hy1, hy2, hy1_cont, hy2_cont⟩ := hasDerivWithinAt_of_contDiffOn_two hT hy
  obtain ⟨c, hc_oo, hc_eq⟩ := exists_hasDerivAt_eq_slope y (derivWithin y (Set.Icc 0 T)) hT
    hy.continuousOn (fun τ hτ ↦ (hy1 τ ⟨hτ.1.le, hτ.2.le⟩).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2))
  have hc : c ∈ Set.Icc 0 T := ⟨hc_oo.1.le, hc_oo.2.le⟩
  have hbd_c : |derivWithin y (Set.Icc 0 T) c| ≤ (2 / T) * supNormIcc T y := by
    rw [hc_eq, sub_zero, abs_div, abs_of_pos hT,
      show (2 / T) * supNormIcc T y = (2 * supNormIcc T y) / T by ring]
    have h0 := abs_le_supNormIcc hy.continuousOn ⟨le_rfl, hT.le⟩
    have hT' := abs_le_supNormIcc hy.continuousOn ⟨hT.le, le_rfl⟩
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by linarith)) hT.le
  have hy2_abs : IntervalIntegrable
      (fun τ ↦ |iteratedDerivWithin 2 y (Set.Icc 0 T) τ|) volume 0 T :=
    (hy2_cont.abs.mono (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable
  have hmono : ∀ {u v : ℝ}, u ∈ Set.Icc 0 T → v ∈ Set.Icc 0 T → u ≤ v →
      |derivWithin y (Set.Icc 0 T) v - derivWithin y (Set.Icc 0 T) u| ≤
        ∫ τ in (0 : ℝ)..T, |iteratedDerivWithin 2 y (Set.Icc 0 T) τ| := fun hu hv huv ↦ by
    rw [← integral_eq_sub_of_hasDerivWithinAt_Icc hy1_cont hy2_cont hy2 hu hv huv]
    exact (intervalIntegral.abs_integral_le_integral_abs huv).trans
      (intervalIntegral.integral_mono_interval hu.1 huv hv.2
        (Eventually.of_forall fun _ ↦ abs_nonneg _) hy2_abs)
  have hbd_diff : |derivWithin y (Set.Icc 0 T) t - derivWithin y (Set.Icc 0 T) c| ≤
      ∫ τ in (0 : ℝ)..T, |iteratedDerivWithin 2 y (Set.Icc 0 T) τ| := by
    rcases le_or_gt c t with hct | htc
    · exact hmono hc ht hct
    · rw [abs_sub_comm]; exact hmono ht hc htc.le
  have htri := abs_add_le (derivWithin y (Set.Icc 0 T) t - derivWithin y (Set.Icc 0 T) c)
    (derivWithin y (Set.Icc 0 T) c)
  rw [sub_add_cancel] at htri; linarith

private lemma integral_abs_le_sqrt_mul_sqrt_integral_sq {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T)) :
    ∫ τ in (0 : ℝ)..T, |g τ| ≤ Real.sqrt T * Real.sqrt (∫ τ in (0 : ℝ)..T, (g τ) ^ 2) := by
  let I₁ := ∫ τ in (0 : ℝ)..T, |g τ|
  let I₂ := ∫ τ in (0 : ℝ)..T, (g τ) ^ 2
  have h1 : IntervalIntegrable (fun τ ↦ |g τ|) volume 0 T :=
    (hg.abs.mono (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable
  have h2 : IntervalIntegrable (fun τ ↦ (g τ) ^ 2) volume 0 T :=
    ((hg.pow 2).mono (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable
  have hsq : 0 ≤ ∫ τ in (0 : ℝ)..T, (|g τ| - I₁ / T) ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  have hrew : (fun τ ↦ (|g τ| - I₁ / T) ^ 2) =
      fun τ ↦ (g τ) ^ 2 - 2 * (I₁ / T) * |g τ| + (I₁ / T) ^ 2 := by
    ext τ; rw [sub_sq, sq_abs]; ring
  rw [hrew, intervalIntegral.integral_add (h2.sub (h1.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub h2 (h1.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hsq
  change 0 ≤ I₂ - 2 * (I₁ / T) * I₁ + T * (I₁ / T) ^ 2 at hsq
  have hmul : I₁ ^ 2 ≤ T * I₂ := by
    have hq := mul_le_mul_of_nonneg_right hsq hT.le
    have hid : (I₂ - 2 * (I₁ / T) * I₁ + T * (I₁ / T) ^ 2) * T = T * I₂ - I₁ ^ 2 := by
      field_simp [hT.ne']; ring
    linarith
  rw [← Real.sqrt_mul hT.le]; exact Real.le_sqrt_of_sq_le hmul

/-! ### 2. Smoothness and Modal BVP Identities for Modal Fixed Points -/

private lemma continuous_greenMode_snd (δ₁ δ₂ T : ℝ) (k : ℕ) (t : ℝ) :
    Continuous (fun τ ↦ greenMode δ₁ δ₂ T k t τ) := by
  have heq : (fun τ ↦ greenMode δ₁ δ₂ T k t τ) = fun τ ↦
      -(1 / (rhoMode δ₁ δ₂ T k * Fourier.samarskiiIonkinFreq (k + 1))) *
        (δ₁ * Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * (T - τ)) *
            Real.cos (Fourier.samarskiiIonkinFreq (k + 1) * t) +
          δ₂ * Real.cos (Fourier.samarskiiIonkinFreq (k + 1) * (T - τ)) *
            Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * t) +
          δ₁ * δ₂ * Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * (t - τ))) +
        (1 / Fourier.samarskiiIonkinFreq (k + 1)) *
          Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * max 0 (t - τ)) := by
    ext τ; by_cases hle : t ≤ τ
    · rw [greenMode_of_le δ₁ δ₂ T k hle, max_eq_left (sub_nonpos.mpr hle)]; simp
    · rw [greenMode_of_lt δ₁ δ₂ T k (not_le.mp hle),
        max_eq_right (sub_nonneg.mpr (not_le.mp hle).le)]
  rw [heq]; fun_prop

private lemma intervalIntegrable_greenMode_mul {δ₁ δ₂ T : ℝ} (hT : 0 ≤ T) (k : ℕ)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 T)) (t : ℝ) :
    IntervalIntegrable (fun τ ↦ greenMode δ₁ δ₂ T k t τ * g τ) volume 0 T :=
  (((continuous_greenMode_snd δ₁ δ₂ T k t).continuousOn.mul hg).mono
    (by rw [Set.uIcc_of_le hT])).intervalIntegrable

private lemma contDiffOn_two_harmonicModalSol {T δ₁ δ₂ c₁ c₂ : ℝ} (hT : 0 < T) (k : ℕ)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 T)) :
    ContDiffOn ℝ 2 (harmonicModalSol T δ₁ δ₂ c₁ c₂ g k) (Set.Icc 0 T) := by
  let lam := Fourier.samarskiiIonkinFreq (k + 1)
  have hlam_ne : lam ≠ 0 := (Fourier.samarskiiIonkinFreq_succ_pos k).ne'
  let rk := rhoMode δ₁ δ₂ T k
  let ge : ℝ → ℝ := fun τ ↦ g (clampIcc 0 T τ)
  have hge_c : Continuous ge := hg.comp_continuous (continuous_clampIcc 0 T) (clampIcc_mem hT.le)
  have hcos_c : Continuous (fun τ ↦ Real.cos (lam * τ)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hsin_c : Continuous (fun τ ↦ Real.sin (lam * τ)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  let gc : ℝ → ℝ := fun τ ↦ Real.cos (lam * τ) * ge τ
  let gs : ℝ → ℝ := fun τ ↦ Real.sin (lam * τ) * ge τ
  have hgc_c : Continuous gc := hcos_c.mul hge_c
  have hgs_c : Continuous gs := hsin_c.mul hge_c
  have hInt_d : ∀ {φ : ℝ → ℝ}, Continuous φ →
      ∀ t : ℝ, HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, φ τ) (φ t) t := fun hφ t ↦
    intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable 0 t)
      hφ.aestronglyMeasurable.stronglyMeasurableAtFilter hφ.continuousAt
  let Ic : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, gc τ
  let Is : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, gs τ
  let kc : ℝ → ℝ := fun τ ↦ -(1 / (rk * lam)) *
    (δ₁ * Real.sin (lam * (T - τ)) - δ₁ * δ₂ * Real.sin (lam * τ))
  let ks : ℝ → ℝ := fun τ ↦ -(1 / (rk * lam)) *
    (δ₂ * Real.cos (lam * (T - τ)) + δ₁ * δ₂ * Real.cos (lam * τ))
  have hkc_c : Continuous kc := by dsimp only [kc]; fun_prop
  have hks_c : Continuous ks := by dsimp only [ks]; fun_prop
  let Kc : ℝ := ∫ τ in (0 : ℝ)..T, kc τ * ge τ
  let Ks : ℝ := ∫ τ in (0 : ℝ)..T, ks τ * ge τ
  let vp : ℝ → ℝ := fun t ↦ (Real.sin (lam * t) / lam) * Ic t - (Real.cos (lam * t) / lam) * Is t
  let vp1 : ℝ → ℝ := fun t ↦ Real.cos (lam * t) * Ic t + Real.sin (lam * t) * Is t
  have hsin_d : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.sin (lam * s)) (lam * Real.cos (lam * t)) t :=
    fun t ↦ by simpa [mul_comm] using ((hasDerivAt_id t).const_mul lam).sin
  have hcos_d : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.cos (lam * s)) (-lam * Real.sin (lam * t)) t :=
    fun t ↦ by simpa [mul_comm] using ((hasDerivAt_id t).const_mul lam).cos
  have hvp_d1 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt vp (vp1 t) (Set.Icc 0 T) t := fun t _ ↦ by
    refine (((((hsin_d t).div_const lam).mul (hInt_d hgc_c t)).sub
      (((hcos_d t).div_const lam).mul (hInt_d hgs_c t))).congr_deriv ?_).hasDerivWithinAt
    dsimp only [vp1, gc, gs]; field_simp [hlam_ne]; ring
  have hvp_d2 : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt vp1 (-lam ^ 2 * vp t + ge t) (Set.Icc 0 T) t := fun t _ ↦ by
    refine ((((hcos_d t).mul (hInt_d hgc_c t)).add
      ((hsin_d t).mul (hInt_d hgs_c t))).congr_deriv ?_).hasDerivWithinAt
    dsimp only [vp, gc, gs]
    have hsc := Real.cos_sq_add_sin_sq (lam * t)
    field_simp [hlam_ne]
    rw [show Real.sin (lam * t) ^ 2 = 1 - Real.cos (lam * t) ^ 2 by linarith]; ring
  have hvp_cont : Continuous vp :=
    ((hsin_c.div_const lam).mul
        (continuous_iff_continuousAt.mpr fun t ↦ (hInt_d hgc_c t).continuousAt)).sub
      ((hcos_c.div_const lam).mul
        (continuous_iff_continuousAt.mpr fun t ↦ (hInt_d hgs_c t).continuousAt))
  have hvp_c2 := (contDiffOn_two_and_derivs_of_hasDerivWithinAt hT hvp_d1 hvp_d2
    ((continuous_const.mul hvp_cont).add hge_c).continuousOn).1
  have hcos2 : ContDiff ℝ 2 (fun t ↦ Real.cos (lam * t)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hsin2 : ContDiff ℝ 2 (fun t ↦ Real.sin (lam * t)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hcos_s2 : ContDiff ℝ 2 (fun t ↦ Real.cos (lam * (T - t))) :=
    Real.contDiff_cos.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))
  have hsin_s2 : ContDiff ℝ 2 (fun t ↦ Real.sin (lam * (T - t))) :=
    Real.contDiff_sin.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))
  have htrig_c2 : ContDiff ℝ 2 (fun t ↦ harmonicModalHom T δ₁ δ₂ c₁ c₂ k t +
      Kc * Real.cos (lam * t) + Ks * Real.sin (lam * t)) := by
    simp only [harmonicModalHom_def]
    exact (((contDiff_const.mul ((contDiff_const.mul (hcos2.add (contDiff_const.mul
      hcos_s2))).add (contDiff_const.mul (hsin2.sub (contDiff_const.mul hsin_s2))))).add
      (contDiff_const.mul hcos2)).add (contDiff_const.mul hsin2))
  refine (htrig_c2.contDiffOn.add hvp_c2).congr fun t ht ↦ ?_
  rw [harmonicModalSol_def]
  let gb : ℝ → ℝ := fun τ ↦ kc τ * Real.cos (lam * t) + ks τ * Real.sin (lam * t)
  have hgb_c : Continuous (fun τ ↦ gb τ * ge τ) :=
    ((hkc_c.mul continuous_const).add (hks_c.mul continuous_const)).mul hge_c
  have hsh_c : Continuous (fun τ ↦ (1 / lam) * Real.sin (lam * (t - τ)) * ge τ) :=
    (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul
      (continuous_const.sub continuous_id)))).mul hge_c
  have hgbase : ∀ τ : ℝ, -(1 / (rk * lam)) *
      (δ₁ * Real.sin (lam * (T - τ)) * Real.cos (lam * t) +
        δ₂ * Real.cos (lam * (T - τ)) * Real.sin (lam * t) +
        δ₁ * δ₂ * Real.sin (lam * (t - τ))) = gb τ := fun τ ↦ by
    dsimp [gb, kc, ks]; rw [show lam * (t - τ) = lam * t - lam * τ by ring, Real.sin_sub]; ring
  have hcongrT : ∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ * g τ =
      ∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ * ge τ :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le hT.le] at hτ; dsimp [ge]; rw [clampIcc_eq_of_mem hτ]
  have hc1_eq : Set.EqOn (fun τ ↦ gb τ * ge τ + (1 / lam) * Real.sin (lam * (t - τ)) * ge τ)
      (fun τ ↦ greenMode δ₁ δ₂ T k t τ * ge τ) (uIcc 0 t) := fun τ hτ ↦ by
    dsimp only; rw [uIcc_of_le ht.1] at hτ
    rcases lt_or_eq_of_le hτ.2 with hlt | rfl
    · rw [greenMode_of_lt δ₁ δ₂ T k hlt, hgbase]; ring
    · rw [greenMode_of_le δ₁ δ₂ T k le_rfl, hgbase]; simp
  have hc2_eq : Set.EqOn (fun τ ↦ gb τ * ge τ)
      (fun τ ↦ greenMode δ₁ δ₂ T k t τ * ge τ) (uIcc t T) := fun τ hτ ↦ by
    dsimp only; rw [uIcc_of_le ht.2] at hτ; rw [greenMode_of_le δ₁ δ₂ T k hτ.1, hgbase]
  have h1_i : IntervalIntegrable (fun τ ↦ gb τ * ge τ +
      (1 / lam) * Real.sin (lam * (t - τ)) * ge τ) volume 0 t :=
    (hgb_c.add hsh_c).intervalIntegrable 0 t
  have h2_i : IntervalIntegrable (fun τ ↦ gb τ * ge τ) volume t T := hgb_c.intervalIntegrable t T
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (h1_i.congr_uIoo (hc1_eq.mono uIoo_subset_uIcc_self))
    (h2_i.congr_uIoo (hc2_eq.mono uIoo_subset_uIcc_self))).symm
  rw [intervalIntegral.integral_congr hc1_eq.symm,
    intervalIntegral.integral_congr hc2_eq.symm] at hsplit
  have hvp_eq : ∫ τ in (0 : ℝ)..t, (1 / lam) * Real.sin (lam * (t - τ)) * ge τ = vp t := by
    have hcon : ∫ τ in (0 : ℝ)..t, (1 / lam) * Real.sin (lam * (t - τ)) * ge τ =
        ∫ τ in (0 : ℝ)..t, ((Real.sin (lam * t) / lam) * gc τ -
          (Real.cos (lam * t) / lam) * gs τ) :=
      intervalIntegral.integral_congr fun τ _ ↦ by
        dsimp [gc, gs]; rw [show lam * (t - τ) = lam * t - lam * τ by ring, Real.sin_sub]
        field_simp [hlam_ne]
    rw [hcon, intervalIntegral.integral_sub
      ((hgc_c.intervalIntegrable (μ := volume) 0 t).const_mul _)
      ((hgs_c.intervalIntegrable (μ := volume) 0 t).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hbase_T : ∫ τ in (0 : ℝ)..T, gb τ * ge τ =
      Kc * Real.cos (lam * t) + Ks * Real.sin (lam * t) := by
    have hcon : ∫ τ in (0 : ℝ)..T, gb τ * ge τ = ∫ τ in (0 : ℝ)..T,
        (Real.cos (lam * t) * (kc τ * ge τ) + Real.sin (lam * t) * (ks τ * ge τ)) :=
      intervalIntegral.integral_congr fun τ _ ↦ by dsimp [gb]; ring
    have hkc_i : IntervalIntegrable (fun τ ↦ kc τ * ge τ) volume 0 T :=
      (hkc_c.mul hge_c).intervalIntegrable 0 T
    have hks_i : IntervalIntegrable (fun τ ↦ ks τ * ge τ) volume 0 T :=
      (hks_c.mul hge_c).intervalIntegrable 0 T
    rw [hcon, intervalIntegral.integral_add (hkc_i.const_mul _) (hks_i.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    dsimp [Kc, Ks]; ring
  rw [hcongrT, hsplit, intervalIntegral.integral_add (hgb_c.intervalIntegrable 0 t)
    (hsh_c.intervalIntegrable 0 t), hvp_eq]
  linarith [intervalIntegral.integral_add_adjacent_intervals (hgb_c.intervalIntegrable 0 t) h2_i,
    hbase_T]

private noncomputable def fCoeff (β : ℝ) (f : ℝ → ℝ → ℝ) (n : ℕ) (τ : ℝ) : ℝ :=
  Fourier.samarskiiIonkinCoeff β (fun y ↦ f y τ) n

private noncomputable def y0Mod (T δ₁ δ₂ β : ℝ) (φ ψ : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (z : ET3Space T) : ℝ → ℝ :=
  zeroModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z)

private noncomputable def yOddMod (T δ₁ δ₂ β : ℝ) (φ ψ : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (z : ET3Space T) (k : ℕ) : ℝ → ℝ :=
  oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) k

private noncomputable def yEvenMod (T δ₁ δ₂ β : ℝ) (φ ψ : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (z : ET3Space T) (k : ℕ) : ℝ → ℝ :=
  evenModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) k

private lemma continuousOn_fCoeff {T : ℝ} (f : ℝ → ℝ → ℝ)
    (hf_cont : ContinuousOn (Function.uncurry f) (rectDomain T)) (β : ℝ) (n : ℕ) :
    ContinuousOn (fCoeff β f n) (Set.Icc 0 T) := by
  have heq : fCoeff β f n =
      fun τ ↦ ∫ x in (0 : ℝ)..1, f x τ * Fourier.samarskiiIonkinDual β n x :=
    funext fun τ ↦ by rw [fCoeff, Fourier.samarskiiIonkinCoeff_def]
  rw [heq]
  exact continuousOn_integral_mul_right hf_cont
    (Fourier.contDiff_samarskiiIonkinDual β n 0).continuous.continuousOn

private lemma continuousOn_modalForcing {T : ℝ} (β : ℝ) {f : ℝ → ℝ → ℝ} (z : ET3Space T)
    (hf_cont : ContinuousOn (Function.uncurry f) (rectDomain T)) (n : ℕ) :
    ContinuousOn (modalForcing β f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) n)
      (Set.Icc 0 T) := by
  have hu_c : ContinuousOn
      (fun t ↦ Fourier.samarskiiIonkinCoeff β (fun x ↦ B2Space3.eval (ET3Space.u z) β x t) n)
      (Set.Icc 0 T) := by
    simpa only [Fourier.samarskiiIonkinCoeff_def] using continuousOn_integral_mul_right
      (B2Space3.continuousOn_eval (ET3Space.u z) β)
      (Fourier.contDiff_samarskiiIonkinDual β n 0).continuous.continuousOn
  exact (((ET3Space.continuousOn_evalA z).mul hu_c).add
    (continuousOn_fCoeff f hf_cont β n)).congr fun t _ ↦ by
      simp only [Pi.add_apply, Pi.mul_apply, modalForcing_def, fCoeff]

private lemma zeroModalRHS_bvp {T : ℝ} (δ₁ δ₂ β : ℝ) (φ ψ : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (z : ET3Space T) (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂)
    (hf_cont : ContinuousOn (Function.uncurry f) (rectDomain T)) :
    ContDiffOn ℝ 2 (y0Mod T δ₁ δ₂ β φ ψ f z) (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, iteratedDerivWithin 2 (y0Mod T δ₁ δ₂ β φ ψ f z) (Set.Icc 0 T) t =
        modalForcing β f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) 0 t) ∧
      y0Mod T δ₁ δ₂ β φ ψ f z 0 + δ₁ * y0Mod T δ₁ δ₂ β φ ψ f z T =
        Fourier.samarskiiIonkinCoeff β φ 0 ∧
      derivWithin (y0Mod T δ₁ δ₂ β φ ψ f z) (Set.Icc 0 T) 0 +
        δ₂ * derivWithin (y0Mod T δ₁ δ₂ β φ ψ f z) (Set.Icc 0 T) T =
        Fourier.samarskiiIonkinCoeff β ψ 0 := by
  rcases condC1_iff.mp hc1 with ⟨hδ₁, hδ₂, _⟩
  have hfwd := greenZero_bvp_forward hT hδ₁ hδ₂ (Fourier.samarskiiIonkinCoeff β φ 0)
    (Fourier.samarskiiIonkinCoeff β ψ 0) (continuousOn_modalForcing β z hf_cont 0)
  have heq : y0Mod T δ₁ δ₂ β φ ψ f z = fun t ↦ Fourier.samarskiiIonkinCoeff β φ 0 / (1 + δ₁) +
      (t - δ₁ * (T - t)) / ((1 + δ₁) * (1 + δ₂)) * Fourier.samarskiiIonkinCoeff β ψ 0 +
      ∫ τ in (0 : ℝ)..T, greenZero δ₁ δ₂ T t τ *
        modalForcing β f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) 0 τ :=
    funext fun t ↦ by rw [y0Mod, zeroModalRHS_def]
  rw [heq]; exact hfwd

private lemma oddModalRHS_bvp {T : ℝ} (δ₁ δ₂ β : ℝ) (φ ψ : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (z : ET3Space T) (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂)
    (hf_cont : ContinuousOn (Function.uncurry f) (rectDomain T)) (k : ℕ) :
    ContDiffOn ℝ 2 (yOddMod T δ₁ δ₂ β φ ψ f z k) (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, iteratedDerivWithin 2 (yOddMod T δ₁ δ₂ β φ ψ f z k) (Set.Icc 0 T) t +
        (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 * yOddMod T δ₁ δ₂ β φ ψ f z k t =
        modalForcing β f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) (2 * k + 1) t) ∧
      yOddMod T δ₁ δ₂ β φ ψ f z k 0 + δ₁ * yOddMod T δ₁ δ₂ β φ ψ f z k T =
        Fourier.samarskiiIonkinCoeff β φ (2 * k + 1) ∧
      derivWithin (yOddMod T δ₁ δ₂ β φ ψ f z k) (Set.Icc 0 T) 0 +
        δ₂ * derivWithin (yOddMod T δ₁ δ₂ β φ ψ f z k) (Set.Icc 0 T) T =
        Fourier.samarskiiIonkinCoeff β ψ (2 * k + 1) := by
  have hF := continuousOn_modalForcing β z hf_cont (2 * k + 1)
  have heq : yOddMod T δ₁ δ₂ β φ ψ f z k =
      harmonicModalSol T δ₁ δ₂ (Fourier.samarskiiIonkinCoeff β φ (2 * k + 1))
        (Fourier.samarskiiIonkinCoeff β ψ (2 * k + 1))
        (modalForcing β f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) (2 * k + 1)) k :=
    funext fun t ↦ by rw [yOddMod, oddModalRHS_def, harmonicModalSol_def, harmonicModalHom_def]
  rw [heq]
  exact (harmonicModalSol_iff hT hc1 k hF).mpr
    ⟨contDiffOn_two_harmonicModalSol hT k hF, fun _ _ ↦ rfl⟩

private lemma evenModalRHS_bvp {T : ℝ} (δ₁ δ₂ β : ℝ) (φ ψ : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (z : ET3Space T) (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂)
    (hf_cont : ContinuousOn (Function.uncurry f) (rectDomain T)) (k : ℕ) :
    ContDiffOn ℝ 2 (yEvenMod T δ₁ δ₂ β φ ψ f z k) (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, iteratedDerivWithin 2 (yEvenMod T δ₁ δ₂ β φ ψ f z k) (Set.Icc 0 T) t +
        (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 * yEvenMod T δ₁ δ₂ β φ ψ f z k t =
        modalForcing β f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) (2 * k + 2) t -
          2 * Fourier.samarskiiIonkinP β * Fourier.samarskiiIonkinFreq (k + 1) *
            yOddMod T δ₁ δ₂ β φ ψ f z k t) ∧
      yEvenMod T δ₁ δ₂ β φ ψ f z k 0 + δ₁ * yEvenMod T δ₁ δ₂ β φ ψ f z k T =
        Fourier.samarskiiIonkinCoeff β φ (2 * k + 2) ∧
      derivWithin (yEvenMod T δ₁ δ₂ β φ ψ f z k) (Set.Icc 0 T) 0 +
        δ₂ * derivWithin (yEvenMod T δ₁ δ₂ β φ ψ f z k) (Set.Icc 0 T) T =
        Fourier.samarskiiIonkinCoeff β ψ (2 * k + 2) := by
  have hyOdd_cont := (oddModalRHS_bvp δ₁ δ₂ β φ ψ f z hT hc1 hf_cont k).1.continuousOn
  have hF_even := continuousOn_modalForcing β z hf_cont (2 * k + 2)
  let c := 2 * Fourier.samarskiiIonkinP β * Fourier.samarskiiIonkinFreq (k + 1)
  let gE : ℝ → ℝ := fun τ ↦
    modalForcing β f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) (2 * k + 2) τ -
      c * yOddMod T δ₁ δ₂ β φ ψ f z k τ
  have hgE_cont : ContinuousOn gE (Set.Icc 0 T) :=
    (hF_even.sub (hyOdd_cont.const_smul c)).congr fun _ _ ↦ by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, gE]
  have heq : yEvenMod T δ₁ δ₂ β φ ψ f z k =
      harmonicModalSol T δ₁ δ₂ (Fourier.samarskiiIonkinCoeff β φ (2 * k + 2))
        (Fourier.samarskiiIonkinCoeff β ψ (2 * k + 2)) gE k := by
    ext t; rw [yEvenMod, evenModalRHS_def, harmonicModalSol_def, harmonicModalHom_def]
    have hi1 := intervalIntegrable_greenMode_mul (δ₁ := δ₁) (δ₂ := δ₂) hT.le k hF_even t
    have hi2 := (intervalIntegrable_greenMode_mul (δ₁ := δ₁) (δ₂ := δ₂) hT.le k hyOdd_cont t
      ).const_mul c
    have hsplit : ∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ * gE τ =
        (∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ *
          modalForcing β f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) (2 * k + 2) τ) -
          c * ∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ * yOddMod T δ₁ δ₂ β φ ψ f z k τ := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi1 hi2]
      exact intervalIntegral.integral_congr fun τ _ ↦ by dsimp only [gE]; ring
    dsimp only; rw [hsplit]; dsimp only [c, yOddMod]; ring
  rw [heq]
  exact (harmonicModalSol_iff hT hc1 k hgE_cont).mpr ⟨contDiffOn_two_harmonicModalSol hT k hgE_cont,
    fun _ _ ↦ rfl⟩

/-! ### 3. Uniform `ℓ¹` Derivative Bounds, Space-Time `C²` Regularity, and PDE `(1)` -/

private lemma one_le_freq_succ (k : ℕ) : (1 : ℝ) ≤ Fourier.samarskiiIonkinFreq (k + 1) := by
  rw [Fourier.samarskiiIonkinFreq_succ]; nlinarith [Nat.cast_nonneg (α := ℝ) k, Real.two_le_pi]

private lemma abs_primal_odd_le (β : ℝ) (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |Fourier.samarskiiIonkinPrimal β (2 * k + 1) x| ≤
      |Fourier.samarskiiIonkinP β| + |Fourier.samarskiiIonkinQ β| := by
  have hx1 : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  rw [Fourier.samarskiiIonkinPrimal_two_mul_add_one, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
    ((abs_add_le _ _).trans (by rw [abs_mul]; nlinarith [abs_nonneg (Fourier.samarskiiIonkinP β)]))

private lemma evalA_abs_le {T : ℝ} (z : ET3Space T) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    |ET3Space.evalA z τ| ≤ ‖ET3Space.a z‖ := by
  rw [ET3Space.evalA_of_mem_Icc z hτ]
  exact Real.norm_eq_abs _ ▸ ContinuousMap.norm_coe_le_norm (ET3Space.a z) ⟨τ, hτ⟩

private lemma abs_modeCoeff_le {T : ℝ} (w : ModeSeq2 T) (k : ℕ) (s : Set.Icc (0 : ℝ) T) :
    |(w k) s / Fourier.samarskiiIonkinFreq (k + 1) ^ 3| ≤
        ‖w k‖ / Fourier.samarskiiIonkinFreq (k + 1) ^ 3 ∧
      |(w k) s / Fourier.samarskiiIonkinFreq (k + 1) ^ 3| ≤
        ‖w k‖ / Fourier.samarskiiIonkinFreq (k + 1) := by
  have hp := Fourier.samarskiiIonkinFreq_succ_pos k
  have h1 := one_le_freq_succ k
  have hsq : Fourier.samarskiiIonkinFreq (k + 1) ≤ Fourier.samarskiiIonkinFreq (k + 1) ^ 3 := by
    have : 1 ≤ Fourier.samarskiiIonkinFreq (k + 1) ^ 2 := by nlinarith
    nlinarith
  have h3 : |(w k) s / Fourier.samarskiiIonkinFreq (k + 1) ^ 3| ≤
      ‖w k‖ / Fourier.samarskiiIonkinFreq (k + 1) ^ 3 := by
    rw [abs_div, abs_pow, abs_of_pos hp]
    exact div_le_div_of_nonneg_right
      (Real.norm_eq_abs _ ▸ ContinuousMap.norm_coe_le_norm (w k) s) (by positivity)
  exact ⟨h3, h3.trans (div_le_div_of_nonneg_left (norm_nonneg _) hp hsq)⟩

private lemma mode_linear_abs_le {T : ℝ} (u : B2Space3 T) (s : Set.Icc (0 : ℝ) T) (k : ℕ)
    {a b M : ℝ} (ha : |a| ≤ M * Fourier.samarskiiIonkinFreq (k + 1) ^ 2)
    (hb : |b| ≤ M * Fourier.samarskiiIonkinFreq (k + 1) ^ 2) :
    |B2Space3.oddCoeff u k s * a + B2Space3.evenCoeff u k s * b| ≤
      M * (‖B2Space3.oddModes u k‖ / Fourier.samarskiiIonkinFreq (k + 1) +
        ‖B2Space3.evenModes u k‖ / Fourier.samarskiiIonkinFreq (k + 1)) := by
  let lam := Fourier.samarskiiIonkinFreq (k + 1)
  have hp := Fourier.samarskiiIonkinFreq_succ_pos k
  have hodd : |B2Space3.oddCoeff u k s| ≤ ‖B2Space3.oddModes u k‖ / lam ^ 3 := by
    rw [B2Space3.oddCoeff_def]; exact (abs_modeCoeff_le (B2Space3.oddModes u) k s).1
  have heven : |B2Space3.evenCoeff u k s| ≤ ‖B2Space3.evenModes u k‖ / lam ^ 3 := by
    rw [B2Space3.evenCoeff_def]; exact (abs_modeCoeff_le (B2Space3.evenModes u) k s).1
  calc |B2Space3.oddCoeff u k s * a + B2Space3.evenCoeff u k s * b|
      ≤ |B2Space3.oddCoeff u k s| * |a| + |B2Space3.evenCoeff u k s| * |b| :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    _ ≤ (‖B2Space3.oddModes u k‖ / lam ^ 3) * (M * lam ^ 2) +
          (‖B2Space3.evenModes u k‖ / lam ^ 3) * (M * lam ^ 2) := by gcongr
    _ = M * (‖B2Space3.oddModes u k‖ / lam + ‖B2Space3.evenModes u k‖ / lam) := by
        field_simp [hp.ne']

private lemma modeTerm_abs_le_unit {T : ℝ} (u : B2Space3 T) (β : ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (s : Set.Icc (0 : ℝ) T) (k : ℕ) :
    |B2Space3.modeTerm u β x s k| ≤
      (|Fourier.samarskiiIonkinP β| + |Fourier.samarskiiIonkinQ β| + 1) *
        (‖B2Space3.oddModes u k‖ / Fourier.samarskiiIonkinFreq (k + 1) +
          ‖B2Space3.evenModes u k‖ / Fourier.samarskiiIonkinFreq (k + 1)) := by
  have h1_sq : (1 : ℝ) ≤ Fourier.samarskiiIonkinFreq (k + 1) ^ 2 := by
    have := one_le_freq_succ k; nlinarith
  have hM1 : (1 : ℝ) ≤ |Fourier.samarskiiIonkinP β| + |Fourier.samarskiiIonkinQ β| + 1 := by
    linarith [abs_nonneg (Fourier.samarskiiIonkinP β), abs_nonneg (Fourier.samarskiiIonkinQ β)]
  rw [B2Space3.modeTerm_def]; refine mode_linear_abs_le u s k ?_ ?_
  · exact ((abs_primal_odd_le β k hx).trans (by linarith)).trans
      (le_mul_of_one_le_right (by linarith) h1_sq)
  · rw [Fourier.samarskiiIonkinPrimal_two_mul_add_two]
    exact ((Real.abs_sin_le_one _).trans h1_sq).trans (le_mul_of_one_le_left (sq_nonneg _) hM1)

private lemma modeTermDeriv2_abs_le_unit {T : ℝ} (u : B2Space3 T) (β : ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (s : Set.Icc (0 : ℝ) T) (k : ℕ) :
    |B2Space3.modeTermDeriv2 u β x s k| ≤
      (3 * |Fourier.samarskiiIonkinP β| + |Fourier.samarskiiIonkinQ β| + 1) *
        (‖B2Space3.oddModes u k‖ / Fourier.samarskiiIonkinFreq (k + 1) +
          ‖B2Space3.evenModes u k‖ / Fourier.samarskiiIonkinFreq (k + 1)) := by
  let lam := Fourier.samarskiiIonkinFreq (k + 1)
  have hp := Fourier.samarskiiIonkinFreq_succ_pos k
  have hlam_sq : lam ≤ lam ^ 2 := by nlinarith [one_le_freq_succ k]
  rw [B2Space3.modeTermDeriv2_def]; refine mode_linear_abs_le u s k ?_ ?_
  · rw [Fourier.iteratedDeriv_two_samarskiiIonkinPrimal_two_mul_add_one]
    have h1 : |-lam ^ 2 * Fourier.samarskiiIonkinPrimal β (2 * k + 1) x| ≤
        (|Fourier.samarskiiIonkinP β| + |Fourier.samarskiiIonkinQ β|) * lam ^ 2 := by
      rw [abs_mul, abs_neg, abs_pow, abs_of_pos hp, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_primal_odd_le β k hx) (sq_nonneg lam)
    have h2 : |2 * Fourier.samarskiiIonkinP β * lam *
        Fourier.samarskiiIonkinPrimal β (2 * (k + 1)) x| ≤
        2 * |Fourier.samarskiiIonkinP β| * lam ^ 2 := by
      rw [Fourier.samarskiiIonkinPrimal_two_mul_succ, abs_mul, abs_mul, abs_mul,
        abs_of_pos zero_lt_two, abs_of_pos hp]
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans
        (mul_le_mul_of_nonneg_left hlam_sq (by positivity))
    exact (abs_sub _ _).trans ((add_le_add h1 h2).trans (by nlinarith [sq_nonneg lam]))
  · rw [show 2 * k + 2 = 2 * (k + 1) by omega,
      Fourier.iteratedDeriv_two_samarskiiIonkinPrimal_two_mul_succ,
      Fourier.samarskiiIonkinPrimal_two_mul_succ, abs_mul, abs_neg, abs_pow, abs_of_pos hp]
    exact (mul_le_of_le_one_right (sq_nonneg lam) (Real.abs_sin_le_one _)).trans
      (le_mul_of_one_le_left (sq_nonneg lam) (by
        linarith [abs_nonneg (Fourier.samarskiiIonkinP β),
          abs_nonneg (Fourier.samarskiiIonkinQ β)]))

private noncomputable def fL2Bound (T β : ℝ) (f : ℝ → ℝ → ℝ) (n k : ℕ) : ℝ :=
  ((∫ τ in (0 : ℝ)..T, (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 * fCoeff β f n τ) ^ 2) +
    1 / Fourier.samarskiiIonkinFreq (k + 1) ^ 2) / 2

private lemma modal_forcing_int_abs_le {T β : ℝ} {f : ℝ → ℝ → ℝ} (hT : 0 < T)
    (hf_cont : ContinuousOn (Function.uncurry f) (rectDomain T)) (n k : ℕ) :
    ∫ τ in (0 : ℝ)..T, |fCoeff β f n τ| ≤ Real.sqrt T * fL2Bound T β f n k := by
  let lam := Fourier.samarskiiIonkinFreq (k + 1)
  have hp := Fourier.samarskiiIonkinFreq_succ_pos k
  have hcs := integral_abs_le_sqrt_mul_sqrt_integral_sq hT (continuousOn_fCoeff f hf_cont β n)
  have hscale : ∫ τ in (0 : ℝ)..T, (fCoeff β f n τ) ^ 2 =
      (1 / lam ^ 2) ^ 2 * ∫ τ in (0 : ℝ)..T, (lam ^ 2 * fCoeff β f n τ) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun τ _ ↦ by
      rw [div_pow, one_pow, mul_pow, one_div, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero 2 (pow_ne_zero 2 hp.ne')), one_mul]
  rw [hscale, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hcs
  refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg T))
  let x := Real.sqrt (∫ τ in (0 : ℝ)..T, (lam ^ 2 * fCoeff β f n τ) ^ 2)
  have hx2 : x ^ 2 = ∫ τ in (0 : ℝ)..T, (lam ^ 2 * fCoeff β f n τ) ^ 2 :=
    Real.sq_sqrt (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _)
  have hinv : 1 / lam ^ 2 ≤ 1 / lam :=
    one_div_le_one_div_of_le hp (by nlinarith [one_le_freq_succ k])
  calc (1 / lam ^ 2) * x = x * (1 / lam ^ 2) := mul_comm _ _
    _ ≤ x * (1 / lam) := mul_le_mul_of_nonneg_left hinv (Real.sqrt_nonneg _)
    _ ≤ (x ^ 2 + (1 / lam) ^ 2) / 2 := by nlinarith [sq_nonneg (x - 1 / lam)]
    _ = fL2Bound T β f n k := by dsimp [fL2Bound]; rw [hx2, one_div, one_div, inv_pow]

private lemma abs_derivWithin_ode_le {T β : ℝ} {f : ℝ → ℝ → ℝ} (hT : 0 < T)
    (hf_cont : ContinuousOn (Function.uncurry f) (rectDomain T)) {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y (Set.Icc 0 T)) {M K : ℝ} (hM : 0 ≤ M)
    (hsup : ∀ τ ∈ Set.Icc 0 T, |y τ| ≤ M) (n k : ℕ) (hode : ∀ τ ∈ Set.Icc 0 T,
      |iteratedDerivWithin 2 y (Set.Icc 0 T) τ| ≤ K + |fCoeff β f n τ|)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |derivWithin y (Set.Icc 0 T) t| ≤ (2 / T) * M + T * K + Real.sqrt T * fL2Bound T β f n k := by
  have hmv := abs_derivWithin_le_of_contDiffOn_two hT hy ht
  have hsup_bd : (2 / T) * supNormIcc T y ≤ (2 / T) * M :=
    mul_le_mul_of_nonneg_left ((supNormIcc_le_iff hy.continuousOn hM).mpr hsup) (by positivity)
  have hf_c := (continuousOn_fCoeff f hf_cont β n).abs
  have hint_le : ∫ τ in (0 : ℝ)..T, |iteratedDerivWithin 2 y (Set.Icc 0 T) τ| ≤
      ∫ τ in (0 : ℝ)..T, (K + |fCoeff β f n τ|) :=
    intervalIntegral.integral_mono_on hT.le
      (((hasDerivWithinAt_of_contDiffOn_two hT hy).2.2.2.abs).mono
        (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable
      ((continuousOn_const.add hf_c).mono (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable hode
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((hf_c.mono (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
  linarith [modal_forcing_int_abs_le (β := β) hT hf_cont n k]

private lemma exists_summable_derivWithin_bounds {T δ₁ δ₂ β : ℝ} {φ ψ h : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ} {z : ET3Space T} (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1)
    (hf : CondC4 T β f) (hz : IsModalOperatorSolution T δ₁ δ₂ β φ ψ h f z) :
    (∃ C_odd : ℕ → ℝ, Summable C_odd ∧ ∀ k : ℕ, ∀ t ∈ Set.Icc 0 T,
      |derivWithin (yOddMod T δ₁ δ₂ β φ ψ f z k) (Set.Icc 0 T) t| ≤ C_odd k) ∧
    (∃ C_even : ℕ → ℝ, Summable C_even ∧ ∀ k : ℕ, ∀ t ∈ Set.Icc 0 T,
      |derivWithin (yEvenMod T δ₁ δ₂ β φ ψ f z k) (Set.Icc 0 T) t| ≤ C_even k) := by
  have hf_cont := (condC4_iff.mp hf).1
  have hmod := isModalOperatorSolution_iff.mp hz
  let u := ET3Space.u z
  let lam := fun k ↦ Fourier.samarskiiIonkinFreq (k + 1)
  have hyOdd_bd : ∀ k τ, τ ∈ Set.Icc 0 T →
      |yOddMod T δ₁ δ₂ β φ ψ f z k τ| ≤ ‖B2Space3.oddModes u k‖ / lam k ^ 3 ∧
      |yOddMod T δ₁ δ₂ β φ ψ f z k τ| ≤ ‖B2Space3.oddModes u k‖ / lam k := fun k τ hτ ↦ by
    have h' := abs_modeCoeff_le (B2Space3.oddModes (ET3Space.u z)) k ⟨τ, hτ⟩
    rw [← B2Space3.oddCoeff_def, (hmod τ hτ).2.1 k] at h'; exact h'
  have hyEven_bd : ∀ k τ, τ ∈ Set.Icc 0 T →
      |yEvenMod T δ₁ δ₂ β φ ψ f z k τ| ≤ ‖B2Space3.evenModes u k‖ / lam k ^ 3 ∧
      |yEvenMod T δ₁ δ₂ β φ ψ f z k τ| ≤ ‖B2Space3.evenModes u k‖ / lam k := fun k τ hτ ↦ by
    have h' := abs_modeCoeff_le (B2Space3.evenModes (ET3Space.u z)) k ⟨τ, hτ⟩
    rw [← B2Space3.evenCoeff_def, (hmod τ hτ).2.2.1 k] at h'; exact h'
  let C_odd : ℕ → ℝ := fun k ↦
    (2 / T + T * (‖ET3Space.a z‖ + 1)) * (‖B2Space3.oddModes u k‖ / lam k) +
      Real.sqrt T * fL2Bound T β f (2 * k + 1) k
  let C_even : ℕ → ℝ := fun k ↦
    (2 / T + T * (‖ET3Space.a z‖ + 1)) * (‖B2Space3.evenModes u k‖ / lam k) +
      T * |2 * Fourier.samarskiiIonkinP β| * (‖B2Space3.oddModes u k‖ / lam k) +
      Real.sqrt T * fL2Bound T β f (2 * k + 2) k
  have hS_odd : Summable C_odd :=
    ((ModeSeq2.summable_norm_div_freq (B2Space3.oddModes u)).mul_left _).add
      ((((condC4_odd_modal_l2_bound hT hf).1.add
        Fourier.summable_one_div_samarskiiIonkinFreq_succ_sq).div_const 2).mul_left _)
  have hS_even : Summable C_even :=
    (((ModeSeq2.summable_norm_div_freq (B2Space3.evenModes u)).mul_left _).add
      ((ModeSeq2.summable_norm_div_freq (B2Space3.oddModes u)).mul_left _)).add
      ((((condC4_even_modal_l2_bound hT hβ hf).1.add
        Fourier.summable_one_div_samarskiiIonkinFreq_succ_sq).div_const 2).mul_left _)
  refine ⟨⟨C_odd, hS_odd, fun k t ht ↦ ?_⟩, ⟨C_even, hS_even, fun k t ht ↦ ?_⟩⟩
  · have hp := Fourier.samarskiiIonkinFreq_succ_pos k
    obtain ⟨hc2, hode, _, _⟩ := oddModalRHS_bvp δ₁ δ₂ β φ ψ f z hT hc1 hf_cont k
    refine (abs_derivWithin_ode_le hT hf_cont hc2 (M := ‖B2Space3.oddModes u k‖ / lam k)
      (K := (‖ET3Space.a z‖ + 1) * (‖B2Space3.oddModes u k‖ / lam k)) (by positivity)
      (fun τ hτ ↦ (hyOdd_bd k τ hτ).2) (2 * k + 1) k (fun τ hτ ↦ ?_) ht).trans_eq
      (by dsimp only [C_odd, lam]; ring)
    have hF := hode τ hτ
    rw [modalForcing_def, B2Space3.samarskiiIonkinCoeff_eval_odd u hβ hτ k, (hmod τ hτ).2.1 k] at hF
    have heq : iteratedDerivWithin 2 (yOddMod T δ₁ δ₂ β φ ψ f z k) (Set.Icc 0 T) τ =
        ET3Space.evalA z τ * yOddMod T δ₁ δ₂ β φ ψ f z k τ -
          lam k ^ 2 * yOddMod T δ₁ δ₂ β φ ψ f z k τ + fCoeff β f (2 * k + 1) τ := by
      dsimp only [yOddMod, fCoeff, lam, u] at hF ⊢; linarith
    have h1 : |ET3Space.evalA z τ * yOddMod T δ₁ δ₂ β φ ψ f z k τ| ≤
        ‖ET3Space.a z‖ * (‖B2Space3.oddModes u k‖ / lam k) := by
      rw [abs_mul]
      exact mul_le_mul (evalA_abs_le z hτ) (hyOdd_bd k τ hτ).2 (abs_nonneg _) (norm_nonneg _)
    have h2 : |lam k ^ 2 * yOddMod T δ₁ δ₂ β φ ψ f z k τ| ≤ ‖B2Space3.oddModes u k‖ / lam k := by
      rw [abs_mul, abs_of_pos (sq_pos_of_pos hp)]
      calc lam k ^ 2 * |yOddMod T δ₁ δ₂ β φ ψ f z k τ|
          ≤ lam k ^ 2 * (‖B2Space3.oddModes u k‖ / lam k ^ 3) :=
            mul_le_mul_of_nonneg_left (hyOdd_bd k τ hτ).1 (sq_nonneg _)
        _ = ‖B2Space3.oddModes u k‖ / lam k := by field_simp [hp.ne']
    rw [heq]
    have ha1 := abs_add_le (ET3Space.evalA z τ * yOddMod T δ₁ δ₂ β φ ψ f z k τ -
      lam k ^ 2 * yOddMod T δ₁ δ₂ β φ ψ f z k τ) (fCoeff β f (2 * k + 1) τ)
    have ha2 := abs_sub (ET3Space.evalA z τ * yOddMod T δ₁ δ₂ β φ ψ f z k τ)
      (lam k ^ 2 * yOddMod T δ₁ δ₂ β φ ψ f z k τ)
    linarith
  · have hp := Fourier.samarskiiIonkinFreq_succ_pos k
    obtain ⟨hc2, hode, _, _⟩ := evenModalRHS_bvp δ₁ δ₂ β φ ψ f z hT hc1 hf_cont k
    refine (abs_derivWithin_ode_le hT hf_cont hc2 (M := ‖B2Space3.evenModes u k‖ / lam k)
      (K := (‖ET3Space.a z‖ + 1) * (‖B2Space3.evenModes u k‖ / lam k) +
        |2 * Fourier.samarskiiIonkinP β| * (‖B2Space3.oddModes u k‖ / lam k)) (by positivity)
      (fun τ hτ ↦ (hyEven_bd k τ hτ).2) (2 * k + 2) k (fun τ hτ ↦ ?_) ht).trans_eq
      (by dsimp only [C_even, lam]; ring)
    have hF := hode τ hτ
    rw [modalForcing_def, B2Space3.samarskiiIonkinCoeff_eval_even u hβ hτ k,
      (hmod τ hτ).2.2.1 k] at hF
    have heq : iteratedDerivWithin 2 (yEvenMod T δ₁ δ₂ β φ ψ f z k) (Set.Icc 0 T) τ =
        ET3Space.evalA z τ * yEvenMod T δ₁ δ₂ β φ ψ f z k τ -
          lam k ^ 2 * yEvenMod T δ₁ δ₂ β φ ψ f z k τ -
          2 * Fourier.samarskiiIonkinP β * lam k * yOddMod T δ₁ δ₂ β φ ψ f z k τ +
          fCoeff β f (2 * k + 2) τ := by
      dsimp only [yEvenMod, yOddMod, fCoeff, lam, u] at hF ⊢; linarith
    have h1 : |ET3Space.evalA z τ * yEvenMod T δ₁ δ₂ β φ ψ f z k τ| ≤
        ‖ET3Space.a z‖ * (‖B2Space3.evenModes u k‖ / lam k) := by
      rw [abs_mul]
      exact mul_le_mul (evalA_abs_le z hτ) (hyEven_bd k τ hτ).2 (abs_nonneg _) (norm_nonneg _)
    have h2 : |lam k ^ 2 * yEvenMod T δ₁ δ₂ β φ ψ f z k τ| ≤ ‖B2Space3.evenModes u k‖ / lam k := by
      rw [abs_mul, abs_of_pos (sq_pos_of_pos hp)]
      calc lam k ^ 2 * |yEvenMod T δ₁ δ₂ β φ ψ f z k τ|
          ≤ lam k ^ 2 * (‖B2Space3.evenModes u k‖ / lam k ^ 3) :=
            mul_le_mul_of_nonneg_left (hyEven_bd k τ hτ).1 (sq_nonneg _)
        _ = ‖B2Space3.evenModes u k‖ / lam k := by field_simp [hp.ne']
    have h3 : |2 * Fourier.samarskiiIonkinP β * lam k * yOddMod T δ₁ δ₂ β φ ψ f z k τ| ≤
        |2 * Fourier.samarskiiIonkinP β| * (‖B2Space3.oddModes u k‖ / lam k) := by
      rw [mul_assoc _ (lam k) _, abs_mul, abs_mul (lam k), abs_of_pos hp]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc lam k * |yOddMod T δ₁ δ₂ β φ ψ f z k τ|
          ≤ lam k * (‖B2Space3.oddModes u k‖ / lam k ^ 3) :=
            mul_le_mul_of_nonneg_left (hyOdd_bd k τ hτ).1 hp.le
        _ = ‖B2Space3.oddModes u k‖ / lam k ^ 2 := by field_simp [hp.ne']
        _ ≤ ‖B2Space3.oddModes u k‖ / lam k :=
            div_le_div_of_nonneg_left (norm_nonneg _) hp (by nlinarith [one_le_freq_succ k])
    rw [heq]
    have ha1 := abs_add_le (ET3Space.evalA z τ * yEvenMod T δ₁ δ₂ β φ ψ f z k τ -
        lam k ^ 2 * yEvenMod T δ₁ δ₂ β φ ψ f z k τ -
        2 * Fourier.samarskiiIonkinP β * lam k * yOddMod T δ₁ δ₂ β φ ψ f z k τ)
      (fCoeff β f (2 * k + 2) τ)
    have ha2 := abs_sub (ET3Space.evalA z τ * yEvenMod T δ₁ δ₂ β φ ψ f z k τ -
      lam k ^ 2 * yEvenMod T δ₁ δ₂ β φ ψ f z k τ)
      (2 * Fourier.samarskiiIonkinP β * lam k * yOddMod T δ₁ δ₂ β φ ψ f z k τ)
    have ha3 := abs_sub (ET3Space.evalA z τ * yEvenMod T δ₁ δ₂ β φ ψ f z k τ)
      (lam k ^ 2 * yEvenMod T δ₁ δ₂ β φ ψ f z k τ)
    linarith

private noncomputable def v1Series (T δ₁ δ₂ β : ℝ) (φ ψ : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (z : ET3Space T) (x t : ℝ) : ℝ :=
  derivWithin (y0Mod T δ₁ δ₂ β φ ψ f z) (Set.Icc 0 T) t * Fourier.samarskiiIonkinPrimal β 0 x +
    ∑' k : ℕ,
      (derivWithin (yOddMod T δ₁ δ₂ β φ ψ f z k) (Set.Icc 0 T) t *
        Fourier.samarskiiIonkinPrimal β (2 * k + 1) x +
      derivWithin (yEvenMod T δ₁ δ₂ β φ ψ f z k) (Set.Icc 0 T) t *
        Fourier.samarskiiIonkinPrimal β (2 * k + 2) x)

private lemma v1_term_abs_le {β : ℝ} (c₁ c₂ C₁ C₂ : ℕ → ℝ) (k : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hc₁ : |c₁ k| ≤ C₁ k) (hc₂ : |c₂ k| ≤ C₂ k) :
    |c₁ k * Fourier.samarskiiIonkinPrimal β (2 * k + 1) x +
      c₂ k * Fourier.samarskiiIonkinPrimal β (2 * k + 2) x| ≤
      (|Fourier.samarskiiIonkinP β| + |Fourier.samarskiiIonkinQ β|) * C₁ k + C₂ k := by
  have hX1 := abs_primal_odd_le β k hx
  have hX2 : |Fourier.samarskiiIonkinPrimal β (2 * k + 2) x| ≤ 1 := by
    rw [Fourier.samarskiiIonkinPrimal_two_mul_add_two]; exact Real.abs_sin_le_one _
  calc |c₁ k * Fourier.samarskiiIonkinPrimal β (2 * k + 1) x +
        c₂ k * Fourier.samarskiiIonkinPrimal β (2 * k + 2) x|
      ≤ |c₁ k| * |Fourier.samarskiiIonkinPrimal β (2 * k + 1) x| +
          |c₂ k| * |Fourier.samarskiiIonkinPrimal β (2 * k + 2) x| :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    _ ≤ C₁ k * (|Fourier.samarskiiIonkinP β| + |Fourier.samarskiiIonkinQ β|) + C₂ k * 1 := by
        gcongr; exacts [(abs_nonneg _).trans hc₁, (abs_nonneg _).trans hc₂]
    _ = _ := by ring

private lemma derivWithin_ftc_mul {T : ℝ} (hT : 0 < T) {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y (Set.Icc 0 T)) (c : ℝ) {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    ∫ τ in (0 : ℝ)..s, derivWithin y (Set.Icc 0 T) τ * c = (y s - y 0) * c := by
  have hd := hasDerivWithinAt_of_contDiffOn_two hT hy
  rw [intervalIntegral.integral_mul_const,
    integral_eq_sub_of_hasDerivWithinAt_Icc hy.continuousOn hd.2.2.1 hd.1 ⟨le_rfl, hT.le⟩ hs hs.1]

private lemma iteratedDerivWithin_ftc_mul {T : ℝ} (hT : 0 < T) {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y (Set.Icc 0 T)) (c : ℝ) {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    (derivWithin y (Set.Icc 0 T) s - derivWithin y (Set.Icc 0 T) 0) * c =
      ∫ τ in (0 : ℝ)..s, iteratedDerivWithin 2 y (Set.Icc 0 T) τ * c := by
  have hd := hasDerivWithinAt_of_contDiffOn_two hT hy
  rw [intervalIntegral.integral_mul_const,
    integral_eq_sub_of_hasDerivWithinAt_Icc hd.2.2.1 hd.2.2.2 hd.2.1 ⟨le_rfl, hT.le⟩ hs hs.1]

private lemma v1_continuousOn_and_hasDerivWithinAt_u {T δ₁ δ₂ β : ℝ} {φ ψ h : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ} {z : ET3Space T} (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1)
    (hf : CondC4 T β f) (hz : IsModalOperatorSolution T δ₁ δ₂ β φ ψ h f z) :
    ContinuousOn (Function.uncurry (v1Series T δ₁ δ₂ β φ ψ f z)) (rectDomain T) ∧
    (∀ x ∈ Set.Icc 0 1, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s ↦ B2Space3.eval (ET3Space.u z) β x s)
        (v1Series T δ₁ δ₂ β φ ψ f z x t) (Set.Icc 0 T) t) := by
  have hf_cont := (condC4_iff.mp hf).1
  let y0 := y0Mod T δ₁ δ₂ β φ ψ f z
  let yO := yOddMod T δ₁ δ₂ β φ ψ f z
  let yE := yEvenMod T δ₁ δ₂ β φ ψ f z
  let X := Fourier.samarskiiIonkinPrimal β
  have hy0_c2 : ContDiffOn ℝ 2 y0 (Set.Icc 0 T) :=
    (zeroModalRHS_bvp δ₁ δ₂ β φ ψ f z hT hc1 hf_cont).1
  have hyO_c2 : ∀ k, ContDiffOn ℝ 2 (yO k) (Set.Icc 0 T) := fun k ↦
    (oddModalRHS_bvp δ₁ δ₂ β φ ψ f z hT hc1 hf_cont k).1
  have hyE_c2 : ∀ k, ContDiffOn ℝ 2 (yE k) (Set.Icc 0 T) := fun k ↦
    (evenModalRHS_bvp δ₁ δ₂ β φ ψ f z hT hc1 hf_cont k).1
  obtain ⟨⟨C_odd, hS_odd, hbd_odd⟩, ⟨C_even, hS_even, hbd_even⟩⟩ :=
    exists_summable_derivWithin_bounds hT hc1 hβ hf hz
  let M : ℕ → ℝ := fun k ↦
    (|Fourier.samarskiiIonkinP β| + |Fourier.samarskiiIonkinQ β|) * C_odd k + C_even k
  have hS_M : Summable M := (hS_odd.mul_left _).add hS_even
  have hM_nn : ∀ k, 0 ≤ M k := fun k ↦ by
    have h1 := (abs_nonneg _).trans (hbd_odd k 0 ⟨le_rfl, hT.le⟩)
    have h2 := (abs_nonneg _).trans (hbd_even k 0 ⟨le_rfl, hT.le⟩)
    dsimp [M]; positivity
  have hterm_cont : ∀ k : ℕ, ContinuousOn (fun p : ℝ × ℝ ↦
      derivWithin (yO k) (Set.Icc 0 T) p.2 * X (2 * k + 1) p.1 +
        derivWithin (yE k) (Set.Icc 0 T) p.2 * X (2 * k + 2) p.1) (rectDomain T) := fun k ↦
    (((hasDerivWithinAt_of_contDiffOn_two hT (hyO_c2 k)).2.2.1.comp continuousOn_snd
      fun p hp ↦ (mem_rectDomain.mp hp).2).mul
      ((Fourier.contDiff_samarskiiIonkinPrimal β (2 * k + 1) 0).continuous.comp
        continuous_fst).continuousOn).add
    (((hasDerivWithinAt_of_contDiffOn_two hT (hyE_c2 k)).2.2.1.comp continuousOn_snd
      fun p hp ↦ (mem_rectDomain.mp hp).2).mul
      ((Fourier.contDiff_samarskiiIonkinPrimal β (2 * k + 2) 0).continuous.comp
        continuous_fst).continuousOn)
  have hterm_bd : ∀ k : ℕ, ∀ p ∈ rectDomain T,
      ‖derivWithin (yO k) (Set.Icc 0 T) p.2 * X (2 * k + 1) p.1 +
        derivWithin (yE k) (Set.Icc 0 T) p.2 * X (2 * k + 2) p.1‖ ≤ M k := fun k p hp ↦ by
    rw [mem_rectDomain] at hp; rw [Real.norm_eq_abs]
    exact v1_term_abs_le (fun j ↦ derivWithin (yO j) (Set.Icc 0 T) p.2)
      (fun j ↦ derivWithin (yE j) (Set.Icc 0 T) p.2)
      C_odd C_even k hp.1 (hbd_odd k p.2 hp.2) (hbd_even k p.2 hp.2)
  have hv1_cont : ContinuousOn (Function.uncurry (v1Series T δ₁ δ₂ β φ ψ f z)) (rectDomain T) :=
    (((hasDerivWithinAt_of_contDiffOn_two hT hy0_c2).2.2.1.comp continuousOn_snd
      fun p hp ↦ (mem_rectDomain.mp hp).2).mul
      ((Fourier.contDiff_samarskiiIonkinPrimal β 0 0).continuous.comp
        continuous_fst).continuousOn).add
      (continuousOn_tsum hterm_cont hS_M hterm_bd)
  refine ⟨hv1_cont, fun x hx t ht ↦ ?_⟩
  have hmod := isModalOperatorSolution_iff.mp hz
  let g : ℕ → C(ℝ, ℝ) := fun k ↦
    ⟨fun τ ↦ derivWithin (yO k) (Set.Icc 0 T) (clampIcc 0 T τ) * X (2 * k + 1) x +
      derivWithin (yE k) (Set.Icc 0 T) (clampIcc 0 T τ) * X (2 * k + 2) x,
      (((hasDerivWithinAt_of_contDiffOn_two hT (hyO_c2 k)).2.2.1.comp_continuous
        (continuous_clampIcc 0 T) (clampIcc_mem hT.le)).mul continuous_const).add
        (((hasDerivWithinAt_of_contDiffOn_two hT (hyE_c2 k)).2.2.1.comp_continuous
          (continuous_clampIcc 0 T) (clampIcc_mem hT.le)).mul continuous_const)⟩
  have hv1_int : ∀ s ∈ Set.Icc 0 T,
      ∫ τ in (0 : ℝ)..s, v1Series T δ₁ δ₂ β φ ψ f z x τ =
        B2Space3.eval (ET3Space.u z) β x s - B2Space3.eval (ET3Space.u z) β x 0 := fun s hs ↦ by
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
    let Ks : TopologicalSpace.Compacts ℝ := ⟨uIcc 0 s, isCompact_uIcc⟩
    have hgs_sum : Summable (fun k : ℕ ↦ ‖(g k).restrict Ks‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦
        (ContinuousMap.norm_le _ (hM_nn k)).mpr fun τ ↦
          hterm_bd k (x, clampIcc 0 T τ.1) (mem_rectDomain.mpr ⟨hx, clampIcc_mem hT.le τ.1⟩)) hS_M
    have hg0_int : IntervalIntegrable
        (fun τ ↦ derivWithin y0 (Set.Icc 0 T) τ * X 0 x) volume 0 s :=
      (((hasDerivWithinAt_of_contDiffOn_two hT hy0_c2).2.2.1.mul_const _).mono
        (by rw [uIcc_of_le hs.1]; exact Set.Icc_subset_Icc le_rfl hs.2)).intervalIntegrable
    have hgs_int : IntervalIntegrable (fun τ ↦ ∑' k, (g k) τ) volume 0 s :=
      (continuousOn_tsum (fun k ↦ (g k).continuous.continuousOn) hS_M
        fun k τ _ ↦ hterm_bd k (x, clampIcc 0 T τ)
          (mem_rectDomain.mpr ⟨hx, clampIcc_mem hT.le τ⟩)).intervalIntegrable
    have hcongr_v1 : Set.EqOn (fun τ ↦ v1Series T δ₁ δ₂ β φ ψ f z x τ)
        (fun τ ↦ derivWithin y0 (Set.Icc 0 T) τ * X 0 x + ∑' k, (g k) τ) (uIcc 0 s) :=
      fun τ hτ ↦ by
        rw [uIcc_of_le hs.1] at hτ
        simp only [v1Series, g, ContinuousMap.coe_mk,
          clampIcc_eq_of_mem (⟨hτ.1, hτ.2.trans hs.2⟩ : τ ∈ Set.Icc 0 T), y0, yO, yE, X]
    have hterm_int : ∀ k, ∫ τ in (0 : ℝ)..s, (g k) τ =
        B2Space3.modeTerm (ET3Space.u z) β x ⟨s, hs⟩ k -
          B2Space3.modeTerm (ET3Space.u z) β x ⟨0, h0_mem⟩ k := fun k ↦ by
      have hsub_c : Set.EqOn (fun τ ↦ (g k) τ) (fun τ ↦
          derivWithin (yO k) (Set.Icc 0 T) τ * X (2 * k + 1) x +
            derivWithin (yE k) (Set.Icc 0 T) τ * X (2 * k + 2) x) (uIcc 0 s) := fun τ hτ ↦ by
        rw [uIcc_of_le hs.1] at hτ
        simp only [g, ContinuousMap.coe_mk, clampIcc_eq_of_mem ⟨hτ.1, hτ.2.trans hs.2⟩]
      have ho_i : IntervalIntegrable (fun τ ↦
          derivWithin (yO k) (Set.Icc 0 T) τ * X (2 * k + 1) x) volume 0 s :=
        (((hasDerivWithinAt_of_contDiffOn_two hT (hyO_c2 k)).2.2.1.mul_const _).mono
          (by rw [uIcc_of_le hs.1]; exact Set.Icc_subset_Icc le_rfl hs.2)).intervalIntegrable
      have he_i : IntervalIntegrable (fun τ ↦
          derivWithin (yE k) (Set.Icc 0 T) τ * X (2 * k + 2) x) volume 0 s :=
        (((hasDerivWithinAt_of_contDiffOn_two hT (hyE_c2 k)).2.2.1.mul_const _).mono
          (by rw [uIcc_of_le hs.1]; exact Set.Icc_subset_Icc le_rfl hs.2)).intervalIntegrable
      rw [intervalIntegral.integral_congr hsub_c, intervalIntegral.integral_add ho_i he_i,
        derivWithin_ftc_mul hT (hyO_c2 k) _ hs, derivWithin_ftc_mul hT (hyE_c2 k) _ hs,
        B2Space3.modeTerm_def, B2Space3.modeTerm_def]
      dsimp only [yO, yE, yOddMod, yEvenMod, X]
      rw [(hmod s hs).2.1 k, (hmod 0 h0_mem).2.1 k, (hmod s hs).2.2.1 k, (hmod 0 h0_mem).2.2.1 k]
      ring
    rw [intervalIntegral.integral_congr hcongr_v1, intervalIntegral.integral_add hg0_int hgs_int,
      derivWithin_ftc_mul hT hy0_c2 _ hs,
      (intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm
        (a := (0 : ℝ)) (b := s) (f := g) hgs_sum).symm,
      tsum_congr hterm_int, (B2Space3.summable_modeTerm (ET3Space.u z) β x ⟨s, hs⟩).tsum_sub
        (B2Space3.summable_modeTerm (ET3Space.u z) β x ⟨0, h0_mem⟩),
      B2Space3.eval_of_mem_Icc (ET3Space.u z) β x hs,
      B2Space3.eval_of_mem_Icc (ET3Space.u z) β x h0_mem]
    dsimp only [y0, y0Mod, X]; rw [(hmod s hs).1, (hmod 0 h0_mem).1]; ring
  have hv1_x_cont : ContinuousOn (fun s ↦ v1Series T δ₁ δ₂ β φ ψ f z x s) (Set.Icc 0 T) :=
    hv1_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun s hs ↦ mem_rectDomain.mpr ⟨hx, hs⟩
  exact ((hasDerivWithinAt_integral_Icc hT.le hv1_x_cont ht).const_add
    (B2Space3.eval (ET3Space.u z) β x 0)).congr
    (fun s hs ↦ by rw [hv1_int s hs]; ring) (by rw [hv1_int t ht]; ring)

private lemma hasDerivWithinAt_v1_time {T δ₁ δ₂ β : ℝ} {φ ψ h : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    {z : ET3Space T} (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1)
    (hf : CondC4 T β f) (hz : IsModalOperatorSolution T δ₁ δ₂ β φ ψ h f z)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun s ↦ v1Series T δ₁ δ₂ β φ ψ f z x s)
      (iteratedDerivWithin 2 (fun y ↦ B2Space3.eval (ET3Space.u z) β y t) (Set.Icc 0 1) x +
        ET3Space.evalA z t * B2Space3.eval (ET3Space.u z) β x t + f x t) (Set.Icc 0 T) t := by
  have hf_cont := (condC4_iff.mp hf).1
  let u := ET3Space.u z
  let X := Fourier.samarskiiIonkinPrimal β
  let P := |Fourier.samarskiiIonkinP β|
  let Q := |Fourier.samarskiiIonkinQ β|
  have hy0_bvp := zeroModalRHS_bvp δ₁ δ₂ β φ ψ f z hT hc1 hf_cont
  have hyO_bvp := oddModalRHS_bvp δ₁ δ₂ β φ ψ f z hT hc1 hf_cont
  have hyE_bvp := evenModalRHS_bvp δ₁ δ₂ β φ ψ f z hT hc1 hf_cont
  obtain ⟨⟨C_odd, hS_odd, hbd_odd⟩, ⟨C_even, hS_even, hbd_even⟩⟩ :=
    exists_summable_derivWithin_bounds hT hc1 hβ hf hz
  have hmod := isModalOperatorSolution_iff.mp hz
  let W : ℝ → ℝ := fun τ ↦
    iteratedDerivWithin 2 (fun y ↦ B2Space3.eval u β y τ) (Set.Icc 0 1) x +
      ET3Space.evalA z τ * B2Space3.eval u β x τ + f x τ
  have hW_cont : ContinuousOn W (Set.Icc 0 T) :=
    (((B2Space3.continuousOn_iteratedDerivWithin_two_eval_space u β).comp
      (continuousOn_const.prodMk continuousOn_id) fun τ hτ ↦ mem_rectDomain.mpr ⟨hx, hτ⟩).add
      ((ET3Space.continuousOn_evalA z).mul ((B2Space3.continuousOn_eval u β).comp
        (continuousOn_const.prodMk continuousOn_id)
        fun τ hτ ↦ mem_rectDomain.mpr ⟨hx, hτ⟩))).add
      (hf_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun τ hτ ↦ mem_rectDomain.mpr ⟨hx, hτ⟩)
  have hsum_v1 : ∀ r ∈ Set.Icc 0 T, Summable (fun k ↦
      derivWithin (yOddMod T δ₁ δ₂ β φ ψ f z k) (Set.Icc 0 T) r * X (2 * k + 1) x +
      derivWithin (yEvenMod T δ₁ δ₂ β φ ψ f z k) (Set.Icc 0 T) r * X (2 * k + 2) x) := fun r hr ↦
    Summable.of_norm_bounded ((hS_odd.mul_left (P + Q)).add hS_even) fun k ↦ by
      rw [Real.norm_eq_abs]
      exact v1_term_abs_le (fun j ↦ derivWithin (yOddMod T δ₁ δ₂ β φ ψ f z j) (Set.Icc 0 T) r)
        (fun j ↦ derivWithin (yEvenMod T δ₁ δ₂ β φ ψ f z j) (Set.Icc 0 T) r)
        C_odd C_even k hx (hbd_odd k r hr) (hbd_even k r hr)
  have hv1_int : ∀ s ∈ Set.Icc 0 T,
      v1Series T δ₁ δ₂ β φ ψ f z x s - v1Series T δ₁ δ₂ β φ ψ f z x 0 =
        ∫ τ in (0 : ℝ)..s, W τ := fun s hs ↦ by
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
    let sCl : ℝ → Set.Icc (0 : ℝ) T := fun τ ↦ ⟨clampIcc 0 T τ, clampIcc_mem hT.le τ⟩
    let F : ℕ → ℝ → ℝ := fun k τ ↦
      B2Space3.modeTermDeriv2 u β x (sCl τ) k +
        ET3Space.evalA z (clampIcc 0 T τ) * B2Space3.modeTerm u β x (sCl τ) k +
        (fCoeff β f (2 * k + 1) (clampIcc 0 T τ) * X (2 * k + 1) x +
          fCoeff β f (2 * k + 2) (clampIcc 0 T τ) * X (2 * k + 2) x)
    have hF_cont : ∀ k : ℕ, Continuous (F k) := fun k ↦ by
      have hsCl := Continuous.subtype_mk (continuous_clampIcc 0 T) (clampIcc_mem hT.le)
      have ho_c : Continuous (fun τ ↦ B2Space3.oddCoeff u k (sCl τ)) := by
        simp only [B2Space3.oddCoeff_def]
        exact ((B2Space3.oddModes u k).continuous.comp hsCl).div_const _
      have he_c : Continuous (fun τ ↦ B2Space3.evenCoeff u k (sCl τ)) := by
        simp only [B2Space3.evenCoeff_def]
        exact ((B2Space3.evenModes u k).continuous.comp hsCl).div_const _
      have hmt2 : Continuous (fun τ ↦ B2Space3.modeTermDeriv2 u β x (sCl τ) k) := by
        simp only [B2Space3.modeTermDeriv2_def]
        exact (ho_c.mul continuous_const).add (he_c.mul continuous_const)
      have hmt0 : Continuous (fun τ ↦ B2Space3.modeTerm u β x (sCl τ) k) := by
        simp only [B2Space3.modeTerm_def]
        exact (ho_c.mul continuous_const).add (he_c.mul continuous_const)
      have ha_c := (ET3Space.continuousOn_evalA z).comp_continuous (continuous_clampIcc 0 T)
        (clampIcc_mem hT.le)
      have hf1_c := (continuousOn_fCoeff f hf_cont β (2 * k + 1)).comp_continuous
        (continuous_clampIcc 0 T) (clampIcc_mem hT.le)
      have hf2_c := (continuousOn_fCoeff f hf_cont β (2 * k + 2)).comp_continuous
        (continuous_clampIcc 0 T) (clampIcc_mem hT.le)
      exact (hmt2.add (ha_c.mul hmt0)).add
        ((hf1_c.mul continuous_const).add (hf2_c.mul continuous_const))
    have hF_int : ∀ k : ℕ, Integrable (F k) (volume.restrict (Set.Ioc 0 s)) := fun k ↦
      (hF_cont k).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hF_eq_ode : ∀ k : ℕ, ∀ τ ∈ Set.Icc 0 T,
        iteratedDerivWithin 2 (yOddMod T δ₁ δ₂ β φ ψ f z k) (Set.Icc 0 T) τ * X (2 * k + 1) x +
          iteratedDerivWithin 2 (yEvenMod T δ₁ δ₂ β φ ψ f z k) (Set.Icc 0 T) τ *
            X (2 * k + 2) x = F k τ := fun k τ hτ ↦ by
      have hsCl_τ : sCl τ = ⟨τ, hτ⟩ := by ext; exact clampIcc_eq_of_mem hτ
      have hodd_τ := (hyO_bvp k).2.1 τ hτ
      have heven_τ := (hyE_bvp k).2.1 τ hτ
      have hyO_c : yOddMod T δ₁ δ₂ β φ ψ f z k τ = B2Space3.oddCoeff u k ⟨τ, hτ⟩ := by
        dsimp only [yOddMod, u]; exact ((hmod τ hτ).2.1 k).symm
      have hyE_c : yEvenMod T δ₁ δ₂ β φ ψ f z k τ = B2Space3.evenCoeff u k ⟨τ, hτ⟩ := by
        dsimp only [yEvenMod, u]; exact ((hmod τ hτ).2.2.1 k).symm
      rw [modalForcing_def, B2Space3.samarskiiIonkinCoeff_eval_odd u hβ hτ k, ← hyO_c] at hodd_τ
      rw [modalForcing_def, B2Space3.samarskiiIonkinCoeff_eval_even u hβ hτ k, ← hyE_c] at heven_τ
      rw [eq_sub_iff_add_eq.mpr hodd_τ, eq_sub_iff_add_eq.mpr heven_τ, hyO_c, hyE_c]
      dsimp only [F, fCoeff, X]
      rw [clampIcc_eq_of_mem hτ, hsCl_τ, B2Space3.modeTermDeriv2_def, B2Space3.modeTerm_def,
        Fourier.iteratedDeriv_two_samarskiiIonkinPrimal_two_mul_add_one,
        show 2 * k + 2 = 2 * (k + 1) by omega,
        Fourier.iteratedDeriv_two_samarskiiIonkinPrimal_two_mul_succ,
        show Fourier.samarskiiIonkinPrimal β (2 * (k + 1)) x =
          Fourier.samarskiiIonkinPrimal β (2 * k + 2) x from rfl]
      ring
    let M0 := 3 * P + Q + 1 + ‖ET3Space.a z‖ * (P + Q + 1)
    let C_F : ℕ → ℝ := fun k ↦
      T * (M0 * (‖B2Space3.oddModes u k‖ / Fourier.samarskiiIonkinFreq (k + 1) +
          ‖B2Space3.evenModes u k‖ / Fourier.samarskiiIonkinFreq (k + 1))) +
        (P + Q) * Real.sqrt T * fL2Bound T β f (2 * k + 1) k +
        Real.sqrt T * fL2Bound T β f (2 * k + 2) k
    have hCF_sum : Summable C_F :=
      ((((((ModeSeq2.summable_norm_div_freq (B2Space3.oddModes u)).add
        (ModeSeq2.summable_norm_div_freq (B2Space3.evenModes u))).mul_left M0).mul_left T).add
        (((((condC4_odd_modal_l2_bound hT hf).1.add
          Fourier.summable_one_div_samarskiiIonkinFreq_succ_sq).div_const 2).mul_left _))).add
        ((((condC4_even_modal_l2_bound hT hβ hf).1.add
          Fourier.summable_one_div_samarskiiIonkinFreq_succ_sq).div_const 2).mul_left _))
    have hF_sum : Summable (fun k : ℕ ↦ ∫ τ in Set.Ioc 0 s, ‖F k τ‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun k ↦ ?_) hCF_sum
      rw [← intervalIntegral.integral_of_le hs.1]
      have hf1_c := continuousOn_fCoeff f hf_cont β (2 * k + 1)
      have hf2_c := continuousOn_fCoeff f hf_cont β (2 * k + 2)
      let G : ℝ → ℝ := fun τ ↦
        M0 * (‖B2Space3.oddModes u k‖ / Fourier.samarskiiIonkinFreq (k + 1) +
            ‖B2Space3.evenModes u k‖ / Fourier.samarskiiIonkinFreq (k + 1)) +
          (P + Q) * |fCoeff β f (2 * k + 1) τ| + |fCoeff β f (2 * k + 2) τ|
      have hG_cont : ContinuousOn G (Set.Icc 0 T) :=
        (continuousOn_const.add (continuousOn_const.mul hf1_c.abs)).add hf2_c.abs
      have hmono1 : ∫ τ in (0 : ℝ)..s, ‖F k τ‖ ≤ ∫ τ in (0 : ℝ)..s, G τ := by
        refine intervalIntegral.integral_mono_on hs.1 ((hF_cont k).norm.intervalIntegrable 0 s)
          ((hG_cont.mono (Set.Icc_subset_Icc le_rfl hs.2)).mono
            (by rw [Set.uIcc_of_le hs.1])).intervalIntegrable fun τ hτ ↦ ?_
        have hτT : τ ∈ Set.Icc 0 T := ⟨hτ.1, hτ.2.trans hs.2⟩
        have hsCl_τ : sCl τ = ⟨τ, hτT⟩ := by ext; exact clampIcc_eq_of_mem hτT
        rw [Real.norm_eq_abs]; dsimp only [F]; rw [clampIcc_eq_of_mem hτT, hsCl_τ]
        have hm2 := modeTermDeriv2_abs_le_unit u β hx ⟨τ, hτT⟩ k
        have ha_m : |ET3Space.evalA z τ * B2Space3.modeTerm u β x ⟨τ, hτT⟩ k| ≤
            ‖ET3Space.a z‖ * ((P + Q + 1) *
              (‖B2Space3.oddModes u k‖ / Fourier.samarskiiIonkinFreq (k + 1) +
                ‖B2Space3.evenModes u k‖ / Fourier.samarskiiIonkinFreq (k + 1))) := by
          rw [abs_mul]
          exact mul_le_mul (evalA_abs_le z hτT) (modeTerm_abs_le_unit u β hx ⟨τ, hτT⟩ k)
            (abs_nonneg _) (norm_nonneg _)
        have hf1_m : |fCoeff β f (2 * k + 1) τ * X (2 * k + 1) x| ≤
            (P + Q) * |fCoeff β f (2 * k + 1) τ| := by
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (abs_primal_odd_le β k hx) (abs_nonneg _)
        have hf2_m : |fCoeff β f (2 * k + 2) τ * X (2 * k + 2) x| ≤ |fCoeff β f (2 * k + 2) τ| := by
          rw [abs_mul]; dsimp only [X]; rw [Fourier.samarskiiIonkinPrimal_two_mul_add_two]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
        have htot := (abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add hm2 ha_m))
          ((abs_add_le _ _).trans (add_le_add hf1_m hf2_m)))
        dsimp only [G, M0, P, Q] at htot ⊢; linarith
      have hmono2 : ∫ τ in (0 : ℝ)..s, G τ ≤ ∫ τ in (0 : ℝ)..T, G τ := by
        have hlam_nn := (Fourier.samarskiiIonkinFreq_succ_pos k).le
        exact intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
          (Eventually.of_forall fun τ ↦ by dsimp only [G, M0, P, Q]; positivity)
          ((hG_cont.mono (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable)
      have hf1_i : IntervalIntegrable (fun τ ↦ |fCoeff β f (2 * k + 1) τ|) volume 0 T :=
        (hf1_c.abs.mono (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable
      have hf2_i : IntervalIntegrable (fun τ ↦ |fCoeff β f (2 * k + 2) τ|) volume 0 T :=
        (hf2_c.abs.mono (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable
      have hG_eval : ∫ τ in (0 : ℝ)..T, G τ ≤ C_F k := by
        dsimp only [G]
        rw [intervalIntegral.integral_add (intervalIntegrable_const.add (hf1_i.const_mul _)) hf2_i,
          intervalIntegral.integral_add intervalIntegrable_const (hf1_i.const_mul _),
          intervalIntegral.integral_const, sub_zero, smul_eq_mul,
          intervalIntegral.integral_const_mul]
        have hm1 : (P + Q) * ∫ τ in (0 : ℝ)..T, |fCoeff β f (2 * k + 1) τ| ≤
            (P + Q) * Real.sqrt T * fL2Bound T β f (2 * k + 1) k := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (modal_forcing_int_abs_le (β := β) hT hf_cont (2 * k + 1) k) (by positivity)
        have hb2 := modal_forcing_int_abs_le (β := β) hT hf_cont (2 * k + 2) k
        dsimp only [C_F]; linarith
      exact hmono1.trans (hmono2.trans hG_eval)
    have hterm_ftc : ∀ k : ℕ,
        (derivWithin (yOddMod T δ₁ δ₂ β φ ψ f z k) (Set.Icc 0 T) s -
          derivWithin (yOddMod T δ₁ δ₂ β φ ψ f z k) (Set.Icc 0 T) 0) * X (2 * k + 1) x +
          (derivWithin (yEvenMod T δ₁ δ₂ β φ ψ f z k) (Set.Icc 0 T) s -
          derivWithin (yEvenMod T δ₁ δ₂ β φ ψ f z k) (Set.Icc 0 T) 0) * X (2 * k + 2) x =
          ∫ τ in Set.Ioc 0 s, F k τ := fun k ↦ by
      have hyO := hasDerivWithinAt_of_contDiffOn_two hT (hyO_bvp k).1
      have hyE := hasDerivWithinAt_of_contDiffOn_two hT (hyE_bvp k).1
      have ho_i : IntervalIntegrable (fun τ ↦ iteratedDerivWithin 2
          (yOddMod T δ₁ δ₂ β φ ψ f z k) (Set.Icc 0 T) τ * X (2 * k + 1) x) volume 0 s :=
        ((hyO.2.2.2.mul_const _).mono
          (by rw [uIcc_of_le hs.1]; exact Set.Icc_subset_Icc le_rfl hs.2)).intervalIntegrable
      have he_i : IntervalIntegrable (fun τ ↦ iteratedDerivWithin 2
          (yEvenMod T δ₁ δ₂ β φ ψ f z k) (Set.Icc 0 T) τ * X (2 * k + 2) x) volume 0 s :=
        ((hyE.2.2.2.mul_const _).mono
          (by rw [uIcc_of_le hs.1]; exact Set.Icc_subset_Icc le_rfl hs.2)).intervalIntegrable
      rw [iteratedDerivWithin_ftc_mul hT (hyO_bvp k).1 _ hs,
        iteratedDerivWithin_ftc_mul hT (hyE_bvp k).1 _ hs,
        ← intervalIntegral.integral_add ho_i he_i, intervalIntegral.integral_of_le hs.1]
      exact setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦
        hF_eq_ode k τ ⟨hτ.1.le, hτ.2.trans hs.2⟩
    let F0 : ℝ → ℝ := fun τ ↦
      ET3Space.evalA z τ * (y0Mod T δ₁ δ₂ β φ ψ f z τ * X 0 x) + fCoeff β f 0 τ * X 0 x
    have hF0_cont : ContinuousOn F0 (Set.Icc 0 T) :=
      ((ET3Space.continuousOn_evalA z).mul (hy0_bvp.1.continuousOn.mul continuousOn_const)).add
        ((continuousOn_fCoeff f hf_cont β 0).mul continuousOn_const)
    have hy0_ftc : (derivWithin (y0Mod T δ₁ δ₂ β φ ψ f z) (Set.Icc 0 T) s -
        derivWithin (y0Mod T δ₁ δ₂ β φ ψ f z) (Set.Icc 0 T) 0) * X 0 x =
          ∫ τ in Set.Ioc 0 s, F0 τ := by
      rw [iteratedDerivWithin_ftc_mul hT hy0_bvp.1 _ hs, intervalIntegral.integral_of_le hs.1]
      refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
      have hτT : τ ∈ Set.Icc 0 T := ⟨hτ.1.le, hτ.2.trans hs.2⟩
      have hode0 := hy0_bvp.2.1 τ hτT
      rw [modalForcing_def, B2Space3.samarskiiIonkinCoeff_eval_zero u hβ hτT] at hode0
      have hy0_eq : y0Mod T δ₁ δ₂ β φ ψ f z τ = B2Space3.zeroMode u ⟨τ, hτT⟩ := by
        dsimp only [y0Mod, u]; exact (hmod τ hτT).1.symm
      rw [hode0, ← hy0_eq]; dsimp only [F0, fCoeff]; ring
    have hF0_int : Integrable F0 (volume.restrict (Set.Ioc 0 s)) :=
      (hF0_cont.mono (Set.Icc_subset_Icc le_rfl hs.2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hW_int : Integrable W (volume.restrict (Set.Ioc 0 s)) :=
      (hW_cont.mono (Set.Icc_subset_Icc le_rfl hs.2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hsum_eq_W : ∀ τ ∈ Set.Ioc 0 s, F0 τ + ∑' k : ℕ, F k τ = W τ := fun τ hτ ↦ by
      have hτT : τ ∈ Set.Icc 0 T := ⟨hτ.1.le, hτ.2.trans hs.2⟩
      have hsCl_τ : sCl τ = ⟨τ, hτT⟩ := by ext; exact clampIcc_eq_of_mem hτT
      have hsum_1 : Summable (fun k : ℕ ↦ B2Space3.modeTermDeriv2 u β x ⟨τ, hτT⟩ k) :=
        Summable.of_norm_bounded (((ModeSeq2.summable_norm_div_freq (B2Space3.oddModes u)).add
          (ModeSeq2.summable_norm_div_freq (B2Space3.evenModes u))).mul_left _)
          fun k ↦ Real.norm_eq_abs _ ▸ modeTermDeriv2_abs_le_unit u β hx ⟨τ, hτT⟩ k
      have hsum_2 := (B2Space3.summable_modeTerm u β x ⟨τ, hτT⟩).mul_left (ET3Space.evalA z τ)
      have hF_rew : (fun k : ℕ ↦ F k τ) = fun k ↦
          (B2Space3.modeTermDeriv2 u β x ⟨τ, hτT⟩ k +
            ET3Space.evalA z τ * B2Space3.modeTerm u β x ⟨τ, hτT⟩ k) +
          (Fourier.samarskiiIonkinCoeff β (fun y ↦ f y τ) (2 * k + 1) * X (2 * k + 1) x +
            Fourier.samarskiiIonkinCoeff β (fun y ↦ f y τ) (2 * k + 2) * X (2 * k + 2) x) := by
        ext k; dsimp only [F, fCoeff]; rw [clampIcc_eq_of_mem hτT, hsCl_τ]
      rw [hF_rew, (hsum_1.add hsum_2).tsum_add (condC4_spatial_series_summable hβ hf x hτT),
        hsum_1.tsum_add hsum_2, tsum_mul_left,
        ← B2Space3.iteratedDerivWithin_two_eval_space u β hx hτT]
      have hu_eq : y0Mod T δ₁ δ₂ β φ ψ f z τ * X 0 x +
          ∑' k : ℕ, B2Space3.modeTerm u β x ⟨τ, hτT⟩ k = B2Space3.eval u β x τ := by
        dsimp only [y0Mod, u, X]; rw [B2Space3.eval_of_mem_Icc u β x hτT, (hmod τ hτT).1]
      have hf_eq := condC4_spatial_series_eq hβ hf hx hτT
      dsimp only [F0, fCoeff, W, X] at hu_eq hf_eq ⊢; rw [hf_eq, ← hu_eq]; ring
    calc v1Series T δ₁ δ₂ β φ ψ f z x s - v1Series T δ₁ δ₂ β φ ψ f z x 0
        = (derivWithin (y0Mod T δ₁ δ₂ β φ ψ f z) (Set.Icc 0 T) s -
            derivWithin (y0Mod T δ₁ δ₂ β φ ψ f z) (Set.Icc 0 T) 0) * X 0 x +
          ∑' k : ℕ, ((derivWithin (yOddMod T δ₁ δ₂ β φ ψ f z k) (Set.Icc 0 T) s -
              derivWithin (yOddMod T δ₁ δ₂ β φ ψ f z k) (Set.Icc 0 T) 0) * X (2 * k + 1) x +
            (derivWithin (yEvenMod T δ₁ δ₂ β φ ψ f z k) (Set.Icc 0 T) s -
              derivWithin (yEvenMod T δ₁ δ₂ β φ ψ f z k) (Set.Icc 0 T) 0) * X (2 * k + 2) x) := by
          dsimp only [v1Series, X]
          rw [add_sub_add_comm, ← (hsum_v1 s hs).tsum_sub (hsum_v1 0 h0_mem)]
          congr 1; · ring
          · exact tsum_congr fun k ↦ by ring
      _ = (∫ τ in Set.Ioc 0 s, F0 τ) + ∑' k : ℕ, ∫ τ in Set.Ioc 0 s, F k τ := by
          rw [hy0_ftc, tsum_congr hterm_ftc]
      _ = (∫ τ in Set.Ioc 0 s, F0 τ) + ∫ τ in Set.Ioc 0 s, ∑' k : ℕ, F k τ := by
          rw [MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
      _ = (∫ τ in Set.Ioc 0 s, F0 τ) + ∫ τ in Set.Ioc 0 s, (W τ - F0 τ) := by
          rw [setIntegral_congr_fun measurableSet_Ioc
            fun τ hτ ↦ eq_sub_iff_add_eq'.mpr (hsum_eq_W τ hτ)]
      _ = ∫ τ in Set.Ioc 0 s, W τ := by rw [MeasureTheory.integral_sub hW_int hF0_int]; ring
      _ = ∫ τ in (0 : ℝ)..s, W τ := (intervalIntegral.integral_of_le hs.1).symm
  exact ((hasDerivWithinAt_integral_Icc hT.le hW_cont ht).const_add
    (v1Series T δ₁ δ₂ β φ ψ f z x 0)).congr
    (fun s hs ↦ by rw [← hv1_int s hs]; ring) (by rw [← hv1_int t ht]; ring)

/-! ### 4. Boundary/Initial Conditions, Overdetermination, and Main Reconstruction Theorems -/

private lemma samarskiiIonkinCoeff_series_eq {β : ℝ} (hβ : β ≠ -1) (c₀ : ℝ)
    (c₁ c₂ C₁ C₂ : ℕ → ℝ) (hS₁ : Summable C₁) (hS₂ : Summable C₂)
    (hc₁ : ∀ k, |c₁ k| ≤ C₁ k) (hc₂ : ∀ k, |c₂ k| ≤ C₂ k) :
    (Fourier.samarskiiIonkinCoeff β (fun x ↦ c₀ * Fourier.samarskiiIonkinPrimal β 0 x +
      ∑' k : ℕ, (c₁ k * Fourier.samarskiiIonkinPrimal β (2 * k + 1) x +
        c₂ k * Fourier.samarskiiIonkinPrimal β (2 * k + 2) x)) 0 = c₀) ∧
    (∀ j : ℕ, Fourier.samarskiiIonkinCoeff β (fun x ↦ c₀ * Fourier.samarskiiIonkinPrimal β 0 x +
      ∑' k : ℕ, (c₁ k * Fourier.samarskiiIonkinPrimal β (2 * k + 1) x +
        c₂ k * Fourier.samarskiiIonkinPrimal β (2 * k + 2) x)) (2 * j + 1) = c₁ j) ∧
    (∀ j : ℕ, Fourier.samarskiiIonkinCoeff β (fun x ↦ c₀ * Fourier.samarskiiIonkinPrimal β 0 x +
      ∑' k : ℕ, (c₁ k * Fourier.samarskiiIonkinPrimal β (2 * k + 1) x +
        c₂ k * Fourier.samarskiiIonkinPrimal β (2 * k + 2) x)) (2 * j + 2) = c₂ j) := by
  let X := Fourier.samarskiiIonkinPrimal β
  let term : ℕ → ℝ → ℝ := fun k x ↦ c₁ k * X (2 * k + 1) x + c₂ k * X (2 * k + 2) x
  let S : ℝ → ℝ := fun x ↦ c₀ * X 0 x + ∑' k : ℕ, term k x
  have hu : Summable (fun k : ℕ ↦
      (|Fourier.samarskiiIonkinP β| + |Fourier.samarskiiIonkinQ β|) * C₁ k + C₂ k) :=
    (hS₁.mul_left _).add hS₂
  have hterm_c : ∀ k : ℕ, Continuous (term k) := fun k ↦
    (continuous_const.mul (Fourier.contDiff_samarskiiIonkinPrimal β (2 * k + 1) 0).continuous).add
      (continuous_const.mul (Fourier.contDiff_samarskiiIonkinPrimal β (2 * k + 2) 0).continuous)
  have hsum_c : ContinuousOn (fun x ↦ ∑' k : ℕ, term k x) (Set.Icc 0 1) :=
    continuousOn_tsum (fun k ↦ (hterm_c k).continuousOn) hu fun k x hx ↦ by
      rw [Real.norm_eq_abs]; exact v1_term_abs_le c₁ c₂ C₁ C₂ k hx (hc₁ k) (hc₂ k)
  have hcoeff : ∀ n : ℕ, Fourier.samarskiiIonkinCoeff β S n =
      (if 0 = n then c₀ else 0) + ∑' k : ℕ,
        ((if 2 * k + 1 = n then c₁ k else 0) + (if 2 * k + 2 = n then c₂ k else 0)) := fun n ↦ by
    let dual := Fourier.samarskiiIonkinDual β n
    have hdual : Continuous dual := (Fourier.contDiff_samarskiiIonkinDual β n 0).continuous
    let K : TopologicalSpace.Compacts ℝ := ⟨uIcc 0 1, isCompact_uIcc⟩
    let ynCont : C(ℝ, ℝ) := ⟨dual, hdual⟩
    let g : ℕ → C(ℝ, ℝ) := fun k ↦ ⟨fun x ↦ term k x * dual x, (hterm_c k).mul hdual⟩
    have hsum_g : Summable (fun k : ℕ ↦ ‖(g k).restrict K‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (hu.mul_right ‖ynCont.restrict K‖)
      have h1 := (abs_nonneg _).trans (hc₁ k); have h2 := (abs_nonneg _).trans (hc₂ k)
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
      have hx : x.1 ∈ Set.Icc (0 : ℝ) 1 := by
        simpa [K, uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using x.2
      change |term k x.1 * dual x.1| ≤ _; rw [abs_mul]
      exact mul_le_mul (v1_term_abs_le c₁ c₂ C₁ C₂ k hx (hc₁ k) (hc₂ k))
        (ContinuousMap.norm_coe_le_norm (ynCont.restrict K) x) (abs_nonneg _) (by positivity)
    have hint_p : ∀ m a, IntervalIntegrable (fun x ↦ a * (X m x * dual x)) volume 0 1 :=
      fun m a ↦ (continuous_const.mul ((Fourier.contDiff_samarskiiIonkinPrimal β m 0).continuous.mul
        hdual)).intervalIntegrable 0 1
    have hint_s : IntervalIntegrable (fun x ↦ (∑' k : ℕ, term k x) * dual x) volume 0 1 :=
      ((hsum_c.mono (by rw [uIcc_of_le zero_le_one])).mul hdual.continuousOn).intervalIntegrable
    have heq_S : (fun x ↦ S x * dual x) =
        fun x ↦ c₀ * (X 0 x * dual x) + (∑' k : ℕ, term k x) * dual x := by
      ext x; dsimp only [S]; ring
    rw [Fourier.samarskiiIonkinCoeff_def, heq_S, intervalIntegral.integral_add (hint_p 0 c₀) hint_s,
      intervalIntegral.integral_const_mul, Fourier.integral_samarskiiIonkin_biorthogonal hβ]
    congr 1
    · split_ifs <;> ring
    · refine Eq.trans (intervalIntegral.integral_congr fun _ _ ↦ tsum_mul_right.symm)
        (Eq.trans (intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm
          (a := (0 : ℝ)) (b := (1 : ℝ)) (f := g) hsum_g).symm (tsum_congr fun k ↦ ?_))
      have hm : (fun x ↦ (g k) x) = fun x ↦
          c₁ k * (X (2 * k + 1) x * dual x) + c₂ k * (X (2 * k + 2) x * dual x) := by
        ext x; change term k x * dual x = _; dsimp only [term]; ring
      rw [hm, intervalIntegral.integral_add (hint_p (2 * k + 1) (c₁ k))
          (hint_p (2 * k + 2) (c₂ k)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        Fourier.integral_samarskiiIonkin_biorthogonal hβ,
        Fourier.integral_samarskiiIonkin_biorthogonal hβ]
      split_ifs <;> ring
  refine ⟨by rw [hcoeff 0]; simp, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [hcoeff (2 * j + 1), ite_eq_right_iff.mpr (by omega), zero_add,
      tsum_congr (g := fun k ↦ if k = j then c₁ j else 0) fun k ↦ by
        split_ifs <;> first | omega | simp_all, tsum_ite_eq]
  · rw [hcoeff (2 * j + 2), ite_eq_right_iff.mpr (by omega), zero_add,
      tsum_congr (g := fun k ↦ if k = j then c₂ j else 0) fun k ↦ by
        split_ifs <;> first | omega | simp_all, tsum_ite_eq]

private lemma coeff_linear_comb_Icc (β δ : ℝ) {u₀ uT tgt : ℝ → ℝ}
    (hu₀ : ContinuousOn u₀ (Set.Icc 0 1)) (huT : ContinuousOn uT (Set.Icc 0 1))
    (htgt : ContinuousOn tgt (Set.Icc 0 1)) (n : ℕ) :
    Fourier.samarskiiIonkinCoeff β (fun x ↦ u₀ x + δ * uT x - tgt x) n =
      Fourier.samarskiiIonkinCoeff β u₀ n + δ * Fourier.samarskiiIonkinCoeff β uT n -
        Fourier.samarskiiIonkinCoeff β tgt n := by
  have hi : ∀ {w : ℝ → ℝ}, ContinuousOn w (Set.Icc 0 1) →
      IntervalIntegrable (fun x ↦ w x * Fourier.samarskiiIonkinDual β n x) volume 0 1 :=
    fun hw ↦ (((hw.mul (Fourier.contDiff_samarskiiIonkinDual β n 0).continuous.continuousOn).congr
      fun _ _ ↦ by simp only [Pi.mul_apply]).mono
      (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  have hrew : (fun x ↦ (u₀ x + δ * uT x - tgt x) * Fourier.samarskiiIonkinDual β n x) =
      fun x ↦ (u₀ x * Fourier.samarskiiIonkinDual β n x +
        δ * (uT x * Fourier.samarskiiIonkinDual β n x)) -
        tgt x * Fourier.samarskiiIonkinDual β n x := by ext x; ring
  rw [Fourier.samarskiiIonkinCoeff_def, hrew,
    intervalIntegral.integral_sub ((hi hu₀).add ((hi huT).const_mul δ)) (hi htgt),
    intervalIntegral.integral_add (hi hu₀) ((hi huT).const_mul δ),
    intervalIntegral.integral_const_mul, ← Fourier.samarskiiIonkinCoeff_def,
    ← Fourier.samarskiiIonkinCoeff_def, ← Fourier.samarskiiIonkinCoeff_def]

private lemma nonlocal_initial_conds_of_modal {T δ₁ δ₂ β : ℝ} {φ ψ h : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    {z : ET3Space T} (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1)
    (hφ : CondC2 β φ) (hψ : CondC3 β ψ) (hf : CondC4 T β f)
    (hz : IsModalOperatorSolution T δ₁ δ₂ β φ ψ h f z)
    (hv1_cont : ContinuousOn (Function.uncurry (v1Series T δ₁ δ₂ β φ ψ f z)) (rectDomain T)) :
    (∀ x ∈ Set.Icc 0 1, B2Space3.eval (ET3Space.u z) β x 0 +
      δ₁ * B2Space3.eval (ET3Space.u z) β x T = φ x) ∧
    (∀ x ∈ Set.Icc 0 1, v1Series T δ₁ δ₂ β φ ψ f z x 0 +
      δ₂ * v1Series T δ₁ δ₂ β φ ψ f z x T = ψ x) := by
  have hf_cont := (condC4_iff.mp hf).1
  have hmod := isModalOperatorSolution_iff.mp hz
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hT_mem : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
  have hbvp0 := zeroModalRHS_bvp δ₁ δ₂ β φ ψ f z hT hc1 hf_cont
  have hbvpO := oddModalRHS_bvp δ₁ δ₂ β φ ψ f z hT hc1 hf_cont
  have hbvpE := evenModalRHS_bvp δ₁ δ₂ β φ ψ f z hT hc1 hf_cont
  have hu_c : ∀ {t : ℝ}, t ∈ Set.Icc 0 T →
      ContinuousOn (fun x ↦ B2Space3.eval (ET3Space.u z) β x t) (Set.Icc 0 1) := fun ht ↦
    (B2Space3.continuousOn_eval (ET3Space.u z) β).comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx ↦ mem_rectDomain.mpr ⟨hx, ht⟩
  have hv_c : ∀ {t : ℝ}, t ∈ Set.Icc 0 T →
      ContinuousOn (fun x ↦ v1Series T δ₁ δ₂ β φ ψ f z x t) (Set.Icc 0 1) := fun ht ↦
    hv1_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ mem_rectDomain.mpr ⟨hx, ht⟩
  have hφ_c : ContinuousOn φ (Set.Icc 0 1) := (condC2_iff.mp hφ).1.continuousOn
  have hψ_c : ContinuousOn ψ (Set.Icc 0 1) := (condC3_iff.mp hψ).1.continuousOn
  have hd1_c : ContinuousOn (fun x ↦ B2Space3.eval (ET3Space.u z) β x 0 +
      δ₁ * B2Space3.eval (ET3Space.u z) β x T - φ x) (Set.Icc 0 1) :=
    ((hu_c h0_mem).add ((hu_c hT_mem).const_mul δ₁)).sub hφ_c
  refine ⟨fun x hx ↦ sub_eq_zero.mp (Fourier.eq_zero_on_Icc_of_forall_samarskiiIonkinCoeff_eq_zero
      hβ hd1_c (fun n ↦ ?_) x hx), ?_⟩
  · rw [coeff_linear_comb_Icc β δ₁ (hu_c h0_mem) (hu_c hT_mem) hφ_c n]
    rcases n with _ | n
    · rw [B2Space3.samarskiiIonkinCoeff_eval_zero _ hβ h0_mem,
        B2Space3.samarskiiIonkinCoeff_eval_zero _ hβ hT_mem, (hmod 0 h0_mem).1, (hmod T hT_mem).1]
      exact sub_eq_zero.mpr hbvp0.2.2.1
    · rcases Nat.even_or_odd' (n + 1) with ⟨j, hj | hj⟩
      · obtain ⟨k, hk⟩ : ∃ k, n + 1 = 2 * k + 2 := ⟨j - 1, by omega⟩
        rw [hk, B2Space3.samarskiiIonkinCoeff_eval_even _ hβ h0_mem k,
          B2Space3.samarskiiIonkinCoeff_eval_even _ hβ hT_mem k,
          (hmod 0 h0_mem).2.2.1 k, (hmod T hT_mem).2.2.1 k]
        exact sub_eq_zero.mpr (hbvpE k).2.2.1
      · rw [hj, B2Space3.samarskiiIonkinCoeff_eval_odd _ hβ h0_mem j,
          B2Space3.samarskiiIonkinCoeff_eval_odd _ hβ hT_mem j,
          (hmod 0 h0_mem).2.1 j, (hmod T hT_mem).2.1 j]
        exact sub_eq_zero.mpr (hbvpO j).2.2.1
  · obtain ⟨⟨C_odd, hS_odd, hbd_odd⟩, ⟨C_even, hS_even, hbd_even⟩⟩ :=
      exists_summable_derivWithin_bounds hT hc1 hβ hf hz
    have hc_v : ∀ {t : ℝ} (ht : t ∈ Set.Icc 0 T),
        (Fourier.samarskiiIonkinCoeff β (fun x ↦ v1Series T δ₁ δ₂ β φ ψ f z x t) 0 =
          derivWithin (y0Mod T δ₁ δ₂ β φ ψ f z) (Set.Icc 0 T) t) ∧
        (∀ j, Fourier.samarskiiIonkinCoeff β (fun x ↦ v1Series T δ₁ δ₂ β φ ψ f z x t)
          (2 * j + 1) = derivWithin (yOddMod T δ₁ δ₂ β φ ψ f z j) (Set.Icc 0 T) t) ∧
        (∀ j, Fourier.samarskiiIonkinCoeff β (fun x ↦ v1Series T δ₁ δ₂ β φ ψ f z x t)
          (2 * j + 2) = derivWithin (yEvenMod T δ₁ δ₂ β φ ψ f z j) (Set.Icc 0 T) t) :=
      fun {t} ht ↦ samarskiiIonkinCoeff_series_eq hβ
        (derivWithin (y0Mod T δ₁ δ₂ β φ ψ f z) (Set.Icc 0 T) t)
        (fun k ↦ derivWithin (yOddMod T δ₁ δ₂ β φ ψ f z k) (Set.Icc 0 T) t)
        (fun k ↦ derivWithin (yEvenMod T δ₁ δ₂ β φ ψ f z k) (Set.Icc 0 T) t)
        C_odd C_even hS_odd hS_even (fun k ↦ hbd_odd k t ht) (fun k ↦ hbd_even k t ht)
    have hc_v0 := hc_v h0_mem; have hc_vT := hc_v hT_mem
    have hd2_c : ContinuousOn (fun x ↦ v1Series T δ₁ δ₂ β φ ψ f z x 0 +
        δ₂ * v1Series T δ₁ δ₂ β φ ψ f z x T - ψ x) (Set.Icc 0 1) :=
      ((hv_c h0_mem).add ((hv_c hT_mem).const_mul δ₂)).sub hψ_c
    refine fun x hx ↦ sub_eq_zero.mp (Fourier.eq_zero_on_Icc_of_forall_samarskiiIonkinCoeff_eq_zero
      hβ hd2_c (fun n ↦ ?_) x hx)
    rw [coeff_linear_comb_Icc β δ₂ (hv_c h0_mem) (hv_c hT_mem) hψ_c n]
    rcases n with _ | n
    · rw [hc_v0.1, hc_vT.1]; exact sub_eq_zero.mpr hbvp0.2.2.2
    · rcases Nat.even_or_odd' (n + 1) with ⟨j, hj | hj⟩
      · obtain ⟨k, hk⟩ : ∃ k, n + 1 = 2 * k + 2 := ⟨j - 1, by omega⟩
        rw [hk, hc_v0.2.2 k, hc_vT.2.2 k]; exact sub_eq_zero.mpr (hbvpE k).2.2.2
      · rw [hj, hc_v0.2.1 j, hc_vT.2.1 j]; exact sub_eq_zero.mpr (hbvpO j).2.2.2

private lemma time_regularity_of_modal {T δ₁ δ₂ β : ℝ} {φ ψ h : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    {z : ET3Space T} (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1)
    (hf : CondC4 T β f) (hz : IsModalOperatorSolution T δ₁ δ₂ β φ ψ h f z) :
    IsClassicalSpaceTimeC2 T (B2Space3.eval (ET3Space.u z) β) ∧
    ContinuousOn (Function.uncurry (v1Series T δ₁ δ₂ β φ ψ f z)) (rectDomain T) ∧
    (∀ x ∈ Set.Icc 0 1, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s ↦ B2Space3.eval (ET3Space.u z) β x s) (Set.Icc 0 T) t =
        v1Series T δ₁ δ₂ β φ ψ f z x t) ∧
    (∀ x ∈ Set.Icc 0 1, ∀ t ∈ Set.Icc 0 T,
      iteratedDerivWithin 2 (fun s ↦ B2Space3.eval (ET3Space.u z) β x s) (Set.Icc 0 T) t -
        iteratedDerivWithin 2 (fun y ↦ B2Space3.eval (ET3Space.u z) β y t) (Set.Icc 0 1) x =
        ET3Space.evalA z t * B2Space3.eval (ET3Space.u z) β x t + f x t) := by
  have hf_cont := (condC4_iff.mp hf).1
  obtain ⟨hv1_cont, hu_d1⟩ := v1_continuousOn_and_hasDerivWithinAt_u hT hc1 hβ hf hz
  let W2 : ℝ × ℝ → ℝ := fun p ↦
    iteratedDerivWithin 2 (fun y ↦ B2Space3.eval (ET3Space.u z) β y p.2) (Set.Icc 0 1) p.1 +
      ET3Space.evalA z p.2 * B2Space3.eval (ET3Space.u z) β p.1 p.2 + f p.1 p.2
  have hW2_cont : ContinuousOn W2 (rectDomain T) :=
    ((B2Space3.continuousOn_iteratedDerivWithin_two_eval_space (ET3Space.u z) β).add
      (((ET3Space.continuousOn_evalA z).comp continuousOn_snd
        fun p hp ↦ (mem_rectDomain.mp hp).2).mul
        (B2Space3.continuousOn_eval (ET3Space.u z) β))).add hf_cont
  have hbundle : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ContDiffOn ℝ 2 (fun s ↦ B2Space3.eval (ET3Space.u z) β x s) (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, derivWithin (fun s ↦ B2Space3.eval (ET3Space.u z) β x s) (Set.Icc 0 T) t =
        v1Series T δ₁ δ₂ β φ ψ f z x t) ∧
      (∀ t ∈ Set.Icc 0 T, iteratedDerivWithin 2 (fun s ↦ B2Space3.eval (ET3Space.u z) β x s)
        (Set.Icc 0 T) t = W2 (x, t)) := fun x hx ↦
    contDiffOn_two_and_derivs_of_hasDerivWithinAt hT (hu_d1 x hx)
      (fun t ht ↦ hasDerivWithinAt_v1_time hT hc1 hβ hf hz hx ht)
      (hW2_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun t ht ↦ mem_rectDomain.mpr ⟨hx, ht⟩)
  refine ⟨?_, hv1_cont, fun x hx t ht ↦ (hbundle x hx).2.1 t ht, fun x hx t ht ↦ ?_⟩
  · rw [isClassicalSpaceTimeC2_iff]
    refine ⟨B2Space3.continuousOn_eval (ET3Space.u z) β,
      fun t ht ↦ B2Space3.contDiffOn_two_eval_space (ET3Space.u z) β ht,
      fun x hx ↦ (hbundle x hx).1,
      B2Space3.continuousOn_derivWithin_eval_space (ET3Space.u z) β,
      B2Space3.continuousOn_iteratedDerivWithin_two_eval_space (ET3Space.u z) β,
      hv1_cont.congr fun p hp ↦ (hbundle p.1 (mem_rectDomain.mp hp).1).2.1 p.2
        (mem_rectDomain.mp hp).2,
      hW2_cont.congr fun p hp ↦ (hbundle p.1 (mem_rectDomain.mp hp).1).2.2 p.2
        (mem_rectDomain.mp hp).2⟩
  · have h := (hbundle x hx).2.2 t ht; dsimp only [W2] at h; linarith

/-- Every solution `z : ET3Space T` of the coupled modal operator system `(20), (22)`
reconstructs a classical solution `(B2Space3.eval (ET3Space.u z) β, ET3Space.evalA z)` of the
auxiliary inverse boundary value problem `(1)–(3), (6), (7)`. -/
theorem auxiliarySolution_of_isModalOperatorSolution {T δ₁ δ₂ β : ℝ} {φ ψ h : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ} {z : ET3Space T} (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1)
    (hφ : CondC2 β φ) (hψ : CondC3 β ψ) (hf : CondC4 T β f) (hh : CondC5 T h)
    (hz : IsModalOperatorSolution T δ₁ δ₂ β φ ψ h f z) :
    IsAuxiliarySolution T δ₁ δ₂ β φ ψ h f
      (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) := by
  obtain ⟨huC2, hv1_cont, hd1, hpde⟩ := time_regularity_of_modal hT hc1 hβ hf hz
  obtain ⟨hinit0, hinit1⟩ := nonlocal_initial_conds_of_modal hT hc1 hβ hφ hψ hf hz hv1_cont
  have hmod := isModalOperatorSolution_iff.mp hz
  have hhne := (condC5_iff.mp hh).2
  refine isAuxiliarySolution_iff.mpr ⟨huC2, ET3Space.continuousOn_evalA z, hpde,
    fun x hx ↦ ⟨hinit0 x hx, ?_⟩,
    fun t ht ↦ B2Space3.eval_zero_eq_beta_mul_one (ET3Space.u z) hβ ht,
    fun t ht ↦ B2Space3.derivWithin_eval_zero_eq_one (ET3Space.u z) β ht, fun t ht ↦ ?_⟩
  · rw [hd1 x hx 0 ⟨le_rfl, hT.le⟩, hd1 x hx T ⟨hT.le, le_rfl⟩]; exact hinit1 x hx
  · have ha := (hmod t ht).2.2.2
    rw [coeffRecoveryRHS_def] at ha
    have hsum : (∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 *
        oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) k t) =
        ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 *
          B2Space3.oddCoeff (ET3Space.u z) k ⟨t, ht⟩ :=
      tsum_congr fun k ↦ by rw [← (hmod t ht).2.1 k]
    rw [hsum] at ha
    have hmul : ET3Space.a z ⟨t, ht⟩ * h t =
        iteratedDerivWithin 2 h (Set.Icc 0 T) t - f (1 / 2) t +
          (1 / 2) * ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 *
            B2Space3.oddCoeff (ET3Space.u z) k ⟨t, ht⟩ := by
      rw [ha]; field_simp [hhne t ht]
    rw [ET3Space.evalA_of_mem_Icc z ht,
      B2Space3.iteratedDerivWithin_two_eval_half (ET3Space.u z) hβ ht]
    linarith

/-- Equivalence between solutions of the auxiliary inverse boundary value problem
`(1)–(3), (6), (7)` on `ET3Space T` and solutions of the modal operator system `(20), (22)`. -/
theorem isAuxiliarySolution_iff_isModalOperatorSolution {T δ₁ δ₂ β : ℝ} {φ ψ h : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ} {z : ET3Space T} (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1)
    (hφ : CondC2 β φ) (hψ : CondC3 β ψ) (hf : CondC4 T β f) (hh : CondC5 T h) :
    IsAuxiliarySolution T δ₁ δ₂ β φ ψ h f
      (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) ↔
      IsModalOperatorSolution T δ₁ δ₂ β φ ψ h f z :=
  ⟨isModalOperatorSolution_of_auxiliarySolution hT hc1 hβ hh (condC4_iff.mp hf).1,
    auxiliarySolution_of_isModalOperatorSolution hT hc1 hβ hφ hψ hf hh⟩

end Papers.arxiv_2110_15578
