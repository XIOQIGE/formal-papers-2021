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
public import Papers.arxiv_2107_12094.ClientSymmetric
public import Papers.arxiv_2107_12094.ConditionalPayoff
public import Papers.arxiv_2107_12094.Defs

import PaperLib.Analysis.PlanarHamiltonian.Quadrature
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone
import Papers.arxiv_2107_12094.Calculus

/-!
# Monopolistic Dealer Problem (`arXiv:2107.12094`, Section 2.1, Lemma 2.12, Remark 2.13)

Formalizes the monopolist optimal price schedule (`monMarginal`, `monSchedule`), Lemma 2.12
(`\label{lem:dealer:mon}`, existence, closed form, and uniqueness under both `AssG ∧ AssMon` and
`AssType ∧ AssGOli`), and the general structural properties of Remark 2.13 (`\label{rem:normal2}`:
convexity characterization, `γd`-invariance of the bid-ask spread, and slope steepening in `γd`).
-/

public section

open Filter intervalIntegral MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2107_12094

section MonopolistDefinitions

/-- Left inverse-generating function `(F/f + id - g)(y)` (`July26.tex:319, 327`). -/
noncomputable def monLeftFun (f g : ℝ → ℝ) (y : ℝ) : ℝ := effCDF f y / f y + y - g y
theorem monLeftFun_def (f g : ℝ → ℝ) (y : ℝ) :
    monLeftFun f g y = effCDF f y / f y + y - g y := by rfl
@[simp, grind =] theorem monLeftFun_apply (f g : ℝ → ℝ) (y : ℝ) :
    monLeftFun f g y = effCDF f y / f y + y - g y := by rfl

/-- Right inverse-generating function `(-F̄/f + id - g)(y)` (`July26.tex:319, 328`). -/
noncomputable def monRightFun (f g : ℝ → ℝ) (y : ℝ) : ℝ := -(effSurvival f y / f y) + y - g y
theorem monRightFun_def (f g : ℝ → ℝ) (y : ℝ) :
    monRightFun f g y = -(effSurvival f y / f y) + y - g y := by rfl
@[simp, grind =] theorem monRightFun_apply (f g : ℝ → ℝ) (y : ℝ) :
    monRightFun f g y = -(effSurvival f y / f y) + y - g y := by rfl

/-- Inverse of `monLeftFun f g` on `(-∞, 0]` into `(-∞, y_-]`. -/
noncomputable def monLeftInv (f g : ℝ → ℝ) (u : ℝ) : ℝ :=
  Function.invFunOn (monLeftFun f g)
    (Set.Iic (sInf {y : ℝ | effCDF f y / f y + y - g y = 0})) u
theorem monLeftInv_def (f g : ℝ → ℝ) (u : ℝ) :
    monLeftInv f g u = Function.invFunOn (monLeftFun f g)
      (Set.Iic (sInf {y : ℝ | effCDF f y / f y + y - g y = 0})) u := by rfl

/-- Inverse of `monRightFun f g` on `[0, ∞)` into `[y_+, ∞)`. -/
noncomputable def monRightInv (f g : ℝ → ℝ) (u : ℝ) : ℝ :=
  Function.invFunOn (monRightFun f g)
    (Set.Ici (sSup {y : ℝ | -(effSurvival f y / f y) + y - g y = 0})) u
theorem monRightInv_def (f g : ℝ → ℝ) (u : ℝ) :
    monRightInv f g u = Function.invFunOn (monRightFun f g)
      (Set.Ici (sSup {y : ℝ | -(effSurvival f y / f y) + y - g y = 0})) u := by rfl

/-- Optimal monopolistic marginal price schedule `P'_*(n)` (`\label{eq:lem:dealer:mon}`). -/
noncomputable def monMarginal (γc γd : ℝ) (f g : ℝ → ℝ) (n : ℝ) : ℝ :=
  if n < 0 then monLeftInv f g ((γd + γc) * n) - γc * n
  else monRightInv f g ((γd + γc) * n) - γc * n
theorem monMarginal_def (γc γd : ℝ) (f g : ℝ → ℝ) (n : ℝ) :
    monMarginal γc γd f g n = if n < 0 then monLeftInv f g ((γd + γc) * n) - γc * n
      else monRightInv f g ((γd + γc) * n) - γc * n := by rfl
@[simp] theorem monMarginal_of_neg {γc γd : ℝ} {f g : ℝ → ℝ} {n : ℝ} (hn : n < 0) :
    monMarginal γc γd f g n = monLeftInv f g ((γd + γc) * n) - γc * n := by
  simp [monMarginal_def, hn]
@[simp] theorem monMarginal_of_nonneg {γc γd : ℝ} {f g : ℝ → ℝ} {n : ℝ} (hn : 0 ≤ n) :
    monMarginal γc γd f g n = monRightInv f g ((γd + γc) * n) - γc * n := by
  simp [monMarginal_def, hn.not_gt]
theorem monMarginal_of_pos {γc γd : ℝ} {f g : ℝ → ℝ} {n : ℝ} (hn : 0 < n) :
    monMarginal γc γd f g n = monRightInv f g ((γd + γc) * n) - γc * n :=
  monMarginal_of_nonneg hn.le

/-- Optimal monopolistic price schedule `P_*(n) = ∫_0^n P'_*(x) dx`
(`\label{lem:dealer:mon}`). -/
noncomputable def monSchedule (γc γd : ℝ) (f g : ℝ → ℝ) (n : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..n, monMarginal γc γd f g x
theorem monSchedule_def (γc γd : ℝ) (f g : ℝ → ℝ) (n : ℝ) :
    monSchedule γc γd f g n = ∫ x in (0 : ℝ)..n, monMarginal γc γd f g x := by rfl
@[simp] theorem monSchedule_zero (γc γd : ℝ) (f g : ℝ → ℝ) :
    monSchedule γc γd f g 0 = 0 := by simp [monSchedule_def]

/-- Pointwise Fubini integrand `Φ_-(n, y)` for `n < 0` (`\label{eq:mon:neg}`). -/
noncomputable def monPhiMinus (γc γd : ℝ) (f g : ℝ → ℝ) (n y : ℝ) : ℝ :=
  ((γd + γc) * n - y) * effCDF f y + ∫ t in Set.Iic y, g t * f t
theorem monPhiMinus_def (γc γd : ℝ) (f g : ℝ → ℝ) (n y : ℝ) :
    monPhiMinus γc γd f g n y =
      ((γd + γc) * n - y) * effCDF f y + ∫ t in Set.Iic y, g t * f t := by rfl
@[simp, grind =] theorem monPhiMinus_apply (γc γd : ℝ) (f g : ℝ → ℝ) (n y : ℝ) :
    monPhiMinus γc γd f g n y =
      ((γd + γc) * n - y) * effCDF f y + ∫ t in Set.Iic y, g t * f t := by rfl

/-- Pointwise Fubini integrand `Φ_+(n, y)` for `n > 0` (`\label{eq:mon:pos}`). -/
noncomputable def monPhiPlus (γc γd : ℝ) (f g : ℝ → ℝ) (n y : ℝ) : ℝ :=
  (y - (γd + γc) * n) * effSurvival f y - ∫ t in Set.Ioi y, g t * f t
theorem monPhiPlus_def (γc γd : ℝ) (f g : ℝ → ℝ) (n y : ℝ) :
    monPhiPlus γc γd f g n y =
      (y - (γd + γc) * n) * effSurvival f y - ∫ t in Set.Ioi y, g t * f t := by rfl
@[simp, grind =] theorem monPhiPlus_apply (γc γd : ℝ) (f g : ℝ → ℝ) (n y : ℝ) :
    monPhiPlus γc γd f g n y =
      (y - (γd + γc) * n) * effSurvival f y - ∫ t in Set.Ioi y, g t * f t := by rfl

end MonopolistDefinitions

section MonopolistHelpers

private lemma assMon_parts {f g : ℝ → ℝ} (hMon : AssMon f g) :
    (∀ y, 0 < f y) ∧ Continuous f ∧ Integrable f volume ∧ (∫ y, f y = 1) ∧
      Integrable (fun y ↦ y ^ 2 * f y) volume ∧
      ContDiffOn ℝ 1 (monLeftFun f g) (Set.Iio (sInf {y : ℝ | monLeftFun f g y = 0})) ∧
      (∀ y < sInf {y : ℝ | monLeftFun f g y = 0}, 0 < deriv (monLeftFun f g) y) ∧
      (∀ y ≥ sInf {y : ℝ | monLeftFun f g y = 0}, 0 ≤ monLeftFun f g y) ∧
      ContDiffOn ℝ 1 (monRightFun f g) (Set.Ioi (sSup {y : ℝ | monRightFun f g y = 0})) ∧
      (∀ y > sSup {y : ℝ | monRightFun f g y = 0}, 0 < deriv (monRightFun f g) y) ∧
      (∀ y ≤ sSup {y : ℝ | monRightFun f g y = 0}, monRightFun f g y ≤ 0) ∧
      Tendsto (monLeftFun f g) atBot atBot ∧ Tendsto (monRightFun f g) atTop atTop := by
  rw [assMon_def, assMonLiteral_def] at hMon
  rcases hMon with ⟨⟨h1, h2, h3, h4, h5, ⟨h6, h7, h8⟩, ⟨h9, h10, h11⟩⟩, _, _, h12, h13⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

private lemma hasDerivAt_setIntegral_Iic {h : ℝ → ℝ} (hc : Continuous h)
    (hi : Integrable h volume) (y : ℝ) : HasDerivAt (fun x ↦ ∫ t in Set.Iic x, h t) (h y) y := by
  have heq : (fun x ↦ ∫ t in Set.Iic x, h t) =
      fun x ↦ (∫ t in Set.Iic (0 : ℝ), h t) + ∫ t in (0 : ℝ)..x, h t := funext fun x ↦ by
    rcases le_total 0 x with hx | hx
    · rw [← Iic_union_Ioc_eq_Iic hx, setIntegral_union (Iic_disjoint_Ioc le_rfl)
        measurableSet_Ioc hi.integrableOn hi.integrableOn, intervalIntegral.integral_of_le hx]
    · have h0 := setIntegral_union (Iic_disjoint_Ioc (a := x) (b := x) (c := 0) le_rfl)
        measurableSet_Ioc hi.integrableOn hi.integrableOn
      rw [Iic_union_Ioc_eq_Iic hx] at h0
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx]; linarith
  exact heq ▸ (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 y)
    (hc.stronglyMeasurableAtFilter volume (𝓝 y)) hc.continuousAt).const_add _

private lemma hasDerivAt_setIntegral_Ioi {h : ℝ → ℝ} (hc : Continuous h)
    (hi : Integrable h volume) (y : ℝ) :
    HasDerivAt (fun x ↦ ∫ t in Set.Ioi x, h t) (-h y) y := by
  have heq : (fun x ↦ ∫ t in Set.Ioi x, h t) =
      fun x ↦ (∫ t, h t) - ∫ t in Set.Iic x, h t := funext fun x ↦ by
    have hs := integral_add_compl (measurableSet_Iic (a := x)) hi
    rw [Set.compl_Iic] at hs; linarith
  exact heq ▸ ((hasDerivAt_setIntegral_Iic hc hi y).const_sub _).congr_deriv (by ring)

private lemma assMon_effCDF_props {f g : ℝ → ℝ} (hMon : AssMon f g) :
    (∀ x, 0 < effCDF f x) ∧ (∀ x, 0 < effSurvival f x) ∧
      (∀ x, effCDF f x + effSurvival f x = 1) ∧ (∀ x, HasDerivAt (effCDF f) (f x) x) ∧
      (∀ x, HasDerivAt (effSurvival f) (-f x) x) ∧
      Continuous (effCDF f) ∧ Continuous (effSurvival f) := by
  obtain ⟨hf_pos, hf_cont, hf_int, hf_one, _⟩ := assMon_parts hMon
  have hsum (x : ℝ) : effCDF f x + effSurvival f x = 1 := by
    rw [effCDF_def, effSurvival_def, ← Set.compl_Iic,
      integral_add_compl (measurableSet_Iic (a := x)) hf_int, hf_one]
  have hpos_set {s : Set ℝ} {a b : ℝ} (hab : a < b) (hs : Set.Ioc a b ⊆ s) :
      0 < ∫ y in s, f y := by
    obtain ⟨m, _, hm⟩ :=
      isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab.le) hf_cont.continuousOn
    refine ((mul_pos (sub_pos.mpr hab) (hf_pos m)).trans_le ?_).trans_le
      (setIntegral_mono_set hf_int.integrableOn (ae_of_all _ fun y ↦ (hf_pos y).le)
        (Eventually.of_forall hs))
    rw [← smul_eq_mul, ← Real.volume_real_Ioc_of_le hab.le, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      hf_int.integrableOn measurableSet_Ioc fun _ hy ↦ hm (Ioc_subset_Icc_self hy)
  have hFd (x : ℝ) : HasDerivAt (effCDF f) (f x) x :=
    (hasDerivAt_setIntegral_Iic hf_cont hf_int x).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ effCDF_def f _)
  have hFbd (x : ℝ) : HasDerivAt (effSurvival f) (-f x) x :=
    ((show effSurvival f = fun t ↦ 1 - effCDF f t from
      funext fun t ↦ eq_sub_of_add_eq' (hsum t)) ▸ ((hFd x).const_sub 1)).congr_deriv (by ring)
  exact ⟨fun x ↦ effCDF_def f x ▸ hpos_set (sub_one_lt x) Ioc_subset_Iic_self,
    fun x ↦ effSurvival_def f x ▸ hpos_set (lt_add_one x) Ioc_subset_Ioi_self,
    hsum, hFd, hFbd, continuous_iff_continuousAt.mpr fun x ↦ (hFd x).continuousAt,
    continuous_iff_continuousAt.mpr fun x ↦ (hFbd x).continuousAt⟩

private lemma integrable_gf_of_assG_assMon {f g : ℝ → ℝ} (hG : AssG g) (hMon : AssMon f g) :
    Integrable (fun y ↦ g y * f y) volume ∧ Integrable (fun y ↦ g y ^ 2 * f y) volume := by
  rcases assG_iff.mp hG with ⟨hg_cd, C, _, hCg⟩
  obtain ⟨hf_pos, hf_cont, hf_int, _, hf2_int, _⟩ := assMon_parts hMon
  have hf_nn (y : ℝ) : 0 ≤ f y := (hf_pos y).le
  have h1 : Integrable (fun y ↦ |y| * f y) volume :=
    (hf_int.add hf2_int).mono' (continuous_abs.mul hf_cont).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hf_nn y), Pi.add_apply]
        nlinarith [sq_nonneg (|y| - 1), sq_abs y, hf_nn y])
  refine ⟨((hf_int.add h1).const_mul C).mono' (hg_cd.continuous.mul hf_cont).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn y), Pi.add_apply]
        exact (mul_le_mul_of_nonneg_right (hCg y) (hf_nn y)).trans_eq (by ring)),
    ((hf_int.add hf2_int).const_mul (2 * C ^ 2)).mono'
      ((hg_cd.continuous.pow 2).mul hf_cont).aestronglyMeasurable (ae_of_all _ fun y ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_sq, abs_of_nonneg (hf_nn y), Pi.add_apply]
        have hb : g y ^ 2 ≤ (C * (1 + |y|)) ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hCg y) 2
        have hb2 : g y ^ 2 ≤ 2 * C ^ 2 * (1 + y ^ 2) := by
          nlinarith [hb, sq_nonneg (|y| - 1), sq_abs y, sq_nonneg C]
        exact (mul_le_mul_of_nonneg_right hb2 (hf_nn y)).trans_eq (by ring))⟩

private lemma convexOn_and_strict_of_halfLines {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_diff : ∀ n ≠ 0, DifferentiableAt ℝ g n)
    (hcross : ∀ t < 0, ∀ s > 0, deriv g t < deriv g s) :
    (MonotoneOn (deriv g) (Iio 0) → MonotoneOn (deriv g) (Ioi 0) → ConvexOn ℝ Set.univ g) ∧
      (StrictMonoOn (deriv g) (Iio 0) → StrictMonoOn (deriv g) (Ioi 0) →
        StrictConvexOn ℝ Set.univ g) := by
  have hslope {t s : ℝ} (ht : t < 0) (hs : 0 < s) :
      (g 0 - g t) / (0 - t) < (g s - g 0) / (s - 0) := by
    obtain ⟨c₁, hc₁, h₁⟩ := exists_deriv_eq_slope g ht hg_cont.continuousOn fun x hx ↦
      (hg_diff x hx.2.ne).differentiableWithinAt
    obtain ⟨c₂, hc₂, h₂⟩ := exists_deriv_eq_slope g hs hg_cont.continuousOn fun x hx ↦
      (hg_diff x hx.1.ne').differentiableWithinAt
    exact h₁ ▸ h₂ ▸ hcross c₁ hc₁.2 c₂ hc₂.1
  refine ⟨fun hmN hmP ↦ ?_, fun hmN hmP ↦ ?_⟩
  · have hN : ConvexOn ℝ (Iic 0) g :=
      (by rwa [interior_Iic] : MonotoneOn (deriv g) (interior (Iic 0))).convexOn_of_deriv
        (convex_Iic 0) hg_cont.continuousOn fun x hx ↦
        (hg_diff x (mem_Iio.mp (by rwa [interior_Iic] at hx)).ne).differentiableWithinAt
    have hP : ConvexOn ℝ (Ici 0) g :=
      (by rwa [interior_Ici] : MonotoneOn (deriv g) (interior (Ici 0))).convexOn_of_deriv
        (convex_Ici 0) hg_cont.continuousOn fun x hx ↦
        (hg_diff x (mem_Ioi.mp (by rwa [interior_Ici] at hx)).ne').differentiableWithinAt
    refine convexOn_of_slope_mono_adjacent convex_univ fun {x y z} _ _ hxy hyz ↦ ?_
    by_cases hz0 : z ≤ 0; · exact hN.slope_mono_adjacent (mem_Iic.mpr (by linarith)) hz0 hxy hyz
    by_cases hx0 : 0 ≤ x; · exact hP.slope_mono_adjacent hx0 (mem_Ici.mpr (by linarith)) hxy hyz
    push Not at hz0 hx0; rcases lt_trichotomy y 0 with hy | rfl | hy
    · have h2 := (hslope hy hz0).le; rw [sub_zero, div_le_div_iff₀ (by linarith) hz0] at h2
      exact (hN.slope_mono_adjacent (mem_Iic.mpr hx0.le) le_rfl hxy hy).trans
        (by rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith)
    · exact (hslope hx0 hz0).le
    · have h1 := (hslope hx0 hy).le; rw [sub_zero, div_le_div_iff₀ (by linarith) hy] at h1
      exact (show (g y - g x) / (y - x) ≤ (g y - g 0) / (y - 0) by
        rw [sub_zero, div_le_div_iff₀ (by linarith) hy]; nlinarith).trans
        (hP.slope_mono_adjacent le_rfl (mem_Ici.mpr hz0.le) hy hyz)
  · have hN : StrictConvexOn ℝ (Iic 0) g :=
      (by rwa [interior_Iic] : StrictMonoOn (deriv g) (interior (Iic 0))).strictConvexOn_of_deriv
        (convex_Iic 0) hg_cont.continuousOn
    have hP : StrictConvexOn ℝ (Ici 0) g :=
      (by rwa [interior_Ici] : StrictMonoOn (deriv g) (interior (Ici 0))).strictConvexOn_of_deriv
        (convex_Ici 0) hg_cont.continuousOn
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
      exact (show (g y - g x) / (y - x) < (g y - g 0) / (y - 0) by
        rw [sub_zero, div_lt_div_iff₀ (by linarith) hy]; nlinarith).trans
        (hP.slope_strict_mono_adjacent le_rfl (mem_Ici.mpr hz0.le) hy hyz)

end MonopolistHelpers

section MonopolistInverses

private lemma invFunOn_Iic_props {φ : ℝ → ℝ} {b : ℝ} (hcont : Continuous φ)
    (hbot : Tendsto φ atBot atBot) (hb : φ b = 0) (hsm : StrictMonoOn φ (Set.Iic b))
    (hcd : ContDiffOn ℝ 1 φ (Set.Iio b)) (hdp : ∀ y < b, 0 < deriv φ y) :
    let ψ := Function.invFunOn φ (Set.Iic b)
    (∀ u ≤ 0, ψ u ≤ b ∧ φ (ψ u) = u) ∧ (∀ u < 0, ψ u < b) ∧ ψ 0 = b ∧
      (∀ y ≤ b, ψ (φ y) = y) ∧ StrictMonoOn ψ (Set.Iic 0) ∧ ContinuousOn ψ (Set.Iic 0) ∧
      (∀ u < 0, HasDerivAt ψ (deriv φ (ψ u))⁻¹ u) ∧ ContDiffOn ℝ 1 ψ (Set.Iio 0) ∧
      Tendsto ψ (𝓝[<] 0) (𝓝 b) ∧ Tendsto ψ atBot atBot := by
  let ψ := Function.invFunOn φ (Set.Iic b)
  have hex : ∀ u ≤ 0, ∃ y ∈ Set.Iic b, φ y = u := fun u hu ↦ by
    obtain ⟨L, hLu, hLb⟩ := ((hbot.eventually (eventually_le_atBot u)).and
      (eventually_le_atBot b)).exists
    obtain ⟨y, hy, hyu⟩ := intermediate_value_Icc hLb hcont.continuousOn ⟨hLu, hb.symm ▸ hu⟩
    exact ⟨y, hy.2, hyu⟩
  have hle (u : ℝ) (hu : u ≤ 0) : ψ u ≤ b := Function.invFunOn_mem (hex u hu)
  have heq (u : ℝ) (hu : u ≤ 0) : φ (ψ u) = u := Function.invFunOn_eq (hex u hu)
  have hlt (u : ℝ) (hu : u < 0) : ψ u < b :=
    (hle u hu.le).lt_of_ne fun he ↦ hu.ne <| by rw [← heq u hu.le, he, hb]
  have h0 : ψ 0 = b := hsm.injOn (hle 0 le_rfl) le_rfl ((heq 0 le_rfl).trans hb.symm)
  have hrinv (y : ℝ) (hy : y ≤ b) : ψ (φ y) = y :=
    hsm.injOn (Function.invFunOn_apply_mem hy) hy (Function.invFunOn_apply_eq hy)
  have hψ_sm : StrictMonoOn ψ (Set.Iic 0) := fun u₁ hu₁ u₂ hu₂ hlt' ↦ by
    by_contra! hle'
    have h1 := hsm.monotoneOn (hle u₂ hu₂) (hle u₁ hu₁) hle'
    rw [heq u₂ hu₂, heq u₁ hu₁] at h1; linarith
  have hψ_cont : ContinuousOn ψ (Set.Iic 0) :=
    ODE.strictMono_inv_continuousOn hsm hle heq (convex_Iic _)
  have hψ_deriv (u : ℝ) (hu : u < 0) : HasDerivAt ψ (deriv φ (ψ u))⁻¹ u :=
    HasDerivAt.of_local_left_inverse
      ((hψ_cont.mono Iio_subset_Iic_self).continuousAt (isOpen_Iio.mem_nhds hu))
      (((hcd.differentiableOn one_ne_zero).differentiableAt
        (isOpen_Iio.mem_nhds (hlt u hu))).hasDerivAt)
      (hdp _ (hlt u hu)).ne' (eventually_of_mem (Iio_mem_nhds hu) fun s hs ↦ heq s hs.le)
  have hψ_cd : ContDiffOn ℝ 1 ψ (Set.Iio 0) := by
    have hcd_d : ContinuousOn (deriv φ) (Set.Iio b) :=
      (hcd.continuousOn_derivWithin isOpen_Iio.uniqueDiffOn le_rfl).congr fun x hx ↦
        (derivWithin_of_isOpen isOpen_Iio hx).symm
    refine (contDiffOn_one_iff_derivWithin isOpen_Iio.uniqueDiffOn).mpr
      ⟨fun u hu ↦ (hψ_deriv u hu).differentiableAt.differentiableWithinAt,
        ((hcd_d.comp (hψ_cont.mono Iio_subset_Iic_self) fun u hu ↦ hlt u hu).inv₀
          fun u hu ↦ (hdp _ (hlt u hu)).ne').congr fun u hu ↦ by
            rw [derivWithin_of_isOpen isOpen_Iio hu, (hψ_deriv u hu).deriv]; rfl⟩
  have hlim0 : Tendsto ψ (𝓝[<] 0) (𝓝 b) :=
    h0 ▸ (hψ_cont.continuousWithinAt le_rfl).mono_left (nhdsWithin_mono 0 Iio_subset_Iic_self)
  have hlimBot : Tendsto ψ atBot atBot := tendsto_atBot_atBot.mpr fun M ↦ by
    have hU : φ (min M b) ≤ 0 := by
      simpa [hb] using hsm.monotoneOn (min_le_right M b) le_rfl (min_le_right M b)
    exact ⟨φ (min M b), fun u hu ↦ (hψ_sm.monotoneOn (hu.trans hU) hU hu).trans
      ((hrinv (min M b) (min_le_right M b)).le.trans (min_le_left M b))⟩
  exact ⟨fun u hu ↦ ⟨hle u hu, heq u hu⟩, hlt, h0, hrinv, hψ_sm, hψ_cont, hψ_deriv, hψ_cd,
    hlim0, hlimBot⟩

private lemma invFunOn_Ici_props {φ : ℝ → ℝ} {a : ℝ} (hcont : Continuous φ)
    (htop : Tendsto φ atTop atTop) (ha : φ a = 0) (hsm : StrictMonoOn φ (Set.Ici a))
    (hcd : ContDiffOn ℝ 1 φ (Set.Ioi a)) (hdp : ∀ y > a, 0 < deriv φ y) :
    let ψ := Function.invFunOn φ (Set.Ici a)
    (∀ u ≥ 0, a ≤ ψ u ∧ φ (ψ u) = u) ∧ (∀ u > 0, a < ψ u) ∧ ψ 0 = a ∧
      (∀ y ≥ a, ψ (φ y) = y) ∧ StrictMonoOn ψ (Set.Ici 0) ∧ ContinuousOn ψ (Set.Ici 0) ∧
      (∀ u > 0, HasDerivAt ψ (deriv φ (ψ u))⁻¹ u) ∧ ContDiffOn ℝ 1 ψ (Set.Ioi 0) ∧
      Tendsto ψ (𝓝[>] 0) (𝓝 a) ∧ Tendsto ψ atTop atTop := by
  let φn : ℝ → ℝ := -φ ∘ fun t : ℝ ↦ -t; let ψ := Function.invFunOn φ (Set.Ici a)
  let ψn := Function.invFunOn φn (Set.Iic (-a))
  have hdn (u : ℝ) (hu : u < -a) : HasDerivAt φn (deriv φ (-u)) u := by
    have hd := ((hcd.differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioi.mem_nhds (by linarith : a < -u))).hasDerivAt
    exact (hd.comp u (hasDerivAt_id u).neg).fun_neg.congr_deriv (by ring)
  obtain ⟨hn_bnd, hn_lt, hn0, hn_rinv, hn_sm, hn_cont, hn_deriv, hn_cd, hn_lim0, hn_limB⟩ :=
    invFunOn_Iic_props (b := -a) (hcont.comp continuous_neg).neg
      (tendsto_neg_atTop_atBot.comp (htop.comp tendsto_neg_atBot_atTop)) (by simp [ha])
      (fun x hx y hy hxy ↦ neg_lt_neg (hsm (mem_Ici.mpr (by linarith [mem_Iic.mp hy]))
        (mem_Ici.mpr (by linarith [mem_Iic.mp hx])) (neg_lt_neg hxy)))
      ((hcd.comp contDiff_neg.contDiffOn fun x hx ↦
        mem_Ioi.mpr (by linarith [mem_Iio.mp hx])).neg)
      fun u hu ↦ (hdn u hu).deriv ▸ hdp (-u) (by linarith)
  have hex : ∀ u ≥ 0, ∃ y ∈ Set.Ici a, φ y = u := fun u hu ↦ by
    obtain ⟨h1, h2⟩ := hn_bnd (-u) (neg_nonpos.mpr hu)
    change ψn (-u) ≤ -a at h1; change -φ (-ψn (-u)) = -u at h2
    exact ⟨-ψn (-u), mem_Ici.mpr (by linarith), by linarith⟩
  have heq_neg (u : ℝ) (hu : 0 ≤ u) : ψ u = -ψn (-u) := by
    obtain ⟨h1, h2⟩ := hn_bnd (-u) (neg_nonpos.mpr hu)
    change ψn (-u) ≤ -a at h1; change -φ (-ψn (-u)) = -u at h2
    exact hsm.injOn (Function.invFunOn_mem (hex u hu)) (mem_Ici.mpr (by linarith)) <| by
      rw [Function.invFunOn_eq (hex u hu)]; linarith
  have hev_Ioi : EqOn ψ (fun t ↦ -ψn (-t)) (Set.Ioi 0) := fun t ht ↦ heq_neg t ht.le
  refine ⟨fun u hu ↦ ⟨Function.invFunOn_mem (hex u hu), Function.invFunOn_eq (hex u hu)⟩,
    fun u hu ↦ by change a < ψ u; rw [heq_neg u hu.le]; linarith [hn_lt (-u) (neg_neg_of_pos hu)],
    by change ψ 0 = a; rw [heq_neg 0 le_rfl, neg_zero]; dsimp only [ψn, φn]; rw [hn0, neg_neg],
    fun y hy ↦ hsm.injOn (Function.invFunOn_apply_mem hy) hy (Function.invFunOn_apply_eq hy),
    fun u₁ hu₁ u₂ hu₂ hlt ↦ by
      change ψ u₁ < ψ u₂; rw [heq_neg u₁ hu₁, heq_neg u₂ hu₂]
      exact neg_lt_neg (hn_sm (neg_nonpos.mpr hu₂) (neg_nonpos.mpr hu₁) (neg_lt_neg hlt)),
    (hn_cont.comp continuousOn_neg fun t ht ↦ neg_nonpos.mpr ht).neg.congr fun t ht ↦ heq_neg t ht,
    fun u hu ↦ ?_,
    ((hn_cd.comp contDiff_neg.contDiffOn fun t ht ↦
      mem_Iio.mpr (neg_neg_of_pos ht)).neg).congr hev_Ioi,
    ?_, ?_⟩
  · have hd := ((hn_deriv (-u) (neg_neg_of_pos hu)).comp u (hasDerivAt_id u).neg).fun_neg
    refine (hd.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hu) fun t ht ↦
      heq_neg t ht.le)).congr_deriv ?_
    have hdx := (hdn (ψn (-u)) (hn_lt (-u) (neg_neg_of_pos hu))).deriv
    change deriv φn (ψn (-u)) = deriv φ (-ψn (-u)) at hdx
    change -((deriv φn (ψn (-u)))⁻¹ * -1) = (deriv φ (ψ u))⁻¹
    rw [hdx, ← heq_neg u hu.le]; ring
  · have hcomp : Tendsto (fun t : ℝ ↦ -ψn (-t)) (𝓝[>] 0) (𝓝 a) := by
      have hn_mem : Tendsto (fun t : ℝ ↦ -t) (𝓝[>] 0) (𝓝[<] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_,
          eventually_nhdsWithin_of_forall fun t ht ↦ neg_neg_of_pos ht⟩
        simpa only [neg_zero] using
          (continuousAt_neg (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using (hn_lim0.comp hn_mem).neg
    exact hcomp.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ (heq_neg t ht.le).symm)
  · have ht := (tendsto_neg_atBot_atTop.comp hn_limB).comp tendsto_neg_atTop_atBot
    exact ht.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun u hu ↦ (heq_neg u hu).symm)

/-- Full inverse, regularity (`C¹` on `(-∞, 0)`), and limit properties of `monLeftInv`. -/
theorem monLeftInv_props {f g : ℝ → ℝ} (hG : AssG g) (hMon : AssMon f g) :
    let yMinus := sInf {y : ℝ | effCDF f y / f y + y - g y = 0}
    (∀ u ≤ 0, monLeftInv f g u ≤ yMinus ∧ monLeftFun f g (monLeftInv f g u) = u) ∧
      (∀ u < 0, monLeftInv f g u < yMinus) ∧ monLeftInv f g 0 = yMinus ∧
      (∀ y ≤ yMinus, monLeftInv f g (monLeftFun f g y) = y) ∧
      StrictMonoOn (monLeftInv f g) (Set.Iic 0) ∧ ContinuousOn (monLeftInv f g) (Set.Iic 0) ∧
      (∀ u < 0, HasDerivAt (monLeftInv f g) (deriv (monLeftFun f g) (monLeftInv f g u))⁻¹ u) ∧
      ContDiffOn ℝ 1 (monLeftInv f g) (Set.Iio 0) ∧
      Tendsto (monLeftInv f g) (𝓝[<] 0) (𝓝 yMinus) ∧ Tendsto (monLeftInv f g) atBot atBot := by
  have hg := (assG_iff.mp hG).1.continuous
  obtain ⟨hf_pos, hf_cont, _, _, _, hcd, hdp, _, _, _, _, hbot, _⟩ := assMon_parts hMon
  have hcont : Continuous (monLeftFun f g) :=
    (((assMon_effCDF_props hMon).2.2.2.2.2.1.div hf_cont fun y ↦ (hf_pos y).ne').add
      continuous_id).sub hg
  exact invFunOn_Iic_props hcont hbot (assMon_yMinus_eq_zero hMon hg)
    (assMon_strictMonoOn_left hMon) hcd hdp

/-- Full inverse, regularity (`C¹` on `(0, ∞)`), and limit properties of `monRightInv`. -/
theorem monRightInv_props {f g : ℝ → ℝ} (hG : AssG g) (hMon : AssMon f g) :
    let yPlus := sSup {y : ℝ | -(effSurvival f y / f y) + y - g y = 0}
    (∀ u ≥ 0, yPlus ≤ monRightInv f g u ∧ monRightFun f g (monRightInv f g u) = u) ∧
      (∀ u > 0, yPlus < monRightInv f g u) ∧ monRightInv f g 0 = yPlus ∧
      (∀ y ≥ yPlus, monRightInv f g (monRightFun f g y) = y) ∧
      StrictMonoOn (monRightInv f g) (Set.Ici 0) ∧ ContinuousOn (monRightInv f g) (Set.Ici 0) ∧
      (∀ u > 0, HasDerivAt (monRightInv f g) (deriv (monRightFun f g) (monRightInv f g u))⁻¹ u) ∧
      ContDiffOn ℝ 1 (monRightInv f g) (Set.Ioi 0) ∧
      Tendsto (monRightInv f g) (𝓝[>] 0) (𝓝 yPlus) ∧ Tendsto (monRightInv f g) atTop atTop := by
  have hg := (assG_iff.mp hG).1.continuous
  obtain ⟨hf_pos, hf_cont, _, _, _, _, _, _, hcd, hdp, _, _, htop⟩ := assMon_parts hMon
  have hcont : Continuous (monRightFun f g) :=
    ((((assMon_effCDF_props hMon).2.2.2.2.2.2.div hf_cont fun y ↦ (hf_pos y).ne').neg).add
      continuous_id).sub hg
  exact invFunOn_Ici_props hcont htop (assMon_yPlus_eq_zero hMon hg)
    (assMon_strictMonoOn_right hMon) hcd hdp

private lemma intervalIntegrable_monMarginal {γc γd : ℝ} (hγc : 0 < γc) (hγd : 0 ≤ γd)
    {f g : ℝ → ℝ} (hG : AssG g) (hMon : AssMon f g) (a b : ℝ) :
    IntervalIntegrable (monMarginal γc γd f g) volume a b := by
  let c := γd + γc; have hc : 0 < c := by positivity
  have hpL : ContinuousOn (fun n : ℝ ↦ monLeftInv f g (c * n) - γc * n) (Set.Iic 0) :=
    (((monLeftInv_props hG hMon).2.2.2.2.2.1).comp
      (continuousOn_const.mul continuousOn_id) fun _ hx ↦
        mul_nonpos_of_nonneg_of_nonpos hc.le hx).sub (continuousOn_const.mul continuousOn_id)
  have hpR : ContinuousOn (fun n : ℝ ↦ monRightInv f g (c * n) - γc * n) (Set.Ici 0) :=
    (((monRightInv_props hG hMon).2.2.2.2.2.1).comp
      (continuousOn_const.mul continuousOn_id) fun _ hx ↦ mul_nonneg hc.le hx).sub
      (continuousOn_const.mul continuousOn_id)
  have hle : ∀ u v : ℝ, u ≤ v → IntervalIntegrable (monMarginal γc γd f g) volume u v := by
    intro u v huv
    by_cases hv0 : v ≤ 0
    · refine ((hpL.mono fun x hx ↦
          (mem_Icc.mp (uIcc_of_le huv ▸ hx)).2.trans hv0).intervalIntegrable
        (a := u) (b := v)).congr_uIoo fun x hx ↦ ?_
      rw [uIoo_of_le huv] at hx; exact (monMarginal_of_neg (hx.2.trans_le hv0)).symm
    · push Not at hv0
      by_cases hu0 : 0 ≤ u
      · refine ((hpR.mono fun x hx ↦
            hu0.trans (mem_Icc.mp (uIcc_of_le huv ▸ hx)).1).intervalIntegrable
            (a := u) (b := v)).congr_uIoo fun x hx ↦ ?_
        rw [uIoo_of_le huv] at hx; exact (monMarginal_of_nonneg (hu0.trans hx.1.le)).symm
      · push Not at hu0
        have hiL : IntervalIntegrable (monMarginal γc γd f g) volume u 0 :=
          ((hpL.mono fun x hx ↦ (mem_Icc.mp (uIcc_of_le hu0.le ▸ hx)).2).intervalIntegrable
            (a := u) (b := 0)).congr_uIoo fun x hx ↦
            (monMarginal_of_neg ((uIoo_of_le hu0.le).subset hx).2).symm
        have hiR : IntervalIntegrable (monMarginal γc γd f g) volume 0 v :=
          ((hpR.mono fun x hx ↦ (mem_Icc.mp (uIcc_of_le hv0.le ▸ hx)).1).intervalIntegrable
            (a := 0) (b := v)).congr_uIoo fun x hx ↦
            (monMarginal_of_nonneg ((uIoo_of_le hv0.le).subset hx).1.le).symm
        exact hiL.trans hiR
  rcases le_total a b with h | h; · exact hle a b h
  exact (hle b a h).symm

/-- `monSchedule` has derivative `monMarginal` at every `n ≠ 0`. -/
theorem hasDerivAt_monSchedule {γc γd : ℝ} (hγc : 0 < γc) (hγd : 0 ≤ γd) {f g : ℝ → ℝ}
    (hG : AssG g) (hMon : AssMon f g) {n : ℝ} (hn : n ≠ 0) :
    HasDerivAt (monSchedule γc γd f g) (monMarginal γc γd f g n) n := by
  let c := γd + γc; have hc : 0 < c := by positivity
  have hint := intervalIntegrable_monMarginal hγc hγd hG hMon 0 n
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · have hm_cont : ContinuousOn (monMarginal γc γd f g) (Set.Iio 0) :=
      ((((monLeftInv_props hG hMon).2.2.2.2.2.1.mono Iio_subset_Iic_self).comp
        ((continuousOn_const (c := c)).mul continuousOn_id) fun _ hx ↦
          mul_neg_of_pos_of_neg hc hx).sub
        ((continuousOn_const (c := γc)).mul continuousOn_id)).congr fun x hx ↦ by
          simp only [Pi.sub_apply, Function.comp_apply, Pi.mul_apply, id_eq]
          rw [monMarginal_of_neg hx]
    exact intervalIntegral.integral_hasDerivAt_right hint
      (hm_cont.stronglyMeasurableAtFilter isOpen_Iio n hlt)
      (hm_cont.continuousAt (isOpen_Iio.mem_nhds hlt))
  · have hm_cont : ContinuousOn (monMarginal γc γd f g) (Set.Ioi 0) :=
      ((((monRightInv_props hG hMon).2.2.2.2.2.1.mono Ioi_subset_Ici_self).comp
        ((continuousOn_const (c := c)).mul continuousOn_id) fun _ hx ↦ mul_pos hc hx).sub
        ((continuousOn_const (c := γc)).mul continuousOn_id)).congr fun x hx ↦ by
          simp only [Pi.sub_apply, Function.comp_apply, Pi.mul_apply, id_eq]
          rw [monMarginal_of_pos hx]
    exact intervalIntegral.integral_hasDerivAt_right hint
      (hm_cont.stronglyMeasurableAtFilter isOpen_Ioi n hgt)
      (hm_cont.continuousAt (isOpen_Ioi.mem_nhds hgt))

/-- `deriv (monSchedule γc γd f g) n = monMarginal γc γd f g n` for `n ≠ 0`. -/
theorem deriv_monSchedule {γc γd : ℝ} (hγc : 0 < γc) (hγd : 0 ≤ γd) {f g : ℝ → ℝ}
    (hG : AssG g) (hMon : AssMon f g) {n : ℝ} (hn : n ≠ 0) :
    deriv (monSchedule γc γd f g) n = monMarginal γc γd f g n :=
  (hasDerivAt_monSchedule hγc hγd hG hMon hn).deriv

/-- `monSchedule γc γd f g` is a valid `C²`-off-`0` price schedule. -/
theorem isPriceSchedule_monSchedule {γc γd : ℝ} (hγc : 0 < γc) (hγd : 0 ≤ γd)
    {f g : ℝ → ℝ} (hG : AssG g) (hMon : AssMon f g) :
    IsPriceSchedule (monSchedule γc γd f g) := by
  let c := γd + γc; have hc : 0 < c := by positivity
  refine isPriceSchedule_iff.mpr ⟨intervalIntegral.continuous_primitive
    (intervalIntegrable_monMarginal hγc hγd hG hMon) 0, monSchedule_zero _ _ _ _, ?_⟩
  have hcd_neg : ContDiffOn ℝ 1 (deriv (monSchedule γc γd f g)) (Set.Iio 0) :=
    (((monLeftInv_props hG hMon).2.2.2.2.2.2.2.1.comp (contDiff_const.mul contDiff_id).contDiffOn
      fun _ hx ↦ mul_neg_of_pos_of_neg hc hx).sub
      (contDiff_const.mul contDiff_id).contDiffOn).congr fun n hn ↦ by
        simp only [Function.comp_apply, id_eq]
        rw [deriv_monSchedule hγc hγd hG hMon (mem_Iio.mp hn).ne, monMarginal_of_neg hn]
  have hcd_pos : ContDiffOn ℝ 1 (deriv (monSchedule γc γd f g)) (Set.Ioi 0) :=
    (((monRightInv_props hG hMon).2.2.2.2.2.2.2.1.comp (contDiff_const.mul contDiff_id).contDiffOn
      fun _ hx ↦ mul_pos hc hx).sub
      (contDiff_const.mul contDiff_id).contDiffOn).congr fun n hn ↦ by
        simp only [Function.comp_apply, id_eq]
        rw [deriv_monSchedule hγc hγd hG hMon (mem_Ioi.mp hn).ne', monMarginal_of_pos hn]
  have hcd_all : ContDiffOn ℝ 1 (deriv (monSchedule γc γd f g)) ({0}ᶜ) := by
    rw [show ({0}ᶜ : Set ℝ) = Set.Iio 0 ∪ Set.Ioi 0 from Set.Iio_union_Ioi.symm]
    exact hcd_neg.union_of_isOpen hcd_pos isOpen_Iio isOpen_Ioi
  refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_compl_singleton).mpr
    ⟨fun n hn ↦ (hasDerivAt_monSchedule hγc hγd hG hMon hn).differentiableAt.differentiableWithinAt,
      by simp, hcd_all⟩

/-- `monSchedule γc γd f g` is admissible for `K = 1` (`\label{lem:dealer:mon}`). -/
theorem isAdmissible_monSchedule {γc γd : ℝ} (hγc : 0 < γc) (hγd : 0 ≤ γd)
    {f g : ℝ → ℝ} (hG : AssG g) (hMon : AssMon f g) :
    IsAdmissible 1 γc (monSchedule γc γd f g) := by
  let P := monSchedule γc γd f g; let Q : ℝ → ℝ := fun n ↦ (γc / 2) * n ^ 2 + P n
  let c := γd + γc; have hc : 0 < c := by positivity
  have hPs := isPriceSchedule_monSchedule hγc hγd hG hMon
  have hL := monLeftInv_props hG hMon; have hR := monRightInv_props hG hMon
  have hQ_deriv {n : ℝ} (hn : n ≠ 0) : HasDerivAt Q (γc * n + monMarginal γc γd f g n) n := by
    have hq : HasDerivAt (fun t : ℝ ↦ (γc / 2) * t ^ 2) (γc * n) n := by
      convert (hasDerivAt_pow 2 n).const_mul (γc / 2) using 1; simp; ring
    exact hq.add (hasDerivAt_monSchedule hγc hγd hG hMon hn)
  have hQ_cont : Continuous Q := (continuous_const.mul (continuous_pow 2)).add hPs.continuous
  have hd_neg {t : ℝ} (ht : t < 0) : deriv Q t = monLeftInv f g (c * t) := by
    rw [(hQ_deriv ht.ne).deriv, monMarginal_of_neg ht]; ring
  have hd_pos {s : ℝ} (hs : 0 < s) : deriv Q s = monRightInv f g (c * s) := by
    rw [(hQ_deriv hs.ne').deriv, monMarginal_of_pos hs]; ring
  have hQ_sc : StrictConvexOn ℝ Set.univ Q := (convexOn_and_strict_of_halfLines hQ_cont
    (fun _ hn ↦ (hQ_deriv hn).differentiableAt) fun t ht s hs ↦ by
      rw [hd_neg ht, hd_pos hs]
      exact ((hL.2.1 _ (mul_neg_of_pos_of_neg hc ht)).trans (assMon_yMinus_lt_yPlus hMon)).trans
        (hR.2.1 _ (mul_pos hc hs))).2
    (fun a ha b hb hab ↦ by
      rw [hd_neg ha, hd_neg hb]
      exact hL.2.2.2.2.1 (mul_neg_of_pos_of_neg hc ha).le (mul_neg_of_pos_of_neg hc hb).le
        (mul_lt_mul_of_pos_left hab hc))
    (fun a ha b hb hab ↦ by
      rw [hd_pos ha, hd_pos hb]
      exact hR.2.2.2.2.1 (mul_pos hc ha).le (mul_pos hc hb).le (mul_lt_mul_of_pos_left hab hc))
  have hbot : Tendsto (fun n ↦ γc * n + deriv P n) atBot atBot :=
    (hL.2.2.2.2.2.2.2.2.2.comp (tendsto_id.const_mul_atBot hc)).congr'
      ((eventually_lt_atBot 0).mono fun n hn ↦ by
        simp only [Function.comp_apply, id_eq, P]
        rw [deriv_monSchedule hγc hγd hG hMon hn.ne, monMarginal_of_neg hn, add_sub_cancel])
  have htop : Tendsto (fun n ↦ γc * n + deriv P n) atTop atTop :=
    (hR.2.2.2.2.2.2.2.2.2.comp (tendsto_id.const_mul_atTop hc)).congr'
      ((eventually_gt_atTop 0).mono fun n hn ↦ by
        simp only [Function.comp_apply, id_eq, P]
        rw [deriv_monSchedule hγc hγd hG hMon hn.ne', monMarginal_of_pos hn, add_sub_cancel])
  exact isAdmissible_one_iff.mpr ⟨hPs, hQ_sc, hbot, htop⟩

/-- Closed form for `optTradeSym 1 γc (monSchedule γc γd f g)` when `y < y_-`. -/
theorem optTradeSym_monSchedule_of_lt {γc γd : ℝ} (hγc : 0 < γc) (hγd : 0 ≤ γd)
    {f g : ℝ → ℝ} (hG : AssG g) (hMon : AssMon f g) {y : ℝ}
    (hy : y < sInf {z : ℝ | effCDF f z / f z + z - g z = 0}) :
    optTradeSym 1 γc (monSchedule γc γd f g) y = monLeftFun f g y / (γd + γc) := by
  let c := γd + γc; have hc : 0 < c := by positivity
  let n := monLeftFun f g y / c
  have hn : n < 0 := div_neg_of_neg_of_pos (assMon_lt_zero_of_lt_yMinus hMon hy) hc
  have hcan := optTradeSym_symMarginal_cancel (K := 1) le_rfl
    (isAdmissible_monSchedule hγc hγd hG hMon) hn.ne
  rw [Nat.cast_one, one_mul, deriv_monSchedule hγc hγd hG hMon hn.ne, monMarginal_of_neg hn] at hcan
  rw [show γc * n + (monLeftInv f g (c * n) - γc * n) = monLeftInv f g (monLeftFun f g y) by
      rw [mul_div_cancel₀ _ hc.ne']; ring,
    (monLeftInv_props hG hMon).2.2.2.1 y hy.le] at hcan
  exact hcan

/-- Closed form for `optTradeSym 1 γc (monSchedule γc γd f g)` when `y > y_+`. -/
theorem optTradeSym_monSchedule_of_gt {γc γd : ℝ} (hγc : 0 < γc) (hγd : 0 ≤ γd)
    {f g : ℝ → ℝ} (hG : AssG g) (hMon : AssMon f g) {y : ℝ}
    (hy : sSup {z : ℝ | -(effSurvival f z / f z) + z - g z = 0} < y) :
    optTradeSym 1 γc (monSchedule γc γd f g) y = monRightFun f g y / (γd + γc) := by
  let c := γd + γc; have hc : 0 < c := by positivity
  let n := monRightFun f g y / c
  have hn : 0 < n := div_pos (assMon_pos_of_yPlus_lt hMon hy) hc
  have hcan := optTradeSym_symMarginal_cancel (K := 1) le_rfl
    (isAdmissible_monSchedule hγc hγd hG hMon) hn.ne'
  rw [Nat.cast_one, one_mul, deriv_monSchedule hγc hγd hG hMon hn.ne',
    monMarginal_of_pos hn] at hcan
  rw [show γc * n + (monRightInv f g (c * n) - γc * n) = monRightInv f g (monRightFun f g y) by
      rw [mul_div_cancel₀ _ hc.ne']; ring,
    (monRightInv_props hG hMon).2.2.2.1 y hy.le] at hcan
  exact hcan

/-- `optTradeSym 1 γc (monSchedule γc γd f g) y = 0` on the bid-ask spread `[y_-, y_+]`. -/
theorem optTradeSym_monSchedule_of_mem_Icc {γc γd : ℝ} (hγc : 0 < γc) (hγd : 0 ≤ γd)
    {f g : ℝ → ℝ} (hG : AssG g) (hMon : AssMon f g) {y : ℝ}
    (hy : y ∈ Set.Icc (sInf {z : ℝ | effCDF f z / f z + z - g z = 0})
      (sSup {z : ℝ | -(effSurvival f z / f z) + z - g z = 0})) :
    optTradeSym 1 γc (monSchedule γc γd f g) y = 0 := by
  let c := γd + γc; have hc : 0 < c := by positivity
  by_contra hne
  have hfoc := optTradeSym_foc (K := 1) le_rfl (isAdmissible_monSchedule hγc hγd hG hMon) hne
  rw [Nat.cast_one, one_mul, deriv_monSchedule hγc hγd hG hMon hne] at hfoc
  rcases lt_or_gt_of_ne hne with hn | hn
  · rw [monMarginal_of_neg hn] at hfoc
    linarith [(monLeftInv_props hG hMon).2.1 _ (mul_neg_of_pos_of_neg hc hn), hy.1]
  · rw [monMarginal_of_pos hn] at hfoc
    linarith [(monRightInv_props hG hMon).2.1 _ (mul_pos hc hn), hy.2]

/-- Linear growth bound `|n^*(y)| ≤ (|y| + |g y|) / γc` for `monSchedule`. -/
theorem monSchedule_optTradeSym_bound {γc γd : ℝ} (hγc : 0 < γc) (hγd : 0 ≤ γd)
    {f g : ℝ → ℝ} (hG : AssG g) (hMon : AssMon f g) (y : ℝ) :
    |optTradeSym 1 γc (monSchedule γc γd f g) y| ≤ (|y| + |g y|) / γc := by
  let yMinus := sInf {z : ℝ | effCDF f z / f z + z - g z = 0}
  let yPlus := sSup {z : ℝ | -(effSurvival f z / f z) + z - g z = 0}
  have hprops := assMon_effCDF_props hMon; obtain ⟨hf_pos, _⟩ := assMon_parts hMon
  have hc : 0 < γd + γc := by positivity
  have hle_abs : |y - g y| ≤ |y| + |g y| := by
    simpa [sub_eq_add_neg, abs_neg] using abs_add_le y (-g y)
  rcases lt_or_ge y yMinus with hyL | hyL
  · rw [optTradeSym_monSchedule_of_lt hγc hγd hG hMon hyL, abs_div, abs_of_pos hc]
    have hdiv_pos : 0 < effCDF f y / f y := div_pos (hprops.1 y) (hf_pos y)
    have hnum : |monLeftFun f g y| ≤ |y| + |g y| := by
      simp only [monLeftFun_apply]
      rw [abs_of_neg (assMon_lt_zero_of_lt_yMinus hMon hyL)]
      exact (show -(effCDF f y / f y + y - g y) ≤ -(y - g y) by linarith).trans
        ((neg_le_abs _).trans hle_abs)
    exact (div_le_div_of_nonneg_right hnum hc.le).trans
      (div_le_div_of_nonneg_left (by positivity) hγc (by linarith))
  · rcases le_or_gt y yPlus with hyR | hyR
    · rw [optTradeSym_monSchedule_of_mem_Icc hγc hγd hG hMon ⟨hyL, hyR⟩, abs_zero]; positivity
    · rw [optTradeSym_monSchedule_of_gt hγc hγd hG hMon hyR, abs_div, abs_of_pos hc]
      have hdiv_pos : 0 < effSurvival f y / f y := div_pos (hprops.2.1 y) (hf_pos y)
      have hnum : |monRightFun f g y| ≤ |y| + |g y| := by
        simp only [monRightFun_apply]
        rw [abs_of_pos (assMon_pos_of_yPlus_lt hMon hyR)]
        exact (show -(effSurvival f y / f y) + y - g y ≤ y - g y by linarith).trans
          ((le_abs_self _).trans hle_abs)
      exact (div_le_div_of_nonneg_right hnum hc.le).trans
        (div_le_div_of_nonneg_left (by positivity) hγc (by linarith))

/-- Square integrability of `n^*(Y)` under `f` for `monSchedule`. -/
theorem integrable_sq_optTradeSym_monSchedule {γc γd : ℝ} (hγc : 0 < γc) (hγd : 0 ≤ γd)
    {f g : ℝ → ℝ} (hG : AssG g) (hMon : AssMon f g) :
    Integrable (fun y ↦ optTradeSym 1 γc (monSchedule γc γd f g) y ^ 2 * f y) volume := by
  have hn_cont := continuous_optTradeSym (K := 1) le_rfl (isAdmissible_monSchedule hγc hγd hG hMon)
  obtain ⟨hf_pos, hf_cont, _, _, hf2_int, _⟩ := assMon_parts hMon
  obtain ⟨_, hg2_int⟩ := integrable_gf_of_assG_assMon hG hMon
  refine ((hf2_int.add hg2_int).const_mul (2 / γc ^ 2)).mono'
    ((hn_cont.pow 2).mul hf_cont).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_sq, abs_of_nonneg (hf_pos y).le]
  have h0 : |optTradeSym 1 γc (monSchedule γc γd f g) y| ^ 2 ≤ ((|y| + |g y|) / γc) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (monSchedule_optTradeSym_bound hγc hγd hG hMon y) 2
  rw [sq_abs, div_pow] at h0
  have h1 : (|y| + |g y|) ^ 2 ≤ 2 * (y ^ 2 + g y ^ 2) := by
    nlinarith [sq_nonneg (|y| - |g y|), sq_abs y, sq_abs (g y)]
  refine (mul_le_mul_of_nonneg_right (h0.trans (div_le_div_of_nonneg_right h1 (sq_nonneg γc)))
    (hf_pos y).le).trans_eq ?_
  dsimp only [Pi.add_apply]; ring

end MonopolistInverses

end Papers.arxiv_2107_12094
