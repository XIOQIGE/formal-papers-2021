module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dai Pra Paolo, Sartori Elena, Tolotti
   Marco, "Polarization and coherence in mean field games driven by private and social utility",
   arXiv:2107.06667 (v1), https://arxiv.org/abs/2107.06667. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_06667.GameModelNPlayer
import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Sections 2.2–2.4: Mean Field Game, HJB Equation, Kolmogorov Equation, and Consistency

This module formalizes the representative-player mean field game (MFG) analysis of Sections 2.2–2.4
of `arXiv:2107.06667v1` under standard Lean axioms, and re-exports the $N$-player results from
`Papers.arxiv_2107_06667.GameModelNPlayer`:
- closed-form verification and uniqueness for the MFG value difference `mfgZ` (``,
  ``) and value function `mfgValue` (``, ``);
- optimal feedback control representation, dynamic-programming optimality, and almost-everywhere
  uniqueness (``);
- Carathéodory well-posedness, closed/open interval invariance, and closed-form solution for the
  conditional mean `mfgCondMean` (``, ``, ``), plus the
  fixed-point consistency equivalence (``).

## Main declarations

- `Papers.arxiv_2107_06667.hasDerivAt_mfgZ`,
  `Papers.arxiv_2107_06667.eqOn_mfgZ_of_hasDerivWithinAt`: closed-form solution and uniqueness for
  the MFG value difference ODE.
- `Papers.arxiv_2107_06667.hasDerivAt_mfgValue`,
  `Papers.arxiv_2107_06667.mfgCost_mfgOptControl_le`,
  `Papers.arxiv_2107_06667.mfgOptControl_unique_ae`: closed-form MFG value function derivative,
  dynamic-programming optimality, and a.e. uniqueness of `mfgOptControl`.
- `Papers.arxiv_2107_06667.mfgMeanTrajectory_mem_Ioo`,
  `Papers.arxiv_2107_06667.mfgMeanTrajectory_mfgOptControl_eq_mfgCondMean`,
  `Papers.arxiv_2107_06667.mfgConsistency_iff_isMFGEquilibrium`: strict interior invariance,
  forward Kolmogorov solution formula, and equivalence between $m = \mathbb{E}[x_*^m(T)]$ and
  `IsMFGEquilibrium`.

## Source correspondence

- `Polarization_coherence_arxive.tex` (`arXiv:2107.06667v1`), Sections 2.2–2.4 (``,
  lines 229–326: ``, ``, ``, ``,
  ``, ``, ``, ``, ``,
  ``).

## Formalization Notes

- In equation ``, factoring out $\rho = \mathrm{sign}(m + y)$ yields `0` instead of
  `m₀` at $m + y = 0$; `mfgCondMeanPrinted_eq_mfgCondMean_iff` characterizes exact agreement.
-/

public section

namespace Papers.arxiv_2107_06667

open MeasureTheory ProbabilityTheory GameTheory Set

private lemma intervalIntegrable_Icc {f : ℝ → ℝ} {a b u v : ℝ}
    (hf : IntegrableOn f (Icc a b) volume) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
    IntervalIntegrable f volume u v :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr (hf.mono_set (Icc_subset_Icc hu.1 hv.2))

private lemma integral_eq_sub_Icc {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hf' : ContinuousOn f' (Icc a b)) : ∫ t in a..b, f' t = f b - f a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont
    (fun t ht ↦ (hderiv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (uIcc_of_le hab ▸ hf').intervalIntegrable

private lemma nonpos_of_sub_nonpos_on_nonneg {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Icc a b)) (ha : f a ≤ 0)
    (hstep : ∀ r₀ r, a ≤ r₀ → r₀ ≤ r → r ≤ b → (∀ s ∈ Icc r₀ r, 0 ≤ f s) → f r - f r₀ ≤ 0) :
    ∀ r ∈ Icc a b, f r ≤ 0 := by
  intro r hr; by_contra hgt; push Not at hgt
  let S : Set ℝ := { s ∈ Icc a r | f s ≤ 0 }
  have haS : a ∈ S := ⟨⟨le_rfl, hr.1⟩, ha⟩
  have hS_bdd : BddAbove S := ⟨r, fun _ hs ↦ hs.1.2⟩
  set r₀ := sSup S
  have hr₀_ge : a ≤ r₀ := le_csSup hS_bdd haS
  have hr₀_le : r₀ ≤ r := csSup_le ⟨a, haS⟩ fun _ hs ↦ hs.1.2
  have hf_sub : ContinuousOn f (Icc a r) := hcont.mono (Icc_subset_Icc_right hr.2)
  have hr₀_mem : r₀ ∈ S :=
    (hf_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csSup_mem ⟨a, haS⟩ hS_bdd
  have hf_nn : ∀ s ∈ Icc r₀ r, 0 ≤ f s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hts
    · rcases eq_or_lt_of_le hr₀_le with htr | hlt
      · rw [htr]; exact hgt.le
      have hlim := (hf_sub r₀ ⟨hr₀_ge, hr₀_le⟩).mono_left
        (nhdsWithin_mono _ (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hr₀_ge)))
      have : (nhdsWithin r₀ (Ioc r₀ r)).NeBot := by
        rw [nhdsWithin_Ioc_eq_nhdsGT hlt]; exact nhdsGT_neBot r₀
      refine ge_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      by_contra hlt'; push Not at hlt'
      exact not_le_of_gt hw.1 (le_csSup hS_bdd ⟨⟨hr₀_ge.trans hw.1.le, hw.2⟩, hlt'.le⟩)
    · by_contra hlt; push Not at hlt
      exact not_le_of_gt hts (le_csSup hS_bdd ⟨⟨hr₀_ge.trans hs.1, hs.2⟩, hlt.le⟩)
  linarith [hr₀_mem.2, hstep r₀ r hr₀_ge hr₀_le hr.2 hf_nn]

private def clampReal (M r : ℝ) : ℝ := max (-M) (min M r)

private lemma abs_clampReal_le {M : ℝ} (hM : 0 ≤ M) (r : ℝ) : |clampReal M r| ≤ M := by
  dsimp [clampReal]; rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampReal_eq_self {M r : ℝ} (hr : |r| ≤ M) : clampReal M r = r := by
  dsimp [clampReal]; rw [abs_le] at hr; rw [min_eq_right hr.2, max_eq_right hr.1]

private lemma abs_clampReal_sub_le (M r₁ r₂ : ℝ) :
    |clampReal M r₁ - clampReal M r₂| ≤ |r₁ - r₂| :=
  le_trans
    (by simpa [clampReal, max_comm] using abs_max_sub_max_le_abs (min M r₁) (min M r₂) (-M))
    (by simpa using abs_min_sub_min_le_max M r₁ M r₂)

private lemma abs_negPart_sub_le (r₁ r₂ : ℝ) : |negPart r₁ - negPart r₂| ≤ |r₁ - r₂| := by
  simp only [negPart_apply]
  exact (abs_max_sub_max_le_abs (-r₁) (-r₂) 0).trans_eq
    (by rw [show -r₁ - -r₂ = -(r₁ - r₂) by ring, abs_neg])

private lemma glue_continuousOn_Icc {E : Type*} [TopologicalSpace E] {f g : ℝ → E}
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc b c)) (heq : f b = g b) :
    ContinuousOn (fun t ↦ if t ≤ b then f t else g t) (Icc a c) := by
  rw [← Icc_union_Icc_eq_Icc hab hbc]
  refine ContinuousOn.if ?_ (hf.mono fun t ht ↦ ?_) (hg.mono fun t ht ↦ ?_)
  · intro t ht
    have htb : t ≤ b := isClosed_Iic.closure_subset_iff.mpr Subset.rfl ht.2.1
    have hbt : b ≤ t := by
      by_contra hlt; push Not at hlt
      exact ht.2.2 (interior_maximal Iio_subset_Iic_self isOpen_Iio hlt)
    rw [le_antisymm htb hbt]; exact heq
  · have htb : t ≤ b := isClosed_Iic.closure_subset_iff.mpr Subset.rfl ht.2
    rcases ht.1 with h1 | h2; · exact h1
    · exact ⟨hab.trans h2.1, htb⟩
  · have hbt : b ≤ t := isClosed_Ici.closure_subset_iff.mpr (fun _ hx ↦ le_of_not_ge hx) ht.2
    rcases ht.1 with h1 | h2; · exact ⟨hbt, h1.2.trans hbc⟩
    · exact h2

private lemma sign_mul_self_eq_abs (x : ℝ) : Real.sign x * x = |x| := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp [h]
  · rw [Real.sign_of_pos h, abs_of_pos h]; ring


/-! ### Part D: Mean field game HJB, Kolmogorov forward equation, and consistency -/

private lemma continuousOn_mfgZ (m T y : ℝ) : ContinuousOn (fun s ↦ mfgZ m T s y) (Icc 0 T) := by
  have heq : (fun s ↦ mfgZ m T s y) = fun s ↦ 2 * (m + y) / (|m + y| * (T - s) + 1) :=
    funext fun s ↦ mfgZ_apply m T s y
  rw [heq]
  exact ContinuousOn.div continuousOn_const
    ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).add continuousOn_const)
    fun s hs ↦ by nlinarith [abs_nonneg (m + y), sub_nonneg.mpr hs.2]

private lemma hasDerivAt_const_div_linear {c a T t : ℝ} (ha : 0 ≤ a) (ht : t ≤ T) :
    HasDerivAt (fun s ↦ c / (a * (T - s) + 1)) (c * a / (a * (T - t) + 1) ^ 2) t := by
  have hD_pos : 0 < a * (T - t) + 1 := by nlinarith [sub_nonneg.mpr ht]
  have hd_denom : HasDerivAt (fun s ↦ a * (T - s) + 1) (-a) t := by
    have h1 : HasDerivAt (fun s ↦ T - s) (-1) t := by simpa using (hasDerivAt_id t).const_sub T
    simpa [mul_neg_one] using (h1.const_mul a).add_const 1
  refine ((hd_denom.inv hD_pos.ne').const_mul c).congr_deriv ?_; field_simp [hD_pos.ne']

/-- Terminal condition $z(T, y) = 2(m + y)$ for `mfgZ` (``). -/
theorem mfgZ_terminal (m T y : ℝ) : mfgZ m T T y = 2 * (m + y) := by simp [mfgZ_apply]

/-- Derivative identity $\frac{d}{dt} z(t, y) = \frac{1}{2} z(t, y) |z(t, y)|$ for $t \le T$
(``, ``). -/
theorem hasDerivAt_mfgZ {m T t y : ℝ} (ht : t ≤ T) :
    HasDerivAt (fun s ↦ mfgZ m T s y) ((1 / 2 : ℝ) * mfgZ m T t y * |mfgZ m T t y|) t := by
  have hD_pos : 0 < |m + y| * (T - t) + 1 := by nlinarith [abs_nonneg (m + y), sub_nonneg.mpr ht]
  have heq : (fun s ↦ mfgZ m T s y) = fun s ↦ 2 * (m + y) / (|m + y| * (T - s) + 1) :=
    funext fun s ↦ mfgZ_apply m T s y
  rw [heq]
  refine (hasDerivAt_const_div_linear (abs_nonneg (m + y)) ht).congr_deriv ?_
  simp only [mfgZ_apply, abs_div, abs_mul, Nat.abs_ofNat, abs_of_pos hD_pos]
  field_simp [hD_pos.ne']

/-- Uniqueness on $[0, T]$ of classical solutions to the Riccati-type ODE `` for
$z(t, y)$ with terminal value $2(m + y)$. -/
theorem eqOn_mfgZ_of_hasDerivWithinAt {m T y : ℝ} (hT : 0 ≤ T) {z : ℝ → ℝ}
    (hz_cont : ContinuousOn z (Icc 0 T))
    (hz_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt z ((1 / 2 : ℝ) * z t * |z t|) (Icc 0 T) t)
    (hz_term : z T = 2 * (m + y)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    z t = mfgZ m T t y := by
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hz_cont
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_mfgZ m T y)
  let B : ℝ := max 0 (max B₁ B₂)
  have hB : 0 ≤ B := le_max_left _ _
  have hf_lip : ODE.IsCaratheodoryLipschitzOn
      (fun (_ r : ℝ) ↦ (1 / 2 : ℝ) * clampReal B r * |clampReal B r|) 0 T (fun _ ↦ B) := by
    refine ⟨hT, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Filter.Eventually.of_forall fun _ ↦ hB, fun _ ↦ aestronglyMeasurable_const,
      integrableOn_const (hs := measure_Icc_lt_top.ne),
      Filter.Eventually.of_forall fun _ r₁ r₂ ↦ ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    let a : ℝ := clampReal B r₁; let b : ℝ := clampReal B r₂
    have ha : |a| ≤ B := abs_clampReal_le hB r₁; have hb : |b| ≤ B := abs_clampReal_le hB r₂
    have hab : |a - b| ≤ |r₁ - r₂| := abs_clampReal_sub_le B r₁ r₂
    have hq : abs (a * |a| - b * |b|) ≤ |a - b| * |a| + |b| * abs (|a| - |b|) := by
      rw [show a * |a| - b * |b| = (a - b) * |a| + b * (|a| - |b|) by ring]
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_abs])
    have hq2 : |a - b| * |a| + |b| * abs (|a| - |b|) ≤ |a - b| * B + B * |a - b| :=
      add_le_add (mul_le_mul_of_nonneg_left ha (abs_nonneg (a - b)))
        (mul_le_mul hb (abs_abs_sub_abs_le_abs_sub a b) (abs_nonneg (|a| - |b|)) hB)
    rw [show (1 / 2 : ℝ) * a * |a| - (1 / 2 : ℝ) * b * |b| = (1 / 2 : ℝ) * (a * |a| - b * |b|) by
      ring, abs_mul, abs_of_nonneg (by positivity)]
    change (1 / 2 : ℝ) * abs (a * |a| - b * |b|) ≤ B * |r₁ - r₂|
    nlinarith
  have hsol : ∀ {w : ℝ → ℝ} (B' : ℝ), ContinuousOn w (Icc 0 T) →
      (∀ s ∈ Icc 0 T, HasDerivWithinAt w ((1 / 2 : ℝ) * w s * |w s|) (Icc 0 T) s) →
      w T = 2 * (m + y) → (∀ s ∈ Icc 0 T, |w s| ≤ B') → B' ≤ B →
      ∀ s ∈ Icc 0 T,
        w s = 2 * (m + y) - ∫ r in s..T, (1 / 2 : ℝ) * clampReal B (w r) * |clampReal B (w r)| :=
    fun {w} B' hwc hwd hwt hwb hBB s hs ↦ by
      have hsub := integral_eq_sub_Icc hs.2 (hwc.mono (Icc_subset_Icc_left hs.1))
        (fun r hr ↦ (hwd r (Icc_subset_Icc_left hs.1 hr)).mono (Icc_subset_Icc_left hs.1))
        (((continuousOn_const.mul hwc).mul hwc.abs).mono (Icc_subset_Icc_left hs.1))
      have heq : ∫ r in s..T, (1 / 2 : ℝ) * clampReal B (w r) * |clampReal B (w r)| =
          ∫ r in s..T, (1 / 2 : ℝ) * w r * |w r| := intervalIntegral.integral_congr fun r hr ↦ by
        rw [clampReal_eq_self ((hwb r (uIcc_subset_Icc hs (right_mem_Icc.mpr hT) hr)).trans hBB)]
      linarith
  exact (hf_lip.eqOn_backwardSol_of_eq_sub_intervalIntegral hz_cont
      (hsol B₁ hz_cont hz_deriv hz_term hB₁
        ((le_max_left B₁ B₂).trans (le_max_right 0 _))) ht).trans
    (hf_lip.eqOn_backwardSol_of_eq_sub_intervalIntegral (continuousOn_mfgZ m T y)
      (hsol B₂ (continuousOn_mfgZ m T y) (fun s hs ↦ (hasDerivAt_mfgZ hs.2).hasDerivWithinAt)
        (mfgZ_terminal m T y) hB₂ ((le_max_right B₁ B₂).trans (le_max_right 0 _))) ht).symm

/-- Terminal condition $V(T, x, y) = -x(m + y)$ for the MFG value function (``). -/
theorem mfgValue_terminal (m T : ℝ) (b : Bool) (y : ℝ) :
    mfgValue m T T b y = -boolSpin b * (m + y) := by
  rw [mfgValue_def]; simp only [sub_self, mul_zero, zero_add, div_one]
  rcases lt_trichotomy (m + y) 0 with hlt | heq | hgt
  · cases b <;> rw [Real.sign_of_neg hlt, abs_of_neg hlt]
    · rw [boolSpin_false, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr rfl) h]; ring
    · rw [boolSpin_true, ite_eq_right_iff.mpr fun h ↦ by rcases h with h | h <;> norm_num at h]
      ring
  · rw [heq, Real.sign_zero, abs_zero]; simp
  · cases b <;> rw [Real.sign_of_pos hgt, abs_of_pos hgt]
    · rw [boolSpin_false, ite_eq_right_iff.mpr fun h ↦ by rcases h with h | h <;> norm_num at h]
      ring
    · rw [boolSpin_true, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr rfl) h]; ring

/-- Difference $V(t, -1, y) - V(t, 1, y) = z(t, y)$ (``). -/
theorem mfgValue_false_sub_true (m T t y : ℝ) :
    mfgValue m T t false y - mfgValue m T t true y = mfgZ m T t y := by
  rw [mfgValue_def, mfgValue_def, mfgZ_apply]
  rcases lt_trichotomy (m + y) 0 with hlt | heq | hgt
  · rw [Real.sign_of_neg hlt, abs_of_neg hlt, boolSpin_false, boolSpin_true,
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr rfl) h,
      ite_eq_right_iff.mpr fun h ↦ by rcases h with h | h <;> norm_num at h]; ring
  · rw [heq, Real.sign_zero, abs_zero]; simp
  · rw [Real.sign_of_pos hgt, abs_of_pos hgt, boolSpin_false, boolSpin_true,
      ite_eq_right_iff.mpr fun h ↦ by rcases h with h | h <;> norm_num at h,
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr rfl) h]; ring

/-- Flip gradient $\nabla V(t, x, y) = x \, z(t, y)$ (line 270). -/
theorem twoStateFlipGrad_mfgValue (m T t : ℝ) (b : Bool) (y : ℝ) :
    twoStateFlipGrad (fun b' ↦ mfgValue m T t b' y) b = boolSpin b * mfgZ m T t y := by
  simp only [twoStateFlipGrad_apply]; cases b
  · have h := mfgValue_false_sub_true m T t y; simp only [Bool.not_false, boolSpin_false]; linarith
  · simp only [Bool.not_true, boolSpin_true, one_mul]; exact mfgValue_false_sub_true m T t y

/-- Closed-form MFG value function derivative
$\frac{\partial V}{\partial t}(t, x, y) = \frac{1}{2} ((\nabla V(t, x, y))^-)^2$ for $t \le T$
(``, line 289). -/
theorem hasDerivAt_mfgValue {m T t : ℝ} (ht : t ≤ T) (b : Bool) (y : ℝ) :
    HasDerivAt (fun s ↦ mfgValue m T s b y)
      ((1 / 2 : ℝ) * (negPart (twoStateFlipGrad (fun b' ↦ mfgValue m T t b' y) b)) ^ 2) t := by
  rw [twoStateFlipGrad_mfgValue]
  have hD_pos : 0 < |m + y| * (T - t) + 1 := by nlinarith [abs_nonneg (m + y), sub_nonneg.mpr ht]
  by_cases hcond : Real.sign (m + y) = 0 ∨ Real.sign (m + y) = boolSpin b
  · rw [show (fun s ↦ mfgValue m T s b y) = fun _ ↦ -|m + y| from
      funext fun s ↦ by rw [mfgValue_def, ite_eq_left_iff.mpr fun h ↦ absurd hcond h]]
    have hnn : 0 ≤ boolSpin b * mfgZ m T t y := by
      rcases hcond with hs0 | hsb
      · rw [Real.sign_eq_zero_iff] at hs0; simp [mfgZ_apply, hs0]
      · rcases lt_trichotomy (m + y) 0 with hlt | heq | hgt
        · rw [Real.sign_of_neg hlt] at hsb; rw [← hsb, mfgZ_apply, neg_one_mul, ← neg_div]
          exact div_nonneg (by linarith) hD_pos.le
        · simp [mfgZ_apply, heq]
        · rw [Real.sign_of_pos hgt] at hsb; rw [← hsb, mfgZ_apply, one_mul]
          exact div_nonneg (by linarith) hD_pos.le
    rw [show negPart (boolSpin b * mfgZ m T t y) = 0 by
      simp only [negPart_apply, max_eq_right (neg_nonpos.mpr hnn)]]
    simpa using hasDerivAt_const t (-|m + y|)
  · rw [show (fun s ↦ mfgValue m T s b y) =
        fun s ↦ -|m + y| + 2 * |m + y| / (|m + y| * (T - s) + 1) from
      funext fun s ↦ by rw [mfgValue_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hcond h)]]
    refine ((hasDerivAt_const_div_linear (abs_nonneg (m + y)) ht).const_add
      (-|m + y|)).congr_deriv ?_
    push Not at hcond
    have hsign_eq : boolSpin b = -Real.sign (m + y) := by
      rcases lt_trichotomy (m + y) 0 with hlt | heq | hgt
      · rw [Real.sign_of_neg hlt] at hcond ⊢; cases b <;> simp at hcond ⊢
      · exact False.elim (hcond.1 (by rw [heq, Real.sign_zero]))
      · rw [Real.sign_of_pos hgt] at hcond ⊢; cases b <;> simp at hcond ⊢
    have hprod : boolSpin b * mfgZ m T t y = -(2 * |m + y| / (|m + y| * (T - t) + 1)) := by
      rw [hsign_eq, mfgZ_apply,
        show -Real.sign (m + y) * (2 * (m + y) / (|m + y| * (T - t) + 1)) =
          -(2 * (Real.sign (m + y) * (m + y)) / (|m + y| * (T - t) + 1)) by ring,
        sign_mul_self_eq_abs]
    rw [hprod, negPart_apply, neg_neg, max_eq_left (div_nonneg (by positivity) hD_pos.le)]
    field_simp [hD_pos.ne']

/-- MFG Hamilton-Jacobi-Bellman PDE (``):
$\frac{\partial V}{\partial t}(t, x, y) + \min_{u \ge 0} [u \nabla V + \frac{1}{2} u^2] = 0$. -/
theorem hasDerivAt_mfgValue_hjb {m T t : ℝ} (ht : t ≤ T) (b : Bool) (y : ℝ) :
    HasDerivAt (fun s ↦ mfgValue m T s b y)
      (-(negPart (twoStateFlipGrad (fun b' ↦ mfgValue m T t b' y) b) *
          twoStateFlipGrad (fun b' ↦ mfgValue m T t b' y) b +
        (1 / 2 : ℝ) * (negPart (twoStateFlipGrad (fun b' ↦ mfgValue m T t b' y) b)) ^ 2)) t := by
  refine (hasDerivAt_mfgValue ht b y).congr_deriv ?_
  linarith [negPart_min_eq (twoStateFlipGrad (fun b' ↦ mfgValue m T t b' y) b)]

/-- Closed-form optimal MFG jump rate (line 304):
$u_*^m(t, x, y) = \frac{1}{2}|z(t, y)| - \frac{x}{2} z(t, y)$. -/
theorem mfgOptControl_eq_abs_sub (m T ε t : ℝ) (b ySign : Bool) :
    mfgOptControl m T ε t b ySign =
      (1 / 2 : ℝ) * |mfgZ m T t (localField ε ySign)| -
        (boolSpin b / 2) * mfgZ m T t (localField ε ySign) := by
  rw [mfgOptControl_apply, twoStateFlipGrad_mfgValue]
  set z := mfgZ m T t (localField ε ySign)
  cases b <;> rcases le_total z 0 with hz | hz
  · simp [boolSpin_false, negPart_apply, max_eq_right hz, abs_of_nonpos hz]; ring
  · simp [boolSpin_false, negPart_apply, max_eq_left hz, abs_of_nonneg hz]; ring
  · simp [boolSpin_true, negPart_apply, max_eq_left (neg_nonneg.mpr hz), abs_of_nonpos hz]; ring
  · simp [boolSpin_true, negPart_apply, max_eq_right (neg_nonpos.mpr hz), abs_of_nonneg hz]

/-- Every admissible MFG control is integrable on $[0, T]$. -/
theorem integrableOn_of_isAdmissibleMFGControl {T : ℝ} {u : MFGControl}
    (hu : IsAdmissibleMFGControl T u) (b ySign : Bool) :
    IntegrableOn (fun t ↦ u t b ySign) (Icc 0 T) volume := by
  have hu' := isAdmissibleMFGControl_iff.mp hu
  have h1 : IntegrableOn (fun t : ℝ ↦ (1 : ℝ) + (u t b ySign) ^ 2) (Icc 0 T) volume :=
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).add (hu'.2.2 b ySign)
  refine h1.mono' (hu'.2.1 b ySign) (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (u t b ySign), sq_abs (u t b ySign)]

/-- Admissibility of the closed-form optimal MFG feedback control `mfgOptControl m T ε`. -/
theorem isAdmissibleMFGControl_mfgOptControl (m T ε : ℝ) :
    IsAdmissibleMFGControl T (mfgOptControl m T ε) := by
  rw [isAdmissibleMFGControl_iff]
  have hcont : ∀ b ySign, ContinuousOn (fun t ↦ mfgOptControl m T ε t b ySign) (Icc 0 T) := by
    intro b ySign
    rw [show (fun t ↦ mfgOptControl m T ε t b ySign) = fun t ↦
      (1 / 2 : ℝ) * |mfgZ m T t (localField ε ySign)| -
        (boolSpin b / 2) * mfgZ m T t (localField ε ySign) from
      funext fun t ↦ mfgOptControl_eq_abs_sub m T ε t b ySign]
    exact (continuousOn_const.mul (continuousOn_mfgZ m T _).abs).sub
      (continuousOn_const.mul (continuousOn_mfgZ m T _))
  exact ⟨fun _ _ _ _ ↦ by rw [mfgOptControl_apply]; exact negPart_nonneg _,
    fun b ySign ↦ (hcont b ySign).aestronglyMeasurable measurableSet_Icc,
    fun b ySign ↦ ((hcont b ySign).pow 2).integrableOn_Icc⟩

private lemma isCaratheodoryLipschitzOn_mfgMean {T : ℝ} (hT : 0 ≤ T) {u : MFGControl}
    (hu : IsAdmissibleMFGControl T u) (ySign : Bool) :
    ODE.IsCaratheodoryLipschitzOn
      (fun t μ ↦ twoStateMasterDrift μ (u t true ySign) (u t false ySign)) 0 T
      (fun t ↦ |u t true ySign + u t false ySign|) := by
  have hu' := isAdmissibleMFGControl_iff.mp hu
  refine ⟨hT, ((integrableOn_of_isAdmissibleMFGControl hu true ySign).add
      (integrableOn_of_isAdmissibleMFGControl hu false ySign)).abs,
    Filter.Eventually.of_forall fun _ ↦ abs_nonneg _, fun μ ↦ ?_, ?_,
    Filter.Eventually.of_forall fun t μ₁ μ₂ ↦ ?_⟩
  · rw [show (fun t ↦ twoStateMasterDrift μ (u t true ySign) (u t false ySign)) =
      fun t ↦ -(1 + μ) * u t true ySign + (1 - μ) * u t false ySign from
      funext fun _ ↦ twoStateMasterDrift_def _ _ _]
    exact ((hu'.2.1 true ySign).const_mul _).add ((hu'.2.1 false ySign).const_mul _)
  · rw [show (fun t ↦ twoStateMasterDrift (0 : ℝ) (u t true ySign) (u t false ySign)) =
      fun t ↦ u t false ySign - u t true ySign by ext t; simp [twoStateMasterDrift_def]; ring]
    exact (integrableOn_of_isAdmissibleMFGControl hu false ySign).sub
      (integrableOn_of_isAdmissibleMFGControl hu true ySign)
  · rw [Real.norm_eq_abs, Real.norm_eq_abs,
      show twoStateMasterDrift μ₁ (u t true ySign) (u t false ySign) -
          twoStateMasterDrift μ₂ (u t true ySign) (u t false ySign) =
        -(u t true ySign + u t false ySign) * (μ₁ - μ₂) by
        simp only [twoStateMasterDrift_def]; ring, abs_mul, abs_neg]

/-- Existence and uniqueness on $[0, T]$ of the MFG forward Kolmogorov conditional mean
trajectory `IsMFGMeanTrajectory T m₀ u ySign` for every admissible control `u`. -/
theorem existsUnique_isMFGMeanTrajectory {T m₀ : ℝ} (hT : 0 ≤ T) {u : MFGControl}
    (hu : IsAdmissibleMFGControl T u) (ySign : Bool) :
    (∃ μ, IsMFGMeanTrajectory T m₀ u ySign μ) ∧
      ∀ μ₁ μ₂, IsMFGMeanTrajectory T m₀ u ySign μ₁ →
        IsMFGMeanTrajectory T m₀ u ySign μ₂ → ∀ t ∈ Icc 0 T, μ₁ t = μ₂ t := by
  have hf := isCaratheodoryLipschitzOn_mfgMean hT hu ySign
  refine ⟨⟨hf.forwardSol m₀, isMFGMeanTrajectory_iff.mpr
    ⟨hf.continuousOn_forwardSol m₀, hf.forwardSol_eq_add_intervalIntegral m₀⟩⟩,
    fun μ₁ μ₂ hμ₁ hμ₂ t ht ↦ ?_⟩
  have h₁ := isMFGMeanTrajectory_iff.mp hμ₁; have h₂ := isMFGMeanTrajectory_iff.mp hμ₂
  exact (hf.eqOn_forwardSol_of_eq_add_intervalIntegral h₁.1 h₁.2 ht).trans
    (hf.eqOn_forwardSol_of_eq_add_intervalIntegral h₂.1 h₂.2 ht).symm

/-- Invariance of $[-1, 1]$ along `mfgMeanTrajectory T m₀ u ySign` for $m_0 \in [-1, 1]$. -/
theorem mfgMeanTrajectory_mem_Icc {T m₀ : ℝ} (hT : 0 ≤ T) (hm₀ : m₀ ∈ Icc (-1 : ℝ) 1)
    {u : MFGControl} (hu : IsAdmissibleMFGControl T u) (ySign : Bool)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    mfgMeanTrajectory T m₀ u ySign t ∈ Icc (-1 : ℝ) 1 := by
  let μ := mfgMeanTrajectory T m₀ u ySign
  have hμ := isMFGMeanTrajectory_iff.mp (isMFGMeanTrajectory_mfgMeanTrajectory
    (existsUnique_isMFGMeanTrajectory (m₀ := m₀) hT hu ySign).1)
  have hint := (isCaratheodoryLipschitzOn_mfgMean hT hu ySign).integrableOn_comp hμ.1
  have hu' := isAdmissibleMFGControl_iff.mp hu
  have hμ0 : μ 0 = m₀ := by simpa [μ] using hμ.2 0 (left_mem_Icc.mpr hT)
  have hstep : ∀ r₀ r₁, 0 ≤ r₀ → r₀ ≤ r₁ → r₁ ≤ T →
      μ r₁ - μ r₀ = ∫ s in r₀..r₁, twoStateMasterDrift (μ s) (u s true ySign) (u s false ySign) :=
    fun r₀ r₁ hr₀ hr₀r₁ hr₁T ↦ by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_Icc hint (left_mem_Icc.mpr hT) ⟨hr₀, hr₀r₁.trans hr₁T⟩ hr₀)
        (intervalIntegrable_Icc hint ⟨hr₀, hr₀r₁.trans hr₁T⟩ ⟨hr₀.trans hr₀r₁, hr₁T⟩ hr₀r₁)
      dsimp only [μ]
      rw [hμ.2 r₁ ⟨hr₀.trans hr₀r₁, hr₁T⟩, hμ.2 r₀ ⟨hr₀, hr₀r₁.trans hr₁T⟩, ← hadj]; ring
  refine ⟨?_, ?_⟩
  · have := nonpos_of_sub_nonpos_on_nonneg (f := fun s ↦ -1 - μ s)
      (continuousOn_const.sub hμ.1) (by rw [hμ0]; linarith [hm₀.1])
      (fun r₀ r₁ hr₀ hr₀r₁ hr₁T hpos ↦ by
        rw [show (-1 - μ r₁) - (-1 - μ r₀) = -(μ r₁ - μ r₀) by ring, hstep r₀ r₁ hr₀ hr₀r₁ hr₁T,
          neg_nonpos]
        refine intervalIntegral.integral_nonneg hr₀r₁ fun s hs ↦ ?_
        have hsT : s ∈ Icc 0 T := ⟨hr₀.trans hs.1, hs.2.trans hr₁T⟩
        rw [twoStateMasterDrift_def]
        exact add_nonneg (mul_nonneg (by linarith [hpos s hs]) (hu'.1 s hsT true ySign))
          (mul_nonneg (by linarith [hpos s hs]) (hu'.1 s hsT false ySign))) t ht
    linarith
  · have := nonpos_of_sub_nonpos_on_nonneg (f := fun s ↦ μ s - 1)
      (hμ.1.sub continuousOn_const) (by rw [hμ0]; linarith [hm₀.2])
      (fun r₀ r₁ hr₀ hr₀r₁ hr₁T hpos ↦ by
        rw [show (μ r₁ - 1) - (μ r₀ - 1) = μ r₁ - μ r₀ by ring, hstep r₀ r₁ hr₀ hr₀r₁ hr₁T,
          ← neg_nonneg, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_nonneg hr₀r₁ fun s hs ↦ neg_nonneg.mpr ?_
        have hsT : s ∈ Icc 0 T := ⟨hr₀.trans hs.1, hs.2.trans hr₁T⟩
        rw [twoStateMasterDrift_def]
        exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith [hpos s hs])
          (hu'.1 s hsT true ySign)) (mul_nonpos_of_nonpos_of_nonneg (by linarith [hpos s hs])
          (hu'.1 s hsT false ySign))) t ht
    linarith

/-- Strict interior invariance of $(-1, 1)$ along `mfgMeanTrajectory T m₀ u ySign` for
$m_0 \in (-1, 1)$. -/
theorem mfgMeanTrajectory_mem_Ioo {T m₀ : ℝ} (hT : 0 ≤ T) (hm₀ : m₀ ∈ Ioo (-1 : ℝ) 1)
    {u : MFGControl} (hu : IsAdmissibleMFGControl T u) (ySign : Bool)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    mfgMeanTrajectory T m₀ u ySign t ∈ Ioo (-1 : ℝ) 1 := by
  let μ := mfgMeanTrajectory T m₀ u ySign
  have hμ := isMFGMeanTrajectory_iff.mp (isMFGMeanTrajectory_mfgMeanTrajectory
    (existsUnique_isMFGMeanTrajectory (m₀ := m₀) hT hu ySign).1)
  have hf := isCaratheodoryLipschitzOn_mfgMean hT hu ySign
  have hμ0 : μ 0 = m₀ := by simpa [μ] using hμ.2 0 (left_mem_Icc.mpr hT)
  have hμ_ac := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := μ) hT (hf.integrableOn_comp hμ.1)).mpr (fun s hs ↦ by rw [hμ0]; exact hμ.2 s hs)
  have hu' := isAdmissibleMFGControl_iff.mp hu
  let k : ℝ → ℝ := fun s ↦ u s true ySign + u s false ySign
  have hk_int : IntegrableOn k (Icc 0 T) volume :=
    (integrableOn_of_isAdmissibleMFGControl hu true ySign).add
      (integrableOn_of_isAdmissibleMFGControl hu false ySign)
  let A : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, k r
  have hA0 : A 0 = 0 := intervalIntegral.integral_same
  have hA_ac := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := A) hT hk_int).mpr (fun s _ ↦ by rw [hA0, zero_add])
  let E : ℝ → ℝ := fun s ↦ Real.exp (A s)
  have hE0 : E 0 = 1 := by simp [E, hA0]
  have hE_eq : ∀ r ∈ Icc 0 T, E r = 1 + ∫ s in (0 : ℝ)..r, k s * E s := fun r hr ↦ by
    have hAe : ∀ᵐ s, s ∈ uIoc (0 : ℝ) r → HasDerivAt A (k s) s := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hA_ac.2] with s hs hsu
      exact hs (Icc_subset_Icc_right hr.2 (Ioc_subset_Icc_self (uIoc_of_le hr.1 ▸ hsu)))
    have hftc :=
      (hA_ac.1.mono (by rw [uIcc_of_le hr.1, uIcc_of_le hT]; exact Icc_subset_Icc_right hr.2)
        ).integral_fderiv_apply_eq_sub hAe (Real.contDiff_exp.of_le le_top)
    have hcongr : ∫ s in (0 : ℝ)..r, fderiv ℝ Real.exp (A s) (k s) =
        ∫ s in (0 : ℝ)..r, k s * E s :=
      intervalIntegral.integral_congr fun s _ ↦ by
        rw [(Real.hasDerivAt_exp (A s)).hasFDerivAt.fderiv,
          ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    rw [hcongr, hA0, Real.exp_zero] at hftc
    dsimp [E]; linarith
  have hE_cont : ContinuousOn E (Icc 0 T) :=
    Real.continuous_exp.comp_continuousOn (uIcc_of_le hT ▸ hA_ac.1.continuousOn)
  have hkE_int : IntegrableOn (fun s ↦ k s * E s) (Icc 0 T) volume :=
    hk_int.mul_continuousOn hE_cont isCompact_Icc
  have hE_ac := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := E) hT hkE_int).mpr (fun r hr ↦ by rw [hE0]; exact hE_eq r hr)
  have hc1 : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ (1 : ℝ)) 0 T :=
    (LipschitzWith.const (1 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  let φ₁ : ℝ → ℝ := fun s ↦ (1 - μ s) * E s
  let φ₂ : ℝ → ℝ := fun s ↦ (1 + μ s) * E s
  have hφ₁_ac : AbsolutelyContinuousOnInterval φ₁ 0 T := (hc1.sub hμ_ac.1).mul hE_ac.1
  have hφ₂_ac : AbsolutelyContinuousOnInterval φ₂ 0 T := (hc1.add hμ_ac.1).mul hE_ac.1
  have hφ₁_ae : ∀ᵐ s, s ∈ uIoc (0 : ℝ) t → HasDerivAt φ₁ (2 * u s true ySign * E s) s := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hμ_ac.2,
      (ae_restrict_iff' measurableSet_Icc).mp hE_ac.2] with s hμs hEs hsu
    have hsI : s ∈ Icc 0 T :=
      Icc_subset_Icc_right ht.2 (Ioc_subset_Icc_self (uIoc_of_le ht.1 ▸ hsu))
    refine (((hasDerivAt_const s (1 : ℝ)).sub (hμs hsI)).mul (hEs hsI)).congr_deriv ?_
    simp only [twoStateMasterDrift_def, k, zero_sub, Pi.sub_apply]; ring
  have hφ₂_ae : ∀ᵐ s, s ∈ uIoc (0 : ℝ) t → HasDerivAt φ₂ (2 * u s false ySign * E s) s := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hμ_ac.2,
      (ae_restrict_iff' measurableSet_Icc).mp hE_ac.2] with s hμs hEs hsu
    have hsI : s ∈ Icc 0 T :=
      Icc_subset_Icc_right ht.2 (Ioc_subset_Icc_self (uIoc_of_le ht.1 ▸ hsu))
    refine (((hasDerivAt_const s (1 : ℝ)).add (hμs hsI)).mul (hEs hsI)).congr_deriv ?_
    simp only [twoStateMasterDrift_def, k, zero_add, Pi.add_apply]; ring
  have hsub₁ :=
    (hφ₁_ac.mono (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
      ).integral_eq_sub_of_ae_hasDerivAt hφ₁_ae
  have hsub₂ :=
    (hφ₂_ac.mono (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
      ).integral_eq_sub_of_ae_hasDerivAt hφ₂_ae
  have hnn₁ : 0 ≤ φ₁ t - φ₁ 0 := by
    rw [← hsub₁]
    refine intervalIntegral.integral_nonneg ht.1 fun s hs ↦ ?_
    exact mul_nonneg (mul_nonneg (by norm_num) (hu'.1 s ⟨hs.1, hs.2.trans ht.2⟩ true ySign))
      (Real.exp_pos _).le
  have hnn₂ : 0 ≤ φ₂ t - φ₂ 0 := by
    rw [← hsub₂]
    refine intervalIntegral.integral_nonneg ht.1 fun s hs ↦ ?_
    exact mul_nonneg (mul_nonneg (by norm_num) (hu'.1 s ⟨hs.1, hs.2.trans ht.2⟩ false ySign))
      (Real.exp_pos _).le
  have hφ₁0 : φ₁ 0 = 1 - m₀ := by dsimp [φ₁]; rw [hμ0, hE0, mul_one]
  have hφ₂0 : φ₂ 0 = 1 + m₀ := by dsimp [φ₂]; rw [hμ0, hE0, mul_one]
  have hEt_pos : 0 < E t := Real.exp_pos (A t)
  have hpos₁ : 0 < 1 - μ t :=
    (mul_pos_iff_of_pos_right hEt_pos).mp (by linarith [hm₀.2, hφ₁0, hnn₁] : 0 < (1 - μ t) * E t)
  have hpos₂ : 0 < 1 + μ t :=
    (mul_pos_iff_of_pos_right hEt_pos).mp (by linarith [hm₀.1, hφ₂0, hnn₂] : 0 < (1 + μ t) * E t)
  exact ⟨by linarith, by linarith⟩

private lemma mfg_hjb_branch_integral {T m₀ m : ℝ} (hT : 0 ≤ T) {u : MFGControl}
    (hu : IsAdmissibleMFGControl T u) (y : ℝ) (ySign : Bool) :
    ((∫ t in (0 : ℝ)..T,
        twoStateMean (mfgMeanTrajectory T m₀ u ySign t)
          (fun b ↦ (1 / 2 : ℝ) * (u t b ySign) ^ 2)) -
      mfgMeanTrajectory T m₀ u ySign T * (m + y)) -
      twoStateMean m₀ (fun b ↦ mfgValue m T 0 b y) =
      ∫ t in (0 : ℝ)..T,
        twoStateMean (mfgMeanTrajectory T m₀ u ySign t)
          (fun b ↦
            (1 / 2 : ℝ) *
              (u t b ySign - negPart (twoStateFlipGrad (fun b' ↦ mfgValue m T t b' y) b)) ^ 2 +
            u t b ySign * max (twoStateFlipGrad (fun b' ↦ mfgValue m T t b' y) b) 0) := by
  let μ := mfgMeanTrajectory T m₀ u ySign
  have hμ := isMFGMeanTrajectory_iff.mp (isMFGMeanTrajectory_mfgMeanTrajectory
    (existsUnique_isMFGMeanTrajectory (m₀ := m₀) hT hu ySign).1)
  have hf := isCaratheodoryLipschitzOn_mfgMean hT hu ySign
  have hμ0 : μ 0 = m₀ := by simpa [μ] using hμ.2 0 (left_mem_Icc.mpr hT)
  have hμ_ac := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := μ) hT (hf.integrableOn_comp hμ.1)).mpr (fun t ht ↦ by rw [hμ0]; exact hμ.2 t ht)
  have hfg_cont : ∀ b : Bool,
      ContinuousOn (fun t ↦ twoStateFlipGrad (fun b' ↦ mfgValue m T t b' y) b) (Icc 0 T) := by
    intro b
    rw [show (fun t ↦ twoStateFlipGrad (fun b' ↦ mfgValue m T t b' y) b) =
      fun t ↦ boolSpin b * mfgZ m T t y from funext fun t ↦ twoStateFlipGrad_mfgValue m T t b y]
    exact continuousOn_const.mul (continuousOn_mfgZ m T y)
  have hnp_cont : ∀ b : Bool, ContinuousOn (fun t ↦
      (1 / 2 : ℝ) * (negPart (twoStateFlipGrad (fun b' ↦ mfgValue m T t b' y) b)) ^ 2)
      (Icc 0 T) := fun b ↦ by
    simp only [negPart_apply]
    exact continuousOn_const.mul
      ((continuous_max.comp_continuousOn ((hfg_cont b).neg.prodMk continuousOn_const)).pow 2)
  have hV_ac : ∀ b : Bool, AbsolutelyContinuousOnInterval (fun t ↦ mfgValue m T t b y) 0 T ∧
      ∀ t ∈ Icc 0 T, HasDerivAt (fun s ↦ mfgValue m T s b y)
        ((1 / 2 : ℝ) * (negPart (twoStateFlipGrad (fun b' ↦ mfgValue m T t b' y) b)) ^ 2) t :=
    fun b ↦ ⟨((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT (hnp_cont b).integrableOn_Icc).mpr fun t ht ↦ by
        have := integral_eq_sub_Icc ht.1
          (fun s hs ↦ (hasDerivAt_mfgValue (hs.2.trans ht.2) b y).continuousAt.continuousWithinAt)
          (fun s hs ↦ (hasDerivAt_mfgValue (hs.2.trans ht.2) b y).hasDerivWithinAt)
          ((hnp_cont b).mono (Icc_subset_Icc_right ht.2))
        linarith).1, fun t ht ↦ hasDerivAt_mfgValue ht.2 b y⟩
  let φ : ℝ → ℝ := fun t ↦ twoStateMean (μ t) (fun b ↦ mfgValue m T t b y)
  have hφ_ac : AbsolutelyContinuousOnInterval φ 0 T := by
    rw [show φ = fun t ↦ ((1 / 2 : ℝ) * (1 + μ t)) * mfgValue m T t true y +
        ((1 / 2 : ℝ) * (1 - μ t)) * mfgValue m T t false y from funext fun t ↦ by dsimp [φ]; ring]
    have hc1 : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ (1 : ℝ)) 0 T :=
      (LipschitzWith.const (1 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
    have hch : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ (1 / 2 : ℝ)) 0 T :=
      (LipschitzWith.const (1 / 2 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
    exact ((hch.mul (hc1.add hμ_ac.1)).mul (hV_ac true).1).add
      ((hch.mul (hc1.sub hμ_ac.1)).mul (hV_ac false).1)
  have hφ_sub : φ T - φ 0 = ∫ t in (0 : ℝ)..T, twoStateMean (μ t)
      (fun b ↦ u t b ySign * twoStateFlipGrad (fun b' ↦ mfgValue m T t b' y) b +
        (1 / 2 : ℝ) * (negPart (twoStateFlipGrad (fun b' ↦ mfgValue m T t b' y) b)) ^ 2) := by
    rw [← hφ_ac.integral_deriv_eq_sub]; refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hμ_ac.2] with t hμt ht
    have htI : t ∈ Icc 0 T := Ioc_subset_Icc_self (uIoc_of_le hT ▸ ht)
    have h1 := (((hasDerivAt_const t (1 : ℝ)).add (hμt htI)).div_const 2).mul
      ((hV_ac true).2 t htI)
    have h2 := (((hasDerivAt_const t (1 : ℝ)).sub (hμt htI)).div_const 2).mul
      ((hV_ac false).2 t htI)
    have hd_φ : HasDerivAt φ (twoStateMean (μ t)
        (fun b ↦ u t b ySign * twoStateFlipGrad (fun b' ↦ mfgValue m T t b' y) b +
          (1 / 2 : ℝ) *
            (negPart (twoStateFlipGrad (fun b' ↦ mfgValue m T t b' y) b)) ^ 2)) t := by
      rw [show φ = fun s ↦ ((1 + μ s) / 2) * mfgValue m T s true y +
          ((1 - μ s) / 2) * mfgValue m T s false y from funext fun s ↦ twoStateMean_apply _ _]
      refine (h1.add h2).congr_deriv ?_
      simp only [twoStateMean_apply, twoStateMasterDrift_def, twoStateFlipGrad_apply,
        Bool.not_true, Bool.not_false, Pi.add_apply, Pi.sub_apply, zero_add, zero_sub]; ring
    exact hd_φ.deriv
  have hφ0 : φ 0 = twoStateMean m₀ (fun b ↦ mfgValue m T 0 b y) := by dsimp [φ]; rw [hμ0]
  have hφT : φ T = -μ T * (m + y) := by
    dsimp [φ]; simp only [mfgValue_terminal, boolSpin_true, boolSpin_false]; ring
  have hmean_int : ∀ (g : ℝ → Bool → ℝ), (∀ b, IntegrableOn (fun t ↦ g t b) (Icc 0 T) volume) →
      IntervalIntegrable (fun t ↦ twoStateMean (μ t) (g t)) volume 0 T := fun g hg ↦ by
    have hterm : ∀ b : Bool, IntegrableOn
        (fun t ↦ ((1 + boolSpin b * μ t) / 2) * g t b) (Icc 0 T) volume := fun b ↦
      ((hg b).mul_continuousOn ((continuousOn_const.add (continuousOn_const.mul hμ.1)).div_const 2)
        isCompact_Icc).congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Icc
    rw [show (fun t ↦ twoStateMean (μ t) (g t)) = fun t ↦
        ((1 + boolSpin true * μ t) / 2) * g t true + ((1 + boolSpin false * μ t) / 2) * g t false
      by ext t; simp only [twoStateMean_apply, boolSpin_true, boolSpin_false]; ring]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr ((hterm true).add (hterm false))
  have hint_l := hmean_int (fun t b ↦ (1 / 2 : ℝ) * (u t b ySign) ^ 2) fun b ↦
    ((isAdmissibleMFGControl_iff.mp hu).2.2 b ySign).const_mul (1 / 2 : ℝ)
  have hint_r := hmean_int
    (fun t b ↦ u t b ySign * twoStateFlipGrad (fun b' ↦ mfgValue m T t b' y) b +
      (1 / 2 : ℝ) * (negPart (twoStateFlipGrad (fun b' ↦ mfgValue m T t b' y) b)) ^ 2)
    fun b ↦ ((integrableOn_of_isAdmissibleMFGControl hu b ySign).mul_continuousOn
      (hfg_cont b) isCompact_Icc).add (hnp_cont b).integrableOn_Icc
  have hcomb : ((∫ t in (0 : ℝ)..T, twoStateMean (μ t) (fun b ↦ (1 / 2 : ℝ) * (u t b ySign) ^ 2)) -
        μ T * (m + y)) - twoStateMean m₀ (fun b ↦ mfgValue m T 0 b y) =
      ∫ t in (0 : ℝ)..T, (twoStateMean (μ t) (fun b ↦ (1 / 2 : ℝ) * (u t b ySign) ^ 2) +
        twoStateMean (μ t)
          (fun b ↦ u t b ySign * twoStateFlipGrad (fun b' ↦ mfgValue m T t b' y) b +
          (1 / 2 : ℝ) * (negPart (twoStateFlipGrad (fun b' ↦ mfgValue m T t b' y) b)) ^ 2)) := by
    rw [intervalIntegral.integral_add hint_l hint_r]; linarith
  rw [hcomb]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [twoStateMean_apply]
  have hqt := quadJumpCost_sub_opt (twoStateFlipGrad (fun b' ↦ mfgValue m T t b' y) true)
    (u t true ySign)
  have hqf := quadJumpCost_sub_opt (twoStateFlipGrad (fun b' ↦ mfgValue m T t b' y) false)
    (u t false ySign)
  linear_combination ((1 + μ t) / 2) * hqt + ((1 - μ t) / 2) * hqf

/-- Value-function evaluation for the optimal MFG control `mfgOptControl m T ε`:
$J(u_*^m) = \frac{1}{2}\sum_{y \in \{-\epsilon, \epsilon\}} \mathbb{E}_{m_0}[V(0, x, y)]$. -/
theorem mfgCost_mfgOptControl {T ε m₀ m : ℝ} (hT : 0 ≤ T) :
    mfgCost T ε m₀ m (mfgOptControl m T ε) =
      (1 / 2 : ℝ) * ∑ ySign : Bool,
        twoStateMean m₀ (fun b ↦ mfgValue m T 0 b (localField ε ySign)) := by
  have h1 := mfg_hjb_branch_integral (m₀ := m₀) (m := m) hT
    (isAdmissibleMFGControl_mfgOptControl m T ε) (localField ε true) true
  have h2 := mfg_hjb_branch_integral (m₀ := m₀) (m := m) hT
    (isAdmissibleMFGControl_mfgOptControl m T ε) (localField ε false) false
  have hzero : ∀ ySign : Bool, ∫ t in (0 : ℝ)..T,
      twoStateMean (mfgMeanTrajectory T m₀ (mfgOptControl m T ε) ySign t)
        (fun b ↦ (1 / 2 : ℝ) * (mfgOptControl m T ε t b ySign -
            negPart (twoStateFlipGrad
              (fun b' ↦ mfgValue m T t b' (localField ε ySign)) b)) ^ 2 +
          mfgOptControl m T ε t b ySign *
            max (twoStateFlipGrad
              (fun b' ↦ mfgValue m T t b' (localField ε ySign)) b) 0) = 0 := fun ySign ↦ by
    have heq : ∀ t, twoStateMean (mfgMeanTrajectory T m₀ (mfgOptControl m T ε) ySign t)
        (fun b ↦ (1 / 2 : ℝ) * (mfgOptControl m T ε t b ySign -
            negPart (twoStateFlipGrad
              (fun b' ↦ mfgValue m T t b' (localField ε ySign)) b)) ^ 2 +
          mfgOptControl m T ε t b ySign *
            max (twoStateFlipGrad
              (fun b' ↦ mfgValue m T t b' (localField ε ySign)) b) 0) = 0 := fun t ↦ by
      simp only [twoStateMean_apply, mfgOptControl_apply, sub_self, sq, mul_zero, zero_add]
      have hslack : ∀ g : ℝ, negPart g * max g 0 = 0 := fun g ↦ by
        simp only [negPart_apply]; rcases le_total g 0 with hg | hg
        · rw [max_eq_right hg, mul_zero]
        · rw [max_eq_right (neg_nonpos.mpr hg), zero_mul]
      rw [hslack, hslack]; ring
    simp_rw [heq]; exact intervalIntegral.integral_zero
  rw [mfgCost_def]; simp only [Fintype.sum_bool] at h1 h2 ⊢; linarith [hzero true, hzero false]

/-- Exact quadratic regret identity for the representative-agent MFG control problem
(``): $J(u) - J(u_*^m) \ge 0$ with explicit quadratic-plus-complementarity excess. -/
theorem mfgCost_sub_opt {T ε m₀ m : ℝ} (hT : 0 ≤ T) {u : MFGControl}
    (hu : IsAdmissibleMFGControl T u) :
    mfgCost T ε m₀ m u - mfgCost T ε m₀ m (mfgOptControl m T ε) =
      (1 / 2 : ℝ) * ∑ ySign : Bool,
        ∫ t in (0 : ℝ)..T,
          twoStateMean (mfgMeanTrajectory T m₀ u ySign t)
            (fun b ↦
              (1 / 2 : ℝ) * (u t b ySign - mfgOptControl m T ε t b ySign) ^ 2 +
              u t b ySign *
                max (twoStateFlipGrad
                  (fun b' ↦ mfgValue m T t b' (localField ε ySign)) b) 0) := by
  rw [mfgCost_mfgOptControl hT, mfgCost_def, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun ySign _ ↦ ?_
  simpa [mfgOptControl_apply] using
    mfg_hjb_branch_integral (m₀ := m₀) (m := m) hT hu (localField ε ySign) ySign

/-- Dynamic-programming optimality of `mfgOptControl m T ε` among all admissible controls when
$T \ge 0$ and $m_0 \in [-1, 1]$. -/
theorem mfgCost_mfgOptControl_le {T ε m₀ m : ℝ} (hT : 0 ≤ T) (hm₀ : m₀ ∈ Icc (-1 : ℝ) 1)
    {u : MFGControl} (hu : IsAdmissibleMFGControl T u) :
    mfgCost T ε m₀ m (mfgOptControl m T ε) ≤ mfgCost T ε m₀ m u := by
  rw [← sub_nonneg, mfgCost_sub_opt hT hu]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun ySign _ ↦
    intervalIntegral.integral_nonneg hT fun t ht ↦
      twoStateMean_nonneg (mfgMeanTrajectory_mem_Icc hT hm₀ hu ySign ht) fun b ↦ ?_)
  have h1 : 0 ≤ (1 / 2 : ℝ) * (u t b ySign - mfgOptControl m T ε t b ySign) ^ 2 := by positivity
  have h2 := mul_nonneg ((isAdmissibleMFGControl_iff.mp hu).1 t ht b ySign)
    (le_max_right (twoStateFlipGrad (fun b' ↦ mfgValue m T t b' (localField ε ySign)) b) 0)
  linarith

/-- Almost-everywhere uniqueness of the optimal MFG control `mfgOptControl m T ε` on the
positive state-occupancy locus $1 + x \mu_y(t) > 0$ for $m_0 \in [-1, 1]$. -/
theorem mfgOptControl_eq_ae_of_pos_weight {T ε m₀ m : ℝ} (hT : 0 ≤ T)
    (hm₀ : m₀ ∈ Icc (-1 : ℝ) 1) {u : MFGControl} (hu : IsAdmissibleMFGControl T u)
    (hle : mfgCost T ε m₀ m u ≤ mfgCost T ε m₀ m (mfgOptControl m T ε))
    (b ySign : Bool) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      0 < 1 + boolSpin b * mfgMeanTrajectory T m₀ u ySign t →
        u t b ySign = mfgOptControl m T ε t b ySign := by
  have heq_zero : mfgCost T ε m₀ m u - mfgCost T ε m₀ m (mfgOptControl m T ε) = 0 :=
    le_antisymm (sub_nonpos.mpr hle) (sub_nonneg.mpr (mfgCost_mfgOptControl_le hT hm₀ hu))
  rw [mfgCost_sub_opt hT hu] at heq_zero
  let term : Bool → ℝ → ℝ := fun yS t ↦
    twoStateMean (mfgMeanTrajectory T m₀ u yS t)
      (fun b' ↦
        (1 / 2 : ℝ) * (u t b' yS - mfgOptControl m T ε t b' yS) ^ 2 +
        u t b' yS *
          max (twoStateFlipGrad (fun b'' ↦ mfgValue m T t b'' (localField ε yS)) b') 0)
  have hsum_zero : ∑ yS : Bool, ∫ t in (0 : ℝ)..T, term yS t = 0 := by
    change (1 / 2 : ℝ) * ∑ yS : Bool, ∫ t in (0 : ℝ)..T, term yS t = 0 at heq_zero
    linarith
  have hu' := isAdmissibleMFGControl_iff.mp hu
  have huOpt' := isAdmissibleMFGControl_iff.mp (isAdmissibleMFGControl_mfgOptControl m T ε)
  have hbranch_nn : ∀ yS : Bool, ∀ t ∈ Icc 0 T, 0 ≤ term yS t := fun yS t ht ↦
    twoStateMean_nonneg (mfgMeanTrajectory_mem_Icc hT hm₀ hu yS ht) fun b' ↦ by
      have h1 : 0 ≤ (1 / 2 : ℝ) * (u t b' yS - mfgOptControl m T ε t b' yS) ^ 2 := by positivity
      have h2 := mul_nonneg (hu'.1 t ht b' yS)
        (le_max_right (twoStateFlipGrad (fun b'' ↦ mfgValue m T t b'' (localField ε yS)) b') 0)
      linarith
  have hterm_zero : ∫ t in (0 : ℝ)..T, term ySign t = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun yS _ ↦
      intervalIntegral.integral_nonneg hT (hbranch_nn yS)).mp
        hsum_zero ySign (Finset.mem_univ ySign)
  rw [intervalIntegral.integral_of_le hT,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc] at hterm_zero
  let μ := mfgMeanTrajectory T m₀ u ySign
  have hμ := isMFGMeanTrajectory_iff.mp (isMFGMeanTrajectory_mfgMeanTrajectory
    (existsUnique_isMFGMeanTrajectory (m₀ := m₀) hT hu ySign).1)
  have hfg_cont : ∀ b' : Bool, ContinuousOn
      (fun t ↦ twoStateFlipGrad (fun b'' ↦ mfgValue m T t b'' (localField ε ySign)) b')
      (Icc 0 T) := fun b' ↦ by
    rw [show (fun t ↦ twoStateFlipGrad (fun b'' ↦ mfgValue m T t b'' (localField ε ySign)) b') =
        fun t ↦ boolSpin b' * mfgZ m T t (localField ε ySign) from
      funext fun t ↦ twoStateFlipGrad_mfgValue m T t b' (localField ε ySign)]
    exact continuousOn_const.mul (continuousOn_mfgZ m T (localField ε ySign))
  have hopt_cont : ∀ b' : Bool,
      ContinuousOn (fun t ↦ mfgOptControl m T ε t b' ySign) (Icc 0 T) := fun b' ↦ by
    rw [show (fun t ↦ mfgOptControl m T ε t b' ySign) = fun t ↦
        (1 / 2 : ℝ) * |mfgZ m T t (localField ε ySign)| -
          (boolSpin b' / 2) * mfgZ m T t (localField ε ySign) from
      funext fun t ↦ mfgOptControl_eq_abs_sub m T ε t b' ySign]
    exact (continuousOn_const.mul (continuousOn_mfgZ m T _).abs).sub
      (continuousOn_const.mul (continuousOn_mfgZ m T _))
  have hbranch_int : IntegrableOn (term ySign) (Icc 0 T) volume := by
    have hpiece : ∀ b' : Bool, IntegrableOn (fun t ↦ ((1 + boolSpin b' * μ t) / 2) *
        ((1 / 2 : ℝ) * (u t b' ySign - mfgOptControl m T ε t b' ySign) ^ 2 +
          u t b' ySign * max (twoStateFlipGrad
            (fun b'' ↦ mfgValue m T t b'' (localField ε ySign)) b') 0))
        (Icc 0 T) volume := fun b' ↦ by
      have hq_int : IntegrableOn
          (fun t ↦ (1 / 2 : ℝ) * (u t b' ySign - mfgOptControl m T ε t b' ySign) ^ 2)
          (Icc 0 T) volume := by
        rw [show (fun t ↦ (1 / 2 : ℝ) * (u t b' ySign - mfgOptControl m T ε t b' ySign) ^ 2) =
            fun t ↦ (1 / 2 : ℝ) * ((u t b' ySign) ^ 2 -
              2 * (u t b' ySign * mfgOptControl m T ε t b' ySign) +
              (mfgOptControl m T ε t b' ySign) ^ 2) by ext t; ring]
        exact (((hu'.2.2 b' ySign).sub
          (((integrableOn_of_isAdmissibleMFGControl hu b' ySign).mul_continuousOn
            (hopt_cont b') isCompact_Icc).const_mul 2)).add
          (huOpt'.2.2 b' ySign)).const_mul (1 / 2 : ℝ)
      have hs_int : IntegrableOn (fun t ↦ u t b' ySign * max
          (twoStateFlipGrad (fun b'' ↦ mfgValue m T t b'' (localField ε ySign)) b') 0)
          (Icc 0 T) volume :=
        (integrableOn_of_isAdmissibleMFGControl hu b' ySign).mul_continuousOn
          (continuous_max.comp_continuousOn ((hfg_cont b').prodMk continuousOn_const))
          isCompact_Icc
      have hw_cont : ContinuousOn (fun t ↦ (1 + boolSpin b' * μ t) / 2) (Icc 0 T) :=
        (continuousOn_const.add (continuousOn_const.mul hμ.1)).div_const 2
      exact ((hq_int.add hs_int).mul_continuousOn hw_cont isCompact_Icc).congr_fun
        (fun _ _ ↦ mul_comm _ _) measurableSet_Icc
    rw [show term ySign = fun t ↦
        ((1 + boolSpin true * μ t) / 2) *
          ((1 / 2 : ℝ) * (u t true ySign - mfgOptControl m T ε t true ySign) ^ 2 +
            u t true ySign * max (twoStateFlipGrad
              (fun b'' ↦ mfgValue m T t b'' (localField ε ySign)) true) 0) +
        ((1 + boolSpin false * μ t) / 2) *
          ((1 / 2 : ℝ) * (u t false ySign - mfgOptControl m T ε t false ySign) ^ 2 +
            u t false ySign * max (twoStateFlipGrad
              (fun b'' ↦ mfgValue m T t b'' (localField ε ySign)) false) 0)
      by ext t; simp only [term, μ, twoStateMean_apply, boolSpin_true, boolSpin_false]; ring]
    exact (hpiece true).add (hpiece false)
  have hbranch_ae_nn : 0 ≤ᵐ[volume.restrict (Icc 0 T)] term ySign :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall (hbranch_nn ySign))
  have hae_zero : term ySign =ᵐ[volume.restrict (Icc 0 T)] 0 :=
    (MeasureTheory.setIntegral_eq_zero_iff_of_nonneg_ae hbranch_ae_nn hbranch_int).mp hterm_zero
  filter_upwards [hae_zero, ae_restrict_mem measurableSet_Icc] with t ht_zero htI hpos
  have hμt := mfgMeanTrajectory_mem_Icc hT hm₀ hu ySign htI
  have hnonneg : ∀ b' : Bool, 0 ≤ ((1 + boolSpin b' * μ t) / 2) *
      ((1 / 2 : ℝ) * (u t b' ySign - mfgOptControl m T ε t b' ySign) ^ 2 +
        u t b' ySign *
          max (twoStateFlipGrad (fun b'' ↦ mfgValue m T t b'' (localField ε ySign)) b') 0) :=
    fun b' ↦ by
      have hw : 0 ≤ (1 + boolSpin b' * μ t) / 2 := by
        cases b' <;> simp only [boolSpin_false, boolSpin_true] <;> linarith [hμt.1, hμt.2]
      have h1 : 0 ≤ (1 / 2 : ℝ) * (u t b' ySign - mfgOptControl m T ε t b' ySign) ^ 2 := by
        positivity
      have h2 := mul_nonneg (hu'.1 t htI b' ySign)
        (le_max_right (twoStateFlipGrad (fun b'' ↦ mfgValue m T t b'' (localField ε ySign)) b') 0)
      exact mul_nonneg hw (add_nonneg h1 h2)
  have hmean_eq : term ySign t =
      ((1 + boolSpin true * μ t) / 2) *
        ((1 / 2 : ℝ) * (u t true ySign - mfgOptControl m T ε t true ySign) ^ 2 +
          u t true ySign *
            max (twoStateFlipGrad (fun b'' ↦ mfgValue m T t b'' (localField ε ySign)) true) 0) +
      ((1 + boolSpin false * μ t) / 2) *
        ((1 / 2 : ℝ) * (u t false ySign - mfgOptControl m T ε t false ySign) ^ 2 +
          u t false ySign * max (twoStateFlipGrad
            (fun b'' ↦ mfgValue m T t b'' (localField ε ySign)) false) 0) := by
    simp only [term, μ, twoStateMean_apply, boolSpin_true, boolSpin_false]; ring
  dsimp only [Pi.zero_apply] at ht_zero
  rw [hmean_eq] at ht_zero
  have hb_prod : ((1 + boolSpin b * μ t) / 2) *
      ((1 / 2 : ℝ) * (u t b ySign - mfgOptControl m T ε t b ySign) ^ 2 +
        u t b ySign *
          max (twoStateFlipGrad (fun b'' ↦ mfgValue m T t b'' (localField ε ySign)) b) 0) = 0 := by
    cases b
    · linarith [hnonneg true, hnonneg false]
    · linarith [hnonneg true, hnonneg false]
  rcases mul_eq_zero.mp hb_prod with hw0 | hsum0
  · change 0 < 1 + boolSpin b * μ t at hpos
    linarith
  · have h1 : 0 ≤ (1 / 2 : ℝ) * (u t b ySign - mfgOptControl m T ε t b ySign) ^ 2 := by positivity
    have h2 := mul_nonneg (hu'.1 t htI b ySign)
      (le_max_right (twoStateFlipGrad (fun b'' ↦ mfgValue m T t b'' (localField ε ySign)) b) 0)
    have hsq : (u t b ySign - mfgOptControl m T ε t b ySign) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Almost-everywhere uniqueness on $[0, T]$ of the optimal MFG control `mfgOptControl m T ε` when
$m_0 \in (-1, 1)$ (`Polarization_coherence_arxive.tex`, Section 2.2). -/
theorem mfgOptControl_unique_ae {T ε m₀ m : ℝ} (hT : 0 ≤ T)
    (hm₀ : m₀ ∈ Ioo (-1 : ℝ) 1) {u : MFGControl} (hu : IsAdmissibleMFGControl T u)
    (hle : mfgCost T ε m₀ m u ≤ mfgCost T ε m₀ m (mfgOptControl m T ε))
    (b ySign : Bool) :
    (fun t ↦ u t b ySign) =ᵐ[volume.restrict (Icc 0 T)]
      (fun t ↦ mfgOptControl m T ε t b ySign) := by
  filter_upwards [mfgOptControl_eq_ae_of_pos_weight hT (Ioo_subset_Icc_self hm₀) hu hle b ySign,
    ae_restrict_mem measurableSet_Icc] with t ht htI
  have hμ := mfgMeanTrajectory_mem_Ioo hT hm₀ hu ySign htI
  refine ht ?_
  cases b
  · simp only [boolSpin_false]; linarith [hμ.2]
  · simp only [boolSpin_true]; linarith [hμ.1]

/-- Initial condition $m(0, y) = m_0$ for `mfgCondMean` (``) when $T \ge 0$. -/
theorem mfgCondMean_zero {m T m₀ y : ℝ} (hT : 0 ≤ T) : mfgCondMean m T m₀ 0 y = m₀ := by
  rw [mfgCondMean_apply]
  have hD : |m + y| * T + 1 ≠ 0 := by nlinarith [abs_nonneg (m + y)]
  simp [div_self hD]

/-- Kolmogorov forward ODE for `mfgCondMean` (line 309):
$\frac{d}{dt} m(t, y) = -m(t, y) |z(t, y)| + z(t, y)$ for $0 \le T$ and $t \le T$. -/
theorem hasDerivAt_mfgCondMean {m T m₀ t y : ℝ} (hT : 0 ≤ T) (ht : t ≤ T) :
    HasDerivAt (fun s ↦ mfgCondMean m T m₀ s y)
      (-mfgCondMean m T m₀ t y * |mfgZ m T t y| + mfgZ m T t y) t := by
  have hD_pos : 0 < |m + y| * T + 1 := by nlinarith [abs_nonneg (m + y)]
  have hu_pos : 0 < |m + y| * (T - t) + 1 := by nlinarith [abs_nonneg (m + y), sub_nonneg.mpr ht]
  have hd_u : HasDerivAt (fun s ↦ (|m + y| * (T - s) + 1) / (|m + y| * T + 1))
      (-|m + y| / (|m + y| * T + 1)) t := by
    have h1 : HasDerivAt (fun s ↦ T - s) (-1) t := by simpa using (hasDerivAt_id t).const_sub T
    simpa [mul_neg_one] using ((h1.const_mul |m + y|).add_const 1).div_const (|m + y| * T + 1)
  have hd_q : HasDerivAt (fun s ↦ ((|m + y| * (T - s) + 1) / (|m + y| * T + 1)) ^ 2)
      (2 * ((|m + y| * (T - t) + 1) / (|m + y| * T + 1)) * (-|m + y| / (|m + y| * T + 1))) t :=
    ((hd_u.mul hd_u).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ sq _)).congr_deriv (by ring)
  rw [show (fun s ↦ mfgCondMean m T m₀ s y) = fun s ↦
      Real.sign (m + y) * (1 - ((|m + y| * (T - s) + 1) / (|m + y| * T + 1)) ^ 2) +
        m₀ * ((|m + y| * (T - s) + 1) / (|m + y| * T + 1)) ^ 2 from
    funext fun s ↦ mfgCondMean_apply m T m₀ s y]
  refine ((((hasDerivAt_const t (1 : ℝ)).sub hd_q).const_mul (Real.sign (m + y))).add
    (hd_q.const_mul m₀)).congr_deriv ?_
  have hsign_mul : Real.sign (m + y) * |m + y| = m + y := by
    rcases lt_trichotomy (m + y) 0 with h | h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]; ring
    · simp [h]
    · rw [Real.sign_of_pos h, abs_of_pos h]; ring
  simp only [mfgCondMean_apply, mfgZ_apply, abs_div, abs_mul, Nat.abs_ofNat, abs_of_pos hu_pos]
  rw [show 2 * (m + y) = Real.sign (m + y) * (2 * |m + y|) by linarith]
  field_simp [hD_pos.ne', hu_pos.ne']; ring

/-- Identification of the unique forward Kolmogorov trajectory under `mfgOptControl m T ε` with
the closed-form conditional mean `mfgCondMean m T m₀ t (localField ε ySign)` (``). -/
theorem mfgMeanTrajectory_mfgOptControl_eq_mfgCondMean {m T ε m₀ : ℝ} (hT : 0 ≤ T)
    (ySign : Bool) {t : ℝ} (ht : t ∈ Icc 0 T) :
    mfgMeanTrajectory T m₀ (mfgOptControl m T ε) ySign t =
      mfgCondMean m T m₀ t (localField ε ySign) := by
  have huOpt := isAdmissibleMFGControl_mfgOptControl m T ε
  have htraj := isMFGMeanTrajectory_mfgMeanTrajectory
    (existsUnique_isMFGMeanTrajectory (m₀ := m₀) hT huOpt ySign).1
  have hcond_sol : IsMFGMeanTrajectory T m₀ (mfgOptControl m T ε) ySign
      (fun s ↦ mfgCondMean m T m₀ s (localField ε ySign)) := by
    rw [isMFGMeanTrajectory_iff]
    have hd : ∀ s ∈ Icc 0 T,
        HasDerivAt (fun r ↦ mfgCondMean m T m₀ r (localField ε ySign))
          (twoStateMasterDrift (mfgCondMean m T m₀ s (localField ε ySign))
            (mfgOptControl m T ε s true ySign) (mfgOptControl m T ε s false ySign)) s := fun s hs ↦
      (hasDerivAt_mfgCondMean hT hs.2).congr_deriv (by
        simp only [twoStateMasterDrift_def, mfgOptControl_eq_abs_sub, boolSpin_true,
          boolSpin_false]; ring)
    have hcont : ContinuousOn (fun s ↦ mfgCondMean m T m₀ s (localField ε ySign)) (Icc 0 T) :=
      fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt
    have hrhs_cont : ContinuousOn
        (fun s ↦ twoStateMasterDrift (mfgCondMean m T m₀ s (localField ε ySign))
          (mfgOptControl m T ε s true ySign) (mfgOptControl m T ε s false ySign)) (Icc 0 T) := by
      rw [show (fun s ↦ twoStateMasterDrift (mfgCondMean m T m₀ s (localField ε ySign))
            (mfgOptControl m T ε s true ySign) (mfgOptControl m T ε s false ySign)) =
          fun s ↦ -mfgCondMean m T m₀ s (localField ε ySign) *
              |mfgZ m T s (localField ε ySign)| + mfgZ m T s (localField ε ySign) by
        ext s; simp only [twoStateMasterDrift_def, mfgOptControl_eq_abs_sub, boolSpin_true,
          boolSpin_false]; ring]
      exact (hcont.neg.mul (continuousOn_mfgZ m T _).abs).add (continuousOn_mfgZ m T _)
    refine ⟨hcont, fun r hr ↦ ?_⟩
    have hsub := integral_eq_sub_Icc hr.1 (hcont.mono (Icc_subset_Icc_right hr.2))
      (fun s hs ↦ (hd s (Icc_subset_Icc_right hr.2 hs)).hasDerivWithinAt)
      (hrhs_cont.mono (Icc_subset_Icc_right hr.2))
    rw [mfgCondMean_zero hT] at hsub; linarith
  exact (existsUnique_isMFGMeanTrajectory hT huOpt ySign).2 _ _ htraj hcond_sol t ht

/-- Terminal expected state $\mathbb{E}[x_*^m(T)] = \frac{1}{2}(m(T, \epsilon) + m(T, -\epsilon))$
equals `consistencyLHS m ε T m₀` (``). -/
theorem mfgMeanTrajectory_mfgOptControl_terminal_avg {m T ε m₀ : ℝ} (hT : 0 ≤ T) :
    ((1 / 2 : ℝ) * ∑ ySign : Bool, mfgMeanTrajectory T m₀ (mfgOptControl m T ε) ySign T) =
      consistencyLHS m ε T m₀ := by
  simp only [Fintype.sum_bool, consistencyLHS_def, mfgMean_apply]
  rw [mfgMeanTrajectory_mfgOptControl_eq_mfgCondMean hT true (right_mem_Icc.mpr hT),
    mfgMeanTrajectory_mfgOptControl_eq_mfgCondMean hT false (right_mem_Icc.mpr hT)]
  simp [localField_apply, ← sub_eq_add_neg]

/-- Range invariance: `consistencyLHS m ε T m₀ ∈ [-1, 1]` whenever $T \ge 0$ and
$m_0 \in [-1, 1]$. -/
theorem consistencyLHS_mem_Icc {m ε T m₀ : ℝ} (hT : 0 ≤ T) (hm₀ : m₀ ∈ Icc (-1 : ℝ) 1) :
    consistencyLHS m ε T m₀ ∈ Icc (-1 : ℝ) 1 := by
  rw [← mfgMeanTrajectory_mfgOptControl_terminal_avg (m := m) (ε := ε) (m₀ := m₀) hT]
  have huOpt := isAdmissibleMFGControl_mfgOptControl m T ε
  have h1 := mfgMeanTrajectory_mem_Icc (m₀ := m₀) hT hm₀ huOpt true (right_mem_Icc.mpr hT)
  have h2 := mfgMeanTrajectory_mem_Icc (m₀ := m₀) hT hm₀ huOpt false (right_mem_Icc.mpr hT)
  simp only [Fintype.sum_bool, mem_Icc] at h1 h2 ⊢
  exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

/-- MFG fixed-point consistency equivalence (``): for $T \ge 0$ and
$m_0 \in [-1, 1]$, $\mathbb{E}[x_*^m(T)] = m$ holds if and only if `IsMFGEquilibrium ε T m₀ m`. -/
theorem mfgConsistency_iff_isMFGEquilibrium {ε T m₀ m : ℝ} (hT : 0 ≤ T)
    (hm₀ : m₀ ∈ Icc (-1 : ℝ) 1) :
    ((1 / 2 : ℝ) * ∑ ySign : Bool, mfgMeanTrajectory T m₀ (mfgOptControl m T ε) ySign T = m) ↔
      IsMFGEquilibrium ε T m₀ m := by
  rw [mfgMeanTrajectory_mfgOptControl_terminal_avg hT, isMFGEquilibrium_iff, consistencyGap_apply]
  exact ⟨fun heq ↦ ⟨heq ▸ consistencyLHS_mem_Icc hT hm₀, sub_eq_zero.mpr heq⟩,
    fun ⟨_, hgap⟩ ↦ sub_eq_zero.mp hgap⟩

/-- Source discrepancies comparison for equation ``: `mfgCondMeanPrinted` agrees with the
continuous forward Kolmogorov solution `mfgCondMean` if and only if $m + y \ne 0$ or $m_0 = 0$. -/
theorem mfgCondMeanPrinted_eq_mfgCondMean_iff {m T m₀ t y : ℝ} (hT : 0 ≤ T) (ht : t ≤ T) :
    mfgCondMeanPrinted m T m₀ t y = mfgCondMean m T m₀ t y ↔ m + y ≠ 0 ∨ m₀ = 0 := by
  rw [mfgCondMeanPrinted_def, mfgCondMean_apply, ← sub_eq_zero,
    show Real.sign (m + y) *
          (1 - (1 - Real.sign (m + y) * m₀) *
            ((|m + y| * (T - t) + 1) / (|m + y| * T + 1)) ^ 2) -
        (Real.sign (m + y) * (1 - ((|m + y| * (T - t) + 1) / (|m + y| * T + 1)) ^ 2) +
          m₀ * ((|m + y| * (T - t) + 1) / (|m + y| * T + 1)) ^ 2) =
      (Real.sign (m + y) ^ 2 - 1) * m₀ *
        ((|m + y| * (T - t) + 1) / (|m + y| * T + 1)) ^ 2 by ring, mul_eq_zero, mul_eq_zero]
  have h1 : 0 < |m + y| * (T - t) + 1 := by nlinarith [abs_nonneg (m + y), sub_nonneg.mpr ht]
  have h2 : 0 < |m + y| * T + 1 := by nlinarith [abs_nonneg (m + y)]
  have hq_ne : ((|m + y| * (T - t) + 1) / (|m + y| * T + 1)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (div_ne_zero h1.ne' h2.ne')
  have hsign_iff : Real.sign (m + y) ^ 2 - 1 = 0 ↔ m + y ≠ 0 := by
    rcases lt_trichotomy (m + y) 0 with h | h | h
    · rw [Real.sign_of_neg h]; norm_num; exact h.ne
    · rw [h, Real.sign_zero]; norm_num
    · rw [Real.sign_of_pos h]; norm_num; exact h.ne'
  simp [hq_ne, hsign_iff]

end Papers.arxiv_2107_06667
