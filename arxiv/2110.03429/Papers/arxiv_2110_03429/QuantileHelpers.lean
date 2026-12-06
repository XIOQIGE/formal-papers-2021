module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Formica, E. Ostrovsky, L. Sirota,
   "Non-asymptotic tails estimations for sums of random vectors having moderate decreasing
   tails", arXiv:2110.03429, https://arxiv.org/abs/2110.03429. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_03429.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Slowly Varying Weight and Symmetric-Quantile Realization Helpers

Defines the logarithmic slowly varying weight $V(y) = (\ln(y + e))^{-1}$, the Lebesgue
probability measure on $(0, 1)$, and the symmetric upper-quantile realization of a prescribed
continuous strictly decreasing tail profile on $[e, \infty)$.

## Main declarations

- `Papers.arxiv_2110_03429.ceWeight`: slowly varying weight $V(y) = (\ln(y + e))^{-1}$.
- `Papers.arxiv_2110_03429.ceUnitProb`: Lebesgue measure restricted to $(0, 1)$.
- `Papers.arxiv_2110_03429.isSlowlyVarying_ceWeight`: slow variation of `ceWeight` at $+\infty$.
- `Papers.arxiv_2110_03429.upperQuantile`, `Papers.arxiv_2110_03429.symmQuantileRV`:
  right-tail quantile function and symmetric random variable realization on $((0, 1), \mathrm{d}x)$.
- `Papers.arxiv_2110_03429.tailProb_symmQuantileRV`: exact tail identity
  $T[\xi](u) = F(u)$ for $u \ge e$.
- `Papers.arxiv_2110_03429.memLp_symmQuantileRV_of_le_rpow`,
  `Papers.arxiv_2110_03429.isWeaklyCentered_symmQuantileRV_of_le_rpow`: $L^p$ integrability and
  weak centering for power-bounded symmetric quantile realizations.

## Source correspondence

- `main.tex` (`arXiv:2110.03429v1`): auxiliary constructions used to
  realize tail profiles in Definition 1.1 (Eq. (3)), Proposition 2.1(B)–(C), Theorem 2.1,
  and Theorem 3.1.
-/

public section

namespace Papers.arxiv_2110_03429

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Asymptotics

section WeightAndQuantileHelpers

/-- Logarithmic slowly varying weight $V(y) = (\ln(y + e))^{-1}$ vanishing at infinity. -/
@[expose] noncomputable def ceWeight (y : ℝ) : ℝ :=
  (Real.log (y + Real.exp 1))⁻¹

/-- Unapplied definitional equation for `ceWeight`. -/
theorem ceWeight_def : ceWeight = fun y : ℝ ↦ (Real.log (y + Real.exp 1))⁻¹ := rfl

/-- Pointwise evaluation of `ceWeight`. -/
@[simp]
theorem ceWeight_apply (y : ℝ) : ceWeight y = (Real.log (y + Real.exp 1))⁻¹ := rfl

/-- Lebesgue probability measure restricted to $(0, 1)$. -/
@[expose] noncomputable def ceUnitProb : Measure ℝ :=
  volume.restrict (Set.Ioo (0 : ℝ) 1)

/-- Definitional equation for `ceUnitProb`. -/
theorem ceUnitProb_def : ceUnitProb = volume.restrict (Set.Ioo (0 : ℝ) 1) := rfl

/-- `ceUnitProb` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_ceUnitProb : IsProbabilityMeasure ceUnitProb := by
  refine ⟨?_⟩
  rw [ceUnitProb, Measure.restrict_apply_univ, Real.volume_Ioo]
  simp

/-- Positivity of `ceWeight` on $(0, \infty)$. -/
theorem ceWeight_pos {y : ℝ} (hy : 0 < y) : 0 < ceWeight y := by
  rw [ceWeight, inv_pos]
  refine Real.log_pos ?_
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  linarith

/-- Continuity of `ceWeight` on $(0, \infty)$. -/
theorem ceWeight_continuousOn : ContinuousOn ceWeight (Set.Ioi 0) := by
  refine ContinuousOn.inv₀
    (Real.continuousOn_log.comp (continuousOn_id.add continuousOn_const) fun y hy ↦ ?_)
    fun y hy ↦ ?_
  · have hy0 : 0 < y := hy
    intro h
    simp only [Set.mem_singleton_iff] at h
    linarith [Real.exp_pos 1]
  · have hy0 : 0 < y := hy
    have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    exact (Real.log_pos (by linarith)).ne'

/-- `ceWeight y` tends to $0$ as $y \to +\infty$. -/
theorem tendsto_ceWeight_atTop : Tendsto ceWeight atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ ↦ y + Real.exp 1) atTop atTop :=
    tendsto_id.atTop_add tendsto_const_nhds
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp h1)

/-- `ceWeight` is slowly varying at $+\infty$. -/
theorem isSlowlyVarying_ceWeight : Asymptotics.IsSlowlyVarying ceWeight := by
  have heq : ceWeight ~[atTop] fun y : ℝ ↦ (Real.log y)⁻¹ := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one
      ((eventually_gt_atTop (1 : ℝ)).mono fun y hy ↦ inv_ne_zero (Real.log_pos hy).ne')]
    have hlog : Tendsto (fun y : ℝ ↦ Real.log (y + Real.exp 1) / Real.log y) atTop (𝓝 1) := by
      have hsub : Tendsto (fun y : ℝ ↦ 1 + Real.log (1 + Real.exp 1 / y) / Real.log y)
          atTop (𝓝 (1 + 0)) := by
        refine tendsto_const_nhds.add ?_
        have hnum : Tendsto (fun y : ℝ ↦ Real.log (1 + Real.exp 1 / y))
            atTop (𝓝 (Real.log (1 + 0))) :=
          (Real.continuousAt_log (by norm_num)).tendsto.comp
            (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id))
        exact hnum.div_atTop Real.tendsto_log_atTop
      rw [add_zero] at hsub
      refine hsub.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun y hy ↦ ?_)
      have hy0 : 0 < y := zero_lt_one.trans hy
      have h1 : 1 + Real.exp 1 / y = (y + Real.exp 1) / y := by field_simp [hy0.ne']
      rw [h1, Real.log_div (by positivity) hy0.ne', sub_div,
        div_self (Real.log_pos hy).ne']
      ring
    have hlog_inv : Tendsto (fun y : ℝ ↦ (Real.log (y + Real.exp 1) / Real.log y)⁻¹)
        atTop (𝓝 1) := by
      simpa using hlog.inv₀ one_ne_zero
    refine hlog_inv.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun y hy ↦ ?_)
    rw [Pi.div_apply, ceWeight_apply, inv_div, inv_div_inv]
  exact Asymptotics.isSlowlyVarying_inv_log.of_isEquivalent heq

/-- Any function odd about $1/2$ on $(0, 1)$ has zero integral under `ceUnitProb`. -/
theorem integral_eq_zero_of_symm_Ioo {f : ℝ → ℝ}
    (hsymm : ∀ x ∈ Set.Ioo (0 : ℝ) 1, f (1 - x) = -f x) :
    ∫ x, f x ∂ceUnitProb = 0 := by
  have hmp : MeasurePreserving (fun x : ℝ ↦ 1 - x) ceUnitProb ceUnitProb := by
    have hpre : (fun x : ℝ ↦ 1 - x) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith
    have hmp0 : MeasurePreserving (fun x : ℝ ↦ 1 - x)
        (volume.restrict ((fun x : ℝ ↦ 1 - x) ⁻¹' Set.Ioo (0 : ℝ) 1))
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      (Measure.measurePreserving_sub_left (volume : Measure ℝ) (1 : ℝ)).restrict_preimage
        measurableSet_Ioo
    rw [hpre] at hmp0
    exact hmp0
  have hae : (fun x ↦ f (1 - x)) =ᵐ[ceUnitProb] fun x ↦ -f x :=
    ae_restrict_of_forall_mem measurableSet_Ioo hsymm
  have h1 : ∫ x, f x ∂ceUnitProb = -∫ x, f x ∂ceUnitProb := by
    calc ∫ x, f x ∂ceUnitProb
        = ∫ x, f (1 - x) ∂ceUnitProb :=
          (hmp.integral_comp (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding f).symm
      _ = ∫ x, -f x ∂ceUnitProb := integral_congr_ae hae
      _ = -∫ x, f x ∂ceUnitProb := integral_neg f
  linarith

/-- Upper quantile function $\sup \{u \ge e : s \le F(u)\}$ for $s \in (0, F(e)]$, extended by
$0$ outside $(0, F(e)]$. -/
@[expose] noncomputable def upperQuantile (F : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s ≤ 0 ∨ F (Real.exp 1) < s then 0
  else sSup {u : ℝ | Real.exp 1 ≤ u ∧ s ≤ F u}

/-- Unapplied definitional equation for `upperQuantile`. -/
theorem upperQuantile_def :
    upperQuantile = fun (F : ℝ → ℝ) (s : ℝ) ↦
      if s ≤ 0 ∨ F (Real.exp 1) < s then 0
      else sSup {u : ℝ | Real.exp 1 ≤ u ∧ s ≤ F u} := rfl

/-- Pointwise evaluation of `upperQuantile`. -/
theorem upperQuantile_apply (F : ℝ → ℝ) (s : ℝ) :
    upperQuantile F s =
      if s ≤ 0 ∨ F (Real.exp 1) < s then 0
      else sSup {u : ℝ | Real.exp 1 ≤ u ∧ s ≤ F u} := rfl

/-- Symmetric random variable on $((0, 1), \mathrm{d}x)$ whose tail probability at $u \ge e$
equals $F(u)$. -/
@[expose] noncomputable def symmQuantileRV (F : ℝ → ℝ) (ω : ℝ) : ℝ :=
  if ω < 1 / 2 then upperQuantile F (2 * ω) else -upperQuantile F (2 * (1 - ω))

/-- Unapplied definitional equation for `symmQuantileRV`. -/
theorem symmQuantileRV_def :
    symmQuantileRV = fun (F : ℝ → ℝ) (ω : ℝ) ↦
      if ω < 1 / 2 then upperQuantile F (2 * ω) else -upperQuantile F (2 * (1 - ω)) := rfl

/-- Pointwise evaluation of `symmQuantileRV`. -/
theorem symmQuantileRV_apply (F : ℝ → ℝ) (ω : ℝ) :
    symmQuantileRV F ω =
      if ω < 1 / 2 then upperQuantile F (2 * ω) else -upperQuantile F (2 * (1 - ω)) := rfl

/-- Upper boundedness of the superlevel set $\{u \ge e : s \le F(u)\}$ when $F(u) \to 0$ and
$s > 0$. -/
theorem upperQuantile_bddAbove {F : ℝ → ℝ} (hF_lim : Tendsto F atTop (𝓝 0))
    {s : ℝ} (hs : 0 < s) : BddAbove {u : ℝ | Real.exp 1 ≤ u ∧ s ≤ F u} := by
  obtain ⟨U, hU⟩ := eventually_atTop.mp (hF_lim.eventually (gt_mem_nhds hs))
  refine ⟨max U (Real.exp 1), fun u hu ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  have hUle : U ≤ u := le_trans (le_max_left _ _) hgt.le
  linarith [hU u hUle, hu.2]

/-- Membership of `upperQuantile F s` in $\{u \ge e : s \le F(u)\}$ for $s \in (0, F(e)]$. -/
theorem upperQuantile_mem {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Set.Ici (Real.exp 1)))
    (hF_lim : Tendsto F atTop (𝓝 0)) {s : ℝ} (hs : s ∈ Set.Ioc 0 (F (Real.exp 1))) :
    Real.exp 1 ≤ upperQuantile F s ∧ s ≤ F (upperQuantile F s) := by
  have hnot : ¬ (s ≤ 0 ∨ F (Real.exp 1) < s) := by
    push Not; exact ⟨hs.1, hs.2⟩
  rw [upperQuantile, ite_eq_right hnot]
  set S : Set ℝ := {u : ℝ | Real.exp 1 ≤ u ∧ s ≤ F u}
  have hne : S.Nonempty := ⟨Real.exp 1, le_rfl, hs.2⟩
  have hbdd : BddAbove S := upperQuantile_bddAbove hF_lim hs.1
  have hclosed : IsClosed S := by
    have hpre : Set.Ici (Real.exp 1) ∩ F ⁻¹' Set.Ici s = S := by ext u; rfl
    rw [← hpre]
    exact hF_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
  exact hclosed.csSup_mem hne hbdd

/-- Nonnegativity of `upperQuantile F s` for every $s \in \mathbb{R}$. -/
theorem upperQuantile_nonneg {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Set.Ici (Real.exp 1)))
    (hF_lim : Tendsto F atTop (𝓝 0)) (s : ℝ) : 0 ≤ upperQuantile F s := by
  by_cases hs : s ∈ Set.Ioc 0 (F (Real.exp 1))
  · exact (Real.exp_pos 1).le.trans (upperQuantile_mem hF_cont hF_lim hs).1
  · simp only [Set.mem_Ioc, not_and] at hs
    have hor : s ≤ 0 ∨ F (Real.exp 1) < s := by
      by_cases hs0 : s ≤ 0
      · exact Or.inl hs0
      · exact Or.inr (lt_of_not_ge (hs (lt_of_not_ge hs0)))
    rw [upperQuantile, ite_eq_left hor]

/-- Galois equivalence $u < Q_F(s) \iff s < F(u)$ for $u \ge e$ and $s \in (0, F(e))$. -/
theorem lt_upperQuantile_iff {F : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Set.Ici (Real.exp 1)))
    (hF_anti : StrictAntiOn F (Set.Ici (Real.exp 1)))
    (hF_lim : Tendsto F atTop (𝓝 0))
    {s : ℝ} (hs : s ∈ Set.Ioo 0 (F (Real.exp 1))) {u : ℝ} (hu : Real.exp 1 ≤ u) :
    u < upperQuantile F s ↔ s < F u := by
  have hmem := upperQuantile_mem hF_cont hF_lim ⟨hs.1, hs.2.le⟩
  constructor
  · intro hlt
    exact lt_of_le_of_lt hmem.2 (hF_anti hu (le_trans hu hlt.le) hlt)
  · intro hsu
    have hnot : ¬ (s ≤ 0 ∨ F (Real.exp 1) < s) := by push Not; exact ⟨hs.1, hs.2.le⟩
    rw [upperQuantile, ite_eq_right hnot]
    have hnhds : F ⁻¹' Set.Ioi s ∈ nhdsWithin u (Set.Ici u) :=
      nhdsWithin_mono u (Set.Ici_subset_Ici.mpr hu)
        ((hF_cont.continuousWithinAt hu).tendsto (isOpen_Ioi.mem_nhds hsu))
    rw [mem_nhdsGE_iff_exists_Ico_subset] at hnhds
    obtain ⟨v, hv, hsub⟩ := hnhds
    have hv_gt : u < v := hv
    have hmem2 : (u + v) / 2 ∈ {w : ℝ | Real.exp 1 ≤ w ∧ s ≤ F w} := by
      refine ⟨by linarith, ?_⟩
      have h1 : (u + v) / 2 ∈ Set.Ico u v := ⟨by linarith, by linarith⟩
      exact (hsub h1).le
    have hlt : u < (u + v) / 2 := by linarith
    exact lt_of_lt_of_le hlt (le_csSup (upperQuantile_bddAbove hF_lim hs.1) hmem2)

/-- Borel measurability of `upperQuantile F`. -/
theorem measurable_upperQuantile {F : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Set.Ici (Real.exp 1)))
    (hF_anti : StrictAntiOn F (Set.Ici (Real.exp 1)))
    (hF_pos : ∀ u ≥ Real.exp 1, 0 < F u)
    (hF_lim : Tendsto F atTop (𝓝 0)) :
    Measurable (upperQuantile F) := by
  refine measurable_of_Ioi fun a ↦ ?_
  by_cases ha0 : a < 0
  · have huniv : upperQuantile F ⁻¹' Set.Ioi a = Set.univ := by
      ext s; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
      exact lt_of_lt_of_le ha0 (upperQuantile_nonneg hF_cont hF_lim s)
    rw [huniv]; exact MeasurableSet.univ
  · push Not at ha0
    by_cases hae : a < Real.exp 1
    · have heq : upperQuantile F ⁻¹' Set.Ioi a = Set.Ioc 0 (F (Real.exp 1)) := by
        ext s; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Ioc]
        constructor
        · intro hlt
          by_contra hnot
          simp only [not_and] at hnot
          have hor : s ≤ 0 ∨ F (Real.exp 1) < s := by
            by_cases hs0 : s ≤ 0
            · exact Or.inl hs0
            · exact Or.inr (lt_of_not_ge (hnot (lt_of_not_ge hs0)))
          rw [upperQuantile, ite_eq_left hor] at hlt
          linarith
        · intro hs
          exact lt_of_lt_of_le hae (upperQuantile_mem hF_cont hF_lim hs).1
      rw [heq]; exact measurableSet_Ioc
    · push Not at hae
      have heq : upperQuantile F ⁻¹' Set.Ioi a = Set.Ioo 0 (F a) := by
        ext s; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Ioo]
        have hFa_le : F a ≤ F (Real.exp 1) := by
          rcases eq_or_lt_of_le hae with rfl | hlt
          · exact le_rfl
          · exact (hF_anti le_rfl hae hlt).le
        constructor
        · intro hlt
          have hs_mem : s ∈ Set.Ioc 0 (F (Real.exp 1)) := by
            by_contra hnot
            simp only [Set.mem_Ioc, not_and] at hnot
            have hor : s ≤ 0 ∨ F (Real.exp 1) < s := by
              by_cases hs0 : s ≤ 0
              · exact Or.inl hs0
              · exact Or.inr (lt_of_not_ge (hnot (lt_of_not_ge hs0)))
            rw [upperQuantile, ite_eq_left hor] at hlt
            linarith
          rcases eq_or_lt_of_le hs_mem.2 with rfl | hslt
          · have hq_le : upperQuantile F (F (Real.exp 1)) ≤ Real.exp 1 := by
              rw [upperQuantile, ite_eq_right (by push Not; exact ⟨hF_pos _ le_rfl, le_rfl⟩)]
              refine csSup_le ⟨Real.exp 1, le_rfl, le_rfl⟩ fun u hu ↦ ?_
              by_contra hgt; push Not at hgt
              linarith [hF_anti le_rfl hgt.le hgt, hu.2]
            linarith
          · exact ⟨hs_mem.1, (lt_upperQuantile_iff hF_cont hF_anti hF_lim
              ⟨hs_mem.1, hslt⟩ hae).mp hlt⟩
        · intro hs
          exact (lt_upperQuantile_iff hF_cont hF_anti hF_lim
            ⟨hs.1, lt_of_lt_of_le hs.2 hFa_le⟩ hae).mpr hs.2
      rw [heq]; exact measurableSet_Ioo

/-- Borel measurability of `symmQuantileRV F`. -/
theorem measurable_symmQuantileRV {F : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Set.Ici (Real.exp 1)))
    (hF_anti : StrictAntiOn F (Set.Ici (Real.exp 1)))
    (hF_pos : ∀ u ≥ Real.exp 1, 0 < F u)
    (hF_lim : Tendsto F atTop (𝓝 0)) :
    Measurable (symmQuantileRV F) := by
  have hm := measurable_upperQuantile hF_cont hF_anti hF_pos hF_lim
  exact Measurable.ite measurableSet_Iio
    (hm.comp (measurable_const.mul measurable_id))
    ((hm.comp (measurable_const.mul (measurable_const.sub measurable_id))).neg)

/-- Exact tail probability identity $T[\mathrm{symmQuantileRV}(F)](u) = F(u)$ for $u \ge e$. -/
theorem tailProb_symmQuantileRV {F : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Set.Ici (Real.exp 1)))
    (hF_anti : StrictAntiOn F (Set.Ici (Real.exp 1)))
    (hF_pos : ∀ u ≥ Real.exp 1, 0 < F u)
    (hF_top : F (Real.exp 1) < 1)
    (hF_lim : Tendsto F atTop (𝓝 0))
    {u : ℝ} (hu : Real.exp 1 ≤ u) :
    tailProb ceUnitProb (symmQuantileRV F) u = F u := by
  have hFu_pos : 0 < F u := hF_pos u hu
  have hFu_le : F u ≤ F (Real.exp 1) := by
    rcases eq_or_lt_of_le hu with rfl | hlt
    · exact le_rfl
    · exact (hF_anti le_rfl hu hlt).le
  have hFu_lt1 : F u < 1 := lt_of_le_of_lt hFu_le hF_top
  have hset : {ω | u < ‖symmQuantileRV F ω‖} ∩ Set.Ioo (0 : ℝ) 1 =
      Set.Ioo 0 (F u / 2) ∪ Set.Ioo (1 - F u / 2) 1 := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_ofPred_eq, Real.norm_eq_abs, Set.mem_union]
    constructor
    · rintro ⟨hgt, ⟨h0, h1⟩⟩
      by_cases hhalf : ω < 1 / 2
      · left
        rw [symmQuantileRV_apply, ite_eq_left hhalf,
          abs_of_nonneg (upperQuantile_nonneg hF_cont hF_lim _)] at hgt
        have h2ω : 2 * ω ∈ Set.Ioo 0 (F (Real.exp 1)) := by
          refine ⟨by linarith, ?_⟩
          by_contra hge; push Not at hge
          by_cases hgt2 : F (Real.exp 1) < 2 * ω
          · rw [upperQuantile_apply, ite_eq_left (Or.inr hgt2)] at hgt; linarith [Real.exp_pos 1]
          · have heq : 2 * ω = F (Real.exp 1) := le_antisymm (not_lt.mp hgt2) hge
            rw [heq, upperQuantile_apply,
              ite_eq_right (by push Not; exact ⟨hF_pos _ le_rfl, le_rfl⟩)] at hgt
            have hle_e : sSup {v : ℝ | Real.exp 1 ≤ v ∧ F (Real.exp 1) ≤ F v} ≤ Real.exp 1 := by
              refine csSup_le ⟨Real.exp 1, le_rfl, le_rfl⟩ fun v hv ↦ ?_
              by_contra hvgt; push Not at hvgt
              linarith [hF_anti le_rfl hvgt.le hvgt, hv.2]
            linarith
        have h2lt := (lt_upperQuantile_iff hF_cont hF_anti hF_lim h2ω hu).mp hgt
        exact ⟨h0, by linarith⟩
      · right
        push Not at hhalf
        have hne : ω ≠ 1 / 2 := by
          intro heq; subst heq
          rw [symmQuantileRV_apply, ite_eq_right (lt_irrefl _)] at hgt
          have hz : 2 * (1 - (1 / 2 : ℝ)) = 1 := by norm_num
          rw [hz, upperQuantile_apply, ite_eq_left (Or.inr hF_top), neg_zero, abs_zero] at hgt
          linarith [Real.exp_pos 1]
        have hgt_half : 1 / 2 < ω := lt_of_le_of_ne hhalf hne.symm
        rw [symmQuantileRV_apply, ite_eq_right (not_lt.mpr hhalf), abs_neg,
          abs_of_nonneg (upperQuantile_nonneg hF_cont hF_lim _)] at hgt
        have h2ω : 2 * (1 - ω) ∈ Set.Ioo 0 (F (Real.exp 1)) := by
          refine ⟨by linarith, ?_⟩
          by_contra hge; push Not at hge
          by_cases hgt2 : F (Real.exp 1) < 2 * (1 - ω)
          · rw [upperQuantile_apply, ite_eq_left (Or.inr hgt2)] at hgt; linarith [Real.exp_pos 1]
          · have heq : 2 * (1 - ω) = F (Real.exp 1) := le_antisymm (not_lt.mp hgt2) hge
            rw [heq, upperQuantile_apply,
              ite_eq_right (by push Not; exact ⟨hF_pos _ le_rfl, le_rfl⟩)] at hgt
            have hle_e : sSup {v : ℝ | Real.exp 1 ≤ v ∧ F (Real.exp 1) ≤ F v} ≤ Real.exp 1 := by
              refine csSup_le ⟨Real.exp 1, le_rfl, le_rfl⟩ fun v hv ↦ ?_
              by_contra hvgt; push Not at hvgt
              linarith [hF_anti le_rfl hvgt.le hvgt, hv.2]
            linarith
        have h2lt := (lt_upperQuantile_iff hF_cont hF_anti hF_lim h2ω hu).mp hgt
        exact ⟨by linarith, h1⟩
    · rintro (⟨h0, hlt⟩ | ⟨hgt, h1⟩)
      · have hhalf : ω < 1 / 2 := by linarith
        refine ⟨?_, ⟨h0, by linarith⟩⟩
        rw [symmQuantileRV_apply, ite_eq_left hhalf,
          abs_of_nonneg (upperQuantile_nonneg hF_cont hF_lim _)]
        exact (lt_upperQuantile_iff hF_cont hF_anti hF_lim
          ⟨by linarith, by linarith⟩ hu).mpr (by linarith)
      · have hhalf : ¬ (ω < 1 / 2) := by linarith
        refine ⟨?_, ⟨by linarith, h1⟩⟩
        rw [symmQuantileRV_apply, ite_eq_right hhalf, abs_neg,
          abs_of_nonneg (upperQuantile_nonneg hF_cont hF_lim _)]
        exact (lt_upperQuantile_iff hF_cont hF_anti hF_lim
          ⟨by linarith, by linarith⟩ hu).mpr (by linarith)
  rw [tailProb_def, Measure.real, ceUnitProb_def,
    Measure.restrict_apply' measurableSet_Ioo, hset]
  have hdisj : Disjoint (Set.Ioo 0 (F u / 2)) (Set.Ioo (1 - F u / 2) 1) := by
    rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1]
  rw [measure_union hdisj measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  ring

/-- $L^p$ integrability of `symmQuantileRV F` for $1 \le p < 3$ when $F(u) \le u^{-3}$ on
$[e, \infty)$. -/
theorem memLp_symmQuantileRV_of_le_rpow {F : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Set.Ici (Real.exp 1)))
    (hF_anti : StrictAntiOn F (Set.Ici (Real.exp 1)))
    (hF_pos : ∀ u ≥ Real.exp 1, 0 < F u)
    (hF_top : F (Real.exp 1) < 1)
    (hF_lim : Tendsto F atTop (𝓝 0))
    (hF_le : ∀ u ≥ Real.exp 1, F u ≤ u ^ (-3 : ℝ))
    {p : ℝ} (hp1 : 1 ≤ p) (hp3 : p < 3) :
    MemLp (symmQuantileRV F) (ENNReal.ofReal p) ceUnitProb := by
  have hm := measurable_symmQuantileRV hF_cont hF_anti hF_pos hF_lim
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp_ne ENNReal.ofReal_ne_top
    hm.aestronglyMeasurable, ENNReal.toReal_ofReal hp_pos.le]
  have hlc := MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul
    (μ := ceUnitProb) (f := fun ω ↦ |symmQuantileRV F ω|)
    (ae_of_all _ fun _ ↦ abs_nonneg _) hm.norm.aemeasurable hp_pos
  have heq : (∫⁻ ω, ‖symmQuantileRV F ω‖ₑ ^ p ∂ceUnitProb) =
      ENNReal.ofReal p * ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (p - 1)) * ceUnitProb {ω | t < |symmQuantileRV F ω|} := by
    calc (∫⁻ ω, ‖symmQuantileRV F ω‖ₑ ^ p ∂ceUnitProb)
        = ∫⁻ ω, ENNReal.ofReal (|symmQuantileRV F ω| ^ p) ∂ceUnitProb := by
          refine lintegral_congr fun ω ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
      _ = ENNReal.ofReal p * ∫⁻ t in Set.Ioi (0 : ℝ),
            ceUnitProb {ω | t < |symmQuantileRV F ω|} * ENNReal.ofReal (t ^ (p - 1)) := hlc
      _ = ENNReal.ofReal p * ∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ (p - 1)) * ceUnitProb {ω | t < |symmQuantileRV F ω|} := by
          congr 1; exact lintegral_congr fun t ↦ mul_comm _ _
  rw [heq]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 (Real.exp 1) ∪ Set.Ioi (Real.exp 1) :=
    (Set.Ioc_union_Ioi_eq_Ioi (Real.exp_pos 1).le).symm
  rw [hsplit]
  refine (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
  · have hle1 : ∫⁻ t in Set.Ioc 0 (Real.exp 1),
        ENNReal.ofReal (t ^ (p - 1)) * ceUnitProb {ω | t < |symmQuantileRV F ω|} ≤
        ∫⁻ t in Set.Ioc 0 (Real.exp 1), ENNReal.ofReal ((Real.exp 1) ^ (p - 1)) * 1 := by
      refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) ?_
      · exact Real.rpow_le_rpow ht.1.le ht.2 (sub_nonneg.mpr hp1)
      · have := isProbabilityMeasure_ceUnitProb
        exact prob_le_one
    refine lt_of_le_of_lt hle1 ?_
    rw [setLIntegral_const, Real.volume_Ioc]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.one_lt_top)
      ENNReal.ofReal_lt_top
  · have hle2 : ∫⁻ t in Set.Ioi (Real.exp 1),
        ENNReal.ofReal (t ^ (p - 1)) * ceUnitProb {ω | t < |symmQuantileRV F ω|} ≤
        ∫⁻ t in Set.Ioi (Real.exp 1), ENNReal.ofReal (t ^ (p - 4)) := by
      refine setLIntegral_mono' measurableSet_Ioi fun t (ht : Real.exp 1 < t) ↦ ?_
      have htail : ceUnitProb {ω | t < |symmQuantileRV F ω|} = ENNReal.ofReal (F t) := by
        have htp := tailProb_symmQuantileRV hF_cont hF_anti hF_pos hF_top hF_lim ht.le
        rw [tailProb_def, measureReal_def] at htp
        have := isProbabilityMeasure_ceUnitProb
        have hfin : ceUnitProb {ω | t < ‖symmQuantileRV F ω‖} ≠ ⊤ := measure_ne_top _ _
        have h1 : ENNReal.ofReal (ceUnitProb {ω | t < ‖symmQuantileRV F ω‖}).toReal =
            ceUnitProb {ω | t < ‖symmQuantileRV F ω‖} := ENNReal.ofReal_toReal hfin
        rw [htp] at h1
        simpa [Real.norm_eq_abs] using h1.symm
      rw [htail, ← ENNReal.ofReal_mul (Real.rpow_nonneg (zero_lt_one.trans (lt_trans
        (Real.one_lt_exp_iff.mpr zero_lt_one) ht)).le _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have htpos : 0 < t := lt_trans (Real.exp_pos 1) ht
      calc t ^ (p - 1) * F t
          ≤ t ^ (p - 1) * t ^ (-3 : ℝ) :=
            mul_le_mul_of_nonneg_left (hF_le t ht.le) (Real.rpow_nonneg htpos.le _)
        _ = t ^ (p - 4) := by
            rw [← Real.rpow_add htpos]; congr 1; ring
    refine lt_of_le_of_lt hle2 ?_
    have hint := integrableOn_Ioi_rpow_of_lt (a := p - 4) (c := Real.exp 1)
      (by linarith) (Real.exp_pos 1)
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (Real.exp 1))] fun t : ℝ ↦ t ^ (p - 4) :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : Real.exp 1 < t) ↦
        Real.rpow_nonneg (lt_trans (Real.exp_pos 1) ht).le _
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    exact ENNReal.ofReal_lt_top

/-- Weak centering of `symmQuantileRV F` under `ceUnitProb` when $F(u) \le u^{-3}$ on
$[e, \infty)$. -/
theorem isWeaklyCentered_symmQuantileRV_of_le_rpow {F : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Set.Ici (Real.exp 1)))
    (hF_anti : StrictAntiOn F (Set.Ici (Real.exp 1)))
    (hF_pos : ∀ u ≥ Real.exp 1, 0 < F u)
    (hF_top : F (Real.exp 1) < 1)
    (hF_lim : Tendsto F atTop (𝓝 0))
    (hF_le : ∀ u ≥ Real.exp 1, F u ≤ u ^ (-3 : ℝ)) :
    IsWeaklyCentered ceUnitProb (symmQuantileRV F) := by
  rw [isWeaklyCentered_real_iff]
  have h1 : MemLp (symmQuantileRV F) 1 ceUnitProb := by
    simpa using memLp_symmQuantileRV_of_le_rpow hF_cont hF_anti hF_pos hF_top hF_lim hF_le
      le_rfl (by norm_num)
  refine ⟨memLp_one_iff_integrable.mp h1, ?_⟩
  refine integral_eq_zero_of_symm_Ioo fun ω _ ↦ ?_
  by_cases hhalf : ω < 1 / 2
  · have h1' : ¬ (1 - ω < 1 / 2) := by linarith
    rw [symmQuantileRV_apply, symmQuantileRV_apply,
      ite_eq_right h1', ite_eq_left hhalf]
    ring_nf
  · push Not at hhalf
    rcases eq_or_lt_of_le hhalf with rfl | hgt
    · rw [symmQuantileRV_apply, symmQuantileRV_apply, ite_eq_right (lt_irrefl _)]
      have h21 : 2 * (1 - (1 / 2 : ℝ)) = 1 := by norm_num
      have h21' : 2 * (1 - (1 - (1 / 2 : ℝ))) = 1 := by norm_num
      have h1_lt : ¬ (1 - (1 / 2 : ℝ) < 1 / 2) := by norm_num
      rw [ite_eq_right h1_lt, h21, h21', upperQuantile_apply, ite_eq_left (Or.inr hF_top)]
      norm_num
    · have h1' : 1 - ω < 1 / 2 := by linarith
      rw [symmQuantileRV_apply, symmQuantileRV_apply,
        ite_eq_left h1', ite_eq_right (not_lt.mpr hhalf)]
      ring_nf

end WeightAndQuantileHelpers

end Papers.arxiv_2110_03429
