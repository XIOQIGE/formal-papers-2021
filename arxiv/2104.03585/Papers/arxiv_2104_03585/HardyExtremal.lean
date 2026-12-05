module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios N. Nikolidakis, Andreas G.
   Tolias, "An alternative approach to sharp $L^1$ estimates for the dyadic maximal operator",
   arXiv:2104.03585 (v2), https://arxiv.org/abs/2104.03585. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Extremal Problem for the Hardy Operator on Decreasing Functions

This module formalizes Section 3 of Nikolidakis–Tolias (`arXiv:2104.03585`), solving the
constrained maximization of the Hardy integral functional
$$I_g = \int_0^1 \left(\frac{1}{t} \int_0^t g(u)\,du\right)\,dt$$
over the class $\mathcal{A}(M_1, f, M_2)$ of nonnegative decreasing left-continuous functions on
$[0, 1]$ with $g(0) = M_1$, $g(1) = M_2$, and $\int_0^1 g(t)\,dt = f$ for $M_1 > f > M_2 \ge 0$.

## Main declarations

* `Papers.arxiv_2104_03585.HardyAdmissibleClass`: the class $\mathcal{A}(M_1, f, M_2)$ of
  admissible decreasing functions on $[0, 1]$.
* `Papers.arxiv_2104_03585.hardyIntegral`: the functional
  $I_g = \int_0^1 t^{-1} \int_0^t g(u)\,du\,dt$.
* `Papers.arxiv_2104_03585.entropyWeight`: the concave weight $h(t) = t - t\log t$ ($h(0) = 0$).
* `Papers.arxiv_2104_03585.extremalStepFun`: the two-step extremal function $g_0$ taking value
  $M_1$ on $[0, c]$ and $M_2$ on $(c, 1]$ with $c = (f - M_2)/(M_1 - M_2)$.
* `Papers.arxiv_2104_03585.hardyIntegral_eq_integral_neg_log`: the integration-by-parts
  identity $I_g = \int_0^1 g(t)(-\log t)\,dt$.
* `Papers.arxiv_2104_03585.hardyIntegral_extremalStepFun_sub_hardyIntegral`: exact non-negative
  variational identity
  $$I_{g_0} - I_g = \int_0^c (M_1 - g(t))\log\frac{c}{t}\,dt +
    \int_c^1 (g(t) - M_2)\log\frac{t}{c}\,dt.$$
* `Papers.arxiv_2104_03585.hardyIntegral_le`,
  `Papers.arxiv_2104_03585.hardyIntegral_extremalStepFun`,
  `Papers.arxiv_2104_03585.sSup_hardyIntegral_eq`,
  `Papers.arxiv_2104_03585.eq_extremalStepFun_of_hardyIntegral_eq`: sharp upper bound and unique
  attainment by $g_0$ (`Proposition \ref{pr1}`).
* `Papers.arxiv_2104_03585.tendsto_ae_and_L1_of_tendsto_hardyIntegral`: stability of maximizing
  sequences in $\mathcal{A}(M_1, f, M_2)$, yielding both almost-everywhere and $L^1$ convergence
  to $g_0$ (`Proposition \ref{pr2}`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2104.03585v2`, Section 3):
* Section 3 Display definitions (lines 313–337): `HardyAdmissibleClass`, `hardyIntegral`,
  `hardyIntegral_eq_integral_neg_log`, `entropyWeight`.
* Section 3 Proposition `\label{pr1}` (lines 339–347): `extremalStepFun`, `hardyIntegral_le`,
  `hardyIntegral_extremalStepFun`, `sSup_hardyIntegral_eq`,
  `eq_extremalStepFun_of_hardyIntegral_eq`.
* Section 3 Proposition `\label{pr2}` (lines 458–463):
  `tendsto_ae_and_L1_of_tendsto_hardyIntegral`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology intervalIntegral
open scoped ENNReal NNReal

namespace Papers.arxiv_2104_03585

section Definitions

/-- The class $\mathcal{A}(M_1, f, M_2)$ of nonnegative antitone functions
$g : [0, 1] \to \mathbb{R}$ that are left-continuous on $(0, 1]$, right-continuous at $0$, and
satisfy $g(0) = M_1$, $g(1) = \lim_{t \to 1^-} g(t) = M_2$, and $\int_0^1 g(t)\,dt = f$. -/
def HardyAdmissibleClass (M₁ f M₂ : ℝ) : Set (ℝ → ℝ) :=
  {g : ℝ → ℝ |
    (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ g t) ∧
    AntitoneOn g (Icc (0 : ℝ) 1) ∧
    (∀ t ∈ Ioc (0 : ℝ) 1, ContinuousWithinAt g (Iic t) t) ∧
    ContinuousWithinAt g (Ici 0) 0 ∧
    g 0 = M₁ ∧
    g 1 = M₂ ∧
    ∫ t in (0 : ℝ)..1, g t = f}

/-- The Hardy integral functional $I_g = \int_0^1 \left(\frac{1}{t}\int_0^t g(u)\,du\right)\,dt$. -/
noncomputable def hardyIntegral (g : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, t⁻¹ * ∫ u in (0 : ℝ)..t, g u

/-- The concave entropy weight $h(t) = t - t\log t$ for $t > 0$ and $h(0) = 0$. -/
noncomputable def entropyWeight (t : ℝ) : ℝ :=
  if 0 < t then t - t * Real.log t else 0

/-- The two-step extremal function $g_0$ taking value $M_1$ on $[0, c]$ and $M_2$ on $(c, 1]$,
where $c = (f - M_2) / (M_1 - M_2)$. -/
noncomputable def extremalStepFun (M₁ f M₂ : ℝ) (t : ℝ) : ℝ :=
  if t ≤ (f - M₂) / (M₁ - M₂) then M₁ else M₂

theorem hardyIntegral_def (g : ℝ → ℝ) :
    hardyIntegral g = ∫ t in (0 : ℝ)..1, t⁻¹ * ∫ u in (0 : ℝ)..t, g u := rfl

theorem entropyWeight_def (t : ℝ) :
    entropyWeight t = if 0 < t then t - t * Real.log t else 0 := rfl

theorem extremalStepFun_def (M₁ f M₂ t : ℝ) :
    extremalStepFun M₁ f M₂ t = if t ≤ (f - M₂) / (M₁ - M₂) then M₁ else M₂ := rfl

@[simp]
theorem entropyWeight_zero : entropyWeight 0 = 0 := by
  simp [entropyWeight_def]

@[simp]
theorem entropyWeight_one : entropyWeight 1 = 1 := by
  simp [entropyWeight_def]

theorem entropyWeight_of_pos {t : ℝ} (ht : 0 < t) :
    entropyWeight t = t - t * Real.log t := by
  simp [entropyWeight_def, ht]

end Definitions

section IntegrationByParts

/-- Derivative of $t \mapsto t - t\log t$ on $(0, \infty)$ is $-\log t$. -/
lemma hasDerivAt_entropyWeight {t : ℝ} (ht : 0 < t) :
    HasDerivAt entropyWeight (-Real.log t) t := by
  have h1 : HasDerivAt (fun x ↦ x - x * Real.log x) (-Real.log t) t := by
    convert (hasDerivAt_id t).sub (Real.hasDerivAt_mul_log ht.ne') using 1
    · ext x; rfl
    · ring
  exact h1.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun x hx ↦
    entropyWeight_of_pos hx)

/-- Fundamental theorem of calculus for $\int_a^b (-\log t)\,dt = h(b) - h(a)$ when
$0 < a \le b$. -/
lemma integral_neg_log_of_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, (-Real.log t) = entropyWeight b - entropyWeight a := by
  refine integral_eq_sub_of_hasDerivAt (fun t ht ↦ hasDerivAt_entropyWeight ?_) ?_
  · rw [uIcc_of_le hab] at ht
    exact lt_of_lt_of_le ha ht.1
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact Real.continuousOn_log.neg.mono fun t ht ↦ (lt_of_lt_of_le ha ht.1).ne'

private lemma lintegral_neg_log_Ioc_le_one :
    ∫⁻ t in Ioc (0 : ℝ) 1, ‖-Real.log t‖ₑ ≤ ENNReal.ofReal 1 := by
  let f : ℕ → ℝ → ℝ≥0∞ := fun n ↦
    (Ioc (1 / ((n : ℝ) + 2)) 1).indicator (fun t ↦ ‖-Real.log t‖ₑ)
  have hf_meas : ∀ n : ℕ, Measurable (f n) := fun n ↦
    (Real.measurable_log.neg.eNorm).indicator measurableSet_Ioc
  have hf_mono : Monotone f := by
    intro m n hmn t
    refine indicator_le_indicator_of_subset (Ioc_subset_Ioc_left ?_) (fun _ ↦ zero_le) t
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)
  have hsup : (⨆ n : ℕ, f n) = (Ioc (0 : ℝ) 1).indicator (fun t ↦ ‖-Real.log t‖ₑ) := by
    ext t
    rw [iSup_apply]
    by_cases ht : t ∈ Ioc (0 : ℝ) 1
    · rw [indicator_of_mem ht]
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht.1
      have hmem : t ∈ Ioc (1 / ((n : ℝ) + 2)) 1 :=
        ⟨lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (Nat.le_succ n) 1)) hn, ht.2⟩
      have hfn : f n t = ‖-Real.log t‖ₑ := indicator_of_mem hmem _
      refine le_antisymm (iSup_le fun k ↦ indicator_le_self _ _ t) ?_
      rw [← hfn]
      exact le_iSup (fun k ↦ f k t) n
    · rw [indicator_of_notMem ht]
      have h0 : ∀ n : ℕ, f n t = 0 := fun n ↦ by
        refine indicator_of_notMem ?_ _
        intro h
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        exact ht ⟨lt_trans hpos h.1, h.2⟩
      simp [h0]
  have hseq : Tendsto (fun n : ℕ ↦ ∫⁻ t in Ioc (1 / ((n : ℝ) + 2)) 1, ‖-Real.log t‖ₑ)
      atTop (𝓝 (∫⁻ t in Ioc (0 : ℝ) 1, ‖-Real.log t‖ₑ)) := by
    have h1 : ∀ n : ℕ, ∫⁻ t in Ioc (1 / ((n : ℝ) + 2)) 1, ‖-Real.log t‖ₑ = ∫⁻ t, f n t :=
      fun n ↦ (lintegral_indicator measurableSet_Ioc _).symm
    simp_rw [h1]
    rw [← lintegral_indicator measurableSet_Ioc, ← hsup]
    simp_rw [iSup_apply]
    rw [lintegral_iSup hf_meas hf_mono]
    exact tendsto_atTop_iSup fun m n hmn ↦ lintegral_mono (hf_mono hmn)
  refine le_of_tendsto' hseq fun n ↦ ?_
  have hpos_n : 0 < (1 : ℝ) / ((n : ℝ) + 2) := by positivity
  have hlt_n : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hint_ε : IntervalIntegrable (fun t ↦ -Real.log t) volume (1 / ((n : ℝ) + 2)) 1 :=
    (Real.continuousOn_log.neg.mono fun t ht ↦ by
      rw [uIcc_of_le hlt_n.le] at ht; exact (lt_of_lt_of_le hpos_n ht.1).ne').intervalIntegrable
  have hcongr_enorm :
      ∫⁻ t in Ioc (1 / ((n : ℝ) + 2)) 1, ‖-Real.log t‖ₑ =
        ∫⁻ t in Ioc (1 / ((n : ℝ) + 2)) 1, ENNReal.ofReal (-Real.log t) :=
    setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦
      Real.eNorm_of_nonneg (neg_nonneg.mpr (Real.log_nonpos (lt_trans hpos_n ht.1).le ht.2))
  rw [hcongr_enorm, ← ofReal_integral_eq_lintegral_ofReal
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hlt_n.le |>.mp hint_ε)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
      neg_nonneg.mpr (Real.log_nonpos (lt_trans hpos_n ht.1).le ht.2))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← integral_of_le hlt_n.le, integral_neg_log_of_pos hpos_n hlt_n.le,
    entropyWeight_one, entropyWeight_of_pos hpos_n]
  have hnn : 0 ≤ (1 / ((n : ℝ) + 2)) - (1 / ((n : ℝ) + 2)) * Real.log (1 / ((n : ℝ) + 2)) := by
    have hlp := Real.log_nonpos hpos_n.le hlt_n.le
    nlinarith
  linarith

lemma intervalIntegrable_neg_log_zero_one :
    IntervalIntegrable (fun t : ℝ ↦ -Real.log t) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact ⟨Real.measurable_log.neg.aestronglyMeasurable,
    lintegral_neg_log_Ioc_le_one.trans_lt ENNReal.ofReal_lt_top⟩

/-- $\int_0^1 (-\log t)\,dt = 1$. -/
lemma integral_neg_log_zero_one : ∫ t in (0 : ℝ)..1, (-Real.log t) = 1 := by
  have hcont_sub : Continuous (fun a : ℝ ↦ a - a * Real.log a) :=
    continuous_id.sub Real.continuous_mul_log
  have hew : Tendsto entropyWeight (𝓝[>] 0) (𝓝 0) := by
    refine Tendsto.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun a (ha : 0 < a) ↦
      (entropyWeight_of_pos ha).symm) ?_
    have ht0 : Tendsto (fun a : ℝ ↦ a - a * Real.log a) (𝓝[>] 0) (𝓝 (0 - 0 * Real.log 0)) :=
      (hcont_sub.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [zero_mul, sub_zero] using ht0
  have hftc := integral_eq_sub_of_hasDerivAt_of_tendsto (f := entropyWeight)
    (f' := fun t ↦ -Real.log t) zero_lt_one (fun t ht ↦ hasDerivAt_entropyWeight ht.1)
    intervalIntegrable_neg_log_zero_one hew
    ((hasDerivAt_entropyWeight zero_lt_one).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  simpa only [entropyWeight_one, sub_zero] using hftc

/-- For any $u \in (0, 1]$, $\int_u^1 t^{-1}\,dt = -\log u$. -/
lemma integral_inv_Ioc {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ∫ t in u..1, t⁻¹ = -Real.log u := by
  have h := integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ Real.hasDerivAt_log (by
      rw [uIcc_of_le hu1] at ht; exact (lt_of_lt_of_le hu0 ht.1).ne'))
    ((continuousOn_inv₀.mono fun t ht ↦ by
      rw [uIcc_of_le hu1] at ht; exact (lt_of_lt_of_le hu0 ht.1).ne').intervalIntegrable)
  simpa only [Real.log_one, zero_sub] using h

/-- Integration-by-parts / Fubini identity for the Hardy functional on bounded nonnegative
measurable functions on $[0, 1]$:
$\int_0^1 \left(\frac{1}{t}\int_0^t g(u)\,du\right)\,dt = \int_0^1 g(t)(-\log t)\,dt$. -/
theorem hardyIntegral_eq_integral_neg_log {g : ℝ → ℝ} (hm : Measurable g)
    (hnonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ g t) {M : ℝ} (hbdd : ∀ t ∈ Icc (0 : ℝ) 1, g t ≤ M) :
    hardyIntegral g = ∫ t in (0 : ℝ)..1, g t * (-Real.log t) := by
  have hM0 : 0 ≤ M := (hnonneg 0 ⟨le_rfl, zero_le_one⟩).trans (hbdd 0 ⟨le_rfl, zero_le_one⟩)
  have hinner_eq : ∀ t ∈ Ioc (0 : ℝ) 1,
      ENNReal.ofReal (t⁻¹ * ∫ u in (0 : ℝ)..t, g u) =
        ∫⁻ u in Ioc (0 : ℝ) 1,
          (if u ≤ t then ENNReal.ofReal (t⁻¹ * g u) else 0) := by
    intro t ht
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr ht.1.le), integral_of_le ht.1.le]
    have hg_int : IntegrableOn g (Ioc 0 t) volume := by
      refine Integrable.mono' (g := fun _ ↦ M) (integrableOn_const (by simp))
        hm.aestronglyMeasurable ?_
      refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_
      rw [Real.norm_of_nonneg (hnonneg u ⟨hu.1.le, hu.2.trans ht.2⟩)]
      exact hbdd u ⟨hu.1.le, hu.2.trans ht.2⟩
    rw [ofReal_integral_eq_lintegral_ofReal hg_int
      ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦
        hnonneg u ⟨hu.1.le, hu.2.trans ht.2⟩)]
    have hmeas_ofReal_g : Measurable (fun x ↦ ENNReal.ofReal (g x)) :=
      ENNReal.measurable_ofReal.comp hm
    rw [← lintegral_const_mul (ENNReal.ofReal t⁻¹) hmeas_ofReal_g]
    have hsplit : Ioc (0 : ℝ) 1 = Ioc 0 t ∪ Ioc t 1 := (Ioc_union_Ioc_eq_Ioc ht.1.le ht.2).symm
    rw [hsplit, lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
    have hleft : ∫⁻ u in Ioc 0 t, (if u ≤ t then ENNReal.ofReal (t⁻¹ * g u) else 0) =
        ∫⁻ u in Ioc 0 t, ENNReal.ofReal t⁻¹ * ENNReal.ofReal (g u) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      rw [ite_eq_left hu.2, ENNReal.ofReal_mul (inv_nonneg.mpr ht.1.le)]
    have hright : ∫⁻ u in Ioc t 1, (if u ≤ t then ENNReal.ofReal (t⁻¹ * g u) else 0) = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ 0) fun u hu ↦
        ite_eq_right (fun h ↦ (not_le.mpr hu.1 h).elim), lintegral_zero]
    rw [hleft, hright, add_zero]
  have houter_eq : ∀ u ∈ Ioc (0 : ℝ) 1,
      (∫⁻ t in Ioc (0 : ℝ) 1, if u ≤ t then ENNReal.ofReal (t⁻¹ * g u) else 0) =
        ENNReal.ofReal (g u * (-Real.log u)) := by
    intro u hu
    have hsplit : Ioc (0 : ℝ) 1 = Ioc 0 u ∪ Ioc u 1 := (Ioc_union_Ioc_eq_Ioc hu.1.le hu.2).symm
    rw [hsplit, lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
    have hleft : ∫⁻ t in Ioc 0 u, (if u ≤ t then ENNReal.ofReal (t⁻¹ * g u) else 0) = 0 := by
      have hae : (fun t ↦ if u ≤ t then ENNReal.ofReal (t⁻¹ * g u) else 0)
          =ᵐ[volume.restrict (Ioc 0 u)] fun _ ↦ (0 : ℝ≥0∞) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          compl_mem_ae_iff.mpr (measure_singleton u)] with t ht hne
        have hlt : t < u := lt_of_le_of_ne ht.2 hne
        exact ite_eq_right (not_le.mpr hlt)
      rw [lintegral_congr_ae hae, lintegral_zero]
    have hright : ∫⁻ t in Ioc u 1, (if u ≤ t then ENNReal.ofReal (t⁻¹ * g u) else 0) =
        ENNReal.ofReal (g u * (-Real.log u)) := by
      have hcongr : ∫⁻ t in Ioc u 1, (if u ≤ t then ENNReal.ofReal (t⁻¹ * g u) else 0) =
          ENNReal.ofReal (g u) * ∫⁻ t in Ioc u 1, ENNReal.ofReal t⁻¹ := by
        have hmeas_ofReal_inv : Measurable (fun x : ℝ ↦ ENNReal.ofReal x⁻¹) :=
          ENNReal.measurable_ofReal.comp measurable_inv
        rw [← lintegral_const_mul (ENNReal.ofReal (g u)) hmeas_ofReal_inv]
        refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        rw [ite_eq_left ht.1.le, mul_comm (t⁻¹), ENNReal.ofReal_mul (hnonneg u ⟨hu.1.le, hu.2⟩)]
      rw [hcongr]
      have hinv_int : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume u 1 :=
        (continuousOn_inv₀.mono fun t ht ↦ by
          rw [uIcc_of_le hu.2] at ht; exact (lt_of_lt_of_le hu.1 ht.1).ne').intervalIntegrable
      rw [← ofReal_integral_eq_lintegral_ofReal
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.2 |>.mp hinv_int)
        ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
          inv_nonneg.mpr (lt_of_lt_of_le hu.1 ht.1.le).le),
        ← integral_of_le hu.2, integral_inv_Ioc hu.1 hu.2,
        ENNReal.ofReal_mul (hnonneg u ⟨hu.1.le, hu.2⟩)]
    rw [hleft, zero_add, hright]
  let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦ if p.2 ≤ p.1 then ENNReal.ofReal (p.1⁻¹ * g p.2) else 0
  have hF_meas : Measurable F := by
    refine Measurable.ite (measurableSet_le measurable_snd measurable_fst) ?_ measurable_const
    exact ENNReal.measurable_ofReal.comp
      ((measurable_inv.comp measurable_fst).mul (hm.comp measurable_snd))
  have htonelli : ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ u in Ioc (0 : ℝ) 1, F (t, u) =
      ∫⁻ u in Ioc (0 : ℝ) 1, ∫⁻ t in Ioc (0 : ℝ) 1, F (t, u) :=
    lintegral_lintegral_swap hF_meas.aemeasurable
  have hlhs_lint : ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t⁻¹ * ∫ u in (0 : ℝ)..t, g u) =
      ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (g u * (-Real.log u)) := by
    calc ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t⁻¹ * ∫ u in (0 : ℝ)..t, g u)
        = ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ u in Ioc (0 : ℝ) 1, F (t, u) :=
          setLIntegral_congr_fun measurableSet_Ioc hinner_eq
      _ = ∫⁻ u in Ioc (0 : ℝ) 1, ∫⁻ t in Ioc (0 : ℝ) 1, F (t, u) := htonelli
      _ = ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (g u * (-Real.log u)) :=
          setLIntegral_congr_fun measurableSet_Ioc houter_eq
  have hrhs_int : IntegrableOn (fun u ↦ g u * (-Real.log u)) (Ioc 0 1) volume := by
    have hlog_int : IntegrableOn (fun u : ℝ ↦ M * (-Real.log u)) (Ioc 0 1) volume :=
      intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one |>.mp
        (intervalIntegrable_neg_log_zero_one.const_mul M)
    refine Integrable.mono' hlog_int (hm.mul Real.measurable_log.neg).aestronglyMeasurable ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_
    have hlog_nn : 0 ≤ -Real.log u := neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2)
    rw [Real.norm_of_nonneg (mul_nonneg (hnonneg u ⟨hu.1.le, hu.2⟩) hlog_nn)]
    exact mul_le_mul_of_nonneg_right (hbdd u ⟨hu.1.le, hu.2⟩) hlog_nn
  have hlhs_int : IntegrableOn (fun t : ℝ ↦ t⁻¹ * ∫ u in (0 : ℝ)..t, g u) (Ioc 0 1) volume := by
    let g₁ : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator g
    have hg₁_glob : Integrable g₁ volume := by
      refine Integrable.mono' (g := (Icc (0 : ℝ) 1).indicator (fun _ ↦ M))
        ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc)
        (hm.indicator measurableSet_Icc).aestronglyMeasurable ?_
      refine Eventually.of_forall fun u ↦ ?_
      by_cases hu : u ∈ Icc (0 : ℝ) 1
      · simp [g₁, indicator_of_mem hu, Real.norm_of_nonneg (hnonneg u hu), hbdd u hu]
      · simp [g₁, indicator_of_notMem hu]
    have hcont' : Continuous (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, g₁ u) :=
      continuous_primitive (fun _ _ ↦ hg₁_glob.intervalIntegrable) 0
    have hcongr_on : EqOn (fun t : ℝ ↦ t⁻¹ * ∫ u in (0 : ℝ)..t, g u)
        (fun t : ℝ ↦ t⁻¹ * ∫ u in (0 : ℝ)..t, g₁ u) (Ioc 0 1) := by
      intro t ht
      dsimp only
      congr 1
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le ht.1.le] at hu
      have hu_mem : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans ht.2⟩
      exact (indicator_of_mem hu_mem g).symm
    have haes : AEStronglyMeasurable (fun t : ℝ ↦ t⁻¹ * ∫ u in (0 : ℝ)..t, g u)
        (volume.restrict (Ioc 0 1)) :=
      ((measurable_inv.mul hcont'.measurable).aestronglyMeasurable).congr
        ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ (hcongr_on ht).symm)
    refine Integrable.mono' (g := fun _ ↦ M) (integrableOn_const (by simp)) haes ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
    have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..t, g u :=
      intervalIntegral.integral_nonneg ht.1.le fun u hu ↦ hnonneg u ⟨hu.1, hu.2.trans ht.2⟩
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr ht.1.le) hint_nn)]
    have hint_le : ∫ u in (0 : ℝ)..t, g u ≤ M * t := by
      have h1 : ∫ u in (0 : ℝ)..t, g u ≤ ∫ _ in (0 : ℝ)..t, M := by
        refine integral_mono_on ht.1.le ?_ intervalIntegrable_const fun u hu ↦
          hbdd u ⟨hu.1, hu.2.trans ht.2⟩
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le]
        refine Integrable.mono' (g := fun _ ↦ M) (integrableOn_const (by simp))
          hm.aestronglyMeasurable ?_
        refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_
        rw [Real.norm_of_nonneg (hnonneg u ⟨hu.1.le, hu.2.trans ht.2⟩)]
        exact hbdd u ⟨hu.1.le, hu.2.trans ht.2⟩
      simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm t M] using h1
    calc t⁻¹ * ∫ u in (0 : ℝ)..t, g u ≤ t⁻¹ * (M * t) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr ht.1.le)
      _ = M := by field_simp [ht.1.ne']
  rw [hardyIntegral_def, integral_of_le zero_le_one, integral_of_le zero_le_one]
  have hlhs_nn : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), 0 ≤ t⁻¹ * ∫ u in (0 : ℝ)..t, g u :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
      mul_nonneg (inv_nonneg.mpr ht.1.le)
        (intervalIntegral.integral_nonneg ht.1.le fun u hu ↦ hnonneg u ⟨hu.1, hu.2.trans ht.2⟩)
  have hrhs_nn : ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) 1), 0 ≤ g u * (-Real.log u) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦
      mul_nonneg (hnonneg u ⟨hu.1.le, hu.2⟩) (neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2))
  have h1 := ofReal_integral_eq_lintegral_ofReal hlhs_int hlhs_nn
  have h2 := ofReal_integral_eq_lintegral_ofReal hrhs_int hrhs_nn
  rw [hlhs_lint, ← h2] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg_of_ae hlhs_nn) (integral_nonneg_of_ae hrhs_nn)).mp h1

end IntegrationByParts

section ExtremalPropositions

private lemma antitoneOn_aestronglyMeasurable_Ioc {g : ℝ → ℝ}
    (hanti : AntitoneOn g (Icc (0 : ℝ) 1)) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    AEStronglyMeasurable g (volume.restrict (Ioc a b)) := by
  have hanti_sub : Antitone (fun x : Icc (0 : ℝ) 1 ↦ g x) := fun x y hxy ↦ hanti x.2 y.2 hxy
  have hmeas_ext :
      Measurable (Function.extend (Subtype.val : Icc (0 : ℝ) 1 → ℝ)
        (fun x : Icc (0 : ℝ) 1 ↦ g x) (fun _ ↦ (0 : ℝ))) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurable_extend
      hanti_sub.measurable measurable_const
  exact hmeas_ext.aemeasurable.aestronglyMeasurable.congr
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
      Subtype.val_injective.extend_apply (fun x : Icc (0 : ℝ) 1 ↦ g x) (fun _ ↦ (0 : ℝ))
        ⟨t, ⟨ha.trans ht.1.le, ht.2.trans hb⟩⟩)

/-- Basic parameter properties when $M_1 > f > M_2 \ge 0$: the threshold $c = (f - M_2)/(M_1 - M_2)$
lies strictly in $(0, 1)$. -/
lemma threshold_mem_Ioo {M₁ f M₂ : ℝ} (hM₁ : f < M₁) (hf : M₂ < f) :
    (f - M₂) / (M₁ - M₂) ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨div_pos (sub_pos.mpr hf) (sub_pos.mpr (lt_trans hf hM₁)), ?_⟩
  rw [div_lt_one (sub_pos.mpr (lt_trans hf hM₁))]
  linarith

/-- The extremal two-step function $g_0$ belongs to $\mathcal{A}(M_1, f, M_2)$ whenever
$M_1 > f > M_2 \ge 0$. -/
theorem extremalStepFun_mem_hardyAdmissibleClass {M₁ f M₂ : ℝ}
    (hM₁ : f < M₁) (hf : M₂ < f) (hM₂ : 0 ≤ M₂) :
    extremalStepFun M₁ f M₂ ∈ HardyAdmissibleClass M₁ f M₂ := by
  set c := (f - M₂) / (M₁ - M₂)
  obtain ⟨hc0, hc1⟩ := threshold_mem_Ioo hM₁ hf
  have hM₁₂ : M₂ ≤ M₁ := (lt_trans hf hM₁).le
  have hM₁_nn : 0 ≤ M₁ := le_trans hM₂ hM₁₂
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _
    simp only [extremalStepFun_def]
    split_ifs <;> linarith
  · intro t₁ _ t₂ _ hle
    simp only [extremalStepFun_def]
    split_ifs with h1 h2
    · exact le_rfl
    · exact (h2 (hle.trans h1)).elim
    · exact hM₁₂
    · exact le_rfl
  · intro t _
    by_cases htc : t ≤ c
    · refine ContinuousWithinAt.congr_of_eventuallyEq continuousWithinAt_const ?_
        (by rw [extremalStepFun_def, ite_eq_left htc])
      filter_upwards [self_mem_nhdsWithin] with s (hs : s ≤ t)
      rw [extremalStepFun_def, ite_eq_left (hs.trans htc)]
    · push Not at htc
      refine ContinuousWithinAt.congr_of_eventuallyEq continuousWithinAt_const ?_
        (by rw [extremalStepFun_def, ite_eq_right (not_le.mpr htc)])
      have hev : ∀ᶠ s in 𝓝[≤] t, c < s := nhdsWithin_le_nhds (Ioi_mem_nhds htc)
      filter_upwards [hev] with s hs
      rw [extremalStepFun_def, ite_eq_right (not_le.mpr hs)]
  · refine ContinuousWithinAt.congr_of_eventuallyEq continuousWithinAt_const ?_
      (by rw [extremalStepFun_def, ite_eq_left hc0.le])
    have hev : ∀ᶠ s in 𝓝[≥] (0 : ℝ), s < c := nhdsWithin_le_nhds (Iio_mem_nhds hc0)
    filter_upwards [hev] with s hs
    rw [extremalStepFun_def, ite_eq_left hs.le]
  · rw [extremalStepFun_def, ite_eq_left hc0.le]
  · rw [extremalStepFun_def, ite_eq_right (not_le.mpr hc1)]
  · have hmeas_step : Measurable (extremalStepFun M₁ f M₂) :=
      Measurable.ite measurableSet_Iic measurable_const measurable_const
    have hint_step : IntervalIntegrable (extremalStepFun M₁ f M₂) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine Integrable.mono' (g := fun _ ↦ M₁) (integrableOn_const (by simp))
        hmeas_step.aestronglyMeasurable ?_
      refine (ae_restrict_mem measurableSet_Ioc).mono fun t _ ↦ ?_
      simp only [extremalStepFun_def]
      split_ifs <;> rw [Real.norm_of_nonneg (by linarith)]; linarith
    have hc_mem : c ∈ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]; exact ⟨hc0.le, hc1.le⟩
    rw [← integral_add_adjacent_intervals
      (hint_step.mono_set (uIcc_subset_uIcc_left hc_mem))
      (hint_step.mono_set (uIcc_subset_uIcc_right hc_mem))]
    have hleft : ∫ t in (0 : ℝ)..c, extremalStepFun M₁ f M₂ t = M₁ * c := by
      have hcongr : ∫ t in (0 : ℝ)..c, extremalStepFun M₁ f M₂ t = ∫ _ in (0 : ℝ)..c, M₁ := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hc0.le] at ht
        rw [extremalStepFun_def, ite_eq_left ht.2]
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
    have hright : ∫ t in c..1, extremalStepFun M₁ f M₂ t = M₂ * (1 - c) := by
      rw [integral_of_le hc1.le]
      have hcongr : ∫ t in Ioc c 1, extremalStepFun M₁ f M₂ t = ∫ _ in Ioc c 1, M₂ := by
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        rw [extremalStepFun_def, ite_eq_right (not_le.mpr ht.1)]
      rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hc1.le), mul_comm]
    rw [hleft, hright]
    dsimp [c]
    have hne : M₁ - M₂ ≠ 0 := (sub_pos.mpr (lt_trans hf hM₁)).ne'
    field_simp [hne]
    ring

/-- Evaluation of the Hardy integral on the extremal step function $g_0$:
$I_{g_0} = f + (f - M_2)\log\left(\frac{M_1 - M_2}{f - M_2}\right)$. -/
theorem hardyIntegral_extremalStepFun {M₁ f M₂ : ℝ}
    (hM₁ : f < M₁) (hf : M₂ < f) (hM₂ : 0 ≤ M₂) :
    hardyIntegral (extremalStepFun M₁ f M₂) =
      f + (f - M₂) * Real.log ((M₁ - M₂) / (f - M₂)) := by
  set c := (f - M₂) / (M₁ - M₂)
  obtain ⟨hc0, hc1⟩ := threshold_mem_Ioo hM₁ hf
  have hM₁₂ : M₂ ≤ M₁ := (lt_trans hf hM₁).le
  have hmeas : Measurable (extremalStepFun M₁ f M₂) :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  rw [hardyIntegral_eq_integral_neg_log (M := M₁) hmeas
    (fun t _ ↦ by simp only [extremalStepFun_def]; split_ifs <;> linarith)
    (fun t _ ↦ by simp only [extremalStepFun_def]; split_ifs <;> linarith)]
  have hint_all : IntervalIntegrable (fun t ↦ extremalStepFun M₁ f M₂ t * (-Real.log t))
      volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine Integrable.mono'
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one |>.mp
        (intervalIntegrable_neg_log_zero_one.const_mul M₁))
      (hmeas.mul Real.measurable_log.neg).aestronglyMeasurable ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
    have hlnn : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2)
    have hgnn : 0 ≤ extremalStepFun M₁ f M₂ t := by
      simp only [extremalStepFun_def]; split_ifs <;> linarith
    have hgle : extremalStepFun M₁ f M₂ t ≤ M₁ := by
      simp only [extremalStepFun_def]; split_ifs <;> linarith
    rw [Real.norm_of_nonneg (mul_nonneg hgnn hlnn)]
    exact mul_le_mul_of_nonneg_right hgle hlnn
  have hc_mem : c ∈ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]; exact ⟨hc0.le, hc1.le⟩
  rw [← integral_add_adjacent_intervals
    (hint_all.mono_set (uIcc_subset_uIcc_left hc_mem))
    (hint_all.mono_set (uIcc_subset_uIcc_right hc_mem))]
  have hleft : ∫ t in (0 : ℝ)..c, extremalStepFun M₁ f M₂ t * (-Real.log t) =
      M₁ * (c - c * Real.log c) := by
    have hcongr : ∫ t in (0 : ℝ)..c, extremalStepFun M₁ f M₂ t * (-Real.log t) =
        ∫ t in (0 : ℝ)..c, M₁ * (-Real.log t) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hc0.le] at ht
      rw [extremalStepFun_def, ite_eq_left ht.2]
    rw [hcongr, intervalIntegral.integral_const_mul]
    have hpart : ∫ t in (0 : ℝ)..c, (-Real.log t) = c - c * Real.log c := by
      have hsub := integral_add_adjacent_intervals
        (intervalIntegrable_neg_log_zero_one.mono_set (uIcc_subset_uIcc_left hc_mem))
        (intervalIntegrable_neg_log_zero_one.mono_set (uIcc_subset_uIcc_right hc_mem))
      rw [integral_neg_log_zero_one, integral_neg_log_of_pos hc0 hc1.le, entropyWeight_one,
        entropyWeight_of_pos hc0] at hsub
      linarith
    rw [hpart]
  have hright : ∫ t in c..1, extremalStepFun M₁ f M₂ t * (-Real.log t) =
      M₂ * (1 - (c - c * Real.log c)) := by
    rw [integral_of_le hc1.le]
    have hcongr : ∫ t in Ioc c 1, extremalStepFun M₁ f M₂ t * (-Real.log t) =
        ∫ t in Ioc c 1, M₂ * (-Real.log t) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      rw [extremalStepFun_def, ite_eq_right (fun h ↦ (not_le.mpr ht.1 h).elim)]
    rw [hcongr, ← integral_of_le hc1.le, intervalIntegral.integral_const_mul,
      integral_neg_log_of_pos hc0 hc1.le, entropyWeight_one, entropyWeight_of_pos hc0]
  rw [hleft, hright]
  have hlog_inv : Real.log c = -Real.log ((M₁ - M₂) / (f - M₂)) := by
    have hinv : c = ((M₁ - M₂) / (f - M₂))⁻¹ := by
      dsimp [c]; rw [inv_div]
    rw [hinv, Real.log_inv]
  rw [hlog_inv]
  dsimp [c]
  have hne : M₁ - M₂ ≠ 0 := (sub_pos.mpr (lt_trans hf hM₁)).ne'
  field_simp [hne]
  ring

private lemma hardyIntegral_eq_integral_neg_log_of_mem {M₁ f M₂ : ℝ}
    (hM₁ : f < M₁) (hf : M₂ < f) (hM₂ : 0 ≤ M₂) {g : ℝ → ℝ}
    (hg : g ∈ HardyAdmissibleClass M₁ f M₂) :
    hardyIntegral g = ∫ t in (0 : ℝ)..1, g t * (-Real.log t) := by
  obtain ⟨hnonneg, hanti, _, _, hg0, _, _⟩ := hg
  have haes : AEStronglyMeasurable g (volume.restrict (Ioc 0 1)) :=
    antitoneOn_aestronglyMeasurable_Ioc hanti le_rfl le_rfl
  obtain ⟨g', hg'_meas, hg'_ae⟩ := haes
  let g'' : ℝ → ℝ := fun t ↦ if t ∈ Ioc (0 : ℝ) 1 then min (max (g' t) 0) M₁ else 0
  have hg''_meas : Measurable g'' :=
    Measurable.ite measurableSet_Ioc
      ((hg'_meas.measurable.max measurable_const).min measurable_const) measurable_const
  have hg''_ae : g =ᵐ[volume.restrict (Ioc 0 1)] g'' := by
    refine (hg'_ae.and (ae_restrict_mem measurableSet_Ioc)).mono fun t ⟨ht_eq, htIoc⟩ ↦ ?_
    have hnn : 0 ≤ g t := hnonneg t ⟨htIoc.1.le, htIoc.2⟩
    have hle : g t ≤ M₁ := hg0 ▸ hanti ⟨le_rfl, zero_le_one⟩ ⟨htIoc.1.le, htIoc.2⟩ htIoc.1.le
    simp only [g'', ite_eq_left htIoc, ← ht_eq, max_eq_left hnn, min_eq_left hle]
  have hg''_ae_vol : ∀ᵐ t ∂volume, t ∈ Ioc (0 : ℝ) 1 → g t = g'' t :=
    (ae_restrict_iff' measurableSet_Ioc).mp hg''_ae
  have heq1 : hardyIntegral g = hardyIntegral g'' := by
    simp only [hardyIntegral_def]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    congr 1
    rw [integral_of_le ht.1, integral_of_le ht.1]
    exact setIntegral_congr_ae measurableSet_Ioc
      (hg''_ae_vol.mono fun x hx hxt ↦ hx ⟨hxt.1, hxt.2.trans ht.2⟩)
  have heq2 : (∫ t in (0 : ℝ)..1, g t * (-Real.log t)) =
      ∫ t in (0 : ℝ)..1, g'' t * (-Real.log t) := by
    rw [integral_of_le zero_le_one, integral_of_le zero_le_one]
    exact setIntegral_congr_ae measurableSet_Ioc
      (hg''_ae_vol.mono fun t ht ht1 ↦ by rw [ht ht1])
  rw [heq1, heq2]
  refine hardyIntegral_eq_integral_neg_log (M := M₁) hg''_meas (fun t _ ↦ ?_) (fun t _ ↦ ?_)
  · dsimp only [g'']
    split_ifs
    · exact le_min (le_max_right _ _) (by linarith)
    · exact le_rfl
  · dsimp only [g'']
    split_ifs
    · exact min_le_right _ _
    · linarith

/-- **Exact variational identity**: for any $g \in \mathcal{A}(M_1, f, M_2)$ with
$M_1 > f > M_2 \ge 0$ and $c = (f - M_2)/(M_1 - M_2)$,
$$I_{g_0} - I_g = \int_0^c (M_1 - g(t))\log\frac{c}{t}\,dt +
  \int_c^1 (g(t) - M_2)\log\frac{t}{c}\,dt.$$ -/
theorem hardyIntegral_extremalStepFun_sub_hardyIntegral {M₁ f M₂ : ℝ}
    (hM₁ : f < M₁) (hf : M₂ < f) (hM₂ : 0 ≤ M₂) {g : ℝ → ℝ}
    (hg : g ∈ HardyAdmissibleClass M₁ f M₂) :
    hardyIntegral (extremalStepFun M₁ f M₂) - hardyIntegral g =
      (∫ t in (0 : ℝ)..((f - M₂) / (M₁ - M₂)), (M₁ - g t) * Real.log (((f - M₂) / (M₁ - M₂)) / t)) +
      (∫ t in ((f - M₂) / (M₁ - M₂))..1, (g t - M₂) * Real.log (t / ((f - M₂) / (M₁ - M₂)))) := by
  have ⟨hnonneg, hanti, _, _, hg0, hg1, hgint⟩ := hg
  set c := (f - M₂) / (M₁ - M₂)
  have hc_eq : (f - M₂) / (M₁ - M₂) = c := rfl
  obtain ⟨hc0, hc1⟩ := threshold_mem_Ioo hM₁ hf
  have hM₁₂ : M₂ ≤ M₁ := (lt_trans hf hM₁).le
  have hc_mem : c ∈ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]; exact ⟨hc0.le, hc1.le⟩
  set g₀ := extremalStepFun M₁ f M₂
  have ⟨hg₀_nn, hg₀_anti, _, _, hg₀0, hg₀1, hg₀int⟩ :=
    extremalStepFun_mem_hardyAdmissibleClass hM₁ hf hM₂
  have hg_bounds : ∀ t ∈ Icc (0 : ℝ) 1, M₂ ≤ g t ∧ g t ≤ M₁ := fun t ht ↦
    ⟨hg1 ▸ hanti ht ⟨zero_le_one, le_rfl⟩ ht.2, hg0 ▸ hanti ⟨le_rfl, zero_le_one⟩ ht ht.1⟩
  have hg_int_all : IntervalIntegrable g volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine Integrable.mono' (g := fun _ ↦ M₁) (integrableOn_const (by simp))
      (antitoneOn_aestronglyMeasurable_Ioc hanti le_rfl le_rfl) ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
    have hm : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    rw [Real.norm_of_nonneg (hnonneg t hm)]
    exact (hg_bounds t hm).2
  have hg₀_int_all : IntervalIntegrable g₀ volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine Integrable.mono' (g := fun _ ↦ M₁) (integrableOn_const (by simp))
      (antitoneOn_aestronglyMeasurable_Ioc hg₀_anti le_rfl le_rfl) ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
    have hm : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    rw [Real.norm_of_nonneg (hg₀_nn t hm)]
    calc g₀ t ≤ g₀ 0 := hg₀_anti ⟨le_rfl, zero_le_one⟩ hm ht.1.le
      _ = M₁ := hg₀0
  have hmass_bal : ∫ t in (0 : ℝ)..c, (M₁ - g t) = ∫ t in c..1, (g t - M₂) := by
    have hdiff : ∫ t in (0 : ℝ)..1, (g₀ t - g t) = 0 := by
      rw [integral_sub hg₀_int_all hg_int_all, hg₀int, hgint, sub_self]
    have hadj := integral_add_adjacent_intervals
      ((hg₀_int_all.sub hg_int_all).mono_set (uIcc_subset_uIcc_left hc_mem))
      ((hg₀_int_all.sub hg_int_all).mono_set (uIcc_subset_uIcc_right hc_mem))
    rw [hdiff] at hadj
    have hL : ∫ t in (0 : ℝ)..c, (g₀ t - g t) = ∫ t in (0 : ℝ)..c, (M₁ - g t) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hc0.le] at ht
      dsimp only [g₀]
      rw [extremalStepFun_def, ite_eq_left ht.2]
    have hR : ∫ t in c..1, (g₀ t - g t) = -∫ t in c..1, (g t - M₂) := by
      rw [integral_of_le hc1.le, integral_of_le hc1.le, ← MeasureTheory.integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      dsimp only [g₀]
      rw [extremalStepFun_def, ite_eq_right (not_le.mpr ht.1)]
      ring
    rw [hL, hR] at hadj
    linarith
  have hlog_int_g : IntervalIntegrable (fun t ↦ g t * (-Real.log t)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine Integrable.mono'
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one |>.mp
        (intervalIntegrable_neg_log_zero_one.const_mul M₁))
      ((antitoneOn_aestronglyMeasurable_Ioc hanti le_rfl le_rfl).mul
        Real.measurable_log.neg.aestronglyMeasurable) ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
    have hm : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hlnn : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2)
    rw [Real.norm_of_nonneg (mul_nonneg (hnonneg t hm) hlnn)]
    exact mul_le_mul_of_nonneg_right (hg_bounds t hm).2 hlnn
  have hlog_int_g₀ : IntervalIntegrable (fun t ↦ g₀ t * (-Real.log t)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine Integrable.mono'
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one |>.mp
        (intervalIntegrable_neg_log_zero_one.const_mul M₁))
      ((antitoneOn_aestronglyMeasurable_Ioc hg₀_anti le_rfl le_rfl).mul
        Real.measurable_log.neg.aestronglyMeasurable) ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
    have hm : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hlnn : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2)
    rw [Real.norm_of_nonneg (mul_nonneg (hg₀_nn t hm) hlnn)]
    have hgle : g₀ t ≤ M₁ := by
      calc g₀ t ≤ g₀ 0 := hg₀_anti ⟨le_rfl, zero_le_one⟩ hm ht.1.le
        _ = M₁ := hg₀0
    exact mul_le_mul_of_nonneg_right hgle hlnn
  rw [hardyIntegral_eq_integral_neg_log_of_mem hM₁ hf hM₂
      (extremalStepFun_mem_hardyAdmissibleClass hM₁ hf hM₂),
    hardyIntegral_eq_integral_neg_log_of_mem hM₁ hf hM₂ hg,
    ← integral_sub hlog_int_g₀ hlog_int_g,
    ← integral_add_adjacent_intervals
      ((hlog_int_g₀.sub hlog_int_g).mono_set (uIcc_subset_uIcc_left hc_mem))
      ((hlog_int_g₀.sub hlog_int_g).mono_set (uIcc_subset_uIcc_right hc_mem))]
  have hint_g_0c : IntervalIntegrable (fun t ↦ M₁ - g t) volume 0 c :=
    intervalIntegrable_const.sub
      (hg_int_all.mono_set (uIcc_subset_uIcc_left hc_mem))
  have hint_g_c1 : IntervalIntegrable (fun t ↦ g t - M₂) volume c 1 :=
    (hg_int_all.mono_set (uIcc_subset_uIcc_right hc_mem)).sub
      intervalIntegrable_const
  have hint_diff_0c : IntervalIntegrable (fun t ↦ g₀ t * (-Real.log t) - g t * (-Real.log t))
      volume 0 c :=
    (hlog_int_g₀.sub hlog_int_g).mono_set (uIcc_subset_uIcc_left hc_mem)
  have hint_diff_c1 : IntervalIntegrable (fun t ↦ g₀ t * (-Real.log t) - g t * (-Real.log t))
      volume c 1 :=
    (hlog_int_g₀.sub hlog_int_g).mono_set (uIcc_subset_uIcc_right hc_mem)
  have hint1 : IntervalIntegrable (fun t ↦ (M₁ - g t) * Real.log (c / t)) volume 0 c := by
    refine (hint_diff_0c.add (hint_g_0c.const_mul (Real.log c))).congr_ae ?_
    rw [uIoc_of_le hc0.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hg₀t : g₀ t = M₁ := by dsimp only [g₀]; rw [extremalStepFun_def, ite_eq_left ht.2]
    rw [hg₀t, Real.log_div hc0.ne' ht.1.ne', hc_eq]
    ring
  have hint2 : IntervalIntegrable (fun t ↦ (g t - M₂) * Real.log (t / c)) volume c 1 := by
    refine (hint_diff_c1.sub (hint_g_c1.const_mul (Real.log c))).congr_ae ?_
    rw [uIoc_of_le hc1.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hg₀t : g₀ t = M₂ := by
      dsimp only [g₀]; rw [extremalStepFun_def, ite_eq_right (not_le.mpr ht.1)]
    rw [hg₀t, Real.log_div (lt_trans hc0 ht.1).ne' hc0.ne', hc_eq]
    ring
  have hpartL : ∫ t in (0 : ℝ)..c, (g₀ t * (-Real.log t) - g t * (-Real.log t)) =
      (∫ t in (0 : ℝ)..c, (M₁ - g t) * Real.log (c / t)) -
      Real.log c * ∫ t in (0 : ℝ)..c, (M₁ - g t) := by
    have hsub_int :
        ∫ t in (0 : ℝ)..c, ((M₁ - g t) * Real.log (c / t) - Real.log c * (M₁ - g t)) =
          (∫ t in (0 : ℝ)..c, (M₁ - g t) * Real.log (c / t)) -
          Real.log c * ∫ t in (0 : ℝ)..c, (M₁ - g t) := by
      rw [integral_sub hint1 (hint_g_0c.const_mul (Real.log c)),
        intervalIntegral.integral_const_mul]
    rw [← hsub_int, integral_of_le hc0.le, integral_of_le hc0.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hg₀t : g₀ t = M₁ := by dsimp only [g₀]; rw [extremalStepFun_def, ite_eq_left ht.2]
    rw [hg₀t, Real.log_div hc0.ne' ht.1.ne', hc_eq]
    ring
  have hpartR : ∫ t in c..1, (g₀ t * (-Real.log t) - g t * (-Real.log t)) =
      (∫ t in c..1, (g t - M₂) * Real.log (t / c)) +
      Real.log c * ∫ t in c..1, (g t - M₂) := by
    have hsum_int :
        ∫ t in c..1, ((g t - M₂) * Real.log (t / c) + Real.log c * (g t - M₂)) =
          (∫ t in c..1, (g t - M₂) * Real.log (t / c)) +
          Real.log c * ∫ t in c..1, (g t - M₂) := by
      rw [integral_add hint2 (hint_g_c1.const_mul (Real.log c)),
        intervalIntegral.integral_const_mul]
    rw [← hsum_int, integral_of_le hc1.le, integral_of_le hc1.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hg₀t : g₀ t = M₂ := by
      dsimp only [g₀]; rw [extremalStepFun_def, ite_eq_right (not_le.mpr ht.1)]
    rw [hg₀t, Real.log_div (lt_trans hc0 ht.1).ne' hc0.ne', hc_eq]
    ring
  rw [hpartL, hpartR, hmass_bal]
  ring

/-- Upper bound in Proposition 3.1: for every $g \in \mathcal{A}(M_1, f, M_2)$ with
$M_1 > f > M_2 \ge 0$, $I_g \le f + (f - M_2)\log\left(\frac{M_1 - M_2}{f - M_2}\right)$. -/
theorem hardyIntegral_le {M₁ f M₂ : ℝ} (hM₁ : f < M₁) (hf : M₂ < f) (hM₂ : 0 ≤ M₂)
    {g : ℝ → ℝ} (hg : g ∈ HardyAdmissibleClass M₁ f M₂) :
    hardyIntegral g ≤ f + (f - M₂) * Real.log ((M₁ - M₂) / (f - M₂)) := by
  have hid := hardyIntegral_extremalStepFun_sub_hardyIntegral hM₁ hf hM₂ hg
  rw [hardyIntegral_extremalStepFun hM₁ hf hM₂] at hid
  set c := (f - M₂) / (M₁ - M₂)
  obtain ⟨hc0, hc1⟩ := threshold_mem_Ioo hM₁ hf
  obtain ⟨_, hanti, _, _, hg0, hg1, _⟩ := hg
  have hL_nn : 0 ≤ ∫ t in (0 : ℝ)..c, (M₁ - g t) * Real.log (c / t) := by
    rw [integral_of_le hc0.le]
    refine setIntegral_nonneg measurableSet_Ioc fun t ht ↦ ?_
    have hgt : g t ≤ M₁ := hg0 ▸ hanti ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2.trans hc1.le⟩ ht.1.le
    have hlog : 0 ≤ Real.log (c / t) := Real.log_nonneg ((one_le_div ht.1).mpr ht.2)
    exact mul_nonneg (sub_nonneg.mpr hgt) hlog
  have hR_nn : 0 ≤ ∫ t in c..1, (g t - M₂) * Real.log (t / c) := by
    rw [integral_of_le hc1.le]
    refine setIntegral_nonneg measurableSet_Ioc fun t ht ↦ ?_
    have hgt : M₂ ≤ g t := hg1 ▸ hanti ⟨hc0.le.trans ht.1.le, ht.2⟩ ⟨zero_le_one, le_rfl⟩ ht.2
    have hlog : 0 ≤ Real.log (t / c) := Real.log_nonneg ((one_le_div hc0).mpr ht.1.le)
    exact mul_nonneg (sub_nonneg.mpr hgt) hlog
  linarith

/-- Proposition 3.1, supremum evaluation: for $M_1 > f > M_2 \ge 0$,
$\sup \{ I_g : g \in \mathcal{A}(M_1, f, M_2) \} =
f + (f - M_2)\log\left(\frac{M_1 - M_2}{f - M_2}\right)$. -/
theorem sSup_hardyIntegral_eq {M₁ f M₂ : ℝ} (hM₁ : f < M₁) (hf : M₂ < f) (hM₂ : 0 ≤ M₂) :
    sSup (hardyIntegral '' HardyAdmissibleClass M₁ f M₂) =
      f + (f - M₂) * Real.log ((M₁ - M₂) / (f - M₂)) := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ?_ ?_
    · exact ⟨_, mem_image_of_mem _ (extremalStepFun_mem_hardyAdmissibleClass hM₁ hf hM₂)⟩
    · rintro _ ⟨g, hg, rfl⟩
      exact hardyIntegral_le hM₁ hf hM₂ hg
  · rw [← hardyIntegral_extremalStepFun hM₁ hf hM₂]
    refine le_csSup ?_ (mem_image_of_mem _ (extremalStepFun_mem_hardyAdmissibleClass hM₁ hf hM₂))
    exact ⟨f + (f - M₂) * Real.log ((M₁ - M₂) / (f - M₂)),
      fun _ ⟨g, hg, hEq⟩ ↦ hEq ▸ hardyIntegral_le hM₁ hf hM₂ hg⟩

/-- Proposition 3.1, uniqueness of the maximizer: if
$g \in \mathcal{A}(M_1, f, M_2)$ attains the supremum, then $g(t) = g_0(t)$ for all
$t \in [0, 1]$. -/
theorem eq_extremalStepFun_of_hardyIntegral_eq {M₁ f M₂ : ℝ}
    (hM₁ : f < M₁) (hf : M₂ < f) (hM₂ : 0 ≤ M₂) {g : ℝ → ℝ}
    (hg : g ∈ HardyAdmissibleClass M₁ f M₂)
    (heq : hardyIntegral g = f + (f - M₂) * Real.log ((M₁ - M₂) / (f - M₂))) :
    EqOn g (extremalStepFun M₁ f M₂) (Icc (0 : ℝ) 1) := by
  have hid := hardyIntegral_extremalStepFun_sub_hardyIntegral hM₁ hf hM₂ hg
  rw [hardyIntegral_extremalStepFun hM₁ hf hM₂, heq, sub_self] at hid
  set c := (f - M₂) / (M₁ - M₂)
  obtain ⟨hc0, hc1⟩ := threshold_mem_Ioo hM₁ hf
  have hc_mem : c ∈ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]; exact ⟨hc0.le, hc1.le⟩
  have hM₁_nn : 0 ≤ M₁ := le_trans hM₂ (lt_trans hf hM₁).le
  obtain ⟨hnonneg, hanti, hleftCont, _, hg0, hg1, _⟩ := hg
  have hL_nn : 0 ≤ ∫ t in (0 : ℝ)..c, (M₁ - g t) * Real.log (c / t) := by
    rw [integral_of_le hc0.le]
    refine setIntegral_nonneg measurableSet_Ioc fun t ht ↦ ?_
    exact mul_nonneg
      (sub_nonneg.mpr (hg0 ▸ hanti ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2.trans hc1.le⟩ ht.1.le))
      (Real.log_nonneg ((one_le_div ht.1).mpr ht.2))
  have hR_nn : 0 ≤ ∫ t in c..1, (g t - M₂) * Real.log (t / c) := by
    rw [integral_of_le hc1.le]
    refine setIntegral_nonneg measurableSet_Ioc fun t ht ↦ ?_
    exact mul_nonneg
      (sub_nonneg.mpr (hg1 ▸ hanti ⟨hc0.le.trans ht.1.le, ht.2⟩ ⟨zero_le_one, le_rfl⟩ ht.2))
      (Real.log_nonneg ((one_le_div hc0).mpr ht.1.le))
  have hL0 : ∫ t in (0 : ℝ)..c, (M₁ - g t) * Real.log (c / t) = 0 := by linarith
  have hR0 : ∫ t in c..1, (g t - M₂) * Real.log (t / c) = 0 := by linarith
  have hintL_intOn : IntegrableOn (fun u ↦ (M₁ - g u) * Real.log (c / u)) (Ioc 0 c) := by
    refine Integrable.mono'
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hc0.le).mp
        ((intervalIntegrable_neg_log_zero_one.mono_set
          (uIcc_subset_uIcc_left hc_mem)).const_mul M₁))
      ((measurable_const.aestronglyMeasurable.sub
        (antitoneOn_aestronglyMeasurable_Ioc hanti le_rfl hc1.le)).mul
        (Real.measurable_log.comp (measurable_const.div measurable_id)).aestronglyMeasurable) ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_
    have hum : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.trans hc1.le⟩
    have hnn1 : 0 ≤ M₁ - g u := sub_nonneg.mpr (hg0 ▸ hanti ⟨le_rfl, zero_le_one⟩ hum hu.1.le)
    have hnn2 : 0 ≤ Real.log (c / u) := Real.log_nonneg ((one_le_div hu.1).mpr hu.2)
    rw [Real.norm_of_nonneg (mul_nonneg hnn1 hnn2)]
    have hle1 : M₁ - g u ≤ M₁ := sub_le_self M₁ (hnonneg u hum)
    have hle2 : Real.log (c / u) ≤ -Real.log u := by
      rw [Real.log_div hc0.ne' hu.1.ne']
      linarith [Real.log_nonpos hc0.le hc1.le]
    exact mul_le_mul hle1 hle2 hnn2 hM₁_nn
  have hintR_intOn : IntegrableOn (fun u ↦ (g u - M₂) * Real.log (u / c)) (Ioc c 1) := by
    refine Integrable.mono' (g := fun _ ↦ (M₁ - M₂) * Real.log (1 / c))
      (integrableOn_const (by simp))
      (((antitoneOn_aestronglyMeasurable_Ioc hanti hc0.le le_rfl).sub
        measurable_const.aestronglyMeasurable).mul
        (Real.measurable_log.comp (measurable_id.div_const c)).aestronglyMeasurable) ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_
    have hum : u ∈ Icc (0 : ℝ) 1 := ⟨hc0.le.trans hu.1.le, hu.2⟩
    have hnn1 : 0 ≤ g u - M₂ := sub_nonneg.mpr (hg1 ▸ hanti hum ⟨zero_le_one, le_rfl⟩ hu.2)
    have hnn2 : 0 ≤ Real.log (u / c) := Real.log_nonneg ((one_le_div hc0).mpr hu.1.le)
    rw [Real.norm_of_nonneg (mul_nonneg hnn1 hnn2)]
    have hle1 : g u - M₂ ≤ M₁ - M₂ :=
      sub_le_sub_right (hg0 ▸ hanti ⟨le_rfl, zero_le_one⟩ hum hum.1) M₂
    have hle2 : Real.log (u / c) ≤ Real.log (1 / c) :=
      Real.log_le_log (div_pos (lt_trans hc0 hu.1) hc0) (div_le_div_of_nonneg_right hu.2 hc0.le)
    exact mul_le_mul hle1 hle2 hnn2 (sub_nonneg.mpr (lt_trans hf hM₁).le)
  have hg_Ioo_left : ∀ t ∈ Ioo (0 : ℝ) c, g t = M₁ := by
    intro t ht
    have hle_M₁ : g t ≤ M₁ :=
      hg0 ▸ hanti ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2.le.trans hc1.le⟩ ht.1.le
    have hge_M₁ : M₁ ≤ g t := by
      by_contra hlt
      push Not at hlt
      set r := (t + c) / 2
      have htr : t < r := by dsimp [r]; linarith [ht.2]
      have hrc : r < c := by dsimp [r]; linarith [ht.2]
      have hr0 : 0 < r := lt_trans ht.1 htr
      have hpos_val : 0 < (M₁ - g t) * Real.log (c / r) :=
        mul_pos (sub_pos.mpr hlt) (Real.log_pos ((one_lt_div hr0).mpr hrc))
      have hint_tr : 0 < ∫ u in Ioc t r, (M₁ - g u) * Real.log (c / u) := by
        have hconst_pos : 0 < ∫ _ in Ioc t r, (M₁ - g t) * Real.log (c / r) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr htr.le)]
          exact mul_pos (sub_pos.mpr htr) hpos_val
        refine lt_of_lt_of_le hconst_pos ?_
        refine setIntegral_mono_on (integrableOn_const (by simp))
          (hintL_intOn.mono_set (Ioc_subset_Ioc ht.1.le hrc.le)) measurableSet_Ioc fun u hu ↦ ?_
        have hgu : g u ≤ g t :=
          hanti ⟨ht.1.le, ht.2.le.trans hc1.le⟩
            ⟨ht.1.le.trans hu.1.le, (hu.2.trans hrc.le).trans hc1.le⟩ hu.1.le
        have hlogu : Real.log (c / r) ≤ Real.log (c / u) :=
          Real.log_le_log (div_pos hc0 hr0)
            (div_le_div_of_nonneg_left hc0.le (lt_trans ht.1 hu.1) hu.2)
        exact mul_le_mul (sub_le_sub_left hgu M₁) hlogu
          (Real.log_nonneg ((one_le_div hr0).mpr hrc.le))
          (sub_nonneg.mpr (hg0 ▸ hanti ⟨le_rfl, zero_le_one⟩
            ⟨ht.1.le.trans hu.1.le, (hu.2.trans hrc.le).trans hc1.le⟩ (ht.1.le.trans hu.1.le)))
      have hle_zero : ∫ u in Ioc t r, (M₁ - g u) * Real.log (c / u) ≤ 0 := by
        have hmono := setIntegral_mono_set hintL_intOn
          ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ mul_nonneg
            (sub_nonneg.mpr
              (hg0 ▸ hanti ⟨le_rfl, zero_le_one⟩ ⟨hu.1.le, hu.2.trans hc1.le⟩ hu.1.le))
            (Real.log_nonneg ((one_le_div hu.1).mpr hu.2)))
          (Ioc_subset_Ioc ht.1.le hrc.le).eventuallySubset
        rwa [← integral_of_le hc0.le, hL0] at hmono
      linarith
    exact le_antisymm hle_M₁ hge_M₁
  have hgc : g c = M₁ := by
    have hcont := (hleftCont c ⟨hc0, hc1.le⟩).mono Iio_subset_Iic_self
    have hev : ∀ᶠ t in 𝓝[<] c, g t = M₁ := by
      filter_upwards [Ioo_mem_nhdsLT hc0] with t ht
      exact hg_Ioo_left t ht
    exact tendsto_nhds_unique hcont (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  have hg_Ioo_right : ∀ t ∈ Ioo c 1, g t = M₂ := by
    intro t ht
    have hge_M₂ : M₂ ≤ g t :=
      hg1 ▸ hanti ⟨hc0.le.trans ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ ht.2.le
    have hle_M₂ : g t ≤ M₂ := by
      by_contra hgt
      push Not at hgt
      set s := (c + t) / 2
      have hcs : c < s := by dsimp [s]; linarith [ht.1]
      have hst : s < t := by dsimp [s]; linarith [ht.1]
      have hs0 : 0 < s := lt_trans hc0 hcs
      have hpos_val : 0 < (g t - M₂) * Real.log (s / c) :=
        mul_pos (sub_pos.mpr hgt) (Real.log_pos ((one_lt_div hc0).mpr hcs))
      have hint_st : 0 < ∫ u in Ioc s t, (g u - M₂) * Real.log (u / c) := by
        have hconst_pos : 0 < ∫ _ in Ioc s t, (g t - M₂) * Real.log (s / c) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hst.le)]
          exact mul_pos (sub_pos.mpr hst) hpos_val
        refine lt_of_lt_of_le hconst_pos ?_
        refine setIntegral_mono_on (integrableOn_const (by simp))
          (hintR_intOn.mono_set (Ioc_subset_Ioc hcs.le ht.2.le)) measurableSet_Ioc fun u hu ↦ ?_
        have hgu : g t ≤ g u :=
          hanti ⟨(lt_trans hs0 hu.1).le, hu.2.trans ht.2.le⟩
            ⟨hc0.le.trans ht.1.le, ht.2.le⟩ hu.2
        have hlogu : Real.log (s / c) ≤ Real.log (u / c) :=
          Real.log_le_log (div_pos hs0 hc0) (div_le_div_of_nonneg_right hu.1.le hc0.le)
        exact mul_le_mul (sub_le_sub_right hgu M₂) hlogu
          (Real.log_nonneg ((one_le_div hc0).mpr hcs.le))
          (sub_nonneg.mpr (hg1 ▸ hanti ⟨(lt_trans hs0 hu.1).le, hu.2.trans ht.2.le⟩
            ⟨zero_le_one, le_rfl⟩ (hu.2.trans ht.2.le)))
      have hle_zero : ∫ u in Ioc s t, (g u - M₂) * Real.log (u / c) ≤ 0 := by
        have hmono := setIntegral_mono_set hintR_intOn
          ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ mul_nonneg
            (sub_nonneg.mpr (hg1 ▸ hanti ⟨hc0.le.trans hu.1.le, hu.2⟩ ⟨zero_le_one, le_rfl⟩ hu.2))
            (Real.log_nonneg ((one_le_div hc0).mpr hu.1.le)))
          (Ioc_subset_Ioc hcs.le ht.2.le).eventuallySubset
        rwa [← integral_of_le hc1.le, hR0] at hmono
      linarith
    exact le_antisymm hle_M₂ hge_M₂
  intro t ht
  simp only [extremalStepFun_def]
  split_ifs with htc
  · rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact hg0
    · rcases eq_or_lt_of_le htc with rfl | htltc
      · exact hgc
      · exact hg_Ioo_left t ⟨ht0, htltc⟩
  · push Not at htc
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · exact hg1
    · exact hg_Ioo_right t ⟨htc, ht1⟩

/-- Proposition 3.2: if $(g_n)_{n \in \mathbb{N}}$ is a sequence in
$\mathcal{A}(M_1, f, M_2)$ with $M_1 > f > M_2 \ge 0$ such that
$\lim_{n \to \infty} I_{g_n} = f + (f - M_2)\log\left(\frac{M_1 - M_2}{f - M_2}\right)$, then
$g_n \to g_0$ almost everywhere on $[0, 1]$ and in $L^1(0, 1)$. -/
theorem tendsto_ae_and_L1_of_tendsto_hardyIntegral {M₁ f M₂ : ℝ}
    (hM₁ : f < M₁) (hf : M₂ < f) (hM₂ : 0 ≤ M₂) {g : ℕ → ℝ → ℝ}
    (hg : ∀ n, g n ∈ HardyAdmissibleClass M₁ f M₂)
    (hlim : Tendsto (fun n ↦ hardyIntegral (g n)) atTop
      (𝓝 (f + (f - M₂) * Real.log ((M₁ - M₂) / (f - M₂))))) :
    (∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)),
      Tendsto (fun n ↦ g n t) atTop (𝓝 (extremalStepFun M₁ f M₂ t))) ∧
    Tendsto (fun n ↦ ∫ t in (0 : ℝ)..1, |g n t - extremalStepFun M₁ f M₂ t|) atTop (𝓝 0) := by
  set c := (f - M₂) / (M₁ - M₂)
  set g₀ := extremalStepFun M₁ f M₂
  obtain ⟨hc0, hc1⟩ := threshold_mem_Ioo hM₁ hf
  have hc_mem : c ∈ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]; exact ⟨hc0.le, hc1.le⟩
  have hM₁_nn : 0 ≤ M₁ := le_trans hM₂ (lt_trans hf hM₁).le
  have hdiff_lim : Tendsto (fun n ↦ hardyIntegral g₀ - hardyIntegral (g n)) atTop (𝓝 0) := by
    rw [hardyIntegral_extremalStepFun hM₁ hf hM₂]
    simpa only [sub_self] using
      (tendsto_const_nhds (x := f + (f - M₂) * Real.log ((M₁ - M₂) / (f - M₂)))).sub hlim
  have hL_nn : ∀ n, 0 ≤ ∫ t in (0 : ℝ)..c, (M₁ - g n t) * Real.log (c / t) := by
    intro n
    obtain ⟨_, hanti, _, _, hg0, _, _⟩ := hg n
    rw [integral_of_le hc0.le]
    refine setIntegral_nonneg measurableSet_Ioc fun t ht ↦ ?_
    exact mul_nonneg
      (sub_nonneg.mpr (hg0 ▸ hanti ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2.trans hc1.le⟩ ht.1.le))
      (Real.log_nonneg ((one_le_div ht.1).mpr ht.2))
  have hR_nn : ∀ n, 0 ≤ ∫ t in c..1, (g n t - M₂) * Real.log (t / c) := by
    intro n
    obtain ⟨_, hanti, _, _, _, hg1, _⟩ := hg n
    rw [integral_of_le hc1.le]
    refine setIntegral_nonneg measurableSet_Ioc fun t ht ↦ ?_
    exact mul_nonneg
      (sub_nonneg.mpr (hg1 ▸ hanti ⟨hc0.le.trans ht.1.le, ht.2⟩ ⟨zero_le_one, le_rfl⟩ ht.2))
      (Real.log_nonneg ((one_le_div hc0).mpr ht.1.le))
  have hL_lim : Tendsto (fun n ↦ ∫ t in (0 : ℝ)..c, (M₁ - g n t) * Real.log (c / t)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff_lim hL_nn fun n ↦ by
      have hid := hardyIntegral_extremalStepFun_sub_hardyIntegral hM₁ hf hM₂ (hg n)
      rw [show (f - M₂) / (M₁ - M₂) = c from rfl] at hid
      linarith [hR_nn n]
  have hR_lim : Tendsto (fun n ↦ ∫ t in c..1, (g n t - M₂) * Real.log (t / c)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff_lim hR_nn fun n ↦ by
      have hid := hardyIntegral_extremalStepFun_sub_hardyIntegral hM₁ hf hM₂ (hg n)
      rw [show (f - M₂) / (M₁ - M₂) = c from rfl] at hid
      linarith [hL_nn n]
  have hpt : ∀ t ∈ Ioo (0 : ℝ) 1, t ≠ c → Tendsto (fun n ↦ g n t) atTop (𝓝 (g₀ t)) := by
    intro t ht htc
    rcases lt_or_gt_of_ne htc with hltc | hgtc
    · have hg₀t : g₀ t = M₁ := by
        dsimp only [g₀, extremalStepFun_def]; rw [ite_eq_left hltc.le]
      rw [hg₀t]
      set r := (t + c) / 2
      have htr : t < r := by dsimp [r]; linarith
      have hrc : r < c := by dsimp [r]; linarith
      have hr0 : 0 < r := lt_trans ht.1 htr
      have hlog_pos : 0 < Real.log (c / r) := Real.log_pos ((one_lt_div hr0).mpr hrc)
      have hcoef_pos : 0 < (r - t) * Real.log (c / r) := mul_pos (sub_pos.mpr htr) hlog_pos
      have hsub_lim : Tendsto (fun n ↦ M₁ - g n t) atTop (𝓝 0) := by
        have hscaled :
            Tendsto (fun n ↦ ((r - t) * Real.log (c / r)) * (M₁ - g n t)) atTop (𝓝 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL_lim
            (fun n ↦ ?_) (fun n ↦ ?_)
          · obtain ⟨_, hanti, _, _, hg0, _, _⟩ := hg n
            have hnn : 0 ≤ M₁ - g n t :=
              sub_nonneg.mpr (hg0 ▸ hanti ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2.le⟩ ht.1.le)
            exact mul_nonneg hcoef_pos.le hnn
          · obtain ⟨hnonneg, hanti, _, _, hg0, _, _⟩ := hg n
            have hintL_intOn :
                IntegrableOn (fun u ↦ (M₁ - g n u) * Real.log (c / u)) (Ioc 0 c) := by
              refine Integrable.mono'
                ((intervalIntegrable_iff_integrableOn_Ioc_of_le hc0.le).mp
                  ((intervalIntegrable_neg_log_zero_one.mono_set
                    (uIcc_subset_uIcc_left hc_mem)).const_mul M₁))
                ((measurable_const.aestronglyMeasurable.sub
                  (antitoneOn_aestronglyMeasurable_Ioc hanti le_rfl hc1.le)).mul
                  (Real.measurable_log.comp
                    (measurable_const.div measurable_id)).aestronglyMeasurable) ?_
              refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_
              have hum : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.trans hc1.le⟩
              have hnn1 : 0 ≤ M₁ - g n u :=
                sub_nonneg.mpr (hg0 ▸ hanti ⟨le_rfl, zero_le_one⟩ hum hu.1.le)
              have hnn2 : 0 ≤ Real.log (c / u) := Real.log_nonneg ((one_le_div hu.1).mpr hu.2)
              rw [Real.norm_of_nonneg (mul_nonneg hnn1 hnn2)]
              have hle2 : Real.log (c / u) ≤ -Real.log u := by
                rw [Real.log_div hc0.ne' hu.1.ne']
                linarith [Real.log_nonpos hc0.le hc1.le]
              exact mul_le_mul (sub_le_self M₁ (hnonneg u hum)) hle2 hnn2 hM₁_nn
            have hconst_eq : ((r - t) * Real.log (c / r)) * (M₁ - g n t) =
                ∫ _ in Ioc t r, (M₁ - g n t) * Real.log (c / r) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
                ENNReal.toReal_ofReal (sub_nonneg.mpr htr.le)]
              ring
            rw [hconst_eq, integral_of_le hc0.le]
            refine (setIntegral_mono_on (integrableOn_const (by simp))
              (hintL_intOn.mono_set (Ioc_subset_Ioc ht.1.le hrc.le))
              measurableSet_Ioc fun u hu ↦ ?_).trans ?_
            · have hgu : g n u ≤ g n t :=
                hanti ⟨ht.1.le, ht.2.le⟩
                  ⟨ht.1.le.trans hu.1.le, (hu.2.trans hrc.le).trans hc1.le⟩ hu.1.le
              have hlogu : Real.log (c / r) ≤ Real.log (c / u) :=
                Real.log_le_log (div_pos hc0 hr0)
                  (div_le_div_of_nonneg_left hc0.le (lt_trans ht.1 hu.1) hu.2)
              exact mul_le_mul (sub_le_sub_left hgu M₁) hlogu hlog_pos.le
                (sub_nonneg.mpr (hg0 ▸ hanti ⟨le_rfl, zero_le_one⟩
                  ⟨ht.1.le.trans hu.1.le, (hu.2.trans hrc.le).trans hc1.le⟩
                  (ht.1.le.trans hu.1.le)))
            · exact setIntegral_mono_set hintL_intOn
                ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ mul_nonneg
                  (sub_nonneg.mpr
                    (hg0 ▸ hanti ⟨le_rfl, zero_le_one⟩ ⟨hu.1.le, hu.2.trans hc1.le⟩ hu.1.le))
                  (Real.log_nonneg ((one_le_div hu.1).mpr hu.2)))
                (Ioc_subset_Ioc ht.1.le hrc.le).eventuallySubset
        simpa only [inv_mul_cancel_left₀ hcoef_pos.ne', mul_zero] using
          hscaled.const_mul (((r - t) * Real.log (c / r))⁻¹)
      have hrew : (fun n ↦ g n t) = (fun n ↦ M₁ - (M₁ - g n t)) := by
        ext n; ring
      rw [hrew]
      simpa only [sub_zero] using tendsto_const_nhds.sub hsub_lim
    · have hg₀t : g₀ t = M₂ := by
        dsimp only [g₀]; rw [extremalStepFun_def, ite_eq_right (fun h ↦ (not_le.mpr hgtc h).elim)]
      rw [hg₀t]
      set s := (c + t) / 2
      have hcs : c < s := by dsimp [s]; linarith
      have hst : s < t := by dsimp [s]; linarith
      have hs0 : 0 < s := lt_trans hc0 hcs
      have hlog_pos : 0 < Real.log (s / c) := Real.log_pos ((one_lt_div hc0).mpr hcs)
      have hcoef_pos : 0 < (t - s) * Real.log (s / c) := mul_pos (sub_pos.mpr hst) hlog_pos
      have hsub_lim : Tendsto (fun n ↦ g n t - M₂) atTop (𝓝 0) := by
        have hscaled :
            Tendsto (fun n ↦ ((t - s) * Real.log (s / c)) * (g n t - M₂)) atTop (𝓝 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hR_lim
            (fun n ↦ ?_) (fun n ↦ ?_)
          · obtain ⟨_, hanti, _, _, _, hg1, _⟩ := hg n
            have hnn : 0 ≤ g n t - M₂ :=
              sub_nonneg.mpr (hg1 ▸ hanti ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ ht.2.le)
            exact mul_nonneg hcoef_pos.le hnn
          · obtain ⟨_, hanti, _, _, hg0, hg1, _⟩ := hg n
            have hintR_intOn :
                IntegrableOn (fun u ↦ (g n u - M₂) * Real.log (u / c)) (Ioc c 1) := by
              refine Integrable.mono' (g := fun _ ↦ (M₁ - M₂) * Real.log (1 / c))
                (integrableOn_const (by simp))
                (((antitoneOn_aestronglyMeasurable_Ioc hanti hc0.le le_rfl).sub
                  measurable_const.aestronglyMeasurable).mul
                  (Real.measurable_log.comp (measurable_id.div_const c)).aestronglyMeasurable) ?_
              refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_
              have hum : u ∈ Icc (0 : ℝ) 1 := ⟨hc0.le.trans hu.1.le, hu.2⟩
              have hnn1 : 0 ≤ g n u - M₂ :=
                sub_nonneg.mpr (hg1 ▸ hanti hum ⟨zero_le_one, le_rfl⟩ hu.2)
              have hnn2 : 0 ≤ Real.log (u / c) := Real.log_nonneg ((one_le_div hc0).mpr hu.1.le)
              rw [Real.norm_of_nonneg (mul_nonneg hnn1 hnn2)]
              exact mul_le_mul (sub_le_sub_right (hg0 ▸ hanti ⟨le_rfl, zero_le_one⟩ hum hum.1) M₂)
                (Real.log_le_log (div_pos (lt_trans hc0 hu.1) hc0)
                  (div_le_div_of_nonneg_right hu.2 hc0.le))
                hnn2 (sub_nonneg.mpr (lt_trans hf hM₁).le)
            have hconst_eq : ((t - s) * Real.log (s / c)) * (g n t - M₂) =
                ∫ _ in Ioc s t, (g n t - M₂) * Real.log (s / c) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
                ENNReal.toReal_ofReal (sub_nonneg.mpr hst.le)]
              ring
            rw [hconst_eq, integral_of_le hc1.le]
            refine (setIntegral_mono_on (integrableOn_const (by simp))
              (hintR_intOn.mono_set (Ioc_subset_Ioc hcs.le ht.2.le))
              measurableSet_Ioc fun u hu ↦ ?_).trans ?_
            · have hgu : g n t ≤ g n u :=
                hanti ⟨(lt_trans hs0 hu.1).le, hu.2.trans ht.2.le⟩ ⟨ht.1.le, ht.2.le⟩ hu.2
              have hlogu : Real.log (s / c) ≤ Real.log (u / c) :=
                Real.log_le_log (div_pos hs0 hc0) (div_le_div_of_nonneg_right hu.1.le hc0.le)
              exact mul_le_mul (sub_le_sub_right hgu M₂) hlogu hlog_pos.le
                (sub_nonneg.mpr (hg1 ▸ hanti ⟨(lt_trans hs0 hu.1).le, hu.2.trans ht.2.le⟩
                  ⟨zero_le_one, le_rfl⟩ (hu.2.trans ht.2.le)))
            · exact setIntegral_mono_set hintR_intOn
                ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ mul_nonneg
                  (sub_nonneg.mpr
                    (hg1 ▸ hanti ⟨hc0.le.trans hu.1.le, hu.2⟩ ⟨zero_le_one, le_rfl⟩ hu.2))
                  (Real.log_nonneg ((one_le_div hc0).mpr hu.1.le)))
                (Ioc_subset_Ioc hcs.le ht.2.le).eventuallySubset
        simpa only [inv_mul_cancel_left₀ hcoef_pos.ne', mul_zero] using
          hscaled.const_mul (((t - s) * Real.log (s / c))⁻¹)
      have hrew : (fun n ↦ g n t) = (fun n ↦ (g n t - M₂) + M₂) := by
        ext n; ring
      rw [hrew]
      simpa only [zero_add] using hsub_lim.add_const M₂
  refine ⟨?_, ?_⟩
  · have hnull : volume (({0, c, 1} : Set ℝ)) = 0 := Set.toFinite _ |>.measure_zero volume
    rw [ae_restrict_iff' measurableSet_Icc]
    have hcomp : ∀ᵐ t ∂volume, t ∉ ({0, c, 1} : Set ℝ) := compl_mem_ae_iff.mpr hnull
    refine Filter.Eventually.mono hcomp fun t ht hIcc ↦ hpt t ⟨?_, ?_⟩ ?_
    · exact lt_of_le_of_ne hIcc.1 (fun h ↦ ht (by simp [h]))
    · exact lt_of_le_of_ne hIcc.2 (fun h ↦ ht (by simp [h]))
    · exact fun h ↦ ht (by simp [h])
  · simp_rw [integral_of_le zero_le_one, ← Real.norm_eq_abs]
    have hg₀_meas : Measurable g₀ :=
      Measurable.ite measurableSet_Iic measurable_const measurable_const
    have hdom := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioc 0 1))
      (F := fun n t ↦ ‖g n t - g₀ t‖) (f := fun _ ↦ (0 : ℝ)) (bound := fun _ ↦ M₁)
      (Eventually.of_forall fun n ↦
        ((antitoneOn_aestronglyMeasurable_Ioc (hg n).2.1 le_rfl le_rfl).sub
          hg₀_meas.aestronglyMeasurable).norm)
      (Eventually.of_forall fun n ↦ (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_)
      (integrableOn_const (by simp))
      (by
        rw [ae_restrict_iff' measurableSet_Ioc]
        have hnull : volume (({c, 1} : Set ℝ)) = 0 := Set.toFinite _ |>.measure_zero volume
        refine Filter.Eventually.mono (compl_mem_ae_iff.mpr hnull) fun t htc1 htIoc ↦ ?_
        have hlim_t := hpt t ⟨htIoc.1, lt_of_le_of_ne htIoc.2 (fun h ↦ htc1 (by simp [h]))⟩
          (fun h ↦ htc1 (by simp [h]))
        simpa only [sub_self, norm_zero] using (hlim_t.sub_const (g₀ t)).norm)
    · simpa only [MeasureTheory.integral_zero] using hdom
    · obtain ⟨hnonneg, hanti, _, _, hg0, _, _⟩ := hg n
      have hgt : g n t ≤ M₁ := hg0 ▸ hanti ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2⟩ ht.1.le
      have hg₀t_nn : 0 ≤ g₀ t := by
        simp only [g₀, extremalStepFun_def]; split_ifs <;> linarith
      have hg₀t_le : g₀ t ≤ M₁ := by
        simp only [g₀, extremalStepFun_def]; split_ifs <;> linarith
      rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hnonneg t ⟨ht.1.le, ht.2⟩], by linarith⟩

end ExtremalPropositions

end Papers.arxiv_2104_03585
